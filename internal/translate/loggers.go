package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"go/version"
	"reflect"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// Most programs write their logs to the terminal. Nobody in the program sees that, so a check
// need not put the text together. If a logger can write to something else, each call finds out
// where its logger does.

// setsWriter reports whether function decides where a logger writes to.
func setsWriter(function *types.Func) bool {
	return slices.Contains([]string{
		"log.New", "log.SetOutput", "(*log.Logger).SetOutput", "log/slog.NewTextHandler", "log/slog.NewJSONHandler",
		"log/slog.SetDefault", "log/slog.NewLogLogger",
	}, function.FullName())
}

// hearsLogs reports whether pkg can give a logger a writer that is not clearly the terminal or
// io.Discard.
func hearsLogs(pkg *packages.Package) bool {
	if pkg.PkgPath == pathLog || pkg.PkgPath == pathSlog { // they only do so if others call them
		return false
	}

	num := 0 // of the uses where the writer can be another one

	for _, used := range pkg.TypesInfo.Uses {
		if function, ok := used.(*types.Func); ok && setsWriter(function) {
			num++
		}
	}

	for _, file := range pkg.Syntax {
		ast.Inspect(file, func(node ast.Node) bool {
			if call, ok := node.(*ast.CallExpr); ok && staysQuiet(pkg.TypesInfo, call) {
				num--
			}

			return true
		})
	}

	return num > 0
}

// staysQuiet reports whether call gives a logger a writer whose text nobody sees.
func staysQuiet(info *types.Info, call *ast.CallExpr) bool {
	function, ok := typeutil.Callee(info, call).(*types.Func)

	return ok && setsWriter(function) && len(call.Args) > 0 && goesNowhere(info, call.Args[0])
}

// goesNowhere reports whether writer is the terminal or io.Discard.
func goesNowhere(info *types.Info, writer ast.Expr) bool {
	name, ok := ast.Unparen(writer).(*ast.SelectorExpr)
	if !ok {
		return false
	}

	used := info.Uses[name.Sel]

	return isTerminalVar(used) ||
		used != nil && used.Pkg() != nil && used.Pkg().Path() == pathIO && used.Name() == "Discard"
}

// textPrefix starts the names of the functions that return the text for a logger.
const textPrefix = "text_"

// addLoggers declares the functions of the replacement of package log that those for its calls use.
// They need the type of loggers, since each type that an interface can hold makes checks slower.
func (g *generator) addLoggers(log *types.Package) {
	if g.loggers {
		return
	}

	g.loggers = true
	logger := g.alias(types.NewPointer(log.Scope().Lookup("Logger").Type()))

	fmt.Fprintf(g.src[pathErrors], "func isQuiet(l %s) bool\nfunc writeLog(l %s, text string) error\n\n", logger, logger)
}

// callLogger writes the functions for a call of package log that prints, if the program can
// see what loggers write. One of them only does what others may notice, and one returns the
// text.
func (g *generator) callLogger(req *request, call formatCall) {
	var plain formatCall

	plain.format, plain.line, plain.returns = call.format, call.line, returnsString

	g.addLoggers(as[types.Func](typeutil.Callee(g.pkg.TypesInfo, req.call)).Pkg())

	text := g.formatter(req, plain)
	text.addText()

	names := make([]string, len(text.params))
	for i, param := range text.params {
		names[i], _, _ = strings.Cut(param, " ")
	}

	args, params := strings.Join(names, ", "), strings.Join(text.params, ", ")
	src := g.src[pathErrors]
	body := text.body.String() + text.result("")
	fmt.Fprintf(src, "func %s%s(%s) string {\n%s}\n\n", textPrefix, req.name, params, body)

	out, logger := g.formatter(req, call), "nil"
	if call.method {
		out.addLogger()

		logger = "l"
	}

	if call.panics {
		fmt.Fprintf(&out.body, "\ttext := %s%s(%s)\n\twriteLog(%s, text)\n\tpanic(text)\n",
			textPrefix, req.name, args, logger)
	} else {
		silent := g.formatter(req, plain)
		silent.silent = true
		silent.addText()
		fmt.Fprintf(src, "func %s%s(%s) {\n%s}\n\n", printer, req.name, params, silent.body.String())

		fmt.Fprintf(&out.body, "\tif isQuiet(%s) {\n\t\t%s%s(%s)\n\t} else {\n\t\twriteLog(%s, %s%s(%s))\n\t}\n",
			logger, printer, req.name, args, logger, textPrefix, req.name, args)
	}

	if call.exits {
		out.body.WriteString("\tExit(1)\n")
	}

	fmt.Fprintf(src, "func %s(%s) {\n%s}\n\n",
		req.name, strings.Join(append(out.params, text.params...), ", "), out.body.String())
}

// makesLog reports whether function is one of those that the text of a logger starts with, if
// somebody sees that. Like the source of package fmt, this is much code that most programs with
// loggers do not get to, so it is not worth a guess until the program does.
func makesLog(function *ssa.Function) bool {
	switch name := function.Name(); {
	case inPackage(function, shimPath+pathErrors):
		return strings.HasPrefix(name, textPrefix)
	case inPackage(function, shimPath+pathLog):
		return name == "Write"
	case inPackage(function, shimPath+pathSlog):
		return name == "writeLine" || name == "withText" || receives(function, "line")
	default:
		return false
	}
}

// receives reports whether function is a method of the type of this name, or in one.
func receives(function *ssa.Function, name string) bool {
	for function.Parent() != nil {
		function = function.Parent()
	}

	recv := function.Signature.Recv()

	return recv != nil && isPointer(recv.Type()) && as[types.Named](elem(recv.Type())).Obj().Name() == name
}

// standsFor returns the function in another package, or in the original, that a function without
// a body in a replacement stands for, if it does.
func (p *Package) standsFor(function *ssa.Function) *ssa.Function {
	if !isShim(function) || len(function.Blocks) > 0 {
		return nil
	}

	if name := ofFmt(function); name != "" {
		if pkg := function.Prog.ImportedPackage(pathFmt); pkg != nil {
			return pkg.Func(name)
		}

		return nil
	}

	switch function.Name() {
	case "sprintf":
		return function.Prog.ImportedPackage(pathFmt).Func("Sprintf")
	case "marshal":
		return function.Prog.ImportedPackage(pathJSON).Func("Marshal")
	case "strconvFormatFloat", "strconvQuote":
		return function.Prog.ImportedPackage("strconv").Func(strings.TrimPrefix(function.Name(), "strconv"))
	}

	if isLeftToSlog(function.Name()) {
		return function.Prog.ImportedPackage(pathSlog).Func(function.Name())
	}

	path, name := elsewhere(function.Name())
	if pkg := p.shims[path]; pkg != nil {
		return pkg.Func(name)
	}

	return nil
}

// isLeftToSlog reports whether the replacement of slog uses the original function of this name.
func isLeftToSlog(name string) bool {
	return slices.Contains([]string{"needsQuoting", "appendEscapedJSONString", "appendJSONMarshal"}, name)
}

// elsewhere returns where the function is that one of this name in a replacement stands for, if
// it is in another replacement.
func elsewhere(name string) (string, string) {
	switch name {
	case "isDefaultQuiet":
		return pathLog, "DefaultIsQuiet"
	case "isQuiet":
		return pathLog, "IsQuiet"
	case "writeLog":
		return pathLog, "Write"
	case "formatV", "formatPlus":
		return pathErrors, name
	case "logTime":
		return pathTime, "LogTime"
	default:
		return "", ""
	}
}

// callLog translates the call of a function without a body in the replacement of a package with
// loggers, if name is that of one that is translated here.
func (c *compiler) callLog(cur *run, call *ssa.Call, name string) (string, bool) {
	arg := func() string { return c.operand(cur, call.Call.Args[0], c.pos(call)) }

	if is := loggedTypes(name); is != nil {
		return c.bind(cur, call, c.uses.holds(arg(), is)), true
	}

	switch name {
	case "isHeard":
		return c.bind(cur, call, boolean(c.pkg.heard)), true
	case "appendsText":
		return c.bind(cur, call, boolean(c.pkg.appendsText())), true
	case "appendsJSON":
		return c.bind(cur, call, boolean(c.pkg.appendsJSON())), true
	case "isNil":
		val := arg()

		return c.bind(cur, call, fmt.Sprintf(`(%s /\ %s[2] = 0)`, c.uses.holds(val, isPointer), val)), true
	case "bytesIn":
		return c.bind(cur, call, arg()+"[2]"), true
	default:
		return "", false
	}
}

// loggedTypes returns which types a function of those replacements asks about, or nil.
func loggedTypes(name string) func(types.Type) bool {
	switch name {
	case "marshalsTo":
		return marshalsTo
	case "isBytes":
		return func(typ types.Type) bool { return isSlice(typ) && kindOf(sliceType(typ).Elem()) == reflect.Uint8 }
	case "isFlat":
		return func(typ types.Type) bool { return isFlat(typ, append(formatMethods(), "AppendText", "MarshalText")) }
	case "isFlatJSON":
		return func(typ types.Type) bool {
			return isFlat(typ, []string{"AppendText", "MarshalText", "MarshalJSON", marshalTo, "IsZero"})
		}
	default:
		return nil
	}
}

// appendsText reports whether the handler for text of this version of Go calls AppendText.
func (p *Package) appendsText() bool {
	const first = "go1.27"

	return version.Compare(p.ssa.Prog.ImportedPackage(pathSlog).Pkg.GoVersion(), first) >= 0
}

// appendsJSON reports whether package json is made from its second version, which calls
// AppendText and MarshalJSONTo.
func (p *Package) appendsJSON() bool {
	return slices.ContainsFunc(p.ssa.Prog.ImportedPackage(pathJSON).Pkg.Imports(), func(pkg *types.Package) bool {
		return pkg.Path() == pathJSON+"/v2"
	})
}

// isFlat reports whether nobody can notice that a program makes a text of a value of type typ, for
// which it calls such methods: there are none, and there is no other memory to read.
func isFlat(typ types.Type, methods []string) bool {
	if hasAnyOf(types.NewPointer(typ), methods) {
		return false
	}

	switch under := typ.Underlying().(type) {
	case *types.Basic:
		return under.Kind() != types.UnsafePointer
	case *types.Array:
		return isFlat(under.Elem(), methods)
	case *types.Struct:
		for field := range under.Fields() {
			if !isFlat(field.Type(), methods) {
				return false
			}
		}

		return true
	default:
		return false
	}
}

const marshalTo = "MarshalJSONTo"

// marshalsTo reports whether values of type typ have the method MarshalJSONTo.
func marshalsTo(typ types.Type) bool {
	return hasAnyOf(typ, []string{marshalTo})
}
