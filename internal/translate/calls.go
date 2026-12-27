package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
	"unicode"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// The standard library implements errors.As and the functions of fmt with reflection.
// Here, each call of them gets a function of its own, written for the types at
// that call and added to the replacement of package errors. So do the calls of the
// generic functions of package sync, in its replacement.

// userTypes is the import path of the names for the types at the calls.
const userTypes = "user"

// generated is the function for a call, or why there is none.
// If that is because of a package that is not followed, needs is its path.
type generated struct{ pkg, name, why, needs string }

type generator struct {
	pkgs  []*packages.Package
	pkg   *packages.Package // of the current call
	needs string            // for the current call
	types *types.Package    // has an alias for each type that the source needs
	calls map[token.Pos]generated
	src   map[string]*strings.Builder // by package
}

func newGenerator(pkgs []*packages.Package) *generator {
	g := &generator{pkgs: pkgs, types: types.NewPackage(userTypes, userTypes), calls: map[token.Pos]generated{},
		src: map[string]*strings.Builder{"errors": {}, "sync": {}}}
	for _, pkg := range pkgs {
		g.pkg = pkg
		g.addCalls()
	}
	g.types.MarkComplete()
	return g
}

func (g *generator) addCalls() {
	pkg := g.pkg
	for _, file := range pkg.Syntax {
		for _, decl := range file.Decls {
			generic := false
			if fd, ok := decl.(*ast.FuncDecl); ok {
				sig := pkg.TypesInfo.Defs[fd.Name].Type().(*types.Signature)
				generic = sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0
			}
			ast.Inspect(decl, func(n ast.Node) bool {
				if call, ok := n.(*ast.CallExpr); ok {
					g.call(call, generic)
				}
				return true
			})
		}
	}
}

// source returns the generated file of a package.
func (g *generator) source(pkg string) string {
	head := "package " + pkg + "\n\n"
	if g.types.Scope().Len() > 0 {
		head += fmt.Sprintf("import %q\n\nvar _ %s.T1\n\n", userTypes, userTypes)
	}
	return head + g.src[pkg].String()
}

func (g *generator) call(call *ast.CallExpr, generic bool) {
	fn, ok := typeutil.Callee(g.pkg.TypesInfo, call).(*types.Func)
	if !ok {
		return
	}
	pkg, name, why := "errors", fmt.Sprintf("call%d", len(g.calls)+1), ""
	g.needs = ""
	switch fn.FullName() {
	case "errors.As":
		why = g.as(name, call, generic)
	case "errors.AsType":
		why = g.asType(name, call, generic)
	case "fmt.Errorf":
		why = g.formatted(name, call, generic, "vdstTw")
	case "fmt.Sprintf":
		why = g.formatted(name, call, generic, "vdstT")
	case "sync.OnceValue", "sync.OnceValues":
		pkg = "sync"
		why = g.once(name, call, generic)
	default:
		return
	}
	if why != "" {
		why = fn.FullName() + " with " + why
	}
	g.calls[call.Lparen] = generated{pkg, name, why, g.needs}
}

// alias returns a name for t in the generated file.
func (g *generator) alias(t types.Type) string {
	obj := types.NewTypeName(token.NoPos, g.types, fmt.Sprintf("T%d", g.types.Scope().Len()+1), nil)
	types.NewAlias(obj, t)
	g.types.Scope().Insert(obj)
	return userTypes + "." + obj.Name()
}

func (g *generator) as(name string, call *ast.CallExpr, generic bool) string {
	if len(call.Args) != 2 {
		return "the results of a call"
	}
	t := g.pkg.TypesInfo.TypeOf(call.Args[1])
	ptr, ok := t.Underlying().(*types.Pointer)
	if generic && !hasNoTypeParams(t) {
		return "a type that may depend on a type parameter"
	}
	if !ok || !types.IsInterface(ptr.Elem()) && !isError(ptr.Elem()) {
		return "a target of type " + shortType(t)
	}
	fmt.Fprintf(g.src["errors"], "func %s(err error, target any) bool {\n\tt, _ := target.(*%s)\n\treturn as(err, t)\n}\n\n", name, g.alias(ptr.Elem()))
	return ""
}

func (g *generator) asType(name string, call *ast.CallExpr, generic bool) string {
	t := g.pkg.TypesInfo.TypeOf(call).(*types.Tuple).At(0).Type()
	if generic && !hasNoTypeParams(t) {
		return "a type that may depend on a type parameter"
	}
	alias := g.alias(t)
	fmt.Fprintf(g.src["errors"], "func %s(err error) (%s, bool) { return asType[%s](err) }\n\n", name, alias, alias)
	return ""
}

// once writes a function that does what sync.OnceValue or OnceValues does.
func (g *generator) once(name string, call *ast.CallExpr, generic bool) string {
	var results, vars []string
	for v := range g.pkg.TypesInfo.TypeOf(call).(*types.Signature).Results().Variables() {
		if generic && !hasNoTypeParams(v.Type()) {
			return "a type that may depend on a type parameter"
		}
		results = append(results, g.alias(v.Type()))
		vars = append(vars, fmt.Sprintf("v%d", len(vars)+1))
	}
	typ, vals := "func() ("+strings.Join(results, ", ")+")", strings.Join(vars, ", ")
	fmt.Fprintf(g.src["sync"], "func %s(f %s) %s {\n", name, typ, typ)
	for i, v := range vars {
		fmt.Fprintf(g.src["sync"], "\tvar %s %s\n", v, results[i])
	}
	fmt.Fprintf(g.src["sync"], "\tonce := OnceFunc(func() { %s = f() })\n\treturn %s {\n\t\tonce()\n\t\treturn %s\n\t}\n}\n\n", vals, typ, vals)
	return ""
}

// formatted writes a function that takes the arguments after the format. It
// returns an error if verbs, the supported ones, has w, and otherwise a string.
func (g *generator) formatted(name string, call *ast.CallExpr, generic bool, verbs string) string {
	if call.Ellipsis.IsValid() {
		return "arguments in a slice"
	}
	format := g.pkg.TypesInfo.Types[call.Args[0]].Value
	if format == nil {
		return "a format that is not constant"
	}
	args := call.Args[1:]
	var params, text, wrapped []string
	var body strings.Builder
	n, rest := 0, constant.StringVal(format)
	for {
		literal, after, found := strings.Cut(rest, "%")
		text = append(text, strconv.Quote(literal))
		if !found {
			break
		}
		if after == "" {
			return "% at the end of the format"
		}
		verb := after[0]
		rest = after[1:]
		if verb == '%' {
			text = append(text, `"%"`)
			continue
		}
		if !strings.ContainsRune(verbs, rune(verb)) {
			return fmt.Sprintf("%%%c in the format", verb)
		}
		n++
		if n > len(args) {
			break
		}
		if verb == 'T' {
			params = append(params, fmt.Sprintf("a%d any", n))
			text = append(text, fmt.Sprintf("typeName(a%d)", n))
			continue
		}
		t := g.pkg.TypesInfo.TypeOf(args[n-1])
		if generic && !hasNoTypeParams(t) {
			return "a type that may depend on a type parameter"
		}
		if types.IsInterface(t) && !isError(t) && (verb == 'v' || verb == 's') {
			if g.hasFormatter() {
				return fmt.Sprintf("%%%c for a value that may format itself", verb)
			}
			params = append(params, fmt.Sprintf("a%d any", n))
			text = append(text, fmt.Sprintf("format%c(a%d)", unicode.ToUpper(rune(verb)), n))
			continue
		}
		v := fmt.Sprintf("v%d", n)
		typ, expr, ok := g.format(verb, t, v)
		if !ok {
			return fmt.Sprintf("%%%c for a value of type %s", verb, shortType(t))
		}
		params = append(params, fmt.Sprintf("a%d any", n))
		fmt.Fprintf(&body, "\t%s, _ := a%d.(%s)\n", v, n, typ)
		switch {
		case isBool(t):
			fmt.Fprintf(&body, "\ts%d := \"false\"\n\tif %s {\n\t\ts%d = \"true\"\n\t}\n", n, v, n)
			expr = fmt.Sprintf("s%d", n)
		case strings.HasSuffix(expr, "()"): // a method
			none := "<nil>"
			if verb != 'v' {
				none = fmt.Sprintf("%%!%c(<nil>)", verb)
			}
			fmt.Fprintf(&body, "\ts%d := %q\n\tif %s != nil {\n\t\ts%d = %s\n\t}\n", n, none, v, n, expr)
			expr = fmt.Sprintf("s%d", n)
		}
		text = append(text, expr)
		if verb == 'w' {
			wrapped = append(wrapped, v)
		}
	}
	if n != len(args) {
		return "arguments that do not match the format"
	}
	typ, result := "error", "&errorString{text}"
	switch {
	case !strings.Contains(verbs, "w"):
		typ, result = "string", "text"
	case len(wrapped) == 1:
		result = fmt.Sprintf("&wrapError{text, %s}", wrapped[0])
	case len(wrapped) > 1:
		result = fmt.Sprintf("&wrapErrors{text, notNil([]error{%s})}", strings.Join(wrapped, ", "))
	}
	fmt.Fprintf(g.src["errors"], "func %s(%s) %s {\n%s\ttext := %s\n\treturn %s\n}\n\n",
		name, strings.Join(params, ", "), typ, body.String(), strings.Join(text, " + "), result)
	return ""
}

// digits returns an expression for the text of the number v of type t.
func digits(v string, t types.Type) string {
	if isUnsigned(t) {
		return "utoa(uint64(" + v + "))"
	}
	return "itoa(int(" + v + "))"
}

// format returns how the generated code formats a value v of type t: the type
// that it needs v to have, and an expression for the text. Unlike in Go, a
// panic in the method of an argument ends the program.
func (g *generator) format(verb byte, t types.Type, v string) (typ, expr string, ok bool) {
	if verb == 'd' {
		return g.alias(t), digits(v, t), isNumber(t)
	}
	if verb == 't' {
		return g.alias(t), v, isBool(t)
	}
	if isError(t) {
		return "error", v + ".Error()", g.known(t, "Error")
	}
	if verb == 'w' || types.IsInterface(t) {
		return "", "", false
	}
	if hasMethod(t, "String", types.Typ[types.String]) {
		return "interface{ String() string }", v + ".String()", g.known(t, "String")
	}
	switch {
	case verb == 'v' && isNumber(t):
		return g.alias(t), digits(v, t), true
	case verb == 'v' && isBool(t):
		return g.alias(t), v, true
	}
	return g.alias(t), "string(" + v + ")", isString(t)
}

// known reports whether formatting a value of type t only runs its method name,
// and that is a method of a followed package.
func (g *generator) known(t types.Type, name string) bool {
	method, _, _ := types.LookupFieldOrMethod(t, false, g.pkg.Types, name)
	if pkg := method.Pkg(); pkg != nil && !slices.ContainsFunc(g.pkgs, func(p *packages.Package) bool { return p.Types == pkg }) {
		g.needs = pkg.Path()
		return false
	}
	return !g.hasFormatter()
}

// hasFormatter reports whether there is a type with a Format method. Its values,
// which any interface may hold, format themselves.
func (g *generator) hasFormatter() bool {
	formatter := g.pkg.Imports["fmt"].Types.Scope().Lookup("Formatter").Type().Underlying().(*types.Interface)
	for _, pkg := range g.pkgs {
		for _, obj := range pkg.TypesInfo.Defs {
			if tn, ok := obj.(*types.TypeName); ok && !types.IsInterface(tn.Type()) &&
				(types.Implements(tn.Type(), formatter) || types.Implements(types.NewPointer(tn.Type()), formatter)) {
				return true
			}
		}
	}
	return false
}

func isError(t types.Type) bool {
	return types.Implements(t, types.Universe.Lookup("error").Type().Underlying().(*types.Interface))
}

// hasMethod reports whether t has a method without parameters that returns a
// result.
func hasMethod(t types.Type, name string, result types.Type) bool {
	sel := types.NewMethodSet(t).Lookup(nil, name)
	if sel == nil {
		return false
	}
	sig := sel.Type().(*types.Signature)
	return sig.Params().Len() == 0 && sig.Results().Len() == 1 && types.Identical(sig.Results().At(0).Type(), result)
}

// hasNoTypeParams reports whether t, in a generic function, surely does not
// depend on the function's type parameters.
func hasNoTypeParams(t types.Type) bool {
	switch t := types.Unalias(t).(type) {
	case *types.Basic:
		return true
	case *types.Pointer:
		return hasNoTypeParams(t.Elem())
	case *types.Interface:
		return t.Empty()
	case *types.Named: // a local type may use them without saying so
		pkg := t.Obj().Pkg()
		return t.TypeArgs().Len() == 0 && (pkg == nil || t.Obj().Parent() == pkg.Scope())
	}
	return false
}

func shortType(t types.Type) string {
	return types.TypeString(t, func(*types.Package) string { return "" })
}

// callee returns the function to translate for a call of a known function, or
// nil. If the call is not supported, why says so.
func (p *Package) callee(call *ssa.CallCommon) (fn *ssa.Function, why string) {
	if b, ok := call.Value.(*ssa.Builtin); ok && b.Name() == "panic" { // in a go or defer statement
		return p.shims["errors"].Func("panics"), ""
	}
	fn = call.StaticCallee()
	if fn == nil {
		return nil, ""
	}
	if g, ok := p.calls[call.Pos()]; ok {
		if g.why != "" {
			return fn, g.why
		}
		return p.shims[g.pkg].Func(g.name), ""
	}
	return p.function(fn), ""
}

// isFormat reports whether call is one that formatted handles.
func isFormat(call *ssa.CallCommon) bool {
	fn := call.StaticCallee()
	return fn != nil && (fn.String() == "fmt.Errorf" || fn.String() == "fmt.Sprintf")
}

// arguments returns what call passes to the function that callee returns.
func (c *compiler) arguments(call *ssa.CallCommon, pos token.Pos) []ssa.Value {
	if !isFormat(call) {
		return call.Args
	}
	if k, ok := call.Args[1].(*ssa.Const); ok && k.IsNil() {
		return nil
	}
	args := spreadOf(call.Args[1])
	if args == nil {
		c.unsupported(pos, "%s in a go or defer statement", call.StaticCallee())
	}
	return args
}
