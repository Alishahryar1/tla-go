package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// A call of fmt gets a function that puts the text together from its arguments.
//
// Nobody in the program can see what it prints to the terminal. So if the results of
// such a call are not used either, its function only does what others may notice: it
// reads the variables that fmt reads and calls the methods that fmt calls. That also
// takes fewer steps.
//
// The functions here know what is common. For everything else, they call fmt.Sprintf or
// fmt.Errorf as they are in Go, which can format any value with package reflect.

const pathFmt = "fmt"

// ofFmt returns the name of the function of package fmt that a function of the replacement of
// package errors stands for, or "".
func ofFmt(function *ssa.Function) string {
	if !isShim(function) || function.Pkg.Pkg.Path() != shimPath+pathErrors {
		return ""
	}

	switch function.Name() {
	case anyText:
		return "Sprintf"
	case anyError:
		return "Errorf"
	default:
		return ""
	}
}

const (
	anyText  = "anyText"
	anyError = "anyError"
)

// formatCall is what a function of package fmt or log does.
type formatCall struct {
	logs    bool   // whether it is one of package log
	exits   bool   // whether it ends the program
	method  bool   // whether it is a method of a Logger
	panics  bool   // whether it panics with the text
	writer  bool   // whether its first argument is a writer
	format  bool   // whether it has a format
	line    bool   // whether it ends the line
	returns string // an error, a string, or what a writer does
}

const (
	returnsError  = "error"
	returnsString = "string"
	returnsCount  = "(int, error)"
)

// printing has the names of the functions that print, or return what they would print.
var printing = regexp.MustCompile(`^fmt\.(P|Fp|Sp)rint(f|ln|)$`)

// logging has those of package log.
var logging = regexp.MustCompile(`^(log|\(\*log\.Logger\))\.(Print|Panic|Fatal)(f|ln|)$`)

// formatOf returns what function does if that is to format text.
func formatOf(function *types.Func) (formatCall, bool) {
	var form formatCall

	name := function.FullName()
	if name == "fmt.Errorf" {
		form.format, form.returns = true, returnsError

		return form, true
	}

	if parts := logging.FindStringSubmatch(name); parts != nil {
		form.logs, form.method, form.panics = true, parts[1] != "log", parts[2] == "Panic"
		form.exits = parts[2] == "Fatal"
		form.format, form.line = parts[3] == "f", parts[3] == "ln"

		return form, true
	}

	parts := printing.FindStringSubmatch(name)
	if parts == nil {
		return form, false
	}

	form.writer, form.format, form.line = parts[1] == "Fp", parts[2] == "f", parts[2] == "ln"

	form.returns = returnsCount
	if parts[1] == "Sp" {
		form.returns = returnsString
	}

	return form, true
}

// takesSlice reports whether call prints what is in a slice, which a function that is the
// same for all such calls does.
func (f formatCall) takesSlice(call *ast.CallExpr) bool {
	return f.logs && !f.panics && call.Ellipsis.IsValid()
}

// isSilent reports whether nobody can see the text, given the writer, if there is one
// other than the terminal, and whether the results are ignored.
func (f formatCall) isSilent(writer string, ignored bool) bool {
	return f.logs && !f.panics || f.returns == returnsCount && writer == "" && ignored
}

// formatIn returns what call does if that is to format text.
func formatIn(call *ssa.CallCommon) (formatCall, bool) {
	if function := call.StaticCallee(); function != nil {
		if object, ok := function.Object().(*types.Func); ok {
			return formatOf(object)
		}
	}

	var none formatCall

	return none, false
}

// arguments returns what call passes to the function that callee returns.
func (c *compiler) arguments(call *ssa.CallCommon, pos token.Pos) []ssa.Value {
	form, formats := formatIn(call)

	single, ok := c.pkg.calls[call.Pos()]
	if !ok || !formats {
		return call.Args
	}

	args := form.receiver(call)

	last := call.Args[len(call.Args)-1]

	if single.format {
		args = append(args, call.Args[len(call.Args)-2])
	}

	if single.slice {
		return append(args, last)
	}

	if known, ok := last.(*ssa.Const); ok && known.IsNil() {
		return args
	}

	spread := spreadOf(last)
	if spread == nil {
		c.unsupportedf(pos, "these arguments of %s", call.StaticCallee())
	}

	if function, _ := c.pkg.callee(call); function != nil && isPrinter(function) {
		c.leaveOutPrivate(spread)
	}

	return append(args, spread...)
}

// receiver returns the logger or writer that call has, unless that is the terminal.
func (f formatCall) receiver(call *ssa.CallCommon) []ssa.Value {
	if f.method || f.writer && !isTerminal(call.Args[0]) {
		return call.Args[:1:1]
	}

	return nil
}

// leaveOutPrivate replaces the arguments of a function that prints by nil if nobody
// can notice that it reads them.
func (c *compiler) leaveOutPrivate(args []ssa.Value) {
	for index, val := range args {
		if boxed, ok := val.(*ssa.MakeInterface); ok && isPlain(boxed.X.Type()) && c.private(boxed.X) {
			args[index] = ssa.NewConst(nil, boxed.Type())
		}
	}
}

// isPrinted reports whether functions of fmt that format boxed are all that uses it.
func isPrinted(boxed *ssa.MakeInterface) bool {
	for _, use := range usesOf(boxed) {
		array := spreadWith(use)
		if array == nil || !slices.ContainsFunc(*array.Referrers(), isFormatted) {
			return false
		}
	}

	return true
}

// spreadWith returns the array for a variadic call that use sets an element of, if any.
func spreadWith(use ssa.Instruction) *ssa.Alloc {
	store, isStore := use.(*ssa.Store)
	if !isStore {
		return nil
	}

	addr, isElem := store.Addr.(*ssa.IndexAddr)
	if !isElem {
		return nil
	}

	array, isAlloc := addr.X.(*ssa.Alloc)
	if !isAlloc || !isSpread(array) {
		return nil
	}

	return array
}

// isFormatted reports whether use passes the arguments of a call to a function of fmt.
func isFormatted(use ssa.Instruction) bool {
	sliced, ok := use.(*ssa.Slice)
	if !ok || spreadOf(sliced) == nil {
		return false
	}

	return !slices.ContainsFunc(usesOf(sliced), func(use ssa.Instruction) bool {
		call, isCall := use.(ssa.CallInstruction)
		if !isCall {
			return true
		}

		_, formats := formatIn(call.Common())

		return !formats
	})
}

// isPlain reports whether typ refers to memory that fmt only reads: it calls no
// methods to show it, and does not go on to other memory. If no other goroutine
// knows that memory, nobody can notice that a program prints it.
func isPlain(typ types.Type) bool {
	if formatsItself(typ) {
		return false
	}

	switch under := typ.Underlying().(type) {
	case *types.Pointer:
		return hasOnlyValues(under.Elem())
	case *types.Slice:
		return hasOnlyValues(under.Elem())
	case *types.Map:
		return hasOnlyValues(under.Key()) && hasOnlyValues(under.Elem())
	default:
		return false
	}
}

func hasOnlyValues(typ types.Type) bool {
	if formatsItself(typ) {
		return false
	}

	switch under := typ.Underlying().(type) {
	case *types.Basic, *types.Chan, *types.Signature, *types.Pointer:
		return true
	case *types.Array:
		return hasOnlyValues(under.Elem())
	case *types.Struct:
		for field := range under.Fields() {
			if !hasOnlyValues(field.Type()) {
				return false
			}
		}

		return !isMutex(typ)
	default:
		return false
	}
}

// formatsItself reports whether fmt may call methods of a value.
func formatsItself(typ types.Type) bool {
	return hasAnyOf(typ, formatMethods())
}

func formatMethods() []string { return []string{"Error", stringMethod, "GoString", methodFormat} }

// hasAnyOf reports whether values of type typ have a method with one of these names.
func hasAnyOf(typ types.Type, names []string) bool {
	methods := types.NewMethodSet(typ)

	return slices.ContainsFunc(names, func(name string) bool { return methods.Lookup(nil, name) != nil })
}

// isTerminal reports whether val is os.Stdout or os.Stderr as the writer of a call of
// fmt. The function for the call does not get it.
func isTerminal(val ssa.Value) bool {
	boxed, ok := val.(*ssa.MakeInterface)
	if !ok || !loadsTerminal(boxed.X) {
		return false
	}

	for _, use := range usesOf(boxed) {
		call, isCall := use.(ssa.CallInstruction)
		if !isCall {
			return false
		}

		form, _ := formatIn(call.Common())
		if !form.writer || call.Common().Args[0] != val {
			return false
		}
	}

	return true
}

// usesOf returns the instructions that use val, without those for debuggers.
func usesOf(val ssa.Value) []ssa.Instruction {
	return slices.DeleteFunc(slices.Clone(*val.Referrers()), func(use ssa.Instruction) bool {
		_, ok := use.(*ssa.DebugRef)

		return ok
	})
}

// loadsTerminal reports whether val is the value of os.Stdout or os.Stderr.
func loadsTerminal(val ssa.Value) bool {
	load, isOp := val.(*ssa.UnOp)
	if !isOp || load.Op != token.MUL {
		return false
	}

	global, isGlobal := load.X.(*ssa.Global)

	return isGlobal && isTerminalVar(global.Object())
}

func isTerminalVar(object types.Object) bool {
	return object != nil && object.Pkg() != nil && object.Pkg().Path() == "os" &&
		(object.Name() == "Stdout" || object.Name() == "Stderr")
}

// onlyPrints reports whether instr gets such a writer for calls of fmt.
func onlyPrints(instr ssa.Instruction) bool {
	switch inst := instr.(type) {
	case *ssa.MakeInterface:
		return isTerminal(inst)
	case *ssa.UnOp:
		if !loadsTerminal(inst) {
			return false
		}

		for _, use := range usesOf(inst) {
			if boxed, ok := use.(*ssa.MakeInterface); !ok || !isTerminal(boxed) {
				return false
			}
		}

		return true
	default:
		return false
	}
}

// ignoredCall returns the call in node whose results node ignores, if any.
func ignoredCall(node ast.Node) *ast.CallExpr {
	var call *ast.CallExpr

	switch node := node.(type) {
	case *ast.ExprStmt:
		call, _ = ast.Unparen(node.X).(*ast.CallExpr)
	case *ast.DeferStmt:
		call = node.Call
	case *ast.GoStmt:
		call = node.Call
	case *ast.AssignStmt:
		for _, target := range node.Lhs {
			if name, ok := target.(*ast.Ident); !ok || name.Name != "_" {
				return nil
			}
		}

		call, _ = ast.Unparen(node.Rhs[0]).(*ast.CallExpr)
	}

	return call
}

// formatter is a function in the making that takes the arguments that are formatted.
type formatter struct {
	*generator

	req     *request
	call    formatCall
	silent  bool // whether nobody can see the text
	args    []ast.Expr
	next    int // the argument whose turn it is
	params  []string
	text    []string        // expressions for the parts of the text
	wrapped []string        // the arguments for w
	body    strings.Builder // what comes before the text
}

func (g *generator) formatter(req *request, call formatCall) *formatter {
	out := new(formatter)
	out.generator, out.req, out.call, out.args = g, req, call, req.call.Args

	return out
}

// callFormat writes a function that does what a call of package fmt does.
func (g *generator) callFormat(req *request, call formatCall) {
	if call.logs && g.heard {
		g.callLogger(req, call)

		return
	}

	out := g.formatter(req, call)

	writer := ""

	if call.writer {
		writer = out.addWriter()
	}

	if call.method {
		out.addLogger()
	}

	out.silent = call.isSilent(writer, g.ignored[req.call])

	out.addText()

	if out.silent {
		req.name = printer + req.name
	}

	fmt.Fprintf(g.src[pathErrors], "func %s(%s) %s {\n%s%s}\n\n",
		req.name, strings.Join(out.params, ", "), call.returns, out.body.String(), out.result(writer))
}

// addText adds what is formatted.
func (f *formatter) addText() {
	switch {
	case f.isWhole():
		f.addWhole()
	case f.call.format:
		f.addFormat()
	default:
		f.addValues()
	}
}

// addWriter adds the writer and returns an expression for it, or "" for the terminal.
func (f *formatter) addWriter() string {
	arg := ast.Unparen(f.args[0])
	f.args = f.args[1:]

	switch name := arg.(type) {
	case *ast.SelectorExpr:
		if isTerminalVar(f.pkg.TypesInfo.Uses[name.Sel]) {
			return ""
		}
	case *ast.Ident:
		if isTerminalVar(f.pkg.TypesInfo.Uses[name]) {
			return ""
		}
	}

	typ := f.pkg.TypesInfo.TypeOf(arg)
	f.params = append(f.params, "w interface{ Write([]byte) (int, error) }")

	// Calling the method of a known type leaves nothing to choose from.
	if !types.IsInterface(typ) && f.req.knows(typ) {
		fmt.Fprintf(&f.body, "\tto, _ := w.(%s)\n", f.alias(typ))

		return "to"
	}

	return "w"
}

// addLogger adds the logger, which must not be nil.
func (f *formatter) addLogger() {
	method := as[types.Func](typeutil.Callee(f.pkg.TypesInfo, f.req.call))
	f.params = append(f.params, "l "+f.alias(method.Signature().Recv().Type()))
	f.body.WriteString("\tif l == nil {\n\t\tvar none *int\n\t\t_ = *none\n\t}\n")
}

// result returns the end of the function, given its writer.
func (f *formatter) result(writer string) string {
	switch {
	case f.call.exits:
		return "\tExit(1)\n"
	case f.silent && f.call.logs:
		return ""
	case f.silent:
		return "\treturn 0, nil\n"
	}

	text := "\ttext := " + strings.Join(append([]string{`""`}, f.text...), " + ") + "\n"

	switch {
	case f.call.panics:
		return text + "\tpanic(text)\n"
	case f.call.returns == returnsString:
		return text + "\treturn text\n"
	case f.call.returns == returnsError:
		return text + f.resultError()
	case writer == "":
		return text + "\treturn len(text), nil\n"
	default:
		return text + fmt.Sprintf("\treturn %s.Write([]byte(text))\n", writer)
	}
}

// resultError returns the statement that returns the error with the text.
func (f *formatter) resultError() string {
	if f.req.format {
		return "\treturn errorWith(text, wrapped)\n"
	}

	switch len(f.wrapped) {
	case 0:
		return "\treturn &errorString{text}\n"
	case 1:
		return fmt.Sprintf("\treturn &wrapError{text, %s}\n", f.wrapped[0])
	default:
		return fmt.Sprintf("\treturn &wrapErrors{text, atomicNotNil([]error{%s})}\n", strings.Join(f.wrapped, ", "))
	}
}

// addValues adds arguments without a format. Like Go, it puts a space between two of
// them if none is a string, or if they are a line.
func (f *formatter) addValues() {
	for index := range f.args {
		if index > 0 && !f.silent {
			f.addSpace(index)
		}

		f.addArg("v")
	}

	if f.call.line {
		f.text = append(f.text, `"\n"`)
	}
}

// addSpace adds the space between an argument and the one before it.
func (f *formatter) addSpace(index int) {
	left, right := f.pkg.TypesInfo.TypeOf(f.args[index-1]), f.pkg.TypesInfo.TypeOf(f.args[index])

	switch {
	case f.call.line:
		f.text = append(f.text, `" "`)
	case isString(left) || isString(right):
	case types.IsInterface(left) || types.IsInterface(right) || isTypeParam(left) || isTypeParam(right):
		f.text = append(f.text, fmt.Sprintf("spaceBetween(a%d, a%d)", index, index+1))
	default:
		f.text = append(f.text, `" "`)
	}
}

// verbs are what a format has for values: flags, a width, a precision and a letter.
var verbs = regexp.MustCompile(`^([-+# 0]*)([0-9]*|\*)(\.(?:[0-9]*|\*))?([a-zA-Z%])`)

// addFormat adds the text of the format and its arguments.
func (f *formatter) addFormat() {
	known := f.pkg.TypesInfo.Types[f.args[0]].Value
	f.args = f.args[1:]

	if known == nil { // nobody sees the text
		f.addValues()

		return
	}

	f.addVerbs(constant.StringVal(known))
}

// isWhole reports whether only the running program knows the format, or how many arguments
// there are, and that matters.
func (f *formatter) isWhole() bool {
	if f.req.call.Ellipsis.IsValid() || !f.call.format {
		return f.req.call.Ellipsis.IsValid()
	}

	format := f.pkg.TypesInfo.Types[f.args[0]].Value
	if format == nil {
		return !f.silent || f.call.returns == returnsString
	}

	return !fits(constant.StringVal(format), len(f.args)-1)
}

// fits reports whether a format has only usual verbs and one for each of num arguments.
func fits(format string, num int) bool {
	for {
		_, after, found := strings.Cut(format, "%")
		if !found {
			return num == 0
		}

		parts := verbs.FindStringSubmatch(after)
		if parts == nil {
			return false
		}

		if format = after[len(parts[0]):]; parts[0] != "%" {
			num -= 1 + strings.Count(parts[0], "*")
		}

		if num < 0 || (parts[4] == "%" || parts[4] == "w") && len(parts[0]) > 1 {
			return false
		}
	}
}

// addWhole adds code that goes through the format and the arguments as Go does. It gets the
// arguments in a slice, or else puts them in one, since a call only has an array for them if
// something else uses that too.
func (f *formatter) addWhole() {
	if f.call.format {
		f.req.format, f.args = true, f.args[1:]
		f.params = append(f.params, "f string")
	}

	if f.req.call.Ellipsis.IsValid() {
		f.req.slice = true
		f.params = append(f.params, "args []any")
	} else {
		names := make([]string, len(f.args))
		for i := range f.args {
			names[i] = f.addParam()
		}

		fmt.Fprintf(&f.body, "\targs := []any{%s}\n", strings.Join(names, ", "))
	}

	f.addWholeText()
}

func (f *formatter) addWholeText() {
	switch {
	case f.silent && f.call.format:
		f.body.WriteString("\tprint_Format(f, args)\n")
	case f.silent:
		f.body.WriteString("\tPrint_All(args)\n")
	case f.call.returns == returnsError:
		f.body.WriteString("\tprint_Elems(args)\n\tif isUnusual(f) {\n\t\treturn anyError(f, args...)\n\t}\n")
		f.body.WriteString("\tshown, wrapped := format(f, args, true)\n")
		f.text = []string{"shown"}
	case f.call.format:
		f.body.WriteString("\tprint_Elems(args)\n\tshown := formatAll(f, args)\n")
		f.text = []string{"shown"}
	case f.call.line:
		f.body.WriteString("\tprint_Elems(args)\n")
		f.text = []string{"sprintln(args)"}
	default:
		f.body.WriteString("\tprint_Elems(args)\n")
		f.text = []string{"sprint(args)"}
	}
}

// addVerbs does it for a known format, which fits the arguments.
func (f *formatter) addVerbs(format string) {
	for {
		literal, after, found := strings.Cut(format, "%")
		f.text = append(f.text, strconv.Quote(literal))

		if !found {
			return
		}

		verb := verbs.FindString(after)
		format = after[len(verb):]

		if verb == "%" {
			f.text = append(f.text, `"%"`)
		} else {
			f.addVerb(verb)
		}
	}
}

// printer starts the names of the functions that print to the terminal.
const printer = "print_"

// isLook reports whether function is one of a replacement that reads all elements of a slice.
func isLook(function *ssa.Function) bool {
	if isReflectCall(function, readCellsCall) {
		return true
	}

	origin := function.Origin()

	return origin != nil && isShim(origin) && origin.Name() == "look"
}

// isPrintedTime reports whether call only makes the text of a time for the terminal, where the
// program cannot see it. A loop that prints the time would never come back to an earlier state.
func (p *Package) isPrintedTime(call *ssa.Call) bool {
	return slices.Contains([]string{methodFormat, stringMethod}, timeMethod(call)) && p.onlyPrinted(call)
}

// onlyPrinted reports whether the program does nothing with val, a text, but print it.
func (p *Package) onlyPrinted(val ssa.Value) bool {
	return !slices.ContainsFunc(usesOf(val), func(use ssa.Instruction) bool {
		switch use := use.(type) {
		case *ssa.BinOp:
			return use.Op != token.ADD || !p.onlyPrinted(use)
		case *ssa.MakeInterface:
			return !p.onlyPrinted(use)
		case *ssa.Store:
			return !p.isPrinted(use)
		default:
			return true
		}
	})
}

// isPrinted reports whether store puts an argument in the slice for a call that prints it.
func (p *Package) isPrinted(store *ssa.Store) bool {
	addr, isAddr := store.Addr.(*ssa.IndexAddr)
	if !isAddr {
		return false
	}

	array, isArray := addr.X.(*ssa.Alloc)
	if !isArray || !isSpread(array) {
		return false
	}

	for _, use := range usesOf(array) {
		if sliced, ok := use.(*ssa.Slice); ok && !p.onlyForPrinters(sliced) {
			return false
		}
	}

	return true
}

// onlyForPrinters reports whether all uses of args are calls that print to the terminal.
func (p *Package) onlyForPrinters(args *ssa.Slice) bool {
	return !slices.ContainsFunc(usesOf(args), func(use ssa.Instruction) bool {
		call, ok := use.(ssa.CallInstruction)
		if !ok {
			return true
		}

		function, _ := p.callee(call.Common())

		return function == nil || !isPrinter(function)
	})
}

func isPrinter(function *ssa.Function) bool {
	return isShim(function) && strings.HasPrefix(function.Name(), printer)
}

// goSyntax is the verb that shows values as they look in Go code.
const goSyntax = "#v"

// addVerb adds the next argument, with those for its width and precision.
func (f *formatter) addVerb(verb string) {
	num := strings.Count(verb, "*")
	if num == 0 {
		f.addArg(verb)

		return
	}

	params := make([]string, num, num+1)
	for i := range params {
		params[i] = f.addParam()
	}

	if f.silent { // these change nothing that others may notice
		f.addArg(strings.ReplaceAll(verb, "*", ""))
	} else {
		f.addAny(verb, strings.Join(append(params, f.addParam()), ", "))
	}
}

// addAny adds what fmt itself shows of the arguments called params.
func (f *formatter) addAny(verb, params string) {
	name := fmt.Sprintf("s%d", f.next)
	fmt.Fprintf(&f.body, "\t%s := %s(%q, %s)\n", name, anyText, "%"+verb, params)
	f.text = append(f.text, name)
}

// addParam adds a parameter for the next argument and returns its name.
func (f *formatter) addParam() string {
	f.next++
	param := fmt.Sprintf("a%d", f.next)
	f.params = append(f.params, param+" any")

	return param
}

// addArg adds the next argument, which is formatted with verb.
func (f *formatter) addArg(verb string) {
	typ, param := f.pkg.TypesInfo.TypeOf(f.args[f.next]), f.addParam()
	val, name, letter := "v"+param[1:], "s"+param[1:], rune(verb[len(verb)-1])

	switch function := f.dynamicText(verb, typ); {
	case f.addWithoutValue(verb, typ, param):
	case f.silent:
		f.readArg(verb, typ, param, val)
	case verb == "w":
		f.addWrapped(typ, param, val)
	case function != "":
		fmt.Fprintf(&f.body, "\t%s := %s(%s)\n", name, function, param)
		f.text = append(f.text, name)
	default:
		form, ok := f.format(verb, typ, val)
		if !ok {
			f.addAny(verb, param)

			return
		}

		fmt.Fprintf(&f.body, "\t%s, _ := %s.(%s)\n", val, param, form.typ)
		f.addShown(letter, form, val, name)
	}
}

// addWrapped adds an argument for %w.
func (f *formatter) addWrapped(typ types.Type, param, val string) {
	if f.call.returns != returnsError || f.req.knows(typ) && !types.IsInterface(typ) && !isError(typ) {
		f.addAny("w", param)

		return
	}

	f.wrapped = append(f.wrapped, val)
	name := "s" + param[1:]
	fmt.Fprintf(&f.body, "\t%s, _ := %s.(error)\n\tvar %s string\n\tif %s != nil {\n", val, param, name, val)
	fmt.Fprintf(&f.body, "\t\t%s = formatV(%s)\n\t} else {\n\t\t%s = %s(\"%%w\", %s)\n\t}\n",
		name, param, name, anyText, param)
	f.text = append(f.text, name)
}

// dynamicText returns the name of the function that formats a value of type typ with verb
// by what it holds, if there is one.
func (f *formatter) dynamicText(verb string, typ types.Type) string {
	switch {
	case types.IsInterface(typ), !f.req.knows(typ), isPointer(typ) && hasText(typ):
		return map[string]string{goSyntax: "goText", "v": "formatV", "+v": "formatPlus", "s": "formatS"}[verb]
	case verb == goSyntax && (isPlainText(typ) || types.Identical(typ, bytesType())):
		return "goText"
	default:
		return ""
	}
}

// addWithoutValue adds an argument if fmt does not look at its value.
func (f *formatter) addWithoutValue(verb string, typ types.Type, param string) bool {
	letter := rune(verb[len(verb)-1])

	switch {
	case verb == "T":
		f.text = append(f.text, "typeName("+param+")")
	case isNil(typ) && len(verb) == 1:
		f.text = append(f.text, strconv.Quote(noValue(letter)))
	default:
		return f.silent && (letter == 'p' || letter == 'T' || isNil(typ))
	}

	return true
}

func isTypeParam(typ types.Type) bool {
	_, ok := typ.(*types.TypeParam)

	return ok
}

func isNil(typ types.Type) bool {
	basic, ok := typ.(*types.Basic)

	return ok && basic.Kind() == types.UntypedNil
}

// noValue returns the text of nil.
func noValue(verb rune) string {
	if verb == 'v' {
		return "<nil>"
	}

	return fmt.Sprintf("%%!%c(<nil>)", verb)
}

// addShown adds the text of val, which has been formatted with verb. If that takes
// more than an expression, it is put in a variable called name.
func (f *formatter) addShown(verb rune, form formatted, val, name string) {
	switch {
	case form.method:
		fmt.Fprintf(&f.body, "\t%s := %q\n\tif %s != nil {\n\t\t%s = %s\n\t}\n",
			name, noValue(verb), val, name, form.expr)
	case form.expr == val: // a bool
		fmt.Fprintf(&f.body, "\t%s := \"false\"\n\tif %s {\n\t\t%s = \"true\"\n\t}\n", name, val, name)
	default:
		name = form.expr
	}

	f.text = append(f.text, name)
}
