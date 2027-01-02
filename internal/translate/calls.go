package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"path"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// The standard library implements errors.As and the functions of fmt with reflection.
// Here, each call of them gets a function of its own, written for the types at
// that call and added to the replacement of package errors. So do the calls of the
// generic functions of package sync, in its replacement, and the builtins in go
// statements, as a goroutine starts with a function.

// userTypes is the import path of the names for the types at the calls.
const userTypes = "user"

// generated is the function for a call, or why there is none.
type generated struct {
	pkg, name, why string

	format bool // whether it gets the format
	slice  bool // whether it gets a slice of arguments, and not each that is formatted
}

// generator writes the functions for single calls.
type generator struct {
	pkgs  []*packages.Package
	pkg   *packages.Package // of the current call
	types *types.Package    // has an alias for each type that the source needs
	calls map[token.Pos]generated
	shows shower
	shown int // how many functions there are for shows
	// The packages of the standard library.
	inLibrary func(path string) bool
	// The calls whose results are not used.
	ignored map[*ast.CallExpr]bool
	src     map[string]*strings.Builder // by package
	// Whether the program can see what a logger writes.
	heard bool
	// Whether the functions for calls of loggers have what they need.
	loggers bool
}

// request is a call that gets a function of its own.
type request struct {
	call    *ast.CallExpr
	name    string // of the function
	generic bool   // whether the call is in a generic function
	format  bool   // these are like in generated
	slice   bool
}

// dependent says why a call in a generic function is not supported.
const dependent = "a type that may depend on a type parameter"

// knows reports whether the function for the call can use typ.
func (r *request) knows(typ types.Type) bool { return !r.generic || hasNoTypeParams(typ) }

func newGenerator(pkgs []*packages.Package, inLibrary func(path string) bool) *generator {
	gen := &generator{
		pkgs:      pkgs,
		pkg:       nil,
		types:     types.NewPackage(userTypes, userTypes),
		calls:     map[token.Pos]generated{},
		shows:     shower{},
		shown:     0,
		inLibrary: inLibrary,
		ignored:   map[*ast.CallExpr]bool{},
		src:       map[string]*strings.Builder{pathErrors: {}, pathSync: {}, pathSort: {}, pathUnique: {}},
		heard:     slices.ContainsFunc(pkgs, hearsLogs),
		loggers:   false,
	}
	for _, pkg := range pkgs {
		gen.pkg = pkg
		gen.addCalls()
	}

	gen.types.MarkComplete()

	return gen
}

func (g *generator) addCalls() {
	for _, file := range g.pkg.Syntax {
		for _, decl := range file.Decls {
			generic := false

			var calls []*ast.CallExpr

			if function, ok := decl.(*ast.FuncDecl); ok {
				sig := as[types.Func](g.pkg.TypesInfo.Defs[function.Name]).Signature()
				generic = sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0
			}

			ast.Inspect(decl, func(node ast.Node) bool {
				if call := ignoredCall(node); call != nil {
					g.ignored[call] = true
				}

				switch node := node.(type) {
				case *ast.CallExpr:
					calls = append(calls, node)
					g.call(node, generic)
				case *ast.GoStmt:
					g.goBuiltin(node.Call, generic)
				}

				return true
			})

			g.viewTexts(decl)

			for _, call := range calls {
				g.unsafeCall(call)
				g.atomicPointerCall(call)
			}
		}
	}
}

// unsafeCall changes the call of a function of package unsafe to what is simpler to translate.
func (g *generator) unsafeCall(call *ast.CallExpr) {
	builtin, ok := typeutil.Callee(g.pkg.TypesInfo, call).(*types.Builtin)
	if !ok {
		return
	}

	bytes := bytesType()

	switch builtin.Name() {
	case "Sizeof", "Alignof", "Offsetof":
		g.skipUnread(call)
	case unsafeStringData: // StringData(s) gets []byte(s) instead of s
		g.resign(call, []types.Type{bytes}, types.NewPointer(bytes.Elem()))
		call.Args[0] = g.conversion(call, bytes, call.Args[0])
	case unsafeString: // String(p, n) becomes string(String(p, n)), where the inner one is like Slice
		inner := *call
		*call = *g.conversion(call, types.Typ[types.String], &inner)

		g.resign(&inner, []types.Type{g.typeOf(inner.Args[0]), g.typeOf(inner.Args[1])}, bytes)
	}
}

func (g *generator) typeOf(expr ast.Expr) types.Type { return g.pkg.TypesInfo.TypeOf(expr) }

// resign changes the types of the parameters and of the result of the function that call
// calls. Without a result, that is nil.
func (g *generator) resign(call *ast.CallExpr, params []types.Type, result types.Type) {
	vars := make([]*types.Var, len(params))
	for i, typ := range params {
		vars[i] = types.NewParam(token.NoPos, nil, "", typ)
	}

	var results *types.Tuple
	if result != nil {
		results = types.NewTuple(types.NewParam(token.NoPos, nil, "", result))
	}

	fun := g.pkg.TypesInfo.Types[call.Fun]
	fun.Type = types.NewSignatureType(nil, nil, nil, types.NewTuple(vars...), results, false)
	g.pkg.TypesInfo.Types[call.Fun] = fun

	if result != nil {
		value := g.pkg.TypesInfo.Types[call]
		value.Type = result
		g.pkg.TypesInfo.Types[call] = value
	}
}

// conversion returns the conversion of expr to typ, at the position of call.
func (g *generator) conversion(call *ast.CallExpr, typ types.Type, expr ast.Expr) *ast.CallExpr {
	name := &ast.Ident{NamePos: call.Pos(), Name: typ.String(), Obj: nil}

	// Only the type checker can make a value that says that name is a type.
	known, err := types.Eval(token.NewFileSet(), nil, token.NoPos, "int")
	if err != nil {
		panic(err)
	}

	known.Type = typ

	converted := &ast.CallExpr{
		Fun: name, Lparen: call.Lparen, Args: []ast.Expr{expr}, Ellipsis: token.NoPos, Rparen: call.Rparen,
	}
	g.pkg.TypesInfo.Types[name] = known
	value := g.pkg.TypesInfo.Types[call]
	value.Type = typ
	g.pkg.TypesInfo.Types[converted] = value

	return converted
}

// skipUnread replaces the argument of such a call by a constant of the same type. Go does
// not evaluate it, but its SSA form does if the result of the call is not a constant, since
// the type has type parameters.
func (g *generator) skipUnread(call *ast.CallExpr) {
	value := g.pkg.TypesInfo.Types[call.Args[0]]
	value.Value = constant.MakeInt64(0)

	unread := &ast.BasicLit{ValuePos: call.Args[0].Pos(), ValueEnd: call.Args[0].End(), Kind: token.INT, Value: "0"}
	g.pkg.TypesInfo.Types[unread] = value
	call.Args[0] = unread
}

// source returns the generated file of a package.
func (g *generator) source(pkg string) string {
	head := "package " + path.Base(pkg) + "\n\n"
	if g.types.Scope().Len() > 0 {
		head += fmt.Sprintf("import %q\n\nvar _ %s.T1\n\n", userTypes, userTypes)
	}

	return head + g.src[pkg].String()
}

func (g *generator) call(call *ast.CallExpr, generic bool) {
	method, ok := typeutil.Callee(g.pkg.TypesInfo, call).(*types.Func)
	if !ok || isPoolUse(method) && !g.inLibrary(g.pkg.PkgPath) {
		return
	}

	req := &request{call: call, name: fmt.Sprintf("call%d", len(g.calls)+1), generic: generic, format: false, slice: false}

	pkg, why := g.callKnown(req, method)
	if why != "" {
		why = method.FullName() + " with " + why
	}

	if pkg != "" {
		g.calls[call.Lparen] = generated{pkg, req.name, why, req.format, req.slice}
	}
}

// callKnown writes the function for a call of method, if that needs one. It returns the package
// that this is in, and why there can be none.
func (g *generator) callKnown(req *request, method *types.Func) (string, string) {
	switch method.FullName() {
	case "errors.As":
		return pathErrors, g.callAs(req)
	case "errors.AsType":
		return pathErrors, g.callAsType(req)
	case "(*sync.Pool).Get", "(*sync.Pool).Put":
		req.name = map[string]string{"Get": "fresh", "Put": "drop"}[method.Name()]

		return pathSync, ""
	case "sync.OnceValue", "sync.OnceValues":
		return pathSync, g.callOnce(req)
	case "reflect.TypeAssert":
		return pathReflect, g.callTypeAssert(req)
	case "unique.Make":
		return pathUnique, g.callMake(req)
	case "sort.Slice", "sort.SliceStable", "sort.SliceIsSorted":
		return g.callSort(req, method), ""
	}

	form, ok := formatOf(method)
	if !ok || form.takesSlice(req.call) {
		return "", ""
	}

	g.callFormat(req, form)

	return pathErrors, ""
}

// isPoolUse reports whether method is Get or Put of a sync.Pool.
func isPoolUse(method *types.Func) bool {
	return strings.HasPrefix(method.FullName(), "(*sync.Pool).")
}

// builtinPrefix starts the names of the functions that only call a builtin.
const builtinPrefix = "builtin_"

// runsBuiltin reports whether function is one of them.
func runsBuiltin(function *ssa.Function) bool {
	return isShim(function) && strings.HasPrefix(function.Name(), builtinPrefix)
}

// goBuiltin writes a function that does what the builtin in a go statement does.
func (g *generator) goBuiltin(call *ast.CallExpr, generic bool) {
	builtin, ok := typeutil.Callee(g.pkg.TypesInfo, call).(*types.Builtin)
	if !ok || !slices.Contains([]string{builtinClose, builtinClear, builtinDelete}, builtin.Name()) {
		return
	}

	name := fmt.Sprintf("%s%d", builtinPrefix, len(g.calls)+1)
	req := &request{call: call, name: name, generic: generic, format: false, slice: false}
	sig := as[types.Signature](g.pkg.TypesInfo.TypeOf(call.Fun))
	params, vars := make([]string, sig.Params().Len()), make([]string, sig.Params().Len())

	for index := range params {
		typ := sig.Params().At(index).Type()
		if !req.knows(typ) {
			why := "go " + builtin.Name() + " with " + dependent
			g.calls[call.Lparen] = generated{pathErrors, req.name, why, false, false}

			return
		}

		vars[index] = fmt.Sprintf("v%d", index+1)
		params[index] = vars[index] + " " + g.alias(typ)
	}

	fmt.Fprintf(g.src[pathErrors], "func %s(%s) { %s(%s) }\n\n",
		req.name, strings.Join(params, ", "), builtin.Name(), strings.Join(vars, ", "))

	g.calls[call.Lparen] = generated{pathErrors, req.name, "", false, false}
}

// alias returns a name for typ in the generated file.
func (g *generator) alias(typ types.Type) string {
	obj := types.NewTypeName(token.NoPos, g.types, fmt.Sprintf("T%d", g.types.Scope().Len()+1), nil)
	types.NewAlias(obj, typ)
	g.types.Scope().Insert(obj)

	return userTypes + "." + obj.Name()
}

func (g *generator) callAs(req *request) string {
	last := len(req.call.Args) - 1
	if last == 0 {
		return "the results of a call"
	}

	typ := g.pkg.TypesInfo.TypeOf(req.call.Args[last])
	if !req.knows(typ) {
		return dependent
	}

	target, ok := typ.Underlying().(*types.Pointer)
	if !ok || !types.IsInterface(target.Elem()) && !isError(target.Elem()) {
		return "a target of type " + shortName(typ)
	}

	fmt.Fprintf(g.src[pathErrors],
		"func %s(err error, target any) bool {\n\tt, _ := target.(*%s)\n\treturn as(err, t)\n}\n\n",
		req.name, g.alias(target.Elem()))

	return ""
}

func (g *generator) callAsType(req *request) string {
	typ := as[types.Tuple](g.pkg.TypesInfo.TypeOf(req.call)).At(0).Type()
	if !req.knows(typ) {
		return dependent
	}

	alias := g.alias(typ)
	fmt.Fprintf(g.src[pathErrors],
		"func %s(err error) (%s, bool) { return asType[%s](err) }\n\n", req.name, alias, alias)

	return ""
}

// callOnce writes a function that does what sync.OnceValue or OnceValues does.
func (g *generator) callOnce(req *request) string {
	results := as[types.Signature](g.pkg.TypesInfo.TypeOf(req.call)).Results()
	typs, vars := make([]string, results.Len()), make([]string, results.Len())

	for index := range typs {
		typ := results.At(index).Type()
		if !req.knows(typ) {
			return dependent
		}

		typs[index], vars[index] = g.alias(typ), fmt.Sprintf("v%d", index+1)
	}

	typ, vals, out := "func() ("+strings.Join(typs, ", ")+")", strings.Join(vars, ", "), g.src[pathSync]
	fmt.Fprintf(out, "func %s(f %s) %s {\n", req.name, typ, typ)

	for i, name := range vars {
		fmt.Fprintf(out, "\tvar %s %s\n", name, typs[i])
	}

	fmt.Fprintf(out, "\tonce := OnceFunc(func() { %s = f() })\n", vals)
	fmt.Fprintf(out, "\treturn %s {\n\t\tonce()\n\t\treturn %s\n\t}\n}\n\n", typ, vals)

	return ""
}

// callTypeAssert writes a function that does what reflect.TypeAssert does.
func (g *generator) callTypeAssert(req *request) string {
	typ := as[types.Tuple](g.typeOf(req.call)).At(0).Type()
	if !req.knows(typ) {
		return dependent
	}

	if g.src[pathReflect] == nil {
		g.src[pathReflect] = new(strings.Builder)
	}

	alias := g.alias(typ)
	fmt.Fprintf(g.src[pathReflect], "func %s(v anyValue) (%s, bool) {\n\tx, ok := asserted(v).(%s)\n\treturn x, ok\n}\n\n",
		req.name, alias, alias)

	return ""
}

// callMake writes a function that does what unique.Make does, in one step.
func (g *generator) callMake(req *request) string {
	typ := as[types.Named](types.Unalias(g.pkg.TypesInfo.TypeOf(req.call))).TypeArgs().At(0)
	if !req.knows(typ) {
		return dependent
	}

	alias, out := g.alias(typ), g.src[pathUnique]
	step := "atomicMake" + strings.TrimPrefix(req.name, "call")

	fmt.Fprintf(out, "func %s(value %s) Handle[%s] { return %s(value) }\n\n", req.name, alias, alias, step)
	fmt.Fprintf(out, "func %s(value %s) Handle[%s] {\n\tcopied, ok := handles[value].(*%s)\n\tif !ok {\n"+
		"\t\tcopied = new(%s)\n\t\t*copied = value\n\t\thandles[value] = copied\n\t}\n\treturn Handle[%s]{copied}\n}\n\n",
		step, alias, alias, alias, alias, alias)

	return ""
}

// callSort writes a function that does what one of package sort does with a slice of any type. It
// returns the package that this is in, or nothing if the call does not show the type.
func (g *generator) callSort(req *request, method *types.Func) string {
	if len(req.call.Args) == 1 { // the results of a call
		return ""
	}

	typ := g.typeOf(req.call.Args[0])
	if !req.knows(typ) || !isSlice(typ) {
		return ""
	}

	result, give := "", ""
	if sig := method.Signature(); sig.Results().Len() > 0 {
		result, give = " bool", "return "
	}

	fmt.Fprintf(g.src[pathSort],
		"func %s(items any, less func(i, j int) bool)%s {\n\t%ssort%s([]%s(items.(%s)), less)\n}\n\n",
		req.name, result, give, method.Name(), g.alias(sliceType(typ).Elem()), g.alias(typ))

	return pathSort
}

// digits returns an expression for the text of the number val of type typ.
func digits(val string, typ types.Type) string {
	if isUnsigned(typ) {
		return "utoa(uint64(" + val + "))"
	}

	return "itoa(int(" + val + "))"
}

// formatted is how the generated code formats a value.
type formatted struct {
	typ    string // that it needs the value to have
	expr   string // for the text
	method bool   // whether that is a call of a method of the value
}

// format returns how the generated code formats a value val of type typ, if it can.
// Unlike in Go, a panic in the method of an argument ends the program.
func (g *generator) format(verb string, typ types.Type, val string) (formatted, bool) {
	switch {
	case formatsAlone(typ):
		return formatted{"", "", false}, false
	case isPointer(typ):
		return g.formatPointer(verb, typ, val)
	case !showsText(verb):
		return g.formatExactly(verb, typ, val)
	case isError(typ):
		return formatted{"error", val + ".Error()", true}, true
	case hasMethod(typ, stringMethod, types.Typ[types.String]):
		return formatted{"interface{ String() string }", val + ".String()", true}, true
	default:
		return g.formatPlain(verb, typ, val)
	}
}

// showsText reports whether fmt uses the methods of a value for verb, of those that the
// generated code can format.
func showsText(verb string) bool { return verb == "v" || verb == "+v" || verb == "s" }

// formatExactly does it for the verbs that are for only one kind of value.
func (g *generator) formatExactly(verb string, typ types.Type, val string) (formatted, bool) {
	switch verb {
	case "d":
		return formatted{g.alias(typ), digits(val, typ), false}, isNumber(typ)
	case "t":
		return formatted{g.alias(typ), val, false}, isBool(typ)
	default:
		return formatted{"", "", false}, false
	}
}

// formatPointer does it for a pointer. fmt follows it if it is to something that consists of
// others, unless it has a method for that.
func (g *generator) formatPointer(verb string, typ types.Type, val string) (formatted, bool) {
	target := elem(typ)
	if verb != "v" && verb != "+v" || hasText(typ) || !aggregate(target) && !isSlice(target) {
		return formatted{"", "", false}, false
	}

	name, ok := g.show(target, showing{hidden: false, inside: false, plus: verb == "+v"})

	return formatted{g.alias(typ), fmt.Sprintf("showTarget(%s, %s)", val, name), false}, ok
}

// hasText reports whether values of type typ have a method for their text.
func hasText(typ types.Type) bool {
	return isError(typ) || hasMethod(typ, stringMethod, types.Typ[types.String])
}

// formatPlain does it for a value without a method for that.
func (g *generator) formatPlain(verb string, typ types.Type, val string) (formatted, bool) {
	form, isBasic := g.formatBasic(rune(verb[len(verb)-1]), typ, val)
	if isBasic || verb == "s" {
		return form, isBasic
	}

	name, canShow := g.show(typ, showing{hidden: false, inside: false, plus: verb == "+v"})

	return formatted{g.alias(typ), name + "(" + val + ")", false}, canShow
}

// formatBasic does it for v or s and a value that has no method for that.
func (g *generator) formatBasic(verb rune, typ types.Type, val string) (formatted, bool) {
	if verb == 'v' && isNumber(typ) {
		return formatted{g.alias(typ), digits(val, typ), false}, true
	}

	if verb == 'v' && isBool(typ) {
		return formatted{g.alias(typ), val, false}, true
	}

	if verb == 's' && isBytes(typ) {
		return formatted{g.alias(typ), "atomicBytes(" + val + ")", false}, true
	}

	return formatted{g.alias(typ), "string(" + val + ")", false}, isString(typ)
}

func bytesType() *types.Slice { return types.NewSlice(types.Typ[types.Byte]) }

func isBytes(typ types.Type) bool {
	return isSlice(typ) && types.Identical(sliceType(typ).Elem(), types.Typ[types.Byte])
}

func isError(typ types.Type) bool {
	return types.Implements(typ, interfaceType(types.Universe.Lookup("error").Type()))
}

// hasMethod reports whether typ has a method without parameters that returns a
// result.
func hasMethod(typ types.Type, name string, result types.Type) bool {
	method := types.NewMethodSet(typ).Lookup(nil, name)
	if method == nil {
		return false
	}

	sig := as[types.Signature](method.Type())

	return sig.Params().Len() == 0 && sig.Results().Len() == 1 && types.Identical(sig.Results().At(0).Type(), result)
}

// hasNoTypeParams reports whether typ, in a generic function, surely does not
// depend on the function's type parameters.
func hasNoTypeParams(typ types.Type) bool {
	switch typ := types.Unalias(typ).(type) {
	case *types.Basic:
		return true
	case *types.Map:
		return hasNoTypeParams(typ.Key()) && hasNoTypeParams(typ.Elem())
	case interface{ Elem() types.Type }: // a pointer, slice, array or channel
		return hasNoTypeParams(typ.Elem())
	case *types.Interface:
		return typ.Empty()
	case *types.Named: // a local type may use them without saying so
		pkg := typ.Obj().Pkg()

		return typ.TypeArgs().Len() == 0 && (pkg == nil || typ.Obj().Parent() == pkg.Scope())
	default:
		return false
	}
}

// callee returns the function to translate for a call of a known function, or
// nil. If the call is not supported, it also says why.
func (p *Package) callee(call *ssa.CallCommon) (*ssa.Function, string) {
	if builtin, ok := call.Value.(*ssa.Builtin); ok && builtin.Name() == builtinPanic { // in a go or defer statement
		return p.shims[pathErrors].Func("panics"), ""
	}

	function := call.StaticCallee()
	_, builtin := call.Value.(*ssa.Builtin)

	if function == nil && !builtin {
		return nil, ""
	}

	single, ok := p.calls[call.Pos()]
	if !ok && builtin {
		return nil, ""
	}

	if !ok {
		return p.function(function), ""
	}

	if single.why != "" {
		return function, single.why
	}

	return p.shims[single.pkg].Func(single.name), ""
}
