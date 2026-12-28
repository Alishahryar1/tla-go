package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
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
// If that is because of a package that is not followed, needs is its path.
type generated struct {
	pkg, name, why, needs string

	format bool // whether it gets the format
	slice  bool // whether it gets a slice of arguments, and not each that is formatted
}

// generator writes the functions for single calls.
type generator struct {
	pkgs  []*packages.Package
	pkg   *packages.Package // of the current call
	needs string            // for the current call
	types *types.Package    // has an alias for each type that the source needs
	calls map[token.Pos]generated
	// The calls whose results are not used.
	ignored map[*ast.CallExpr]bool
	src     map[string]*strings.Builder // by package
	// Whether a logger of package log can print to a handler of log/slog.
	redirects bool
}

// imports reports whether pkg imports the package at path, directly or not.
func imports(pkg *types.Package, path string) bool {
	seen := map[*types.Package]bool{}

	var visit func(pkg *types.Package) bool

	visit = func(pkg *types.Package) bool {
		if seen[pkg] {
			return false
		}

		seen[pkg] = true

		return pkg.Path() == path || slices.ContainsFunc(pkg.Imports(), visit)
	}

	return visit(pkg)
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

func newGenerator(pkgs []*packages.Package) *generator {
	gen := &generator{
		pkgs:      pkgs,
		pkg:       nil,
		needs:     "",
		types:     types.NewPackage(userTypes, userTypes),
		calls:     map[token.Pos]generated{},
		ignored:   map[*ast.CallExpr]bool{},
		src:       map[string]*strings.Builder{pathErrors: {}, pathSync: {}},
		redirects: slices.ContainsFunc(pkgs, func(pkg *packages.Package) bool { return imports(pkg.Types, pathSlog) }),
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

			for _, call := range calls {
				g.unsafeCall(call)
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
// calls.
func (g *generator) resign(call *ast.CallExpr, params []types.Type, result types.Type) {
	vars := make([]*types.Var, len(params))
	for i, typ := range params {
		vars[i] = types.NewParam(token.NoPos, nil, "", typ)
	}

	results := types.NewTuple(types.NewParam(token.NoPos, nil, "", result))
	fun := g.pkg.TypesInfo.Types[call.Fun]
	fun.Type = types.NewSignatureType(nil, nil, nil, types.NewTuple(vars...), results, false)
	g.pkg.TypesInfo.Types[call.Fun] = fun

	value := g.pkg.TypesInfo.Types[call]
	value.Type = result
	g.pkg.TypesInfo.Types[call] = value
}

// conversion returns the conversion of expr to typ, at the position of call.
func (g *generator) conversion(call *ast.CallExpr, typ types.Type, expr ast.Expr) *ast.CallExpr {
	name := &ast.Ident{NamePos: call.Pos(), Name: typ.String(), Obj: nil}

	// Only the type checker can make a value that says that name is a type.
	known, err := types.Eval(token.NewFileSet(), nil, token.NoPos, typ.String())
	if err != nil {
		panic(err)
	}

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
	head := "package " + pkg + "\n\n"
	if g.types.Scope().Len() > 0 {
		head += fmt.Sprintf("import %q\n\nvar _ %s.T1\n\n", userTypes, userTypes)
	}

	return head + g.src[pkg].String()
}

func (g *generator) call(call *ast.CallExpr, generic bool) {
	method, ok := typeutil.Callee(g.pkg.TypesInfo, call).(*types.Func)
	if !ok {
		return
	}

	req := &request{call: call, name: fmt.Sprintf("call%d", len(g.calls)+1), generic: generic, format: false, slice: false}
	pkg := pathErrors
	g.needs = ""

	var why string

	switch method.FullName() {
	case "errors.As":
		why = g.callAs(req)
	case "errors.AsType":
		why = g.callAsType(req)
	case "sync.OnceValue", "sync.OnceValues":
		pkg = pathSync
		why = g.callOnce(req)
	default:
		form, ok := formatOf(method)
		if !ok || form.takesSlice(call) {
			return
		}

		why = g.callFormat(req, form)
	}

	if why != "" {
		why = method.FullName() + " with " + why
	}

	g.calls[call.Lparen] = generated{pkg, req.name, why, g.needs, req.format, req.slice}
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
			g.calls[call.Lparen] = generated{pathErrors, req.name, why, "", false, false}

			return
		}

		vars[index] = fmt.Sprintf("v%d", index+1)
		params[index] = vars[index] + " " + g.alias(typ)
	}

	fmt.Fprintf(g.src[pathErrors], "func %s(%s) { %s(%s) }\n\n",
		req.name, strings.Join(params, ", "), builtin.Name(), strings.Join(vars, ", "))

	g.calls[call.Lparen] = generated{pathErrors, req.name, "", "", false, false}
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
func (g *generator) format(verb rune, typ types.Type, val string) (formatted, bool) {
	switch {
	case verb == 'd':
		return formatted{g.alias(typ), digits(val, typ), false}, isNumber(typ)
	case verb == 't':
		return formatted{g.alias(typ), val, false}, isBool(typ)
	case isError(typ):
		return formatted{"error", val + ".Error()", true}, g.known(typ, "Error")
	case verb == 'w' || types.IsInterface(typ):
		return formatted{"", "", false}, false
	case hasMethod(typ, stringMethod, types.Typ[types.String]):
		return formatted{"interface{ String() string }", val + ".String()", true}, g.known(typ, stringMethod)
	default:
		return g.formatBasic(verb, typ, val)
	}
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

// known reports whether formatting a value of type typ only runs its method name,
// and that is a method of a followed package.
func (g *generator) known(typ types.Type, name string) bool {
	method, _, _ := types.LookupFieldOrMethod(typ, false, g.pkg.Types, name)

	pkg := method.Pkg()
	if pkg != nil && !slices.ContainsFunc(g.pkgs, func(p *packages.Package) bool { return p.Types == pkg }) {
		g.needs = pkg.Path()

		return false
	}

	return !g.hasFormatter()
}

// hasFormatter reports whether there is a type with a Format method. Its values,
// which any interface may hold, format themselves.
func (g *generator) hasFormatter() bool {
	for _, pkg := range g.pkgs {
		format := pkg.Imports["fmt"]
		if format == nil { // whose types the method has in its signature
			continue
		}

		formatter := interfaceType(format.Types.Scope().Lookup("Formatter").Type())

		for _, obj := range pkg.TypesInfo.Defs {
			name, ok := obj.(*types.TypeName)
			if !ok || types.IsInterface(name.Type()) {
				continue
			}

			if types.Implements(name.Type(), formatter) || types.Implements(types.NewPointer(name.Type()), formatter) {
				return true
			}
		}
	}

	return false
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
