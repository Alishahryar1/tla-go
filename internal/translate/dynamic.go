package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math/bits"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// An interface value is <<type, value>>, where type is a number, and nil is
// <<0, 0>>. A function value is <<function, captured values...>>, and nil is
// <<0>>.
//
// A call through one of them tries all types or functions that the model turns
// into such values. They are known only once everything is translated, so
// translation is repeated until it finds nothing new to add to usage.

const (
	nilInterface = "<<0, 0>>"
	nilFunc      = "<<0>>"
	newMap       = "NewMap"
)

// usage is what a model uses.
type usage struct {
	timeUp  func() error    // returns why the translation has to end early, if it has to
	ordered map[string]bool // the places of loops over maps whose order matters

	globals []*ssa.Global
	numbers typeutil.Map // of types
	types   []types.Type // by number, less one
	made    map[int]bool // the numbers of types that only functions of package reflect make

	onlyInTables int // how many of the types only the tables for package reflect have

	boxed map[int]bool // the numbers of types that are put in interfaces

	pointed map[int]bool // the numbers of those of pointers that unsafe ones are made from
	open    openTypes
	funcs   []*ssa.Function
	clock   clockUse

	recovers  bool                        // whether a deferred call can stop a panic
	exits     bool                        // whether a goroutine can call runtime.Goexit
	wide      bool                        // whether integers are wide
	texts     bool                        // whether the module needs textOperators
	floats    bool                        // whether the module needs floatOperators
	early     bool                        // whether initialization can start a goroutine
	shared    bool                        // whether texts share bytes, see unsafe.go
	unseen    bool                        // whether the module needs NobodySees, see fmtshow.go
	anyKind   bool                        // whether a cell can hold values of different kinds
	random    bool                        // whether the program may calculate with random numbers of any size
	runes     map[string]bool             // the functions of package unicode that it needs
	visible   map[*ssa.Parameter]bool     // see private.go
	noLending bool                        // whether to treat all parameters as visible, see Options.EveryOrder
	missing   map[string]bool             // the packages that have to be loaded first, by path
	unset     map[string]UnsupportedError // see Options.Unset
}

func (u *usage) size() int {
	num := 0

	for _, used := range []bool{u.recovers, u.exits, u.early, u.random, u.shared} {
		if used {
			num++
		}
	}

	num += len(u.globals) + len(u.types) - u.onlyInTables + len(u.boxed) + u.open.size()
	num += len(u.funcs) + len(u.missing) + len(u.visible) + len(u.pointed)

	return num + u.clock.size()
}

func (u *usage) typeNumber(typ types.Type) int {
	if number, ok := u.numbers.At(typ).(int); ok {
		delete(u.made, number)

		return number
	}

	return u.newNumber(typ)
}

func (u *usage) newNumber(typ types.Type) int {
	u.types = append(u.types, typ)
	u.numbers.Set(typ, len(u.types))

	return len(u.types)
}

func (u *usage) funcNumber(function *ssa.Function) int {
	index := slices.Index(u.funcs, function)
	if index < 0 {
		u.funcs = append(u.funcs, function)

		return len(u.funcs)
	}

	return index + 1
}

// implementers returns the numbers of the types in interfaces that implement typ.
func (u *usage) implementers(typ types.Type) []int {
	var out []int

	for i, boxed := range u.types {
		if u.isBoxed(i+1) && types.Implements(boxed, interfaceType(typ)) {
			out = append(out, i+1)
		}
	}

	return out
}

// funcValue returns the parts of the value of function with the captured values.
func (c *compiler) funcValue(function *ssa.Function, captured []string, pos token.Pos) []string {
	function = c.pkg.function(function)
	c.entered(function, pos)

	return append([]string{strconv.Itoa(c.uses.funcNumber(function))}, captured...)
}

func (c *compiler) makeInterface(cur *run, inst *ssa.MakeInterface) string {
	typ := inst.X.Type()
	c.checkType(typ, c.pos(inst))

	if hasTime(typ) {
		c.uses.clock.boxed = true
	}

	number := c.uses.box(typ)

	return cur.assemble([]string{strconv.Itoa(number), c.operand(cur, inst.X, c.pos(inst))})
}

// boxAs translates the call of a replacement that gives a value the type with a certain name
// in the original package.
func (c *compiler) boxAs(cur *run, call *ssa.Call) string {
	name := constant.StringVal(as[ssa.Const](call.Call.Args[0]).Value)
	path := strings.TrimPrefix(call.Parent().Pkg.Pkg.Path(), shimPath)
	number := c.uses.box(c.originalType(path, name, c.pos(call)))

	return cur.assemble([]string{strconv.Itoa(number), c.operand(cur, call.Call.Args[1], c.pos(call)) + "[2]"})
}

// originalType returns the type called name in a package that is replaced in part.
func (c *compiler) originalType(path, name string, pos token.Pos) types.Type {
	original := c.pkg.followed[path]
	if original == nil {
		c.require(path)
		c.unsupportedf(pos, "package %s", path)
	}

	return original.Type(name).Type()
}

// typeAssert translates x.(T), returning the text before the rest of the step.
func (c *compiler) typeAssert(cur *run, here spot, inst *ssa.TypeAssert) string {
	expr, typ := c.operand(cur, inst.X, c.pos(inst)), inst.AssertedType
	if inst.CommaOk && isBasic(typ, types.IsComplex) { // no interface can hold what has no model
		return c.bind(cur, inst, cur.assemble([]string{"0", boolean(false)}))
	}

	c.checkType(typ, c.pos(inst))

	if known, ok := c.assertKnown(cur, inst, expr); ok {
		return c.bind(cur, inst, known)
	}

	var val, holds string

	if types.IsInterface(typ) {
		val, holds = expr, fmt.Sprintf("%s[1] \\in {%s}", expr, joinNumbers(c.uses.implementers(typ)))
	} else {
		val, holds = expr+"[2]", fmt.Sprintf("%s[1] = %d", expr, c.uses.typeNumber(typ))
	}

	if inst.CommaOk {
		return c.bind(cur, inst, fmt.Sprintf("IF %s THEN <<%s, TRUE>> ELSE <<%s, FALSE>>", holds, val, zeroValue(typ)))
	}

	return c.must(cur, here, holds, "interface conversion: the value is not of type "+shortName(typ)) +
		c.bind(cur, inst, val)
}

func joinNumbers(numbers []int) string {
	texts := make([]string, len(numbers))
	for i, number := range numbers {
		texts[i] = strconv.Itoa(number)
	}

	return strings.Join(texts, ", ")
}

// uncomparable returns the numbers of the types in interfaces that cannot be
// compared.
func (u *usage) uncomparable() []string {
	var numbers []string

	for i, typ := range u.types {
		if u.isBoxed(i+1) && !types.Comparable(typ) {
			numbers = append(numbers, strconv.Itoa(i+1))
		}
	}

	return numbers
}

// compareCheck returns text that crashes if left and right, both interfaces, hold
// values of the same type and that type cannot be compared.
func (c *compiler) compareCheck(cur *run, here spot, left, right string) string {
	numbers := c.uses.uncomparable()
	if len(numbers) == 0 {
		return ""
	}

	return c.crashIf(cur, here, fmt.Sprintf("%s[1] = %s[1] /\\ %s[1] \\in {%s}",
		left, right, left, strings.Join(numbers, ", ")), "comparing uncomparable values")
}

// hasCallee reports whether what call runs depends on a value: an interface, a
// function value or a closure.
func hasCallee(call *ssa.CallCommon) bool {
	switch call.Value.(type) {
	case *ssa.MakeClosure:
		return true
	case *ssa.Builtin:
		return false
	}

	return call.StaticCallee() == nil
}

// evaluate returns the values that call needs: the callee, if hasCallee, and the
// arguments.
func (c *compiler) evaluate(cur *run, call ssa.CallInstruction) (string, []string) {
	common, pos := call.Common(), c.pos(call)

	function, why := c.pkg.callee(common)
	if why != "" {
		c.unsupportedf(pos, "%s", why)
	}

	if function != nil {
		c.needsBody(function, pos)
	} else if builtin, ok := common.Value.(*ssa.Builtin); ok {
		c.unsupportedf(pos, "the builtin %s", builtin.Name())
	}

	var callee string
	if hasCallee(common) {
		callee = c.operand(cur, common.Value, pos)
	}

	vals := c.arguments(common, pos)

	args := make([]string, len(vals))
	for index, val := range vals {
		args[index] = c.argument(cur, function, val, pos)
	}

	return callee, args
}

// argument returns the value of an argument for function, which is nil if it is not
// known.
func (c *compiler) argument(cur *run, function *ssa.Function, val ssa.Value, pos token.Pos) string {
	rounds := function != nil && isShim(function) && function.Name() != "Time_Add"
	if known, ok := val.(*ssa.Const); ok && rounds {
		val = nearestDuration(known)
	}

	c.checkType(val.Type(), pos)
	arg := c.operand(cur, val, pos)

	if keepsNothing(function) && refersToText(val.Type()) && c.private(val) {
		cur.fresh[arg] = true // the function does not know that no other goroutine can use it
	}

	return arg
}

// perform runs the call at a spot in new frames, given what evaluate returned.
func (c *compiler) perform(cur *run, here spot, call *ssa.CallCommon, callee string, args []string) string {
	pos := c.pos(here.instr)
	if here.site != nil {
		pos = c.pos(here.site)
	}

	if function, _ := c.pkg.callee(call); function != nil {
		c.needsBody(function, pos)
		c.entered(function, pos)

		return c.enter(cur, function, callee, args, c.lentBy(here))
	}

	targets := cur.narrow(c.targets(call), callee)
	if call.IsInvoke() {
		args = append([]string{cur.part(callee, valuePart)}, args...)
	}

	enter := func(cur *run, function *ssa.Function) string {
		return c.unlessUnsupported(cur, func() string {
			c.needsBody(function, pos)
			c.entered(function, pos)

			return c.enter(cur, function, callee, args, nil)
		})
	}

	choose := func(cur *run) string { return c.choose(cur, here, targets, callee, enter) }
	if len(targets) <= 1 { // nothing follows if there is none
		return choose(cur)
	}

	return c.separate(cur, call, call.Signature(), choose)
}

// choose runs the one of targets that callee stands for, with enter.
func (c *compiler) choose(
	cur *run, here spot, targets []target, callee string, enter func(*run, *ssa.Function) string,
) string {
	crash := c.crash(cur, here, nilPointer)
	if len(targets) == 0 {
		return crash
	}

	var out strings.Builder
	if kind, known := cur.kindOf(callee); !known || kind == 0 {
		fmt.Fprintf(&out, "IF %s[1] = 0\nTHEN %s\nELSE ", callee, crash)
	}

	for num, target := range targets {
		branch := cur.clone()
		branch.branches += bits.Len(uint(len(targets) - 1)) // as many as ifs that lead to that many

		body := enter(branch, target.fn)
		if num < len(targets)-1 { // no other value is possible, so the last needs no test
			body = fmt.Sprintf("IF %s[1] = %d\nTHEN %s\nELSE ", callee, target.number, indent(body))
		}

		out.WriteString(body)
	}

	return out.String()
}

// typeNameOf returns the name of the type of what the interface value val holds.
func (u *usage) typeNameOf(val string) string {
	var out strings.Builder
	fmt.Fprintf(&out, `IF %s[1] = 0 THEN "<nil>" ELSE `, val)

	for i, typ := range u.types {
		if name := typeName(typ); u.isBoxed(i+1) && name != "" {
			fmt.Fprintf(&out, "IF %s[1] = %d THEN %s ELSE ", val, i+1, quote(name))
		}
	}

	fmt.Fprintf(&out, "Assert(FALSE, %q)", FormatError)

	return out.String()
}

// textOf returns the text of the interface value val as the function called name in the
// replacement of package errors does. The check fails for values of other types.
func (u *usage) textOf(val, name string) string {
	shows := shownTypes(name)

	var out strings.Builder

	for index, typ := range u.types {
		if u.isBoxed(index+1) && shows(typ) {
			fmt.Fprintf(&out, "IF %s[1] = %d THEN %s ELSE ", val, index+1, u.basicText(val+"[2]", typ))
		}
	}

	return fmt.Sprintf("%sAssert(FALSE, %q)", out.String(), FormatError)
}

// shownTypes returns which types a function of that replacement is about.
func shownTypes(name string) func(types.Type) bool {
	switch name {
	case "basicText", "hasText":
		return isBasicText
	case "stringText", "isText":
		return isString
	case "plainText", "isPlain":
		return isPlainText
	case "numberText", "isInteger":
		return isInt
	default:
		return isBool
	}
}

// holds returns whether the interface value val holds a value of such a type.
func (u *usage) holds(val string, is func(types.Type) bool) string {
	var numbers []string

	for index, typ := range u.types {
		if u.isBoxed(index+1) && is(typ) {
			numbers = append(numbers, strconv.Itoa(index+1))
		}
	}

	return fmt.Sprintf("%s[1] \\in {%s}", val, strings.Join(numbers, ", "))
}

// isSpecial returns whether the interface value val holds a value that fmt does not show as others
// of its kind, or a nil pointer.
func (u *usage) isSpecial(val string) string {
	pointers := func(typ types.Type) bool { return isPointer(typ) && !formatsAlone(typ) }

	return fmt.Sprintf(`(%s \/ (%s /\ %s[2] = 0))`, u.holds(val, formatsAlone), u.holds(val, pointers), val)
}

// hasFormat reports whether values of type typ have the method of a fmt.Formatter.
func hasFormat(typ types.Type) bool {
	method := types.NewMethodSet(typ).Lookup(nil, methodFormat)
	if method == nil {
		return false
	}

	params := as[types.Signature](method.Type()).Params()

	return params.Len() == 2 && isNamed(params.At(0).Type(), pathFmt, "State")
}

// basicText returns the text of val, a string, number or boolean of type typ.
func (u *usage) basicText(val string, typ types.Type) string {
	switch {
	case isString(typ):
		return val
	case isBool(typ):
		return fmt.Sprintf(`IF %s THEN "true" ELSE "false"`, val)
	default:
		return u.text(val, typ)
	}
}

func isBasicText(typ types.Type) bool { return isString(typ) || isInt(typ) || isBool(typ) }

// isPlainText reports whether values of type typ look the same with %#v and %d or %t.
func isPlainText(typ types.Type) bool {
	basic, ok := typ.(*types.Basic)

	return ok && (isInt(basic) && !isUnsigned(basic) && !isFloat(basic) || isBool(basic))
}

// target is a function that a call through a value can run, and the number of
// the type or function that makes it do so.
type target struct {
	number int
	fn     *ssa.Function
}

// targets returns what call, which has no callee that is known here, can run.
func (c *compiler) targets(call *ssa.CallCommon) []target {
	var targets []target

	if call.IsInvoke() {
		prog := c.pkg.ssa.Prog

		for _, number := range c.uses.implementers(call.Value.Type()) {
			methods := prog.MethodSets.MethodSet(c.uses.types[number-1])
			method := c.pkg.function(prog.MethodValue(methods.Lookup(call.Method.Pkg(), call.Method.Name())))

			if onlyReads(c.uses.types[number-1], call.Value.Parent()) {
				method = c.pkg.shims[pathErrors].Func("unseen")
			}

			targets = append(targets, target{number, method})
		}

		return targets
	}

	for i, function := range c.uses.funcs {
		if types.Identical(function.Signature, call.Signature()) {
			targets = append(targets, target{i + 1, function})
		}
	}

	return targets
}

// onlyReads reports whether the String method of typ only reads the value if printer calls it.
func onlyReads(typ types.Type, printer *ssa.Function) bool {
	if !isPrinter(printer) {
		return false
	}

	ofLog := printer.Pkg != nil && printer.Pkg.Pkg.Path() == shimPath+pathSlog

	return ofTime(typ) || ofLog && (isNamed(typ, pathSlog, "Attr") || isNamed(typ, pathSlog, "Value"))
}

// describeCall names what call calls as the source would.
func (p *Package) describeCall(call *ssa.CallCommon) string {
	switch {
	case call.IsInvoke():
		return p.describeValue(call.Value) + "." + call.Method.Name()
	case call.StaticCallee() == nil:
		return p.describeValue(call.Value)
	}

	function := call.StaticCallee()
	if function.Signature.Recv() != nil && len(call.Args) > 0 {
		return p.describeValue(call.Args[0]) + "." + function.Name()
	}

	return p.qualified(function.Pkg, function.Name())
}

func newUsage(opts Options) *usage {
	uses := new(usage)
	uses.open.numbers = map[int]bool{}
	uses.boxed, uses.runes, uses.missing = map[int]bool{}, map[string]bool{}, map[string]bool{}
	uses.visible, uses.noLending = map[*ssa.Parameter]bool{}, opts.EveryOrder
	uses.made = map[int]bool{}
	uses.pointed = map[int]bool{}
	uses.wide, uses.unset = opts.Wide, opts.Unset
	uses.clock.addLimits(opts.Limits)
	uses.ordered = map[string]bool{}

	for _, loop := range opts.Ordered {
		uses.ordered[loop] = true
	}

	return uses
}
