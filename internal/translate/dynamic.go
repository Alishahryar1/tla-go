package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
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
)

// usage is what a model uses.
type usage struct {
	globals []*ssa.Global
	numbers typeutil.Map // of types
	types   []types.Type // by number, less one
	boxed   map[int]bool // the numbers of types that are put in interfaces
	funcs   []*ssa.Function
	clock   clockUse

	recovers bool // whether a deferred call can stop a panic
	exits    bool // whether a goroutine can call runtime.Goexit
	wide     bool // whether integers are wide
}

func (u *usage) size() int {
	n := 0
	for _, used := range []bool{u.recovers, u.exits} {
		if used {
			n++
		}
	}
	return n + len(u.globals) + len(u.types) + len(u.boxed) + len(u.funcs) + u.clock.size()
}

func (u *usage) typeNumber(t types.Type) int {
	if n, ok := u.numbers.At(t).(int); ok {
		return n
	}
	u.types = append(u.types, t)
	u.numbers.Set(t, len(u.types))
	return len(u.types)
}

func (u *usage) funcNumber(fn *ssa.Function) int {
	i := slices.Index(u.funcs, fn)
	if i < 0 {
		u.funcs = append(u.funcs, fn)
		return len(u.funcs)
	}
	return i + 1
}

// implementers returns the numbers of the types in interfaces that implement t.
func (u *usage) implementers(t types.Type) []int {
	var out []int
	for i, typ := range u.types {
		if u.boxed[i+1] && types.Implements(typ, t.Underlying().(*types.Interface)) {
			out = append(out, i+1)
		}
	}
	return out
}

// funcValue returns the value of fn with the captured values.
func (c *compiler) funcValue(fn *ssa.Function, captured []string, pos token.Pos) string {
	fn = c.pkg.function(fn)
	c.needsBody(fn, pos, "using")
	c.entered(fn, pos)
	return tuple(append([]string{fmt.Sprint(c.uses.funcNumber(fn))}, captured...))
}

func (c *compiler) makeInterface(r *run, in *ssa.MakeInterface) string {
	t := in.X.Type()
	c.checkType(t, c.pos(in))
	if hasTime(t) { // interfaces can be compared
		c.unsupported(c.pos(in), "a %s in an interface", t)
	}
	n := c.uses.typeNumber(t)
	c.uses.boxed[n] = true
	return tuple([]string{fmt.Sprint(n), c.operand(r, in.X, c.pos(in))})
}

// typeAssert translates x.(T), returning the text before the rest of the step.
func (c *compiler) typeAssert(r *run, b *ssa.BasicBlock, i int, in *ssa.TypeAssert) string {
	x, t := c.operand(r, in.X, c.pos(in)), in.AssertedType
	c.checkType(t, c.pos(in))
	val, holds := x+"[2]", ""
	if types.IsInterface(t) {
		var numbers []string
		for _, n := range c.uses.implementers(t) {
			numbers = append(numbers, fmt.Sprint(n))
		}
		val, holds = x, fmt.Sprintf("%s[1] \\in {%s}", x, strings.Join(numbers, ", "))
	} else {
		holds = fmt.Sprintf("%s[1] = %d", x, c.uses.typeNumber(t))
	}
	if in.CommaOk {
		return c.bind(r, r.top(), in, fmt.Sprintf("IF %s THEN <<%s, TRUE>> ELSE <<%s, FALSE>>", holds, val, zeroValue(t)))
	}
	short := types.TypeString(t, func(*types.Package) string { return "" })
	return fmt.Sprintf("IF ~(%s)\nTHEN %s\nELSE ", holds, c.crash(r, b, i, nil, "interface conversion: the value is not of type "+short)) +
		c.bind(r, r.top(), in, val)
}

// uncomparable returns the numbers of the types in interfaces that cannot be
// compared.
func (u *usage) uncomparable() []string {
	var numbers []string
	for i, t := range u.types {
		if u.boxed[i+1] && !types.Comparable(t) {
			numbers = append(numbers, fmt.Sprint(i+1))
		}
	}
	return numbers
}

// compareCheck returns text that crashes if x and y, both interfaces, hold
// values of the same type and that type cannot be compared.
func (c *compiler) compareCheck(r *run, b *ssa.BasicBlock, i int, x, y string) string {
	numbers := c.uses.uncomparable()
	if len(numbers) == 0 {
		return ""
	}
	return fmt.Sprintf("IF %s[1] = %s[1] /\\ %s[1] \\in {%s}\nTHEN %s\nELSE ", x, y, x, strings.Join(numbers, ", "),
		c.crash(r, b, i, nil, "comparing uncomparable values"))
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

// evaluate returns the values that call needs: callee, if hasCallee, and the
// arguments.
func (c *compiler) evaluate(r *run, call ssa.CallInstruction) (callee string, args []string) {
	common, pos := call.Common(), c.pos(call)
	fn, why := c.pkg.callee(common)
	if why != "" {
		c.require(c.pkg.calls[common.Pos()].needs)
		c.unsupported(pos, "%s", why)
	}
	if b, ok := common.Value.(*ssa.Builtin); ok && fn == nil {
		c.unsupported(pos, "the builtin %s", b.Name())
	}
	if fn != nil {
		c.needsBody(fn, pos, "calling")
	}
	if common.IsInvoke() && common.Method.Pkg() != nil && common.Method.Pkg().Path() == "context" && common.Method.Name() == "Deadline" {
		c.unsupported(pos, "the Deadline of a context")
	}
	if hasCallee(common) {
		callee = c.operand(r, common.Value, pos)
	}
	for _, a := range c.arguments(common, pos) {
		if k, ok := a.(*ssa.Const); ok && fn != nil && isShim(fn) && fn.Name() != "Time_Add" {
			a = nearestDuration(k)
		}
		c.checkType(a.Type(), pos)
		args = append(args, c.operand(r, a, pos))
	}
	return callee, args
}

// perform runs call in new frames, given what evaluate returned. The call is at
// instruction i of b, or deferred at site.
func (c *compiler) perform(r *run, b *ssa.BasicBlock, i int, site *ssa.Defer, call *ssa.CallCommon, callee string, args []string) string {
	pos := c.pos(b.Instrs[i])
	if site != nil {
		pos = c.pos(site)
	}
	if fn, _ := c.pkg.callee(call); fn != nil {
		c.entered(fn, pos)
		return c.enter(r, fn, callee, args)
	}
	targets := c.targets(call)
	if call.IsInvoke() {
		args = append([]string{callee + "[2]"}, args...)
	}
	crash := c.crash(r, b, i, site, "nil pointer dereference")
	if len(targets) == 0 {
		return crash
	}
	var out strings.Builder
	fmt.Fprintf(&out, "IF %s[1] = 0\nTHEN %s\nELSE ", callee, crash)
	for k, t := range targets {
		c.needsBody(t.fn, pos, "calling")
		c.entered(t.fn, pos)
		branch := r.clone()
		if len(targets) > 1 {
			branch.branches++
		}
		body := c.enter(branch, t.fn, callee, args)
		if k < len(targets)-1 { // no other value is possible, so the last needs no test
			body = fmt.Sprintf("IF %s[1] = %d\nTHEN %s\nELSE ", callee, t.number, indent(body))
		}
		out.WriteString(body)
	}
	return out.String()
}

// typeNameOf returns the name of the type of what the interface value v holds.
func (u *usage) typeNameOf(v string) string {
	out := fmt.Sprintf(`IF %s[1] = 0 THEN "<nil>" ELSE `, v)
	for i, t := range u.types {
		if name := typeName(t); u.boxed[i+1] && name != "" {
			out += fmt.Sprintf("IF %s[1] = %d THEN %s ELSE ", v, i+1, quote(name))
		}
	}
	return fmt.Sprintf("%sAssert(FALSE, %q)", out, FormatError)
}

// textOf returns the text of the interface value v if it holds a string or, if
// basic, a number or boolean. For other types, the check fails.
func (u *usage) textOf(v string, basic bool) string {
	var out strings.Builder
	for i, t := range u.types {
		text := ""
		switch {
		case !u.boxed[i+1]:
		case isString(t):
			text = v + "[2]"
		case basic && isNumber(t) && !isDuration(t):
			text = u.text(v+"[2]", t)
		case basic && isBool(t):
			text = fmt.Sprintf(`IF %s[2] THEN "true" ELSE "false"`, v)
		}
		if text != "" {
			fmt.Fprintf(&out, "IF %s[1] = %d THEN %s ELSE ", v, i+1, text)
		}
	}
	return fmt.Sprintf("%sAssert(FALSE, %q)", out.String(), FormatError)
}

// target is a function that a call through a value can run, and the number of
// the type or function that makes it do so.
type target struct {
	number int
	fn     *ssa.Function
}

// targets returns what call, which has no callee that is known here, can run.
func (c *compiler) targets(call *ssa.CallCommon) (targets []target) {
	if call.IsInvoke() {
		for _, n := range c.uses.implementers(call.Value.Type()) {
			sel := c.pkg.ssa.Prog.MethodSets.MethodSet(c.uses.types[n-1]).Lookup(call.Method.Pkg(), call.Method.Name())
			targets = append(targets, target{n, c.pkg.function(c.pkg.ssa.Prog.MethodValue(sel))})
		}
		return targets
	}
	for k, fn := range c.uses.funcs {
		if types.Identical(fn.Signature, call.Signature()) {
			targets = append(targets, target{k + 1, fn})
		}
	}
	return targets
}

// describeCall names what call calls as the source would.
func (p *Package) describeCall(call *ssa.CallCommon) string {
	switch {
	case call.IsInvoke():
		return p.describeValue(call.Value) + "." + call.Method.Name()
	case call.StaticCallee() == nil:
		return p.describeValue(call.Value)
	}
	fn := call.StaticCallee()
	if fn.Signature.Recv() != nil && len(call.Args) > 0 {
		return p.describeValue(call.Args[0]) + "." + fn.Name()
	}
	return p.qualified(fn.Pkg, fn.Name())
}
