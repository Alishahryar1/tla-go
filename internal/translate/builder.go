package translate

import (
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A strings.Builder has two cells: its own address once it is used, and its text as a
// string. Its methods are atomic functions in the replacement of package strings, but
// unlike those of other packages they race with each other.

func isBuilder(typ types.Type) bool { return isNamed(typ, pathStrings, "Builder") }

// builderFields returns the type of a Builder's memory, given its struct.
func builderFields(structure *types.Struct) *types.Struct {
	self := structure.Field(0)
	text := types.NewField(token.NoPos, self.Pkg(), "text", types.Typ[types.String], false)

	return types.NewStruct([]*types.Var{self, text}, nil)
}

// keepsNothing reports whether function forgets the pointers and slices that it is
// given when it returns.
func keepsNothing(function *ssa.Function) bool {
	if function == nil || function.Pkg == nil {
		return false
	}

	if recv := function.Signature.Recv(); recv != nil {
		return isTextPointer(recv.Type())
	}

	switch strings.TrimPrefix(function.Pkg.Pkg.Path(), shimPath) {
	case pathStrings:
		return function.Name() == "Join" || strings.HasPrefix(function.Name(), "Builder_")
	case pathBytes:
		return !returnsMemory(function) || copiesBytes(function.Name())
	default:
		return false
	}
}

// isTextPointer reports whether typ is that of a pointer to a Builder or Buffer.
func isTextPointer(typ types.Type) bool {
	return isPointer(typ) && (isBuilder(elem(typ)) || isBuffer(elem(typ)))
}

func isBuffer(typ types.Type) bool { return isNamed(typ, pathBytes, "Buffer") }

// copiesBytes reports whether the function of package bytes with this name returns
// new slices, rather than parts of those that it is given.
func copiesBytes(name string) bool {
	return slices.Contains([]string{
		"Clone", "Join", "Repeat", "Replace", "ReplaceAll", "Runes", "Title", "ToLower", "ToTitle", "ToUpper", "ToValidUTF8",
	}, name)
}

// refersToText reports whether typ is that of memory which functions of packages
// strings and bytes use.
func refersToText(typ types.Type) bool {
	return isSlice(typ) || isTextPointer(typ)
}

// atomicText returns the call at a spot if it is one of an atomic function in the
// replacement of package strings, or of atomicBytes in that of package errors.
func atomicText(here spot) *ssa.Call {
	call, ok := here.instr.(*ssa.Call)
	if !ok || here.site != nil {
		return nil
	}

	function := call.Call.StaticCallee()
	if function == nil || !isAtomic(function) ||
		!slices.Contains([]string{shimPath + pathStrings, shimPath + pathErrors}, function.Pkg.Pkg.Path()) {
		return nil
	}

	return call
}

// ownsText reports whether the call at a spot is of such a function and no other
// goroutine can use what it works on.
func (c *compiler) ownsText(cur *run, here spot) bool {
	call := atomicText(here)

	return call != nil && !slices.ContainsFunc(call.Call.Args, func(arg ssa.Value) bool {
		return !isBasic(arg.Type(), types.IsConstType) && !cur.fresh[c.operand(cur, arg, c.pos(call))]
	})
}

// textAccesses returns the accesses to memory of the call at a spot, if it is of such
// a function.
func (c *compiler) textAccesses(cur *run, here spot) []string {
	call := atomicText(here)
	if call == nil {
		return nil
	}

	var accesses []string

	for index, arg := range call.Call.Args {
		expr := c.operand(cur, arg, c.pos(call))

		switch {
		case isSlice(arg.Type()):
			accesses = append(accesses, elemAccess(expr+"[1]", expr+"[2]", sliceType(arg.Type()).Elem(), false))
		case index == 0 && isPointer(arg.Type()):
			writes := call.Call.StaticCallee().Name() != "atomicText"
			accesses = append(accesses, access(expr, "2", writes, false))
		}
	}

	return accesses
}

// Functions of the standard library that work on strings or numbers often have loops, and each
// iteration would be a step. But what such a function does is only its result if it
// knows nothing that others can change. Then the call is a single expression.

// runsWhole reports whether calls of function are translated in that way: it takes
// only strings and other basic values, one of them a string unless it isMath,
// uses no variables, and neither panics nor calls what is not known here.
func (c *compiler) runsWhole(function *ssa.Function) bool {
	params := slices.Collect(function.Signature.Params().Variables())

	isText := func(param *types.Var) bool { return isString(param.Type()) }
	isOther := func(param *types.Var) bool {
		return !isBasic(param.Type(), types.IsConstType) || isDuration(param.Type())
	}

	return function.Signature.Recv() == nil && function.Parent() == nil && len(function.Blocks) > 1 &&
		(slices.ContainsFunc(params, isText) || isMath(function)) &&
		!slices.ContainsFunc(params, isOther) && c.isPure(function)
}

// wholeFunction returns the function that inst calls if it runsWhole and the call is
// not in one that does.
func (c *compiler) wholeFunction(cur *run, inst *ssa.Call) *ssa.Function {
	function, _ := c.pkg.callee(&inst.Call)
	if function == nil || cur.mode == whole || !c.runsWhole(function) {
		return nil
	}

	return function
}

// isMath reports whether function is in package math, math/bits or internal/strconv, or in
// the replacement of one. Those work only on their arguments.
func isMath(function *ssa.Function) bool {
	return function.Pkg != nil &&
		slices.Contains([]string{pathMath, pathBits, pathNumbers}, strings.TrimPrefix(function.Pkg.Pkg.Path(), shimPath))
}

// hasEffectKnown reports whether function has code, or is one without side effects that
// the translator knows.
func hasEffectKnown(function *ssa.Function) bool {
	_, isMath := mathFunction(function.Name())

	return len(function.Blocks) > 0 || isShim(function) && (isMath || isTextFunction(function.Name()))
}

// isPure reports whether function, given basic values, does nothing that others can
// notice and always returns.
func (c *compiler) isPure(function *ssa.Function) bool {
	if known, ok := c.pure[function]; ok {
		return known
	}

	c.pure[function] = false // if it is recursive

	if !isShim(function) && !isMath(function) || isAtomic(function) || !hasEffectKnown(function) {
		return false
	}

	for _, block := range function.Blocks {
		if slices.ContainsFunc(block.Instrs, func(instr ssa.Instruction) bool { return !c.isPureInstr(instr) }) {
			return false
		}
	}

	c.pure[function] = true

	return true
}

func (c *compiler) isPureInstr(instr ssa.Instruction) bool {
	switch inst := instr.(type) {
	case *ssa.Go, *ssa.Defer, *ssa.Send, *ssa.Select, *ssa.Panic, *ssa.MakeClosure:
		return false
	case *ssa.Call:
		if _, ok := inst.Call.Value.(*ssa.Builtin); ok {
			return true
		}

		function, _ := c.pkg.callee(&inst.Call)

		return function != nil && c.isPure(function)
	}

	return !slices.ContainsFunc(instr.Operands(nil), func(operand *ssa.Value) bool {
		_, ok := (*operand).(*ssa.Global)

		return ok
	})
}

// returnsMemory reports whether function returns what refers to memory that it makes.
func returnsMemory(function *ssa.Function) bool {
	for result := range function.Signature.Results().Variables() {
		if !isBasic(result.Type(), types.IsConstType) {
			return true
		}
	}

	return false
}

// runWhole translates a call of a function that runsWhole.
func (c *compiler) runWhole(cur *run, inst *ssa.Call, function *ssa.Function, args []string) string {
	pairs := returnsMemory(function)

	text, result := c.apart(cur, whole, pairs, func(inner *run) string {
		return c.enter(inner, function, "", args, nil)
	})
	if !pairs {
		return text + c.bind(cur, inst, result)
	}

	text += c.bind(cur, inst, result+"[1]") + cur.setMem(result+"[2]")
	if isSlice(inst.Type()) {
		cur.fresh[cur.top().env[inst]] = true
	}

	return text
}
