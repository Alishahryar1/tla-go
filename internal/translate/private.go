package translate

import (
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Most variables whose address a function takes are still its own: it only lends them to
// methods, which use them and forget the pointer. No other goroutine can see such a variable,
// so using it is not a shared operation, and needs no step of its own.
//
// In a function that gets the pointer, that depends on the callers. So usage has the
// parameters that can refer to memory which others can see. A call adds those for which it
// does not lend private memory, and translation is repeated until there are no more.

// private reports whether val is in, or a slice of, memory that only its own function uses,
// and functions that it lends it to. The function may return it: it is then done with it.
func (c *compiler) private(val ssa.Value) bool {
	known, ok := c.privates[val]
	if !ok {
		owned := &ownership{
			c: c, checked: map[ssa.Value]bool{}, lent: map[*ssa.Function]bool{}, returned: map[*ssa.Function]bool{},
		}
		known = !c.isPartOfVisible(val) && owned.has(val) && !owned.givesBack()
		c.privates[val] = known
	}

	return known
}

// isPartOfVisible reports whether val is in, or a slice of, memory that is not private, so that it
// is not private either. A table can have thousands of elements, and this saves going through all
// uses of the table for each of them.
func (c *compiler) isPartOfVisible(val ssa.Value) bool {
	switch node := val.(type) {
	case *ssa.FieldAddr:
		return !c.private(node.X)
	case *ssa.IndexAddr:
		return !c.private(node.X)
	case *ssa.Slice:
		return !c.private(node.X)
	default:
		return false
	}
}

// lend notes which parameters of function can refer to memory that is not private if it gets
// args, or anything if these are not known.
func (c *compiler) lend(function *ssa.Function, args []ssa.Value) {
	for index, param := range function.Params {
		if refers(param.Type()) && (index >= len(args) || !c.private(args[index])) {
			c.uses.visible[param] = true
		}
	}
}

// lentBy returns the arguments of the call at a spot if they can be private.
func (c *compiler) lentBy(here spot) []ssa.Value {
	call, ok := here.instr.(*ssa.Call)
	if !ok || here.site != nil || c.ordinary(call) == nil {
		return nil
	}

	return call.Call.Args
}

// refers reports whether private matters for values of type typ.
func refers(typ types.Type) bool { return isPointer(typ) || isSlice(typ) || isMap(typ) }

// ownership is a check whether memory is private. Everything that may refer to the same
// memory must come from allocations in the function, or be lent to it, and be used only
// directly.
type ownership struct {
	c        *compiler
	checked  map[ssa.Value]bool     // the values that are being checked, or have been
	lent     map[*ssa.Function]bool // the functions that get such memory
	returned map[*ssa.Function]bool // those that return some
}

// givesBack reports whether a function returns memory that it was lent, so that its caller
// has another reference to it.
func (o *ownership) givesBack() bool {
	for function := range o.lent {
		if o.returned[function] {
			return true
		}
	}

	return false
}

func (o *ownership) has(val ssa.Value) bool {
	if o.checked[val] {
		return true
	}

	o.checked[val] = true

	switch node := val.(type) {
	case *ssa.Const: // nil
		return true
	case *ssa.Parameter:
		o.lent[node.Parent()] = true

		return !o.c.uses.visible[node] && o.keeps(val)
	}

	from, ok := sources(val)
	if !ok {
		return false
	}

	for _, source := range from {
		if !o.has(source) {
			return false
		}
	}

	return o.keeps(val)
}

// keeps reports whether no use of val makes the memory visible elsewhere.
func (o *ownership) keeps(val ssa.Value) bool {
	return !slices.ContainsFunc(*val.Referrers(), func(use ssa.Instruction) bool { return o.leaks(val, use) })
}

// sources returns the values that can refer to the same memory as val because val
// is made from them. It fails if val can come from elsewhere.
func sources(val ssa.Value) ([]ssa.Value, bool) {
	switch node := val.(type) {
	case *ssa.Alloc, *ssa.MakeSlice, *ssa.MakeMap:
		return nil, true
	case *ssa.Convert:
		return nil, isString(node.X.Type()) && isSlice(node.Type())
	case *ssa.FieldAddr:
		return []ssa.Value{node.X}, true
	case *ssa.IndexAddr:
		return []ssa.Value{node.X}, true
	case *ssa.Slice:
		return []ssa.Value{node.X}, true
	case *ssa.Phi:
		return node.Edges, true
	case *ssa.Call:
		if bulkOp(&node.Call) == Append {
			return node.Call.Args[:1], true
		}
	}

	return nil, false
}

// leaks reports whether use makes the memory that val refers to visible elsewhere.
func (o *ownership) leaks(val ssa.Value, use ssa.Instruction) bool {
	switch use := use.(type) {
	case *ssa.DebugRef, *ssa.UnOp, *ssa.BinOp, *ssa.Lookup, *ssa.Range:
		return false
	case *ssa.Return:
		o.returned[use.Parent()] = true

		return false
	case *ssa.MapUpdate:
		return use.Key == val || use.Value == val
	case *ssa.Store:
		return use.Val == val
	case *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Slice, *ssa.Phi:
		other, ok := use.(ssa.Value)

		return !ok || !o.has(other)
	case *ssa.Call:
		return o.leaksIn(val, use)
	default:
		return !becomesText(use)
	}
}

// becomesText reports whether instr only serves to make a text from what it converts.
func becomesText(instr ssa.Instruction) bool {
	switch inst := instr.(type) {
	case *ssa.Convert:
		return isTextOfSlice(inst)
	case *ssa.MakeInterface:
		return isPrinted(inst) && isPlain(inst.X.Type())
	default:
		return false
	}
}

// leaksIn does it for a call that val is an argument of.
func (o *ownership) leaksIn(val ssa.Value, call *ssa.Call) bool {
	builtin, ok := call.Call.Value.(*ssa.Builtin)
	if !ok {
		return !keepsNothing(call.Call.StaticCallee()) && !o.lends(val, call)
	}

	if builtin.Name() == builtinAppend { // which copies the elements of its second argument
		return call.Call.Args[0] == val && !o.has(call)
	}

	return !slices.Contains([]string{builtinLen, builtinCap, builtinCopy, builtinClear, builtinDelete}, builtin.Name())
}

// lends reports whether the function that call runs only uses val while it runs.
func (o *ownership) lends(val ssa.Value, call *ssa.Call) bool {
	function := o.c.ordinary(call)
	if function == nil {
		return false
	}

	o.lent[function] = true

	for index, arg := range call.Call.Args {
		param := function.Params[index]
		if arg != val || o.checked[param] {
			continue
		}

		o.checked[param] = true

		if !o.keeps(param) {
			return false
		}
	}

	return true
}

// ordinary returns the function that call runs with the arguments that it has in the source.
// It returns nil if that is not known, or if there is something special about the call.
func (c *compiler) ordinary(call *ssa.Call) *ssa.Function {
	if op, _ := sharedOp(call); op != None || call.Call.StaticCallee() == nil || c.uses.noLending {
		return nil
	}

	if _, special := c.pkg.calls[call.Pos()]; special {
		return nil
	}

	function := c.variant(c.pkg.function(call.Call.StaticCallee()))
	if !hasBody(function) || len(function.Params) != len(call.Call.Args) {
		return nil
	}

	return function
}
