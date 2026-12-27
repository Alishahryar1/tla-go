package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Memory has numbered cells, as in a real machine, so a pointer is just the number
// of one and nil is 0. Package variables come first, at fixed addresses. Each
// goroutine appends the variables it makes to a part of memory of its own: if there
// was only one part, every order in which goroutines can get there would be a state
// of its own. An integer, boolean, pointer, channel, map, mutex or WaitGroup takes
// one cell, and a struct or array the cells of its fields or elements in order.
//
// The cell of an RWMutex is the number of its readers, or -1 if it is locked. A
// writer that finds n readers makes it -1 - n, which keeps new readers out. The
// readers count it up from there, so that the last one leaves it locked for the
// writer.
//
// In a local variable a struct or array is the sequence of its cells.

// structOf returns typ as a struct whose fields have cells of their own. The
// types of package sync are opaque: their fields are not for us to look at.
func structOf(typ types.Type) (*types.Struct, bool) {
	if isPool(typ) || isCond(typ) || isBuilder(typ) {
		return fieldsOf(typ), true
	}

	named, isNamed := types.Unalias(typ).(*types.Named)
	if isNamed && (isIn(named, pathSync) || isIn(named, pathAtomic) || isMoment(typ)) {
		return nil, false
	}

	structure, ok := typ.Underlying().(*types.Struct)

	return structure, ok
}

// zeros returns the cells of the zero value of typ. Types that are not supported
// take a cell that nothing can read or write.
func zeros(typ types.Type) []string {
	if structure, ok := structOf(typ); ok {
		var cells []string
		for field := range structure.Fields() {
			cells = append(cells, zeros(field.Type())...)
		}

		return cells
	}

	if array, ok := arrayOf(typ); ok {
		return slices.Repeat(zeros(array.Elem()), int(array.Len()))
	}

	if inner := atomicElem(typ); inner != nil {
		return zeros(inner)
	}

	return []string{zeroCell(typ)}
}

// zeroCell does it for a type that takes one cell.
func zeroCell(typ types.Type) string {
	switch {
	case isPoolItems(typ):
		return "{}"
	case isCondWaiters(typ):
		return emptyTuple
	case isSyncMap(typ):
		return "NewMap"
	case isMutex(typ):
		return tlaFalse
	case isMoment(typ):
		return zeroTime
	case isSlice(typ):
		return nilSlice
	case types.IsInterface(typ):
		return nilInterface
	case isFunc(typ):
		return nilFunc
	default:
		return zeroBasic(typ)
	}
}

func zeroBasic(typ types.Type) string {
	switch {
	case isBool(typ):
		return tlaFalse
	case isString(typ):
		return `""`
	case isFloat(typ):
		return zeroFloat
	case isDuration(typ):
		return "<<0, 0>>"
	case isWide(typ):
		return "Zero"
	default:
		return "0"
	}
}

// size returns the number of cells of typ.
func size(typ types.Type) int {
	if structure, ok := structOf(typ); ok {
		return offset(structure, structure.NumFields())
	}

	if array, ok := arrayOf(typ); ok {
		return int(array.Len()) * size(array.Elem())
	}

	return 1
}

// zeroCells returns the cells of the zero value of typ as a sequence.
func zeroCells(typ types.Type) string {
	if array, ok := arrayOf(typ); ok {
		return fmt.Sprintf("Zeros(%d, %s)", array.Len(), tuple(zeros(array.Elem())))
	}

	return tuple(zeros(typ))
}

// zeroValue returns the zero value of typ as held in a local variable.
func zeroValue(typ types.Type) string {
	if aggregate(typ) {
		return zeroCells(typ)
	}

	return zeros(typ)[0]
}

// offset returns the position of a field's first cell in its struct.
func offset(structure *types.Struct, field int) int {
	cells := 0
	for i := range field {
		cells += size(structure.Field(i).Type())
	}

	return cells
}

// lockIn returns the type in typ, if any, that must not be copied.
func lockIn(typ types.Type) string {
	if isLock(typ) {
		return types.TypeString(types.Unalias(typ), nil)
	}

	if structure, ok := structOf(typ); ok {
		for field := range structure.Fields() {
			if name := lockIn(field.Type()); name != "" {
				return name
			}
		}
	}

	if array, ok := arrayOf(typ); ok {
		return lockIn(array.Elem())
	}

	return ""
}

// isLock reports whether typ itself must not be copied.
func isLock(typ types.Type) bool {
	return isTimer(typ) || atomicElem(typ) != nil ||
		isAny(typ, isMutex, isRWMutex, isWaitGroup, isOnce, isPool, isCond, isSyncMap)
}

func isTimer(typ types.Type) bool { return isTime(typ, "Timer") || isTime(typ, "Ticker") }

// isAny reports whether any of the kinds holds for typ.
func isAny(typ types.Type, kinds ...func(types.Type) bool) bool {
	return slices.ContainsFunc(kinds, func(is func(types.Type) bool) bool { return is(typ) })
}

// checkType fails unless values of type typ can be held in a local variable.
func (c *compiler) checkType(typ types.Type, pos token.Pos) {
	if name := lockIn(typ); name != "" {
		c.unsupportedf(pos, "copying a %s", name)
	}

	if !isAny(typ, isReal, isPointer, aggregate, isBool, isString, isSlice, types.IsInterface, isMap, isChan, isFunc,
		isMoment) {
		c.unsupportedf(pos, "values of type %s", typ)
	}
}

// checkCopy is checkType for a value that is about to be copied. A new value may
// have locks in it, since nothing has used them yet; go vet makes the same
// exceptions. If a copied lock was used after all, the copy is in the same state
// as in Go.
func (c *compiler) checkCopy(val ssa.Value, pos token.Pos) {
	if lockIn(val.Type()) == "" || !isNew(val) {
		c.checkType(val.Type(), pos)
	}
}

// isNew reports whether val is a zero value, a composite literal, or the result
// of a function, which must be new as well for the function to return it. What
// the result points to is probably new, but not if it is a timer, whose copies do
// not work.
func isNew(val ssa.Value) bool {
	switch val := val.(type) {
	case *ssa.Const, *ssa.Call:
		return true
	case *ssa.Extract:
		return isNew(val.Tuple)
	case *ssa.UnOp:
		switch from := val.X.(type) {
		case *ssa.Alloc:
			return !from.Heap && from.Comment == "complit"
		case *ssa.Call:
			return !anyCell(val.Type(), isTimer)
		}
	}

	return false
}

// inside returns the part of type typ of a struct or an array, from its cell first on.
func inside(val, first string, typ types.Type) string {
	if aggregate(typ) {
		return fmt.Sprintf("SubSeq(%s, %s, %s + %d)", val, first, first, size(typ)-1)
	}

	return fmt.Sprintf("%s[%s]", val, first)
}

// load returns the variable of type typ at addr.
func load(mem, addr string, typ types.Type) string {
	if aggregate(typ) {
		return fmt.Sprintf("Cells(%s, %s, %d)", mem, addr, size(typ))
	}

	return at(mem, addr)
}

// at returns the cell of mem at addr, and place where that is, for EXCEPT.
func at(mem, addr string) string { return fmt.Sprintf("At(%s, %s)", mem, addr) }

func place(addr string) string { return fmt.Sprintf("[Part(%s)][Cell(%s)]", addr, addr) }

func store(mem, addr string, typ types.Type, val string) string {
	if aggregate(typ) {
		return fmt.Sprintf("Store(%s, %s, %s)", mem, addr, val)
	}

	return fmt.Sprintf("[%s EXCEPT !%s = %s]", mem, place(addr), val)
}

// neverNil reports whether a pointer needs no nil check.
func neverNil(val ssa.Value) bool {
	switch val.(type) {
	case *ssa.Global, *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr: // the last two have checked their operand
		return true
	}

	return false
}

// private reports whether val is in, or a slice of, memory that only its own
// function uses. No other goroutine can see it, so using it is not a shared
// operation. The function may return it: it is then done with it.
func private(val ssa.Value) bool { return owned{}.has(val) }

// owned has the values that are being checked, or have been. Everything that may
// refer to the same memory must come from allocations in the function and be used
// only directly.
type owned map[ssa.Value]bool

func (o owned) has(val ssa.Value) bool {
	if o[val] {
		return true
	}

	o[val] = true

	if _, isNil := val.(*ssa.Const); isNil {
		return true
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
func (o owned) leaks(val ssa.Value, use ssa.Instruction) bool {
	switch use := use.(type) {
	case *ssa.DebugRef, *ssa.UnOp, *ssa.BinOp, *ssa.Return, *ssa.Lookup, *ssa.Range:
		return false
	case *ssa.Convert, *ssa.MakeInterface:
		return !becomesText(use)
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
		return true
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
func (o owned) leaksIn(val ssa.Value, call *ssa.Call) bool {
	builtin, ok := call.Call.Value.(*ssa.Builtin)
	if !ok {
		return !keepsNothing(call.Call.StaticCallee())
	}

	if builtin.Name() == builtinAppend { // which copies the elements of its second argument
		return call.Call.Args[0] == val && !o.has(call)
	}

	return !slices.Contains([]string{builtinLen, builtinCap, builtinCopy, builtinClear, builtinDelete}, builtin.Name())
}

// describeValue names a value as the source would.
func (p *Package) describeValue(val ssa.Value) string {
	switch node := val.(type) {
	case *ssa.ChangeType, *ssa.ChangeInterface, *ssa.MakeInterface:
		if instr, ok := node.(ssa.Instruction); ok {
			return p.describeValue(*instr.Operands(nil)[0])
		}
	case *ssa.UnOp:
		if node.Op == token.MUL {
			return p.describeAddr(node.X)
		}
	case *ssa.Call:
		return p.describeCall(&node.Call) + "()"
	case *ssa.Global:
		return p.qualified(node.Pkg, node.Name())
	case *ssa.Parameter, *ssa.FreeVar, *ssa.Builtin:
		return node.Name()
	case *ssa.MakeClosure:
		return node.Fn.Name()
	case *ssa.Const:
		return describeConst(node)
	}

	return describeOther(val)
}

func describeConst(known *ssa.Const) string {
	if known.Value == nil {
		return nilText
	}

	return known.Value.String()
}

// describeOther names a value by the variable that holds it or by its type.
func describeOther(val ssa.Value) string {
	if name := sourceName(val); name != "" {
		return name
	}

	return "a " + shortName(val.Type())
}

// sourceName returns the name of the variable that holds val, if any.
func sourceName(val ssa.Value) string {
	refs := val.Referrers()
	if refs == nil {
		return ""
	}

	for _, use := range *refs {
		if debug, ok := use.(*ssa.DebugRef); ok {
			if ident, ok := debug.Expr.(*ast.Ident); ok {
				return ident.Name
			}
		}
	}

	return ""
}

// shortName returns the name of typ without the package that it is from.
func shortName(typ types.Type) string {
	return types.TypeString(typ, func(*types.Package) string { return "" })
}

func (p *Package) describeIndex(index ssa.Value) string {
	if name := p.describeValue(index); !strings.HasPrefix(name, "a ") {
		return name
	}

	return "..."
}

// describeAddr names the variable at addr as the source would.
func (p *Package) describeAddr(addr ssa.Value) string {
	switch val := addr.(type) {
	case *ssa.FieldAddr:
		return p.describeAddr(val.X) + "." + structType(elem(val.X.Type())).Field(val.Field).Name()
	case *ssa.IndexAddr:
		return p.describeElem(val)
	case *ssa.UnOp: // a pointer that was itself read from memory
		if val.Op == token.MUL {
			return p.describeAddr(val.X)
		}
	case *ssa.Alloc:
		if isVariable(val) {
			return val.Comment
		}
	case *ssa.Global, *ssa.Parameter, *ssa.FreeVar:
		return p.describeValue(val)
	case *ssa.Phi:
		if val.Comment != "" {
			return val.Comment
		}
	}

	return "a " + shortName(elem(addr.Type()))
}

func (p *Package) describeElem(addr *ssa.IndexAddr) string {
	expr := p.describeAddr
	if isSlice(addr.X.Type()) {
		expr = p.describeValue
	}

	return expr(addr.X) + "[" + p.describeIndex(addr.Index) + "]"
}

// isVariable reports whether the comment of alloc is the name of a variable.
func isVariable(alloc *ssa.Alloc) bool {
	name := alloc.Comment

	return name != "" && !strings.Contains(name, " ") && name != "complit" && name != "new"
}
