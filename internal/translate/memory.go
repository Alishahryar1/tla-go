package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Memory is a sequence of cells, as in a real machine, so a pointer is just an
// index into it and nil is 0. Package variables come first, at fixed addresses,
// and allocation appends cells. An integer, boolean, pointer, channel, mutex or
// WaitGroup takes one cell, and a struct the cells of its fields in order.
//
// In a local variable a struct is the sequence of its cells.

// structOf returns t as a struct whose fields have cells of their own. The
// types of package sync are opaque: their fields are not for us to look at.
func structOf(t types.Type) (*types.Struct, bool) {
	if n, ok := types.Unalias(t).(*types.Named); ok && n.Obj().Pkg() != nil {
		if path := n.Obj().Pkg().Path(); path == "sync" || path == "sync/atomic" {
			return nil, false
		}
	}
	st, ok := t.Underlying().(*types.Struct)
	return st, ok
}

// zeros returns the cells of the zero value of t. Types that are not supported
// take a cell that nothing can read or write.
func zeros(t types.Type) []string {
	if st, ok := structOf(t); ok {
		var cells []string
		for f := range st.Fields() {
			cells = append(cells, zeros(f.Type())...)
		}
		return cells
	}
	if isBool(t) || isMutex(t) {
		return []string{"FALSE"}
	}
	return []string{"0"}
}

func size(t types.Type) int { return len(zeros(t)) }

// zeroValue returns the zero value of t as held in a local variable.
func zeroValue(t types.Type) string {
	if _, ok := structOf(t); ok {
		return tuple(zeros(t))
	}
	return zeros(t)[0]
}

// offset returns the position of a field's first cell in its struct.
func offset(st *types.Struct, field int) int {
	n := 0
	for i := range field {
		n += size(st.Field(i).Type())
	}
	return n
}

// lockIn returns the type in t, if any, that must not be copied.
func lockIn(t types.Type) string {
	if st, ok := structOf(t); ok {
		for f := range st.Fields() {
			if name := lockIn(f.Type()); name != "" {
				return name
			}
		}
	}
	switch {
	case isMutex(t):
		return "sync.Mutex"
	case isWaitGroup(t):
		return "sync.WaitGroup"
	}
	return ""
}

// checkType fails unless values of type t can be held in a local variable.
func (c *compiler) checkType(t types.Type, pos token.Pos) {
	_, isStruct := structOf(t)
	switch {
	case lockIn(t) != "":
		c.unsupported(pos, "copying a %s", lockIn(t))
	case !isInt(t) && !isBool(t) && !isPointer(t) && !isChan(t) && !isStruct:
		c.unsupported(pos, "values of type %s", t)
	}
}

func load(mem, addr string, t types.Type) string {
	if _, ok := structOf(t); ok {
		return fmt.Sprintf("SubSeq(%s, %s, %s + %d)", mem, addr, addr, size(t)-1)
	}
	return fmt.Sprintf("%s[%s]", mem, addr)
}

func store(mem, addr string, t types.Type, val string) string {
	if _, ok := structOf(t); ok {
		return fmt.Sprintf("Store(%s, %s, %s)", mem, addr, val)
	}
	return fmt.Sprintf("[%s EXCEPT ![%s] = %s]", mem, addr, val)
}

func elem(ptr types.Type) types.Type { return ptr.Underlying().(*types.Pointer).Elem() }

// neverNil reports whether a pointer needs no nil check.
func neverNil(v ssa.Value) bool {
	switch v.(type) {
	case *ssa.Global, *ssa.Alloc, *ssa.FieldAddr: // FieldAddr has checked its operand
		return true
	}
	return false
}

// private reports whether addr is in a variable that only its own function
// uses, and only directly. No other goroutine can see it, so using it is not a
// shared operation.
func private(addr ssa.Value) bool {
	switch addr := addr.(type) {
	case *ssa.FieldAddr:
		return private(addr.X)
	case *ssa.Alloc:
		return onlyDirectUses(addr)
	}
	return false
}

func onlyDirectUses(addr ssa.Value) bool {
	for _, use := range *addr.Referrers() {
		switch use := use.(type) {
		case *ssa.DebugRef:
		case *ssa.UnOp: // a load
		case *ssa.Store:
			if use.Val == addr {
				return false
			}
		case *ssa.FieldAddr:
			if !onlyDirectUses(use) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// describeAddr names the variable at addr as the source would.
func describeAddr(addr ssa.Value) string {
	switch v := addr.(type) {
	case *ssa.FieldAddr:
		st := elem(v.X.Type()).Underlying().(*types.Struct)
		return describeAddr(v.X) + "." + st.Field(v.Field).Name()
	case *ssa.UnOp: // a pointer that was itself read from memory
		if v.Op == token.MUL {
			return describeAddr(v.X)
		}
	case *ssa.Alloc:
		if v.Comment != "" && !strings.Contains(v.Comment, " ") && v.Comment != "complit" && v.Comment != "new" {
			return v.Comment
		}
	case *ssa.Global, *ssa.Parameter, *ssa.FreeVar:
		return v.Name()
	case *ssa.Phi:
		if v.Comment != "" {
			return v.Comment
		}
	}
	return "a " + types.TypeString(elem(addr.Type()), func(*types.Package) string { return "" })
}

// format shows the variable of type t at addr in a memory that TLC reported.
func format(mem []any, addr int, t types.Type, depth int) string {
	cell := func() any { return mem[addr-1] }
	if st, ok := structOf(t); ok {
		var fields []string
		for i := range st.NumFields() {
			f := st.Field(i)
			if s := format(mem, addr+offset(st, i), f.Type(), depth); s != "" {
				fields = append(fields, f.Name()+":"+s)
			}
		}
		return "{" + strings.Join(fields, " ") + "}"
	}
	switch {
	case isMutex(t):
		if cell() == true {
			return "locked"
		}
		return "unlocked"
	case isChan(t):
		target := int(cell().(float64))
		if target == 0 {
			return "nil"
		}
		return formatChan(mem[target-1].(map[string]any), t.Underlying().(*types.Chan).Elem())
	case isPointer(t):
		target := int(cell().(float64))
		if target == 0 {
			return "nil"
		}
		if depth == 0 || size(elem(t)) == 0 {
			return "&..."
		}
		return "&" + format(mem, target, elem(t), depth-1)
	case isInt(t) || isBool(t) || isWaitGroup(t):
		return fmt.Sprint(cell())
	}
	return "" // not supported, so there is nothing to show
}
