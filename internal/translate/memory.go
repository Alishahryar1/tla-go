package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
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
	switch {
	case isBool(t) || isMutex(t):
		return []string{"FALSE"}
	case isString(t):
		return []string{`""`}
	case types.IsInterface(t):
		return []string{nilInterface}
	case isFunc(t):
		return []string{nilFunc}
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
	case !isInt(t) && !isBool(t) && !isString(t) && !isPointer(t) && !isChan(t) && !isFunc(t) && !types.IsInterface(t) && !isStruct:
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

// describeValue names a value as the source would.
func describeValue(v ssa.Value) string {
	switch v := v.(type) {
	case *ssa.ChangeType:
		return describeValue(v.X)
	case *ssa.ChangeInterface:
		return describeValue(v.X)
	case *ssa.MakeInterface:
		return describeValue(v.X)
	case *ssa.UnOp:
		if v.Op == token.MUL {
			return describeAddr(v.X)
		}
	case *ssa.Call:
		return describeCall(&v.Call) + "()"
	case *ssa.Parameter, *ssa.FreeVar, *ssa.Global:
		return v.Name()
	case *ssa.MakeClosure:
		return v.Fn.Name()
	case *ssa.Const:
		return "nil"
	}
	if refs := v.Referrers(); refs != nil {
		for _, use := range *refs {
			if d, ok := use.(*ssa.DebugRef); ok {
				if id, ok := d.Expr.(*ast.Ident); ok {
					return id.Name
				}
			}
		}
	}
	return "a " + types.TypeString(v.Type(), func(*types.Package) string { return "" })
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

// format shows the value of type t in the first of cells, which are part of
// mem or a value in it, as TLC reported them.
func (u *usage) format(mem, cells []any, t types.Type, depth int) string {
	cell := func() any { return cells[0] }
	if st, ok := structOf(t); ok {
		if s, ok := formatContext(cells, t); ok {
			return s
		}
		var fields []string
		for i := range st.NumFields() {
			f := st.Field(i)
			if s := u.format(mem, cells[offset(st, i):], f.Type(), depth); s != "" {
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
		return strings.TrimPrefix("&"+u.format(mem, mem[target-1:], elem(t), depth-1), "&context ")
	case types.IsInterface(t):
		val := cell().([]any)
		n := int(val[0].(float64))
		if n == 0 {
			return "nil"
		}
		held := val[1:]
		if _, ok := structOf(u.types[n-1]); ok {
			held = val[1].([]any)
		}
		return u.format(mem, held, u.types[n-1], depth)
	case isFunc(t):
		if n := int(cell().([]any)[0].(float64)); n > 0 {
			return u.funcs[n-1].Name()
		}
		return "nil"
	case isString(t):
		return strconv.Quote(unquote(cell().(string)))
	case isInt(t) || isBool(t) || isWaitGroup(t):
		return fmt.Sprint(cell())
	}
	return "" // not supported, so there is nothing to show
}

// formatContext shows the contexts of the replacement of package context by
// their state instead of their fields.
func formatContext(cells []any, t types.Type) (string, bool) {
	n, ok := t.(*types.Named)
	if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != shimPath+"context" {
		return "", false
	}
	switch name := n.Obj().Name(); name {
	case "node":
		errField := cells[offset(t.Underlying().(*types.Struct), 2)].([]any)
		if errField[0].(float64) == 0 {
			return "context active", true
		}
		return "context canceled", true
	case "canceledError":
		return "context Canceled", true
	default:
		return name, true
	}
}
