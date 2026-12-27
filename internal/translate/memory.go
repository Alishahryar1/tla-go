package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Memory is a sequence of cells, as in a real machine, so a pointer is just an
// index into it and nil is 0. Package variables come first, at fixed addresses,
// and allocation appends cells. An integer, boolean, pointer, channel, map, mutex or
// WaitGroup takes one cell, and a struct or array the cells of its fields or
// elements in order.
//
// The cell of an RWMutex is the number of its readers, or -1 if it is locked. A
// writer that finds n readers makes it -1 - n, which keeps new readers out. The
// readers count it up from there, so that the last one leaves it locked for the
// writer.
//
// In a local variable a struct or array is the sequence of its cells.

// structOf returns t as a struct whose fields have cells of their own. The
// types of package sync are opaque: their fields are not for us to look at.
func structOf(t types.Type) (*types.Struct, bool) {
	if isPool(t) || isCond(t) {
		return fieldsOf(t), true
	}
	if n, ok := types.Unalias(t).(*types.Named); ok && n.Obj().Pkg() != nil {
		if path := n.Obj().Pkg().Path(); path == "sync" || path == "sync/atomic" || isMoment(t) {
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
	if a, ok := arrayOf(t); ok {
		return slices.Repeat(zeros(a.Elem()), int(a.Len()))
	}
	if e := atomicElem(t); e != nil {
		return zeros(e)
	}
	switch {
	case isPoolItems(t):
		return []string{"{}"}
	case isCondWaiters(t):
		return []string{"<<>>"}
	case isSyncMap(t):
		return []string{"NewMap"}
	case isSlice(t):
		return []string{nilSlice}
	case isBool(t) || isMutex(t):
		return []string{"FALSE"}
	case isString(t):
		return []string{`""`}
	case isDuration(t):
		return []string{"<<0, 0>>"}
	case isMoment(t):
		return []string{zeroTime}
	case types.IsInterface(t):
		return []string{nilInterface}
	case isFunc(t):
		return []string{nilFunc}
	}
	if isWide(t) {
		return []string{"Zero"}
	}
	return []string{"0"}
}

// size returns the number of cells of t.
func size(t types.Type) int {
	if st, ok := structOf(t); ok {
		return offset(st, st.NumFields())
	}
	if a, ok := arrayOf(t); ok {
		return int(a.Len()) * size(a.Elem())
	}
	return 1
}

// zeroCells returns the cells of the zero value of t as a sequence.
func zeroCells(t types.Type) string {
	if a, ok := arrayOf(t); ok {
		return fmt.Sprintf("Zeros(%d, %s)", a.Len(), tuple(zeros(a.Elem())))
	}
	return tuple(zeros(t))
}

// zeroValue returns the zero value of t as held in a local variable.
func zeroValue(t types.Type) string {
	if aggregate(t) {
		return zeroCells(t)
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
	if isTime(t, "Timer") || isTime(t, "Ticker") || isPool(t) || isCond(t) || isSyncMap(t) {
		return types.TypeString(t, nil)
	}
	if st, ok := structOf(t); ok {
		for f := range st.Fields() {
			if name := lockIn(f.Type()); name != "" {
				return name
			}
		}
	}
	if a, ok := arrayOf(t); ok {
		return lockIn(a.Elem())
	}
	switch {
	case isMutex(t):
		return "sync.Mutex"
	case isRWMutex(t):
		return "sync.RWMutex"
	case isOnce(t):
		return "sync.Once"
	case atomicElem(t) != nil:
		return types.TypeString(t, nil)
	case isWaitGroup(t):
		return "sync.WaitGroup"
	}
	return ""
}

// checkType fails unless values of type t can be held in a local variable.
func (c *compiler) checkType(t types.Type, pos token.Pos) {
	switch {
	case lockIn(t) != "":
		c.unsupported(pos, "copying a %s", lockIn(t))
	case !isNumber(t) && !isBool(t) && !isString(t) && !isMoment(t) && !isPointer(t) && !isChan(t) && !isFunc(t) && !types.IsInterface(t) && !isSlice(t) && !isMap(t) && !aggregate(t):
		c.unsupported(pos, "values of type %s", t)
	}
}

// checkCopy is checkType for a value that is about to be copied. A new value may
// have locks in it, since nothing has used them yet; go vet makes the same
// exceptions. If a copied lock was used after all, the copy is in the same state
// as in Go.
func (c *compiler) checkCopy(v ssa.Value, pos token.Pos) {
	if lockIn(v.Type()) == "" || !isNew(v) {
		c.checkType(v.Type(), pos)
	}
}

// isNew reports whether v is a zero value, a composite literal, or the result of
// a function, which must be new as well for the function to return it. What the
// result points to is probably new, but not if it is a timer, whose copies do
// not work.
func isNew(v ssa.Value) bool {
	switch v := v.(type) {
	case *ssa.Const, *ssa.Call:
		return true
	case *ssa.Extract:
		return isNew(v.Tuple)
	case *ssa.UnOp:
		switch from := v.X.(type) {
		case *ssa.Alloc:
			return !from.Heap && from.Comment == "complit"
		case *ssa.Call:
			return !hasTimer(v.Type())
		}
	}
	return false
}

func hasTimer(t types.Type) bool {
	if isTime(t, "Timer") || isTime(t, "Ticker") {
		return true
	}
	if st, ok := structOf(t); ok {
		for f := range st.Fields() {
			if hasTimer(f.Type()) {
				return true
			}
		}
	}
	a, ok := arrayOf(t)
	return ok && hasTimer(a.Elem())
}

func load(mem, addr string, t types.Type) string {
	if aggregate(t) {
		return fmt.Sprintf("SubSeq(%s, %s, %s + %d)", mem, addr, addr, size(t)-1)
	}
	return fmt.Sprintf("%s[%s]", mem, addr)
}

func store(mem, addr string, t types.Type, val string) string {
	if aggregate(t) {
		return fmt.Sprintf("Store(%s, %s, %s)", mem, addr, val)
	}
	return fmt.Sprintf("[%s EXCEPT ![%s] = %s]", mem, addr, val)
}

func elem(ptr types.Type) types.Type { return ptr.Underlying().(*types.Pointer).Elem() }

// neverNil reports whether a pointer needs no nil check.
func neverNil(v ssa.Value) bool {
	switch v.(type) {
	case *ssa.Global, *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr: // the last two have checked their operand
		return true
	}
	return false
}

// private reports whether v is in, or a slice of, memory that only its own
// function uses. No other goroutine can see it, so using it is not a shared
// operation. The function may return it: it is then done with it.
func private(v ssa.Value) bool {
	seen := map[ssa.Value]bool{}
	var visit func(v ssa.Value) bool
	// Everything that may refer to the same memory must come from allocations
	// here and be used only directly.
	visit = func(v ssa.Value) bool {
		if seen[v] {
			return true
		}
		seen[v] = true
		var from []ssa.Value
		switch v := v.(type) {
		case *ssa.Alloc, *ssa.MakeSlice, *ssa.MakeMap:
		case *ssa.Const: // nil
			return true
		case *ssa.FieldAddr:
			from = []ssa.Value{v.X}
		case *ssa.IndexAddr:
			from = []ssa.Value{v.X}
		case *ssa.Slice:
			from = []ssa.Value{v.X}
		case *ssa.Phi:
			from = v.Edges
		case *ssa.Call:
			if bulkOp(&v.Call) != Append {
				return false
			}
			from = v.Call.Args[:1]
		default:
			return false
		}
		for _, x := range from {
			if !visit(x) {
				return false
			}
		}
		for _, use := range *v.Referrers() {
			switch use := use.(type) {
			case *ssa.DebugRef, *ssa.UnOp, *ssa.BinOp, *ssa.Return, *ssa.Lookup, *ssa.Range:
			case *ssa.MapUpdate:
				if use.Key == v || use.Value == v {
					return false
				}
			case *ssa.Store:
				if use.Val == v {
					return false
				}
			case *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Slice, *ssa.Phi:
				if !visit(use.(ssa.Value)) {
					return false
				}
			case *ssa.Call:
				b, ok := use.Call.Value.(*ssa.Builtin)
				if !ok {
					return false
				}
				switch b.Name() {
				case "len", "cap", "copy", "clear", "delete":
				case "append": // which copies the elements of its second argument
					if use.Call.Args[0] == v && !visit(use) {
						return false
					}
				default:
					return false
				}
			default:
				return false
			}
		}
		return true
	}
	return visit(v)
}

// describeValue names a value as the source would.
func (p *Package) describeValue(v ssa.Value) string {
	switch v := v.(type) {
	case *ssa.ChangeType:
		return p.describeValue(v.X)
	case *ssa.ChangeInterface:
		return p.describeValue(v.X)
	case *ssa.MakeInterface:
		return p.describeValue(v.X)
	case *ssa.UnOp:
		if v.Op == token.MUL {
			return p.describeAddr(v.X)
		}
	case *ssa.Call:
		return p.describeCall(&v.Call) + "()"
	case *ssa.Global:
		return p.qualified(v.Pkg, v.Name())
	case *ssa.Parameter, *ssa.FreeVar, *ssa.Builtin:
		return v.Name()
	case *ssa.MakeClosure:
		return v.Fn.Name()
	case *ssa.Const:
		if v.Value != nil {
			return v.Value.String()
		}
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

func (p *Package) describeIndex(v ssa.Value) string {
	if s := p.describeValue(v); !strings.HasPrefix(s, "a ") {
		return s
	}
	return "..."
}

// describeAddr names the variable at addr as the source would.
func (p *Package) describeAddr(addr ssa.Value) string {
	switch v := addr.(type) {
	case *ssa.FieldAddr:
		st := elem(v.X.Type()).Underlying().(*types.Struct)
		return p.describeAddr(v.X) + "." + st.Field(v.Field).Name()
	case *ssa.IndexAddr:
		x := ""
		if isSlice(v.X.Type()) {
			x = p.describeValue(v.X)
		} else {
			x = p.describeAddr(v.X)
		}
		return x + "[" + p.describeIndex(v.Index) + "]"
	case *ssa.UnOp: // a pointer that was itself read from memory
		if v.Op == token.MUL {
			return p.describeAddr(v.X)
		}
	case *ssa.Alloc:
		if v.Comment != "" && !strings.Contains(v.Comment, " ") && v.Comment != "complit" && v.Comment != "new" {
			return v.Comment
		}
	case *ssa.Global:
		return p.qualified(v.Pkg, v.Name())
	case *ssa.Parameter, *ssa.FreeVar:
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
		if isPool(t) {
			return u.formatPool(mem, cells[0].([]any))
		}
		if isCond(t) {
			l := st.Field(1)
			return fmt.Sprintf("{L:%s waiting:%d}", u.format(mem, cells[offset(st, 1):], l.Type(), depth), len(cells[0].([]any)))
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
	if a, ok := arrayOf(t); ok {
		return u.formatElems(mem, cells, a.Elem(), int(a.Len()), depth)
	}
	switch {
	case isMutex(t):
		if cell() == true {
			return "locked"
		}
		return "unlocked"
	case isRWMutex(t):
		switch n := int(cell().(float64)); {
		case n > 0:
			return fmt.Sprintf("read-locked(%d)", n)
		case n == 0:
			return "unlocked"
		case n == -1:
			return "locked"
		default:
			return fmt.Sprintf("read-locked(%d)+writer-waiting", -1-n)
		}
	case isOnce(t):
		return []string{"unused", "running", "done"}[int(cell().(float64))]
	case isSyncMap(t):
		value := types.NewInterfaceType(nil, nil)
		return u.formatMap(mem, cell().(map[string]any)["entries"].([]any), types.NewMap(value, value), depth)
	case atomicElem(t) != nil:
		return u.format(mem, cells, atomicElem(t), depth)
	case isChan(t):
		target := int(cell().(float64))
		if target == 0 {
			return "nil"
		}
		return formatChan(mem[target-1].(map[string]any), t.Underlying().(*types.Chan).Elem())
	case isSlice(t):
		s := cell().([]any)
		addr, n := int(s[0].(float64)), int(s[1].(float64))
		if addr == 0 {
			return "nil"
		}
		return u.formatElems(mem, mem[addr-1:], t.Underlying().(*types.Slice).Elem(), n, depth-1)
	case isMap(t):
		target := int(cell().(float64))
		if target == 0 {
			return "nil"
		}
		entries := mem[target-1].(map[string]any)["entries"].([]any)
		return u.formatMap(mem, entries, t.Underlying().(*types.Map), depth-1)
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
		return u.formatValue(mem, val[1], u.types[n-1], depth)
	case isFunc(t):
		if n := int(cell().([]any)[0].(float64)); n > 0 {
			return u.funcs[n-1].Name()
		}
		return "nil"
	case isString(t):
		return strconv.Quote(unquote(cell().(string)))
	case isDuration(t):
		return formatDuration(cell())
	case isMoment(t):
		return formatTime(cell())
	case isInt(t):
		return formatInt(cell(), t)
	case isBool(t) || isWaitGroup(t):
		return fmt.Sprint(cell())
	}
	return "" // not supported, so there is nothing to show
}

// formatValue shows a value of type t as held in a local variable.
func (u *usage) formatValue(mem []any, val any, t types.Type, depth int) string {
	if aggregate(t) {
		return u.format(mem, val.([]any), t, depth)
	}
	return u.format(mem, []any{val}, t, depth)
}

// maxShown is how many elements of a slice, array or map are shown.
const maxShown = 10

// formatElems shows n elements of type t, up to maxShown.
func (u *usage) formatElems(mem, cells []any, t types.Type, n, depth int) string {
	if depth < 0 && n > 0 {
		return "[...]"
	}
	var elems []string
	for i := range min(n, maxShown) {
		elems = append(elems, u.format(mem, cells[i*size(t):], t, depth))
	}
	if n > maxShown {
		elems = append(elems, "...")
	}
	return "[" + strings.Join(elems, " ") + "]"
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
