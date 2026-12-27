package translate

import (
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// A sync.Pool has a cell for its items and one for its field New. The items are
// the set of all <<x, n>> for which x is in the pool n times or more, so that
// it does not matter in which order they came. Get returns any of them or none,
// as Go promises nothing else.

const poolOperators = `WithItem(items, x) == items \cup {<<x, 1 + Cardinality({e \in items : e[1] = x})>>}
Takeable(items) == {e \in items : <<e[1], e[2] + 1>> \notin items} \cup {<<<<0, 0>>, 0>>}
`

// poolItems is the type of the cell for the items.
var poolItems = types.NewNamed(types.NewTypeName(token.NoPos, types.NewPackage("sync", "sync"), "items", nil), types.NewStruct(nil, nil), nil)

func isPoolItems(t types.Type) bool { return isSync(t, "items") }

// A sync.Cond has a cell for the goroutines that wait, first come first served,
// and those for its field L. Go gives out numbers instead, which only grow, so
// that a program that waits again and again would never repeat a state.

// condWaiters is the type of the cell for the goroutines that wait.
var condWaiters = types.NewNamed(types.NewTypeName(token.NoPos, types.NewPackage("sync", "sync"), "waiters", nil), types.NewStruct(nil, nil), nil)

func isCondWaiters(t types.Type) bool { return isSync(t, "waiters") }

// fieldsOf returns the struct t, or if it is a sync.Pool or sync.Cond, one in
// which the first field is its state and all others but New and L take no cells.
func fieldsOf(t types.Type) *types.Struct {
	st := t.Underlying().(*types.Struct)
	state := poolItems
	switch {
	case isCond(t):
		state = condWaiters
	case !isPool(t):
		return st
	}
	var fields []*types.Var
	for i := range st.NumFields() {
		f := st.Field(i)
		typ := f.Type()
		if i == 0 {
			typ = state
		} else if f.Name() != "New" && f.Name() != "L" {
			typ = types.NewStruct(nil, nil)
		}
		fields = append(fields, types.NewField(f.Pos(), f.Pkg(), f.Name(), typ, false))
	}
	return types.NewStruct(fields, nil)
}

// formatPool shows the items of a pool.
func (u *usage) formatPool(mem, items []any) string {
	var out []string
	for _, item := range items {
		out = append(out, u.formatItem(mem, item.([]any)[0]))
	}
	slices.Sort(out)
	return "[" + strings.Join(out, " ") + "]"
}

func (u *usage) formatItem(mem []any, item any) string {
	return u.formatValue(mem, item, types.NewInterfaceType(nil, nil), 1)
}
