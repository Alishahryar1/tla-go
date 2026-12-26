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

// poolStruct returns the struct t, or if it is a sync.Pool, one in which the
// first field is the items and all others but New take no cells.
func poolStruct(t types.Type) *types.Struct {
	st := t.Underlying().(*types.Struct)
	if !isPool(t) {
		return st
	}
	var fields []*types.Var
	for i := range st.NumFields() {
		f := st.Field(i)
		typ := f.Type()
		if i == 0 {
			typ = poolItems
		} else if f.Name() != "New" {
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
