package translate

import (
	"go/token"
	"go/types"
)

// A sync.Pool has a cell for its items and one for its field New. The items are
// the set of all <<x, n>> for which x is in the pool n times or more, so that
// it does not matter in which order they came. Get returns any of them or none,
// as Go promises nothing else.

const poolOperators = `WithItem(items, x) == items \cup {<<x, 1 + Cardinality({e \in items : e[1] = x})>>}
Takeable(items) == {e \in items : <<e[1], e[2] + 1>> \notin items} \cup {<<<<0, 0>>, 0>>}
`

func isPoolItems(typ types.Type) bool { return isSync(typ, "items") }

// A sync.Cond has a cell for the goroutines that wait, first come first served,
// and those for its field L. Go gives out numbers instead, which only grow, so
// that a program that waits again and again would never repeat a state.

func isCondWaiters(typ types.Type) bool { return isSync(typ, "waiters") }

// fieldsOf returns the struct typ, or if it is a sync.Pool or sync.Cond, one in
// which the first field is its state and all others but New and L take no cells.
func fieldsOf(typ types.Type) *types.Struct {
	structure := structType(typ)
	if isBuilder(typ) {
		return builderFields(structure)
	}

	var state string

	switch {
	case isPool(typ):
		state = "items"
	case isCond(typ):
		state = "waiters"
	default:
		return structure
	}

	pkg := types.NewPackage(pathSync, pathSync)
	none := types.NewStruct(nil, nil)
	first := types.NewNamed(types.NewTypeName(token.NoPos, pkg, state, nil), none, nil)

	fields := make([]*types.Var, structure.NumFields())
	for index := range fields {
		field := structure.Field(index)

		kept := field.Type()
		if index == 0 {
			kept = first
		} else if field.Name() != "New" && field.Name() != "L" {
			kept = none
		}

		fields[index] = types.NewField(field.Pos(), field.Pkg(), field.Name(), kept, false)
	}

	return types.NewStruct(fields, nil)
}
