package translate

import (
	"maps"

	"golang.org/x/tools/go/ssa"
)

type valueSet map[ssa.Value]bool

// liveness says which local values are still needed at a point of a function.
// Goroutine states hold only those: states that differ in a value nobody will
// read again are the same state, and exploring both would be wasted work.
type liveness map[*ssa.BasicBlock]valueSet // live at the end of each block

// newLiveness finds them for fn. The values in always are needed everywhere.
func newLiveness(function *ssa.Function, always valueSet) liveness {
	live := liveness{}
	for _, block := range function.Blocks {
		live[block] = valueSet{}
		maps.Copy(live[block], always)
	}

	for changed := true; changed; {
		changed = false

		for _, block := range function.Blocks {
			out := live[block]
			before := len(out)

			for index, succ := range block.Succs {
				phis := firstNonPhi(succ)

				in := live.at(succ, phis)
				for _, instr := range succ.Instrs[:phis] {
					delete(in, as[ssa.Phi](instr))
				}

				maps.Copy(out, in)

				for _, instr := range succ.Instrs[:phis] {
					addLocal(out, as[ssa.Phi](instr).Edges[predIndex(block, index)])
				}
			}

			changed = changed || len(out) != before
		}
	}

	return live
}

// at returns the values live just before instruction i of b, which must not be
// a phi.
func (l liveness) at(block *ssa.BasicBlock, i int) valueSet {
	live := maps.Clone(l[block])
	for k := len(block.Instrs) - 1; k >= i; k-- {
		instr := block.Instrs[k]
		if _, ok := instr.(*ssa.DebugRef); ok {
			continue
		}

		if v, ok := instr.(ssa.Value); ok {
			delete(live, v)
		}

		for _, v := range operands(instr) {
			addLocal(live, v)
		}
	}

	return live
}

func addLocal(set valueSet, v ssa.Value) {
	switch v.(type) {
	case *ssa.Const, *ssa.Global, *ssa.Function, *ssa.Builtin:
	default:
		set[v] = true
	}
}

// firstNonPhi returns the index of the first instruction of b after its phis.
func firstNonPhi(block *ssa.BasicBlock) int {
	for i, instr := range block.Instrs {
		if _, ok := instr.(*ssa.Phi); !ok {
			return i
		}
	}

	return len(block.Instrs)
}

// predIndex returns which predecessor of b.Succs[i] the i'th edge out of b is.
// Both edges of an if can lead to the same block.
func predIndex(block *ssa.BasicBlock, i int) int {
	succ := block.Succs[i]
	skip := 0

	for _, s := range block.Succs[:i] {
		if s == succ {
			skip++
		}
	}

	for j, pred := range succ.Preds {
		if pred == block {
			if skip == 0 {
				return j
			}

			skip--
		}
	}

	panic("translate: inconsistent control-flow graph")
}
