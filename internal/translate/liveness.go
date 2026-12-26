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
func newLiveness(fn *ssa.Function, always valueSet) liveness {
	l := liveness{}
	for _, b := range fn.Blocks {
		l[b] = valueSet{}
		maps.Copy(l[b], always)
	}
	for changed := true; changed; {
		changed = false
		for _, b := range fn.Blocks {
			out := l[b]
			before := len(out)
			for i, succ := range b.Succs {
				phis := firstNonPhi(succ)
				in := l.at(succ, phis)
				for _, instr := range succ.Instrs[:phis] {
					delete(in, instr.(*ssa.Phi))
				}
				maps.Copy(out, in)
				for _, instr := range succ.Instrs[:phis] {
					addLocal(out, instr.(*ssa.Phi).Edges[predIndex(b, i)])
				}
			}
			changed = changed || len(out) != before
		}
	}
	return l
}

// at returns the values live just before instruction i of b, which must not be
// a phi.
func (l liveness) at(b *ssa.BasicBlock, i int) valueSet {
	live := maps.Clone(l[b])
	for k := len(b.Instrs) - 1; k >= i; k-- {
		instr := b.Instrs[k]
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
func firstNonPhi(b *ssa.BasicBlock) int {
	for i, instr := range b.Instrs {
		if _, ok := instr.(*ssa.Phi); !ok {
			return i
		}
	}
	return len(b.Instrs)
}

// predIndex returns which predecessor of b.Succs[i] the i'th edge out of b is.
// Both edges of an if can lead to the same block.
func predIndex(b *ssa.BasicBlock, i int) int {
	succ := b.Succs[i]
	skip := 0
	for _, s := range b.Succs[:i] {
		if s == succ {
			skip++
		}
	}
	for j, pred := range succ.Preds {
		if pred == b {
			if skip == 0 {
				return j
			}
			skip--
		}
	}
	panic("translate: inconsistent control-flow graph")
}
