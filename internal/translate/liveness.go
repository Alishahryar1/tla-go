package translate

import (
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

type valueSet map[ssa.Value]bool

// liveness says which local values are still needed at a point of a function.
// Goroutine states hold only those: states that differ in a value nobody will
// read again are the same state, and exploring both would be wasted work.
type liveness map[*ssa.BasicBlock]*blockValues

// blockValues are the values that matter in a block.
type blockValues struct {
	end     valueSet          // those live at its end
	defined map[ssa.Value]int // the indices of the instructions that define values
	used    []usedValue
}

// usedValue is a value that a block uses.
type usedValue struct {
	val     ssa.Value
	defined int // the index of the instruction that defines it, or -1 if that is not in the block
	last    int // the index of the last instruction that uses it
}

// newLiveness finds them for fn. The values in always are needed everywhere.
func newLiveness(function *ssa.Function, always valueSet) liveness {
	live := liveness{}
	for _, block := range function.Blocks {
		live[block] = newBlockValues(block, always)
	}

	for changed := true; changed; {
		changed = false

		for _, block := range function.Blocks {
			out := live[block].end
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

// newBlockValues goes through block, whose end needs at least the values in always.
func newBlockValues(block *ssa.BasicBlock, always valueSet) *blockValues {
	vals := &blockValues{end: valueSet{}, defined: map[ssa.Value]int{}, used: nil}
	maps.Copy(vals.end, always)

	for index, instr := range block.Instrs {
		if val, ok := instr.(ssa.Value); ok {
			vals.defined[val] = index
		}
	}

	found := valueSet{}

	for last, instr := range slices.Backward(block.Instrs[firstNonPhi(block):]) {
		if isDebug(instr) {
			continue
		}

		before := len(found)

		for _, val := range operands(instr) {
			if addLocal(found, val); len(found) == before {
				continue
			}

			before = len(found)

			defined, ok := vals.defined[val]
			if !ok {
				defined = -1
			}

			vals.used = append(vals.used, usedValue{val, defined, last + firstNonPhi(block)})
		}
	}

	return vals
}

// at returns the values live just before the instruction of block at index, which must
// not be a phi: those that are defined by then and used from there on.
func (l liveness) at(block *ssa.BasicBlock, index int) valueSet {
	live, vals := valueSet{}, l[block]

	for val := range vals.end {
		if defined, ok := vals.defined[val]; !ok || defined < index {
			live[val] = true
		}
	}

	for _, use := range vals.used {
		if use.last < index { // so are all others, as the last ones come first
			break
		}

		if use.defined < index {
			live[use.val] = true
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
