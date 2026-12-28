package translate

import (
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// endless knows which jumps can go on forever without synchronization. Code that does not end
// or synchronize takes such a jump again and again, unless its calls get deeper and deeper,
// see maxAhead.
type endless struct {
	jumps map[*ssa.Function]map[jump]bool
}

type jump struct{ from, target *ssa.BasicBlock }

// has reports whether code can go on forever by jumping from one block to target.
func (e *endless) has(from, target *ssa.BasicBlock) bool {
	function := from.Parent()

	jumps, known := e.jumps[function]
	if !known {
		jumps = endlessJumps(function)
		e.jumps[function] = jumps
	}

	return jumps[jump{from, target}]
}

func newEndless() *endless { return &endless{map[*ssa.Function]map[jump]bool{}} }

// endlessJumps returns the jumps back to the start of each loop that may go on forever. If there
// are other ways to go round, which takes a goto into a loop, it returns all jumps.
func endlessJumps(function *ssa.Function) map[jump]bool {
	all, back := map[jump]bool{}, map[jump]bool{}

	for _, block := range function.Blocks {
		for _, target := range block.Succs {
			all[jump{block, target}] = true

			if target.Dominates(block) && isPlainRound(target, block) && !loopAt(target).ends() {
				back[jump{block, target}] = true
			}
		}
	}

	if hasOtherLoops(function) {
		return all
	}

	return back
}

// hasOtherLoops reports whether there is a way round that does not go through the start of
// a loop, in which case taking the jumps to these out leaves some block that can get to itself.
func hasOtherLoops(function *ssa.Function) bool {
	left := map[*ssa.BasicBlock]int{} // the jumps to each block that are not taken out

	for _, block := range function.Blocks {
		left[block] = len(block.Preds)

		for _, pred := range block.Preds {
			if block.Dominates(pred) {
				left[block]--
			}
		}
	}

	var ready []*ssa.BasicBlock

	for _, block := range function.Blocks {
		if left[block] == 0 {
			ready = append(ready, block)
		}
	}

	sorted := 0

	for ; len(ready) > 0; sorted++ {
		block := ready[len(ready)-1]
		ready = ready[:len(ready)-1]

		for _, target := range block.Succs {
			if target.Dominates(block) {
				continue
			}

			left[target]--
			if left[target] == 0 {
				ready = append(ready, target)
			}
		}
	}

	return sorted < len(function.Blocks)
}

// isPlainRound reports whether a round of a loop, from its start to a jump back at the end of
// last, can do without synchronization.
func isPlainRound(start, last *ssa.BasicBlock) bool {
	seen := map[*ssa.BasicBlock]bool{}

	var reaches func(block *ssa.BasicBlock) bool

	reaches = func(block *ssa.BasicBlock) bool {
		if seen[block] || slices.ContainsFunc(block.Instrs, synchronizes) {
			return false
		}

		seen[block] = true

		return block == last || slices.ContainsFunc(block.Succs, reaches)
	}

	return reaches(start)
}

// synchronizes reports whether an instruction is an operation that can order those of
// different goroutines.
func synchronizes(instr ssa.Instruction) bool {
	oper, _ := sharedOp(instr)

	return !oper.isOneOf(plainOps()...)
}

// loop is a loop that all rounds start in the same block.
type loop struct {
	start *ssa.BasicBlock
	body  map[*ssa.BasicBlock]bool // with the start
}

func loopAt(start *ssa.BasicBlock) *loop {
	found := &loop{start, map[*ssa.BasicBlock]bool{start: true}}

	var add func(block *ssa.BasicBlock)

	add = func(block *ssa.BasicBlock) {
		if found.body[block] {
			return
		}

		found.body[block] = true
		for _, pred := range block.Preds {
			add(pred)
		}
	}

	for _, pred := range start.Preds {
		if start.Dominates(pred) {
			add(pred)
		}
	}

	return found
}

// ends reports whether the loop surely ends: each time round, it compares a number that has
// got one step nearer to a limit with that limit, or it goes on in a string.
func (l *loop) ends() bool {
	return slices.ContainsFunc(l.start.Parent().Blocks, func(block *ssa.BasicBlock) bool {
		branch := l.exit(block)
		if branch == nil {
			return false
		}

		switch cond := branch.Cond.(type) {
		case *ssa.BinOp:
			return l.counts(cond)
		case *ssa.Extract:
			next, ok := cond.Tuple.(*ssa.Next)

			return ok && next.IsString && cond.Index == 0 && l.has(next) && !l.has(next.Iter)
		default:
			return false
		}
	})
}

// exit returns the branch at the end of block if every round gets there, and leaves the
// loop unless its condition is true.
func (l *loop) exit(block *ssa.BasicBlock) *ssa.If {
	branch, ok := block.Instrs[len(block.Instrs)-1].(*ssa.If)
	if !ok || !l.body[block] || !l.body[block.Succs[0]] || l.body[block.Succs[1]] {
		return nil
	}

	for _, pred := range l.start.Preds {
		if l.body[pred] && !block.Dominates(pred) {
			return nil
		}
	}

	return branch
}

// has reports whether val is calculated in the loop.
func (l *loop) has(val ssa.Value) bool {
	instr, ok := val.(ssa.Instruction)

	return ok && l.body[instr.Block()]
}

// counts reports whether cond can only stay true for a number of rounds, as in i < n, where
// each round adds one to i.
func (l *loop) counts(cond *ssa.BinOp) bool {
	if !l.has(cond) || l.has(cond.Y) {
		return false
	}

	switch l.roundStep(l.counter(cond.X)) {
	case 1:
		return cond.Op == token.LSS || cond.Op == token.LEQ && staysInRange(cond.Y)
	case -1:
		return cond.Op == token.GTR || cond.Op == token.GEQ && staysInRange(cond.Y)
	default:
		return false
	}
}

// counter returns the variable whose value in this round or the next one is val, if any.
func (l *loop) counter(val ssa.Value) *ssa.Phi {
	counter, _ := val.(*ssa.Phi)

	if next, ok := val.(*ssa.BinOp); ok && l.has(next) {
		counter, _ = next.X.(*ssa.Phi)
		if counter != nil && stepOf(next, counter) == 0 {
			return nil
		}
	}

	if counter == nil || counter.Block() != l.start {
		return nil
	}

	return counter
}

// roundStep returns what each round adds to counter if that is always 1 or always -1, and
// otherwise 0.
func (l *loop) roundStep(counter *ssa.Phi) int {
	if counter == nil {
		return 0
	}

	var steps []int

	for i, pred := range l.start.Preds {
		if l.body[pred] {
			steps = append(steps, stepOf(counter.Edges[i], counter))
		}
	}

	if least := slices.Min(steps); least == slices.Max(steps) {
		return least
	}

	return 0
}

// stepOf returns 1 if val is counter + 1, -1 if it is counter - 1, and otherwise 0.
func stepOf(val ssa.Value, counter *ssa.Phi) int {
	next, isBinOp := val.(*ssa.BinOp)
	if !isBinOp || next.X != counter {
		return 0
	}

	by, ok := next.Y.(*ssa.Const)

	switch {
	case !ok || by.Value == nil || !constant.Compare(by.Value, token.EQL, constant.MakeInt64(1)):
		return 0
	case next.Op == token.ADD:
		return 1
	case next.Op == token.SUB:
		return -1
	default:
		return 0
	}
}

// staysInRange reports whether an integer can get past limit in both directions, which an
// integer of its type cannot if it is the first or the last one: i >= 0 is always true for
// a uint.
func staysInRange(limit ssa.Value) bool {
	const most = 100 // which fits into every type, also with one more

	known, isConst := limit.(*ssa.Const)
	basic, isBasic := limit.Type().Underlying().(*types.Basic)

	if !isConst || known.Value == nil || !isBasic || basic.Info()&types.IsInteger == 0 {
		return false
	}

	least := int64(-most)
	if basic.Info()&types.IsUnsigned != 0 {
		least = 1
	}

	return constant.Compare(known.Value, token.GEQ, constant.MakeInt64(least)) &&
		constant.Compare(known.Value, token.LEQ, constant.MakeInt64(most))
}
