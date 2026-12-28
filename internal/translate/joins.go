package translate

import (
	"fmt"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Where a step cannot be split, the code is a single expression. It would be huge
// after a few branches in a row if what follows were a part of each branch. So a block
// where branches meet again is an operator, and a call is an expression of its own.
// The start of a loop is an operator too, which calls itself for the next iteration.
//
// What comes after a loop is a part of its last iteration, and TLC needs more of its stack for
// each. How much depends on when Java compiles which of its functions. So an invariant counts the
// iterations, and there is enough stack for as many as it may have, see package tlc.

// maxRounds is how many iterations of loops an invariant can go through in a row.
const maxRounds = 1000

// LoopError is in TLC's output when there are more.
const LoopError = "tla-go: too many iterations"

// arrive goes on at target, where the phis have the values vals.
func (c *compiler) arrive(cur *run, target *ssa.BasicBlock, vals []string) string {
	if cur.mode != stepping && startsLoop(target) {
		return c.loop(cur, target, vals)
	}

	return c.follow(cur, target, vals)
}

// startsLoop reports whether block is where a loop starts.
func startsLoop(block *ssa.BasicBlock) bool { return slices.ContainsFunc(block.Preds, block.Dominates) }

// loop translates a jump to the start of a loop.
func (c *compiler) loop(cur *run, target *ssa.BasicBlock, vals []string) string {
	frame := cur.top()
	args := stateAt(cur, target, vals)

	name := frame.loops[target]
	if name != "" { // the next iteration
		if cur.mode == invariant {
			args[len(args)-1] += " + 1"
		}

		return apply(name, args)
	}

	name = cur.newName("loop")
	frame.loops[target], frame.visited[target] = name, true
	params := c.parameters(cur, target)

	body := c.walk(cur, spotAt(target, len(vals)))
	if cur.mode == invariant {
		body = fmt.Sprintf("IF %s > %d THEN Assert(FALSE, %q) ELSE\n%s", params[len(params)-1], maxRounds, LoopError, body)
	}

	const margin = 6

	return fmt.Sprintf("LET RECURSIVE %s(%s)\n    %s ==\n      %s\nIN %s",
		name, strings.Repeat("_, ", len(params)-1)+"_", apply(name, params),
		indentBy(margin, body), apply(name, args))
}

// join is the operator of a block where branches meet again.
type join struct {
	name     string
	block    *ssa.BasicBlock
	arrivals [][]string // the values of the phis for each jump to it
	defined  bool       // whether nothing can jump to it any more
}

// joinsAfter prepares the operators of the blocks where the branches that start at the
// end of block meet again. A block comes after those that it leads to.
func joinsAfter(cur *run, block *ssa.BasicBlock) []*join {
	blocks := meetings(block)
	if len(cur.frames) == 1 { // nothing follows a return
		blocks = slices.DeleteFunc(blocks, onlyReturns)
	}

	joins := make([]*join, len(blocks))

	for index, target := range blocks {
		joins[index] = &join{cur.newName("join"), target, nil, false}
		cur.top().joins[target] = joins[index]
	}

	return joins
}

// onlyReturns reports whether block has no code but the return of a function.
func onlyReturns(block *ssa.BasicBlock) bool {
	return !slices.ContainsFunc(block.Instrs[firstNonPhi(block):], func(instr ssa.Instruction) bool {
		_, returns := instr.(*ssa.Return)

		return !returns && !isDebug(instr)
	})
}

// define returns the definitions of joins, given how the code was before the branches,
// which are translated already. A block that none of them jumps to is left out, as it
// can have code that is not supported.
func (c *compiler) define(cur *run, joins []*join) string {
	var texts []string

	for _, meeting := range slices.Backward(joins) { // each can jump to those before it
		meeting.defined = true
		if len(meeting.arrivals) == 0 {
			continue
		}

		inner := cur.clone()
		params := c.parameters(inner, meeting.block)
		phis := params[:firstNonPhi(meeting.block)]

		body := c.arrive(inner, meeting.block, meeting.known(phis))
		texts = append(texts, fmt.Sprintf("LET %s ==\n  %s IN\n", apply(meeting.name, params), indent(body)))
	}

	slices.Reverse(texts)

	return strings.Join(texts, "")
}

// known returns the values of the phis: a truth value if it is the same for each jump,
// so that branches that depend on it can be left out, and otherwise its name.
func (j *join) known(names []string) []string {
	vals := slices.Clone(names)

	for index := range vals {
		first := j.arrivals[0][index]
		differs := func(arrival []string) bool { return arrival[index] != first }

		if (first == tlaTrue || first == tlaFalse) && !slices.ContainsFunc(j.arrivals, differs) {
			vals[index] = first
		}
	}

	return vals
}

// meetings returns the blocks that branches from the end of block reach in more than
// one way, but not without it, so that all that they use but phis is known there. A
// block comes after those that it leads to.
func meetings(block *ssa.BasicBlock) []*ssa.BasicBlock {
	var (
		found   []*ssa.BasicBlock
		visited = map[*ssa.BasicBlock]bool{block: true}
		visit   func(*ssa.BasicBlock)
	)

	visit = func(from *ssa.BasicBlock) {
		for _, next := range from.Succs {
			if !visited[next] {
				visited[next] = true
				visit(next)
			}
		}

		ways := 0

		for _, pred := range from.Preds {
			if !from.Dominates(pred) { // it is not the end of an iteration
				ways++
			}
		}

		if from.Idom() == block && ways > 1 {
			found = append(found, from)
		}
	}
	visit(block)

	return found
}

// stateAt returns all that can differ when the code gets to target: the phis, with
// values vals, the positions of the loops over strings, memory, and in an invariant how many
// rounds of loops came before.
func stateAt(cur *run, target *ssa.BasicBlock, vals []string) []string {
	args := slices.Clone(vals)
	for _, loop := range textLoops(cur.top(), target) {
		args = append(args, cur.top().env[loop])
	}

	args = append(args, cur.mem)
	if cur.mode == invariant {
		args = append(args, cur.rounds)
	}

	return args
}

// parameters gives all that stateAt returns new names, for an operator that starts at
// target, and returns these.
func (c *compiler) parameters(cur *run, target *ssa.BasicBlock) []string {
	var names []string

	env := cur.top().env
	rename := func(val ssa.Value) {
		env[val] = cur.newName(c.name(val))
		names = append(names, env[val])
	}

	for _, instr := range target.Instrs[:firstNonPhi(target)] {
		rename(as[ssa.Phi](instr))
	}

	for _, loop := range textLoops(cur.top(), target) {
		rename(loop)
	}

	cur.mem = cur.newName("mem1")
	names = append(names, cur.mem)

	if cur.mode == invariant {
		cur.rounds = cur.newName("rounds")
		names = append(names, cur.rounds)
	}

	return names
}

// apply returns the use of an operator.
func apply(name string, args []string) string {
	return fmt.Sprintf("%s(%s)", name, strings.Join(args, ", "))
}

// separate translates a call, whose code body translates in a run, to an expression of
// its own. The key stands for the call.
//
// That is wrong if the code loops over a map, because what follows must hold for every
// order, see execNext. Then what follows the call is part of the code, as in a step.
func (c *compiler) separate(cur *run, key any, signature *types.Signature, body func(*run) string) string {
	if cur.mode == stepping || len(cur.frames) == 0 || c.choosing[key] {
		return body(cur)
	}

	choices, after := c.choices, cur.clone()

	text, result := c.apart(after, cur.mode, true, body)
	if c.choices > choices {
		c.choosing[key] = true

		return body(cur)
	}

	after.mem = after.newName("mem1")

	// TLC works out only what is used, but a panic counts in any case.
	return text + fmt.Sprintf("IF %s = <<>> THEN %s ELSE\nLET %s == %s[2] IN\n", result, result, after.mem, result) +
		c.goOn(after, signature.Results().Len() > 0, result+"[1]")
}

// apart returns text that defines the result of body in a new run, and its name. If
// pairs, it is <<value, memory>>.
func (c *compiler) apart(cur *run, purpose mode, pairs bool, body func(*run) string) (string, string) {
	inner := newRun(purpose, "", cur.maker)
	inner.mem, inner.defined, inner.fresh = cur.mem, cur.defined, maps.Clone(cur.fresh)
	inner.parts, inner.rounds = maps.Clone(cur.parts), cur.rounds
	inner.outer, inner.pairs = cur.outer+len(cur.frames), pairs

	return cur.let("result", body(inner))
}
