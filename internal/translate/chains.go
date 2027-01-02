package translate

import (
	"fmt"
	"regexp"
	"strconv"
	"strings"
)

// Most steps are local: they only calculate, and use variables that no other goroutine can get
// to. They end only because the code goes around a loop, calls a function that is not known, or
// is long. TLC would store a state after each, with all memory. So such a step also does those
// that come after it. No other goroutine can notice whether they are done yet, and they go first
// in any case, see orders.go.
//
// They can go on forever. So a chain of them ends after some time, and at each loop, where the
// others take turns. Only a step from such a place goes through loops, as the others had their
// turn just before. So the program still gets to such a place again and again.

const (
	// maxChain is how many local steps are done at once. Each makes TLC use more of its stack.
	maxChain = 100
	// chainMem is the name of memory in a local step.
	chainMem = "m"
)

// stateName matches the state of TLC. A local step gets what it uses of that from the step
// before.
var stateName = regexp.MustCompile(`(?:^|[^\w.])(?:stacks|mem|touched|rounds)\b(?: \|->)?`)

// isLocal reports whether only the goroutine itself can notice the step at the point.
func (p *point) isLocal() bool {
	switch p.kind {
	case begin, local, resume, unwind:
		return true
	case shared, deferred, finish, crash, exit:
	}

	return false
}

// newStepRun returns the run for the step at place, and whether that is written with writeLocal.
func (c *compiler) newStepRun(place *point) (*run, bool) {
	cur := newRun(stepping, "base", "g")
	if !c.chains || !place.isLocal() {
		return cur, false
	}

	cur.mem = chainMem

	return cur, true
}

// writeLocal writes a local step, as the new stack of goroutine g and memory after it.
func (s *step) writeLocal(out *strings.Builder) {
	for _, name := range stateName.FindAllString(withoutText(s.next), -1) {
		if !strings.HasSuffix(name, "|->") { // it is not the field of a record
			panic("translate: the local step " + s.pc + " uses the state of TLC")
		}
	}

	fmt.Fprintf(out, "\\* line %d: local code\nAt_%s(g, f, base, %s) ==\n  %s\n\n",
		s.Pos.Line, s.pc, chainMem, indent(s.next))
}

// writeChains writes how a goroutine goes on with local steps.
func (m *module) writeChains(out *strings.Builder) {
	var (
		local []numbered
		loops []string
	)

	for _, step := range m.steps {
		if !step.chained {
			continue
		}

		step.writeLocal(out)

		local = append(local, numbered{step.point, "At_" + step.pc + "(g, f, Front(stack), m)"})

		if step.repeats {
			loops = append(loops, strconv.Quote(step.pc))
		}
	}

	pcs := make([]string, len(local))
	for i, step := range local {
		pcs[i] = strconv.Quote(step.place.pc)
	}

	fmt.Fprintf(out, `\* The local steps, and those that start another round of a loop.
Local == {%s}
Loops == {%s}
\* Such a step of goroutine g. Like now, the result has its stack and memory.
LocalStep(g, now) ==
  LET stack == now.stack
      m == now.mem
      f == Last(stack)
  IN
  %s
\* The same after at most n more local steps. It goes through loops only if so told, and not
\* on with many calls on the stack, see GoesFirst. TLC looks at each use of a definition before
\* it starts, so there is only one of all these steps.
RECURSIVE Chain(_, _, _, _)
Chain(g, now, around, n) ==
  IF n = 0 \/ Len(now.stack) = 0 \/ Len(now.stack) > %d THEN now
  ELSE LET pc == Last(now.stack).pc IN
  IF pc \notin Local \/ (~around /\ pc \in Loops) \/ ~Note(pc) THEN now
  ELSE Chain(g, TLCEval(LocalStep(g, now)), around, n - 1)
LocalSteps(g) ==
  LET pc == Last(stacks[g]).pc
      now == [stack |-> stacks[g], mem |-> mem]
  IN \E next \in {Chain(g, LocalStep(g, now), pc \in Loops, %d)} :
       /\ mem' = next.mem
       /\ stacks' = [stacks EXCEPT ![g] = next.stack]
       /\ touched' = touched
       /\ rounds' = IF pc \in Loops THEN AnotherRound(g) ELSE rounds
       /\ action' = <<g, pc, 0, 0>>

`, strings.Join(pcs, ", "), strings.Join(loops, ", "), search("f.pc", local, "now"), maxAhead, maxChain-1)
}
