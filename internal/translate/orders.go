package translate

import (
	"fmt"
	"strconv"
	"strings"
)

// Goroutines notice each other only through synchronization, such as locks and channels, if
// the program has no data race. So the order of their other steps does not matter, and TLC
// needs to try only one: while a goroutine is at such a step, it goes on, and the others
// wait. This is a partial order reduction, with the steps of one goroutine as the ample set.
//
// Two goroutines may then never be about to access the same memory at the same time. So the
// variable touched has what each one accessed since it last synchronized. If another one is
// about to access the same memory, nothing orders the two accesses, which is a data race. The
// other way round, take the first data race in any order of the steps. No earlier access
// depends on the order, so TLC gets to the same two accesses in the order that it tries.
//
// A step may note a deadline, though others move the clock. If the clock can move before that,
// it can also do so after it, and the outcome is the same.
//
// Some steps still take turns with those of the other goroutines:
//
//   - Those that start another round of a loop, unless it surely ends. Otherwise it could
//     keep the others from running forever, and TLC would not find what they do wrong.
//     For the same reason, so do all steps of a goroutine with many calls on its stack.
//   - Those that an invariant can notice, which are all that write to memory.

// plainOps are the operations that do not synchronize, though others may notice them.
func plainOps() []Op {
	return []Op{
		None, Read, Write, Append, Copy, Clear,
		ReadText, MapGet, MapSet, MapLen, MapDelete, MapClear, MapClone, MapNext,
	}
}

// isPlain reports whether the step does not synchronize.
func (s *step) isPlain() bool { return s.Op.isOneOf(plainOps()...) && s.kind != finish }

// firstPcs returns the pcs of the steps that go before those of other goroutines.
func (m *module) firstPcs(everyOrder bool, invariants int) []string {
	if everyOrder {
		return nil
	}

	var pcs []string

	for _, step := range m.steps {
		noticed := invariants > 0 && step.Op.isOneOf(writeOps()...)
		if step.isPlain() && !step.repeats && !noticed {
			pcs = append(pcs, step.pc)
		}
	}

	return pcs
}

// writeOps are the plain operations that change memory.
func writeOps() []Op {
	return []Op{Write, Append, Copy, Clear, MapSet, MapDelete, MapClear}
}

// touchOperators add an access to a set of them. Loops go through memory cell by cell, so it
// joins those that are next to each other. It leaves out what another access says already.
const touchOperators = `Tells(a, b) == a[1] <= b[1] /\ b[1] + b[2] <= a[1] + a[2] /\ (a[3] \/ ~b[3])
Remember(old, new) ==
  IF new[2] = 0 \/ \E a \in old : Tells(a, new) THEN old ELSE
  LET near == {a \in old : a[3] = new[3] /\ a[1] <= new[1] + new[2] /\ new[1] <= a[1] + a[2]} \cup {new}
      first == CHOOSE n \in {a[1] : a \in near} : \A a \in near : n <= a[1]
      end == CHOOSE n \in {a[1] + a[2] : a \in near} : \A a \in near : a[1] + a[2] <= n
      joined == <<first, end - first, new[3], FALSE>>
  IN {a \in old : ~Tells(joined, a)} \cup {joined}

`

// touch returns the new value of touched after the step, which hands a value to the
// goroutine partner, unless that is empty. Before there is a second goroutine, everything
// comes before what that one does.
func (s *step) touch(partner string) string {
	switch {
	case s.alone || s.isPlain() && (s.forgets || len(s.accesses) == 0):
		return "touched"
	case s.isPlain():
		all := "@"
		for _, one := range s.accesses {
			all = fmt.Sprintf("Remember(%s, %s)", all, one)
		}

		return fmt.Sprintf("IF Len(stacks) = 1 THEN touched ELSE [touched EXCEPT ![g] = %s]", all)
	case partner != "":
		return fmt.Sprintf("[touched EXCEPT ![g] = {}, ![%s] = {}]", partner)
	case s.born != "":
		return "Append([touched EXCEPT ![g] = {}], {})"
	default:
		return "[touched EXCEPT ![g] = {}]"
	}
}

// maxAhead is how many calls deep a goroutine may be to go before the others. Few programs get
// there, except for those whose recursion does not end.
const maxAhead = 100

// writeFirst writes which goroutines can run next.
func writeFirst(out *strings.Builder, pcs []string) {
	quoted := make([]string, len(pcs))
	for i, pc := range pcs {
		quoted[i] = strconv.Quote(pc)
	}

	fmt.Fprintf(out, `\* Where the order of the next step and those of other goroutines does not matter. A
\* goroutine that is at one of these goes on, and the others wait.
First == {%s}
GoesFirst(g) == Running(g) /\ Last(stacks[g]).pc \in First /\ Len(stacks[g]) <= %d
Turns ==
  LET first == {g \in Goroutines : GoesFirst(g)}
  IN IF first = {} THEN Goroutines ELSE {CHOOSE g \in first : \A h \in first : g <= h}

`, strings.Join(quoted, ", "), maxAhead)
}
