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
//   - Every so often, those that start another round of a loop, unless it surely ends. Otherwise
//     it could keep the others from running forever, and TLC would not find what they do wrong.
//     So the variable rounds counts them for each goroutine, since it last synchronized. For the
//     same reason, all steps of a goroutine with many calls on its stack take turns.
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

// findFirst finds the steps that go before those of other goroutines.
func (m *module) findFirst(everyOrder bool, invariants int) {
	if everyOrder {
		return
	}

	for _, step := range m.steps {
		noticed := invariants > 0 && step.Op.isOneOf(writeOps()...)

		switch {
		case !step.isPlain() || noticed:
		case step.repeats:
			step.counted = true
			m.goRound = append(m.goRound, step.pc)
		default:
			m.goFirst = append(m.goFirst, step.pc)
		}
	}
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
\* The variable rounds after goroutine g has started another round of a loop.
AnotherRound(g) == IF Len(stacks) = 1 THEN rounds ELSE [rounds EXCEPT ![g] = (@ + 1) % (MostRounds + 1)]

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

// round returns the new value of rounds after the step, like touch.
func (s *step) round(partner string) string {
	switch {
	case s.counted:
		return "AnotherRound(g)"
	case s.alone || s.isPlain():
		return "rounds"
	case partner != "":
		return fmt.Sprintf("[rounds EXCEPT ![g] = 0, ![%s] = 0]", partner)
	case s.born != "":
		return "Append([rounds EXCEPT ![g] = 0], 0)"
	default:
		return "[rounds EXCEPT ![g] = 0]"
	}
}

// mostRoundsText is how many rounds of loops a goroutine may start before the others have their turn.
// Most loops have fewer. If two goroutines take turns in each of n rounds, there are n*n states.
const mostRoundsText = "50"

// maxAhead is how many calls deep a goroutine may be to go before the others. Few programs get
// there, except for those whose recursion does not end.
const maxAhead = 100

// writeFirst writes which goroutines can run next.
func (m *module) writeFirst(out *strings.Builder) {
	fmt.Fprintf(out, `\* Where the order of the next step and those of other goroutines does not matter. A
\* goroutine that is at one of these goes on, and the others wait. That is so for those that start
\* another round of a loop only until there have been many.
First == {%s}
Rounds == {%s}
GoesFirst(g) ==
  /\ Running(g)
  /\ Last(stacks[g]).pc \in First \/ (Last(stacks[g]).pc \in Rounds /\ rounds[g] < MostRounds)
  /\ Len(stacks[g]) <= %d
Turns ==
  LET first == {g \in Goroutines : GoesFirst(g)}
  IN IF first = {} THEN Goroutines ELSE {CHOOSE g \in first : \A h \in first : g <= h}

`, inQuotes(m.goFirst), inQuotes(m.goRound), maxAhead)
}

// inQuotes returns the elements of the set of all texts.
func inQuotes(texts []string) string {
	all := make([]string, len(texts))
	for i, text := range texts {
		all[i] = strconv.Quote(text)
	}

	return strings.Join(all, ", ")
}
