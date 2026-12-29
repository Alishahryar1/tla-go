package translate

import (
	"fmt"
	"go/token"
	"regexp"
	"slices"
	"strconv"
	"time"

	"golang.org/x/tools/go/ssa"
)

// The clock gets to all durations that are in the code, and to those that the program works out
// before it reads the clock, see learn. But Go reads the clock first in
//
//	if time.Since(start) >= time.Duration(conf.Seconds)*time.Second {
//
// so the limit comes too late. Then TLC stops, and the next translation knows the limit from the
// start, as if it were in the code. That comes to an end since a place can only add a few.

// Limit is a duration that a program works out after it has read the clock.
type Limit struct {
	Place string        // in the code
	After time.Duration // is more than 0
}

// LimitError reports that TLC got to a limit that comes too late.
type LimitError struct{ Limit }

func (e *LimitError) Error() string { return "a limit of " + e.After.String() + " at " + e.Place }

// mostLimits is how many a place can add. A program can work out others each time that it gets
// there, for example from how long something took.
const mostLimits = 8

// lateLimit is what TLC fails with then, followed by an index of Spec.limits and the duration.
const lateLimit = "tla-go: late limit"

var limitParts = regexp.MustCompile(`"` + lateLimit + `",\s*(\d+),\s*<<(\d+),\s*(\d+)>>`)

// measureOperators note that the program has read the clock, if it can compare that with another
// time. It cannot do so with the first one.
const measureOperators = `Measure(m, to, lasting) ==
  LET clock == m[1][Clock]
  IN [ReadClock(m, to, lasting) EXCEPT ![1][Clock].read =
        @ \/ clock.now # <<0, 0>> \/ clock.seen \/ clock.marks # {}]
`

// learn notes a duration, the result of inst, that is multiplied, divided or shifted: the program
// can compare the time that something took with it.
func (c *compiler) learn(cur *run, inst *ssa.BinOp, duration string) string {
	if !isDuration(inst.Type()) ||
		!slices.Contains([]token.Token{token.MUL, token.QUO, token.SHL, token.SHR}, inst.Op) ||
		onlyConverts(inst) && (isShim(inst.Parent()) || !c.isLimit(inst, false)) { // likely a delay that grows
		return ""
	}

	return c.learnt(cur, inst, duration, isShim(inst.Parent()) || c.pkg.measured().has(inst))
}

// learnFrom does so for one that val, an integer, is converted to.
func (c *compiler) learnFrom(cur *run, val, result ssa.Value, duration string) string {
	inst, ok := result.(ssa.Instruction)
	if !ok || !isDuration(result.Type()) || isDuration(val.Type()) || isShim(inst.Parent()) ||
		c.pkg.measured().has(val) || !c.isLimit(result, true) {
		return ""
	}

	return c.learnt(cur, inst, duration, false)
}

// isLimit reports whether the program may compare the time that something took with val, a
// duration, or if it stores that, with what it stores.
func (c *compiler) isLimit(val ssa.Value, stored bool) bool {
	return slices.ContainsFunc(*val.Referrers(), func(use ssa.Instruction) bool {
		switch use := use.(type) {
		case *ssa.BinOp:
			return isComparison(use.Op) && c.pkg.measured().hasAny([]ssa.Value{use.X, use.Y})
		case *ssa.Call:
			return timeMethod(use) == methodAdd
		case *ssa.ChangeType:
			return keepsDuration(use) && c.isLimit(use, stored)
		case *ssa.Return:
			return true
		case *ssa.Store:
			return stored
		default:
			return false
		}
	})
}

// learnt adds a duration that instr works out to those that the clock knows. It comes too late
// if the clock has been read, unless that is where the duration is from.
func (c *compiler) learnt(cur *run, instr ssa.Instruction, duration string, measured bool) string {
	if !c.uses.clock.used || cur.mode != stepping {
		return ""
	}

	known := fmt.Sprintf("[%s EXCEPT ![1][Clock].lengths = @ \\cup {%s}]", cur.mem, duration)

	place := c.pkg.fset.Position(c.pos(instr)).String()
	if !measured && c.uses.clock.addedAt(place) < mostLimits {
		c.uses.clock.late = true

		if !slices.Contains(c.limits, place) {
			c.limits = append(c.limits, place)
		}

		known = fmt.Sprintf("IF %s[1][Clock].read THEN Assert(FALSE, <<%q, %d, %s>>) ELSE %s",
			cur.mem, lateLimit, slices.Index(c.limits, place), duration, known)
	}

	return cur.setMem(fmt.Sprintf("IF %s \\in Lengths \\/ ~Longer(%s, <<0, 0>>) THEN %s ELSE %s",
		duration, duration, cur.mem, known))
}

// addedAt returns how many limits place has added.
func (u *clockUse) addedAt(place string) int {
	num := 0

	for _, limit := range u.limits {
		if limit.Place == place {
			num++
		}
	}

	return num
}

// addLimits adds those that came too late before.
func (u *clockUse) addLimits(limits []Limit) {
	u.limits = limits

	for _, limit := range limits {
		text := fmt.Sprintf("<<%d, %d>>", limit.After/time.Second, limit.After%time.Second)
		if !slices.Contains(u.lengths, text) {
			u.lengths = append(u.lengths, text)
		}

		if !slices.Contains(u.nanos, int64(limit.After)) {
			u.nanos = append(u.nanos, int64(limit.After))
		}
	}
}

// limitIn returns the limit that TLC stopped at according to its output, if it did.
func (s *Spec) limitIn(output string) *LimitError {
	match := limitParts.FindStringSubmatch(output)
	if match == nil {
		return nil
	}

	after, err := time.ParseDuration(match[2] + "s" + match[3] + "ns")

	for index, place := range s.limits {
		if err == nil && strconv.Itoa(index) == match[1] {
			return &LimitError{Limit{Place: place, After: after}}
		}
	}

	return nil
}
