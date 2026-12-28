package check

import (
	"fmt"
	"go/token"
	"reflect"
	"slices"

	"github.com/Alishahryar1/tla-go/internal/tlc"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// An explainer describes the steps of a trace.
//
// Some code has no position in the package: the replacements of standard
// packages and what the compiler generates. Its steps are shown at the call that
// led there.
type explainer struct {
	spec   *translate.Spec
	latest map[int]token.Position // of each goroutine, at first where it was started
	mem    translate.Memory       // in the state that it has got to
}

// set changes the memory, given pairs of an address and the values from there on.
func (e *explainer) set(changes tlc.Value) {
	for _, change := range changes.Items() {
		addr := change.Items()[0].Int()
		for i, cell := range change.Items()[1].Items() {
			e.mem[addr+i] = cell
		}
	}
}

// explain describes the rule that found broke, how the program got there and what
// was about to happen then.
func explain(spec *translate.Spec, found *tlc.Result) *Violation {
	expl := &explainer{spec, map[int]token.Position{}, translate.Memory{}}
	expl.set(found.Trace[0]["mem"])

	last := found.Trace[len(found.Trace)-1]
	kind, rule := expl.broken(found)

	var (
		steps   []Step
		earlier Step
	)

	race := newRace(last)

	for i, state := range found.Trace[1:] {
		before := found.Trace[i]
		if race != nil && race.hasEarlier(before, state) {
			earlier = expl.next(before, race.other)
		}

		expl.set(before["changes"]) // by the step after it

		done := expl.steps(before, state)
		if !expl.initializing(before) || expl.initializing(last) || pcOf(state["action"]) == spec.Begin {
			steps = append(steps, done...)
		}
	}

	violation := &Violation{Kind: kind, Rule: rule, Steps: steps, Pending: expl.pending(last), Race: nil}

	if race != nil {
		if race.both {
			earlier = expl.next(last, race.other)
		}

		violation.Race = []Step{earlier, expl.next(last, race.goroutine)}
	}

	return violation
}

// broken returns the rule that was broken, with its name if it is an invariant.
func (e *explainer) broken(found *tlc.Result) (Kind, string) {
	if found.Outcome == tlc.Deadlock {
		return Deadlock, ""
	}

	switch found.Invariant {
	case translate.NoPanic:
		if e.hasFailed(found.Trace[len(found.Trace)-1]) {
			return Exit, ""
		}

		return Panic, ""
	case translate.NoDataRace:
		return DataRace, ""
	case translate.NoBadUnlock:
		return BadUnlock, ""
	default:
		return Invariant, e.spec.Invariants[found.Invariant]
	}
}

// hasFailed reports whether the program has ended with an error.
func (e *explainer) hasFailed(state tlc.State) bool {
	for index := range state["stacks"].Items() {
		frames := framesOf(state, index+1)
		if len(frames) > 0 && e.pointOf(frames[len(frames)-1]).Fails {
			return true
		}
	}

	return false
}

// The variable action has the goroutine of a step, its pc, which way it went, and
// the goroutine that it handed a value to, or 0.
func pcOf(action tlc.Value) string { return action.Items()[1].Text() }

// framesOf returns the call stack of a goroutine.
func framesOf(state tlc.State, goroutine int) []tlc.Value {
	return state["stacks"].Items()[goroutine-1].Items()
}

func (e *explainer) pointOf(frame tlc.Value) translate.Point {
	return e.spec.Points[frame.Field("pc").Text()]
}

// initializing reports whether the packages are not initialized yet.
func (e *explainer) initializing(state tlc.State) bool {
	frames := framesOf(state, 1)

	return len(frames) > 0 && frames[0].Field("pc").Text() == e.spec.Begin
}

// position returns where a goroutine is, given its call stack.
func (e *explainer) position(goroutine int, frames []tlc.Value) token.Position {
	for _, frame := range slices.Backward(frames) {
		if point := e.pointOf(frame); point.Pos.IsValid() {
			return point.Pos
		}
	}

	return e.latest[goroutine]
}

func (e *explainer) step(goroutine int, point translate.Point, action string) Step {
	return Step{
		Goroutine: goroutine, Func: point.Func, Pos: point.Pos, Action: action,
		Vars: e.spec.Vars(e.mem),
	}
}

// steps describes what happened between two states: nothing to show for local
// code, and otherwise a step and the panic that it led to, if any.
func (e *explainer) steps(before, after tlc.State) []Step {
	action := after["action"].Items()
	goroutine, which, receiver := action[0].Int(), action[2], action[len(action)-1].Int()
	frames := framesOf(before, goroutine)
	pos := e.position(goroutine, frames)

	e.latest[goroutine] = pos
	if started := len(after["stacks"].Items()); started > len(before["stacks"].Items()) {
		e.latest[started] = pos
	}

	var steps []Step

	point := e.spec.Points[pcOf(after["action"])]
	if text := point.Did(which, e.mem); text != "" {
		if receiver > 0 {
			text += fmt.Sprintf(" (to goroutine %d)", receiver)
		}

		point.Pos = pos
		steps = append(steps, e.step(goroutine, point, text))
	}

	// The step may have gone on to code that panics.
	if panicked, ok := newPanic(frames, framesOf(after, goroutine)); ok {
		origin := e.spec.Points[panicked.pc]
		if !origin.Pos.IsValid() {
			origin.Pos = pos
		}

		steps = append(steps, e.step(goroutine, origin, origin.Panics(panicked.val, e.mem)))
	}

	return steps
}

// pending describes what each goroutine is about to do.
func (e *explainer) pending(state tlc.State) []Step {
	var steps []Step

	for index := range state["stacks"].Items() {
		goroutine := index + 1

		frames := framesOf(state, goroutine)
		if len(frames) > 0 && !e.pointOf(frames[len(frames)-1]).Idle {
			steps = append(steps, e.next(state, goroutine))
		}
	}

	return steps
}

// next describes what a running goroutine is about to do.
func (e *explainer) next(state tlc.State, goroutine int) Step {
	frames := framesOf(state, goroutine)
	top := frames[len(frames)-1]
	point := e.pointOf(top)
	point.Pos = e.position(goroutine, frames)

	return e.step(goroutine, point, point.Next(top, e.mem))
}

// A panicking is a panic that unwinds a stack.
type panicking struct {
	pc  string // where it happened
	val tlc.Value
	// The pc of the Goexit that goes on after it, if any.
	exit string
}

func panicsIn(frames []tlc.Value) []panicking {
	var found []panicking

	for _, frame := range frames {
		if state, ok := frame.Lookup("panic"); ok && state.IsList() {
			if items := state.Items(); len(items) > 0 {
				found = append(found, panicking{items[0].Text(), items[1], items[2].Text()})
			}
		}
	}

	return found
}

// newPanic returns the panic that unwinds the stack after a step but did not
// before it.
func newPanic(before, after []tlc.Value) (panicking, bool) {
	old := panicsIn(before)

	for _, now := range panicsIn(after) {
		known := func(then panicking) bool {
			return now.pc == then.pc && reflect.DeepEqual(now.val, then.val) || now.pc == then.exit
		}
		if !slices.ContainsFunc(old, known) {
			return now, true
		}
	}

	var none panicking

	return none, false
}
