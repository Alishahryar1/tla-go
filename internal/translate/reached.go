package translate

import (
	"errors"
	"fmt"
	"reflect"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// Code that cannot be translated matters only if the program gets to it, and most programs
// have some that they do not get to, such as the date in a log line. So a step ends where
// such code starts, with an expression that stops TLC. As TLC tries all schedules, a model
// passes only if none of them gets there.
//
// This holds only for steps. An invariant with such code is an error in any case.
//
// In the same way, a large library has far more code than a program gets to. So only the
// steps near the start are translated at first. If TLC gets to another one, the next
// translation also has all steps of the functions that are running there, and those near them.

// stopped is what TLC fails with, followed by an index of Spec.stops.
const stopped = "tla-go: stopped at "

// tooFar is what TLC fails with at a step that is not translated, followed by the pcs of
// the goroutine's stack.
const tooFar = "tla-go: too far"

var (
	stopIndex = regexp.MustCompile(stopped + `(\d+)`)
	stackPcs  = regexp.MustCompile(`"(\w+)"`)
)

// If TLC stops at code that sets variables while the packages are initialized, the program
// may still never use them. So the next translation leaves out all of the initialization that
// is connected to that code, and stops where the program uses one of these variables instead.

// stop is a place where TLC stops.
type stop struct {
	why  UnsupportedError
	vars []string // that the package initializer sets there, if that is known
	deep bool     // whether the stack of the goroutine tells which these are
}

// UnsetError reports that TLC got to code that is not supported in the initialization of
// variables.
type UnsetError struct {
	Vars []string // all that are connected to it, for Options.Unset
	Why  UnsupportedError
}

func (e *UnsetError) Error() string {
	return e.Why.Error() + ", to initialize " + strings.Join(e.Vars, ", ")
}

// FarError reports that TLC got to a step that is not translated.
type FarError struct {
	Functions []string // that are running then, for Options.Around
}

func (e *FarError) Error() string { return "not translated: " + strings.Join(e.Functions, ", ") }

// Reached returns why TLC failed with the given output if it got to code that is not
// translated: an *UnsupportedError, *UnsetError or *FarError. It is nil if TLC failed for
// another reason.
func (s *Spec) Reached(output string) error {
	if _, stack, isFar := strings.Cut(output, tooFar); isFar {
		pcs := stackOf(stack)

		functions := make([]string, len(pcs))
		for i, pc := range pcs {
			functions[i] = s.functions[pc]
		}

		return &FarError{functions}
	}

	match := stopIndex.FindStringSubmatchIndex(output)
	if match == nil {
		return nil
	}

	for index, found := range s.stops {
		if strconv.Itoa(index) != output[match[2]:match[3]] {
			continue
		}

		if found.deep {
			for _, pc := range stackOf(output[match[1]:]) {
				found.vars = append(found.vars, s.settings[pc]...) // only one initializer is running
			}
		}

		if len(found.vars) > 0 {
			return &UnsetError{found.vars, found.why}
		}

		return &found.why
	}

	return nil
}

// stackOf returns the pcs of the stack that text starts with.
func stackOf(text string) []string {
	stack, _, _ := strings.Cut(text, ">>")

	matches := stackPcs.FindAllStringSubmatch(stack, -1)

	pcs := make([]string, len(matches))
	for i, match := range matches {
		pcs[i] = match[1]
	}

	return pcs
}

// refusal is a step that is not translated.
type refusal struct {
	pc   string
	stop string // stops TLC because it is not supported, or is empty if it was too far
}

// writeStops writes NoStop, which stops TLC in a state in which a goroutine is at a step
// that is not translated. That comes before the steps of all goroutines, as these could
// depend on it.
func (c *compiler) writeStops(out *strings.Builder) {
	if len(c.refused) == 0 {
		out.WriteString("NoStop == TRUE\n\n")

		return
	}

	pcs := make([]string, len(c.refused))

	var why strings.Builder

	for i, step := range c.refused {
		pcs[i] = strconv.Quote(step.pc)

		if step.stop != "" {
			fmt.Fprintf(&why, "IF Last(stacks[g]).pc = %q THEN %s\n    ELSE ", step.pc, step.stop)
		}
	}

	fmt.Fprintf(&why, "Assert(FALSE, <<%q, [i \\in DOMAIN stacks[g] |-> stacks[g][i].pc]>>)", tooFar)
	fmt.Fprintf(out, `NotTranslated == {%s}
NoStop ==
  \A g \in Goroutines : Running(g) /\ Last(stacks[g]).pc \in NotTranslated =>
    %s

`, strings.Join(pcs, ", "), why.String())
}

// addSteps translates opts.Steps steps from where the program starts, all of the functions
// opts.Around, and as many from each of these. It makes TLC stop at the others.
func (m *module) addSteps(opts Options) {
	m.addNear(opts.Steps)

	for m.addAround(opts) {
	}

	for _, place := range m.c.far {
		m.c.refused = append(m.c.refused, refusal{place.pc, ""})
	}
}

// addAround translates what is left of the first of opts.Around that has steps which are
// not translated, and what is near. It reports whether there is one.
func (m *module) addAround(opts Options) bool {
	for _, function := range opts.Around {
		isIn := func(p *point) bool { return p.block.Parent().String() == function }
		if !slices.ContainsFunc(m.c.far, isIn) {
			continue
		}

		for _, place := range m.c.far {
			if isIn(place) {
				m.c.queue = append(m.c.queue, place)
			}
		}

		m.c.far = slices.DeleteFunc(m.c.far, isIn)
		m.addNear(max(opts.Steps, len(m.c.queue)))

		return true
	}

	return false
}

// addNear translates the steps from the points in the queue and those that can be reached
// from there, the nearest first, but no more than limit. The others become far.
func (m *module) addNear(limit int) {
	for count := 0; len(m.c.queue) > 0; {
		next := m.c.queue[0]
		m.c.queue = m.c.queue[1:]

		switch next.kind {
		case crash:
			m.crashes = append(m.crashes, strconv.Quote(next.pc))
		case exit: // only for reports
		case shared, local, begin, resume, deferred, finish, unwind:
			if count == limit {
				m.c.far = append(m.c.far, next)

				continue
			}

			count++

			step := m.c.step(next)
			if step != nil {
				m.steps = append(m.steps, step)
			}
		}
	}
}

// functions returns the names of the functions that the points are in, by pc.
func (c *compiler) functions() map[string]string {
	names := make(map[string]string, len(c.points))
	for _, place := range c.points {
		names[place.pc] = place.block.Parent().String()
	}

	return names
}

// approach queues the step at place if it was too far from the others until now.
func (c *compiler) approach(place *point) {
	index := slices.Index(c.far, place)
	if index >= 0 {
		c.far = slices.Delete(c.far, index, index+1)
		c.queue = append(c.queue, place)
	}
}

// unlessUnsupported returns the rest of a step, which translate returns, or an expression
// that stops TLC if that is not supported.
func (c *compiler) unlessUnsupported(cur *run, translate func() string) string {
	if cur.mode != stepping {
		return translate()
	}

	var text string

	why := catchUnsupported(func() { text = translate() })
	if why != nil {
		return c.refuse(cur, why)
	}

	return text
}

// refuse returns an expression that stops TLC because the program got to unsupported code.
func (c *compiler) refuse(cur *run, why *UnsupportedError) string {
	return c.stopWith(stop{*why, c.setAt(cur.setting), c.alone && cur.setting == nil})
}

// refuseAt does so for the whole step at place.
func (c *compiler) refuseAt(place *point, why *UnsupportedError) string {
	if place.alone && c.inits[place.block.Parent()] != nil {
		return c.stopWith(stop{*why, c.setAt(place.instr), false})
	}

	return c.stopWith(stop{*why, nil, place.alone})
}

func (c *compiler) stopWith(found stop) string {
	index := slices.IndexFunc(c.stops, func(other stop) bool { return reflect.DeepEqual(other, found) })
	if index < 0 {
		index = len(c.stops)
		c.stops = append(c.stops, found)
	}

	message := fmt.Sprintf("\"%s%d\"", stopped, index)
	if found.deep { // in goroutine 1, the only one
		message = fmt.Sprintf("<<%s, [i \\in DOMAIN stacks[1] |-> stacks[1][i].pc]>>", message)
	}

	return "Assert(FALSE, " + message + ")"
}

// catchUnsupported runs translate and returns the error if that finds code that is not
// supported.
func catchUnsupported(translate func()) *UnsupportedError {
	var why *UnsupportedError

	func() {
		defer func() {
			reason := recover()
			if reason == nil {
				return
			}

			err, _ := reason.(error)
			if !errors.As(err, &why) {
				panic(reason)
			}
		}()

		translate()
	}()

	return why
}
