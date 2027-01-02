package translate

import (
	"errors"
	"fmt"
	"maps"
	"math/bits"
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
// translation has the steps that ran before that, which the module notes in a register of TLC,
// and those near the places where the running functions go on. So it does the same as the one
// before up to then, and gets further each time.
//
// What is near is only a guess. So it does not start to use variables whose initialization runs
// much code, as that could take longer than all the rest. If the program gets to such a step, it
// has run for the next translation.

// stopped is what TLC fails with, followed by an index of Spec.stops.
const stopped = "tla-go: stopped at "

// tooFar is what TLC fails with at a step that is not translated, followed by the pcs of
// the goroutine's stack, those that goroutines have been at, and those of all stacks.
const tooFar = "tla-go: too far"

// stopTooFar stops TLC with that because of the goroutine whose last frame is f.
const stopTooFar = "Assert(FALSE, <<\"" + tooFar + "\", Pcs(Append(base, f)), Ran, Stacks>>)"

// ranOperator has the pcs where goroutines have been. Each thread of TLC notes them for itself.
const ranOperator = `Ran == UNION {TLCGet("all")[1][i] : i \in DOMAIN TLCGet("all")[1]}

`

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

// stopKey is the same for stops that are equal.
type stopKey struct {
	why   UnsupportedError
	first string // the first of the variables, as each is in only one group
	deep  bool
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
	Places []string   // where the functions that are running then go on, for Options.Around
	Ran    []string   // where goroutines have been, for Options.Ran
	Others [][]string // the places of all goroutines, for Options.Others
	Known  []string   // all places of the translation, for Options.Known
}

func (e *FarError) Error() string { return "not translated: " + strings.Join(e.Places, ", ") }

// GoOn changes o so that the next translation gets further than the one that ended with far.
func (o *Options) GoOn(far *FarError) {
	if o.Ran == nil {
		o.Ran = map[string]bool{}
	}

	for _, name := range slices.Concat(far.Ran, far.Places) {
		o.Ran[name] = true
	}

	// More code can split the steps before a place, and then TLC stops there first.
	ahead := slices.DeleteFunc(slices.Concat([][]string{o.Around}, o.Others), func(places []string) bool {
		return len(places) == 0 || slices.Contains(far.Ran, places[len(places)-1])
	})

	o.Around, o.Others = far.Places, slices.Concat(ahead, far.Others)

	o.Known = make(map[string]bool, len(far.Known))
	for _, name := range far.Known {
		o.Known[name] = true
	}
}

// Reached returns why TLC failed with the given output if it got to code that is not
// translated, or knows too late: an *UnsupportedError, *UnsetError, *FarError, *LimitError or *OrderError.
// It is nil if TLC failed for another reason.
func (s *Spec) Reached(output string) error {
	if _, stack, isFar := strings.Cut(output, tooFar); isFar {
		stack, ran, _ := strings.Cut(stack, ">>")
		ran, all, _ := strings.Cut(ran, "}")

		var others [][]string

		for other := range strings.SplitSeq(all, ">>") {
			if places := s.namesOf(other); len(places) > 0 {
				others = append(others, places)
			}
		}

		return &FarError{
			Places: s.namesOf(stack), Ran: s.namesOf(ran), Others: others, Known: slices.Collect(maps.Values(s.places)),
		}
	}

	late := s.limitIn(output)
	if late != nil {
		return late
	}

	ordered := s.orderIn(output)
	if ordered != nil {
		return ordered
	}

	return s.stopIn(output)
}

// stopIn returns why code is not supported if TLC stopped at such code.
func (s *Spec) stopIn(output string) error {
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

// namesOf returns the names of the points whose pcs are in text.
func (s *Spec) namesOf(text string) []string {
	matches := stackPcs.FindAllStringSubmatch(text, -1)

	names := make([]string, len(matches))
	for i, match := range matches {
		names[i] = s.places[match[1]]
	}

	return names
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
// depend on it. NoStop also notes where the goroutines are, unless all steps are translated.
func (c *compiler) writeStops(out *strings.Builder) {
	if len(c.refused) == 0 && !c.guessed {
		out.WriteString("NoStop == TRUE\n\n\\* Notes that the program gets to pc.\nNote(pc) == TRUE\n\n")

		return
	}

	pcs := make([]string, len(c.refused))

	var why strings.Builder

	for i, step := range c.refused {
		pcs[i] = strconv.Quote(step.pc)

		if step.stop != "" {
			fmt.Fprintf(&why, "IF pc = %q THEN %s\n      ELSE ", step.pc, step.stop)
		}
	}

	why.WriteString(stopTooFar)
	fmt.Fprintf(out, `NotTranslated == {%s}
\* Notes that the program gets to pc.
Note(pc) == IF pc \in TLCGet(1) THEN TRUE ELSE TLCSet(1, TLCGet(1) \cup {pc})
NoStop ==
  \A g \in Goroutines : Running(g) =>
    LET f == Last(stacks[g])
        base == Front(stacks[g])
        pc == f.pc
    IN
    IF pc \in NotTranslated THEN
      %s
    ELSE Note(pc)

`, strings.Join(pcs, ", "), why.String())
}

// addSteps translates the steps of opts.Ran and then more, near opts.Around or where the program
// starts. The more have run, the more these are, so that a program that runs for long does not
// take many rounds. It makes TLC stop at the others.
func (m *module) addSteps(opts Options) {
	if len(opts.Around) == 0 {
		first := newNearest()
		first.add(0, m.c.reached...)
		m.addNearest(first, opts.Steps)
	} else {
		m.addRan(opts.Ran)

		m.c.guesses = true
		defer func() { m.c.guesses = false }()

		limit := max(opts.Steps, len(opts.Ran))
		m.addNearestIn(m.waitingFor(opts.Known), limit, func(place *point) bool { return !opts.Known[place.name()] })
		m.addWaiting(m.stack(opts.Around), limit)
		m.addNear(slices.Concat([][]string{opts.Around}, opts.Others), growth*limit)
		m.addNearest(m.initializing(), limit)
	}

	for _, place := range m.c.reached {
		if !place.done {
			m.c.refused = append(m.c.refused, refusal{place.pc, ""})
		}
	}
}

// addNear translates the steps near the first of the stacks, and if these are fewer than limit, near
// the next ones, as other goroutines go on too.
func (m *module) addNear(stacks [][]string, limit int) {
	for _, stack := range stacks {
		limit = m.addNearest(m.near(stack), limit)
	}
}

// addRan translates the steps that ran before, and those of package initializers, as these run
// too. Which steps they have depends on the variables that the other steps use.
func (m *module) addRan(ran map[string]bool) {
	m.c.ran = true
	defer func() { m.c.ran = false }()

	for again := true; again; { // as each step can lead to more of them
		again = false

		for _, place := range m.c.reached {
			if !place.done && (ran[place.name()] || place.alone && m.c.inits[place.block.Parent()] != nil) {
				m.add(place)

				m.c.formats = m.c.formats || inPackage(place.block.Parent(), pathFmt) && m.c.inits[place.block.Parent()] == nil
				m.c.logs = m.c.logs || makesLog(place.block.Parent())
				again = true
			}
		}
	}
}

// waitingFor returns the points without a step that are not among the known ones.
func (m *module) waitingFor(known map[string]bool) *nearest {
	points := newNearest()

	for _, place := range m.c.reached {
		if !place.done && !known[place.name()] {
			points.add(0, place)
		}
	}

	return points
}

// growth is how many steps to translate on a guess for each one that has run.
const growth = 2

// stack returns the points at places, which are those of a stack.
func (m *module) stack(places []string) [][]*point {
	named := make(map[string][]*point, len(places))
	for _, place := range m.c.reached {
		named[place.name()] = append(named[place.name()], place)
	}

	stack := make([][]*point, len(places))
	for i, name := range places {
		stack[i] = named[name]
	}

	return stack
}

// initializing returns the points where package initializers can get to.
func (m *module) initializing() *nearest {
	points := newNearest()

	for _, place := range m.c.reached {
		if place.alone && !place.done {
			points.add(0, place)
		}
	}

	return points
}

// near returns the points of a stack, from where the program goes on.
func (m *module) near(places []string) *nearest {
	points := newNearest()
	stack := m.stack(places)

	for index, frame := range slices.Backward(stack) {
		points.add((len(stack)-1-index)*later, frame...)
	}

	return points
}

// addWaiting translates what the functions of a stack do once their calls return, but not what
// other functions do that they call, unless these are small. Each gets the same share of limit.
func (m *module) addWaiting(stack [][]*point, limit int) {
	const small = 8 // blocks

	for _, frame := range slices.Backward(stack) {
		points := newNearest()
		points.add(0, frame...)
		m.addNearestIn(points, limit/len(stack), func(place *point) bool {
			function := place.block.Parent()

			return function == frame[0].block.Parent() || len(function.Blocks) <= small
		})
	}
}

// later is how much further away a point counts if a call has to return first. The program is
// about to run the function that is called, and may stay there for long. So this is more than
// the steps in most functions.
const later = 200

// fork is how much further away points count each time that there are twice as many ways to go on.
// The program takes only one of them, for example to one of the functions that a call through an
// interface can go to.
const fork = 12

// nearest holds points by how many steps they are away.
type nearest struct {
	seen map[*point]bool
	away [][]*point
	at   int // the distance of the points that are translated now
}

func newNearest() *nearest { return &nearest{map[*point]bool{}, nil, 0} }

// add adds the points that are not there yet, further steps after the ones at n.at.
func (n *nearest) add(further int, places ...*point) {
	for len(n.away) <= n.at+further {
		n.away = append(n.away, nil)
	}

	for _, place := range places {
		if !n.seen[place] {
			n.seen[place] = true
			n.away[n.at+further] = append(n.away[n.at+further], place)
		}
	}
}

// addNearest translates the steps at the points and those that can be reached from there, the
// nearest first, but no more than limit. It returns how many more could have been.
func (m *module) addNearest(points *nearest, limit int) int {
	return m.addNearestIn(points, limit, func(*point) bool { return true })
}

// addNearestIn does so for the points for which isIn holds.
func (m *module) addNearestIn(points *nearest, limit int, isIn func(*point) bool) int {
	for ; points.at < len(points.away); points.at++ {
		for _, place := range points.away[points.at] {
			if !isIn(place) {
				continue
			}

			if !place.done && place.hasStep() {
				if limit == 0 {
					continue
				}

				limit--
			}

			m.add(place)

			further := 1 + fork*bits.Len(uint(max(place.ways()-1, 0)))

			for _, lead := range place.leads {
				if m.c.isWorthIt(place, lead) {
					points.add(further, lead)
				}
			}
		}
	}

	return limit
}

// ways returns to how many places the step at p can lead, including panics.
func (p *point) ways() int {
	places := map[*point]bool{}

	for _, lead := range p.leads {
		places[lead] = true
	}

	return len(places)
}

// isWorthIt reports whether to guess that the program goes on from place to lead.
func (c *compiler) isWorthIt(place, lead *point) bool {
	return (c.formats || !place.startsFormat(lead)) && (c.logs || !makesLog(lead.block.Parent())) &&
		!place.logsRarely(lead)
}

// startsFormat reports whether the source of package fmt starts at lead, where the step at p leads.
// That is much code, and most programs only use it for errors that a check does not get to. So it
// is not worth a guess until the program has got to some of it.
func (p *point) startsFormat(lead *point) bool {
	return inPackage(lead.block.Parent(), pathFmt) && !inPackage(p.block.Parent(), pathFmt)
}

// logsRarely reports the same for what the replacement of slog leaves to others: numbers with a
// fraction, texts with more than ASCII, and values that only package json, and those that belong to
// it, know. Few programs log these.
func (p *point) logsRarely(lead *point) bool {
	if !inPackage(p.block.Parent(), shimPath+pathSlog) {
		return false
	}

	function := lead.block.Parent()
	path := packagePath(function)

	return path == "strconv" || path == "internal/strconv" || strings.HasPrefix(path, pathJSON) ||
		path == pathSlog && isLeftToSlog(function.Name())
}

// hasStep reports whether a goroutine can go on from the point.
func (p *point) hasStep() bool { return p.kind != crash && p.kind != exit }

// add translates the step at place, unless that is done.
func (m *module) add(place *point) {
	if place.done {
		return
	}

	place.done = true

	m.c.checkTime()

	if place.kind == crash {
		m.crashes = append(m.crashes, strconv.Quote(place.pc))
	}

	if !place.hasStep() {
		return
	}

	m.c.from = place
	defer func() { m.c.from = nil }()

	if step := m.c.step(place); step != nil {
		m.steps = append(m.steps, step)
	}
}

// name returns text that stands for the point in all translations of the program, unlike
// its pc. A few points can have the same one.
func (p *point) name() string {
	return fmt.Sprintf("%s, block %d, instruction %d", p.block.Parent(), p.block.Index, p.index)
}

// places returns the names of the points by pc.
func (c *compiler) places() map[string]string {
	names := make(map[string]string, len(c.points))
	for _, place := range c.points {
		names[place.pc] = place.name()
	}

	return names
}

// unlessUnsupported returns the rest of a step, which translate returns, or an expression
// that stops TLC if that is not supported.
func (c *compiler) unlessUnsupported(cur *run, translate func() string) string {
	if cur.mode != stepping {
		return translate()
	}

	var (
		text string
		why  *UnsupportedError
	)

	soon := catchTooSoon(func() {
		why = catchUnsupported(func() { text = translate() })
	})

	switch {
	case soon:
		c.guessed = true

		return stopTooFar
	case why != nil:
		return c.refuse(cur, why)
	default:
		return text
	}
}

// mayWait reports whether the code that is translated now is only a step that the program may never
// get to. If it does, the next translation has it.
func (c *compiler) mayWait() bool { return c.from != nil && !c.ran && !c.alone }

// tooSoon is the panic in code that is translated on a guess, if that would start to use a
// variable whose initialization takes long, or keep the clock from using ages.
type tooSoon struct{}

// catchTooSoon runs translate and reports whether that is too soon.
func catchTooSoon(translate func()) bool {
	soon := false

	func() {
		defer func() {
			reason := recover()
			if _, soon = reason.(tooSoon); !soon && reason != nil {
				panic(reason)
			}
		}()

		translate()
	}()

	return soon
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
	key := stopKey{found.why, "", found.deep}
	if len(found.vars) > 0 {
		key.first = found.vars[0]
	}

	index, known := c.stopNumber[key]
	if !known {
		index = len(c.stops)
		c.stopNumber[key], c.stops = index, append(c.stops, found)
	}

	message := fmt.Sprintf("\"%s%d\"", stopped, index)
	if found.deep { // in goroutine 1, the only one
		message = fmt.Sprintf("<<%s, Pcs(Append(base, f))>>", message)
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

// Learn changes the options for the next translation if that is why TLC failed, see Reached. It
// reports whether it did.
func (o *Options) Learn(err error) bool {
	if far, ok := errors.AsType[*FarError](err); ok {
		o.GoOn(far)

		return true
	}

	if unset, ok := errors.AsType[*UnsetError](err); ok {
		for _, name := range unset.Vars {
			o.Unset[name] = unset.Why
		}

		return true
	}

	if late, ok := errors.AsType[*LimitError](err); ok {
		o.Limits = append(o.Limits, late.Limit)

		return true
	}

	loop, ok := errors.AsType[*OrderError](err)
	if ok {
		o.Ordered = append(o.Ordered, loop.Loop)
	}

	return ok
}
