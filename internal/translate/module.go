package translate

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// ModuleName is the name of every generated module.
const ModuleName = "Model"

// Names of the rules that every model is checked against.
const (
	NoPanic     = "NoPanic"
	NoBadUnlock = "NoBadUnlock"
	NoDataRace  = "NoDataRace"
)

// Spec is a model translated to TLA+, with what is needed to describe TLC's
// results in terms of the Go code.
type Spec struct {
	TLA, Config string
	Points      map[string]Point                   // by the pc of a stack frame
	Invariants  map[string]string                  // Go names of invariants by TLA+ name
	Vars        func(mem Memory) map[string]string // shows the package variables
	Wide        bool                               // whether integers can have 64 bits
	Begin       string                             // goroutine 1's first pc until the packages are initialized
	stops       []stop                             // the code that TLC may stop at
	limits      []string                           // the places of limits that may come too late
	loops       []string                           // those of loops over maps whose order may matter
	settings    map[string][]string                // the variables that initializers set at points, by pc
	places      map[string]string                  // the names of the points, by pc
}

// Options say how to translate.
type Options struct {
	// Wide is whether integers can have 64 bits. Otherwise TLC fails if one gets too large
	// for it, unless the model needs such integers in any case.
	Wide bool
	// Steps is how many steps to translate from the start, the nearest first. If TLC gets to
	// another one, it fails with a FarError. After that, they are more near its places, in
	// Around, and then near the Others, where goroutines were or are about to go on. That is
	// besides the ones in Ran, which has the places where goroutines have been in any check so
	// far. The more of these there are, the more are translated.
	Steps  int
	Around []string
	Others [][]string
	Ran    map[string]bool
	// Known has the places that the last translation had. A step that ran then can now lead to
	// others, as more code can split it.
	Known map[string]bool
	// Unset says why the initialization of variables is not supported, by their names. That
	// matters only once a step or an invariant uses one of them, see UnsetError.
	Unset map[string]UnsupportedError
	// Limits has the durations that came too late in the translations before, see LimitError.
	Limits []Limit
	// Ordered has the places of loops over maps whose order matters, see OrderError.
	Ordered []string
	// EveryOrder has TLC try every order of the steps, also of those whose order cannot
	// matter, or that use what a function was lent, see private.go. Two goroutines that
	// race then get to be about to access the same memory, so the variable touched stays
	// empty. The result is the same, only later, which tests check.
	EveryOrder bool
}

// Translate translates model and the invariants of p to TLA+.
func (p *Package) Translate(ctx context.Context, model *ssa.Function, opts Options) (*Spec, error) {
	for {
		// Loading more packages replaces all functions, also the model.
		result := p.attempt(ctx, p.ssa.Func(model.Name()), opts)
		if errors.Is(result.err, errTooLarge) {
			opts.Wide = true

			continue
		}

		if result.err != nil || result.more == nil {
			return result.spec, result.err
		}

		paths := append(slices.Collect(maps.Keys(p.followed)), result.more...)
		slices.Sort(paths)

		err := p.load(paths)
		if err != nil {
			return nil, err
		}
	}
}

// attempt translates model.
func (p *Package) attempt(ctx context.Context, model *ssa.Function, opts Options) *attempt {
	result := new(attempt)

	func() {
		uses := newUsage(opts)
		uses.timeUp = ctx.Err

		defer func() {
			result.stopped(recover())

			// What is not supported may only be missing.
			_, unsupported := errors.AsType[*UnsupportedError](result.err)
			if len(uses.missing) > 0 && (unsupported || result.err == nil) {
				result.err, result.more = nil, slices.Sorted(maps.Keys(uses.missing))
			}
		}()

		result.spec = p.translate(model, uses, opts)
	}()

	return result
}

// stopped notes why the translation has panicked, if it has.
func (a *attempt) stopped(reason any) {
	switch reason := reason.(type) {
	case nil:
	case *UnsupportedError:
		a.err = reason
	case loadError:
		a.err = reason.error
	case error:
		if !errors.Is(reason, errTooLarge) {
			panic(reason)
		}

		a.err = errTooLarge
	default:
		panic(reason)
	}
}

const operators = `
Goroutines == DOMAIN stacks
Running(g) == Len(stacks[g]) > 0
Last(s) == s[Len(s)]
Front(s) == SubSeq(s, 1, Len(s) - 1)
Pcs(stack) == [i \in DOMAIN stack |-> stack[i].pc]
Stacks == [g \in Goroutines |-> Pcs(stacks[g])]
Return(below, val) ==
  IF Len(below) = 0 THEN below ELSE [below EXCEPT ![Len(below)].ret = val]
Store(m, addr, val) ==
  IF Len(val) = 0 THEN m
  ELSE LET c == Cell(addr) IN
       [m EXCEPT ![Part(addr)] = SubSeq(@, 1, c - 1) \o val \o SubSeq(@, c + Len(val), Len(@))]
Cells(m, addr, n) == IF n = 0 THEN <<>> ELSE SubSeq(m[Part(addr)], Cell(addr), Cell(addr) + n - 1)
Exists(m, addr) == addr > 0 /\ Part(addr) <= Len(m) /\ Cell(addr) <= Len(m[Part(addr)])
\* Whether n more cells have room in the part of goroutine g.
HasRoom(m, g, n) == g <= 1000 /\ (IF g + 2 <= Len(m) THEN Len(m[g + 2]) ELSE 0) + n <= PartSize
\* The address of the next variable that g makes, if it has n cells.
Free(m, g, n) ==
  IF ~HasRoom(m, g, n) THEN Len(m[1]) + 1
  ELSE Address(g + 2, IF g + 2 <= Len(m) THEN Len(m[g + 2]) + 1 ELSE 1)
Extend(m, g, cells) ==
  IF ~HasRoom(m, g, Len(cells)) THEN [m EXCEPT ![1] = @ \o cells]
  ELSE IF g + 2 <= Len(m) THEN [m EXCEPT ![g + 2] = @ \o cells]
  ELSE m \o [i \in 1..(g + 1 - Len(m)) |-> <<>>] \o <<cells>>

`

// translate translates model, again and again until that finds nothing new that it uses. It
// returns nil if packages are missing.
func (p *Package) translate(model *ssa.Function, uses *usage, opts Options) *Spec {
	for {
		before := uses.size()

		mod := p.newModule(model, uses, opts)
		if uses.size() > before {
			continue
		}

		if len(uses.missing) > 0 {
			return nil
		}

		if mod.unsupported != nil {
			panic(mod.unsupported)
		}

		spec := mod.spec()
		if uses.size() == before {
			return spec
		}
	}
}

// module is the text of a model in the making.
type module struct {
	c          *compiler
	model      *ssa.Function
	first      *point
	start      []string // the first frames of goroutine 1
	steps      []*step
	crashes    []string // the pcs at which the program has crashed
	goFirst    []string // the pcs at which a goroutine goes on before the others do
	goRound    []string // those at which it does so until it has started many rounds of loops
	invariants strings.Builder
	names      map[string]string // the Go names of the invariants by their names in the model
	config     strings.Builder

	unsupported *UnsupportedError // code of an invariant
}

func (p *Package) newModule(model *ssa.Function, uses *usage, opts Options) *module {
	comp := newCompiler(p, uses)

	comp.chains, comp.model = !opts.EveryOrder, model

	mod := new(module)
	mod.c, mod.model = comp, model
	mod.first = comp.point(startOf(model.Blocks[0]).key(begin))
	mod.start = append([]string{fmt.Sprintf("[pc |-> %q]", mod.first.pc)}, comp.initFrames()...)

	mod.addSteps(opts)
	mod.findFirst(opts.EveryOrder, len(p.Invariants))

	for _, step := range mod.steps {
		step.forgets = opts.EveryOrder
	}

	mod.addInvariants(p.Invariants)

	slices.SortFunc(uses.globals, p.compareGlobals)

	return mod
}

func (m *module) spec() *Spec {
	points := make(map[string]Point, len(m.c.points))
	for _, point := range m.c.points {
		points[point.pc] = point.Point
	}

	vars := m.c.showVars()

	return &Spec{
		TLA:        m.text(),
		Config:     m.config.String(),
		Points:     points,
		Invariants: m.names,
		Vars:       vars,
		Wide:       m.c.uses.wide,
		Begin:      m.first.pc,

		stops:    m.c.stops,
		limits:   m.c.limits,
		loops:    m.c.loops,
		settings: m.c.settings(),
		places:   m.c.places(),
	}
}

// addInvariants translates the invariants.
func (m *module) addInvariants(invariants []*ssa.Function) {
	m.names = make(map[string]string, len(invariants))

	fmt.Fprintf(&m.config, "INIT Init\nNEXT Next\nVIEW View\nALIAS Shown\nINVARIANTS\n  %s\n  %s\n  %s\n",
		NoPanic, NoBadUnlock, NoDataRace)

	for i, function := range invariants {
		name := fmt.Sprintf("Inv%d_%s", i+1, clean(function.Name()))
		m.names[name] = function.Name()

		var text string

		m.unsupported = cmp.Or(m.unsupported, catchUnsupported(func() {
			text = m.c.enter(newRun(invariant, "", nextGoroutine), function, "", nil, nil)
		}))

		fmt.Fprintf(&m.invariants, "%s == Started =>\n  %s\n\n", name, indent(text))
		m.config.WriteString("  " + name + "\n")
	}
}

const header = `EXTENDS Integers, Sequences, FiniteSets, TLC

\* stacks[g] is the call stack of goroutine g, empty once it has finished.
\* mem holds all variables; a pointer is the address of one, and nil is 0. Each goroutine
\* makes its variables in a part of memory of its own, mem[g + 2], so that their addresses
\* do not tell which goroutine came first. The first part has the package variables, and
\* whatever has no room in the others. The second has the variables that were made before
\* TLC started. They can be many, and a step that changes another part does not copy them.
\* action is what the last step did: its goroutine, pc and which way it went, and the
\* goroutine it handed a value to, if any. It only explains traces, so View
\* leaves it out of what makes two states different.
\* touched[g] is the memory that goroutine g accessed since it last synchronized.
\* rounds[g] is how many rounds of loops it has started since then, or since others had their turn.
VARIABLES stacks, mem, touched, rounds, action

vars == <<stacks, mem, touched, rounds, action>>

MostRounds == ` + mostRoundsText + `
PartSize == 1048576
FirstPart == 1073741824
Address(part, cell) == IF part = 1 THEN cell ELSE FirstPart + (part - 2) * PartSize + cell - 1
Part(addr) == IF addr < FirstPart THEN 1 ELSE ((addr - FirstPart) \div PartSize) + 2
Cell(addr) == IF addr < FirstPart THEN addr ELSE ((addr - FirstPart) % PartSize) + 1
At(m, addr) == m[Part(addr)][Cell(addr)]
`

const (
	// same compares what a cell holds before and after a step.
	same = "Same(x, y) == x = y\n\n"
	// sameOfAny does so if the kind of a value can change. It is slower.
	sameOfAny = `\* TLC cannot compare a number with a tuple, but with package reflect, a cell can hold one
\* after the other.
Extended == INSTANCE TLCExt
Same(x, y) == Extended!TLCFP(x) = Extended!TLCFP(y)

`
)

// sameOperator returns the one of these that the module needs.
func (u *usage) sameOperator() string {
	if u.anyKind {
		return sameOfAny
	}

	return same
}

const shown = `\* What a trace has of each state. Memory only grows, and a step changes little of it.
\* So the first state has all of it, and each state has what the next step changes:
\* the addresses of old cells and of all new ones, with the values from there on.
Shown ==
  [stacks |-> stacks, action |-> action,
   mem |-> IF TLCGet("level") = 1 THEN {<<Address(p, 1), mem[p]>> : p \in DOMAIN mem} ELSE {},
   changes |->
     LET old(p) == IF p <= Len(mem) THEN Len(mem[p]) ELSE 0
         changed(p) == {c \in 1..old(p) : ~Same(mem[p][c], mem'[p][c])}
         added(p) == IF Len(mem'[p]) = old(p) THEN {}
                     ELSE {<<Address(p, old(p) + 1), SubSeq(mem'[p], old(p) + 1, Len(mem'[p]))>>}
         same(p) == p <= Len(mem) /\ Same(mem[p], mem'[p]) \* which TLC finds out much faster than what changed
     IN UNION {IF same(p) THEN {} ELSE {<<Address(p, c), <<mem'[p][c]>>>> : c \in changed(p)} \cup added(p)
               : p \in DOMAIN mem'},
   accesses |-> Current(action'[1]), \* of the next step
   races |-> Races]

`

// text returns the whole module.
func (m *module) text() string {
	var out strings.Builder

	fmt.Fprintf(&out, "---- MODULE %s ----\n", ModuleName)
	fmt.Fprintf(&out, "\\* Generated by tla-go from %s. Do not edit.\n", m.model.Name())
	out.WriteString(header)

	ages, recovers := m.c.ageRules(), m.c.recoverRules()
	out.WriteString("\\* The addresses of the package variables.\n" + m.c.addresses() + "\n")

	tables := m.c.tableOperators()

	ints := narrowOperators
	if m.c.uses.wide {
		ints = wideOperators + "Zero == WideZero\n" + wideBitOperators
	}

	for _, part := range [...]string{
		ranOperator, intOperators, durationOperators, bitOperators, ints, m.c.uses.floatRules(), clockOperators, operators,
		sliceOperators, m.c.uses.textRules(), m.c.uses.runeOperators(), trackOperators,
		channelOperators, mapOperators, poolOperators, m.c.uses.unhashableOperator(), m.c.uses.timeOperator(),
		m.c.numberRules(), recovers, ages, tables,
	} {
		out.WriteString(part)
	}

	fmt.Fprintf(&out, `\* Goroutine 1 initializes the packages and then runs the model.
Init ==
  /\ mem = <<%s>>
  /\ stacks = <<%s>>
  /\ touched = <<{}>>
  /\ rounds = <<0>>
  /\ action = <<0, "", 0, 0>>
  /\ TLCSet(1, {})

Started == Len(stacks) > 0 /\ (Len(stacks[1]) = 0 \/ stacks[1][1].pc # %q)

`, m.c.ahead.memory(), tuple(m.start), m.first.pc)
	out.WriteString(touchOperators)
	writeChannelRules(&out, m.c.receivers)

	m.c.writeStops(&out)
	m.c.writeUnseen(&out)

	if m.c.chains {
		m.writeChains(&out)
	}

	for _, step := range m.steps {
		if !step.chained {
			step.write(&out)
		}
	}

	m.writeNext(&out)
	m.writeBuiltinRules(&out)
	out.WriteString(m.c.uses.sameOperator() + shown)
	out.WriteString(m.invariants.String())
	out.WriteString("====\n")

	return out.String()
}

// writeNext writes what can happen in a state: a step of any goroutine, or nothing
// once all have finished, except for those that wait in the background.
func (m *module) writeNext(out *strings.Builder) {
	var idle []string

	for _, step := range m.steps {
		if step.Idle {
			idle = append(idle, strconv.Quote(step.pc))
		}
	}

	var steps []numbered

	for _, step := range m.steps {
		if !step.chained {
			steps = append(steps, numbered{step.point, "At_" + step.pc + "(g)"})
		}
	}

	all := search("Last(stacks[g]).pc", steps, tlaFalse)
	if m.c.chains {
		all = "IF Last(stacks[g]).pc \\in Local THEN LocalSteps(g) ELSE\n  " + all
	}

	fmt.Fprintf(out, "Step(g) ==\n  %s\n\n", all)
	out.WriteString("Finished ==\n")
	fmt.Fprintf(out, "  /\\ \\A g \\in Goroutines : Running(g) => Last(stacks[g]).pc \\in {%s}\n",
		strings.Join(idle, ", "))
	out.WriteString("  /\\ UNCHANGED vars\n\n")
	m.writeFirst(out)
	out.WriteString("Next == NoStop /\\\n  \\/ \\E g \\in Turns :\n       /\\ Running(g)\n")

	out.WriteString("       /\\ Step(g)\n  \\/ Finished\n\n")
}

// stepMargin is how far the new state in a step is indented.
const stepMargin = 8

func (s *step) write(out *strings.Builder) {
	text := s.Text
	if text == "" {
		text = "local code"
	}

	fmt.Fprintf(out, "\\* line %d: %s\n", s.Pos.Line, text)
	fmt.Fprintf(out, "At_%s(g) ==\n  LET f == Last(stacks[g])\n      base == Front(stacks[g])\n", s.pc)

	switch {
	case s.Op.isOneOf(Send, Receive, Select):
		s.writeAlternatives(out)
	case s.picks != "":
		fmt.Fprintf(out, "      next(pick) ==\n        %s\n  IN\n  /\\ f.pc = %q\n", indentBy(stepMargin, s.next), s.pc)
		fmt.Fprintf(out, "  /\\ \\E pick \\in %s :\n       LET new == next(pick) IN\n", s.picks)
		out.WriteString("       /\\ mem' = new.mem\n       /\\ stacks' = [stacks EXCEPT ![g] = new.stack]\n")
		fmt.Fprintf(out, "       /\\ touched' = %s\n       /\\ rounds' = %s\n", s.touch(""), s.round(""))
		fmt.Fprintf(out, "       /\\ action' = <<g, %q, pick, 0>>\n\n", s.pc)
	default:
		s.writeSingle(out)
	}
}

// writeSingle writes a step that can go only one way.
func (s *step) writeSingle(out *strings.Builder) {
	stacks, touched, rounds := "[stacks EXCEPT ![g] = next.stack]", s.touch(""), s.round("")
	if s.Op == Exit { // the program has no goroutines any more
		stacks, touched, rounds = noFrames, emptyTuple, emptyTuple
	}

	if s.born != "" {
		fmt.Fprintf(out, "      born ==\n        %s\n", indentBy(stepMargin, s.born))

		stacks = "Append(" + stacks + ", born.stack)"
	}

	fmt.Fprintf(out, "      next ==\n        %s\n  IN\n", indentBy(stepMargin, s.next))
	fmt.Fprintf(out, "  /\\ f.pc = %q\n", s.pc)

	if s.guard != "" {
		fmt.Fprintf(out, "  /\\ %s\n", s.guard)
	}

	fmt.Fprintf(out, "  /\\ mem' = next.mem\n  /\\ stacks' = %s\n  /\\ touched' = %s\n  /\\ rounds' = %s\n",
		stacks, touched, rounds)
	fmt.Fprintf(out, "  /\\ action' = <<g, %q, 0, 0>>\n\n", s.pc)
}

// access returns an access to count cells of memory from addr on, as TLA+.
func access(addr, count string, write, atomic bool) string {
	return fmt.Sprintf("<<%s, %s, %s, %s>>", addr, count, boolean(write), boolean(atomic))
}

// writeBuiltinRules writes the rules that hold for every correct Go program.
//
// A program has a data race exactly when some interleaving of it reaches a
// state where two goroutines are both about to access the same memory, at
// least one of them to write and not both with package sync/atomic. The Go
// memory model promises that programs without data races behave as if their
// goroutines were interleaved, so this check is also what makes it valid to
// explore only interleavings. Not all of them are tried, so one of the two accesses
// may also be an earlier one, see orders.go.
//
// One kind of race is missed: when all that orders two accesses is that a
// select took its default case because a buffer was full or empty. Go does not
// count that as synchronization, but in an interleaving it does order them.
func (m *module) writeBuiltinRules(out *strings.Builder) {
	var accesses, unlocks []numbered

	for _, step := range m.steps {
		if len(step.accesses) > 0 && !step.alone {
			accesses = append(accesses, numbered{step.point, "{" + strings.Join(step.accesses, ", ") + "}"})
		}

		if step.Op.isOneOf(Unlock, WriteUnlock, ReadUnlock) {
			unlocks = append(unlocks, numbered{step.point, step.guard})
		}
	}

	fmt.Fprintf(out, "%s ==\n  \\A g \\in Goroutines : Running(g) => Last(stacks[g]).pc \\notin {%s}\n\n",
		NoPanic, strings.Join(m.crashes, ", "))
	fmt.Fprintf(out, "%s ==\n  \\A g \\in Goroutines : Running(g) =>\n    LET f == Last(stacks[g]) IN\n    %s\n\n",
		NoBadUnlock, search("f.pc", unlocks, tlaTrue))
	fmt.Fprintf(out, `\* The first cell, the number of cells, whether it is a write and whether atomic.
Accesses(g) ==
  LET f == Last(stacks[g]) IN
  %[1]s

Conflict(a, b) ==
  /\ a[3] \/ b[3]
  /\ ~(a[4] /\ b[4])
  /\ a[2] > 0 /\ b[2] > 0
  /\ a[1] < b[1] + b[2]
  /\ b[1] < a[1] + a[2]

%[2]s ==
  LET access == [g \in {h \in Goroutines : Running(h)} |-> Accesses(g)]
      others(g) == {h \in DOMAIN access : g < h} \cup {h \in Goroutines \ {g} : touched[h] # {}}
      of(h) == touched[h] \cup (IF h \in DOMAIN access THEN access[h] ELSE {})
  IN \A g \in {h \in DOMAIN access : access[h] # {}} : \A h \in others(g) :
       \A a \in access[g], b \in of(h) : ~Conflict(a, b)

\* If there is a data race: the goroutine of an access, the one of an earlier access, or of one
\* that it is about to do too, the access, and which of the two it is.
Current(g) == IF g \in Goroutines /\ Running(g) THEN Accesses(g) ELSE {}
Races ==
  IF %[2]s THEN {} ELSE
  UNION {{<<g, h, a, \E b \in Current(h) : Conflict(a, b)>> :
            a \in {a \in Current(g) : \E b \in touched[h] \cup Current(h) : Conflict(a, b)}}
         : <<g, h>> \in {pair \in Goroutines \X Goroutines : pair[1] # pair[2]}}

`, search("f.pc", accesses, "{}"), NoDataRace)
}

// attempt is the outcome of a translation.
type attempt struct {
	spec *Spec
	more []string // the other packages that the model needs, if there is no spec
	err  error
}

// compareGlobals orders variables as in the source, those of the package itself first.
// It cannot compare their token.Pos, which depends on the file that was read first.
func (p *Package) compareGlobals(left, right *ssa.Global) int {
	if left.Pkg != right.Pkg {
		if left.Pkg == p.ssa {
			return -1
		}

		if right.Pkg == p.ssa {
			return 1
		}
	}

	from, other := p.fset.Position(left.Pos()), p.fset.Position(right.Pos())

	return cmp.Or(
		strings.Compare(left.Pkg.Pkg.Path(), right.Pkg.Pkg.Path()),
		strings.Compare(from.Filename, other.Filename),
		cmp.Compare(from.Offset, other.Offset),
		strings.Compare(left.Name(), right.Name()),
	)
}
