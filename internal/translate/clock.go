package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"time"

	"golang.org/x/tools/go/ssa"
)

// A time.Time is <<TRUE, d>>, the moment d after the program started, or
// <<FALSE, d>>, which is d after the zero time. The latter is always earlier.
//
// Only a model that uses such values has a clock, in the cell of memory after
// the package variables. Reading the clock moves it: to the same moment, or to
// any later one that the program may tell from it. Those are the deadlines that
// the program made with Time.Add, the clock plus a duration that the program
// mentions, and one nanosecond after each. Timers move it to when they fire.
//
// The clock is a record of
//
//	now      the moment, a duration
//	seen     whether the program may still compare something with now, so that
//	         the next moment is different from it
//	marks    the deadlines from now on
//	lengths  durations that the program worked out
//	kinds    which cells of memory have times in them, see ageOperators
const clockOperators = `NewClock ==
  [now |-> <<0, 0>>, seen |-> FALSE, marks |-> {}, lengths |-> {}, kinds |-> KnownKinds]
\* The longest durations stand for all that are longer. Calculating with them fails.
Farthest(forward) == IF forward THEN ` + longestDuration + ` ELSE ` + leastDuration + `
SetClock(m, to, seen) ==
  [m EXCEPT ![1][Clock] = [@ EXCEPT !.now = to, !.seen = seen, !.marks = {d \in @ : ~Longer(to, d)}]]
ReadClock(m, to, lasting) == SetClock(m, to, lasting \/ (m[1][Clock].seen /\ to = m[1][Clock].now))
\* When something that starts now and takes d ends.
Deadline(m, d) ==
  LET now == m[1][Clock].now IN
  IF d[1] >= 2147483646 - now[1] THEN Farthest(TRUE) ELSE AddDuration(now, d)
Moments(m, lengths) ==
  LET clock == m[1][Clock]
      next(d) == AddDuration(d, <<0, 1>>)
      later == {d \in clock.marks : Longer(d, clock.now)} \cup
               ({Deadline(m, d) : d \in lengths} \ {Farthest(TRUE)})
  IN {clock.now} \cup later \cup {next(d) : d \in later} \cup
     (IF clock.seen \/ clock.now \in clock.marks THEN {next(clock.now)} ELSE {})
Elapse(m, to) ==
  IF Longer(to, m[1][Clock].now) /\ to # Farthest(TRUE) THEN SetClock(m, to, FALSE) ELSE m
\* The first tick after now of a ticker that was due at that time.
NextTick(m, due, every) ==
  LET late == RemDuration(AddDuration(m[1][Clock].now, NegDuration(due)), every)
  IN Deadline(m, AddDuration(every, NegDuration(late)))
Mark(m, d) ==
  IF Longer(m[1][Clock].now, d) THEN m ELSE [m EXCEPT ![1][Clock].marks = @ \cup {d}]
`

// zeroTime is the zero value of a time.Time.
const zeroTime = "<<FALSE, <<0, 0>>>>"

// isMoment reports whether typ is time.Time or a type that is defined as that. They have
// the same underlying type, a struct with private fields, that no other type has.
func isMoment(typ types.Type) bool {
	structure, ok := typ.Underlying().(*types.Struct)
	if !ok || structure.NumFields() == 0 {
		return false
	}

	first := structure.Field(0)

	return first.Name() == "wall" && first.Pkg().Path() == pathTime
}

// clockUse is how a model uses the clock.
type clockUse struct {
	used    bool
	lengths []string // the durations in the code
	nanos   []int64  // the same in nanoseconds
	units   []int64  // of times as integers, in nanoseconds
	kinds   []string // see ageOperators
	ticks   bool     // whether the program looks at a time that it received
	mixed   bool     // whether the program does what the ages of times cannot tell

	fromInts bool // whether the program makes times from integers
	exact    bool // whether it can tell how far apart two times are, however far

	deadlines bool // whether contexts keep their deadlines
	boxed     bool // whether interfaces can hold times
	phase     bool // whether the program looks at the nanoseconds of times
}

func (u *clockUse) size() int {
	if !u.used {
		return 0
	}

	num := 1 + len(u.lengths) + len(u.nanos) + len(u.units) + len(u.kinds)
	for _, is := range []bool{u.mixed, u.ticks, u.fromInts, u.exact, u.deadlines, u.boxed, u.phase} {
		if is {
			num++
		}
	}

	return num
}

// mention notes that the code has the given duration in it, or its opposite.
func (u *clockUse) mention(duration *ssa.Const) {
	marker := isMarker(duration)
	if constant.Sign(duration.Value) < 0 {
		duration = ssa.NewConst(constant.UnaryOp(token.SUB, duration.Value, 0), duration.Type())
	}

	text, ok := durationLiteral(duration)
	if u.used && ok && constant.Sign(duration.Value) > 0 && !slices.Contains(u.lengths, text) {
		u.lengths = append(u.lengths, text)
		if !marker {
			u.measure(duration)
		}
	}
}

// fewNanoseconds is the longest time that is more likely a mark than a duration.
const fewNanoseconds = 999

// isMarker reports whether duration is a negative one of a few nanoseconds. It is
// likely one like -1 for no limit, which a program only compares with others.
func isMarker(duration *ssa.Const) bool { return isBetween(duration, -fewNanoseconds, -1) }

// measure notes that the program compares times that are this far apart.
func (u *clockUse) measure(duration *ssa.Const) {
	nanos, _ := constant.Int64Val(constant.ToInt(duration.Value))
	if nanos = max(nanos, -nanos); !slices.Contains(u.nanos, nanos) {
		u.nanos = append(u.nanos, nanos)
	}
}

// mentionInt notes that the code has an integer in it. If the program has times as
// integers, it can be a duration. As a few nanoseconds are more likely something
// else, they do not count.
func (u *clockUse) mentionInt(num *ssa.Const) {
	for _, unit := range u.units {
		nanos := constant.BinaryOp(constant.ToInt(num.Value), token.MUL, constant.MakeInt64(unit))
		if _, exact := constant.Int64Val(nanos); !exact {
			continue
		}

		duration := ssa.NewConst(nanos, num.Type())
		if !isBetween(duration, -fewNanoseconds, fewNanoseconds) {
			u.mention(duration)
		}
	}
}

// definitions defines what clockOperators need. The clock is at addr.
func (u *clockUse) definitions(addr int) string {
	lengths := slices.Sorted(slices.Values(u.lengths))

	return fmt.Sprintf("\\* The clock, if the model has one, and the durations in the code.\n"+
		"Clock == %d\nLengths == {%s}\n", addr, strings.Join(lengths, ", "))
}

// clockCall translates a call of one of the functions that the replacements of
// packages leave to the translator, if it is about the clock or
// random numbers.
func (c *compiler) clockCall(cur *run, call *ssa.Call, name string) (string, bool) {
	arg := func(i int) string { return c.operand(cur, call.Call.Args[i], c.pos(call)) }

	switch name {
	case "timed", "hasDeadlines":
		cur.top().env[call] = boolean(c.uses.clock.used && (name == "timed" || c.uses.clock.deadlines))

		return "", true
	case "needDeadlines", "counts":
		c.uses.clock.use(call, name)

		return "", true
	case "readClock", "nanosecond":
		return c.readTime(cur, call, name, arg(0)), true
	case "mark", "elapse":
		return c.changeClock(cur, name, arg(0)), true
	}

	if name == "isRunning" {
		c.uses.clock.used = true
	}

	if val, ok := clockValue(name, cur.mem, arg); ok {
		return c.bind(cur, call, val), true
	}

	return c.randomCall(cur, call, name)
}

// readTime reads the clock, or the nanoseconds of the time arg.
func (c *compiler) readTime(cur *run, call *ssa.Call, name, arg string) string {
	c.uses.clock.used = true

	if name == "nanosecond" {
		c.uses.clock.phase = true

		return c.bind(cur, call, c.fromInt(arg+"[2][2]"))
	}

	c.onlyInSteps(cur, c.pos(call))

	return cur.setMem(fmt.Sprintf("ReadClock(%s, pick, %s)", cur.mem, arg)) + c.bind(cur, call, "pick")
}

// changeClock marks a deadline, or moves the clock to one.
func (c *compiler) changeClock(cur *run, name, moment string) string {
	switch {
	case name == "elapse":
		// Others notice that, so it has to be a step of its own, see plainOps.
		if cur.mode == stepping && cur.atomic == 0 {
			c.unsupportedf(cur.top().fn.Pos(), "moving the clock (internal error: outside an atomic function)")
		}

		return cur.setMem(fmt.Sprintf("Elapse(%s, %s)", cur.mem, moment))
	case cur.mode == stepping:
		return cur.setMem(fmt.Sprintf("Mark(%s, %s)", cur.mem, moment))
	default:
		return ""
	}
}

// use notes what a call that does nothing else says about the program.
func (u *clockUse) use(call *ssa.Call, name string) {
	if name == "needDeadlines" {
		u.used, u.deadlines = true, true

		return
	}

	unit, _ := constant.Int64Val(as[ssa.Const](call.Call.Args[0]).Value)
	if !slices.Contains(u.units, unit) {
		u.units = append(u.units, unit)
	}
}

// clockValue returns the result of the function called name, given its arguments, if
// it has no other effect.
func clockValue(name, mem string, arg func(int) string) (string, bool) {
	switch name {
	case "isRunning":
		return arg(0) + "[1]", true
	case "offset":
		return arg(0) + "[2]", true
	case "timeAt":
		return tuple([]string{arg(0), arg(1)}), true
	case "farthest":
		return "Farthest(" + arg(0) + ")", true
	case "deadline":
		return fmt.Sprintf("Deadline(%s, %s)", mem, arg(0)), true
	case "nextTick":
		return fmt.Sprintf("NextTick(%s, %s, %s)", mem, arg(0), arg(1)), true
	default:
		return "", false
	}
}

// learn notes a duration, the result of inst, that is multiplied, divided or shifted:
// the program can compare the time that something took with it.
func (c *compiler) learn(cur *run, inst *ssa.BinOp, duration string) string {
	if !c.uses.clock.used || cur.mode != stepping || !isDuration(inst.Type()) ||
		!slices.Contains([]token.Token{token.MUL, token.QUO, token.SHL, token.SHR}, inst.Op) || onlyConverts(inst) {
		return ""
	}

	return cur.setMem(fmt.Sprintf(
		"IF Longer(%s, <<0, 0>>) THEN [%s EXCEPT ![1][Clock].lengths = @ \\cup {%s}] ELSE %s",
		duration, cur.mem, duration, cur.mem))
}

// onlyConverts reports whether inst is a product that only scales a duration, or a
// quotient that counts how often one is in another.
func onlyConverts(inst *ssa.BinOp) bool {
	for _, val := range []ssa.Value{inst.X, inst.Y} {
		known, ok := val.(*ssa.Const)
		if !ok {
			continue
		}

		short := constant.Compare(known.Value, token.LSS, constant.MakeInt64(int64(time.Microsecond)))
		if inst.Op == token.MUL && short || val == inst.Y && (inst.Op == token.SHL || inst.Op == token.QUO && !short) {
			return true
		}
	}

	return false
}

// readsClock is the name of the function that does.
const readsClock = "Now"

// readingFor returns the function to run for a call that reads the clock, if
// there is one that leads to fewer states.
//
// One is for when the program is done with the result before anything else can
// happen. Then it does not matter whether the next moment is the same, so that a
// loop that waits for a deadline comes back to an earlier state.
//
// The other is for when the program only measures from the result. Then it is
// enough that later moments are as far from it as the program can tell.
func (c *compiler) readingFor(call *ssa.Call) *ssa.Function {
	function, _ := c.pkg.callee(&call.Call)
	if function == nil || !isShim(function) {
		return nil
	}

	switch name := function.Name(); {
	case name != readsClock && name != "Since" && name != "Until":
		return nil
	case soon(call, call):
		return function.Pkg.Func("brief" + name)
	case name == readsClock && onlyStart(call):
		return function.Pkg.Func("startNow")
	default:
		return nil
	}
}

// onlyStart reports whether the time val is only used to measure from it.
func onlyStart(val ssa.Value) bool {
	return !slices.ContainsFunc(*val.Referrers(), func(use ssa.Instruction) bool {
		if isDebug(use) {
			return false
		}

		call, ok := use.(*ssa.Call)
		if !ok || call.Call.StaticCallee() == nil {
			return true
		}

		args := call.Call.Args

		switch method := timeMethod(call); {
		case call.Call.StaticCallee().String() == "time.Since":
			return false
		case method == methodSub:
			return args[1] != val || args[0] == val
		case method == methodAdd:
			known, ok := args[1].(*ssa.Const)

			return !ok || constant.Sign(known.Value) < 0
		default:
			return true
		}
	})
}

// soon reports whether val is only used in the block of from, by comparing it and
// before anything happens that could make another time to compare it with.
func soon(val ssa.Value, from *ssa.Call) bool {
	return !slices.ContainsFunc(*val.Referrers(), func(use ssa.Instruction) bool {
		if isDebug(use) {
			return false
		}

		if use.Block() != from.Block() || !quiet(from, use) {
			return true
		}

		switch use := use.(type) {
		case *ssa.BinOp:
			return isDuration(use.Type()) && !soon(use, from)
		case *ssa.Call:
			method := timeMethod(use)
			if method == methodAdd || method == methodSub {
				return !soon(use, from)
			}

			return !comparesTimes(method)
		default:
			return true
		}
	})
}

// quiet reports whether nothing between from and target, in the same block, can
// read the clock or get a time that another goroutine read from it.
func quiet(from *ssa.Call, target ssa.Instruction) bool {
	instrs := from.Block().Instrs
	for _, instr := range instrs[slices.Index(instrs, ssa.Instruction(from))+1:] {
		if instr == target {
			return true
		}

		switch instr := instr.(type) {
		case *ssa.UnOp:
			if instr.Op == token.ARROW || hasTime(instr.Type()) {
				return false
			}
		case *ssa.Call:
			if timeMethod(instr) == "" {
				return false
			}
		case *ssa.DebugRef, *ssa.BinOp, *ssa.FieldAddr, *ssa.Field, *ssa.IndexAddr, *ssa.Convert, *ssa.ChangeType:
		default:
			return false
		}
	}

	return false // it comes before, in a loop
}

// Methods of time.Time that make other values from times.
const (
	methodAdd = "Add"
	methodSub = "Sub"
)

// comparesTimes reports whether the method of time.Time only compares times.
func comparesTimes(method string) bool {
	return slices.Contains([]string{"After", "Before", "Compare", "Equal", "IsZero"}, method)
}

// timeMethod returns the name of the method of time.Time that call is of, if any.
func timeMethod(call *ssa.Call) string {
	function := call.Call.StaticCallee()
	if function == nil || function.Signature.Recv() == nil || !isMoment(function.Signature.Recv().Type()) {
		return ""
	}

	return function.Name()
}
