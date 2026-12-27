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
const clockOperators = `NewClock == [now |-> <<0, 0>>, seen |-> FALSE, marks |-> {}, lengths |-> {}, kinds |-> KnownKinds]
\* The longest durations stand for all that are longer. Calculating with them fails.
Farthest(forward) == IF forward THEN <<2147483647, 1000000000>> ELSE <<-2147483647 - 1, 0>>
SetClock(m, to, seen) ==
  [m EXCEPT ![Clock] = [@ EXCEPT !.now = to, !.seen = seen, !.marks = {d \in @ : ~Longer(to, d)}]]
ReadClock(m, to, lasting) == SetClock(m, to, lasting \/ (m[Clock].seen /\ to = m[Clock].now))
\* When something that starts now and takes d ends.
Deadline(m, d) ==
  LET now == m[Clock].now IN
  IF d[1] >= 2147483646 - now[1] THEN Farthest(TRUE) ELSE AddDuration(now, d)
Moments(m, lengths) ==
  LET clock == m[Clock]
      next(d) == AddDuration(d, <<0, 1>>)
      later == {d \in clock.marks : Longer(d, clock.now)} \cup
               ({Deadline(m, d) : d \in lengths} \ {Farthest(TRUE)})
  IN {clock.now} \cup later \cup {next(d) : d \in later} \cup
     (IF clock.seen \/ clock.now \in clock.marks THEN {next(clock.now)} ELSE {})
Elapse(m, to) ==
  IF Longer(to, m[Clock].now) /\ to # Farthest(TRUE) THEN SetClock(m, to, FALSE) ELSE m
\* The first tick after now of a ticker that was due at that time.
NextTick(m, due, every) ==
  LET late == RemDuration(AddDuration(m[Clock].now, NegDuration(due)), every)
  IN Deadline(m, AddDuration(every, NegDuration(late)))
Mark(m, d) ==
  IF Longer(m[Clock].now, d) THEN m ELSE [m EXCEPT ![Clock].marks = @ \cup {d}]
`

// zeroTime is the zero value of a time.Time.
const zeroTime = "<<FALSE, <<0, 0>>>>"

func isMoment(t types.Type) bool { return isTime(t, "Time") }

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
}

func (u *clockUse) size() int {
	if !u.used {
		return 0
	}
	n := 1 + len(u.lengths) + len(u.nanos) + len(u.units) + len(u.kinds)
	for _, is := range []bool{u.mixed, u.ticks, u.fromInts, u.exact, u.deadlines} {
		if is {
			n++
		}
	}
	return n
}

// mention notes that the code has the duration d in it, or -d.
func (u *clockUse) mention(d *ssa.Const) {
	marker := isMarker(d)
	if constant.Sign(d.Value) < 0 {
		d = ssa.NewConst(constant.UnaryOp(token.SUB, d.Value, 0), d.Type())
	}
	text, ok := durationLiteral(d)
	if u.used && ok && constant.Sign(d.Value) > 0 && !slices.Contains(u.lengths, text) {
		u.lengths = append(u.lengths, text)
		if !marker {
			u.measure(d)
		}
	}
}

// isMarker reports whether d is a negative duration of a few nanoseconds. It is
// likely one like -1 for no limit, which a program only compares with others.
func isMarker(d *ssa.Const) bool {
	return isBetween(d, -999, -1)
}

// measure notes that the program compares times that are d apart.
func (u *clockUse) measure(d *ssa.Const) {
	n, _ := constant.Int64Val(constant.ToInt(d.Value))
	if n = max(n, -n); !slices.Contains(u.nanos, n) {
		u.nanos = append(u.nanos, n)
	}
}

// mentionInt notes that the code has the integer n in it. If the program has
// times as integers, it can be a duration. As a few nanoseconds are more likely
// something else, they do not count.
func (u *clockUse) mentionInt(n *ssa.Const) {
	for _, unit := range u.units {
		d := constant.BinaryOp(constant.ToInt(n.Value), token.MUL, constant.MakeInt64(unit))
		if _, exact := constant.Int64Val(d); exact && !isBetween(ssa.NewConst(d, n.Type()), -999, 999) {
			u.mention(ssa.NewConst(d, n.Type()))
		}
	}
}

// definitions defines what clockOperators need. The clock is at addr.
func (u *clockUse) definitions(addr int) string {
	lengths := slices.Sorted(slices.Values(u.lengths))
	return fmt.Sprintf("\\* The clock, if the model has one, and the durations in the code.\nClock == %d\nLengths == {%s}\n",
		addr, strings.Join(lengths, ", "))
}

// clockCall translates a call of one of the functions that the replacements of
// packages leave to the translator, if it is about the clock.
func (c *compiler) clockCall(r *run, in *ssa.Call, name string) (string, bool) {
	arg := func(i int) string { return c.operand(r, in.Call.Args[i], c.pos(in)) }
	set := func(expr string) string { return c.bind(r, r.top(), in, expr) }
	clock := &c.uses.clock
	switch name {
	case "timed":
		r.top().env[in] = strings.ToUpper(fmt.Sprint(clock.used))
		return "", true
	case "hasDeadlines":
		r.top().env[in] = strings.ToUpper(fmt.Sprint(clock.deadlines))
		return "", true
	case "needDeadlines":
		clock.used, clock.deadlines = true, true
		return "", true
	case "readClock":
		c.onlyInSteps(r, c.pos(in))
		clock.used = true
		return r.setMem(fmt.Sprintf("ReadClock(%s, pick, %s)", r.mem, arg(0))) + set("pick"), true
	case "counts":
		n, _ := constant.Int64Val(in.Call.Args[0].(*ssa.Const).Value)
		if !slices.Contains(clock.units, n) {
			clock.units = append(clock.units, n)
		}
		return "", true
	case "isRunning":
		clock.used = true
		return set(arg(0) + "[1]"), true
	case "offset":
		return set(arg(0) + "[2]"), true
	case "timeAt":
		return set(tuple([]string{arg(0), arg(1)})), true
	case "farthest":
		return set("Farthest(" + arg(0) + ")"), true
	case "mark":
		if r.mode != stepping {
			return "", true
		}
		return r.setMem(fmt.Sprintf("Mark(%s, %s)", r.mem, arg(0))), true
	case "deadline":
		return set(fmt.Sprintf("Deadline(%s, %s)", r.mem, arg(0))), true
	case "elapse":
		return r.setMem(fmt.Sprintf("Elapse(%s, %s)", r.mem, arg(0))), true
	case "nextTick":
		return set(fmt.Sprintf("NextTick(%s, %s, %s)", r.mem, arg(0), arg(1))), true
	}
	return "", false
}

// learn notes d, a duration that is multiplied, divided or shifted: the program can
// compare the time that something took with it. That is not so if a product only
// scales a duration, or if a quotient counts how often one is in another.
func (c *compiler) learn(r *run, in *ssa.BinOp, d string) string {
	if !c.uses.clock.used || r.mode != stepping || !slices.Contains([]token.Token{token.MUL, token.QUO, token.SHL, token.SHR}, in.Op) || !isDuration(in.Type()) {
		return ""
	}
	for _, v := range []ssa.Value{in.X, in.Y} {
		k, ok := v.(*ssa.Const)
		if !ok {
			continue
		}
		short := constant.Compare(k.Value, token.LSS, constant.MakeInt64(int64(time.Microsecond)))
		if in.Op == token.MUL && short || in.Op == token.SHL && v == in.Y || in.Op == token.QUO && !short && v == in.Y {
			return ""
		}
	}
	return r.setMem(fmt.Sprintf("IF Longer(%s, <<0, 0>>) THEN [%s EXCEPT ![Clock].lengths = @ \\cup {%s}] ELSE %s", d, r.mem, d, r.mem))
}

// readingFor returns the function to run for a call that reads the clock, if
// there is one that leads to fewer states.
//
// One is for when the program is done with the result before anything else can
// happen. Then it does not matter whether the next moment is the same, so that a
// loop that waits for a deadline comes back to an earlier state.
//
// The other is for when the program only measures from the result. Then it is
// enough that later moments are as far from it as the program can tell.
func (c *compiler) readingFor(in *ssa.Call) *ssa.Function {
	fn, _ := c.pkg.callee(&in.Call)
	switch {
	case fn == nil || !isShim(fn) || !slices.Contains([]string{"Now", "Since", "Until"}, fn.Name()):
		return nil
	case soon(in, in):
		return fn.Pkg.Func("brief" + fn.Name())
	case fn.Name() == "Now" && onlyStart(in):
		return fn.Pkg.Func("startNow")
	}
	return nil
}

// onlyStart reports whether the time v is only used to measure from it.
func onlyStart(v ssa.Value) bool {
	for _, use := range *v.Referrers() {
		if _, ok := use.(*ssa.DebugRef); ok {
			continue
		}
		call, ok := use.(*ssa.Call)
		if !ok || call.Call.StaticCallee() == nil {
			return false
		}
		args := call.Call.Args
		switch {
		case call.Call.StaticCallee().String() == "time.Since":
		case timeMethod(call) == "Sub" && args[1] == v && args[0] != v:
		case timeMethod(call) == "Add":
			if k, ok := args[1].(*ssa.Const); !ok || constant.Sign(k.Value) < 0 {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// soon reports whether v is only used in the block of from, by comparing it and
// before anything happens that could make another time to compare it with.
func soon(v ssa.Value, from *ssa.Call) bool {
	for _, use := range *v.Referrers() {
		if _, ok := use.(*ssa.DebugRef); ok {
			continue
		}
		if use.Block() != from.Block() || !quiet(from, use) {
			return false
		}
		switch use := use.(type) {
		case *ssa.BinOp:
			if isDuration(use.Type()) && !soon(use, from) {
				return false
			}
		case *ssa.Call:
			switch timeMethod(use) {
			case "After", "Before", "Compare", "Equal", "IsZero":
			case "Add", "Sub":
				if !soon(use, from) {
					return false
				}
			default:
				return false
			}
		default:
			return false
		}
	}
	return true
}

// quiet reports whether nothing between from and to, in the same block, can
// read the clock or get a time that another goroutine read from it.
func quiet(from *ssa.Call, to ssa.Instruction) bool {
	instrs := from.Block().Instrs
	for _, in := range instrs[slices.Index(instrs, ssa.Instruction(from))+1:] {
		if in == to {
			return true
		}
		switch in := in.(type) {
		case *ssa.UnOp:
			if in.Op == token.ARROW || hasTime(in.Type()) {
				return false
			}
		case *ssa.Call:
			if timeMethod(in) == "" {
				return false
			}
		case *ssa.DebugRef, *ssa.BinOp, *ssa.FieldAddr, *ssa.Field, *ssa.IndexAddr, *ssa.Convert, *ssa.ChangeType:
		default:
			return false
		}
	}
	return false // it comes before, in a loop
}

// timeMethod returns the name of the method of time.Time that in calls, if it
// calls one.
func timeMethod(in *ssa.Call) string {
	if fn := in.Call.StaticCallee(); fn != nil && fn.Signature.Recv() != nil && isMoment(fn.Signature.Recv().Type()) {
		return fn.Name()
	}
	return ""
}

// formatTime shows a value of type time.Time.
func formatTime(cell any) string {
	v := cell.([]any)
	d, from := formatDuration(v[1]), "start"
	if v[0] != true {
		from = "never"
	}
	if d == "0s" {
		return from
	}
	return from + "+" + d
}

func formatDuration(cell any) string {
	d := cell.([]any)
	return time.Duration(d[0].(float64)*second + d[1].(float64)).String()
}
