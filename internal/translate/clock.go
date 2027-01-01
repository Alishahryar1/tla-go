package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"slices"
	"strconv"
	"strings"
	"time"

	"golang.org/x/tools/go/ssa"
)

// A time.Time is <<era, d>>. In era 0, it is the moment d after the program started. An era
// is 126 years, so that the zero time is the middle of one, and a duration is enough for the
// rest: d is less than half an era, or as much if it is negative.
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
//	read     whether it has read the clock, if other durations would come too late
//	kinds    which cells of memory have times in them, see ageOperators
const clockOperators = `NewClock ==
  [now |-> <<0, 0>>, seen |-> FALSE, marks |-> Dates, lengths |-> {}, read |-> FALSE,
   kinds |-> KnownKinds]
\* The longest durations stand for all that are longer. Calculating with them fails.
Farthest(forward) == IF forward THEN ` + longestDuration + ` ELSE ` + leastDuration + `
SetClock(m, to, seen) ==
  [m EXCEPT ![1][Clock] = [@ EXCEPT !.now = to, !.seen = seen, !.marks = {d \in @ : ~Longer(to, d)}]]
ReadClock(m, to, lasting) == SetClock(m, to, lasting \/ (m[1][Clock].seen /\ to = m[1][Clock].now))
\* When something that starts now and takes d ends.
Deadline(m, d) ==
  LET now == m[1][Clock].now IN
  IF d[1] >= 2147483646 - now[1] THEN Farthest(TRUE) ELSE AddDuration(now, d)
\* The next multiple of a unit: a day, or a part of one. The program starts 80000 seconds after
\* midnight.
NextTurn(now, unit) ==
  IF unit[1] > 0 THEN <<now[1] - ((now[1] + 80000) % unit[1]) + unit[1], 0>>
  ELSE AddDuration(<<now[1], 0>>, <<0, (now[2] \div unit[2]) * unit[2] + unit[2]>>)
\* The next moments at which the program may find the hour or the date that it looks for.
FromCalendar(now) ==
  IF CalendarCycle = 0 THEN {d \in Calendar : Longer(d, now)}
  ELSE {<<now[1] - ((now[1] + CalendarStart - at) % CalendarCycle) + CalendarCycle, 0>> : at \in Calendar}
Moments(m, lengths) ==
  LET clock == m[1][Clock]
      next(d) == AddDuration(d, <<0, 1>>)
      later == {d \in clock.marks : Longer(d, clock.now)} \cup
               ({Deadline(m, d) : d \in lengths} \ {Farthest(TRUE)})
  IN {clock.now} \cup later \cup {next(d) : d \in later} \cup
     {NextTurn(clock.now, unit) : unit \in TimeUnits} \cup FromCalendar(clock.now) \cup
     (IF clock.seen \/ clock.now \in clock.marks THEN {next(clock.now)} ELSE {})
Elapse(m, to) ==
  IF Longer(to, m[1][Clock].now) /\ to # Farthest(TRUE) THEN SetClock(m, to, FALSE) ELSE m
\* The first tick after now of a ticker that was due at that time.
NextTick(m, due, every) ==
  LET late == RemDuration(AddDuration(m[1][Clock].now, NegDuration(due)), every)
  IN Deadline(m, AddDuration(every, NegDuration(late)))
\* Half an era in seconds, and an era in parts of 1600 seconds, of which a day has 54.
HalfEra == 1994862400
EraParts == 2493578
\* The time d after the middle of an era, or before it.
Moment(era, d) ==
  IF d[1] >= HalfEra THEN <<era + 1, <<d[1] - HalfEra - HalfEra, d[2]>>>>
  ELSE IF d[1] < -HalfEra THEN <<era - 1, <<d[1] + HalfEra + HalfEra, d[2]>>>>
  ELSE <<era, d>>
\* The moment d after t. The sum of the two durations can be out of range, unless it is
\* counted from the end of the era.
Later(t, d) ==
  LET sign == IF d[1] < 0 THEN -1 ELSE 1
      sum == AddDuration(AddDuration(t[2], <<-sign * HalfEra, 0>>), d)
  IN IF (t[2][1] < 0) # (d[1] < 0) THEN Moment(t[1], AddDuration(t[2], d))
     ELSE IF (sum[1] < 0) = (d[1] < 0) THEN <<t[1] + sign, AddDuration(sum, <<-sign * HalfEra, 0>>)>>
     ELSE <<t[1], AddDuration(sum, <<sign * HalfEra, 0>>)>>
\* How long u is before t. Go has no durations of more than 292 years.
Gap(t, u) ==
  LET eras == t[1] - u[1] IN
  IF eras \notin -3..3 THEN Farthest(eras > 0)
  ELSE IF eras \notin -1..1 THEN Assert(FALSE, "` + RangeError + `")
  ELSE AddDuration(AddDuration(t[2], <<eras * HalfEra, 0>>), NegDuration(AddDuration(u[2], <<-eras * HalfEra, 0>>)))
\* How long t is after a multiple of d since the zero time, which is in the middle of era -16.
PastMultiple(t, d) ==
  IF d[1] = 0 THEN <<0, t[2][2] % d[2]>>
  ELSE LET n == d[1]
           parts == ((t[1] + 16) % n) * ((1600 * (EraParts % n)) % n)
       IN <<((parts % n) + (t[2][1] % n)) % n, t[2][2]>>
Floored(t, d) == Later(t, NegDuration(PastMultiple(t, d)))
Rounded(t, d) ==
  LET rest == PastMultiple(t, d)
  IN IF Longer(d, AddDuration(rest, rest)) THEN Floored(t, d) ELSE Later(Floored(t, d), d)
\* The days until 1970 end with March, in years that start with it, so leap days come last.
DateOf(year, month, day, hour, min, sec, nsec) ==
  LET secs == sec + nsec \div 1000000000
      mins == min + secs \div 60
      hours == hour + mins \div 60
      months == (month - 1) % 12
      years == year + (month - 1) \div 12 - (IF months < 2 THEN 1 ELSE 0)
      days == years * 365 + years \div 4 - years \div 100 + years \div 400
              + (153 * ((months + 10) % 12) + 2) \div 5 + day + hours \div 24 - 719469
      rest == (hours % 24) * 3600 + (mins % 60) * 60 + (secs % 60)
      parts == (days - 19675) * 54 + rest \div 1600 - 50 + EraParts \div 2
      era == parts \div EraParts
  IN Moment(era, <<(parts - era * EraParts - EraParts \div 2) * 1600 + (rest % 1600), nsec % 1000000000>>)
Mark(m, d) ==
  IF Longer(m[1][Clock].now, d) THEN m ELSE [m EXCEPT ![1][Clock].marks = @ \cup {d}]
` + measureOperators

// zeroTime is the zero value of a time.Time.
const (
	zeroTime = "<<(-16), <<0, 0>>>>"
	zeroEra  = -16
)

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
	dates   []string // the moments in the code that the clock can get to
	kinds   []string // see ageOperators
	ticks   bool     // whether the program looks at a time that it received
	mixed   bool     // whether the program does what the ages of times cannot tell

	fromInts bool // whether the program makes times from integers
	exact    bool // whether it can tell how far apart two times are, however far

	deadlines bool // whether contexts keep their deadlines
	files     bool // whether files have the time when they were changed
	boxed     bool // whether interfaces can hold times
	phase     bool // whether the program looks at the nanoseconds of times

	calendar calendar // the parts of dates that the program looks for
	cycle    int64    // the nanoseconds of a day or week, if it can tell where in one a time is
	turns    []string // the units of time in the texts and parts of dates that it looks at

	limits []Limit // that came too late before
	late   bool    // whether others may
}

func (u *clockUse) size() int {
	if !u.used {
		return 0
	}

	num := 1 + len(u.lengths) + len(u.nanos) + len(u.units) + len(u.kinds) + len(u.dates) +
		len(u.turns) + u.calendar.size() + int(u.cycle/int64(day))

	for _, is := range []bool{u.mixed, u.ticks, u.fromInts, u.exact, u.deadlines, u.files, u.boxed, u.phase, u.late} {
		if is {
			num++
		}
	}

	return num
}

// has reports whether there is a clock and, depending on the question, something else that needs one.
func (u *clockUse) has(question string) bool {
	switch question {
	case "hasDeadlines":
		return u.deadlines
	case "keepsTimes":
		return u.files
	default:
		return u.used
	}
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
	set := func(items []string) string { return strings.Join(slices.Sorted(slices.Values(items)), ", ") }

	return fmt.Sprintf("\\* The clock, if the model has one, and the durations in the code.\n"+
		"Clock == %d\nLengths == {%s}\nDates == {%s}\nTimeUnits == {%s}\n", addr, set(u.lengths),
		set(u.dates), set(u.turns)) + u.calendar.definitions()
}

// Names of functions without a body in the replacement of package time.
const (
	dateCall    = "date"
	eraCall     = "era"
	secondsCall = "seconds"
)

// clockCall translates a call of one of the functions that the replacements of
// packages leave to the translator, if it is about the clock or
// random numbers.
func (c *compiler) clockCall(cur *run, call *ssa.Call, name string) (string, bool) {
	arg := func(i int) string { return c.operand(cur, call.Call.Args[i], c.pos(call)) }

	switch name {
	case "timed", "hasDeadlines", "keepsTimes":
		cur.top().env[call] = boolean(c.uses.clock.has(name))

		return "", true
	case seesDay, seesWeek, seesAll, "needDeadlines", "needTimes", "counts":
		c.uses.clock.use(call, name)

		return "", true
	case "readClock", "nanosecond", secondsCall:
		return c.readTime(cur, call, name, arg(0)), true
	case "mark", "elapse", "limit":
		return c.changeClock(cur, call, name, arg(0)), true
	case dateCall:
		return c.bind(cur, call, c.date(cur, call)), true
	case eraCall:
		c.uses.clock.used = true
	}

	if val, ok := clockValue(name, cur, arg); ok {
		return c.bind(cur, call, val), true
	}

	return c.randomCall(cur, call, name)
}

// readTime reads the clock, or the nanoseconds of the time arg.
func (c *compiler) readTime(cur *run, call *ssa.Call, name, arg string) string {
	c.uses.clock.used = true

	switch name {
	case secondsCall:
		return c.bind(cur, call, c.fromInt(arg+"[2][1]"))
	case "nanosecond":
		c.uses.clock.phase = true

		return c.bind(cur, call, c.fromInt(arg+"[2][2]"))
	}

	c.onlyInSteps(cur, c.pos(call))

	operator := "ReadClock"
	if c.uses.clock.late && call.Parent().Name() != readsForStart {
		operator = "Measure"
	}

	return cur.setMem(fmt.Sprintf("%s(%s, pick, %s)", operator, cur.mem, arg)) + c.bind(cur, call, "pick")
}

const (
	halfEra  = 1_994_862_400 // in seconds
	period   = 2 * halfEra   // an era
	farEras  = 4             // so many eras after another time, all are as late for Go
	partDate = 7             // the numbers of a date
)

// date returns the moment that a date in UTC is. If the program compares it with the clock,
// the ages of times do not tell all about them.
func (c *compiler) date(cur *run, call *ssa.Call) string {
	c.uses.clock.used = true

	args := make([]string, len(call.Call.Args))
	nums := make([]int, 0, partDate)

	for i, arg := range call.Call.Args {
		args[i] = c.count(cur, arg, c.pos(call))

		num, err := strconv.Atoi(strings.Trim(args[i], "()"))
		if err == nil {
			nums = append(nums, num)
		}
	}

	if len(nums) < partDate {
		c.uses.clock.mixed = true

		return "DateOf(" + strings.Join(args, ", ") + ")"
	}

	date := time.Date(nums[0], time.Month(nums[1]), nums[2], nums[3], nums[4], nums[5], nums[6], time.UTC)

	era, rest := inEra(date)
	if era < math.MinInt16 || era > math.MaxInt16 {
		c.unsupportedf(c.pos(call), "a date as far away as year %d", date.Year())
	}

	if era > -farEras && era < farEras {
		c.uses.clock.mixed = true
	}

	return cur.assemble([]string{literalInt(era), rest})
}

// inEra returns the parts of a time.
func inEra(date time.Time) (int64, string) {
	since := date.Unix() - started + halfEra

	era := since / period
	if since < era*period {
		era--
	}

	return era, tuple([]string{literalInt(since - era*period - halfEra), literalInt(int64(date.Nanosecond()))})
}

// comes notes that the clock can get to a moment that is in the code. The program may read
// the clock before it gets there.
func (u *clockUse) comes(moment string) {
	if !slices.Contains(u.dates, moment) {
		u.dates = append(u.dates, moment)
	}
}

func literalInt(num int64) string { return intLiteral(constant.MakeInt64(num)) }

// changeClock marks a deadline, moves the clock to one or, with a duration, notes a limit.
func (c *compiler) changeClock(cur *run, call *ssa.Call, name, moment string) string {
	switch {
	case name == "limit":
		return c.learnt(cur, call, moment, false)
	case name == "elapse":
		// Others notice that, so it has to be a step of its own, see plainOps.
		if cur.mode == stepping && cur.atomic == 0 {
			c.unsupportedf(cur.top().fn.Pos(), "moving the clock (internal error: outside an atomic function)")
		}

		return cur.setMem(fmt.Sprintf("Elapse(%s, %s)", cur.mem, moment))
	case cur.mode == stepping:
		if knownValue.MatchString(moment) {
			c.uses.clock.comes(moment)

			return ""
		}

		return cur.setMem(fmt.Sprintf("Mark(%s, %s)", cur.mem, moment))
	default:
		return ""
	}
}

// use notes what a call that does nothing else says about the program.
func (u *clockUse) use(call *ssa.Call, name string) {
	switch name {
	case "needDeadlines":
		u.used, u.deadlines = true, true

		return
	case "needTimes":
		u.used, u.files = true, true

		return
	case seesDay, seesWeek, seesAll:
		u.sees(name)

		return
	}

	unit, _ := constant.Int64Val(as[ssa.Const](call.Call.Args[0]).Value)
	if !slices.Contains(u.units, unit) {
		u.units = append(u.units, unit)
	}
}

// clockValue returns the result of the function called name, given its arguments, if
// it has no other effect.
func clockValue(name string, cur *run, arg func(int) string) (string, bool) {
	const (
		partEra = iota + 1
		partOffset
	)

	switch name {
	case "clock":
		return cur.mem + "[1][Clock].now", true
	case eraCall:
		return cur.part(arg(0), partEra), true
	case "offset":
		return cur.part(arg(0), partOffset), true
	case "timeAt":
		return cur.assemble([]string{arg(0), arg(1)}), true
	case "moment", "later", "gap", "floored", "rounded":
		operator := strings.ToUpper(name[:1]) + name[1:]

		return fmt.Sprintf("%s(%s, %s)", operator, arg(0), arg(1)), true
	case "farthest":
		return "Farthest(" + arg(0) + ")", true
	case "deadline":
		return fmt.Sprintf("Deadline(%s, %s)", cur.mem, arg(0)), true
	case "nextTick":
		return fmt.Sprintf("NextTick(%s, %s, %s)", cur.mem, arg(0), arg(1)), true
	default:
		return "", false
	}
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

// readsForStart is the name of the one that does so for a time to measure from.
const readsForStart = "atomicReadClockForStart"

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
	if function != nil && isShim(function) {
		return variantOf(function, call)
	}

	return nil
}

// variantOf returns the function of the replacement that takes the place of function in call, or
// nil.
func variantOf(function *ssa.Function, call *ssa.Call) *ssa.Function {
	name, method := function.Name(), partial(function)

	switch {
	case method != "":
		return function.Pkg.Func(cycleOf(call) + method) // or nil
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
	methodAdd    = "Add"
	methodSub    = "Sub"
	methodFormat = "Format"
	methodRound  = "Round"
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
