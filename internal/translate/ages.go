package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
	"time"

	"golang.org/x/tools/go/ssa"
)

// A program that runs on has a new time on its clock each time around a loop, so
// it would never come back to an earlier state. But two states are the same for
// the program if all times in them are as far from now, and even that need not be
// exact: this is how checkers of timed automata make states finite. View, which
// decides whether two states are the same, has the age of each time instead:
//
//   - in full steps of a grid that divides all durations that the program uses,
//   - and for what is left, only its rank among those of the other times, as the
//     program cannot tell more by comparing times and adding durations.
//
// If the program looks at the nanoseconds of a time, those are not left out either. If it looks at
// the hour or the day of the week, the start of the day or week of each time counts as well.
//
// A gap in between times that is longer than all those durations together counts
// as just longer, unless the program adds to old times or a ticker is as late as
// that. The states themselves keep the real times.
//
// This needs to know where the times are. The clock has the kinds of the cells of
// memory, FrameKinds those of the local values. A kind is a number in KindTable, and
// 0 is that of values without times. With times as integers, any integer near the
// start of the program in one of the units counts as a time. If a program does more
// with such integers than add, subtract and compare, ages are not used. Nor are they
// if it does more with the time between two moments than compare it with a duration:
// see checkMixing.

const ageOperators = `
\* A grid is <<n, 0>> for n seconds, or <<0, n>> for n nanoseconds that divide a second.
RECURSIVE Gcd(_, _)
Gcd(x, y) == IF y = 0 THEN x ELSE Gcd(y, x % y)
RECURSIVE GridWith(_, _)
GridWith(grid, lengths) ==
  IF lengths = {} THEN grid
  ELSE LET d == CHOOSE d \in lengths : TRUE
           part == Gcd(IF grid[1] > 0 THEN 1000000000 ELSE grid[2], d[2])
       IN GridWith(IF grid[1] > 0 /\ d[2] = 0 THEN <<Gcd(grid[1], d[1]), 0>> ELSE <<0, part>>, lengths \ {d})
RECURSIVE Seconds(_)
Seconds(lengths) ==
  IF lengths = {} THEN 0
  ELSE LET d == CHOOSE d \in lengths : TRUE IN d[1] + 1 + Seconds(lengths \ {d})
\* How many steps there are in a number of seconds.
Steps(secs, grid) == IF grid[1] > 0 THEN secs \div grid[1] ELSE secs * (1000000000 \div grid[2])
\* The most seconds of which the steps can be counted.
MostSeconds(grid) == IF grid[1] > 0 THEN 1000000000 ELSE 1000000000 \div (1000000000 \div grid[2])
\* A time so far away that all others are nothing against it.
IsRemote(d) == d[1] \notin -1000000000..1000000000

\* The times in a value of a kind.
RECURSIVE TimesIn(_, _)
TimesIn(kind, v) ==
  IF kind = 0 THEN {}
  ELSE LET k == KindTable[kind] IN
    CASE k[1] = "time" -> IF v[1] = 0 THEN {v[2]} ELSE {}
      [] k[1] = "due" -> {v}
      [] k[1] = "pool" -> UNION {TimesIn(k[2], e[1]) : e \in v}
      [] k[1] = "integer" -> Stamped(v)
      [] k[1] = "any" -> IF v[1] = 0 THEN {} ELSE TimesIn(AnyKinds[v[1]], v[2])
      [] k[1] = "map" -> (UNION {TimesIn(k[2], e[1]) \cup TimesIn(k[3], e[2]) : e \in v.entries})
                         \cup (UNION {UNION {TimesIn(k[2], x) : x \in l[2] \cup l[3]} : l \in v.loops})
                         \cup (UNION {UNION {TimesIn(k[2], e[1]) \cup TimesIn(k[3], e[2]) : e \in l[4]} :
                                      l \in {l \in v.loops : Len(l) = 4}})
      [] k[1] = "chan" -> UNION {TimesIn(k[2], v.buf[i]) : i \in DOMAIN v.buf}
      [] k[1] = "calls" -> UNION {TimesIn(CallKinds[v[i][1]], v[i]) : i \in DOMAIN v}
      [] OTHER -> UNION {TimesIn(k[i + 1], v[i]) : i \in DOMAIN v}
\* The value with the age of each time in it.
AgeOf(d, ages) == IF IsRemote(d) THEN <<d[1], -1>> ELSE ages[d]
RECURSIVE Aged(_, _, _)
Aged(kind, v, ages) ==
  IF kind = 0 THEN v
  ELSE LET k == KindTable[kind] IN
    CASE k[1] = "time" -> <<v[1], IF v[1] = 0 THEN AgeOf(v[2], ages) ELSE v[2]>>
      [] k[1] = "due" -> AgeOf(v, ages)
      [] k[1] = "pool" -> {<<Aged(k[2], e[1], ages), e[2]>> : e \in v}
      [] k[1] = "integer" -> IF Stamped(v) = {} THEN <<v, <<0, -1>>>>
                             ELSE <<NoInteger, AgeOf(CHOOSE d \in Stamped(v) : TRUE, ages)>>
      [] k[1] = "any" -> IF v[1] = 0 THEN v ELSE <<v[1], Aged(AnyKinds[v[1]], v[2], ages)>>
      [] k[1] = "map" ->
           LET keys(s) == {Aged(k[2], x, ages) : x \in s}
               all(s) == {<<Aged(k[2], e[1], ages), Aged(k[3], e[2], ages)>> : e \in s}
           IN [entries |-> all(v.entries),
               loops |-> {IF Len(l) = 4 THEN <<l[1], keys(l[2]), keys(l[3]), all(l[4])>>
                          ELSE <<l[1], keys(l[2]), keys(l[3])>> : l \in v.loops}]
      [] k[1] = "chan" -> [v EXCEPT !.buf = [i \in DOMAIN @ |-> Aged(k[2], @[i], ages)]]
      [] k[1] = "calls" -> [i \in DOMAIN v |-> Aged(CallKinds[v[i][1]], v[i], ages)]
      [] OTHER -> [i \in DOMAIN v |-> Aged(k[i + 1], v[i], ages)]

\* How far a number of steps is from now, given all those numbers, if no gap is
\* longer than limit.
RECURSIVE Nearer(_, _, _)
Nearer(n, all, limit) ==
  IF n <= 0 THEN n
  ELSE LET less == {x \in all : x < n}
           next == CHOOSE x \in less : \A y \in less : y <= x
       IN Nearer(next, all, limit) + (IF n - next > limit THEN limit ELSE n - next)
Ages(times, now, grid, limit) ==
  LET split == TLCEval([d \in times |->
        LET borrow == IF now[2] < d[2] THEN 1 ELSE 0
            secs == now[1] - d[1] - borrow
            nanos == now[2] - d[2] + borrow * 1000000000
        IN IF grid[1] > 0 THEN <<secs \div grid[1], <<secs % grid[1], nanos>>>>
           ELSE <<Steps(secs, grid) + nanos \div grid[2], <<0, nanos % grid[2]>>>>])
      rests == TLCEval({split[d][2] : d \in times} \ {<<0, 0>>})
      steps == TLCEval({split[d][1] : d \in times} \cup {0})
  IN TLCEval([d \in times |->
       <<Nearer(split[d][1], steps, limit),
         IF Phase THEN d[2] ELSE Cardinality({r \in rests : ~Longer(r, split[d][2])})>>])

\* The start of the day that d is in, or of the week.
CycleStart(d) == <<d[1] - ((d[1] + Before) % Cycle), 0>>

FrameTimes(f) ==
  IF f.pc \notin DOMAIN FrameKinds THEN {}
  ELSE LET kinds == FrameKinds[f.pc] IN UNION {TimesIn(kinds[x], f[x]) : x \in DOMAIN kinds}
AgedFrame(f, ages) ==
  IF f.pc \notin DOMAIN FrameKinds THEN f
  ELSE LET kinds == FrameKinds[f.pc]
       IN [x \in DOMAIN kinds |-> Aged(kinds[x], f[x], ages)] @@ f
AgedView ==
  LET clock == mem[1][Clock]
      times == (UNION {TimesIn(clock.kinds[i], At(mem, i)) : i \in DOMAIN clock.kinds})
               \cup (UNION {UNION {FrameTimes(stacks[g][i]) : i \in DOMAIN stacks[g]} : g \in DOMAIN stacks})
               \cup clock.marks \cup UnitStart(clock.now) \cup (IF Cycle = 0 THEN {} ELSE {clock.now})
      near == TLCEval({d \in times : ~IsRemote(d)})
      grid == GridWith(Grid, clock.lengths)
      reach == Reach + Seconds(clock.lengths)
      \* A ticker keeps its rhythm, however late it is. Its state is a few cells before.
      isLate(i) == LET k == KindTable[clock.kinds[i]]
                   IN k[1] = "due" /\ At(mem, i - k[2]) = Periodic /\ clock.now[1] - At(mem, i)[1] >= reach
      exact == Exact \/ \E i \in DOMAIN clock.kinds : isLate(i)
      limit == IF exact THEN 1000000000 ELSE Steps(reach, grid) + 1
      ages == IF Cycle = 0 THEN Ages(near, clock.now, grid, limit)
              ELSE LET all == Ages(near \cup {CycleStart(d) : d \in near}, clock.now, grid, limit)
                   IN TLCEval([d \in near |-> <<all[d], all[CycleStart(d)]>>])
      aged == [seen |-> clock.seen, marks |-> {AgeOf(d, ages) : d \in clock.marks}, lengths |-> clock.lengths,
               read |-> clock.read, kinds |-> clock.kinds, start |-> {AgeOf(d, ages) : d \in UnitStart(clock.now)},
               phase |-> IF Phase THEN clock.now[2] ELSE 0, place |-> IF Cycle = 0 THEN 0 ELSE ages[clock.now]]
      agedCell(i) == IF i = Clock THEN aged ELSE Aged(clock.kinds[i], At(mem, i), ages)
      timed == {Clock} \cup DOMAIN clock.kinds
      \* The cells of a part from first to last, with ages in those of cells. Few have times, and
      \* there can be large tables between them, which TLC copies much faster as a whole.
      RECURSIVE agedCells(_, _, _, _)
      agedCells(p, first, last, cells) ==
        IF cells = {} THEN SubSeq(mem[p], first, last)
        ELSE IF first = last THEN <<agedCell(Address(p, first))>>
        ELSE LET half == (first + last) \div 2
             IN agedCells(p, first, half, {c \in cells : c <= half})
                \o agedCells(p, half + 1, last, {c \in cells : c > half})
      \* Whether all this can be calculated, and a step is much longer than the 1ns
      \* that the clock moves to get past a deadline.
      canAge == /\ grid[1] > 0 \/ grid[2] >= 1000
                /\ \A d \in clock.lengths : d[1] < 10000000
                /\ reach < MostSeconds(grid)
                /\ \A d \in near : clock.now[1] - d[1] \in -MostSeconds(grid)..MostSeconds(grid)
  IN IF ~canAge THEN <<stacks, mem, touched, rounds>>
     ELSE <<[g \in DOMAIN stacks |-> [i \in DOMAIN stacks[g] |-> AgedFrame(stacks[g][i], ages)]],
            [p \in DOMAIN mem |-> agedCells(p, 1, Len(mem[p]), {Cell(i) : i \in {i \in timed : Part(i) = p}})],
            touched, rounds>>

`

// trackOperators note the kinds of n values of the given size that are at addr. In
// kinds are the offset and the kind of each of their cells that can have times.
const trackOperators = `Track(m, addr, kinds, size, n) ==
  LET cells == {addr + i * size + k[1] : i \in 0..(n - 1), k \in kinds}
      kindOf(cell) == (CHOOSE k \in kinds : k[1] = (cell - addr) % size)[2]
  IN [m EXCEPT ![1][Clock].kinds = [cell \in cells |-> kindOf(cell)] @@ @]
`

const (
	periodic = 2             // the state of a ticker, see shim/time.go.txt
	started  = 1_700_000_000 // when programs start, in seconds since 1970
	lifetime = 100_000_000   // how many seconds from there a time in an integer can be
)

// ages reports whether the times in states count by their age. They do not if the
// program has fixed moments. It can only get those from integers, and one that it
// compares with a Unix time makes the reach too long.
func (u *clockUse) ages() bool {
	return u.used && !u.mixed && (!u.fromInts || len(u.units) > 0) && u.reach() < lifetime &&
		u.grid() >= int64(time.Microsecond)
}

// reach returns the sum of the durations in the code, in seconds and rounded up.
func (u *clockUse) reach() int64 {
	var sum int64
	for _, nanos := range u.nanos {
		sum += nanos/second + 1
	}

	return sum
}

// kind returns the number of the kind with these parts.
func (u *clockUse) kind(name string, parts ...int) int {
	items := append(make([]string, 0, 1+len(parts)), strconv.Quote(name))
	for _, part := range parts {
		items = append(items, strconv.Itoa(part))
	}

	text := tuple(items)

	index := slices.Index(u.kinds, text)
	if index < 0 {
		u.kinds = append(u.kinds, text)

		return len(u.kinds)
	}

	return index + 1
}

// all returns the kind of a sequence whose elements have the given kinds.
func (u *clockUse) all(kinds []int) int {
	if !anyKind(kinds) {
		return 0
	}

	return u.kind("all", kinds...)
}

func anyKind(kinds []int) bool {
	return slices.ContainsFunc(kinds, func(kind int) bool { return kind != 0 })
}

// cellKinds returns the kinds of the cells of a value of type typ.
func (u *clockUse) cellKinds(typ types.Type) []int {
	if structure, ok := structOf(typ); ok {
		return u.fieldKinds(structure)
	}

	if array, ok := arrayOf(typ); ok {
		return slices.Repeat(u.cellKinds(array.Elem()), int(array.Len()))
	}

	if inner := atomicElem(typ); inner != nil {
		return u.cellKinds(inner)
	}

	return []int{u.cellKind(typ)}
}

func (u *clockUse) fieldKinds(structure *types.Struct) []int {
	var kinds []int

	state := 0 // the offset of the state of a timer

	for field := range structure.Fields() {
		if field.Pkg() != nil && field.Pkg().Path() == shimPath+pathTime {
			if field.Name() == "state" {
				state = len(kinds)
			}

			if field.Name() == "due" {
				kinds = append(kinds, u.kind("due", len(kinds)-state))

				continue
			}
		}

		kinds = append(kinds, u.cellKinds(field.Type())...)
	}

	return kinds
}

// cellKind does it for a type that takes one cell.
func (u *clockUse) cellKind(typ types.Type) int {
	switch {
	case isMoment(typ):
		return u.kind("time")
	case len(u.units) == 0 && !u.boxed: // nothing else can have times in it
		return 0
	case isPoolItems(typ):
		return u.kind("pool", u.kind("any"))
	case isSyncMap(typ):
		return u.kind("map", u.kind("any"), u.kind("any"))
	case types.IsInterface(typ):
		return u.kind("any")
	case u.canStamp(typ):
		return u.kind("integer")
	default:
		return 0
	}
}

// canStamp reports whether values of type typ can be integers that stand for times.
func (u *clockUse) canStamp(typ types.Type) bool {
	return len(u.units) > 0 && isInt(typ) && isWide(typ)
}

// valueKind returns the kind of a value of type typ in a local variable.
func (u *clockUse) valueKind(typ types.Type) int {
	if tuple, ok := typ.(*types.Tuple); ok {
		kinds := make([]int, tuple.Len())
		for i := range kinds {
			kinds[i] = u.valueKind(tuple.At(i).Type())
		}

		return u.all(kinds)
	}

	kinds := u.cellKinds(typ)
	if aggregate(typ) {
		return u.all(kinds)
	}

	return kinds[0]
}

// localKind returns the kind of the local value val.
func (c *compiler) localKind(val ssa.Value) int {
	use := &c.uses.clock

	switch node := val.(type) {
	case *ssa.Range:
		return 0
	case *ssa.Next: // which has no key and value at the end of the loop
		if use.valueKind(node.Type()) != 0 {
			use.mixed = true
		}

		return 0
	case *ssa.Call:
		function := node.Call.StaticCallee()
		if function != nil && isShim(function) && (function.Name() == "deadline" || function.Name() == "nextTick") {
			return use.kind("due", 0)
		}
	}

	return use.valueKind(val.Type())
}

// track notes the kinds of count values of type typ that the code just put at addr.
func (c *compiler) track(cur *run, addr string, typ types.Type, count string) string {
	return c.trackKinds(cur, addr, c.uses.clock.cellKinds(typ), count)
}

// tracks reports whether memory notes where cells of these kinds are.
func (c *compiler) tracks(cur *run, kinds []int) bool {
	return c.uses.clock.ages() && cur.mode == stepping && anyKind(kinds)
}

func (c *compiler) trackKinds(cur *run, addr string, kinds []int, count string) string {
	if !c.tracks(cur, kinds) {
		return ""
	}

	return cur.setMem(fmt.Sprintf("Track(%s, %s, %s, %s)", cur.mem, addr, layout(kinds), count))
}

// layout returns the kinds of the cells of a value and its size, as Track wants them.
func layout(kinds []int) string {
	var out []string

	for i, kind := range kinds {
		if kind != 0 {
			out = append(out, fmt.Sprintf("<<%d, %d>>", i, kind))
		}
	}

	return fmt.Sprintf("{%s}, %d", strings.Join(out, ", "), len(kinds))
}

func numbers(kinds []int) string { return "<<" + joinNumbers(kinds) + ">>" }

// mixes notes that the program does more with val than one can with a time, if it
// can be an integer that stands for one.
func (c *compiler) mixes(val ssa.Value) {
	if _, ok := val.(*ssa.Const); ok || len(c.uses.clock.units) == 0 || isDuration(val.Type()) || !isWide(val.Type()) {
		return
	}

	if instr, ok := val.(ssa.Instruction); ok && isShim(instr.Parent()) {
		return
	}

	if param, ok := val.(*ssa.Parameter); ok && isShim(param.Parent()) {
		return
	}

	c.uses.clock.mixed = true
}

// checkMixing calls mixes if the result of instr can depend on a time in another way
// than by its distance from others.
func (c *compiler) checkMixing(instr ssa.Instruction) {
	c.checkGaps(instr)

	switch instr := instr.(type) {
	case *ssa.Call:
		c.checkCall(instr)
		c.checkDate(instr)
		c.checkLayout(instr)
		c.checkRounding(instr)
		c.checkLocation(instr)
		c.checkRandom(instr)
	case *ssa.BinOp:
		c.checkOperator(instr)
	case *ssa.UnOp:
		if (instr.Op == token.SUB || instr.Op == token.XOR) && isNumber(instr.Type()) {
			c.mixes(instr.X)
		}
	case *ssa.Convert:
		c.checkConversion(instr.X, instr.Type())
	case *ssa.ChangeType:
		c.checkConversion(instr.X, instr.Type())
	case *ssa.MakeClosure:
		c.checkCaptured(instr)
	}
}

// checkOperator does it for an operator with two operands.
func (c *compiler) checkOperator(instr *ssa.BinOp) {
	if instr.Op == token.ADD || instr.Op == token.SUB {
		c.measureMarker(instr.X)
		c.measureMarker(instr.Y)
	} else if !isComparison(instr.Op) && isNumber(instr.X.Type()) {
		c.mixes(instr.X)
		c.mixes(instr.Y)
	}
}

// checkCaptured does it for a function literal that may capture a time.
func (c *compiler) checkCaptured(instr *ssa.MakeClosure) {
	for _, val := range instr.Bindings {
		if c.uses.clock.used && c.uses.clock.valueKind(val.Type()) != 0 {
			c.uses.clock.mixed = true
		}
	}
}

// checkCall does it for calls of package time.
func (c *compiler) checkCall(call *ssa.Call) {
	if timeMethod(call) == methodAdd {
		c.measureMarker(call.Call.Args[1])
	}

	if c.uses.clock.used && durationToFloat(call) {
		c.uses.clock.mixed = true
	}

	function := call.Call.StaticCallee()

	if function == nil || isShim(call.Parent()) ||
		!slices.Contains([]string{"time.Unix", "time.UnixMilli", "time.UnixMicro"}, function.String()) {
		return
	}

	c.uses.clock.fromInts = true
	if !slices.ContainsFunc(call.Call.Args, func(arg ssa.Value) bool { return !isConst(arg) }) {
		c.uses.clock.mixed = true

		if era, rest := inEra(unixTime(call)); era == 0 {
			c.uses.clock.comes(rest)
		}
	}
}

// unixTime returns the result of a call whose arguments are known.
func unixTime(call *ssa.Call) time.Time {
	nums := make([]int64, len(call.Call.Args))
	for i, arg := range call.Call.Args {
		nums[i], _ = constant.Int64Val(as[ssa.Const](arg).Value)
	}

	switch call.Call.StaticCallee().Name() {
	case "Unix":
		return time.Unix(nums[0], nums[1])
	case "UnixMilli":
		return time.UnixMilli(nums[0])
	default:
		return time.UnixMicro(nums[0])
	}
}

// durationToFloat reports whether call may turn a duration into a float, as its method
// Seconds does.
func durationToFloat(call *ssa.Call) bool {
	args := call.Call.Args

	return call.Call.StaticCallee() != nil && isFloat(call.Type()) && len(args) > 0 && isDuration(args[0].Type())
}

func isConst(val ssa.Value) bool {
	_, ok := val.(*ssa.Const)

	return ok
}

// checkGaps notes if instr lets the program tell how long a gap between two times
// is, even if it is longer than all durations in the code.
func (c *compiler) checkGaps(instr ssa.Instruction) {
	use := &c.uses.clock
	if !use.used || isShim(instr.Parent()) {
		return
	}

	switch instr := instr.(type) {
	case *ssa.Call:
		if isGap(instr) {
			c.checkGap(instr)
		} else if timeMethod(instr) == methodAdd && keepsOld(instr, instr.Call.Args[0]) {
			use.exact = true
		}
	case *ssa.BinOp:
		c.checkDistance(instr)
	case *ssa.Convert:
		use.mixed = use.mixed || makesDuration(instr)
	}
}

// makesDuration reports whether inst converts an integer to a duration, for more than
// a unit to scale.
func makesDuration(inst *ssa.Convert) bool {
	return !isConst(inst.X) && isDuration(inst.Type()) && !isDuration(inst.X.Type()) && !onlyScales(inst)
}

// checkDistance does it for an operator that can work on durations or times.
func (c *compiler) checkDistance(instr *ssa.BinOp) {
	use := &c.uses.clock

	switch typ := instr.Type(); {
	case isDuration(typ) && slices.Contains([]token.Token{token.ADD, token.SUB, token.MUL, token.SHL}, instr.Op):
		use.exact = true
	case isDuration(typ): // the grid may not divide the result
		use.mixed = true
	case len(use.units) > 0 && isNumber(typ) && isWide(typ) && !isCount(instr, nil):
		c.checkSum(instr)
	}
}

// checkSum does it for an operator on integers that can be times.
func (c *compiler) checkSum(instr *ssa.BinOp) {
	if instr.Op != token.ADD && instr.Op != token.SUB {
		return
	}

	known := isConst(instr.X) || isConst(instr.Y)

	switch {
	case instr.Op == token.SUB && !known && !isCount(instr.Y, nil):
		c.checkGap(instr)
	case !known: // what is added can be a count, which may be more than all durations
		c.uses.clock.exact = true
	case keepsOld(instr, instr.X) && !isFresh(instr.Y):
		c.uses.clock.exact = true
	}
}

// keepsOld reports whether the program does more than compare val, a time made from
// one that is not the current time.
func keepsOld(val, from ssa.Value) bool { return !isFresh(from) && !onlyCompared(val) }

// keepsDuration reports whether inst only changes the type of a duration.
func keepsDuration(inst *ssa.ChangeType) bool {
	return isDuration(inst.Type()) && isDuration(inst.X.Type())
}

// madeBy returns the call that val, a duration of any type, is the result of, or nil.
func madeBy(val ssa.Value) *ssa.Call {
	for {
		change, ok := val.(*ssa.ChangeType)
		if !ok || !keepsDuration(change) {
			call, _ := val.(*ssa.Call)

			return call
		}

		val = change.X
	}
}

// isGap reports whether val is the time between two moments.
func isGap(val ssa.Value) bool {
	call := madeBy(val)
	if call == nil {
		return false
	}

	return timeMethod(call) == methodSub || calls(call, "time.Since") || calls(call, "time.Until")
}

// calls reports whether call is of the function with that name.
func calls(call *ssa.Call, name string) bool {
	function := call.Call.StaticCallee()

	return function != nil && function.String() == name
}

// checkGap notes if the program does more with gap, the time between two moments,
// than compare it with a duration or wait as long, at once.
func (c *compiler) checkGap(gap ssa.Value) {
	for _, use := range *gap.Referrers() {
		switch use := use.(type) {
		case *ssa.DebugRef:
			continue
		case *ssa.BinOp:
			if c.comparesGap(use, gap) {
				continue
			}
		case *ssa.Call:
			if sleepsFor(use, gap) {
				c.uses.clock.exact = true

				continue
			}
		case *ssa.ChangeType:
			if keepsDuration(use) {
				c.checkGap(use)

				continue
			}
		}

		c.uses.clock.mixed = true
	}
}

// comparesGap reports whether inst only compares gap with something that is not the
// time between two moments.
func (c *compiler) comparesGap(inst *ssa.BinOp, gap ssa.Value) bool {
	other := inst.X
	if other == gap {
		other = inst.Y
	}

	if _, isInt := other.(*ssa.BinOp); isInt || !isComparison(inst.Op) || isGap(other) {
		return false
	}

	if !isConst(other) && !isDuration(other.Type()) { // it can be a count
		c.uses.clock.exact = true
	}

	return true
}

// sleepsFor reports whether call waits as long as gap, the result of another call,
// at once.
func sleepsFor(call *ssa.Call, gap ssa.Value) bool {
	from := madeBy(gap)

	return from != nil && calls(call, "time.Sleep") && call.Block() == from.Block() && quiet(from, call)
}

// isComparison reports whether oper compares its operands.
func isComparison(oper token.Token) bool {
	return slices.Contains([]token.Token{token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ}, oper)
}

// onlyCompared reports whether the program only compares val, a time.
func onlyCompared(val ssa.Value) bool {
	return !slices.ContainsFunc(*val.Referrers(), func(use ssa.Instruction) bool {
		switch use := use.(type) {
		case *ssa.DebugRef:
			return false
		case *ssa.BinOp:
			return !isComparison(use.Op)
		case *ssa.Call:
			return !comparesTimes(timeMethod(use))
		default:
			return true
		}
	})
}

// onlyScales reports whether the program only multiplies val with constants.
func onlyScales(val ssa.Value) bool {
	return !slices.ContainsFunc(*val.Referrers(), func(use ssa.Instruction) bool {
		inst, ok := use.(*ssa.BinOp)
		if !ok {
			return !isDebug(use)
		}

		return inst.Op != token.MUL || !isConst(inst.X) && !isConst(inst.Y)
	})
}

// isFresh reports whether val is the current time, or was made from it.
func isFresh(val ssa.Value) bool {
	switch node := val.(type) {
	case *ssa.Call:
		return calls(node, "time.Now") ||
			timeMethod(node) != "" && !isDuration(node.Type()) && isFresh(node.Call.Args[0])
	case *ssa.Convert:
		return isFresh(node.X)
	case *ssa.BinOp:
		return (node.Op == token.ADD || node.Op == token.SUB) && isFresh(node.X)
	default:
		return false
	}
}

// isCount reports whether the integer val counts something, so that it is no time.
func isCount(val ssa.Value, seen []ssa.Value) bool {
	if slices.Contains(seen, val) {
		return true
	}

	seen = append(seen, val)

	switch node := val.(type) {
	case *ssa.Const:
		return true
	case *ssa.BinOp:
		return (node.Op == token.ADD || node.Op == token.SUB) && areCounts([]ssa.Value{node.X, node.Y}, seen)
	case *ssa.Phi:
		return areCounts(node.Edges, seen)
	case *ssa.Call:
		if isExtreme(&node.Call) {
			return areCounts(node.Call.Args, seen)
		}

		return isLength(&node.Call)
	default:
		return false
	}
}

func areCounts(vals, seen []ssa.Value) bool {
	return !slices.ContainsFunc(vals, func(val ssa.Value) bool { return !isCount(val, seen) })
}

// isLength reports whether call is one of len or cap.
func isLength(call *ssa.CallCommon) bool {
	builtin, ok := call.Value.(*ssa.Builtin)

	return ok && (builtin.Name() == builtinLen || builtin.Name() == builtinCap)
}

// checkConversion calls mixes for a conversion of val to a type that cannot hold
// all of it.
func (c *compiler) checkConversion(val ssa.Value, typ types.Type) {
	if isFloat(typ) && isNumber(val.Type()) {
		c.uses.clock.mixed = c.uses.clock.mixed || c.uses.clock.used && isDuration(val.Type()) && !isConst(val)
		c.mixes(val)
	}

	sizes := types.SizesFor("gc", "amd64")
	if isNumber(val.Type()) && isNumber(typ) &&
		(isDuration(typ) || sizes.Sizeof(typ) < sizes.Sizeof(val.Type())) {
		c.mixes(val)
	}
}

// measureMarker notes the duration val, which the program adds to something.
func (c *compiler) measureMarker(val ssa.Value) {
	known, ok := val.(*ssa.Const)
	if ok && c.uses.clock.used && isDuration(known.Type()) && isMarker(known) {
		c.uses.clock.measure(known)
	}
}

// ageRules returns the operators for View, once all points are known.
func (c *compiler) ageRules() string {
	use := &c.uses.clock
	if !use.ages() {
		return "View == <<stacks, mem, touched, rounds>>\n\n"
	}

	var frames []string

	for _, point := range c.reached {
		if !point.recorded {
			continue
		}

		if fields := c.fieldKinds(point); len(fields) > 0 {
			frames = append(frames, fmt.Sprintf("%s |-> [%s]", point.pc, strings.Join(fields, ", ")))
		}
	}

	anys := make([]int, len(c.uses.types))
	for i, typ := range c.uses.types {
		if c.uses.isBoxed(i + 1) {
			anys[i] = use.valueKind(typ)
		}
	}

	frameKinds := "[pc \\in {} |-> 0]"
	if len(frames) > 0 {
		frameKinds = "[" + strings.Join(frames, ",\n  ") + "]"
	}

	return fmt.Sprintf("KindTable == %s\nFrameKinds ==\n  %s\nCallKinds == %s\nAnyKinds == %s\n",
		tuple(use.kinds), frameKinds, numbers(c.callKinds), numbers(anys)) +
		fmt.Sprintf("Grid == %s\nReach == %d\nExact == %s\nPhase == %s\nPeriodic == %d\n",
			durationText(use.grid()), use.reach(), boolean(use.exact), boolean(use.phase), periodic) +
		cycleConstants(use.cycle) +
		c.stampOperators() + ageOperators + "View == AgedView\n\n"
}

// fieldKinds returns the fields with times of a frame that stopped at place, with
// their kinds.
func (c *compiler) fieldKinds(place *point) []string {
	var fields []string

	add := func(name string, kind int) {
		if kind != 0 {
			fields = append(fields, fmt.Sprintf("%s |-> %d", name, kind))
		}
	}

	for _, val := range c.liveAt(place) {
		add(c.name(val), c.localKind(val))
	}

	if place.defers && anyKind(c.callKinds) {
		add("defers", c.uses.clock.kind("calls"))
	}

	if call, ok := place.instr.(*ssa.Call); ok && place.kind == resume {
		results := call.Call.Signature().Results()
		if results.Len() == 1 {
			add("ret", c.uses.clock.valueKind(results.At(0).Type()))
		} else {
			add("ret", c.uses.clock.valueKind(results))
		}
	}

	return fields
}

// grid returns the longest duration that divides all those of the program and the
// units of its times as integers, and that is a number of seconds or divides one.
func (u *clockUse) grid() int64 {
	var grid int64
	for _, nanos := range u.nanos {
		grid = divisor(grid, nanos)
	}

	for _, unit := range u.units {
		if unit > 1 {
			grid = divisor(grid, unit)
		}
	}

	if grid == 0 || grid%second != 0 {
		return divisor(grid, second)
	}

	return grid
}

// divisor returns the greatest common divisor.
func divisor(a, b int64) int64 {
	for b != 0 {
		a, b = b, a%b
	}

	return a
}

func durationText(nanos int64) string { return fmt.Sprintf("<<%d, %d>>", nanos/second, nanos%second) }

// stampOperators defines Stamped, which returns the times that an integer can be,
// and UnitStart, when the current one of the longest units began.
func (c *compiler) stampOperators() string {
	units := c.uses.clock.units

	var longest int64
	for _, unit := range units {
		longest = max(longest, unit)
	}

	start := "{}"
	if longest > 1 {
		start = fmt.Sprintf("{<<now[1], now[2] - (now[2] %% %d)>>}", longest)
		if longest == second {
			start = "{<<now[1], 0>>}"
		}
	}

	text := "UnitStart(now) == " + start + "\n"
	if !c.uses.wide {
		return text + fmt.Sprintf("NoInteger == 0\nStamped(x) == IF x > %d /\\ x < %d THEN {<<x - %d, 0>>} ELSE {}\n",
			started-lifetime, started+lifetime, started)
	}

	table := make([]string, len(units))
	for i, unit := range units {
		per := second / unit
		table[i] = tuple([]string{
			wideInt((started - lifetime) * per), wideInt((started + lifetime) * per), wideInt(unit),
		})
	}

	return text + fmt.Sprintf(`NoInteger == Zero
Stamped(x) ==
  {AddDuration(WideDuration(WideMul(x, u[3])), <<-%d, 0>>) :
     u \in {u \in {%s} : WideLess(u[1], x, TRUE) /\ WideLess(x, u[2], TRUE)}}
`, started, strings.Join(table, ", "))
}
