package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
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
    CASE k[1] = "time" -> IF v[1] THEN {v[2]} ELSE {}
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
    CASE k[1] = "time" -> <<v[1], IF v[1] THEN AgeOf(v[2], ages) ELSE v[2]>>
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
       <<Nearer(split[d][1], steps, limit), Cardinality({r \in rests : ~Longer(r, split[d][2])})>>])

FrameTimes(f) ==
  IF f.pc \notin DOMAIN FrameKinds THEN {}
  ELSE LET kinds == FrameKinds[f.pc] IN UNION {TimesIn(kinds[x], f[x]) : x \in DOMAIN kinds}
AgedFrame(f, ages) ==
  IF f.pc \notin DOMAIN FrameKinds THEN f
  ELSE LET kinds == FrameKinds[f.pc]
       IN [x \in DOMAIN kinds |-> Aged(kinds[x], f[x], ages)] @@ f
AgedView ==
  LET clock == mem[Clock]
      times == (UNION {TimesIn(clock.kinds[i], mem[i]) : i \in DOMAIN clock.kinds})
               \cup (UNION {UNION {FrameTimes(stacks[g][i]) : i \in DOMAIN stacks[g]} : g \in DOMAIN stacks})
               \cup clock.marks \cup UnitStart(clock.now)
      near == TLCEval({d \in times : ~IsRemote(d)})
      grid == GridWith(Grid, clock.lengths)
      reach == Reach + Seconds(clock.lengths)
      \* A ticker keeps its rhythm, however late it is. Its state is a few cells before.
      isLate(i) == LET k == KindTable[clock.kinds[i]]
                   IN k[1] = "due" /\ mem[i - k[2]] = Periodic /\ clock.now[1] - mem[i][1] >= reach
      exact == Exact \/ \E i \in DOMAIN clock.kinds : isLate(i)
      ages == Ages(near, clock.now, grid, IF exact THEN 1000000000 ELSE Steps(reach, grid) + 1)
      aged == [seen |-> clock.seen, marks |-> {AgeOf(d, ages) : d \in clock.marks}, lengths |-> clock.lengths,
               kinds |-> clock.kinds, start |-> {AgeOf(d, ages) : d \in UnitStart(clock.now)}]
      \* Whether all this can be calculated, and a step is much longer than the 1ns
      \* that the clock moves to get past a deadline.
      canAge == /\ grid[1] > 0 \/ grid[2] >= 1000
                /\ \A d \in clock.lengths : d[1] < 10000000
                /\ reach < MostSeconds(grid)
                /\ \A d \in near : clock.now[1] - d[1] \in -MostSeconds(grid)..MostSeconds(grid)
  IN IF ~canAge THEN <<stacks, mem>>
     ELSE <<[g \in DOMAIN stacks |-> [i \in DOMAIN stacks[g] |-> AgedFrame(stacks[g][i], ages)]],
            [i \in DOMAIN clock.kinds |-> Aged(clock.kinds[i], mem[i], ages)] @@ (Clock :> aged) @@ mem>>

`

// trackOperators note the kinds of n values of the given size that are at addr. In
// kinds are the offset and the kind of each of their cells that can have times.
const trackOperators = `Track(m, addr, kinds, size, n) ==
  LET cells == {addr + i * size + k[1] : i \in 0..(n - 1), k \in kinds}
      kindOf(cell) == (CHOOSE k \in kinds : k[1] = (cell - addr) % size)[2]
  IN [m EXCEPT ![Clock].kinds = [cell \in cells |-> kindOf(cell)] @@ @]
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
	return u.used && !u.mixed && (!u.fromInts || len(u.units) > 0) && u.reach() < lifetime && u.grid() >= int64(time.Microsecond)
}

// reach returns the sum of the durations in the code, in seconds and rounded up.
func (u *clockUse) reach() (sum int64) {
	for _, d := range u.nanos {
		sum += d/second + 1
	}
	return sum
}

// kind returns the number of the kind with these parts.
func (u *clockUse) kind(name string, parts ...int) int {
	text := fmt.Sprintf("<<%q", name)
	for _, p := range parts {
		text += fmt.Sprintf(", %d", p)
	}
	text += ">>"
	for i, k := range u.kinds {
		if k == text {
			return i + 1
		}
	}
	u.kinds = append(u.kinds, text)
	return len(u.kinds)
}

// all returns the kind of a sequence whose elements have the given kinds.
func (u *clockUse) all(kinds []int) int {
	if !anyKind(kinds) {
		return 0
	}
	return u.kind("all", kinds...)
}

func anyKind(kinds []int) bool {
	for _, k := range kinds {
		if k != 0 {
			return true
		}
	}
	return false
}

// cellKinds returns the kinds of the cells of a value of type t.
func (u *clockUse) cellKinds(t types.Type) []int {
	if st, ok := structOf(t); ok {
		var kinds []int
		state := 0
		for f := range st.Fields() {
			if f.Pkg() != nil && f.Pkg().Path() == shimPath+"time" {
				switch f.Name() {
				case "state":
					state = len(kinds)
				case "due":
					kinds = append(kinds, u.kind("due", len(kinds)-state))
					continue
				}
			}
			kinds = append(kinds, u.cellKinds(f.Type())...)
		}
		return kinds
	}
	if a, ok := arrayOf(t); ok {
		var kinds []int
		elems := u.cellKinds(a.Elem())
		for range a.Len() {
			kinds = append(kinds, elems...)
		}
		return kinds
	}
	if e := atomicElem(t); e != nil {
		return u.cellKinds(e)
	}
	switch {
	case isMoment(t):
		return []int{u.kind("time")}
	case len(u.units) > 0 && isPoolItems(t):
		return []int{u.kind("pool", u.kind("any"))}
	case len(u.units) > 0 && isSyncMap(t):
		return []int{u.kind("map", u.kind("any"), u.kind("any"))}
	case len(u.units) > 0 && types.IsInterface(t):
		return []int{u.kind("any")}
	case len(u.units) > 0 && isNumber(t) && !isDuration(t) && isWide(t):
		return []int{u.kind("integer")}
	}
	return make([]int, size(t))
}

// valueKind returns the kind of a value of type t in a local variable.
func (u *clockUse) valueKind(t types.Type) int {
	if tuple, ok := t.(*types.Tuple); ok {
		var kinds []int
		for v := range tuple.Variables() {
			kinds = append(kinds, u.valueKind(v.Type()))
		}
		return u.all(kinds)
	}
	if _, ok := t.Underlying().(*types.Basic); !ok && !aggregate(t) && size(t) != 1 {
		return 0
	}
	if kinds := u.cellKinds(t); aggregate(t) {
		return u.all(kinds)
	} else if len(kinds) == 1 {
		return kinds[0]
	}
	return 0
}

// localKind returns the kind of the local value v.
func (c *compiler) localKind(v ssa.Value) int {
	u := &c.uses.clock
	switch v := v.(type) {
	case *ssa.Range:
		return 0
	case *ssa.Next: // which has no key and value at the end of the loop
		if u.valueKind(v.Type()) != 0 {
			u.mixed = true
		}
		return 0
	case *ssa.Call:
		if fn := v.Call.StaticCallee(); fn != nil && isShim(fn) && (fn.Name() == "deadline" || fn.Name() == "nextTick") {
			return u.kind("due", 0)
		}
	}
	return u.valueKind(v.Type())
}

// track notes the kinds of n values of type t that the code just put at addr.
func (c *compiler) track(r *run, addr string, t types.Type, n string) string {
	return c.trackKinds(r, addr, c.uses.clock.cellKinds(t), n)
}

func (c *compiler) trackKinds(r *run, addr string, kinds []int, n string) string {
	if !c.uses.clock.ages() || r.mode != stepping || !anyKind(kinds) {
		return ""
	}
	return r.setMem(fmt.Sprintf("Track(%s, %s, %s, %s)", r.mem, addr, layout(kinds), n))
}

// layout returns the kinds of the cells of a value and its size, as Track wants them.
func layout(kinds []int) string {
	var out []string
	for i, k := range kinds {
		if k != 0 {
			out = append(out, fmt.Sprintf("<<%d, %d>>", i, k))
		}
	}
	return fmt.Sprintf("{%s}, %d", strings.Join(out, ", "), len(kinds))
}

func numbers(kinds []int) string {
	var out []string
	for _, k := range kinds {
		out = append(out, fmt.Sprint(k))
	}
	return tuple(out)
}

// mixes notes that the program does more with v than one can with a time, if v
// can be an integer that stands for one.
func (c *compiler) mixes(v ssa.Value) {
	if _, ok := v.(*ssa.Const); ok || len(c.uses.clock.units) == 0 || isDuration(v.Type()) || !isWide(v.Type()) {
		return
	}
	if in, ok := v.(ssa.Instruction); ok && isShim(in.Parent()) {
		return
	}
	if p, ok := v.(*ssa.Parameter); ok && isShim(p.Parent()) {
		return
	}
	c.uses.clock.mixed = true
}

// checkMixing calls mixes if the result of in can depend on a time in another way
// than by its distance from others.
func (c *compiler) checkMixing(in ssa.Instruction) {
	c.checkGaps(in)
	switch in := in.(type) {
	case *ssa.Call:
		if timeMethod(in) == "Add" {
			c.measureMarker(in.Call.Args[1])
		}
		if fn := in.Call.StaticCallee(); fn != nil && !isShim(in.Parent()) &&
			slices.Contains([]string{"time.Unix", "time.UnixMilli", "time.UnixMicro"}, fn.String()) {
			c.uses.clock.fromInts = true
			if !slices.ContainsFunc(in.Call.Args, func(v ssa.Value) bool { _, ok := v.(*ssa.Const); return !ok }) {
				c.uses.clock.mixed = true
			}
		}
	case *ssa.BinOp:
		switch in.Op {
		case token.ADD, token.SUB:
			c.measureMarker(in.X)
			c.measureMarker(in.Y)
		case token.MUL, token.QUO, token.REM, token.AND, token.OR, token.XOR, token.AND_NOT, token.SHL, token.SHR:
			if isNumber(in.X.Type()) {
				c.mixes(in.X)
				c.mixes(in.Y)
			}
		}
	case *ssa.UnOp:
		if (in.Op == token.SUB || in.Op == token.XOR) && isNumber(in.Type()) {
			c.mixes(in.X)
		}
	case *ssa.Convert:
		c.checkConversion(in.X, in.Type())
	case *ssa.ChangeType:
		c.checkConversion(in.X, in.Type())
	case *ssa.MakeClosure:
		for _, v := range in.Bindings {
			if c.uses.clock.used && c.uses.clock.valueKind(v.Type()) != 0 {
				c.uses.clock.mixed = true
			}
		}
	}
}

// checkGaps notes if in lets the program tell how long a gap between two times is,
// even if it is longer than all durations in the code.
func (c *compiler) checkGaps(in ssa.Instruction) {
	u := &c.uses.clock
	if !u.used || isShim(in.Parent()) {
		return
	}
	switch in := in.(type) {
	case *ssa.Call:
		if timeMethod(in) == "Add" && !isFresh(in.Call.Args[0]) && !onlyCompared(in) {
			u.exact = true
		}
		if isGap(in) {
			c.checkGap(in)
		}
	case *ssa.BinOp:
		_, constX := in.X.(*ssa.Const)
		_, constY := in.Y.(*ssa.Const)
		switch {
		case isDuration(in.Type()):
			switch in.Op {
			case token.ADD, token.SUB, token.MUL, token.SHL:
				u.exact = true
			default: // the grid may not divide the result
				u.mixed = true
			}
		case len(u.units) == 0 || !isNumber(in.Type()) || !isWide(in.Type()) || isCount(in, nil):
		case in.Op == token.SUB && !constX && !constY && !isCount(in.Y, nil):
			c.checkGap(in)
		case in.Op == token.ADD || in.Op == token.SUB:
			// What is added can be a count, which may be more than all durations.
			if !constX && !constY || !isFresh(in.X) && !isFresh(in.Y) && !onlyCompared(in) {
				u.exact = true
			}
		}
	case *ssa.Convert:
		if _, ok := in.X.(*ssa.Const); !ok && isDuration(in.Type()) && !isDuration(in.X.Type()) && !onlyScales(in) {
			u.mixed = true
		}
	}
}

// isGap reports whether v is the time between two moments.
func isGap(v ssa.Value) bool {
	call, ok := v.(*ssa.Call)
	if !ok {
		return false
	}
	fn := call.Call.StaticCallee()
	return timeMethod(call) == "Sub" || fn != nil && (fn.String() == "time.Since" || fn.String() == "time.Until")
}

// checkGap notes if the program does more with gap, the time between two moments,
// than compare it with a duration or wait as long, at once.
func (c *compiler) checkGap(gap ssa.Value) {
	for _, use := range *gap.Referrers() {
		switch use := use.(type) {
		case *ssa.DebugRef:
			continue
		case *ssa.BinOp:
			other := use.X
			if other == gap {
				other = use.Y
			}
			if _, isInt := other.(*ssa.BinOp); isComparison(use.Op) && !isGap(other) && !isInt {
				if _, ok := other.(*ssa.Const); !ok && !isDuration(other.Type()) { // it can be a count
					c.uses.clock.exact = true
				}
				continue
			}
		case *ssa.Call:
			call, ok := gap.(*ssa.Call)
			if fn := use.Call.StaticCallee(); ok && fn != nil && fn.String() == "time.Sleep" && use.Block() == call.Block() && quiet(call, use) {
				c.uses.clock.exact = true
				continue
			}
		}
		c.uses.clock.mixed = true
	}
}

func isComparison(op token.Token) bool {
	return slices.Contains([]token.Token{token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ}, op)
}

// onlyCompared reports whether the program only compares v, a time.
func onlyCompared(v ssa.Value) bool {
	return !slices.ContainsFunc(*v.Referrers(), func(use ssa.Instruction) bool {
		switch use := use.(type) {
		case *ssa.DebugRef:
			return false
		case *ssa.BinOp:
			return !isComparison(use.Op)
		case *ssa.Call:
			return !slices.Contains([]string{"After", "Before", "Compare", "Equal", "IsZero"}, timeMethod(use))
		}
		return true
	})
}

// onlyScales reports whether the program only multiplies v with constants.
func onlyScales(v ssa.Value) bool {
	return !slices.ContainsFunc(*v.Referrers(), func(use ssa.Instruction) bool {
		in, ok := use.(*ssa.BinOp)
		if !ok {
			return !isDebug(use)
		}
		_, constX := in.X.(*ssa.Const)
		_, constY := in.Y.(*ssa.Const)
		return in.Op != token.MUL || !constX && !constY
	})
}

// isFresh reports whether v is the current time, or was made from it.
func isFresh(v ssa.Value) bool {
	switch v := v.(type) {
	case *ssa.Call:
		if fn := v.Call.StaticCallee(); fn != nil && fn.String() == "time.Now" {
			return true
		}
		return timeMethod(v) != "" && !isDuration(v.Type()) && isFresh(v.Call.Args[0])
	case *ssa.Convert:
		return isFresh(v.X)
	case *ssa.BinOp:
		return (v.Op == token.ADD || v.Op == token.SUB) && isFresh(v.X)
	}
	return false
}

// isCount reports whether the integer v counts something, so that it is no time.
func isCount(v ssa.Value, seen []ssa.Value) bool {
	if slices.Contains(seen, v) {
		return true
	}
	seen = append(seen, v)
	switch v := v.(type) {
	case *ssa.Const:
		return true
	case *ssa.BinOp:
		return (v.Op == token.ADD || v.Op == token.SUB) && isCount(v.X, seen) && isCount(v.Y, seen)
	case *ssa.Phi:
		return !slices.ContainsFunc(v.Edges, func(e ssa.Value) bool { return !isCount(e, seen) })
	case *ssa.Call:
		if isExtreme(&v.Call) {
			return !slices.ContainsFunc(v.Call.Args, func(a ssa.Value) bool { return !isCount(a, seen) })
		}
		b, ok := v.Call.Value.(*ssa.Builtin)
		return ok && (b.Name() == "len" || b.Name() == "cap")
	}
	return false
}

// checkConversion does the same for a conversion of v to type t.
func (c *compiler) checkConversion(v ssa.Value, t types.Type) {
	sizes := types.SizesFor("gc", "amd64")
	if isNumber(v.Type()) && isNumber(t) && (isDuration(t) || sizes.Sizeof(t) < sizes.Sizeof(v.Type())) {
		c.mixes(v)
	}
}

// measureMarker notes the duration v, which the program adds to something.
func (c *compiler) measureMarker(v ssa.Value) {
	if d, ok := v.(*ssa.Const); ok && c.uses.clock.used && isDuration(d.Type()) && isMarker(d) {
		c.uses.clock.measure(d)
	}
}

// ageRules returns the operators for View, once all points are known.
func (c *compiler) ageRules() string {
	u := &c.uses.clock
	if !u.ages() {
		return "View == <<stacks, mem>>\n\n"
	}
	var frames []string
	for _, p := range c.points {
		var fields []string
		add := func(name string, kind int) {
			if kind != 0 {
				fields = append(fields, fmt.Sprintf("%s |-> %d", name, kind))
			}
		}
		if !p.recorded {
			continue
		}
		for _, v := range c.liveAt(p) {
			add(c.name(v), c.localKind(v))
		}
		if p.defers && anyKind(c.callKinds) {
			add("defers", u.kind("calls"))
		}
		if p.kind == resume {
			if call, ok := p.block.Instrs[p.index].(*ssa.Call); ok {
				results := call.Call.Signature().Results()
				if results.Len() == 1 {
					add("ret", u.valueKind(results.At(0).Type()))
				} else {
					add("ret", u.valueKind(results))
				}
			}
		}
		if len(fields) > 0 {
			frames = append(frames, fmt.Sprintf("%s |-> [%s]", p.pc, strings.Join(fields, ", ")))
		}
	}
	anys := make([]int, len(c.uses.types))
	for i, t := range c.uses.types {
		if c.uses.boxed[i+1] {
			anys[i] = u.valueKind(t)
		}
	}
	frameKinds := "[pc \\in {} |-> 0]"
	if len(frames) > 0 {
		frameKinds = "[" + strings.Join(frames, ",\n  ") + "]"
	}
	return fmt.Sprintf("KindTable == %s\nFrameKinds ==\n  %s\nCallKinds == %s\nAnyKinds == %s\nGrid == %s\nReach == %d\nExact == %s\nPeriodic == %d\n",
		tuple(u.kinds), frameKinds, numbers(c.callKinds), numbers(anys), durationText(u.grid()), u.reach(),
		strings.ToUpper(fmt.Sprint(u.exact)), periodic) +
		c.stampOperators() + ageOperators + "View == AgedView\n\n"
}

// grid returns the longest duration that divides all those of the program and the
// units of its times as integers, and that is a number of seconds or divides one.
func (u *clockUse) grid() (grid int64) {
	gcd := func(a, b int64) int64 {
		for b != 0 {
			a, b = b, a%b
		}
		return a
	}
	for _, d := range u.nanos {
		grid = gcd(grid, d)
	}
	for _, unit := range u.units {
		if unit > 1 {
			grid = gcd(grid, unit)
		}
	}
	switch {
	case grid == 0:
		return second
	case grid%second != 0:
		return gcd(grid, second)
	}
	return grid
}

func durationText(n int64) string { return fmt.Sprintf("<<%d, %d>>", n/second, n%second) }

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
	var table []string
	for _, unit := range units {
		per := second / unit
		table = append(table, tuple([]string{wideInt((started - lifetime) * per), wideInt((started + lifetime) * per), wideInt(unit)}))
	}
	return text + fmt.Sprintf(`NoInteger == Zero
Stamped(x) ==
  {AddDuration(WideDuration(WideMul(x, u[3])), <<-%d, 0>>) :
     u \in {u \in {%s} : WideLess(u[1], x, TRUE) /\ WideLess(x, u[2], TRUE)}}
`, started, strings.Join(table, ", "))
}
