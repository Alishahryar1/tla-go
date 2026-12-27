package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"go/version"
	"slices"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// A time.Duration of more than two seconds has more nanoseconds than TLC's
// integers can hold. So a duration is <<seconds, nanoseconds>>, where the
// nanoseconds are from 0 to 999999999. If the seconds do not fit, after 68
// years, TLC stops with an error.
const durationOperators = `Duration(n) == <<n \div 1000000000, n % 1000000000>>
Nanoseconds(d) == d[1] * 1000000000 + d[2]
Longer(x, y) == IF x[1] = y[1] THEN x[2] > y[2] ELSE x[1] > y[1]
IsFarthest(d) == d[2] = 1000000000 \/ d[1] < -2147483647
AddDuration(x, y) ==
  LET n == x[2] + y[2] IN
  IF IsFarthest(x) \/ IsFarthest(y) THEN Assert(FALSE, "` + RangeError + `")
  ELSE IF n < 1000000000 THEN <<x[1] + y[1], n>> ELSE <<x[1] + y[1] + 1, n - 1000000000>>
NegDuration(d) ==
  IF IsFarthest(d) THEN Assert(FALSE, "` + RangeError + `")
  ELSE IF d[2] = 0 THEN <<-d[1], 0>> ELSE <<-d[1] - 1, 1000000000 - d[2]>>
RECURSIVE Times(_, _)
Times(d, n) ==
  IF n < 0 THEN Times(NegDuration(d), -n)
  ELSE IF n = 0 THEN <<0, 0>>
  ELSE LET half == Times(d, n \div 2)
           twice == AddDuration(half, half)
       IN IF n % 2 = 0 THEN twice ELSE AddDuration(twice, d)
\* One of the two is short, unless the result is out of range.
MulDuration(x, y) == IF x[1] \in -2..1 THEN Times(y, Nanoseconds(x)) ELSE Times(x, Nanoseconds(y))
\* The quotient and the remainder of durations that are not negative.
RECURSIVE Divide(_, _)
Divide(x, y) ==
  IF Longer(y, x) THEN <<<<0, 0>>, x>>
  ELSE LET half == Divide(x, AddDuration(y, y))
           twice == AddDuration(half[1], half[1])
       IN IF Longer(y, half[2]) THEN <<twice, half[2]>>
          ELSE <<AddDuration(twice, <<0, 1>>), AddDuration(half[2], NegDuration(y))>>
AbsDuration(d) == IF d[1] < 0 THEN NegDuration(d) ELSE d
QuoDuration(x, y) ==
  LET n == Divide(AbsDuration(x), AbsDuration(y))[1]
  IN IF (x[1] < 0) = (y[1] < 0) THEN n ELSE NegDuration(n)
RemDuration(x, y) ==
  LET n == Divide(AbsDuration(x), AbsDuration(y))[2]
  IN IF x[1] < 0 THEN NegDuration(n) ELSE n
`

const second = 1_000_000_000

func isTime(t types.Type, name string) bool {
	n, ok := types.Unalias(t).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "time" && n.Obj().Name() == name
}

func isDuration(t types.Type) bool { return isTime(t, "Duration") }

// durationLiteral returns the duration k, if its seconds are in range.
func durationLiteral(k *ssa.Const) (string, bool) {
	n, exact := constant.Int64Val(constant.ToInt(k.Value))
	secs, nanos := n/second, n%second
	if nanos < 0 {
		secs, nanos = secs-1, nanos+second
	}
	return fmt.Sprintf("<<%d, %d>>", secs, nanos), exact && secs <= maxTLCInt && secs >= -maxTLCInt
}

// nearestDuration returns k, an argument for a replacement, or if it is a
// duration out of range, the nearest one in it. Only the sign matters there.
func nearestDuration(k *ssa.Const) *ssa.Const {
	if !isDuration(k.Type()) {
		return k
	}
	limit := constant.MakeInt64(maxTLCInt * second)
	if constant.Compare(k.Value, token.GTR, limit) {
		return ssa.NewConst(limit, k.Type())
	}
	if least := constant.UnaryOp(token.SUB, limit, 0); constant.Compare(k.Value, token.LSS, least) {
		return ssa.NewConst(least, k.Type())
	}
	return k
}

// durationOp translates an operator on durations.
func durationOp(op token.Token, x, y string) (string, bool) {
	text, ok := map[token.Token]string{
		token.EQL: "(%s = %s)", token.NEQ: "(%s # %s)",
		token.GTR: "Longer(%s, %s)", token.LEQ: "~Longer(%s, %s)",
		token.LSS: "Longer(%[2]s, %[1]s)", token.GEQ: "~Longer(%[2]s, %[1]s)",
		token.ADD: "AddDuration(%s, %s)", token.SUB: "AddDuration(%s, NegDuration(%s))",
		token.MUL: "MulDuration(%s, %s)", token.QUO: "QuoDuration(%s, %s)", token.REM: "RemDuration(%s, %s)",
	}[op]
	return fmt.Sprintf(text, x, y), ok
}

// convert translates the conversion of x between types of integers.
func (c *compiler) convert(x string, from, to types.Type) string {
	if isDuration(from) && isDuration(to) {
		return x
	}
	if !c.uses.wide {
		if isDuration(to) {
			return "Duration(" + x + ")"
		}
		return wrap(to, c.toInt(x, from))
	}
	switch { // by way of a wide integer, unless both have at most 16 bits
	case isDuration(from):
		x = "WideNanoseconds(" + x + ")"
	case !isWide(from) && !isWide(to) && !isDuration(to):
		return wrap(to, x)
	case !isWide(from):
		x = "Wide(" + x + ")"
	}
	switch {
	case isDuration(to):
		return "WideDuration(" + x + ")"
	case isWide(to):
		return wrapWide(to, x)
	}
	return wrap(to, "Low("+x+")")
}

// count returns the value of v, a number of elements or an index.
func (c *compiler) count(r *run, v ssa.Value, pos token.Pos) string {
	if k, ok := v.(*ssa.Const); ok && c.wide(k.Type()) {
		if n, exact := constant.Int64Val(constant.ToInt(k.Value)); exact && n >= 0 && n <= maxTLCInt {
			return fmt.Sprint(n)
		}
	}
	return c.toInt(c.operand(r, v, pos), v.Type())
}

// hasTime reports whether values of type t have a time.Time in them. In Go, two
// of those can differ although they are the same moment.
func hasTime(t types.Type) bool {
	if isMoment(t) {
		return true
	}
	if st, ok := structOf(t); ok {
		for f := range st.Fields() {
			if hasTime(f.Type()) {
				return true
			}
		}
	}
	a, ok := arrayOf(t)
	return ok && hasTime(a.Elem())
}

func (c *compiler) noTime(t types.Type, pos token.Pos) {
	if hasTime(t) {
		c.unsupported(pos, "comparing values of type %s", t)
	}
}

// hasOldTimers reports whether timers behave as before Go 1.23 in programs of
// module m. Go decides that by the version in its go.mod.
func hasOldTimers(m *packages.Module) bool {
	return m != nil && (m.GoVersion == "" || version.Compare("go"+m.GoVersion, "go1.23") < 0)
}

// timerCall translates a call of one of the functions that the replacements of
// package time and of sync.Map leave to the translator.
func (c *compiler) timerCall(r *run, in *ssa.Call, name string) (string, bool) {
	var arg string
	if len(in.Call.Args) > 0 {
		arg = c.operand(r, in.Call.Args[0], c.pos(in))
	}
	set := func(expr string) string { return c.bind(r, r.top(), in, expr) }
	buffer := func(val string) string {
		return r.setMem(fmt.Sprintf("[%s EXCEPT ![%s].buf = <<%s>>]", r.mem, arg, val))
	}
	switch name {
	case "timerOf", "tickerOf", "asTimer", "asTicker":
		return set(arg), true
	case "itemsOf":
		b, m := in.Block(), in.Call.Args[0]
		return c.nilCheck(r, b, slices.Index(b.Instrs, ssa.Instruction(in)), nil, m, arg) + set(arg), true
	case "keepsValues":
		return set(map[bool]string{true: "TRUE", false: "FALSE"}[c.pkg.oldTimers]), true
	case "fill":
		if !c.uses.clock.used || !c.uses.clock.ticks { // do not keep what nobody looks at
			return buffer(zeroTime), true
		}
		text := buffer(fmt.Sprintf("<<TRUE, %s[Clock].now>>", r.mem))
		return text + r.setMem(fmt.Sprintf("[%s EXCEPT ![Clock].seen = TRUE]", r.mem)), true
	case "drain":
		full := set(fmt.Sprintf("Len(%s[%s].buf) > 0", r.mem, arg))
		return full + buffer(""), true
	}
	return c.clockCall(r, in, name)
}

// fires returns when the timer at address t can fire.
func fires(fn *ssa.Function, t string) string {
	st := elem(fn.Params[0].Type()).Underlying().(*types.Struct)
	field := func(name string) string {
		for i := range st.NumFields() {
			if st.Field(i).Name() == name {
				return fmt.Sprintf("mem[%s + %d]", t, offset(st, i))
			}
		}
		panic("translate: a timer has no field " + name)
	}
	state := field("state")
	return fmt.Sprintf("(%s = 1 \\/ (%s = 2 /\\ Len(mem[%s].buf) = 0))", state, state, field("c"))
}
