package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"go/version"
	"math"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// A time.Duration of more than two seconds has more nanoseconds than TLC's
// integers can hold. So a duration is <<seconds, nanoseconds>>, where the
// nanoseconds are from 0 to 999999999. If the seconds do not fit, after 68
// years, TLC stops with an error. Only the longest duration and the longest negative one
// of Go have values of their own, since programs use them for "forever".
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
\* The quotient and the remainder of durations that are not negative. Twice y is at most x
\* where it is needed, so it is in range.
RECURSIVE Divide(_, _)
Divide(x, y) ==
  IF Longer(y, x) THEN <<<<0, 0>>, x>>
  ELSE IF Longer(y, AddDuration(x, NegDuration(y)))
       THEN <<<<0, 1>>, AddDuration(x, NegDuration(y))>>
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

// The values of the longest duration and of the longest negative one.
const (
	longestDuration = "<<2147483647, 1000000000>>"
	leastDuration   = "<<-2147483647 - 1, 0>>"
)

func isTime(typ types.Type, name string) bool { return isNamed(typ, pathTime, name) }

// ofTime reports whether typ is a duration or a time of package time itself, with its methods.
func ofTime(typ types.Type) bool { return isTime(typ, "Duration") || isTime(typ, "Time") }

// isDuration reports whether typ is time.Duration or a type that is defined as that. A pointer to
// one can become a pointer to the other, so both are the same in memory.
func isDuration(typ types.Type) bool {
	if isTime(typ, "Duration") {
		return true
	}

	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj().Parent() == nil {
		return false
	}

	return named.Obj().Parent().Lookup(durationMark(named.Obj())) != nil
}

// durationLiteral returns the duration known, if its seconds are in range.
func durationLiteral(known *ssa.Const) (string, bool) {
	total, exact := constant.Int64Val(constant.ToInt(known.Value))

	switch total {
	case math.MaxInt64:
		return longestDuration, exact
	case math.MinInt64:
		return leastDuration, exact
	}

	secs, nanos := total/second, total%second
	if nanos < 0 {
		secs, nanos = secs-1, nanos+second
	}

	return fmt.Sprintf("<<%d, %d>>", secs, nanos), exact && secs <= maxTLCInt && secs >= -maxTLCInt
}

// nearestDuration returns k, an argument for a replacement, or if it is a
// duration out of range, the nearest one in it. Only the sign matters there.
func nearestDuration(known *ssa.Const) *ssa.Const {
	if !isDuration(known.Type()) {
		return known
	}

	if _, ok := durationLiteral(known); ok {
		return known
	}

	limit := constant.MakeInt64(maxTLCInt * second)
	if constant.Compare(known.Value, token.GTR, limit) {
		return ssa.NewConst(limit, known.Type())
	}

	if least := constant.UnaryOp(token.SUB, limit, 0); constant.Compare(known.Value, token.LSS, least) {
		return ssa.NewConst(least, known.Type())
	}

	return known
}

// durationOp translates an operator on durations.
func durationOp(oper token.Token, left, right string) (string, bool) {
	if text, ok := compare(oper, left, right, func(small, large string) string {
		return fmt.Sprintf("Longer(%s, %s)", large, small)
	}); ok {
		return text, true
	}

	format := [...]string{
		token.ADD: "AddDuration(%s, %s)", token.SUB: "AddDuration(%s, NegDuration(%s))",
		token.MUL: "MulDuration(%s, %s)", token.QUO: "QuoDuration(%s, %s)", token.REM: "RemDuration(%s, %s)",
		lastBinary: "",
	}[oper]
	if format == "" {
		return "", false
	}

	return fmt.Sprintf(format, left, right), true
}

// convert translates the conversion of expr between types of integers.
func (c *compiler) convert(expr string, from, target types.Type) string {
	switch {
	case isFloat(from) || isFloat(target):
		return c.convertFloat(expr, from, target)
	case isDuration(from) && isDuration(target):
		return expr
	case c.uses.wide:
		return convertWide(expr, from, target)
	case isDuration(target):
		return "Duration(" + expr + ")"
	default:
		return wrap(target, c.toInt(expr, from))
	}
}

// convertWide does it by way of a wide integer, unless both have at most 16 bits.
func convertWide(expr string, from, target types.Type) string {
	switch {
	case isDuration(from):
		expr = "WideNanoseconds(" + expr + ")"
	case !isWide(from) && !isWide(target) && !isDuration(target):
		return wrap(target, expr)
	case !isWide(from):
		expr = "Wide(" + expr + ")"
	}

	switch {
	case isDuration(target):
		return "WideDuration(" + expr + ")"
	case isWide(target):
		return wrapWide(target, expr)
	default:
		return wrap(target, "Low("+expr+")")
	}
}

// count returns the value of val, a number of elements or an index.
func (c *compiler) count(cur *run, val ssa.Value, pos token.Pos) string {
	if known, ok := val.(*ssa.Const); ok && c.wide(known.Type()) && isBetween(known, 0, maxTLCInt) {
		return intLiteral(known.Value)
	}

	return c.toInt(c.operand(cur, val, pos), val.Type())
}

// anyCell reports whether holds is true for typ or, if it is a struct or an array, for
// the type of any value in it.
func anyCell(typ types.Type, holds func(types.Type) bool) bool {
	if holds(typ) {
		return true
	}

	if structure, ok := structOf(typ); ok {
		for field := range structure.Fields() {
			if anyCell(field.Type(), holds) {
				return true
			}
		}

		return false
	}

	array, ok := arrayOf(typ)

	return ok && anyCell(array.Elem(), holds)
}

// hasTime reports whether values of type typ have a time.Time in them. In Go, two
// of those can differ although they are the same moment.
func hasTime(typ types.Type) bool { return anyCell(typ, isMoment) }

func (c *compiler) noTime(typ types.Type, pos token.Pos) {
	if hasTime(typ) {
		c.unsupportedf(pos, "comparing values of type %s", typ)
	}
}

// hasOldTimers reports whether timers behave as before Go 1.23 in programs of
// module. Go decides that by the version in its go.mod.
func hasOldTimers(module *packages.Module) bool {
	return module != nil && (module.GoVersion == "" || version.Compare("go"+module.GoVersion, "go1.23") < 0)
}

// timerCall translates a call of one of the functions that the replacements of
// package time and of sync.Map leave to the translator.
func (c *compiler) timerCall(cur *run, here spot, call *ssa.Call, name string) (string, bool) {
	var arg string
	if len(call.Call.Args) > 0 {
		arg = c.operand(cur, call.Call.Args[0], c.pos(call))
	}

	if onlyRetypes(call.Call.StaticCallee()) {
		return c.bind(cur, call, arg), true
	}

	switch name {
	case "itemsOf":
		return c.nilCheck(cur, here, call.Call.Args[0], arg) + c.bind(cur, call, arg), true
	case "refuse":
		return c.bind(cur, call, fmt.Sprintf("Assert(FALSE, %q)", LogError)), true
	case "keepsValues":
		return c.bind(cur, call, boolean(c.pkg.oldTimers)), true
	case "redirects":
		return c.bind(cur, call, boolean(c.pkg.redirects)), true
	case "fill":
		return c.fill(cur, arg), true
	case "drain":
		full := c.bind(cur, call, fmt.Sprintf("Len(%s.buf) > 0", at(cur.mem, arg)))

		return full + cur.setMem(fmt.Sprintf("[%s EXCEPT !%s.buf = <<>>]", cur.mem, place(arg))), true
	default:
		return c.clockCall(cur, call, name)
	}
}

// onlyRetypes reports whether function is one without a body, in a replacement, that only
// gives a pointer another type.
func onlyRetypes(function *ssa.Function) bool {
	if function == nil || !isShim(function) || len(function.Blocks) > 0 {
		return false
	}

	switch function.Name() {
	case "timerOf", "tickerOf", "asTimer", "asTicker", "loggerOf", "asText", "asJSON", "fileOf", "asFile":
		return true
	default:
		return false
	}
}

// fill puts the current time in the channel of a timer.
func (c *compiler) fill(cur *run, channel string) string {
	keeps := c.uses.clock.used && c.uses.clock.ticks

	moment := zeroTime // do not keep what nobody looks at
	if keeps {
		moment = fmt.Sprintf("<<0, %s[1][Clock].now>>", cur.mem)
	}

	text := cur.setMem(fmt.Sprintf("[%s EXCEPT !%s.buf = <<%s>>]", cur.mem, place(channel), moment))
	if keeps {
		text += cur.setMem(fmt.Sprintf("[%s EXCEPT ![1][Clock].seen = TRUE]", cur.mem))
	}

	return text
}

// fires returns when the timer at addr, on which function works, can fire.
func fires(function *ssa.Function, addr string) string {
	timer := structType(elem(function.Params[0].Type()))
	field := func(name string) string {
		for i := range timer.NumFields() {
			if timer.Field(i).Name() == name {
				return at("mem", fmt.Sprintf("%s + %d", addr, offset(timer, i)))
			}
		}

		panic("translate: a timer has no field " + name)
	}
	state := field("state")

	return fmt.Sprintf("(%s = 1 \\/ (%s = 2 /\\ Len(%s.buf) = 0))", state, state, at("mem", field("c")))
}

const second = 1_000_000_000
