package translate

import (
	"errors"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"strings"
)

// TLC's integers have 32 bits, and it stops with an error when a result does
// not fit. That is enough for most models, and fast. For the others there is a
// second translation, in which every integer of a Go type with 32 or 64 bits is
// wide: a sequence of five digits, the lowest first, of 13 bits each except for
// the highest with 12. They are the 64 bits of the number in two's complement,
// with the sign or zeros in front if its type has 32. This way a value has one
// form, so that = works, also for structs and the keys of maps, and products of
// digits still fit in TLC's integers.
//
// Integers that are not values of the program stay as they are, such as
// addresses, the lengths of slices and the counters of wait groups.

// isWide reports whether integers of type t have two forms.
func isWide(t types.Type) bool {
	return isInt(t) && narrowType(t) == ""
}

// narrowType returns the operator that makes an integer fit t, a type of 8 or
// 16 bits, and nothing for other types.
func narrowType(t types.Type) string {
	return map[types.BasicKind]string{types.Int8: "Int8", types.Int16: "Int16", types.Uint8: "Uint8", types.Uint16: "Uint16"}[t.Underlying().(*types.Basic).Kind()]
}

func isUnsigned(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsUnsigned != 0
}

// signed returns whether t is signed, in TLA+.
func signed(t types.Type) string { return strings.ToUpper(fmt.Sprint(!isUnsigned(t))) }

const narrowOperators = `Zero == 0
`

const wideOperators = `Zero == <<0, 0, 0, 0, 0>>
\* TLA+ rounds a quotient down, so this is right for negative numbers too.
Wide(n) ==
  <<n % 8192, (n \div 8192) % 8192, (n \div 67108864) % 8192, IF n < 0 THEN 8191 ELSE 0, IF n < 0 THEN 4095 ELSE 0>>
IsNegative(x) == x[5] >= 2048
IsSmall(x) == x[5] = 0 /\ x[4] = 0 /\ x[3] < 32
\* x as an integer of TLA+ or, if it is not in range, the last one on its side.
Narrow(x) ==
  IF IsSmall(x) THEN x[1] + 8192 * x[2] + 67108864 * x[3]
  ELSE IF x[5] = 4095 /\ x[4] = 8191 /\ x[3] >= 8160 THEN 67108864 * (x[3] - 8192) + 8192 * x[2] + x[1]
  ELSE IF IsNegative(x) THEN -2147483647 ELSE 2147483647
Low(x) == x[1] + 8192 * (x[2] % 8)
\* The digits of a number, given ones that may be negative or too large.
Carry(a, b, c, d, e) ==
  LET q == b + (a \div 8192)
      r == c + (q \div 8192)
      s == d + (r \div 8192)
  IN <<a % 8192, q % 8192, r % 8192, s % 8192, (e + (s \div 8192)) % 4096>>
WideInt32(x) ==
  LET top == x[3] % 64 IN
  IF top < 32 THEN <<x[1], x[2], top, 0, 0>> ELSE <<x[1], x[2], top + 8128, 8191, 4095>>
WideUint32(x) == <<x[1], x[2], x[3] % 64, 0, 0>>
WideAdd(x, y) == Carry(x[1] + y[1], x[2] + y[2], x[3] + y[3], x[4] + y[4], x[5] + y[5])
WideSub(x, y) == Carry(x[1] - y[1], x[2] - y[2], x[3] - y[3], x[4] - y[4], x[5] - y[5])
WideMul(x, y) ==
  Carry(x[1] * y[1], x[1] * y[2] + x[2] * y[1], x[1] * y[3] + x[2] * y[2] + x[3] * y[1],
        x[1] * y[4] + x[2] * y[3] + x[3] * y[2] + x[4] * y[1],
        x[1] * y[5] + x[2] * y[4] + x[3] * y[3] + x[4] * y[2] + x[5] * y[1])
WideNeg(x) == WideSub(Zero, x)
\* The comparison for unsigned types. The sign is the highest bit.
Below(x, y) ==
  IF x[5] # y[5] THEN x[5] < y[5]
  ELSE IF x[4] # y[4] THEN x[4] < y[4]
  ELSE IF x[3] # y[3] THEN x[3] < y[3]
  ELSE IF x[2] # y[2] THEN x[2] < y[2]
  ELSE x[1] < y[1]
WideLess(x, y, signed) ==
  IF signed /\ IsNegative(x) # IsNegative(y) THEN IsNegative(x) ELSE Below(x, y)
\* The quotient and the remainder, both unsigned.
RECURSIVE WideDivide(_, _)
WideDivide(x, y) ==
  IF IsSmall(x) /\ IsSmall(y) THEN <<Wide(Narrow(x) \div Narrow(y)), Wide(Narrow(x) % Narrow(y))>>
  ELSE IF Below(x, y) THEN <<Zero, x>>
  ELSE IF IsNegative(y) THEN <<Wide(1), WideSub(x, y)>>
  ELSE LET half == WideDivide(x, WideAdd(y, y))
           twice == WideAdd(half[1], half[1])
       IN IF Below(half[2], y) THEN <<twice, half[2]>> ELSE <<WideAdd(twice, Wide(1)), WideSub(half[2], y)>>
WideAbs(x) == IF IsNegative(x) THEN WideNeg(x) ELSE x
\* Go rounds a quotient toward zero.
WideQuo(x, y, signed) ==
  IF ~signed THEN WideDivide(x, y)[1]
  ELSE LET n == WideDivide(WideAbs(x), WideAbs(y))[1]
       IN IF IsNegative(x) = IsNegative(y) THEN n ELSE WideNeg(n)
WideRem(x, y, signed) ==
  IF ~signed THEN WideDivide(x, y)[2]
  ELSE LET n == WideDivide(WideAbs(x), WideAbs(y))[2]
       IN IF IsNegative(x) THEN WideNeg(n) ELSE n
\* The quotient and the remainder of an unsigned x and an n of at most 100000.
ShortDivide(x, n) ==
  LET d == (x[5] % n) * 8192 + x[4]
      c == (d % n) * 8192 + x[3]
      b == (c % n) * 8192 + x[2]
      a == (b % n) * 8192 + x[1]
  IN <<<<a \div n, b \div n, c \div n, d \div n, x[5] \div n>>, a % n>>
RECURSIVE Digits(_)
Digits(x) ==
  IF IsSmall(x) THEN ToString(Narrow(x))
  ELSE LET d == ShortDivide(x, 10000) IN Digits(d[1]) \o SubSeq(ToString(10000 + d[2]), 2, 5)
WideText(x, signed) == IF signed /\ IsNegative(x) THEN "-" \o Digits(WideNeg(x)) ELSE Digits(x)
WideNanoseconds(d) == WideAdd(WideMul(Wide(d[1]), Wide(1000000000)), Wide(d[2]))
\* The duration of x nanoseconds, where x is signed.
WideDuration(x) ==
  LET high == ShortDivide(WideAbs(x), 100000)
      secs == ShortDivide(high[1], 10000)
      d == <<Narrow(secs[1]), secs[2] * 100000 + high[2]>>
  IN IF ~IsSmall(secs[1]) THEN Assert(FALSE, "` + RangeError + `")
     ELSE IF IsNegative(x) THEN NegDuration(d) ELSE d
`

// wide reports whether integers of type t are wide in this translation.
func (c *compiler) wide(t types.Type) bool { return c.uses.wide && isWide(t) }

// errTooLarge is what translation panics with if it needs wide integers.
var errTooLarge = errors.New("an integer needs more than 32 bits")

// fromInt returns the value of Go type int for x, an integer of TLA+.
func (c *compiler) fromInt(x string) string {
	if c.uses.wide {
		return "Wide(" + x + ")"
	}
	return x
}

// toInt returns x, of type t, as an integer of TLA+. If it is not in range, the
// result is the last integer on its side: this is for indexes and the like.
func (c *compiler) toInt(x string, t types.Type) string {
	switch {
	case isDuration(t) && c.uses.wide:
		return "Narrow(WideNanoseconds(" + x + "))"
	case isDuration(t):
		return "Nanoseconds(" + x + ")"
	case c.wide(t):
		return "Narrow(" + x + ")"
	}
	return x
}

// text returns the text of x, an integer of type t.
func (u *usage) text(x string, t types.Type) string {
	if len(u.clock.units) > 0 && isInt(t) && isWide(t) { // the text can have a time in it
		u.clock.mixed = true
	}
	if u.wide && isWide(t) {
		return fmt.Sprintf("WideText(%s, %s)", x, signed(t))
	}
	return "ToString(" + x + ")"
}

func wideInt(n int64) string { return wideLiteral(constant.MakeInt64(n)) }

// wideLiteral returns k as a wide integer.
func wideLiteral(k constant.Value) string {
	n, _ := new(big.Int).SetString(constant.ToInt(k).ExactString(), 10)
	n.And(n, new(big.Int).SetUint64(1<<64-1)) // also gives the two's complement
	digits := make([]string, 5)
	for i := range digits {
		digits[i] = fmt.Sprint(new(big.Int).And(new(big.Int).Rsh(n, uint(13*i)), big.NewInt(8191)))
	}
	return "<<" + strings.Join(digits, ", ") + ">>"
}

// formatInt shows an integer of type t, in either form.
func formatInt(cell any, t types.Type) string {
	digits, ok := cell.([]any)
	if !ok {
		return fmt.Sprint(cell)
	}
	var n uint64
	for i, d := range digits {
		n |= uint64(d.(float64)) << (13 * i)
	}
	if isUnsigned(t) {
		return fmt.Sprint(n)
	}
	return fmt.Sprint(int64(n))
}

// wrapWide makes a wide integer fit type t.
func wrapWide(t types.Type, expr string) string {
	switch t.Underlying().(*types.Basic).Kind() {
	case types.Int32, types.UntypedRune:
		return "WideInt32(" + expr + ")"
	case types.Uint32:
		return "WideUint32(" + expr + ")"
	}
	return expr
}

// wideOp translates an operator on wide integers of type t.
func wideOp(op token.Token, t types.Type, x, y string) (string, bool) {
	text, ok := map[token.Token]string{
		token.EQL: "(%s = %s)", token.NEQ: "(%s # %s)",
		token.LSS: "WideLess(%s, %s, %s)", token.GEQ: "~WideLess(%s, %s, %s)",
		token.GTR: "WideLess(%[2]s, %[1]s, %[3]s)", token.LEQ: "~WideLess(%[2]s, %[1]s, %[3]s)",
		token.ADD: "WideAdd(%s, %s)", token.SUB: "WideSub(%s, %s)", token.MUL: "WideMul(%s, %s)",
		token.QUO: "WideQuo(%s, %s, %s)", token.REM: "WideRem(%s, %s, %s)",
	}[op]
	args := []any{x, y}
	if strings.Count(text, "%") == 3 {
		args = append(args, signed(t))
	}
	text = fmt.Sprintf(text, args...)
	if op == token.ADD || op == token.SUB || op == token.MUL || op == token.QUO {
		text = wrapWide(t, text)
	}
	return text, ok
}
