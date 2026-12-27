package translate

import (
	"errors"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"slices"
	"strconv"

	"github.com/Alishahryar1/tla-go/internal/tlc"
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

// isWide reports whether integers of type typ have two forms.
func isWide(typ types.Type) bool {
	return isInt(typ) && narrowType(typ) == ""
}

// narrowType returns the operator that makes an integer fit typ, a type of 8 or
// 16 bits, and nothing for other types.
func narrowType(typ types.Type) string {
	return [...]string{
		types.Int8: "Int8", types.Int16: "Int16", types.Uint8: "Uint8", types.Uint16: "Uint16",
		types.UntypedNil: "", // the last one
	}[basicType(typ).Kind()]
}

// isUnsigned reports whether typ is an unsigned type of integers.
func isUnsigned(typ types.Type) bool {
	basic, ok := typ.Underlying().(*types.Basic)

	return ok && basic.Info()&types.IsUnsigned != 0
}

// signed returns whether typ is signed, in TLA+.
func signed(typ types.Type) string { return boolean(!isUnsigned(typ)) }

const narrowOperators = `Zero == 0
`

const wideOperators = `WideZero == <<0, 0, 0, 0, 0>>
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
\* The same for an unsigned x.
NarrowUnsigned(x) == IF IsNegative(x) THEN 2147483647 ELSE Narrow(x)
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
WideNeg(x) == WideSub(WideZero, x)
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
  ELSE IF Below(x, y) THEN <<WideZero, x>>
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
WideNanoseconds(d) ==
  IF d = ` + longestDuration + ` THEN <<8191, 8191, 8191, 8191, 2047>>
  ELSE IF d = ` + leastDuration + ` THEN <<0, 0, 0, 0, 2048>>
  ELSE WideAdd(WideMul(Wide(d[1]), Wide(1000000000)), Wide(d[2]))
\* The duration of x nanoseconds, where x is signed.
WideDuration(x) ==
  LET high == ShortDivide(WideAbs(x), 100000)
      secs == ShortDivide(high[1], 10000)
      d == <<Narrow(secs[1]), secs[2] * 100000 + high[2]>>
  IN IF x = <<8191, 8191, 8191, 8191, 2047>> THEN ` + longestDuration + `
     ELSE IF x = <<0, 0, 0, 0, 2048>> THEN ` + leastDuration + `
     ELSE IF ~IsSmall(secs[1]) THEN Assert(FALSE, "` + RangeError + `")
     ELSE IF IsNegative(x) THEN NegDuration(d) ELSE d
`

// wide reports whether integers of type typ are wide in this translation.
func (c *compiler) wide(typ types.Type) bool { return c.uses.wide && isWide(typ) }

// errTooLarge is what translation panics with if it needs wide integers.
var errTooLarge = errors.New("an integer needs more than 32 bits")

// fromInt returns the value of Go type int for expr, an integer of TLA+.
func (c *compiler) fromInt(expr string) string {
	if c.uses.wide {
		return "Wide(" + expr + ")"
	}

	return expr
}

// toInt returns expr, of type typ, as an integer of TLA+. If it is not in range,
// the result is the last integer on its side: this is for indexes and the like.
func (c *compiler) toInt(expr string, typ types.Type) string {
	switch {
	case isDuration(typ) && c.uses.wide:
		return "Narrow(WideNanoseconds(" + expr + "))"
	case isDuration(typ):
		return "Nanoseconds(" + expr + ")"
	case c.wide(typ) && isUnsigned(typ):
		return "NarrowUnsigned(" + expr + ")"
	case c.wide(typ):
		return "Narrow(" + expr + ")"
	default:
		return expr
	}
}

// text returns the text of expr, an integer of type typ.
func (u *usage) text(expr string, typ types.Type) string {
	if len(u.clock.units) > 0 && isInt(typ) && isWide(typ) { // the text can have a time in it
		u.clock.mixed = true
	}

	if u.wide && isWide(typ) {
		return fmt.Sprintf("WideText(%s, %s)", expr, signed(typ))
	}

	return "ToString(" + expr + ")"
}

func wideInt(num int64) string { return wideLiteral(constant.MakeInt64(num)) }

// wideLiteral returns known as a wide integer.
func wideLiteral(known constant.Value) string {
	rest := bigInt(known)
	if rest.Sign() < 0 { // in two's complement
		rest.Add(rest, new(big.Int).Lsh(big.NewInt(1), wideBits))
	}

	var (
		digits = make([]string, digitCount)
		base   = big.NewInt(digitBase)
		digit  = new(big.Int)
	)

	for i := range digits {
		rest.DivMod(rest, base, digit)
		digits[i] = digit.String()
	}

	return tuple(digits)
}

// bigInt returns known, which must be an integer.
func bigInt(known constant.Value) *big.Int {
	switch num := constant.Val(constant.ToInt(known)).(type) {
	case int64:
		return big.NewInt(num)
	case *big.Int:
		return new(big.Int).Set(num)
	default:
		panic(fmt.Sprintf("translate: %v is not an integer", known))
	}
}

// formatInt shows an integer of type typ, in either form.
func formatInt(cell tlc.Value, typ types.Type) string {
	if !cell.IsList() {
		return strconv.Itoa(cell.Int())
	}

	num := new(big.Int)
	for _, digit := range slices.Backward(cell.Items()) {
		num.Lsh(num, digitBits).Add(num, big.NewInt(int64(digit.Int())))
	}

	if !isUnsigned(typ) && num.Bit(wideBits-1) == 1 {
		num.Sub(num, new(big.Int).Lsh(big.NewInt(1), wideBits))
	}

	return num.String()
}

// wrapWide makes a wide integer fit typ.
func wrapWide(typ types.Type, expr string) string {
	kind := basicType(typ).Kind()
	if kind == types.Int32 || kind == types.UntypedRune {
		return "WideInt32(" + expr + ")"
	}

	if kind == types.Uint32 {
		return "WideUint32(" + expr + ")"
	}

	return expr
}

// wideOp translates an operator on wide integers of type typ.
func wideOp(oper token.Token, typ types.Type, left, right string) (string, bool) {
	if text, ok := compare(oper, left, right, func(small, large string) string {
		return fmt.Sprintf("WideLess(%s, %s, %s)", small, large, signed(typ))
	}); ok {
		return text, true
	}

	name := [...]string{
		token.ADD: "WideAdd", token.SUB: "WideSub", token.MUL: "WideMul", token.QUO: "WideQuo", token.REM: "WideRem",
		lastBinary: "",
	}[oper]

	switch {
	case name == "":
		return "", false
	case oper == token.REM: // which always fits
		return fmt.Sprintf("WideRem(%s, %s, %s)", left, right, signed(typ)), true
	case oper == token.QUO:
		return wrapWide(typ, fmt.Sprintf("WideQuo(%s, %s, %s)", left, right, signed(typ))), true
	default:
		return wrapWide(typ, fmt.Sprintf("%s(%s, %s)", name, left, right)), true
	}
}

// The form of wide integers.
const (
	digitCount = 5
	digitBits  = 13
	digitBase  = 1 << digitBits
	wideBits   = 64
	decimal    = 10
)
