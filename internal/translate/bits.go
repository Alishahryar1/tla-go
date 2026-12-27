package translate

import (
	"fmt"
	"go/token"
	"go/types"
)

// Bit operators see an integer as in two's complement, with endless copies of the
// sign in front. That is what TLA+'s \div and % do too, as they round down.
const bitOperators = `RECURSIVE BitAnd(_, _)
BitAnd(x, y) ==
  IF x = 0 \/ y = 0 THEN 0
  ELSE IF x = -1 THEN y
  ELSE IF y = -1 THEN x
  ELSE (x % 2) * (y % 2) + 2 * BitAnd(x \div 2, y \div 2)
BitNot(x) == -1 - x
BitOr(x, y) == BitNot(BitAnd(BitNot(x), BitNot(y)))
BitXor(x, y) == BitOr(x, y) - BitAnd(x, y)
ShiftLeft(x, n) ==
  IF x = 0 THEN 0 ELSE IF n > 30 THEN Assert(FALSE, "` + RangeError + `") ELSE x * 2^n
\* For types of up to 16 bits, whose bits are all gone after 16 places.
ShortShiftLeft(x, n) == IF n > 15 THEN 0 ELSE x * 2^n
ShiftRight(x, n) == IF n < 31 THEN x \div 2^n ELSE IF x < 0 THEN -1 ELSE 0
`

const wideBitOperators = `WideAnd(x, y) ==
  <<BitAnd(x[1], y[1]), BitAnd(x[2], y[2]), BitAnd(x[3], y[3]), BitAnd(x[4], y[4]), BitAnd(x[5], y[5])>>
WideNot(x) == <<8191 - x[1], 8191 - x[2], 8191 - x[3], 8191 - x[4], 4095 - x[5]>>
WideOr(x, y) == WideNot(WideAnd(WideNot(x), WideNot(y)))
\* No digit of x & y is larger than the one of x | y, so there is nothing to carry.
WideXor(x, y) == WideSub(WideOr(x, y), WideAnd(x, y))
WideShiftLeft(x, n) ==
  IF n > 63 THEN Zero ELSE WideMul(x, [k \in 1..5 |-> IF k = n \div 13 + 1 THEN 2^(n % 13) ELSE 0])
WideShiftRight(x, n, signed) ==
  LET fill == IF signed /\ IsNegative(x) THEN 8191 ELSE 0
      digit(k) == IF k > 5 THEN fill ELSE IF k = 5 THEN x[5] + (fill % 2) * 4096 ELSE x[k]
      skip == n \div 13
      low == 2^(n % 13)
      shifted(k) == digit(k + skip) \div low + (digit(k + skip + 1) % low) * (8192 \div low)
  IN <<shifted(1), shifted(2), shifted(3), shifted(4), shifted(5) % 4096>>
`

func isShift(op token.Token) bool { return op == token.SHL || op == token.SHR }

// isBitOp reports whether op is one of the operators that need the bits of an integer.
func isBitOp(op token.Token) bool {
	return isShift(op) || op == token.AND || op == token.OR || op == token.XOR || op == token.AND_NOT
}

// bitOp translates a bit operator on integers of type typ. For a shift, right is
// an integer of TLA+, and otherwise it has type typ as well.
func (c *compiler) bitOp(oper token.Token, typ types.Type, left, right string) string {
	if isDuration(typ) {
		if !c.uses.wide {
			panic(errTooLarge)
		}

		if !isShift(oper) {
			right = "WideNanoseconds(" + right + ")"
		}

		return "WideDuration(" + c.bitOp(oper, types.Typ[types.Int64], "WideNanoseconds("+left+")", right) + ")"
	}

	if isShift(oper) {
		return c.shift(oper, typ, left, right)
	}

	prefix := "Bit"
	if c.wide(typ) {
		prefix = "Wide"
	}

	format := [...]string{
		token.AND: "%[1]sAnd(%[2]s, %[3]s)", token.OR: "%[1]sOr(%[2]s, %[3]s)", token.XOR: "%[1]sXor(%[2]s, %[3]s)",
		token.AND_NOT: "%[1]sAnd(%[2]s, %[1]sNot(%[3]s))",
	}[oper]

	return fmt.Sprintf(format, prefix, left, right)
}

// shift translates a shift by count.
func (c *compiler) shift(oper token.Token, typ types.Type, expr, count string) string {
	switch left := oper == token.SHL; {
	case left && c.wide(typ):
		return wrapWide(typ, fmt.Sprintf("WideShiftLeft(%s, %s)", expr, count))
	case left && isWide(typ):
		return fmt.Sprintf("ShiftLeft(%s, %s)", expr, count)
	case left:
		return wrap(typ, fmt.Sprintf("ShortShiftLeft(%s, %s)", expr, count))
	case c.wide(typ):
		return fmt.Sprintf("WideShiftRight(%s, %s, %s)", expr, count, signed(typ))
	default:
		return fmt.Sprintf("ShiftRight(%s, %s)", expr, count)
	}
}

// bitNot translates ^expr, an integer of type typ.
func (c *compiler) bitNot(typ types.Type, expr string) string {
	switch {
	case isDuration(typ):
		return "AddDuration(NegDuration(" + expr + "), NegDuration(<<0, 1>>))"
	case c.wide(typ):
		return wrapWide(typ, "WideNot("+expr+")")
	default:
		return wrap(typ, "BitNot("+expr+")")
	}
}
