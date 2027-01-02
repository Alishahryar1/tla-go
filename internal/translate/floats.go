package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/Alishahryar1/tla-go/internal/tlc"
)

// A float64 is in models what its 64 bits are as a wide integer. The first four digits
// are its fraction, and the last one has its sign and its exponent. So every value has
// one form, and all results are exactly those of Go.
//
// A float32 is the float64 with the same value. Rounding the result of an operation on
// those once more gives what the operation on float32 does, since a float64 has more
// than twice as many bits.

// FloatError is in TLC's output when a program does something with a floating-point
// number whose result depends on the processor, or that has no model.
const FloatError = "tla-go: floating-point number out of range"

const floatOperators = `FloatNaN == <<1, 0, 0, 4096, 2047>>
FloatInf(neg) == <<0, 0, 0, 0, IF neg THEN 4095 ELSE 2047>>
FloatZero(neg) == <<0, 0, 0, 0, IF neg THEN 2048 ELSE 0>>
FloatAbs(x) == <<x[1], x[2], x[3], x[4], x[5] % 2048>>
FloatNeg(x) == <<x[1], x[2], x[3], x[4], (x[5] + 2048) % 4096>>
IsFinite(x) == x[5] % 2048 # 2047
IsNaN(x) == x[5] % 2048 = 2047 /\ (x[1] # 0 \/ x[2] # 0 \/ x[3] # 0 \/ x[4] # 0)
IsZero(x) == x[1] = 0 /\ x[2] = 0 /\ x[3] = 0 /\ x[4] = 0 /\ x[5] % 2048 = 0
\* A finite x is Significand(x) * 2^Exponent(x), apart from its sign.
Significand(x) == <<x[1], x[2], x[3], x[4], IF x[5] % 2048 = 0 THEN 0 ELSE 1>>
Exponent(x) == IF x[5] % 2048 = 0 THEN -1074 ELSE (x[5] % 2048) - 1075
\* These work on numbers of any size, as the sequence of their digits, the lowest first.
Digit(m, k) == IF k \in 1..Len(m) THEN m[k] ELSE 0
\* Digit k of m / 2^n, rounded down.
Shifted(m, n, k) ==
  LET j == (n \div 13) + k
      power == 2^(n % 13)
  IN (Digit(m, j) \div power) + (Digit(m, j + 1) % power) * (8192 \div power)
RECURSIVE Carried(_, _, _)
Carried(m, k, carry) ==
  IF k > Len(m) THEN <<>>
  ELSE <<(m[k] + carry) % 8192>> \o Carried(m, k + 1, (m[k] + carry) \div 8192)
RECURSIVE BitLength(_)
BitLength(n) == IF n = 0 THEN 0 ELSE 1 + BitLength(n \div 2)
RECURSIVE Bits(_, _)
Bits(m, k) == IF k = 0 THEN 0 ELSE IF m[k] # 0 THEN 13 * (k - 1) + BitLength(m[k]) ELSE Bits(m, k - 1)
\* What to add to m / 2^n, rounded down, to get the nearest integer, or of two the even one.
NearestBit(m, n) ==
  IF n <= 0 \/ Shifted(m, n - 1, 1) % 2 = 0 THEN 0
  ELSE IF Shifted(m, n, 1) % 2 = 1 THEN 1
  ELSE LET j == (n - 1) \div 13 IN
       IF Digit(m, j + 1) % 2^((n - 1) % 13) # 0 \/ \E k \in 1..j : Digit(m, k) # 0 THEN 1 ELSE 0
\* The nearest float64 to m * 2^e. The digits of the significand and the exponent
\* follow each other, so that a carry from one goes to the other.
Float(neg, m, e) ==
  LET bits == Bits(m, Len(m))
      n == IF bits - 53 > -1074 - e THEN bits - 53 ELSE -1074 - e
      sign == IF neg THEN 2048 ELSE 0
  IN IF bits = 0 THEN FloatZero(neg)
     ELSE IF e + n > 971 THEN FloatInf(neg)
     ELSE Carry(Shifted(m, n, 1) + NearestBit(m, n), Shifted(m, n, 2), Shifted(m, n, 3), Shifted(m, n, 4),
                Shifted(m, n, 5) + e + n + 1074 + sign)
\* The nearest float32 to m * 2^e, as a float64.
Float32Near(neg, m, e) ==
  LET bits == Bits(m, Len(m))
      n == IF bits - 24 > -149 - e THEN bits - 24 ELSE -149 - e
      near == Float(neg, <<Shifted(m, n, 1) + NearestBit(m, n), Shifted(m, n, 2)>>, e + n)
  IN IF near[5] % 2048 >= 1151 THEN FloatInf(neg) ELSE near
Float32(x) == IF IsFinite(x) THEN Float32Near(x[5] >= 2048, Significand(x), Exponent(x)) ELSE x
\* The sum if x is not nearer to zero than y. If y is far less than the last bit of x, all
\* that counts is that it is there.
AddFloats(x, y) ==
  LET d == Exponent(x) - Exponent(y)
      n == IF d > 60 THEN 60 ELSE d
      m == Significand(x)
      other == IF d > 60 THEN <<1, 0, 0, 0, 0>> ELSE Significand(y)
      sign == IF (x[5] >= 2048) = (y[5] >= 2048) THEN 1 ELSE -1
  IN Float(x[5] >= 2048,
           Carried([k \in 1..((n \div 13) + 7) |-> Shifted(m, -n, k) + sign * Digit(other, k)], 1, 0), Exponent(x) - n)
FloatAdd(x, y) ==
  IF ~IsFinite(x) \/ ~IsFinite(y) THEN
    IF IsNaN(x) \/ IsNaN(y) \/ (~IsFinite(x) /\ ~IsFinite(y) /\ x # y) THEN FloatNaN
    ELSE IF IsFinite(x) THEN y ELSE x
  ELSE IF IsZero(y) THEN IF IsZero(x) /\ x # y THEN FloatZero(FALSE) ELSE x
  ELSE IF x = FloatNeg(y) THEN FloatZero(FALSE)
  ELSE IF Below(FloatAbs(x), FloatAbs(y)) THEN AddFloats(y, x)
  ELSE AddFloats(x, y)
FloatSub(x, y) == FloatAdd(x, FloatNeg(y))
FloatMul(x, y) ==
  LET neg == (x[5] >= 2048) # (y[5] >= 2048)
      a == Significand(x)
      b == Significand(y)
  IN IF IsNaN(x) \/ IsNaN(y) \/ (~IsFinite(x) /\ IsZero(y)) \/ (IsZero(x) /\ ~IsFinite(y)) THEN FloatNaN
     ELSE IF ~IsFinite(x) \/ ~IsFinite(y) THEN FloatInf(neg)
     ELSE IF IsZero(x) \/ IsZero(y) THEN FloatZero(neg)
     ELSE Float(neg, Carried(<<
            a[1] * b[1], a[1] * b[2] + a[2] * b[1], a[1] * b[3] + a[2] * b[2] + a[3] * b[1],
            a[1] * b[4] + a[2] * b[3] + a[3] * b[2] + a[4] * b[1],
            a[1] * b[5] + a[2] * b[4] + a[3] * b[3] + a[4] * b[2] + a[5] * b[1],
            a[2] * b[5] + a[3] * b[4] + a[4] * b[3] + a[5] * b[2],
            a[3] * b[5] + a[4] * b[4] + a[5] * b[3], a[4] * b[5] + a[5] * b[4], a[5] * b[5], 0>>, 1, 0),
          Exponent(x) + Exponent(y))
\* x with 53 bits, by a shift of Significand(x) to the left.
Normal(m) == LET n == Bits(m, 5) - 53 IN [k \in 1..5 |-> Shifted(m, n, k)]
\* The next digit of the quotient of r and b after the point, where r < b and b has 53 bits,
\* and the rest. A guess from the first digits is at most 2 too large.
NextDigit(r, b) ==
  LET guess == ((r[5] * 8192 + r[4]) * 8192 + r[3]) \div (8192 + b[4])
      Less(q) == Carried(<<0 - q * b[1], r[1] - q * b[2], r[2] - q * b[3], r[3] - q * b[4],
                           r[4] - q + 8192 * r[5], 0>>, 1, 0)
      Fits(q) == Less(q)[6] = 0
      digit == IF Fits(guess) THEN guess ELSE IF Fits(guess - 1) THEN guess - 1 ELSE guess - 2
  IN <<digit, SubSeq(Less(digit), 1, 5)>>
\* The digits of that quotient, then whether there are more.
RECURSIVE Quotient(_, _, _)
Quotient(r, b, count) ==
  IF count = 0 THEN <<IF r = WideZero THEN 0 ELSE 1>>
  ELSE LET next == NextDigit(r, b) IN Quotient(next[2], b, count - 1) \o <<next[1]>>
\* What is left after count digits.
RECURSIVE Rest(_, _, _)
Rest(r, b, count) == IF count = 0 \/ r = WideZero THEN r ELSE Rest(NextDigit(r, b)[2], b, count - 1)
FloatQuo(x, y) ==
  LET neg == (x[5] >= 2048) # (y[5] >= 2048)
      a == Normal(Significand(x))
      b == Normal(Significand(y))
      e == Exponent(x) + Bits(Significand(x), 5) - Exponent(y) - Bits(Significand(y), 5) - 78
      less == Below(a, b)
      r == IF less THEN a ELSE WideSub(a, b)
  IN IF IsNaN(x) \/ IsNaN(y) \/ (IsZero(x) /\ IsZero(y)) \/ (~IsFinite(x) /\ ~IsFinite(y)) THEN FloatNaN
     ELSE IF ~IsFinite(x) \/ IsZero(y) THEN FloatInf(neg)
     ELSE IF IsZero(x) \/ ~IsFinite(y) THEN FloatZero(neg)
     ELSE Float(neg, Quotient(r, b, 5) \o <<IF less THEN 0 ELSE 1>>, e)
FloatEqual(x, y) == ~IsNaN(x) /\ (x = y \/ (IsZero(x) /\ IsZero(y)))
FloatLess(x, y) ==
  IF IsNaN(x) \/ IsNaN(y) \/ (IsZero(x) /\ IsZero(y)) THEN FALSE
  ELSE IF (x[5] >= 2048) # (y[5] >= 2048) THEN x[5] >= 2048
  ELSE IF x[5] >= 2048 THEN Below(y, x) ELSE Below(x, y)
\* x without its fraction.
FloatTrunc(x) ==
  LET n == -Exponent(x)
      Whole(k) == IF n - 13 * (k - 1) <= 0 THEN x[k]
                  ELSE IF n - 13 * (k - 1) >= 13 THEN 0 ELSE x[k] - (x[k] % 2^(n - 13 * (k - 1)))
  IN IF ~IsFinite(x) \/ n <= 0 THEN x ELSE IF n > 52 THEN FloatZero(x[5] >= 2048)
     ELSE <<Whole(1), Whole(2), Whole(3), Whole(4), x[5]>>
\* The exact remainder, with the sign of x. It is (x * 2^n) % b, for the significand x.
FloatMod(x, y) ==
  LET zeros == 53 - Bits(Significand(y), 5)
      b == Normal(Significand(y))
      n == Exponent(x) - Exponent(y) + zeros
      Doubled(r, k) == WideRem([j \in 1..5 |-> Shifted(r, -k, j)], b, FALSE)
      most == Rest(WideRem(Significand(x), b, FALSE), b, n \div 13)
      half == (n % 13) \div 2
  IN IF ~IsFinite(x) \/ IsNaN(y) \/ IsZero(y) THEN FloatNaN
     ELSE IF FloatLess(FloatAbs(x), FloatAbs(y)) THEN x
     ELSE Float(x[5] >= 2048, Doubled(Doubled(most, half), (n % 13) - half), Exponent(y) - zeros)
\* A finite x that is not zero is FloatFraction(x) * 2^FloatPower(x), where the fraction is at
\* least 1/2 and less than 1.
FloatPower(x) == Bits(Significand(x), 5) + Exponent(x)
FloatFraction(x) == Float(x[5] >= 2048, Significand(x), -Bits(Significand(x), 5))
\* The nearest float64 to x * 2^n.
FloatScale(x, n) == IF IsFinite(x) THEN Float(x[5] >= 2048, Significand(x), Exponent(x) + n) ELSE x
\* The digits of the square root of x * 2^n, rounded down, after whether there are more. The
\* bits of the root follow one by one: root has those so far, and twice is 2 * root.
RECURSIVE Root(_, _, _, _)
Root(x, twice, n, root) ==
  IF n < 0 THEN <<IF x = WideZero THEN 0 ELSE 1>> \o root
  ELSE LET bit == [k \in 1..5 |-> IF k = (n \div 13) + 1 THEN 2^(n % 13) ELSE 0]
           next == WideAdd(twice, bit)
           less == Below(x, next)
           rest == IF less THEN x ELSE WideSub(x, next)
       IN Root(WideAdd(rest, rest), IF less THEN twice ELSE WideAdd(next, bit), n - 1,
               IF less THEN root ELSE WideAdd(root, bit))
FloatSqrt(x) ==
  LET m == Normal(Significand(x))
      twice == WideAdd(m, m)
      e == Exponent(x) + Bits(Significand(x), 5) - 53
  IN IF IsNaN(x) \/ IsZero(x) THEN x ELSE IF x[5] >= 2048 THEN FloatNaN ELSE IF ~IsFinite(x) THEN x
     ELSE Float(FALSE, Root(IF e % 2 = 0 THEN twice ELSE WideAdd(twice, twice), WideZero, 53, WideZero),
                (e \div 2) - 40)
\* Go's min and max.
FloatMin(x, y) ==
  IF IsNaN(x) \/ IsNaN(y) THEN FloatNaN ELSE IF IsZero(x) /\ IsZero(y) THEN IF x[5] >= 2048 THEN x ELSE y
  ELSE IF FloatLess(x, y) THEN x ELSE y
FloatMax(x, y) ==
  IF IsNaN(x) \/ IsNaN(y) THEN FloatNaN ELSE FloatNeg(FloatMin(FloatNeg(x), FloatNeg(y)))
\* The nearest float64 and float32 to a wide integer.
FloatOf(x, signed) ==
  LET neg == signed /\ IsNegative(x) IN Float(neg, IF neg THEN WideNeg(x) ELSE x, 0)
Float32Of(x, signed) ==
  LET neg == signed /\ IsNegative(x) IN Float32Near(neg, IF neg THEN WideNeg(x) ELSE x, 0)
\* x without its fraction as a wide integer, for a type of so many bits. What Go does if it
\* does not fit depends on the processor.
WideOf(x, signed, size) ==
  LET neg == x[5] >= 2048
      n == [k \in 1..5 |-> Shifted(Significand(x), -Exponent(x), k)]
      fits == IsFinite(x) /\ Exponent(x) < 12 /\
        IF signed THEN Bits(IF neg /\ n # WideZero THEN WideSub(n, <<1, 0, 0, 0, 0>>) ELSE n, 5) < size
        ELSE Bits(n, 5) <= size /\ (~neg \/ n = WideZero)
  IN IF ~fits THEN Assert(FALSE, "` + FloatError + `") ELSE IF neg THEN WideNeg(n) ELSE n
\* A wide integer as one of TLA+.
Exactly(x) == IF Wide(Narrow(x)) = x THEN Narrow(x) ELSE Assert(FALSE, "` + RangeError + `")
\* Maps look for keys that are the same, but NaN is no key that one can find, and 0 = -0.
IsOddKey(x) == IF IsNaN(x) \/ x = FloatZero(TRUE) THEN Assert(FALSE, "` + FloatError + `") ELSE FALSE
`

func isFloat(typ types.Type) bool { return isBasic(typ, types.IsFloat) }

func isFloat32(typ types.Type) bool { return isFloat(typ) && basicType(typ).Kind() == types.Float32 }

// isReal reports whether typ is a type of numbers that are not complex.
func isReal(typ types.Type) bool { return isNumber(typ) || isFloat(typ) }

// float notes that the module needs floatOperators, and returns a formatted use of one.
func (u *usage) float(format string, args ...any) string {
	u.floats = true

	return fmt.Sprintf(format, args...)
}

const zeroFloat = "<<0, 0, 0, 0, 0>>"

// floatLiteral returns known as a value of type typ.
func floatLiteral(known constant.Value, typ types.Type) string {
	val, _ := constant.Float64Val(known)
	if isFloat32(typ) {
		short, _ := constant.Float32Val(known)
		val = float64(short)
	}

	return wideLiteral(constant.MakeUint64(math.Float64bits(val)))
}

// floatOp translates an operator on floating-point numbers of type typ, and == and != also
// on other values if there may be such numbers in them.
func (u *usage) floatOp(oper token.Token, typ types.Type, left, right string) (string, bool) {
	switch {
	case !u.comparesOddly(typ):
		return "", false
	case oper == token.EQL:
		return u.equal(typ, left, right), true
	case oper == token.NEQ:
		return "~" + u.equal(typ, left, right), true
	case !isFloat(typ):
		return "", false
	}

	format := [...]string{
		token.ADD: "FloatAdd(%s, %s)", token.SUB: "FloatSub(%s, %s)",
		token.MUL: "FloatMul(%s, %s)", token.QUO: "FloatQuo(%s, %s)",
		token.LSS: "FloatLess(%s, %s)", token.LEQ: "(FloatLess(%[1]s, %[2]s) \\/ FloatEqual(%[1]s, %[2]s))",
		token.GTR: "FloatLess(%[2]s, %[1]s)", token.GEQ: "(FloatLess(%[2]s, %[1]s) \\/ FloatEqual(%[1]s, %[2]s))",
		lastBinary + 1: "",
	}[oper]
	if format == "" {
		return "", false
	}

	text := u.float(format, left, right)
	if !isComparison(oper) && isFloat32(typ) {
		text = "Float32(" + text + ")"
	}

	return text, true
}

// convertFloat translates a conversion from or to a floating-point type.
func (c *compiler) convertFloat(expr string, from, target types.Type) string {
	switch {
	case !isFloat(target):
		return c.convertToInt(expr, target)
	case !isFloat(from):
		return c.convertToFloat(expr, from, target)
	case isFloat32(target) && !isFloat32(from):
		return c.uses.float("Float32(%s)", expr)
	default:
		return expr
	}
}

// convertToFloat does it for expr, an integer of type from.
func (c *compiler) convertToFloat(expr string, from, target types.Type) string {
	if isDuration(from) {
		expr = "WideNanoseconds(" + expr + ")"
	} else if !c.wide(from) {
		expr = "Wide(" + expr + ")"
	}

	name := "FloatOf"
	if isFloat32(target) {
		name = "Float32Of"
	}

	return c.uses.float("%s(%s, %s)", name, expr, signed(from))
}

// convertToInt does it for expr, a floating-point number, and a type of integers.
func (c *compiler) convertToInt(expr string, target types.Type) string {
	const byteBits = 8

	size := types.SizesFor("gc", "amd64").Sizeof(target) * byteBits
	whole := c.uses.float("WideOf(%s, %s, %d)", expr, signed(target), size)

	switch {
	case isDuration(target):
		return "WideDuration(" + whole + ")"
	case c.wide(target):
		return whole
	default:
		return "Exactly(" + whole + ")"
	}
}

// comparesOddly reports whether TLA+'s equality may be wrong for values of type typ, because
// there is a floating-point number or an unsafe pointer in them.
func (u *usage) comparesOddly(typ types.Type) bool {
	return anyCell(typ, u.isOdd) || anyCell(typ, types.IsInterface) && u.boxes(u.isOdd)
}

func (u *usage) isOdd(typ types.Type) bool {
	return isFloat(typ) || isUnsafePointer(typ) && u.mixesPointers()
}

// boxesFloats reports whether an interface can hold a value with such a number.
func (u *usage) boxesFloats() bool { return u.boxes(isFloat) }

// boxes reports whether an interface can hold a value with a cell for which holds is true.
func (u *usage) boxes(holds func(types.Type) bool) bool {
	for index, typ := range u.types {
		if u.isBoxed(index+1) && anyCell(typ, holds) {
			return true
		}
	}

	return false
}

// extremeOfFloats translates a call of min or max, whose name is name, with two arguments.
func (u *usage) extremeOfFloats(name, left, right string) string {
	if name == "min" {
		return u.float("FloatMin(%s, %s)", left, right)
	}

	return u.float("FloatMax(%s, %s)", left, right)
}

// equal returns whether two values of type typ are equal in Go.
func (u *usage) equal(typ types.Type, left, right string) string {
	if !u.comparesOddly(typ) || size(typ) == 0 {
		return "(" + left + " = " + right + ")"
	}

	if types.IsInterface(typ) {
		return u.float("SameValue(%s, %s)", left, right)
	}

	var parts []string

	if structure, ok := structOf(typ); ok {
		for i := range structure.NumFields() {
			field, first := structure.Field(i), strconv.Itoa(offset(structure, i)+1)
			if size(field.Type()) > 0 {
				parts = append(parts,
					u.equal(field.Type(), inside(left, first, field.Type()), inside(right, first, field.Type())))
			}
		}

		return "(" + strings.Join(parts, " /\\ ") + ")"
	}

	if array, ok := arrayOf(typ); ok {
		for i := range int(array.Len()) {
			first := strconv.Itoa(i*size(array.Elem()) + 1)
			parts = append(parts, u.equal(array.Elem(), inside(left, first, array.Elem()), inside(right, first, array.Elem())))
		}

		return "(" + strings.Join(parts, " /\\ ") + ")"
	}

	if isUnsafePointer(typ) {
		return fmt.Sprintf("(%s[2] = %s[2])", left, right)
	}

	return u.float("FloatEqual(%s, %s)", left, right)
}

// floatRules returns the operators for floating-point numbers if the module uses them.
func (u *usage) floatRules() string {
	if !u.floats && !u.boxes(u.isOdd) {
		return ""
	}

	var cases strings.Builder

	for index, typ := range u.types {
		if u.isBoxed(index+1) && types.Comparable(typ) && !types.IsInterface(typ) && u.comparesOddly(typ) {
			fmt.Fprintf(&cases, "IF x[1] = %d THEN %s\n    ELSE ", index+1, u.equal(typ, "x[2]", "y[2]"))
		}
	}

	rules := floatOperators
	if !u.wide {
		rules = wideOperators + rules
	}

	return rules + "\\* Whether two interface values are equal.\nRECURSIVE SameValue(_, _)\nSameValue(x, y) ==\n" +
		"  x[1] = y[1] /\\ " + cases.String() + "x = y\n\n"
}

// formatFloat shows a floating-point number of type typ.
func formatFloat(cell tlc.Value, typ types.Type) string {
	bits, err := strconv.ParseUint(formatInt(cell, types.Typ[types.Uint64]), decimal, wideBits)
	if err != nil {
		panic(fmt.Sprintf("translate: %v is not a floating-point number", cell))
	}

	size := 64
	if isFloat32(typ) {
		size = 32
	}

	return strconv.FormatFloat(math.Float64frombits(bits), 'g', -1, size)
}

// mathFunction returns how to write a call of a function that the replacement of package
// math leaves to the translator.
func mathFunction(name string) (string, bool) {
	for _, known := range [...]struct{ name, format string }{
		{"toBits", "%s"},
		{"fromBits", "%s"},
		{"isNegative", "%s[5] >= 2048"},
		{"inner_sqrt", "FloatSqrt(%s)"},
		{"inner_trunc", "FloatTrunc(%s)"},
		{"inner_mod", "FloatMod(%s, %s)"},
		{"fraction", "FloatFraction(%s)"},
		{"power", "FloatPower(%s)"},
		{"scale", "FloatScale(%s, %s)"},
	} {
		if known.name == name {
			return known.format, true
		}
	}

	return "", false
}

// callMath translates the call of such a function.
func (c *compiler) callMath(cur *run, call *ssa.Call, name string) (string, bool) {
	format, ok := mathFunction(name)
	if !ok {
		return "", false
	}

	if format == "%s" && !c.uses.wide { // the bits are a wide integer
		panic(errTooLarge)
	}

	args := make([]any, len(call.Call.Args))
	for index, arg := range call.Call.Args {
		args[index] = c.operand(cur, arg, c.pos(call))
		if isInt(arg.Type()) && index > 0 {
			args[index] = c.count(cur, arg, c.pos(call))
		}
	}

	text := c.uses.float(format, args...)
	if name == "power" {
		text = c.fromInt(text)
	}

	return c.bind(cur, call, text), true
}
