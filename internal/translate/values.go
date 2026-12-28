package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// maxTLCInt is the largest integer TLC can represent. TLC stops with an error
// when a result is out of range, so a larger Go value is never wrong silently.
// Then the model is translated again, with wide integers.
const maxTLCInt = 1<<31 - 1

func isBool(typ types.Type) bool { return isBasic(typ, types.IsBoolean) }

// isInt reports whether values of type typ are integers in models too.
func isInt(typ types.Type) bool { return isNumber(typ) && !isDuration(typ) }

func isNumber(typ types.Type) bool { return isBasic(typ, types.IsInteger) }

func isPointer(typ types.Type) bool {
	_, ok := typ.Underlying().(*types.Pointer)

	return ok
}

func isUnsafePointer(typ types.Type) bool {
	basic, ok := typ.Underlying().(*types.Basic)

	return ok && basic.Kind() == types.UnsafePointer
}

func isChan(typ types.Type) bool {
	_, ok := typ.Underlying().(*types.Chan)

	return ok
}

func isString(typ types.Type) bool { return isBasic(typ, types.IsString) }

func isBasic(typ types.Type, info types.BasicInfo) bool {
	basic, ok := typ.Underlying().(*types.Basic)

	return ok && basic.Info()&info != 0
}

func isFunc(typ types.Type) bool {
	_, ok := typ.Underlying().(*types.Signature)

	return ok
}

func isMutex(typ types.Type) bool     { return isSync(typ, "Mutex") }
func isRWMutex(typ types.Type) bool   { return isSync(typ, "RWMutex") }
func isOnce(typ types.Type) bool      { return isSync(typ, "Once") }
func isPool(typ types.Type) bool      { return isSync(typ, "Pool") }
func isCond(typ types.Type) bool      { return isSync(typ, "Cond") }
func isSyncMap(typ types.Type) bool   { return isSync(typ, "Map") }
func isWaitGroup(typ types.Type) bool { return isSync(typ, "WaitGroup") }

func isSync(typ types.Type, name string) bool { return isNamed(typ, pathSync, name) }

func (c *compiler) literal(known *ssa.Const, pos token.Pos) string {
	c.checkCopy(known, pos)

	switch typ := known.Type(); {
	case known.Value == nil: // nil, or the zero value of a struct
		return zeroValue(typ)
	case isBool(typ):
		return boolean(constant.BoolVal(known.Value))
	case isString(typ):
		return quote(constant.StringVal(known.Value))
	case isDuration(typ):
		duration, ok := durationLiteral(known)
		if !ok {
			c.unsupportedf(pos, "the constant %s: durations are limited to 68 years", known.Value)
		}

		return duration
	case isFloat(typ):
		return floatLiteral(known.Value, typ)
	case c.wide(typ):
		return wideLiteral(known.Value)
	default:
		return intLiteral(known.Value)
	}
}

// intLiteral returns known as an integer of TLA+. If it is too large for that, the
// model needs wide integers.
func intLiteral(known constant.Value) string {
	num, exact := constant.Int64Val(constant.ToInt(known))
	if !exact || num > maxTLCInt || num < -maxTLCInt {
		panic(errTooLarge)
	}

	if num < 0 {
		return fmt.Sprintf("(%d)", num)
	}

	return strconv.FormatInt(num, decimal)
}

// isBetween reports whether val is known to be an integer from low to high. Not
// all such values are constants in Go, so its compiler may not have checked it.
func isBetween(val ssa.Value, low, high int64) bool {
	known, ok := val.(*ssa.Const)
	if !ok || known.Value == nil {
		return false
	}

	num, exact := constant.Int64Val(constant.ToInt(known.Value))

	return exact && low <= num && num <= high
}

// wrap makes an integer result behave like Go's type typ. Narrow types wrap
// around exactly. Wider ones cannot wrap within TLC's integers, so there the
// check stops with an error instead of going on with a wrong value.
func wrap(typ types.Type, expr string) string {
	if name := narrowType(typ); name != "" {
		return name + "(" + expr + ")"
	}

	if isUnsigned(typ) {
		return "Unsigned(" + expr + ")"
	}

	return expr
}

// RangeError is in TLC's output when an unsigned integer would have wrapped.
const RangeError = "tla-go: unsigned integer out of range"

const intOperators = `Int8(x) == ((x + 128) % 256) - 128
Int16(x) == ((x + 32768) % 65536) - 32768
Uint8(x) == x % 256
Uint16(x) == x % 65536
\* Go rounds a quotient toward zero, and TLA+ rounds it down.
Quo(x, y) ==
  LET n == (IF x < 0 THEN 0 - x ELSE x) \div (IF y < 0 THEN 0 - y ELSE y)
  IN IF (x < 0) = (y < 0) THEN n ELSE 0 - n
Rem(x, y) ==
  LET d == IF y < 0 THEN 0 - y ELSE y
  IN IF x < 0 THEN 0 - ((0 - x) % d) ELSE x % d
Unsigned(x) == IF x >= 0 THEN x ELSE Assert(FALSE, "` + RangeError + `")
`

// isExtreme reports whether call is of min or max.
func isExtreme(call *ssa.CallCommon) bool {
	b, ok := call.Value.(*ssa.Builtin)

	return ok && (b.Name() == "min" || b.Name() == "max")
}

// sizeIn returns the value of a call of unsafe.Sizeof or unsafe.Alignof, if it is one that
// is supported. It is not a constant if the type of the argument has type parameters.
func sizeIn(call *ssa.CallCommon) (int64, bool) {
	builtin, ok := call.Value.(*ssa.Builtin)
	if !ok {
		return 0, false
	}

	sizes := types.SizesFor("gc", "amd64")

	switch builtin.Name() {
	case "Sizeof":
		return sizes.Sizeof(call.Args[0].Type()), true
	case "Alignof":
		return sizes.Alignof(call.Args[0].Type()), true
	default:
		return 0, false
	}
}

// extreme returns the value of a call of min or max, and the text that it needs
// before it.
func (c *compiler) extreme(cur *run, call *ssa.Call) (string, string) {
	typ, pos := call.Type(), c.pos(call)

	name := call.Call.Value.Name()
	if !isReal(typ) && !isString(typ) {
		c.unsupportedf(pos, "the builtin %s with %s", name, typ)
	}

	oper := token.LSS
	if name == "max" {
		oper = token.GTR
	}

	var bounds strings.Builder

	best := c.operand(cur, call.Call.Args[0], pos)
	for _, arg := range call.Call.Args[1:] {
		val := c.operand(cur, arg, pos)

		var bound string

		if isFloat(typ) {
			bound, best = cur.let(c.name(call), c.uses.extremeOfFloats(name, val, best))
		} else {
			better := c.operate(oper, typ, types.Typ[types.Bool], pos, val, best)
			bound, best = cur.let(c.name(call), fmt.Sprintf("IF %s THEN %s ELSE %s", better, val, best))
		}

		bounds.WriteString(bound)
	}

	return bounds.String(), best
}

// operate returns the value of left oper right, where both have type typ.
func (c *compiler) operate(oper token.Token, typ, result types.Type, pos token.Pos, left, right string) string {
	c.checkType(typ, pos)

	if isSlice(typ) { // one of them is nil
		left, right = left+"[1]", right+"[1]"
	}

	if text, ok := c.operateOn(oper, typ, left, right); ok {
		return text
	}

	if !isNumber(typ) && oper != token.EQL && oper != token.NEQ {
		c.unsupportedf(pos, "the %s operator on %s", oper, typ)
	}

	format := [...]string{
		token.EQL: "(%s = %s)", token.NEQ: "(%s # %s)", token.LSS: "(%s < %s)", token.LEQ: "(%s <= %s)",
		token.GTR: "(%s > %s)", token.GEQ: "(%s >= %s)",
		token.ADD: "(%s + %s)", token.SUB: "(%s - %s)", token.MUL: "(%s * %s)",
		token.QUO: "Quo(%s, %s)", token.REM: "Rem(%s, %s)",
	}[oper]
	if format == "" {
		c.unsupportedf(pos, "the %s operator", oper)
	}

	text := fmt.Sprintf(format, left, right)
	if isComparison(oper) || oper == token.REM { // which always fits
		return text
	}

	return wrap(result, text)
}

// operateOn does the same for types whose values are not integers in TLA+, and for
// the bit operators.
func (c *compiler) operateOn(oper token.Token, typ types.Type, left, right string) (string, bool) {
	if text, ok := c.uses.floatOp(oper, typ, left, right); ok {
		return text, true
	}

	switch {
	case isNumber(typ) && isBitOp(oper):
		return c.bitOp(oper, typ, left, right), true
	case isDuration(typ):
		return durationOp(oper, left, right)
	case isString(typ) && oper == token.ADD:
		return fmt.Sprintf("(%s \\o %s)", left, right), true
	case isString(typ):
		return compare(oper, left, right, func(small, large string) string {
			return c.text("TextLess(%s, %s)", small, large)
		})
	case c.wide(typ):
		return wideOp(oper, typ, left, right)
	default:
		return "", false
	}
}

// compare translates a comparison of values that TLA+ has no order for, given how
// to say that one is less than another.
func compare(oper token.Token, left, right string, less func(small, large string) string) (string, bool) {
	small, large := left, right
	if oper == token.GTR || oper == token.LEQ {
		small, large = right, left
	}

	switch {
	case !isComparison(oper):
		return "", false
	case oper == token.EQL:
		return fmt.Sprintf("(%s = %s)", left, right), true
	case oper == token.NEQ:
		return fmt.Sprintf("(%s # %s)", left, right), true
	case oper == token.LEQ || oper == token.GEQ:
		return "~" + less(small, large), true
	default:
		return less(small, large), true
	}
}

// lastBinary is the binary operator of Go that comes last in package token.
const lastBinary = token.GEQ
