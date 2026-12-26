package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// maxTLCInt is the largest integer TLC can represent. TLC stops with an error
// when a result is out of range, so a larger Go value is never wrong silently.
const maxTLCInt = 1<<31 - 1

func isBool(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

func isInt(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

func isMutex(t types.Type) bool {
	n, ok := types.Unalias(t).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "sync" && n.Obj().Name() == "Mutex"
}

// checkType fails unless values of type t can be held in a local variable.
func (c *compiler) checkType(t types.Type, pos token.Pos) {
	if !isInt(t) && !isBool(t) {
		c.unsupported(pos, "values of type %s", t)
	}
}

func (c *compiler) literal(k *ssa.Const, pos token.Pos) string {
	c.checkType(k.Type(), pos)
	if isBool(k.Type()) {
		if constant.BoolVal(k.Value) {
			return "TRUE"
		}
		return "FALSE"
	}
	n, exact := constant.Int64Val(constant.ToInt(k.Value))
	if !exact || n > maxTLCInt || n < -maxTLCInt {
		c.unsupported(pos, "the constant %s: integers are limited to ±%d", k.Value, maxTLCInt)
	}
	if n < 0 {
		return fmt.Sprintf("(%d)", n)
	}
	return fmt.Sprint(n)
}

// zero returns the zero value for a function's results.
func (c *compiler) zero(results *types.Tuple) string {
	one := func(t types.Type) string {
		if isBool(t) {
			return "FALSE"
		}
		return "0"
	}
	if results.Len() == 1 {
		return one(results.At(0).Type())
	}
	var vals []string
	for v := range results.Variables() {
		vals = append(vals, one(v.Type()))
	}
	return tuple(vals)
}

// wrap makes an integer result behave like Go's type t. Narrow types wrap
// around exactly. Wider ones cannot wrap within TLC's integers, so there the
// check stops with an error instead of going on with a wrong value.
func wrap(t types.Type, expr string) string {
	switch t.Underlying().(*types.Basic).Kind() {
	case types.Int8:
		return "Int8(" + expr + ")"
	case types.Int16:
		return "Int16(" + expr + ")"
	case types.Uint8:
		return "Uint8(" + expr + ")"
	case types.Uint16:
		return "Uint16(" + expr + ")"
	case types.Uint, types.Uint32, types.Uint64, types.Uintptr:
		return "Unsigned(" + expr + ")"
	default:
		return expr
	}
}

// RangeError is in TLC's output when an unsigned integer would have wrapped.
const RangeError = "tla-go: unsigned integer out of range"

const intOperators = `Int8(x) == ((x + 128) % 256) - 128
Int16(x) == ((x + 32768) % 65536) - 32768
Uint8(x) == x % 256
Uint16(x) == x % 65536
Unsigned(x) == IF x >= 0 THEN x ELSE Assert(FALSE, "` + RangeError + `")
`

var arithmetic = map[token.Token]string{token.ADD: "+", token.SUB: "-", token.MUL: "*"}

var comparison = map[token.Token]string{
	token.EQL: "=", token.NEQ: "#", token.LSS: "<", token.LEQ: "<=", token.GTR: ">", token.GEQ: ">=",
}

func (c *compiler) binOp(in *ssa.BinOp, x, y string) string {
	c.checkType(in.X.Type(), c.pos(in))
	if op, ok := comparison[in.Op]; ok {
		return fmt.Sprintf("(%s %s %s)", x, op, y)
	}
	if op, ok := arithmetic[in.Op]; ok {
		return wrap(in.Type(), fmt.Sprintf("(%s %s %s)", x, op, y))
	}
	c.unsupported(c.pos(in), "the %s operator", in.Op)
	return ""
}
