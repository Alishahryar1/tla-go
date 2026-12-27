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

func isBool(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

// isInt reports whether values of type t are integers in models too.
func isInt(t types.Type) bool { return isNumber(t) && !isDuration(t) }

func isNumber(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

func isPointer(t types.Type) bool {
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

func isChan(t types.Type) bool {
	_, ok := t.Underlying().(*types.Chan)
	return ok
}

func isString(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

func isFunc(t types.Type) bool {
	_, ok := t.Underlying().(*types.Signature)
	return ok
}

func isMutex(t types.Type) bool     { return isSync(t, "Mutex") }
func isRWMutex(t types.Type) bool   { return isSync(t, "RWMutex") }
func isOnce(t types.Type) bool      { return isSync(t, "Once") }
func isPool(t types.Type) bool      { return isSync(t, "Pool") }
func isCond(t types.Type) bool      { return isSync(t, "Cond") }
func isSyncMap(t types.Type) bool   { return isSync(t, "Map") }
func isWaitGroup(t types.Type) bool { return isSync(t, "WaitGroup") }

func isSync(t types.Type, name string) bool {
	n, ok := types.Unalias(t).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "sync" && n.Obj().Name() == name
}

func (c *compiler) literal(k *ssa.Const, pos token.Pos) string {
	c.checkCopy(k, pos)
	if k.Value == nil { // nil, or the zero value of a struct
		return zeroValue(k.Type())
	}
	if isBool(k.Type()) {
		if constant.BoolVal(k.Value) {
			return "TRUE"
		}
		return "FALSE"
	}
	if isString(k.Type()) {
		return quote(constant.StringVal(k.Value))
	}
	if isDuration(k.Type()) {
		d, ok := durationLiteral(k)
		if !ok {
			c.unsupported(pos, "the constant %s: durations are limited to 68 years", k.Value)
		}
		return d
	}
	if c.wide(k.Type()) {
		return wideLiteral(k.Value)
	}
	n, exact := constant.Int64Val(constant.ToInt(k.Value))
	if !exact || n > maxTLCInt || n < -maxTLCInt {
		panic(errTooLarge)
	}
	if n < 0 {
		return fmt.Sprintf("(%d)", n)
	}
	return fmt.Sprint(n)
}

// isBetween reports whether v is known to be an integer from low to high. Not
// all such values are constants in Go, so its compiler may not have checked it.
func isBetween(v ssa.Value, low, high int64) bool {
	k, ok := v.(*ssa.Const)
	if !ok || k.Value == nil {
		return false
	}
	n, exact := constant.Int64Val(constant.ToInt(k.Value))
	return exact && low <= n && n <= high
}

// quote returns s as a TLA+ string. TLA+ strings hold only ASCII text, so other
// bytes, and backslashes, are written as escape sequences within the string.
// Strings that differ stay different.
func quote(s string) string {
	var b strings.Builder
	for _, ch := range []byte(s) {
		switch {
		case ch == '\\':
			b.WriteString(`\\\\`)
		case ch == '"':
			b.WriteString(`\"`)
		case ch < ' ' || ch > '~':
			fmt.Fprintf(&b, `\\x%02x`, ch)
		default:
			b.WriteByte(ch)
		}
	}
	return `"` + b.String() + `"`
}

// unquote undoes quote, given the value of the TLA+ string.
func unquote(s string) string {
	out, err := strconv.Unquote(`"` + strings.ReplaceAll(s, `"`, `\"`) + `"`)
	if err != nil {
		return s
	}
	return out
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
\* Go rounds a quotient toward zero, and TLA+ rounds it down.
Quo(x, y) ==
  LET n == (IF x < 0 THEN 0 - x ELSE x) \div (IF y < 0 THEN 0 - y ELSE y)
  IN IF (x < 0) = (y < 0) THEN n ELSE 0 - n
Rem(x, y) ==
  LET d == IF y < 0 THEN 0 - y ELSE y
  IN IF x < 0 THEN 0 - ((0 - x) % d) ELSE x % d
Unsigned(x) == IF x >= 0 THEN x ELSE Assert(FALSE, "` + RangeError + `")
`

var arithmetic = map[token.Token]string{token.ADD: "+", token.SUB: "-", token.MUL: "*"}

var comparison = map[token.Token]string{
	token.EQL: "=", token.NEQ: "#", token.LSS: "<", token.LEQ: "<=", token.GTR: ">", token.GEQ: ">=",
}

func (c *compiler) binOp(in *ssa.BinOp, x, y string) string {
	return c.operate(in.Op, in.X.Type(), in.Type(), c.pos(in), x, y)
}

// isExtreme reports whether call is of min or max.
func isExtreme(call *ssa.CallCommon) bool {
	b, ok := call.Value.(*ssa.Builtin)
	return ok && (b.Name() == "min" || b.Name() == "max")
}

// extreme returns the value of a call of min or max, and the text that it needs
// before it.
func (c *compiler) extreme(r *run, in *ssa.Call) (text, best string) {
	t, pos := in.Type(), c.pos(in)
	name := in.Call.Value.Name()
	if !isNumber(t) {
		c.unsupported(pos, "the builtin %s with %s", name, t)
	}
	op := map[string]token.Token{"min": token.LSS, "max": token.GTR}[name]
	best = c.operand(r, in.Call.Args[0], pos)
	for _, a := range in.Call.Args[1:] {
		x := c.operand(r, a, pos)
		var bound string
		bound, best = r.let(c.name(in), fmt.Sprintf("IF %s THEN %s ELSE %s", c.operate(op, t, types.Typ[types.Bool], pos, x, best), x, best))
		text += bound
	}
	return text, best
}

// operate returns the value of x op y, where both have type t.
func (c *compiler) operate(op token.Token, t, result types.Type, pos token.Pos, x, y string) string {
	c.checkType(t, pos)
	if isSlice(t) { // one of them is nil
		x, y = x+"[1]", y+"[1]"
	}
	if text, ok := c.bitOp(op, t, x, y); isNumber(t) && ok {
		return text
	}
	if isDuration(t) {
		if text, ok := durationOp(op, x, y); ok {
			return text
		}
	}
	if isString(t) && op == token.ADD {
		return fmt.Sprintf("(%s \\o %s)", x, y)
	}
	if !isNumber(t) && op != token.EQL && op != token.NEQ {
		c.unsupported(pos, "the %s operator on %s", op, t)
	}
	if c.wide(t) {
		if text, ok := wideOp(op, t, x, y); ok {
			return text
		}
	}
	if op, ok := comparison[op]; ok {
		return fmt.Sprintf("(%s %s %s)", x, op, y)
	}
	if op, ok := arithmetic[op]; ok {
		return wrap(result, fmt.Sprintf("(%s %s %s)", x, op, y))
	}
	if op == token.QUO {
		return wrap(result, fmt.Sprintf("Quo(%s, %s)", x, y))
	}
	if op == token.REM {
		return fmt.Sprintf("Rem(%s, %s)", x, y)
	}
	c.unsupported(pos, "the %s operator", op)
	return ""
}
