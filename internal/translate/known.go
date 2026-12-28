package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Much of what a step tests is known without running it: whether the error that a function
// returned there is nil, for example, or which method an interface has. The code for the
// other outcomes is left out, so that TLC has less to read and to go through. For that, a
// run notes the parts of the tuples, interfaces and functions that its code puts together.

const (
	numberText = `(?:\d+|\(-\d+\))`
	pairText   = `<<(?:` + numberText + `(?:, ` + numberText + `)*)?>>`
	valueText  = `(?:` + numberText + `|` + pairText + `|TRUE|FALSE|` + quotedText + `)`
	quotedText = `"(?:[^"\\]|\\.)*"`

	// maxSimple is the longest text to repeat instead of giving it a name.
	maxSimple = 40
)

var (
	// knownValue matches values. Those of one type are equal only if they have the same text.
	knownValue = regexp.MustCompile(`^(?:` + valueText + `|<<` + valueText + `(?:, ` + valueText + `)*>>)$`)
	quoted     = regexp.MustCompile(quotedText)
	namedValue = regexp.MustCompile(`^(?:[A-Za-z_]\w*|f\.\w+)$`)
)

// withoutText returns expr with all text in it empty, since that can look like anything.
func withoutText(expr string) string { return quoted.ReplaceAllLiteralString(expr, `""`) }

// isSimple reports whether expr is a name or a short value, which needs no other name.
func isSimple(expr string) bool {
	return len(expr) <= maxSimple && (namedValue.MatchString(expr) || knownValue.MatchString(expr))
}

// assemble returns a tuple of vals and notes what these are.
func (r *run) assemble(vals []string) string {
	text := tuple(vals)
	r.parts[text] = vals

	return text
}

// part returns the value at index, from 1, in the tuple expr.
func (r *run) part(expr string, index int) string {
	if parts := r.parts[expr]; index <= len(parts) && isSimple(parts[index-1]) {
		return parts[index-1]
	}

	return fmt.Sprintf("%s[%d]", expr, index)
}

// kindOf returns the number of the type or function in an interface or function value,
// which is 0 for nil, if it is known.
func (r *run) kindOf(expr string) (int, bool) {
	if expr == nilInterface || expr == nilFunc {
		return 0, true
	}

	kind, err := strconv.Atoi(r.part(expr, 1))

	return kind, err == nil
}

// operateKnown translates inst if both sides are known, or if it compares with nil.
func (r *run) operateKnown(inst *ssa.BinOp, left, right string) (string, bool) {
	typ := inst.X.Type()

	switch {
	case inst.Op == token.ADD && isString(typ) && isText(left) && isText(right):
		return left[:len(left)-1] + right[1:], true
	case inst.Op == token.EQL || inst.Op == token.NEQ:
		return r.compareKnown(inst, left, right)
	default:
		return "", false
	}
}

// hasOneText reports whether each value of type typ has only one text when it is known.
func hasOneText(typ types.Type) bool {
	return isBasic(typ, types.IsInteger|types.IsString|types.IsBoolean)
}

// isText reports whether expr is a string that is known.
func isText(expr string) bool { return strings.HasPrefix(expr, `"`) && knownValue.MatchString(expr) }

func (r *run) compareKnown(inst *ssa.BinOp, left, right string) (string, bool) {
	typ, equals := inst.X.Type(), inst.Op == token.EQL

	if types.IsInterface(typ) {
		return r.compareInterfaces(equals, left, right)
	}

	if !isPointer(typ) && !hasOneText(typ) || !knownValue.MatchString(left) || !knownValue.MatchString(right) {
		return "", false
	}

	return boolean((left == right) == equals), true
}

func (r *run) compareInterfaces(equals bool, left, right string) (string, bool) {
	first, isFirst := r.kindOf(left)
	second, isSecond := r.kindOf(right)

	switch {
	case isFirst && isSecond && (first != second || first == 0):
		return boolean((first == second) == equals), true
	case isFirst && first == 0:
		left = right
	case !isSecond || second != 0:
		return "", false
	}

	if equals {
		return "(" + left + "[1] = 0)", true
	}

	return "(" + left + "[1] # 0)", true
}

// assertKnown translates x.(T) if the type of x, whose value is expr, is known. It does so
// only if x has type T unless the result says whether it has.
func (c *compiler) assertKnown(cur *run, inst *ssa.TypeAssert, expr string) (string, bool) {
	kind, known := cur.kindOf(expr)
	if !known {
		return "", false
	}

	var (
		typ   = inst.AssertedType
		val   string
		holds bool
	)

	if types.IsInterface(typ) {
		val, holds = expr, slices.Contains(c.uses.implementers(typ), kind)
	} else {
		val, holds = cur.part(expr, valuePart), kind == c.uses.typeNumber(typ)
	}

	switch {
	case !inst.CommaOk:
		return val, holds
	case !holds:
		val = zeroValue(typ)
	}

	return cur.assemble([]string{val, boolean(holds)}), true
}

// valuePart is where the value is in an interface.
const valuePart = 2

// narrow returns the ones of targets that callee can stand for.
func (r *run) narrow(targets []target, callee string) []target {
	kind, known := r.kindOf(callee)
	index := slices.IndexFunc(targets, func(other target) bool { return other.number == kind })

	if !known || index < 0 {
		return targets
	}

	return targets[index : index+1]
}

// not returns the opposite of a truth value.
func not(expr string) string {
	switch expr {
	case tlaTrue:
		return tlaFalse
	case tlaFalse:
		return tlaTrue
	default:
		return "~" + expr
	}
}
