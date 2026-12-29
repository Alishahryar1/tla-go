package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"
)

// In Go, == can tell apart two values of time.Time that are the same moment, by their
// time zones for example. The model has no such differences. So the check stops if a
// program compares two times with it, also if they are in interfaces.

// boxesTimes reports whether an interface can hold a value with a time in it.
func (u *usage) boxesTimes() bool {
	for index, typ := range u.types {
		if u.isBoxed(index+1) && hasTime(typ) {
			return true
		}
	}

	return false
}

// withTime returns when the value expr of type typ has a time in it: any of these holds.
func (u *usage) withTime(typ types.Type, expr string) []string {
	if !anyCell(typ, types.IsInterface) && !anyCell(typ, isMoment) || !u.boxesTimes() {
		return nil
	}

	var conds []string

	for _, part := range partsOf(typ, expr) {
		switch {
		case isMoment(part.typ):
			conds = append(conds, tlaTrue)
		case types.IsInterface(part.typ):
			conds = append(conds, "HoldsTime("+part.expr+")")
		}
	}

	return conds
}

// timeOperator defines when an interface value has a time in it.
func (u *usage) timeOperator() string {
	if !u.boxesTimes() {
		return ""
	}

	var cases strings.Builder

	for index, typ := range u.types {
		if !u.isBoxed(index + 1) {
			continue
		}

		if conds := u.withTime(typ, "x[2]"); len(conds) > 0 {
			fmt.Fprintf(&cases, "x[1] = %d -> %s\n    [] ", index+1, strings.Join(conds, " \\/ "))
		}
	}

	return "\\* Whether interface value x has a time.Time in it.\n" +
		"RECURSIVE HoldsTime(_)\nHoldsTime(x) ==\n  CASE " + cases.String() + "OTHER -> FALSE\n\n"
}

// sameTimes returns text that stops the check if left and right, both of type typ, are
// compared and that may compare times.
func (c *compiler) sameTimes(cur *run, typ types.Type, pos token.Pos, left, right string) string {
	lefts, rights := c.uses.withTime(typ, left), c.uses.withTime(typ, right)
	if len(lefts) == 0 { // the error below takes long to make
		return ""
	}

	both := make([]string, len(lefts))
	for i := range lefts {
		both[i] = "(" + lefts[i] + " /\\ " + rights[i] + ")"
	}

	return c.refuseIf(cur, both, c.unsupportedError(pos, "comparing interfaces that hold a time.Time"))
}

// refuseIf returns text that stops the check because of why if any of conds holds.
func (c *compiler) refuseIf(cur *run, conds []string, why *UnsupportedError) string {
	if len(conds) == 0 {
		return ""
	}

	return fmt.Sprintf("IF %s THEN %s ELSE\n", strings.Join(conds, " \\/ "), c.refuse(cur, why))
}
