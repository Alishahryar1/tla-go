package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The functions of package unsafe on slices and texts work on addresses, which a model has too.
// unsafeCall changes those on texts, so that they work on slices of bytes, and copy them.
//
// In Go, such a text shares the bytes, so it changes with them. A program must not do that,
// but a model with a copy would not notice. So it keeps in mind which bytes texts share, and
// the check stops with an error if the program changes them.

// sharedOperators define what a model does with them. The variable at address SharedBytes has
// the address and the number of each.
const sharedOperators = `ShareBytes(m, addr, n) ==
  IF n = 0 THEN m ELSE [m EXCEPT ![1][SharedBytes] = @ \cup {<<addr, n>>}]
AreShared(m, addr, n) ==
  n > 0 /\ \E bytes \in m[1][SharedBytes] : bytes[1] < addr + n /\ addr < bytes[1] + bytes[2]
`

// callUnsafe translates the call of such a function, if it is one.
func (c *compiler) callUnsafe(cur *run, here spot, call *ssa.Call) (string, bool) {
	name, args, pos := call.Call.Value.Name(), call.Call.Args, c.pos(call)

	switch name {
	case unsafeSliceData:
		return c.bind(cur, call, c.operand(cur, args[0], pos)+"[1]"), true
	case unsafeStringData:
		bytes := c.operand(cur, args[0], pos)

		return c.shareBytes(cur, bytes+"[1]", bytes+"[2]") + c.bind(cur, call, bytes+"[1]"), true
	case unsafeSlice, unsafeString:
		if len(args) == 1 { // see viewTexts
			bytes := c.operand(cur, args[0], pos)

			return c.shareBytes(cur, bytes+"[1]", bytes+"[2]") + c.bind(cur, call, bytes), true
		}

		addr, num := c.operand(cur, args[0], pos), c.count(cur, args[1], pos)
		text := c.must(cur, here, "0 <= "+num, "unsafe."+name+": len out of range") +
			c.must(cur, here, addr+" # 0 \\/ "+num+" = 0", "unsafe."+name+": ptr is nil and len is not zero")

		if name == unsafeString {
			text += c.shareBytes(cur, addr, num)
		}

		return text + c.bind(cur, call, fmt.Sprintf("<<%s, %s, %s>>", addr, num, num)), true
	default:
		return "", false
	}
}

// shareBytes notes that a text shares the num bytes at addr.
func (c *compiler) shareBytes(cur *run, addr, num string) string {
	c.uses.shared = true

	return cur.setMem(fmt.Sprintf("ShareBytes(%s, %s, %s)", cur.mem, addr, num))
}

// checkShared returns text that stops the check if the program changes bytes that a text
// shares. It writes num values of type typ to addr if all conds hold. The rest of the step
// must follow.
func (c *compiler) checkShared(cur *run, pos token.Pos, typ types.Type, addr, num string, conds ...string) string {
	if !c.uses.shared || !anyCell(typ, isByte) {
		return ""
	}

	conds = append(conds, fmt.Sprintf("AreShared(%s, %s, (%s) * %d)", cur.mem, addr, num, size(typ)))
	why := &UnsupportedError{c.pkg.fset.Position(pos), "changing bytes that a string of package unsafe shares"}

	return fmt.Sprintf("IF %s\nTHEN %s\nELSE ", strings.Join(conds, " /\\ "), c.refuse(cur, why))
}

// convertUnsafe translates a conversion to or from an unsafe pointer, see layouts.go. An address is
// a number only for the system, as nothing else would do the same with it as in Go.
func (c *compiler) convertUnsafe(cur *run, inst *ssa.Convert) (string, bool) {
	from, target := inst.X.Type(), inst.Type()

	switch {
	case isUnsafePointer(target) && isPointer(from):
		return c.bind(cur, inst, c.toUnsafe(cur, inst)), true
	case isUnsafePointer(from) && isPointer(target):
		return c.fromUnsafe(cur, inst), true
	case isUnsafePointer(from) && isInt(target) && c.onlyForSystem(inst):
		return c.bind(cur, inst, c.fromInt("1")), true
	default:
		return "", false
	}
}

// onlyForSystem reports whether val is only an argument of system calls.
func (c *compiler) onlyForSystem(val ssa.Value) bool {
	return !slices.ContainsFunc(*val.Referrers(), func(use ssa.Instruction) bool {
		if isDebug(use) {
			return false
		}

		call, ok := use.(*ssa.Call)
		if !ok {
			return true
		}

		function, _ := c.pkg.callee(&call.Call)

		return function == nil || !isShim(function) || function.Pkg.Pkg.Path() != shimPath+pathSyscall
	})
}
