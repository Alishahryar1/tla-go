package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/Alishahryar1/tla-go/internal/tlc"
)

// drawStep is the step that draws a random number of any size.
const drawStep = "atomicDraw"

// pickText is what reports call the others.
const pickText = "pick a random number"

// isRandom reports whether function is in the replacement of a package of random numbers.
func isRandom(function *ssa.Function) bool {
	return function.Pkg != nil &&
		slices.Contains([]string{shimPath + pathRand, shimPath + pathRandV2, shimPath + pathCrypto}, function.Pkg.Pkg.Path())
}

// randomCall translates a call of one of the functions that these replacements leave to
// the translator.
func (c *compiler) randomCall(cur *run, call *ssa.Call, name string) (string, bool) {
	switch name {
	case "randOf":
		return c.bind(cur, call, c.operand(cur, call.Call.Args[0], c.pos(call))), true
	case "calculates":
		cur.top().env[call] = boolean(c.uses.random)

		return "", true
	case "picked", "pickedFloat":
		c.onlyInSteps(cur, c.pos(call))

		return c.bind(cur, call, "pick"), true
	case "pickedWay":
		c.onlyInSteps(cur, c.pos(call))

		return c.bind(cur, call, c.fromInt("pick")), true
	default:
		return "", false
	}
}

// randomPicks returns the set of what call, a step that picks a random number, chooses
// from.
func (c *compiler) randomPicks(cur *run, call *ssa.Call) string {
	args := call.Call.Args

	switch call.Call.StaticCallee().Name() {
	case "atomicPick":
		return fmt.Sprintf("{%s : way \\in 0..(%s - 1)}", c.fromInt("way"), c.count(cur, args[0], c.pos(call)))
	case drawStep:
		return fmt.Sprintf("0..(%s - 1)", c.count(cur, args[0], c.pos(call)))
	default:
		vals := make([]string, len(args))
		for i, arg := range args {
			vals[i] = c.operand(cur, arg, c.pos(call))
		}

		return "{" + strings.Join(vals, ", ") + "}"
	}
}

// describeRandom notes if call, the step at place, picks a random number, and how to
// show it, unless the step picks only a part of the number.
func (c *compiler) describeRandom(place *point, call ssa.CallInstruction) {
	callee := call.Common().StaticCallee()
	place.random = isRandom(callee)

	if place.random && callee.Name() != drawStep {
		typ := call.Value().Type()
		place.key = func(mem Memory, val tlc.Value) string { return c.uses.formatValue(mem, val, typ, 0) }
	} else if place.random {
		place.key = nil
	}
}

// picked shows the random number that a step from p picked, if it is known.
func (p Point) picked(mem Memory, which tlc.Value) string {
	if p.key == nil {
		return ""
	}

	return ": " + p.key(mem, which)
}

// shimWrite returns what a write in a replacement does that others may notice.
func shimWrite(function *ssa.Function) string {
	if isRandom(function) {
		return "use a generator of random numbers"
	}

	switch {
	case inPackage(function, shimPath+pathSignal):
		return ""
	case inPackage(function, shimPath+pathRuntime):
		return "write what package runtime returns"
	default:
		return "write the target of errors.As"
	}
}

// checkRandom notes if the program may calculate with the result of call, if that is a
// random number of any size.
func (c *compiler) checkRandom(call *ssa.Call) {
	if !isShim(call.Parent()) && drawsAnySize(call.Common()) && !servesAsName(call) {
		c.uses.random = true
	}
}

// drawsAnySize reports whether call returns a random number that has no limit.
func drawsAnySize(call *ssa.CallCommon) bool {
	var pkg *types.Package

	name := ""

	if call.IsInvoke() {
		name, pkg = call.Method.Name(), call.Method.Pkg()
	} else if function := call.StaticCallee(); function != nil && function.Object() != nil {
		name, pkg = function.Name(), function.Object().Pkg()
	}

	return pkg != nil && slices.Contains([]string{pathRand, pathRandV2}, pkg.Path()) && slices.Contains([]string{
		"Int", "Int31", "Int32", "Int63", "Int64", "Uint", "Uint32", "Uint64", "Read",
	}, name)
}

// servesAsName reports whether the program does nothing with num but compare it with
// other variables or use it as a key of a map, so that one number is as good as another.
func servesAsName(num ssa.Value) bool {
	return !slices.ContainsFunc(*num.Referrers(), func(user ssa.Instruction) bool {
		switch user := user.(type) {
		case *ssa.DebugRef:
			return false
		case *ssa.Convert:
			return !isInt(user.Type()) || !servesAsName(user)
		case *ssa.ChangeType:
			return !servesAsName(user)
		case *ssa.BinOp:
			return !comparesNames(user)
		default:
			return !isKey(num, user)
		}
	})
}

// comparesNames reports whether oper tells if two values that are not constant are equal.
func comparesNames(oper *ssa.BinOp) bool {
	return (oper.Op == token.EQL || oper.Op == token.NEQ) && !isConst(oper.X) && !isConst(oper.Y)
}

// isKey reports whether user uses num only as a key of a map.
func isKey(num ssa.Value, user ssa.Instruction) bool {
	switch user := user.(type) {
	case *ssa.Lookup:
		return user.X != num
	case *ssa.MapUpdate:
		return user.Value != num
	default:
		return false
	}
}
