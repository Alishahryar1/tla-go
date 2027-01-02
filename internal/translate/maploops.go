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

// A loop over a map with n entries has n! orders, and even if they all lead to the same result,
// TLC gets to 2^n states on the way. Packages often fill one map from another so when they are
// initialized, and these can have hundreds of entries. So if the order cannot matter, TLC tries
// only one. That is so if the rounds commute:
//
//   - They do nothing but change maps and add to integers, and the loop has no other way out.
//   - No round uses what another one has changed.
//   - Rounds that set the same key of a map give it the same value.
//
// The code does not tell the last one. TLC finds out: it stops if a round sets a key that the map
// has with another value, or changes the map that the loop is over. The next translation then has
// every order for that loop. That is what a dynamic partial order reduction does too: it takes one
// order, and goes back if two steps turn out to depend on each other.
//
// An invariant could tell the orders apart, as it also has to hold between two rounds. So this
// is not for models with invariants, except before the program starts.

// orderMatters is what TLC fails with then, followed by an index of Spec.loops.
const orderMatters = "tla-go: order matters"

var orderParts = regexp.MustCompile(`"` + orderMatters + `",\s*(\d+)`)

const mapLoopOperators = `
OnePick(picks) ==
  LET entries == {p \in picks : p[1]} IN IF entries = {} THEN picks ELSE {CHOOSE p \in entries : TRUE}
\* Whether a round that sets key may depend on another one: for values that TLC can compare, and others.
Clashes(m, map, loop, key, val) == map = loop[1] \/ \E e \in Entries(m, map) : e[1] = key /\ e[2] # val
ClashesAny(m, map, loop, key) == map = loop[1] \/ \E e \in Entries(m, map) : e[1] = key
`

// OrderError reports that the order of a loop over a map matters.
type OrderError struct {
	Loop string // where it is in the code
}

func (e *OrderError) Error() string { return "the order matters for the loop at " + e.Loop }

// mapLoop is a loop over a map whose rounds commute, if none of its updates clashes with another.
type mapLoop struct {
	loop

	next    *ssa.Next
	updates []*ssa.MapUpdate
	deletes []*ssa.Call
}

// oneOrder returns the loop that next is in if TLC tries only one order of it, and otherwise nil.
func (c *compiler) oneOrder(next *ssa.Next) *mapLoop {
	if !c.chains || len(c.pkg.Invariants) > 0 && !c.alone || c.uses.ordered[c.loopPlace(next)] {
		return nil
	}

	found, known := c.mapLoops[next]
	if !known {
		found = c.newMapLoop(next)
		c.mapLoops[next] = found
	}

	return found
}

func (c *compiler) loopPlace(next *ssa.Next) string {
	return c.pkg.fset.Position(c.pos(rangeOf(next))).String()
}

func (c *compiler) newMapLoop(next *ssa.Next) *mapLoop {
	ranged := rangeOf(next)
	if !hasPlainKey(ranged.X.Type()) || hasOtherLoops(next.Parent()) {
		return nil
	}

	found := &mapLoop{loop: *loopAt(next.Block()), next: next, updates: nil, deletes: nil}
	if found.has(ranged) || !found.endsWithMap() || found.hasOtherJumps() {
		return nil
	}

	if !c.roundsCommute(found) || !found.changesApart() {
		return nil
	}

	return found
}

func (c *compiler) roundsCommute(loop *mapLoop) bool {
	for block := range loop.body {
		if slices.ContainsFunc(block.Instrs, func(instr ssa.Instruction) bool { return !c.commutes(loop, instr) }) {
			return false
		}
	}

	return true
}

// endsWithMap reports whether the loop goes on until there are no more entries.
func (l *mapLoop) endsWithMap() bool {
	branch := l.exit(l.start)
	if branch == nil {
		return false
	}

	more, ok := branch.Cond.(*ssa.Extract)

	return ok && more.Tuple == l.next && more.Index == 0
}

// hasOtherJumps reports whether a round can end the loop, or has a loop in it.
func (l *mapLoop) hasOtherJumps() bool {
	for block := range l.body {
		if block != l.start && slices.ContainsFunc(block.Succs, func(target *ssa.BasicBlock) bool {
			return !l.body[target] || target != l.start && target.Dominates(block)
		}) {
			return true
		}
	}

	return false
}

// isKey reports whether val is the key of the round.
func (l *mapLoop) isKey(val ssa.Value) bool {
	part, ok := val.(*ssa.Extract)

	return ok && part.Tuple == l.next && part.Index == 1
}

// isTotal reports whether the rounds only add to a variable, or set it to the same constant, and use
// it for nothing else. At the start of a round, it has the value phi.
func (l *mapLoop) isTotal(phi *ssa.Phi) bool {
	total := &total{loop: l, oper: token.ILLEGAL, constant: nil, made: map[ssa.Value]bool{phi: true}}

	for index, edge := range phi.Edges {
		if l.body[phi.Block().Preds[index]] && !total.has(edge) {
			return false
		}
	}

	for val := range total.made {
		if sum, ok := val.(*ssa.BinOp); ok && total.made[sum.X] == total.made[sum.Y] { // such as n + n
			return false
		}

		if slices.ContainsFunc(*val.Referrers(), total.isOtherUse) {
			return false
		}
	}

	return true
}

// total is what the rounds of a loop make of a variable.
type total struct {
	loop     *mapLoop
	oper     token.Token        // that all rounds use
	constant *ssa.Const         // that all rounds set it to
	made     map[ssa.Value]bool // the values that are made from it
}

// has reports whether the rounds commute if val is the next value of the variable.
func (t *total) has(val ssa.Value) bool {
	if t.made[val] {
		return true
	}

	switch val := val.(type) {
	case *ssa.Const:
		return t.sets(val)
	case *ssa.Phi:
		if !t.loop.has(val) || val.Block() == t.loop.start {
			return false
		}

		t.made[val] = true

		return !slices.ContainsFunc(val.Edges, func(edge ssa.Value) bool { return !t.has(edge) })
	case *ssa.BinOp:
		return t.adds(val)
	default:
		return false
	}
}

func (t *total) sets(val *ssa.Const) bool {
	if t.constant == nil {
		t.constant = val
	}

	known := t.constant.Value

	return t.oper == token.ILLEGAL && known != nil && val.Value != nil && known.ExactString() == val.Value.ExactString()
}

func (t *total) adds(val *ssa.BinOp) bool {
	oper := val.Op
	if oper == token.SUB {
		oper = token.ADD
	}

	commutes := slices.Contains([]token.Token{token.ADD, token.MUL, token.AND, token.OR, token.XOR}, oper)
	if !commutes || !t.loop.has(val) || !isInt(val.Type()) || t.constant != nil {
		return false
	}

	if t.oper != token.ILLEGAL && t.oper != oper {
		return false
	}

	t.oper, t.made[val] = oper, true

	return t.isMade(val.X) || val.Op != token.SUB && t.isMade(val.Y)
}

// isMade reports whether val is made from the variable, and not a constant.
func (t *total) isMade(val ssa.Value) bool {
	_, isConst := val.(*ssa.Const)

	return !isConst && t.has(val)
}

// isOtherUse reports whether instr, which uses the variable, is in the loop and makes no value of it.
func (t *total) isOtherUse(instr ssa.Instruction) bool {
	result, _ := instr.(ssa.Value)

	return t.loop.body[instr.Block()] && !isDebug(instr) && !t.made[result]
}

// commutes reports whether instr does the same whatever other rounds do, and cannot fail.
func (c *compiler) commutes(loop *mapLoop, instr ssa.Instruction) bool {
	switch inst := instr.(type) {
	case *ssa.Next:
		return inst == loop.next
	case *ssa.Phi:
		return inst.Block() != loop.start || loop.isTotal(inst)
	case *ssa.Lookup:
		return hasPlainKey(inst.X.Type()) && !loop.changes(inst.X.Type())
	case *ssa.MapUpdate:
		loop.updates = append(loop.updates, inst)

		return hasPlainKey(inst.Map.Type())
	case *ssa.Call:
		return c.callCommutes(loop, inst)
	default:
		return onlyWorksOut(inst)
	}
}

// onlyWorksOut reports whether instr does nothing but give a value that depends on others and on
// package variables, and cannot fail.
func onlyWorksOut(instr ssa.Instruction) bool {
	switch inst := instr.(type) {
	case *ssa.DebugRef, *ssa.If, *ssa.Jump,
		*ssa.Extract, *ssa.ChangeType, *ssa.Field, *ssa.MakeInterface, *ssa.ChangeInterface:
		return true
	case *ssa.BinOp:
		return cannotFail(inst)
	case *ssa.UnOp:
		_, isGlobal := inst.X.(*ssa.Global)

		return inst.Op != token.ARROW && (inst.Op != token.MUL || isGlobal)
	case *ssa.Convert:
		return isBasic(inst.X.Type(), types.IsConstType) && isBasic(inst.Type(), types.IsConstType)
	case *ssa.TypeAssert:
		return inst.CommaOk
	default:
		return false
	}
}

// cannotFail reports whether inst gives a result for all numbers, and does not compare interfaces,
// which can hold what cannot be compared.
func cannotFail(inst *ssa.BinOp) bool {
	if slices.Contains([]token.Token{token.QUO, token.REM, token.SHL, token.SHR}, inst.Op) {
		divisor, ok := inst.Y.(*ssa.Const)

		return ok && divisor.Value != nil && divisor.Value.ExactString() != "0"
	}

	return isPointer(inst.X.Type()) || isBasic(inst.X.Type(), types.IsConstType)
}

func (c *compiler) callCommutes(loop *mapLoop, call *ssa.Call) bool {
	if builtinMapOp(&call.Call) == MapDelete {
		loop.deletes = append(loop.deletes, call)

		return loop.isKey(call.Call.Args[1])
	}

	if slices.ContainsFunc(call.Call.Args, func(arg ssa.Value) bool { return !isBasic(arg.Type(), types.IsConstType) }) {
		return false
	}

	if _, ok := call.Call.Value.(*ssa.Builtin); ok {
		return isBasic(call.Type(), types.IsConstType)
	}

	function, _ := c.pkg.callee(&call.Call)

	return function != nil && c.isPure(function) && !returnsMemory(function)
}

// changes reports whether the loop may change a map of this type. It looks at all code, as commutes
// may not have got to the change yet.
func (l *mapLoop) changes(typ types.Type) bool {
	for block := range l.body {
		for _, instr := range block.Instrs {
			switch inst := instr.(type) {
			case *ssa.MapUpdate:
				if types.Identical(inst.Map.Type().Underlying(), typ.Underlying()) {
					return true
				}
			case *ssa.Call:
				if builtinMapOp(&inst.Call) == MapDelete &&
					types.Identical(inst.Call.Args[0].Type().Underlying(), typ.Underlying()) {
					return true
				}
			}
		}
	}

	return false
}

// changesApart reports whether an entry that one round deletes is not set by another, and whether
// no round stops halfway as one of the maps is nil, which a deferred function could notice.
func (l *mapLoop) changesApart() bool {
	if len(l.deletes)+len(l.updates) <= 1 {
		return true
	}

	return len(l.deletes) == 0 && !slices.ContainsFunc(l.updates, func(update *ssa.MapUpdate) bool {
		_, isMade := update.Map.(*ssa.MakeMap)

		return !isMade
	})
}

// hasPlainKey reports whether typ is that of a map whose keys all have a hash and equal themselves.
func hasPlainKey(typ types.Type) bool {
	return isMap(typ) && !slices.ContainsFunc(partsOf(mapType(typ).Key(), ""), func(part part) bool {
		return isFloat(part.typ) || types.IsInterface(part.typ)
	})
}

// loopOf returns the loop that update is in if TLC tries only one order of it.
func (c *compiler) loopOf(update *ssa.MapUpdate) *mapLoop {
	for block := update.Block(); block != nil; block = block.Idom() {
		for _, instr := range block.Instrs {
			next, ok := instr.(*ssa.Next)
			if !ok || next.IsString {
				continue
			}

			loop := c.oneOrder(next)
			if loop != nil && loop.body[update.Block()] {
				return loop
			}
		}
	}

	return nil
}

// clash returns when a round of loop that sets key of dict to val may depend on another one.
func (c *compiler) clash(cur *run, loop *mapLoop, update *ssa.MapUpdate, dict, key, val string) string {
	args := strings.Join([]string{cur.mem, dict, c.operand(cur, loop.next.Iter, c.pos(loop.next)), key}, ", ")
	if isPlainValue(mapType(update.Map.Type()).Elem()) {
		return fmt.Sprintf("Clashes(%s, %s)", args, val)
	}

	return "ClashesAny(" + args + ")"
}

// isPlainValue reports whether TLC can compare all values of the type.
func isPlainValue(typ types.Type) bool {
	return !slices.ContainsFunc(partsOf(typ, ""), func(part part) bool {
		_, isPointer := part.typ.Underlying().(*types.Pointer)

		return !isPointer && !isMap(part.typ) && (!isBasic(part.typ, types.IsConstType) || isFloat(part.typ))
	})
}

// setEntry returns the memory after update. TLC stops instead if the order of a loop matters.
func (c *compiler) setEntry(cur *run, update *ssa.MapUpdate, dict, key, val string) string {
	set := fmt.Sprintf("SetEntry(%s, %s, %s, %s)", cur.mem, dict, key, val)

	if cur.mode != stepping {
		return set
	}

	loop := c.loopOf(update)
	if loop == nil || len(loop.updates) == 1 && loop.isKey(update.Key) {
		return set
	}

	place := c.loopPlace(loop.next)

	index := slices.Index(c.loops, place)
	if index < 0 {
		index = len(c.loops)
		c.loops = append(c.loops, place)
	}

	return fmt.Sprintf("IF %s THEN Assert(FALSE, <<%q, %d>>) ELSE %s",
		c.clash(cur, loop, update, dict, key, val), orderMatters, index, set)
}

// orderIn returns the loop whose order matters according to the output of TLC, if that says so.
func (s *Spec) orderIn(output string) *OrderError {
	match := orderParts.FindStringSubmatch(output)
	if match == nil {
		return nil
	}

	for index, place := range s.loops {
		if strconv.Itoa(index) == match[1] {
			return &OrderError{Loop: place}
		}
	}

	return nil
}
