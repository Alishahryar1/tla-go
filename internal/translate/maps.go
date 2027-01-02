package translate

import (
	"fmt"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A map is a pointer to a cell that holds its entries, a set of <<key, value>>,
// and the loops that range over it. As in Go, all uses of a map count as uses
// of the same memory, whatever the key.
//
// A loop is <<number, due, seen>>. It must still visit the keys in due and does
// not visit those in seen. A deleted key leaves both: if it is added again, Go
// may visit the new entry, even after the old one, or skip it. Any other key
// was added during the loop, so it may be visited or skipped as well. The loop
// is removed as soon as the code leaves it, so that it does not make states
// differ for longer than it matters.
//
// The value of a range over a map is <<map, number>>.
//
// The cell of a sync.Map is like that of a map, so a pointer to it is a map too,
// one of type items in the replacement of package sync. Its loops visit no key
// twice, not even one that was deleted and added again. They have a fourth part,
// the entries that Clear removed: Go goes on to visit those.

const mapOperators = `NewMap == [entries |-> {}, loops |-> {}]
Entries(m, map) == IF map = 0 THEN {} ELSE At(m, map).entries
\* The value for key and whether there is one.
Lookup(m, map, key, zero) ==
  LET found == {e \in Entries(m, map) : e[1] = key}
  IN IF found = {} THEN <<zero, FALSE>> ELSE <<(CHOOSE e \in found : TRUE)[2], TRUE>>
SetEntry(m, map, key, val) ==
  [m EXCEPT ![Part(map)][Cell(map)].entries = {e \in @ : e[1] # key} \cup {<<key, val>>}]
DeleteEntry(m, map, key) ==
  IF map = 0 THEN m
  ELSE [m EXCEPT ![Part(map)][Cell(map)] = [entries |-> {e \in @.entries : e[1] # key},
                           loops |-> {<<l[1], l[2] \ {key}, l[3] \ {key}>> : l \in @.loops}]]
ClearMap(m, map) ==
  IF map = 0 THEN m
  ELSE [m EXCEPT ![Part(map)][Cell(map)] = [entries |-> {}, loops |-> {<<l[1], {}, {}>> : l \in @.loops}]]
\* The same for a sync.Map.
DeleteItem(m, map, key) ==
  [m EXCEPT ![Part(map)][Cell(map)] = [entries |-> {e \in @.entries : e[1] # key},
                      loops |-> {[l EXCEPT ![2] = @ \ {key}] : l \in @.loops}]]
Unseen(entries, l) == {e \in entries : e[1] \notin l[3]}
ClearItems(m, map) ==
  [m EXCEPT ![Part(map)][Cell(map)] = [entries |-> {},
                      loops |-> {[l EXCEPT ![2] = {}, ![4] = @ \cup Unseen(At(m, map).entries, l)] : l \in @.loops}]]
StartRange(m, loop) ==
  [m EXCEPT ![Part(loop[1])][Cell(loop[1])].loops = @ \cup {<<loop[2], {e[1] : e \in At(m, loop[1]).entries}, {}, {}>>}]
ItemPicks(m, loop) ==
  LET l == CHOOSE l \in At(m, loop[1]).loops : l[1] = loop[2]
  IN {<<TRUE, e[1], e[2]>> : e \in Unseen(At(m, loop[1]).entries \cup l[4], l)}
     \cup (IF l[2] = {} THEN {<<FALSE, 0, 0>>} ELSE {})
ItemPicked(m, loop, pick) ==
  IF ~pick[1] THEN m
  ELSE [m EXCEPT ![Part(loop[1])][Cell(loop[1])].loops =
         {IF l[1] # loop[2] THEN l
          ELSE <<l[1], l[2] \ {pick[2]}, l[3] \cup {pick[2]}, {e \in l[4] : e[1] # pick[2]}>> : l \in @}]
NewLoop(m, map) ==
  IF map = 0 THEN <<0, 0>>
  ELSE LET used == {l[1] : l \in At(m, map).loops}
       IN <<map, CHOOSE n \in 1..(Cardinality(used) + 1) :
                   n \notin used /\ \A k \in 1..(n - 1) : k \in used>>
StartLoop(m, loop) ==
  IF loop[1] = 0 THEN m
  ELSE [m EXCEPT ![Part(loop[1])][Cell(loop[1])].loops =
         @ \cup {<<loop[2], {e[1] : e \in At(m, loop[1]).entries}, {}>>}]
\* All that can come next in a loop: <<TRUE, key, value>>, or the end of it.
Picks(m, loop) ==
  IF loop[1] = 0 THEN {<<FALSE, 0, 0>>}
  ELSE LET l == CHOOSE l \in At(m, loop[1]).loops : l[1] = loop[2]
       IN {<<TRUE, e[1], e[2]>> : e \in {e \in At(m, loop[1]).entries : e[1] \notin l[3]}}
          \cup (IF l[2] = {} THEN {<<FALSE, 0, 0>>} ELSE {})
Picked(m, loop, pick) ==
  IF ~pick[1] THEN m
  ELSE [m EXCEPT ![Part(loop[1])][Cell(loop[1])].loops =
         {IF l[1] = loop[2] THEN <<l[1], l[2] \ {pick[2]}, l[3] \cup {pick[2]}>> ELSE l : l \in @}]
EndLoop(m, loop) ==
  IF loop[1] = 0 THEN m
  ELSE [m EXCEPT ![Part(loop[1])][Cell(loop[1])].loops = {l \in @ : l[1] # loop[2]}]

`

func isMap(typ types.Type) bool {
	_, ok := typ.Underlying().(*types.Map)

	return ok
}

// isItems reports whether typ is that of a sync.Map that is used as a map.
func isItems(typ types.Type) bool { return isNamed(typ, shimPath+pathSync, "items") }

// builtinMapOp returns the operation that a call of a builtin is on a map.
func builtinMapOp(call *ssa.CallCommon) Op {
	builtin, ok := call.Value.(*ssa.Builtin)
	if !ok || len(call.Args) == 0 || !isMap(call.Args[0].Type()) {
		return None
	}

	switch builtin.Name() {
	case builtinLen:
		return MapLen
	case builtinDelete:
		return MapDelete
	case builtinClear:
		return MapClear
	default:
		return None
	}
}

// execMap translates an operation on a map. If other goroutines could notice
// it, or if it can go on in several ways, it ends the step.
func (c *compiler) execMap(cur *run, here spot, oper Op, args []ssa.Value) (string, bool) {
	if oper.isOneOf(MapNext, SyncMapNext) {
		return c.execNext(cur, here)
	}

	pos, typ := c.pos(here.instr), mapType(args[0].Type())
	c.checkType(typ.Key(), pos)

	if oper == MapGet || oper == MapSet {
		c.checkType(typ.Elem(), pos)
	}

	dict := c.operand(cur, args[0], pos)

	hidden := c.private(args[0]) || cur.fresh[dict]
	checks := c.checkMapUse(cur, here, oper, args, dict)

	if !hidden && !oper.isOneOf(MapGet, MapLen) {
		checks += cur.ownWriteAt(dict)
	}

	if hidden || c.alone || !cur.shares() {
		text, _ := c.useMap(cur, here.instr, "")

		return checks + text, false
	}

	return checks + c.stop(cur, shared, here), true
}

// execClone does the same for a copy of a map.
func (c *compiler) execClone(cur *run, here spot, from *ssa.MakeInterface) (string, bool) {
	pos, typ := c.pos(here.instr), mapType(from.X.Type())
	c.checkType(typ.Key(), pos)
	c.checkType(typ.Elem(), pos)

	if c.private(from.X) || c.alone || !cur.shares() {
		text, _ := c.useMap(cur, here.instr, "")

		return text, false
	}

	return c.stop(cur, shared, here), true
}

// checkMapUse returns text that crashes if the operation on the map dict panics.
func (c *compiler) checkMapUse(cur *run, here spot, oper Op, args []ssa.Value, dict string) string {
	var checks string
	if oper == MapSet && !cur.fresh[dict] {
		checks = c.crashIf(cur, here, dict+" = 0", "assignment to entry in nil map")
	}

	if len(args) > 1 {
		key := c.operand(cur, args[1], c.pos(here.instr))
		checks += c.hashCheck(cur, here, mapType(args[0].Type()).Key(), key)
	}

	return checks
}

// shares reports whether operations that others can notice end the step.
func (r *run) shares() bool { return r.mode == stepping && r.atomic == 0 }

// execNext translates what comes next in a loop over a map.
func (c *compiler) execNext(cur *run, here spot) (string, bool) {
	if cur.mode == stepping {
		return c.stop(cur, shared, here), true
	}

	c.choices++

	// The rest of the invariant must hold whatever comes next.
	pick := cur.newName("pick")
	all := fmt.Sprintf("\\A %s \\in %s :\n", pick, c.picks(cur, as[ssa.Next](here.instr)))
	text, _ := c.useMap(cur, here.instr, pick)

	return all + text, false
}

// useMap translates the effect of an operation on a map, given what comes next
// if it is a loop, and returns its access to memory.
func (c *compiler) useMap(cur *run, instr ssa.Instruction, pick string) (string, string) {
	arg := func(val ssa.Value) string { return c.operand(cur, val, c.pos(instr)) }

	switch inst := instr.(type) {
	case *ssa.Lookup:
		dict := arg(inst.X)

		val := fmt.Sprintf("Lookup(%s, %s, %s, %s)",
			cur.mem, dict, arg(inst.Index), zeroValue(mapType(inst.X.Type()).Elem()))
		if !inst.CommaOk {
			val += "[1]"
		}

		return c.bind(cur, inst, val), mapAccess(dict, false, false)
	case *ssa.MapUpdate:
		dict := arg(inst.Map)
		text := cur.setMem(fmt.Sprintf("SetEntry(%s, %s, %s, %s)", cur.mem, dict, arg(inst.Key), arg(inst.Value)))

		return text, mapAccess(dict, true, false)
	case *ssa.Next:
		loop, shimmed := arg(inst.Iter), isItems(rangeOf(inst).X.Type())
		cur.top().env[inst] = pick

		picked := "Picked"
		if shimmed {
			picked = "ItemPicked"
		}

		text := cur.setMem(fmt.Sprintf("%s(%s, %s, %s)", picked, cur.mem, loop, pick))
		block := inst.Block()
		after := spotAt(block, c.pkg.facts.order.index(instr)+1)

		return text + c.endLoops(cur, after), mapAccess(loop+"[1]", false, shimmed)
	default:
		return c.callMap(cur, as[ssa.Call](instr))
	}
}

// callMap does the same for a builtin function.
func (c *compiler) callMap(cur *run, call *ssa.Call) (string, string) {
	if oper, args := sharedCall(&call.Call); oper == MapClone {
		return c.cloneMap(cur, call, as[ssa.MakeInterface](args[0]))
	}

	args := make([]string, len(call.Call.Args))
	for i, arg := range call.Call.Args {
		args[i] = c.operand(cur, arg, c.pos(call))
	}

	dict, remove, empty := args[0], "DeleteEntry", "ClearMap"
	if isItems(call.Call.Args[0].Type()) {
		remove, empty = "DeleteItem", "ClearItems"
	}

	oper := builtinMapOp(&call.Call)
	if oper == MapLen {
		length := c.fromInt(fmt.Sprintf("Cardinality(Entries(%s, %s))", cur.mem, dict))

		return c.bind(cur, call, length), mapAccess(dict, false, false)
	}

	if oper == MapDelete {
		text := cur.setMem(fmt.Sprintf("%s(%s, %s, %s)", remove, cur.mem, dict, args[1]))

		return text, mapAccess(dict, true, false)
	}

	return cur.setMem(fmt.Sprintf("%s(%s, %s)", empty, cur.mem, dict)), mapAccess(dict, true, false)
}

// heldValue is the index of the value in an interface, after the number of its type.
const heldValue = 2

// cloneMap makes a map with the entries of from, which is not nil. The call returns it in an
// interface.
func (c *compiler) cloneMap(cur *run, call *ssa.Call, from *ssa.MakeInterface) (string, string) {
	dict := cur.part(c.operand(cur, from, c.pos(call)), heldValue)
	entries := fmt.Sprintf("[entries |-> Entries(%s, %s), loops |-> {}]", cur.mem, dict)
	text := c.newMap(cur, call, mapType(from.X.Type()), entries)
	boxed := cur.assemble([]string{strconv.Itoa(c.uses.box(from.X.Type())), cur.top().env[call]})

	return text + c.bind(cur, call, boxed), mapAccess(dict, false, false)
}

// mapAccess returns the access to memory of a use of dict, which can be nil. All
// uses of a sync.Map but loops are in atomic functions, whose accesses step adds.
func mapAccess(dict string, write, atomic bool) string {
	return access(dict, fmt.Sprintf("IF %s = 0 THEN 0 ELSE 1", dict), write, atomic)
}

// startLoop translates the start of a range over a string or a map. The first key of
// a map that the loop asks for is a step of its own. Nothing orders another goroutine
// between the two, so if one changes the map there, that is a data race.
func (c *compiler) startLoop(cur *run, inst *ssa.Range) string {
	if overText(inst) {
		return c.bind(cur, inst, "0")
	}

	pos := c.pos(inst)
	c.checkType(mapType(inst.X.Type()).Key(), pos)

	text := c.bind(cur, inst, fmt.Sprintf("NewLoop(%s, %s)", cur.mem, c.operand(cur, inst.X, pos)))

	start := "StartLoop"
	if isItems(inst.X.Type()) {
		start = "StartRange"
	}

	return text + cur.setMem(fmt.Sprintf("%s(%s, %s)", start, cur.mem, cur.top().env[inst]))
}

// picks returns all that can come next in a loop.
func (c *compiler) picks(cur *run, next *ssa.Next) string {
	picks := "Picks"
	if isItems(rangeOf(next).X.Type()) {
		picks = "ItemPicks"
	}

	return fmt.Sprintf("%s(%s, %s)", picks, cur.mem, c.operand(cur, next.Iter, c.pos(next)))
}

// endLoops removes the loops over maps that are not needed any more once the
// code gets to a spot.
func (c *compiler) endLoops(cur *run, here spot) string {
	frame := cur.top()

	var loops []ssa.Value

	for val := range frame.env {
		if loop, ok := val.(*ssa.Range); ok && !overText(loop) {
			loops = append(loops, val)
		}
	}

	if len(loops) == 0 || cur.mode != stepping { // nothing outlives an invariant
		return ""
	}

	live := c.liveness(here.block.Parent()).at(here.block, here.index)

	slices.SortFunc(loops, compareValues)

	var text strings.Builder

	for _, loop := range loops {
		if !live[loop] {
			text.WriteString(cur.setMem(fmt.Sprintf("EndLoop(%s, %s)", cur.mem, frame.env[loop])))
			delete(frame.env, loop)
		}
	}

	return text.String()
}

// hashCheck returns text that crashes if key, of type typ, has no hash, which
// depends on what the interfaces in it hold.
func (c *compiler) hashCheck(cur *run, here spot, typ types.Type, key string) string {
	c.noTime(typ, c.pos(here.instr))

	check := ""

	if times := c.uses.withTime(typ, key); len(times) > 0 {
		why := c.unsupportedError(c.pos(here.instr), "a map key that holds a time.Time")
		check = c.refuseIf(cur, times, why)
	}

	if pointers := c.uses.keysWithPointers(typ, key); len(pointers) > 0 {
		why := c.unsupportedError(c.pos(here.instr), "a map key that holds an unsafe.Pointer")
		check += c.refuseIf(cur, pointers, why)
	}

	conds := c.uses.unhashable(typ, key)
	if len(conds) == 0 {
		return check
	}

	return check + c.crashIf(cur, here, strings.Join(conds, " \\/ "), "hash of unhashable type")
}

// unhashable returns when the value expr of type typ, which can be compared, has no
// hash: if any of the conditions holds.
func (u *usage) unhashable(typ types.Type, expr string) []string {
	var conds []string

	for _, part := range partsOf(typ, expr) {
		switch {
		case isFloat(part.typ):
			conds = append(conds, u.float("IsOddKey(%s)", part.expr))
		case types.IsInterface(part.typ) && (len(u.uncomparable()) > 0 || u.boxesFloats()):
			conds = append(conds, "Unhashable("+part.expr+")")
		}
	}

	return conds
}

// part is a value in another one that does not consist of others itself.
type part struct {
	typ  types.Type
	expr string
}

// partsOf returns the parts of the value expr of type typ, which can be the value itself.
func partsOf(typ types.Type, expr string) []part {
	var parts []part

	if structure, ok := structOf(typ); ok {
		for i := range structure.NumFields() {
			field := structure.Field(i).Type()
			parts = append(parts, partsOf(field, inside(expr, strconv.Itoa(offset(structure, i)+1), field))...)
		}

		return parts
	}

	if array, ok := arrayOf(typ); ok {
		for i := range int(array.Len()) {
			val := inside(expr, strconv.Itoa(i*size(array.Elem())+1), array.Elem())
			parts = append(parts, partsOf(array.Elem(), val)...)
		}

		return parts
	}

	return []part{{typ, expr}}
}

// unhashableOperator defines when an interface value has no hash.
func (u *usage) unhashableOperator() string {
	numbers := u.uncomparable()
	if len(numbers) == 0 && !u.boxesFloats() {
		return ""
	}

	var cases strings.Builder
	fmt.Fprintf(&cases, "x[1] \\in {%s} -> TRUE", strings.Join(numbers, ", "))

	for index, typ := range u.types {
		if !u.isBoxed(index+1) || !types.Comparable(typ) {
			continue
		}

		if conds := u.unhashable(typ, "x[2]"); len(conds) > 0 {
			fmt.Fprintf(&cases, "\n    [] x[1] = %d -> %s", index+1, strings.Join(conds, " \\/ "))
		}
	}

	return "\\* Whether interface value x cannot be the key of a map.\n" +
		"RECURSIVE Unhashable(_)\nUnhashable(x) ==\n  CASE " + cases.String() + "\n    [] OTHER -> FALSE\n\n"
}
