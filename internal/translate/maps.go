package translate

import (
	"cmp"
	"fmt"
	"go/types"
	"slices"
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
Entries(m, map) == IF map = 0 THEN {} ELSE m[map].entries
\* The value for key and whether there is one.
Lookup(m, map, key, zero) ==
  LET found == {e \in Entries(m, map) : e[1] = key}
  IN IF found = {} THEN <<zero, FALSE>> ELSE <<(CHOOSE e \in found : TRUE)[2], TRUE>>
SetEntry(m, map, key, val) ==
  [m EXCEPT ![map].entries = {e \in @ : e[1] # key} \cup {<<key, val>>}]
DeleteEntry(m, map, key) ==
  IF map = 0 THEN m
  ELSE [m EXCEPT ![map] = [entries |-> {e \in @.entries : e[1] # key},
                           loops |-> {<<l[1], l[2] \ {key}, l[3] \ {key}>> : l \in @.loops}]]
ClearMap(m, map) ==
  IF map = 0 THEN m
  ELSE [m EXCEPT ![map] = [entries |-> {}, loops |-> {<<l[1], {}, {}>> : l \in @.loops}]]
\* The same for a sync.Map.
DeleteItem(m, map, key) ==
  [m EXCEPT ![map] = [entries |-> {e \in @.entries : e[1] # key},
                      loops |-> {[l EXCEPT ![2] = @ \ {key}] : l \in @.loops}]]
Unseen(entries, l) == {e \in entries : e[1] \notin l[3]}
ClearItems(m, map) ==
  [m EXCEPT ![map] = [entries |-> {},
                      loops |-> {[l EXCEPT ![2] = {}, ![4] = @ \cup Unseen(m[map].entries, l)] : l \in @.loops}]]
StartRange(m, loop) ==
  [m EXCEPT ![loop[1]].loops = @ \cup {<<loop[2], {e[1] : e \in m[loop[1]].entries}, {}, {}>>}]
ItemPicks(m, loop) ==
  LET l == CHOOSE l \in m[loop[1]].loops : l[1] = loop[2]
  IN {<<TRUE, e[1], e[2]>> : e \in Unseen(m[loop[1]].entries \cup l[4], l)}
     \cup (IF l[2] = {} THEN {<<FALSE, 0, 0>>} ELSE {})
ItemPicked(m, loop, pick) ==
  IF ~pick[1] THEN m
  ELSE [m EXCEPT ![loop[1]].loops =
         {IF l[1] = loop[2] THEN <<l[1], l[2] \ {pick[2]}, l[3] \cup {pick[2]}, {e \in l[4] : e[1] # pick[2]}>> ELSE l : l \in @}]
NewLoop(m, map) ==
  IF map = 0 THEN <<0, 0>>
  ELSE LET used == {l[1] : l \in m[map].loops}
       IN <<map, CHOOSE n \in 1..(Cardinality(used) + 1) :
                   n \notin used /\ \A k \in 1..(n - 1) : k \in used>>
StartLoop(m, loop) ==
  IF loop[1] = 0 THEN m
  ELSE [m EXCEPT ![loop[1]].loops = @ \cup {<<loop[2], {e[1] : e \in m[loop[1]].entries}, {}>>}]
\* All that can come next in a loop: <<TRUE, key, value>>, or the end of it.
Picks(m, loop) ==
  IF loop[1] = 0 THEN {<<FALSE, 0, 0>>}
  ELSE LET l == CHOOSE l \in m[loop[1]].loops : l[1] = loop[2]
       IN {<<TRUE, e[1], e[2]>> : e \in {e \in m[loop[1]].entries : e[1] \notin l[3]}}
          \cup (IF l[2] = {} THEN {<<FALSE, 0, 0>>} ELSE {})
Picked(m, loop, pick) ==
  IF ~pick[1] THEN m
  ELSE [m EXCEPT ![loop[1]].loops =
         {IF l[1] = loop[2] THEN <<l[1], l[2] \ {pick[2]}, l[3] \cup {pick[2]}>> ELSE l : l \in @}]
EndLoop(m, loop) ==
  IF loop[1] = 0 THEN m
  ELSE [m EXCEPT ![loop[1]].loops = {l \in @ : l[1] # loop[2]}]

`

func isMap(t types.Type) bool {
	_, ok := t.Underlying().(*types.Map)
	return ok
}

// isItems reports whether t is the type of a sync.Map that is used as a map.
func isItems(t types.Type) bool {
	n, ok := t.(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == shimPath+"sync" && n.Obj().Name() == "items"
}

// builtinMapOp returns the operation that a call of a builtin is on a map.
func builtinMapOp(call *ssa.CallCommon) Op {
	if b, ok := call.Value.(*ssa.Builtin); ok && len(call.Args) > 0 && isMap(call.Args[0].Type()) {
		return map[string]Op{"len": MapLen, "delete": MapDelete, "clear": MapClear}[b.Name()]
	}
	return None
}

// execMap translates an operation on a map. If other goroutines could notice
// it, or if it can go on in several ways, it ends the step.
func (c *compiler) execMap(r *run, b *ssa.BasicBlock, i int, op Op, args []ssa.Value) (string, bool) {
	instr := b.Instrs[i]
	pos := c.pos(instr)
	if op == MapNext {
		if r.mode == stepping {
			return c.stop(r, shared, b, i, nil), true
		}
		// The rest of the invariant must hold whatever comes next.
		pick := r.newName("pick")
		all := fmt.Sprintf("\\A %s \\in %s :\n", pick, c.picks(r, instr.(*ssa.Next)))
		text, _ := c.useMap(r, instr, pick)
		return all + text, false
	}
	t := args[0].Type().Underlying().(*types.Map)
	c.checkType(t.Key(), pos)
	if op == MapGet || op == MapSet {
		c.checkType(t.Elem(), pos)
	}
	m := c.operand(r, args[0], pos)
	private := private(args[0]) || r.fresh[m]
	if !private && op != MapGet && op != MapLen {
		c.onlyInSteps(r, pos)
	}
	var checks string
	if op == MapSet && !r.fresh[m] {
		checks = fmt.Sprintf("IF %s = 0\nTHEN %s\nELSE ", m, c.crash(r, b, i, nil, "assignment to entry in nil map"))
	}
	if len(args) > 1 {
		checks += c.hashCheck(r, b, i, nil, t.Key(), c.operand(r, args[1], pos))
	}
	if private || r.mode != stepping || r.atomic > 0 {
		text, _ := c.useMap(r, instr, "")
		return checks + text, false
	}
	return checks + c.stop(r, shared, b, i, nil), true
}

// useMap translates the effect of an operation on a map, given what comes next
// if it is a loop, and returns its access to memory.
func (c *compiler) useMap(r *run, instr ssa.Instruction, pick string) (text, access string) {
	arg := func(v ssa.Value) string { return c.operand(r, v, c.pos(instr)) }
	switch in := instr.(type) {
	case *ssa.Lookup:
		m, elem := arg(in.X), in.X.Type().Underlying().(*types.Map).Elem()
		val := fmt.Sprintf("Lookup(%s, %s, %s, %s)", r.mem, m, arg(in.Index), zeroValue(elem))
		if !in.CommaOk {
			val += "[1]"
		}
		return c.bind(r, r.top(), in, val), mapAccess(m, false, false)
	case *ssa.MapUpdate:
		m := arg(in.Map)
		return r.setMem(fmt.Sprintf("SetEntry(%s, %s, %s, %s)", r.mem, m, arg(in.Key), arg(in.Value))), mapAccess(m, true, false)
	case *ssa.Next:
		loop := arg(in.Iter)
		r.top().env[in] = pick
		picked := "Picked"
		if isItems(in.Iter.(*ssa.Range).X.Type()) {
			picked = "ItemPicked"
		}
		text = r.setMem(fmt.Sprintf("%s(%s, %s, %s)", picked, r.mem, loop, pick))
		b := in.Block()
		return text + c.endLoops(r, b, slices.Index(b.Instrs, ssa.Instruction(in))+1), mapAccess(loop+"[1]", false, isItems(in.Iter.(*ssa.Range).X.Type()))
	}
	call := instr.(*ssa.Call)
	m, remove, clear := arg(call.Call.Args[0]), "DeleteEntry", "ClearMap"
	if isItems(call.Call.Args[0].Type()) {
		remove, clear = "DeleteItem", "ClearItems"
	}
	switch builtinMapOp(&call.Call) {
	case MapLen:
		return c.bind(r, r.top(), call, c.fromInt(fmt.Sprintf("Cardinality(Entries(%s, %s))", r.mem, m))), mapAccess(m, false, false)
	case MapDelete:
		return r.setMem(fmt.Sprintf("%s(%s, %s, %s)", remove, r.mem, m, arg(call.Call.Args[1]))), mapAccess(m, true, false)
	default: // MapClear
		return r.setMem(fmt.Sprintf("%s(%s, %s)", clear, r.mem, m)), mapAccess(m, true, false)
	}
}

// mapAccess returns the access to memory of a use of m, which can be nil. All
// uses of a sync.Map but loops are in atomic functions, whose accesses step adds.
func mapAccess(m string, write, atomic bool) string {
	return access(m, fmt.Sprintf("IF %s = 0 THEN 0 ELSE 1", m), write, atomic)
}

// startLoop translates the start of a range over a map. The first key that the
// loop asks for is a step of its own. Nothing orders another goroutine between
// the two, so if one changes the map there, that is a data race.
func (c *compiler) startLoop(r *run, in *ssa.Range) string {
	pos := c.pos(in)
	t, ok := in.X.Type().Underlying().(*types.Map)
	if !ok {
		c.unsupported(pos, "a loop over a string")
	}
	c.checkType(t.Key(), pos)
	text := c.bind(r, r.top(), in, fmt.Sprintf("NewLoop(%s, %s)", r.mem, c.operand(r, in.X, pos)))
	start := "StartLoop"
	if isItems(in.X.Type()) {
		start = "StartRange"
	}
	return text + r.setMem(fmt.Sprintf("%s(%s, %s)", start, r.mem, r.top().env[in]))
}

// picks returns all that can come next in a loop.
func (c *compiler) picks(r *run, in *ssa.Next) string {
	picks := "Picks"
	if isItems(in.Iter.(*ssa.Range).X.Type()) {
		picks = "ItemPicks"
	}
	return fmt.Sprintf("%s(%s, %s)", picks, r.mem, c.operand(r, in.Iter, c.pos(in)))
}

// endLoops removes the loops over maps that are not needed any more once the
// code gets to instruction i of b.
func (c *compiler) endLoops(r *run, b *ssa.BasicBlock, i int) string {
	f := r.top()
	var loops []ssa.Value
	for v := range f.env {
		if _, ok := v.(*ssa.Range); ok {
			loops = append(loops, v)
		}
	}
	if len(loops) == 0 || r.mode != stepping { // nothing outlives an invariant
		return ""
	}
	live := c.liveness(b.Parent()).at(b, i)
	slices.SortFunc(loops, func(a, b ssa.Value) int { return strings.Compare(c.name(a), c.name(b)) })
	var text string
	for _, v := range loops {
		if !live[v] {
			text += r.setMem(fmt.Sprintf("EndLoop(%s, %s)", r.mem, f.env[v]))
			delete(f.env, v)
		}
	}
	return text
}

// hashCheck returns text that crashes if key, of type t, has no hash, which
// depends on what the interfaces in it hold.
func (c *compiler) hashCheck(r *run, b *ssa.BasicBlock, i int, site *ssa.Defer, t types.Type, key string) string {
	c.noTime(t, c.pos(b.Instrs[i]))
	conds := c.uses.unhashable(t, key)
	if len(conds) == 0 {
		return ""
	}
	return fmt.Sprintf("IF %s\nTHEN %s\nELSE ", strings.Join(conds, " \\/ "), c.crash(r, b, i, site, "hash of unhashable type"))
}

// unhashable returns when the value x of type t, which can be compared, has no
// hash: if any of the conditions holds.
func (u *usage) unhashable(t types.Type, x string) (conds []string) {
	if st, ok := structOf(t); ok {
		for i := range st.NumFields() {
			f := st.Field(i).Type()
			conds = append(conds, u.unhashable(f, load(x, fmt.Sprint(offset(st, i)+1), f))...)
		}
	} else if a, ok := arrayOf(t); ok {
		for i := range int(a.Len()) {
			conds = append(conds, u.unhashable(a.Elem(), load(x, fmt.Sprint(i*size(a.Elem())+1), a.Elem()))...)
		}
	} else if types.IsInterface(t) && len(u.uncomparable()) > 0 {
		conds = []string{"Unhashable(" + x + ")"}
	}
	return conds
}

// unhashableOperator defines when an interface value has no hash.
func (u *usage) unhashableOperator() string {
	numbers := u.uncomparable()
	if len(numbers) == 0 {
		return ""
	}
	cases := fmt.Sprintf("x[1] \\in {%s} -> TRUE", strings.Join(numbers, ", "))
	for i, t := range u.types {
		if u.boxed[i+1] && types.Comparable(t) {
			if conds := u.unhashable(t, "x[2]"); len(conds) > 0 {
				cases += fmt.Sprintf("\n    [] x[1] = %d -> %s", i+1, strings.Join(conds, " \\/ "))
			}
		}
	}
	return "\\* Whether interface value x cannot be the key of a map.\nRECURSIVE Unhashable(_)\nUnhashable(x) ==\n  CASE " +
		cases + "\n    [] OTHER -> FALSE\n\n"
}

// formatMap shows the entries of a map in the order of their keys.
func (u *usage) formatMap(mem, entries []any, t *types.Map, depth int) string {
	if depth < 0 && len(entries) > 0 {
		return "map[...]"
	}
	type entry struct {
		num       float64 // the key, if it is a number
		key, text string
	}
	var list []entry
	for _, e := range entries {
		e := e.([]any)
		num, _ := e[0].(float64)
		key := u.formatValue(mem, e[0], t.Key(), depth)
		list = append(list, entry{num, key, key + ":" + u.formatValue(mem, e[1], t.Elem(), depth)})
	}
	slices.SortFunc(list, func(a, b entry) int {
		return cmp.Or(cmp.Compare(a.num, b.num), strings.Compare(a.key, b.key))
	})
	var shown []string
	for _, e := range list[:min(len(list), maxShown)] {
		shown = append(shown, e.text)
	}
	if len(list) > maxShown {
		shown = append(shown, "...")
	}
	return "map[" + strings.Join(shown, " ") + "]"
}
