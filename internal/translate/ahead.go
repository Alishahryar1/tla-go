package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Packages can have large tables, like those of package unicode. TLC would need a definition
// for each of their cells, and a copy of all memory. But most programs start with much that
// is known without running them, as only one goroutine is there yet. So the translator runs
// the setup until it gets to something that it does not know, and TLC starts from there.
// The compiler of Go does the same for package variables, see its package staticinit.

const (
	// firstMade is the address of the first variable that is made ahead, see Address.
	firstMade = 1 << 30
	// maxMade is how many cells these can have.
	maxMade = 1 << 19
	// maxCells is the size of the largest variable that is made ahead.
	maxCells = 1 << 14
)

// ahead is the state of the setup as far as the translator has run it. All values are
// expressions that do not depend on the state of TLC.
type ahead struct {
	c       *compiler
	cur     *run
	globals map[*ssa.Global][]string // the cells of the variables that it has used
	made    []string                 // the cells of those that it has made
	tables  map[int]*table           // the maps in these, by index
	places  map[string]cellPlace     // of the addresses in use, by their text
}

// cellPlace is a cell of a package variable or, if global is nil, one of those made.
type cellPlace struct {
	global *ssa.Global
	index  int
}

// table is a map whose keys are all known.
type table struct {
	keys []string
	vals map[string]string
}

func (c *compiler) newAhead() *ahead {
	cur := newRun(stepping, noFrames, "1")
	cur.unnamed = true

	return &ahead{
		c: c, cur: cur, globals: map[*ssa.Global][]string{}, made: nil,
		tables: map[int]*table{}, places: map[string]cellPlace{},
	}
}

// run runs the initializer of a package. It returns the frames from which TLC goes on, if
// it does not get to the end.
func (a *ahead) run(init *ssa.Function) []string {
	a.cur.frames = []*frame{newFrame(init)}
	a.cur.top().visited[init.Blocks[0]] = true
	here, runs := startOf(init.Blocks[0]), true

	for len(a.cur.frames) > 0 {
		var next spot

		why := catchUnsupported(func() { next, runs = a.next(here) })
		if why != nil || !runs {
			last := len(a.cur.frames) - 1

			return append(a.c.waiting(a.cur.frames[:last]), a.c.record(a.c.point(here.key(local)), a.cur.top(), ""))
		}

		here = next
	}

	return nil
}

// next runs the instruction at a spot and returns the one after it. It returns false, and has
// changed nothing, if what that does is not known.
func (a *ahead) next(here spot) (spot, bool) {
	if a.c.passesOver(a.cur, here.instr) {
		if _, branches := here.instr.(*ssa.If); branches { // neither way does anything relevant
			return a.follow(here, 0)
		}

		return here.next(), true
	}

	switch inst := here.instr.(type) {
	case *ssa.Jump:
		return a.follow(here, 0)
	case *ssa.If:
		succ := slices.Index([]string{tlaTrue, tlaFalse}, a.c.operand(a.cur, inst.Cond, a.c.pos(inst)))
		if succ < 0 {
			return here, false
		}

		return a.follow(here, succ)
	case *ssa.Return:
		return a.leave(inst), true
	case *ssa.Call:
		if worksOut(inst) {
			return here.next(), a.exec(here)
		}

		return a.enter(here, inst)
	default:
		return here.next(), a.exec(here)
	}
}

// follow goes on after edge number succ out of a block, but not around a loop.
func (a *ahead) follow(here spot, succ int) (spot, bool) {
	target, frame := here.block.Succs[succ], a.cur.top()
	if frame.visited[target] {
		return here, false
	}

	frame.visited[target] = true

	vals := a.c.phiValues(a.cur, here.block, succ)
	for index, val := range vals {
		frame.env[as[ssa.Phi](target.Instrs[index])] = val
	}

	return spotAt(target, len(vals)), true
}

// callee returns the function that is called if there is nothing special about it.
func (a *ahead) callee(call *ssa.Call) *ssa.Function {
	if op, _ := sharedOp(call); op != None || call.Call.StaticCallee() == nil || typeArgument(&call.Call) != nil {
		return nil
	}

	if a.c.wholeFunction(a.cur, call) != nil || a.c.readingFor(call) != nil {
		return nil
	}

	function, _ := a.c.pkg.callee(&call.Call)
	if function == nil || !hasBody(function) || function.Recover != nil || len(deferSites(function)) > 0 {
		return nil
	}

	return function
}

// enter goes on in the function that is called.
func (a *ahead) enter(here spot, call *ssa.Call) (spot, bool) {
	if onlyRetypes(call.Call.StaticCallee()) {
		return here.next(), a.give(call, a.value(call.Call.Args[0]))
	}

	function := a.callee(call)
	if function == nil || len(a.cur.frames) > maxDepth {
		return here, false
	}

	closure, args := a.c.evaluate(a.cur, call)
	a.c.entered(function, a.c.pos(call))
	function = a.c.variant(function)
	a.c.lend(function, a.c.lentBy(here))

	a.cur.top().at = here

	entered := a.cur.push(function)
	entered.visited[function.Blocks[0]] = true

	for index, param := range function.Params {
		entered.env[param] = args[index]
	}

	for index, captured := range function.FreeVars {
		entered.env[captured] = a.cur.part(closure, firstCaptured+index)
	}

	return startOf(function.Blocks[0]), true
}

// leave returns to the caller, if any.
func (a *ahead) leave(inst *ssa.Return) spot {
	vals := make([]string, len(inst.Results))
	for index, val := range inst.Results {
		a.c.checkCopy(val, a.c.pos(inst))
		vals[index] = a.c.operand(a.cur, val, a.c.pos(inst))
	}

	a.cur.frames = a.cur.frames[:len(a.cur.frames)-1]
	if len(a.cur.frames) == 0 {
		return spot{nil, 0, nil, nil}
	}

	caller := a.cur.top()

	switch call := as[ssa.Call](caller.at.instr); len(vals) {
	case 0:
	case 1:
		caller.env[call] = vals[0]
	default:
		caller.env[call] = a.cur.assemble(vals)
	}

	return caller.at.next()
}

// exec runs an instruction that the next one follows. It translates it first, as for a step,
// for all that this checks and notes.
func (a *ahead) exec(here spot) bool {
	if !runsAhead(here.instr) {
		return false
	}

	a.cur.changes = 0
	clear(a.cur.defined) // names of definitions that nothing uses

	text, done := a.c.exec(a.cur, here)
	if done || strings.HasPrefix(text, "IF ") || strings.Contains(withoutText(text), "Track(") {
		return false // it may crash, or the clock needs to know of it
	}

	return a.apply(here.instr)
}

// apply does what instr does. It returns false if that is not known.
func (a *ahead) apply(instr ssa.Instruction) bool {
	val, _ := instr.(ssa.Value)

	switch inst := instr.(type) {
	case *ssa.Alloc, *ssa.MakeMap:
		return a.allocate(val)
	case *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Slice:
		return a.locate(val)
	case *ssa.Store:
		return a.store(inst)
	case *ssa.MapUpdate:
		return a.set(inst)
	case *ssa.MakeInterface, *ssa.MakeClosure, *ssa.ChangeInterface, *ssa.ChangeType:
		_, ok := a.cur.top().env[val] // not if it is only made to panic with

		return ok
	case *ssa.DebugRef:
		return true
	default:
		return a.compute(val)
	}
}

// compute does it for an instruction that at most has a result, val.
func (a *ahead) compute(val ssa.Value) bool {
	if call, ok := val.(*ssa.Call); ok && call.Call.Signature().Results().Len() == 0 {
		return a.cur.changes == 0
	}

	if load, ok := val.(*ssa.UnOp); ok && load.Op == token.MUL {
		return a.load(load)
	}

	expr := a.cur.top().env[val]

	return isSimple(expr) || knownValue.MatchString(expr)
}

// worksOut reports whether call is of a function without a body that only calculates with a
// time or finds a type.
func worksOut(call *ssa.Call) bool {
	function := call.Call.StaticCallee()

	return typeArgument(&call.Call) != nil || isCast(&call.Call) || isField(&call.Call) ||
		function != nil && isShim(function) && len(function.Blocks) == 0 &&
			slices.Contains([]string{
				dateCall, eraCall, "offset", "timeAt", "mark", typeInCall, numberOfCall, asTypeCall,
				"typeInt", "typeBool", "typeText", "typeOther", "partInt", "partBool", "partText", "partOther",
				"unboxed", "boxed", "shift", "cut", "pick", "numberOfCell",
			}, function.Name())
}

// runsAhead reports whether instr is one of those that exec knows.
func runsAhead(instr ssa.Instruction) bool {
	switch inst := instr.(type) {
	case *ssa.Call:
		return worksOut(inst)
	case *ssa.Alloc, *ssa.MakeMap, *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Slice, *ssa.Store, *ssa.MapUpdate, *ssa.UnOp,
		*ssa.MakeInterface, *ssa.MakeClosure, *ssa.ChangeInterface, *ssa.ChangeType, *ssa.BinOp, *ssa.Extract,
		*ssa.Field, *ssa.TypeAssert, *ssa.Convert, *ssa.DebugRef:
		return true
	default:
		return false
	}
}

func (a *ahead) value(val ssa.Value) string { return a.c.operand(a.cur, val, val.Pos()) }

func (a *ahead) give(val ssa.Value, expr string) bool {
	a.cur.top().env[val] = expr

	return true
}

// allocate gives val the address of a new variable.
func (a *ahead) allocate(val ssa.Value) bool {
	cells := []string{newMap}
	if inst, ok := val.(*ssa.Alloc); ok {
		cells = zeros(elem(inst.Type()))
	} else {
		a.tables[len(a.made)] = &table{nil, map[string]string{}}
	}

	if len(cells) > maxCells || len(a.made)+len(cells) > maxMade {
		return false
	}

	index := len(a.made)
	a.made = append(a.made, cells...)

	return a.give(val, a.address(cellPlace{nil, index}))
}

// address returns the address of a cell and notes what it stands for.
func (a *ahead) address(place cellPlace) string {
	var text string

	switch {
	case place.global == nil:
		text = strconv.Itoa(firstMade + place.index)
	case place.index == 0:
		text = a.c.name(place.global)
	default:
		text = fmt.Sprintf("%s + %d", a.c.name(place.global), place.index)
	}

	a.places[text] = place
	a.cur.fresh[text] = true // it is not nil

	return text
}

// find returns the variable that expr is the address of and the index of the cell there.
func (a *ahead) find(pointer ssa.Value) (cellPlace, bool) {
	if global, ok := pointer.(*ssa.Global); ok {
		return cellPlace{a.c.global(global, global.Pos()), 0}, true
	}

	at, ok := a.places[a.value(pointer)]

	return at, ok
}

// cells returns count cells from place on, or nil if there are not as many.
func (a *ahead) cells(place cellPlace, count int) []string {
	all := a.made
	if place.global != nil {
		if _, ok := a.globals[place.global]; !ok {
			a.globals[place.global] = zeros(elem(place.global.Type()))
		}

		all = a.globals[place.global]
	}

	if place.index+count > len(all) {
		return nil
	}

	return all[place.index : place.index+count]
}

// locate gives val the address that it computes, or the slice.
func (a *ahead) locate(val ssa.Value) bool {
	switch inst := val.(type) {
	case *ssa.FieldAddr:
		return a.move(val, inst.X, offset(fieldsOf(elem(inst.X.Type())), inst.Field))
	case *ssa.IndexAddr:
		index, err := strconv.Atoi(a.c.count(a.cur, inst.Index, inst.Pos()))
		array, ok := inst.X.Type().Underlying().(*types.Pointer)

		return err == nil && ok && a.move(val, inst.X, index*size(arrayElem(array)))
	default:
		return a.slice(as[ssa.Slice](inst))
	}
}

// move gives val the address that is some cells after pointer.
func (a *ahead) move(val, pointer ssa.Value, cells int) bool {
	at, ok := a.find(pointer)

	return ok && a.give(val, a.address(cellPlace{at.global, at.index + cells}))
}

func arrayElem(pointer *types.Pointer) types.Type {
	array, _ := arrayOf(pointer.Elem())

	return array.Elem()
}

// slice makes a slice of all of an array, as for a composite literal.
func (a *ahead) slice(inst *ssa.Slice) bool {
	pointer, ok := inst.X.Type().Underlying().(*types.Pointer)
	if !ok || inst.Low != nil || inst.High != nil || inst.Max != nil {
		return false
	}

	array, _ := arrayOf(pointer.Elem())
	length := arrayLen(array)

	return a.give(inst, a.cur.assemble([]string{a.value(inst.X), length, length}))
}

// cellsAt returns the cells of the variable at pointer, or nil if it is not known.
func (a *ahead) cellsAt(pointer ssa.Value) []string {
	place, ok := a.find(pointer)
	if !ok {
		return nil
	}

	return a.cells(place, size(elem(pointer.Type())))
}

func (a *ahead) load(inst *ssa.UnOp) bool {
	cells := a.cellsAt(inst.X)
	if cells == nil {
		return false
	}

	if aggregate(inst.Type()) {
		return a.give(inst, a.cur.assemble(slices.Clone(cells)))
	}

	return a.give(inst, cells[0])
}

func (a *ahead) store(inst *ssa.Store) bool {
	typ := inst.Val.Type()

	cells := a.cellsAt(inst.Addr)
	if cells == nil {
		return false
	}

	vals := []string{a.value(inst.Val)}

	if aggregate(typ) {
		if known, isConst := inst.Val.(*ssa.Const); isConst && known.Value == nil {
			vals = zeros(typ)
		} else {
			vals = a.cur.parts[vals[0]]
		}
	}

	return len(vals) == len(cells) && copy(cells, vals) == len(vals)
}

// set sets an entry of a map. It must be known whether there is one with that key.
func (a *ahead) set(inst *ssa.MapUpdate) bool {
	key := a.value(inst.Key)
	at, ok := a.places[a.value(inst.Map)]

	entries := a.tables[at.index]
	if !ok || at.global != nil || entries == nil || !hasOneText(inst.Key.Type()) || !knownValue.MatchString(key) {
		return false
	}

	if _, ok := entries.vals[key]; !ok {
		entries.keys = append(entries.keys, key)
	}

	entries.vals[key] = a.value(inst.Value)

	return true
}

// memory returns the parts of memory from which TLC starts.
func (a *ahead) memory() string {
	var cells []string

	for _, global := range a.c.uses.globals {
		cells = append(cells, a.cells(cellPlace{global, 0}, size(elem(global.Type())))...)
	}

	if a.c.uses.clock.used {
		cells = append(cells, "NewClock")
	}

	if a.c.uses.shared {
		cells = append(cells, "{}")
	}

	for index, entries := range a.tables {
		a.made[index] = entries.text()
	}

	return tuple(cells) + ",\n           " + tuple(a.made)
}

func (t *table) text() string {
	if len(t.keys) == 0 {
		return newMap
	}

	entries := make([]string, len(t.keys))
	for index, key := range t.keys {
		entries[index] = tuple([]string{key, t.vals[key]})
	}

	return "[entries |-> {" + strings.Join(entries, ", ") + "}, loops |-> {}]"
}
