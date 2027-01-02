package translate

import (
	"cmp"
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The model holds one call stack per goroutine. A frame records the point the
// goroutine has reached in a function and the local values still needed there.
//
// A step runs one shared operation (the reason the goroutine stopped at that
// point) and then all the local code up to the next one. Local code cannot
// affect other goroutines, so nothing is lost by not interleaving it.

// Limits on the local code in one step. Reaching one only splits the step. A step has at
// most about 2^maxBranches ways through it, each with the code that follows.
const (
	maxBranches = 6
	maxInlined  = 6

	// maxCopying is after how many branches a step ends where branches meet, as each way there
	// has a copy of what follows.
	maxCopying = 3
)

// maxDefined limits the definitions in a step of code that runs alone. TLC goes through
// them one by one to look one up, so a step takes time quadratic in their number.
const maxDefined = 200

// firstCaptured is the index of the first captured variable in a function value. It
// comes after the number of the function.
const firstCaptured = 2

// maxDepth limits calls where a step cannot be split.
const maxDepth = 30

type compiler struct {
	pkg       *Package
	points    map[pointKey]*point
	reached   []*point // the same in the order in which they were reached
	from      *point   // whose step is being translated, if any
	endless   *endless
	uses      *usage
	guesses   bool // whether the program may never get to that step
	ran       bool // whether it got there in an earlier round
	formats   bool // whether it got to the source of package fmt in one
	logs      bool // whether it has got to the text of a logger
	guessed   bool // whether a step stops early because of that
	chains    bool // whether local steps also do those after them, see chains.go
	setup     *relevance
	inits     map[*ssa.Function]*relevance // the same, by package initializer
	names     map[ssa.Value]string         // TLA+ names of globals and local values
	sites     map[*ssa.Defer]int
	callKinds []int // of the pending calls, by the number of their defer statement
	receivers []receiver
	pure      map[*ssa.Function]bool // the answers of isPure
	privates  map[ssa.Value]bool     // see private
	choosing  map[any]bool           // the calls that loop over a map, by the keys of separate
	choices   int                    // how many loops over maps there are in invariants so far
	entries   []entry
	recovers  bool            // whether a goroutine can unwind and the program goes on
	exits     bool            // whether it can do so because of runtime.Goexit
	tables    map[string]bool // the names of typeTables that the module needs

	// Whether the code being translated runs while the packages are initialized, before
	// there is another goroutine. No one can notice then what it reads and writes, nor
	// where its steps end.
	alone bool

	refused    []refusal       // the steps that are not translated
	stops      []stop          // where steps end, see refuse
	stopNumber map[stopKey]int // their indexes
	limits     []string        // the places of limits, see limits.go
	loops      []string        // those of loops, see maploops.go
	mapLoops   map[*ssa.Next]*mapLoop
	model      *ssa.Function
	ahead      *ahead // the setup that is done before TLC starts
}

func newCompiler(pkg *Package, uses *usage) *compiler {
	return &compiler{
		pkg:       pkg,
		points:    map[pointKey]*point{},
		reached:   nil,
		from:      nil,
		guesses:   false,
		ran:       false,
		formats:   false,
		logs:      false,
		guessed:   false,
		chains:    false,
		setup:     nil,
		limits:    nil,
		loops:     nil,
		mapLoops:  map[*ssa.Next]*mapLoop{},
		model:     nil,
		endless:   newEndless(),
		uses:      uses,
		inits:     map[*ssa.Function]*relevance{},
		names:     map[ssa.Value]string{},
		sites:     map[*ssa.Defer]int{},
		callKinds: nil,
		receivers: nil,
		pure:      map[*ssa.Function]bool{},
		privates:  map[ssa.Value]bool{},
		choosing:  map[any]bool{},
		choices:   0,
		entries:   nil,
		recovers:  uses.recovers || uses.exits,
		exits:     uses.exits,
		tables:    map[string]bool{},

		alone: false,

		refused:    nil,
		stops:      nil,
		stopNumber: map[stopKey]int{},
		ahead:      nil,
	}
}

func (c *compiler) unsupportedf(pos token.Pos, format string, args ...any) {
	panic(c.unsupportedError(pos, format, args...))
}

func (c *compiler) unsupportedError(pos token.Pos, format string, args ...any) *UnsupportedError {
	what := fmt.Sprintf(format, args...)

	if from, function := c.outsideLibrary(pos); function != nil {
		if !c.pkg.inShim(pos) {
			what = fmt.Sprintf("calling %s: %s (%s)", function, what, c.pkg.libraryLine(pos))
		}

		pos = from
	}

	return &UnsupportedError{Pos: c.pkg.fset.Position(pos), What: what}
}

// spot is a place in the code: before an instruction, or at a deferred call that
// the instruction makes.
type spot struct {
	block *ssa.BasicBlock
	index int
	instr ssa.Instruction // at that index, if the block has one
	site  *ssa.Defer      // of the deferred call, if any
}

// startOf returns the first spot of block.
func startOf(block *ssa.BasicBlock) spot { return spotAt(block, 0) }

// spotAt returns the spot before the instruction with the given index.
func spotAt(block *ssa.BasicBlock, index int) spot {
	place := spot{block, index, nil, nil}
	if index < len(block.Instrs) {
		place.instr = block.Instrs[index]
	}

	return place
}

// next returns the spot after the instruction at s.
func (s spot) next() spot { return spotAt(s.block, s.index+1) }

// deferring returns the deferred call of site at s, or s itself if that is nil.
func (s spot) deferring(site *ssa.Defer) spot { return spot{s.block, s.index, s.instr, site} }

// frame is a function being run by the current step.
type frame struct {
	fn      *ssa.Function
	env     map[ssa.Value]string
	defers  string // the pending deferred calls, last one last; empty if fn has none
	visited map[*ssa.BasicBlock]bool
	loops   map[*ssa.BasicBlock]string // the operators of the loops being translated
	joins   map[*ssa.BasicBlock]*join  // and of the code after branches
	panic   string                     // the panic, while unwinding from one, and empty otherwise
	at      spot                       // the call being made, for all but the top frame
}

func newFrame(function *ssa.Function) *frame {
	entered := &frame{
		fn:      function,
		env:     map[ssa.Value]string{},
		defers:  "",
		visited: map[*ssa.BasicBlock]bool{},
		loops:   map[*ssa.BasicBlock]string{},
		joins:   map[*ssa.BasicBlock]*join{},
		panic:   "",
		at:      spot{nil, 0, nil, nil},
	}
	if len(deferSites(function)) > 0 {
		entered.defers = noDefers
	}

	return entered
}

// mode says what code is being translated for.
type mode int

const (
	stepping  mode = iota // a step of a goroutine
	invariant             // an invariant, which must be a single expression
	whole                 // a call that must be one too, see runsWhole
)

func (m mode) String() string { return [...]string{"a step", "an invariant", "a call in one step"}[m] }

// run is the state of the current step along one path through the code.
type run struct {
	mode     mode
	base     string // the frames below those entered in this step
	frames   []*frame
	mem      string // memory as this step has left it so far
	changes  int    // how often it has changed
	maker    string // the goroutine that new variables belong to
	branches int
	defined  map[string]int      // the names, with the last number that each got after it, or 1
	fresh    map[string]bool     // addresses that only this step knows
	slots    map[string]slot     // those of parts of the variables that it made
	held     []held              // the ones among these that are not in memory yet
	written  string              // memory without them, if there are any
	parts    map[string][]string // of the tuples that it made, see known.go
	atomic   int                 // if not 0, all frames from this one on run in this step
	outer    int                 // how many frames there are around these, see apart
	pairs    bool                // whether the result is <<value, memory>>
	rounds   string              // how many iterations came before this, in an invariant
	unnamed  bool                // whether values get no names, see ahead
	setting  ssa.Instruction     // of a package initializer, that this code is or runs for, if known
}

func newRun(purpose mode, base, maker string) *run {
	return &run{
		mode: purpose, base: base, frames: nil, mem: "mem", changes: 0, maker: maker, branches: 0,
		defined: map[string]int{}, fresh: map[string]bool{}, slots: map[string]slot{}, held: nil, written: "",
		parts:  map[string][]string{},
		atomic: 0, outer: 0, pairs: false, rounds: "0", unnamed: false, setting: nil,
	}
}

func (r *run) top() *frame { return r.frames[len(r.frames)-1] }

func (r *run) push(function *ssa.Function) *frame {
	entered := newFrame(function)
	r.frames = append(r.frames, entered)

	return entered
}

func (r *run) clone() *run {
	copied := *r
	copied.defined, copied.fresh, copied.parts = maps.Clone(r.defined), maps.Clone(r.fresh), maps.Clone(r.parts)
	copied.slots, copied.held = maps.Clone(r.slots), nil // a run is not copied while it holds variables back
	copied.frames = make([]*frame, len(r.frames))

	for i, old := range r.frames {
		entered := *old
		entered.env, entered.visited = maps.Clone(old.env), maps.Clone(old.visited)
		entered.loops, entered.joins = maps.Clone(old.loops), maps.Clone(old.joins)
		copied.frames[i] = &entered
	}

	return &copied
}

// newName returns base, or base with a number if it is taken.
func (r *run) newName(base string) string {
	last := r.defined[base]
	if last == 0 {
		r.defined[base] = 1

		return base
	}

	for { // some steps have thousands of names for memory
		last++

		name := base + "_" + strconv.Itoa(last)
		if r.defined[name] == 0 {
			r.defined[base], r.defined[name] = last, 1

			return name
		}
	}
}

// let returns TLA+ text that defines a name for expr, and the name.
func (r *run) let(base, expr string) (string, string) {
	name := r.newName(base)

	return fmt.Sprintf("LET %s == %s IN\n", name, expr), name
}

// free returns the address that the next variable gets if it has count cells.
func (r *run) free(count string) string {
	return fmt.Sprintf("Free(%s, %s, %s)", r.mem, r.maker, count)
}

// extend adds a variable with the given cells to memory.
func (r *run) extend(cells string) string {
	return r.setMem(fmt.Sprintf("Extend(%s, %s, %s)", r.mem, r.maker, cells))
}

// setMem makes expr the memory from here on.
//
// TLC works out a definition when it is first needed, and memory often is not until
// the end of the step. It then takes a deeper stack for each change that memory has
// had. So a long step needs it every now and then on its way.
func (r *run) setMem(expr string) string {
	const often = 50

	text, name := r.let("mem1", expr)
	r.mem = name

	if r.changes++; r.changes%often == 0 {
		text += fmt.Sprintf("IF Len(%s) = 0 THEN Assert(FALSE, \"no memory\") ELSE\n", name)
	}

	return text
}

// setCell gives the cell at addr the value val, in which @ is the old one.
func (r *run) setCell(addr, val string) string {
	return r.setMem(fmt.Sprintf("[%s EXCEPT !%s = %s]", r.mem, place(addr), val))
}

// state is what a step results in.
func (r *run) state(stack string) string {
	return fmt.Sprintf("[stack |-> %s, mem |-> %s]", stack, r.mem)
}

// bind gives val the value expr in the top frame. It returns the text for that, if any.
func (c *compiler) bind(cur *run, val ssa.Value, expr string) string {
	if cur.unnamed || isSimple(expr) {
		cur.top().env[val] = expr

		return ""
	}

	text, name := cur.let(c.name(val), expr)
	cur.top().env[val] = name

	if parts, ok := cur.parts[expr]; ok {
		cur.parts[name] = parts
	}

	return text
}

func (c *compiler) operand(cur *run, val ssa.Value, pos token.Pos) string {
	switch node := val.(type) {
	case *ssa.Const:
		if isDuration(node.Type()) {
			c.uses.clock.mention(node)
		} else if isInt64(node.Type()) && node.Value != nil && !isShim(cur.top().fn) {
			c.uses.clock.mentionInt(node)
		}

		return c.literal(node, pos)
	case *ssa.Global:
		return c.name(c.global(node, pos))
	case *ssa.Function:
		return cur.assemble(c.funcValue(node, nil, pos))
	}

	expr, ok := cur.top().env[val]
	if !ok {
		c.unsupportedf(pos, "%s (internal error: %s has no value)", val, val.Name())
	}

	return expr
}

func isInt64(typ types.Type) bool { return types.Identical(typ.Underlying(), types.Typ[types.Int64]) }

// splits reports whether the step can end anywhere, as nothing else can happen there.
func (c *compiler) splits(cur *run) bool {
	return c.alone && cur.mode == stepping && cur.atomic == 0
}

// startsGoroutine notes that the code does so. If it was taken to run alone, the next
// translation does not do that.
func (c *compiler) startsGoroutine() { c.uses.early = c.uses.early || c.alone }

// walk translates the code from at to the end of the step. The result is an
// expression for the new state of the goroutine and memory. For an invariant it
// is the function's result.
func (c *compiler) walk(cur *run, here spot) string {
	var out strings.Builder

	for ; here.index < len(here.block.Instrs); here = here.next() {
		if len(cur.frames) == 1 && c.alone && c.inits[cur.top().fn] != nil {
			cur.setting = here.instr
		}

		if c.splits(cur) && len(cur.defined) > maxDefined {
			return out.String() + c.release(cur, here.instr) + c.stop(cur, local, here)
		}

		if c.passesOver(cur, here.instr) {
			if _, branches := here.instr.(*ssa.If); branches { // neither way does anything relevant
				return out.String() + c.release(cur, here.instr) + c.jump(cur, here.block, 0)
			}

			continue
		}

		var done bool

		out.WriteString(c.unlessUnsupported(cur, func() string {
			done = true // unless exec returns

			var text string

			text, done = c.exec(cur, here)

			return text
		}))

		if done {
			return out.String()
		}
	}

	panic("translate: block without a terminator")
}

// passesOver reports whether the module has nothing for an instruction.
func (c *compiler) passesOver(cur *run, instr ssa.Instruction) bool {
	switch inst := instr.(type) {
	case *ssa.If:
		return c.skips(cur, inst)
	case *ssa.Jump, *ssa.Return:
		return false
	default:
		return c.skips(cur, inst) || leftOut(inst)
	}
}

func (c *compiler) onlyInSteps(cur *run, pos token.Pos) {
	if cur.mode != stepping {
		c.unsupportedf(pos, "an invariant that does more than read variables")
	}
}

// jump follows edge number succ out of block.
func (c *compiler) jump(cur *run, block *ssa.BasicBlock, succ int) string {
	return c.unlessUnsupported(cur, func() string { return c.jumpTo(cur, block, succ) })
}

func (c *compiler) jumpTo(cur *run, block *ssa.BasicBlock, succ int) string {
	target := block.Succs[succ]
	if c.from != nil && c.endless.has(block, target) {
		c.from.repeats = true
	}

	text := c.endLoops(cur, spotAt(target, firstNonPhi(target)))
	vals := c.phiValues(cur, block, succ)

	frame := cur.top()
	if meeting := frame.joins[target]; meeting != nil && frame.loops[target] == "" {
		if meeting.defined {
			c.unsupportedf(c.pos(spotAt(target, len(vals)).instr), "a goto into a loop in %s", cur.mode)
		}

		meeting.arrivals = append(meeting.arrivals, vals)

		return text + apply(meeting.name, stateAt(cur, target, vals))
	}

	return text + c.arrive(cur, target, vals)
}

// phiValues returns the values of the phis after edge number succ out of block. All
// phis of a block take their values at once. Those that are not relevant have none.
func (c *compiler) phiValues(cur *run, block *ssa.BasicBlock, succ int) []string {
	target, pred := block.Succs[succ], predIndex(block, succ)

	vals := make([]string, firstNonPhi(target))
	for index := range vals {
		phi := as[ssa.Phi](target.Instrs[index])
		if c.skips(cur, phi) {
			continue
		}

		c.checkType(phi.Type(), phi.Pos())
		vals[index] = c.operand(cur, phi.Edges[pred], phi.Pos())
	}

	return vals
}

// follow goes on at the start of target, given the values of its phis.
func (c *compiler) follow(cur *run, target *ssa.BasicBlock, vals []string) string {
	frame, start := cur.top(), spotAt(target, len(vals))

	for i, val := range vals {
		frame.env[as[ssa.Phi](target.Instrs[i])] = val
	}

	switch {
	case cur.mode != stepping && frame.visited[target]:
		c.unsupportedf(c.pos(start.instr), "a goto into a loop in %s", cur.mode)
	case cur.mode == stepping && c.endsBefore(cur, target):
		first := start
		for isDebug(first.instr) {
			first = first.next()
		}

		if op, _ := sharedOp(first.instr); op == Atomic && cur.atomic == 0 {
			return c.stop(cur, shared, first) // the step would end there in any case
		}

		return c.stop(cur, local, start)
	}

	frame.visited[target] = true

	return c.walk(cur, start)
}

// endsBefore reports whether a step ends before target. Code that runs alone does so wherever
// branches meet, so that what follows is not in the module once for each of them.
func (c *compiler) endsBefore(cur *run, target *ssa.BasicBlock) bool {
	copies := cur.atomic == 0 && cur.branches >= maxCopying

	return cur.top().visited[target] || cur.branches > maxBranches || (c.splits(cur) || copies) && len(target.Preds) > 1
}

// enter starts running function in a new frame. The arguments are vals if these are known.
func (c *compiler) enter(cur *run, function *ssa.Function, closure string, args []string, vals []ssa.Value) string {
	function = c.variant(function)
	c.lend(function, vals)

	enter := func(cur *run) string { return c.enterHere(cur, function, closure, args) }

	if len(function.Blocks) == 1 {
		return enter(cur)
	}

	return c.separate(cur, function, function.Signature, enter)
}

// enterHere enters function as a part of the expression so far.
func (c *compiler) enterHere(cur *run, function *ssa.Function, closure string, args []string) string {
	start := startOf(function.Blocks[0])

	frame := cur.push(function)
	for i, param := range function.Params {
		frame.env[param] = args[i]
	}

	for i, captured := range function.FreeVars {
		frame.env[captured] = cur.part(closure, firstCaptured+i)
	}

	if cur.mode != stepping {
		if cur.outer+len(cur.frames) > maxDepth {
			c.unsupportedf(function.Pos(), "recursion in %s", cur.mode)
		}
	} else if cur.atomic == 0 && (len(cur.frames) > maxInlined || cur.branches > maxBranches) ||
		c.splits(cur) && len(function.Blocks) > 1 {
		return c.stop(cur, local, start)
	}

	frame.visited[start.block] = true

	return c.walk(cur, start)
}

// ret returns from the top frame.
func (c *compiler) ret(cur *run, vals []string) string {
	val := cur.assemble(vals)
	if len(vals) == 1 {
		val = vals[0]
	}

	if len(cur.frames) > 1 { // the call was made in this step
		return c.returnTo(cur, len(vals) > 0, val)
	}

	switch {
	case cur.pairs:
		return fmt.Sprintf("<<%s, %s>>", val, cur.mem)
	case cur.mode != stepping:
		return val
	case len(vals) == 0 || cur.base == noFrames:
		return cur.state(cur.base)
	default:
		return cur.state(fmt.Sprintf("Return(%s, %s)", cur.base, val))
	}
}

// returnTo goes on in the frame that made the call, which has the result val if
// hasResult.
func (c *compiler) returnTo(cur *run, hasResult bool, val string) string {
	cur.frames = cur.frames[:len(cur.frames)-1]
	if len(cur.frames) < cur.atomic {
		cur.atomic = 0
	}

	return c.goOn(cur, hasResult, val)
}

// goOn goes on in the top frame after the call that it is at.
func (c *compiler) goOn(cur *run, hasResult bool, val string) string {
	frame := cur.top()
	if frame.panic != "" { // on to its next deferred call
		return c.stop(cur, unwind, startOf(frame.fn.Recover))
	}

	call, ok := frame.at.instr.(*ssa.Call)
	if !ok { // back to RunDefers, for the next deferred call
		return c.stop(cur, local, frame.at)
	}

	var text string
	if hasResult {
		text = c.bind(cur, call, val)
	}

	return text + c.walk(cur, frame.at.next())
}

// stop ends the step just before at.
func (c *compiler) stop(cur *run, kind pointKind, here spot) string {
	return c.stopAt(cur, here.key(kind))
}

func (c *compiler) stopAt(cur *run, key pointKey) string {
	if cur.mode != stepping {
		c.unsupportedf(c.pos(key.instr), "%s (internal error: a step in %s)", describe(key.instr), cur.mode)
	}

	frames := c.waiting(cur.frames[:len(cur.frames)-1])

	frames = append(frames, c.record(c.point(key), cur.top(), ""))
	if cur.base == noFrames {
		return cur.state(tuple(frames))
	}

	return cur.state(cur.base + " \\o " + tuple(frames))
}

// waiting returns the states of frames that wait for a call to return.
func (c *compiler) waiting(frames []*frame) []string {
	out := make([]string, 0, len(frames)+1)

	for _, frame := range frames {
		if frame.panic != "" {
			out = append(out, c.record(c.unwindPoint(frame.fn), frame, "0"))

			continue
		}

		ret := "0" // set, but not used, by deferred calls
		if call, ok := frame.at.instr.(*ssa.Call); ok {
			ret = zeroResult(call.Call.Signature().Results())
		}

		out = append(out, c.record(c.point(frame.at.key(resume)), frame, ret))
	}

	return out
}

// record returns the TLA+ value of a frame that stopped at place, with the result
// ret if that is a resume point.
func (c *compiler) record(place *point, entered *frame, ret string) string {
	place.recorded, place.defers = true, place.defers || entered.defers != ""

	fields := []string{fmt.Sprintf("pc |-> %q", place.pc)}
	for _, val := range c.liveAt(place) {
		expr, ok := entered.env[val]
		if !ok {
			c.unsupportedf(val.Pos(), "%s (internal error: live value %s has no value)", val, val.Name())
		}

		fields = append(fields, c.name(val)+" |-> "+expr)
	}

	if entered.defers != "" {
		fields = append(fields, "defers |-> "+entered.defers)
	}

	if place.unwinds() {
		fields = append(fields, "panic |-> "+entered.panic, "ret |-> 0")
	}

	if place.kind == resume {
		fields = append(fields, "ret |-> "+ret)

		if c.recovers && entered.defers != "" {
			c.unwindPoint(place.block.Parent()) // a call may panic
		}
	}

	return "[" + strings.Join(fields, ", ") + "]"
}

func zeroResult(results *types.Tuple) string {
	vals := make([]string, 0, results.Len())
	for result := range results.Variables() {
		vals = append(vals, zeroValue(result.Type()))
	}

	if len(vals) == 1 {
		return vals[0]
	}

	return tuple(vals)
}

func (c *compiler) liveness(function *ssa.Function) liveness {
	live := c.pkg.facts.live[c.recovers]
	if live[function] == nil {
		var results valueSet
		if c.recovers && function.Recover != nil { // a panic can lead there from anywhere
			results = newLiveness(function, nil).at(function.Recover, 0)
		}

		live[function] = newLiveness(function, results)
	}

	return live[function]
}

// liveAt returns the local values that a frame stopped at place holds.
func (c *compiler) liveAt(place *point) []ssa.Value {
	function := place.block.Parent()

	var live valueSet
	if val, ok := place.instr.(ssa.Value); ok && place.kind == resume {
		live = c.liveness(function).at(place.block, place.index+1)
		delete(live, val)
	} else {
		live = c.liveness(function).at(place.block, place.index)
	}

	if rel := c.inits[function]; rel != nil {
		maps.DeleteFunc(live, func(v ssa.Value, _ bool) bool { return !rel.has(v) })
	}

	return slices.SortedFunc(maps.Keys(live), compareValues)
}

// compareValues orders the local values of a function, always in the same way.
func compareValues(a, b ssa.Value) int {
	return cmp.Or(strings.Compare(a.Name(), b.Name()), cmp.Compare(a.Pos(), b.Pos()))
}

// requireSource makes sure that the package of global is read, and those that can change it.
func (c *compiler) requireSource(global *ssa.Global, pos token.Pos) {
	path := global.Pkg.Pkg.Path()
	if global.Pkg == c.pkg.ssa || strings.HasPrefix(path, shimPath) {
		return
	}

	c.require(path)

	if c.pkg.followed[path] == nil {
		c.unsupportedf(pos, "%s, a variable that has no model", global)
	}
	// Any package that can reach the variable may change it when it is
	// initialized.
	if c.pkg.graph.standard(path) {
		c.require(c.pkg.setters(path, global.Name())...)
	} else {
		c.require(c.pkg.importers(path)...)
	}
}

// checkTime ends the translation if its time is up.
func (c *compiler) checkTime() {
	err := c.uses.timeUp()
	if err != nil {
		panic(loadError{fmt.Errorf("it did not finish: %w", err)})
	}
}

// global notes that a variable is in use, so that it gets a place in memory, and
// returns the one that stands for it.
func (c *compiler) global(global *ssa.Global, pos token.Pos) *ssa.Global {
	c.checkTime()
	c.require(homeOf(global))

	global = c.pkg.variable(global)
	if why, unset := c.uses.unset[global.String()]; unset {
		panic(&why)
	}

	c.requireSource(global, pos)

	if by := c.pkg.setterOf(global); by != "" {
		c.unsupportedf(pos, "%s, a variable that is set by %s", c.pkg.qualified(global.Pkg, global.Name()), by)
	}

	if !slices.Contains(c.uses.globals, global) {
		if c.mayWait() && c.setup.takesLong(global, c.guesses) {
			panic(tooSoon{})
		}

		c.uses.globals = append(c.uses.globals, global)
	}

	return global
}

// pos returns the best known source position of instr. Reads of variables have
// none of their own, so it comes from their debug information or, failing that,
// from the instruction that uses them.
func (c *compiler) pos(instr ssa.Instruction) token.Pos {
	if next, ok := instr.(*ssa.Next); ok {
		instr = rangeOf(next)
	}

	if instr.Pos().IsValid() {
		return instr.Pos()
	}

	if val, ok := instr.(ssa.Value); ok {
		if pos, ok := c.debugPositions(instr.Parent())[val]; ok {
			return pos
		}
	}

	block := instr.Block()
	for _, next := range block.Instrs[c.pkg.facts.order.index(instr):] {
		if next.Pos().IsValid() {
			return next.Pos()
		}
	}

	return block.Parent().Pos()
}

// debugPositions returns the first position at which the source of function uses
// each value.
func (c *compiler) debugPositions(function *ssa.Function) map[ssa.Value]token.Pos {
	if known := c.pkg.facts.positions[function]; known != nil {
		return known
	}

	positions := map[ssa.Value]token.Pos{}

	for _, block := range function.Blocks {
		for _, instr := range block.Instrs {
			if ref, ok := instr.(*ssa.DebugRef); ok && !ref.IsAddr {
				if _, seen := positions[ref.X]; !seen {
					positions[ref.X] = ref.Expr.Pos()
				}
			}
		}
	}

	c.pkg.facts.positions[function] = positions

	return positions
}

// name returns the TLA+ name of a global or local value. The numbered prefix
// keeps names unique and clear of TLA+'s reserved words.
func (c *compiler) name(val ssa.Value) string {
	if known, ok := c.names[val]; ok {
		return known
	}

	prefix := "v"
	if _, ok := val.(*ssa.Global); ok {
		prefix = "g"
	}

	name := fmt.Sprintf("%s%d_%s", prefix, len(c.names)+1, clean(val.Name()))
	c.names[val] = name

	return name
}

// clean replaces the characters that TLA+ does not allow in names.
func clean(text string) string {
	return strings.Map(func(r rune) rune {
		if r == '_' || '0' <= r && r <= '9' || 'a' <= r && r <= 'z' || 'A' <= r && r <= 'Z' {
			return r
		}

		return '_'
	}, text)
}

func tuple(vals []string) string { return "<<" + strings.Join(vals, ", ") + ">>" }

func indent(s string) string { return strings.ReplaceAll(s, "\n", "\n  ") }

func indentBy(n int, s string) string {
	return strings.ReplaceAll(s, "\n", "\n"+strings.Repeat(" ", n))
}

func describe(instr ssa.Instruction) string {
	switch instr.(type) {
	case *ssa.MakeInterface, *ssa.ChangeInterface, *ssa.TypeAssert:
		return "interfaces"
	default:
		return fmt.Sprintf("this code (%T)", instr)
	}
}
