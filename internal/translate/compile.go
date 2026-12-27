package translate

import (
	"cmp"
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The model holds one call stack per goroutine. A frame records the point the
// goroutine has reached in a function and the local values still needed there.
//
// A step runs one shared operation (the reason the goroutine stopped at that
// point) and then all the local code up to the next one. Local code cannot
// affect other goroutines, so nothing is lost by not interleaving it.

// Limits on the local code in one step. Reaching one only splits the step.
const (
	maxBranches = 6
	maxInlined  = 6
)

// firstCaptured is the index of the first captured variable in a function value. It
// comes after the number of the function.
const firstCaptured = 2

// maxDepth limits calls where a step cannot be split.
const maxDepth = 30

type compiler struct {
	pkg       *Package
	points    map[pointKey]*point
	queue     []*point
	uses      *usage
	inits     map[*ssa.Function]*relevance // of the package initializers
	names     map[ssa.Value]string         // TLA+ names of globals and local values
	sites     map[*ssa.Defer]int
	callKinds []int // of the pending calls, by the number of their defer statement
	receivers []receiver
	live      map[*ssa.Function]liveness
	pure      map[*ssa.Function]bool                    // the answers of isPure
	choosing  map[*ssa.Function]bool                    // the functions that loop over a map, or call one that does
	choices   int                                       // how many loops over maps there are in invariants so far
	positions map[*ssa.Function]map[ssa.Value]token.Pos // from debug information
	entries   []entry
	recovers  bool // whether a goroutine can unwind and the program goes on
	exits     bool // whether it can do so because of runtime.Goexit
}

func newCompiler(pkg *Package, uses *usage) *compiler {
	return &compiler{
		pkg:       pkg,
		points:    map[pointKey]*point{},
		queue:     nil,
		uses:      uses,
		inits:     map[*ssa.Function]*relevance{},
		names:     map[ssa.Value]string{},
		sites:     map[*ssa.Defer]int{},
		callKinds: nil,
		receivers: nil,
		live:      map[*ssa.Function]liveness{},
		pure:      map[*ssa.Function]bool{},
		choosing:  map[*ssa.Function]bool{},
		choices:   0,
		positions: map[*ssa.Function]map[ssa.Value]token.Pos{},
		entries:   nil,
		recovers:  uses.recovers || uses.exits,
		exits:     uses.exits,
	}
}

func (c *compiler) unsupportedf(pos token.Pos, format string, args ...any) {
	what := fmt.Sprintf(format, args...)

	if from, function := c.outsideLibrary(pos); function != nil {
		if !c.pkg.inShim(pos) {
			what = fmt.Sprintf("calling %s: %s (%s)", function, what, c.pkg.libraryLine(pos))
		}

		pos = from
	}

	panic(&UnsupportedError{Pos: c.pkg.fset.Position(pos), What: what})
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
	branches int
	defined  map[string]bool
	fresh    map[string]bool // addresses that only this step knows
	atomic   int             // if not 0, all frames from this one on run in this step
	outer    int             // how many frames there are around these, see apart
	pairs    bool            // whether the result is <<value, memory>>
}

func newRun(purpose mode, base string) *run {
	return &run{
		mode: purpose, base: base, frames: nil, mem: "mem", branches: 0,
		defined: map[string]bool{}, fresh: map[string]bool{}, atomic: 0, outer: 0, pairs: false,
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
	copied.defined, copied.fresh = maps.Clone(r.defined), maps.Clone(r.fresh)
	copied.frames = make([]*frame, len(r.frames))

	for i, old := range r.frames {
		entered := *old
		entered.env, entered.visited, entered.loops = maps.Clone(old.env), maps.Clone(old.visited), maps.Clone(old.loops)
		copied.frames[i] = &entered
	}

	return &copied
}

// newName returns base, or base with a number if it is taken.
func (r *run) newName(base string) string {
	name := base
	for i := 2; r.defined[name]; i++ {
		name = fmt.Sprintf("%s_%d", base, i)
	}

	r.defined[name] = true

	return name
}

// let returns TLA+ text that defines a name for expr, and the name.
func (r *run) let(base, expr string) (string, string) {
	name := r.newName(base)

	return fmt.Sprintf("LET %s == %s IN\n", name, expr), name
}

func (r *run) setMem(expr string) string {
	text, name := r.let("mem1", expr)
	r.mem = name

	return text
}

// setCell gives the cell at addr the value val, in which @ is the old one.
func (r *run) setCell(addr, val string) string {
	return r.setMem(fmt.Sprintf("[%s EXCEPT ![%s] = %s]", r.mem, addr, val))
}

// state is what a step results in.
func (r *run) state(stack string) string {
	return fmt.Sprintf("[stack |-> %s, mem |-> %s]", stack, r.mem)
}

// bind gives val the value expr in the top frame.
func (c *compiler) bind(cur *run, val ssa.Value, expr string) string {
	text, name := cur.let(c.name(val), expr)
	cur.top().env[val] = name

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
		return c.funcValue(node, nil, pos)
	}

	expr, ok := cur.top().env[val]
	if !ok {
		c.unsupportedf(pos, "%s (internal error: %s has no value)", val, val.Name())
	}

	return expr
}

func isInt64(typ types.Type) bool { return types.Identical(typ.Underlying(), types.Typ[types.Int64]) }

// walk translates the code from at to the end of the step. The result is an
// expression for the new state of the goroutine and memory. For an invariant it
// is the function's result.
func (c *compiler) walk(cur *run, here spot) string {
	var out strings.Builder

	for ; here.index < len(here.block.Instrs); here = here.next() {
		switch instr := here.instr.(type) {
		case *ssa.If:
			if c.skips(cur, instr) { // neither way does anything relevant
				return out.String() + c.jump(cur, here.block, 0)
			}
		case *ssa.Jump, *ssa.Return:
		default:
			if c.skips(cur, instr) || leftOut(instr) {
				continue
			}
		}

		text, done := c.exec(cur, here)
		out.WriteString(text)

		if done {
			return out.String()
		}
	}

	panic("translate: block without a terminator")
}

func (c *compiler) onlyInSteps(cur *run, pos token.Pos) {
	if cur.mode != stepping {
		c.unsupportedf(pos, "an invariant that does more than read variables")
	}
}

// jump follows edge number succ out of block.
func (c *compiler) jump(cur *run, block *ssa.BasicBlock, succ int) string {
	target := block.Succs[succ]
	text := c.endLoops(cur, spotAt(target, firstNonPhi(target)))
	vals := c.phiValues(cur, block, succ)

	if cur.mode != stepping && slices.ContainsFunc(target.Preds, target.Dominates) {
		return text + c.loop(cur, target, vals)
	}

	return text + c.follow(cur, target, vals)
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
	case cur.mode == stepping && (frame.visited[target] || cur.branches > maxBranches):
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

// loop translates a jump to the start of a loop, where a step cannot be split.
// The loop is a recursive operator of all that can differ between iterations:
// the phis, with values vals, and memory. What follows the loop is part of it.
func (c *compiler) loop(cur *run, target *ssa.BasicBlock, vals []string) string {
	frame := cur.top()
	args := slices.DeleteFunc(slices.Clone(vals), func(v string) bool { return v == "" })
	texts := textLoops(frame, target)

	for _, inner := range texts {
		args = append(args, frame.env[inner])
	}

	args = append(args, cur.mem)

	name := frame.loops[target]
	if name != "" { // the next iteration
		return fmt.Sprintf("%s(%s)", name, strings.Join(args, ", "))
	}

	name = cur.newName("loop")
	frame.loops[target], frame.visited[target] = name, true

	params := make([]string, 0, len(args))

	for i, val := range vals {
		if val != "" {
			phi := as[ssa.Phi](target.Instrs[i])
			frame.env[phi] = cur.newName(c.name(phi))
			params = append(params, frame.env[phi])
		}
	}

	for _, inner := range texts {
		frame.env[inner] = cur.newName(c.name(inner))
		params = append(params, frame.env[inner])
	}

	cur.mem = cur.newName("mem1")
	params = append(params, cur.mem)

	const margin = 6

	return fmt.Sprintf("LET RECURSIVE %s(%s)\n    %s(%s) ==\n      %s\nIN %s(%s)",
		name, strings.Repeat("_, ", len(params)-1)+"_", name, strings.Join(params, ", "),
		indentBy(margin, c.walk(cur, spotAt(target, len(vals)))), name, strings.Join(args, ", "))
}

// enter starts running function in a new frame.
func (c *compiler) enter(cur *run, function *ssa.Function, closure string, args []string) string {
	function = c.variant(function)
	if cur.mode == stepping || len(cur.frames) == 0 || len(function.Blocks) == 1 || c.choosing[function] {
		return c.enterHere(cur, function, closure, args)
	}

	choices, apart := c.choices, cur.clone()

	text, result := c.enterApart(apart, function, closure, args)
	if c.choices > choices {
		c.choosing[function] = true

		return c.enterHere(cur, function, closure, args)
	}

	return text + c.goOn(apart, function.Signature.Results().Len() > 0, result+"[1]")
}

// enterHere enters function as a part of the expression so far.
func (c *compiler) enterHere(cur *run, function *ssa.Function, closure string, args []string) string {
	start := startOf(function.Blocks[0])

	frame := cur.push(function)
	for i, param := range function.Params {
		frame.env[param] = args[i]
	}

	for i, captured := range function.FreeVars {
		frame.env[captured] = fmt.Sprintf("%s[%d]", closure, firstCaptured+i)
	}

	if cur.mode != stepping {
		if cur.outer+len(cur.frames) > maxDepth {
			c.unsupportedf(function.Pos(), "recursion in %s", cur.mode)
		}
	} else if cur.atomic == 0 && (len(cur.frames) > maxInlined || cur.branches > maxBranches) {
		return c.stop(cur, local, start)
	}

	frame.visited[start.block] = true

	return c.walk(cur, start)
}

// enterApart enters function as an expression of its own, and returns text that
// defines the result, and its name. Otherwise, what follows the call would be part of
// each branch in function, and of each branch after the next call, so that a few
// calls in a row would make a huge expression.
//
// That is wrong if function loops over a map, because what follows must hold for
// every order, see execNext.
func (c *compiler) enterApart(cur *run, function *ssa.Function, closure string, args []string) (string, string) {
	text, result := c.apart(cur, cur.mode, true, function, closure, args)
	cur.mem = cur.newName("mem1")

	// TLC works out only what is used, but a panic counts in any case.
	return text + fmt.Sprintf("IF %s = <<>> THEN %s ELSE\nLET %s == %s[2] IN\n",
		result, result, cur.mem, result), result
}

// apart translates a call of function as an expression of its own. It returns text
// that defines the result, and its name.
func (c *compiler) apart(
	cur *run, purpose mode, pairs bool, function *ssa.Function, closure string, args []string,
) (string, string) {
	inner := newRun(purpose, "")
	inner.mem, inner.defined, inner.fresh = cur.mem, cur.defined, maps.Clone(cur.fresh)
	inner.outer, inner.pairs = cur.outer+len(cur.frames), pairs

	return cur.let("result", c.enter(inner, function, closure, args))
}

// ret returns from the top frame.
func (c *compiler) ret(cur *run, vals []string) string {
	val := tuple(vals)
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
	if c.live[function] == nil {
		var results valueSet
		if c.recovers && function.Recover != nil { // a panic can lead there from anywhere
			results = newLiveness(function, nil).at(function.Recover, 0)
		}

		c.live[function] = newLiveness(function, results)
	}

	return c.live[function]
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

// global notes that a variable is in use, so that it gets a place in memory, and
// returns the one that stands for it.
func (c *compiler) global(global *ssa.Global, pos token.Pos) *ssa.Global {
	global = c.pkg.variable(global)
	if path := global.Pkg.Pkg.Path(); global.Pkg != c.pkg.ssa && !strings.HasPrefix(path, shimPath) {
		c.require(path)

		if c.pkg.followed[path] == nil {
			c.unsupportedf(pos, "%s, a variable that has no model", global)
		}
		// Any package that can reach the variable may change it when it is
		// initialized. The standard library is trusted not to do that to its own.
		if imports := c.pkg.imports(); !imports.standard(path) {
			c.require(imports.importers(path)...)
		}
	}

	if by := c.pkg.set[global.Object()]; by != "" {
		c.unsupportedf(pos, "%s, a variable that is set by %s", c.pkg.qualified(global.Pkg, global.Name()), by)
	}

	if !slices.Contains(c.uses.globals, global) {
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
	for _, next := range block.Instrs[slices.Index(block.Instrs, instr):] {
		if next.Pos().IsValid() {
			return next.Pos()
		}
	}

	return block.Parent().Pos()
}

// debugPositions returns the first position at which the source of function uses
// each value.
func (c *compiler) debugPositions(function *ssa.Function) map[ssa.Value]token.Pos {
	if known := c.positions[function]; known != nil {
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

	c.positions[function] = positions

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
