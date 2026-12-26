package translate

import (
	"fmt"
	"go/constant"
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

type pointKind int

const (
	shared   pointKind = iota // before a shared operation
	local                     // before local code, to break up loops and long steps
	resume                    // after a call, waiting for its result
	deferred                  // before a shared operation that was deferred
	crash                     // where the program has crashed
)

// Op is what a goroutine does at a point.
type Op int

const (
	None Op = iota // local code only
	Read
	Write
	Lock
	Unlock
	Spawn
	Crash
)

var verbs = map[Op]string{Read: "read", Write: "write", Lock: "lock", Unlock: "unlock"}

// Point is a place where a goroutine can be between two steps.
type Point struct {
	Op   Op
	Func string
	Pos  token.Position
	Text string // what the goroutine does next; empty for local code
}

type pointKey struct {
	kind  pointKind
	block *ssa.BasicBlock
	index int
	site  *ssa.Defer // for a deferred operation
}

type point struct {
	pointKey
	pc string
	Point
}

type step struct {
	*point
	guard string
	addr  string // what a Read, Write, Lock or Unlock uses
	size  int
	born  string // first state of the started goroutine, if any
	next  string // new state of the goroutine and of memory
}

// Limits on the local code in one step. Reaching one only splits the step.
const (
	maxBranches = 6
	maxInlined  = 6
)

// maxDepth limits calls where a step cannot be split.
const maxDepth = 30

type compiler struct {
	pkg       *Package
	points    map[pointKey]*point
	queue     []*point
	globals   []*ssa.Global
	names     map[ssa.Value]string // TLA+ names of globals and local values
	sites     map[*ssa.Defer]int
	live      map[*ssa.Function]liveness
	positions map[*ssa.Function]map[ssa.Value]token.Pos // from debug information
}

func (c *compiler) unsupported(pos token.Pos, format string, args ...any) {
	panic(&UnsupportedError{Pos: c.pkg.fset.Position(pos), What: fmt.Sprintf(format, args...)})
}

// frame is a function being run by the current step.
type frame struct {
	env     map[ssa.Value]string
	defers  string // the pending deferred calls, last one last; empty if fn has none
	visited map[*ssa.BasicBlock]bool
	block   *ssa.BasicBlock // the call being made, for all but the top frame
	index   int
}

// mode says what code is being translated for.
type mode int

const (
	stepping     mode = iota // a step of a goroutine
	invariant                // an invariant, which must be a single expression
	initializing             // package initialization, which must be one too
)

func (m mode) String() string {
	return [...]string{"a step", "an invariant", "package initialization"}[m]
}

// run is the state of the current step along one path through the code.
type run struct {
	mode     mode
	base     string // the frames below those entered in this step
	frames   []*frame
	mem      string // memory as this step has left it so far
	branches int
	defined  map[string]bool
	fresh    map[string]bool // addresses that only this step knows

	relevant *relevance // in the package initializer, the code to translate
}

func newRun(m mode, base, mem string) *run {
	return &run{mode: m, base: base, mem: mem, defined: map[string]bool{}, fresh: map[string]bool{}}
}

func (r *run) top() *frame { return r.frames[len(r.frames)-1] }

func (r *run) push(fn *ssa.Function) *frame {
	f := &frame{env: map[ssa.Value]string{}, visited: map[*ssa.BasicBlock]bool{}}
	if len(deferSites(fn)) > 0 {
		f.defers = "<<>>"
	}
	r.frames = append(r.frames, f)
	return f
}

func (r *run) clone() *run {
	n := *r
	n.defined, n.fresh = maps.Clone(r.defined), maps.Clone(r.fresh)
	n.frames = nil
	for _, f := range r.frames {
		g := *f
		g.env, g.visited = maps.Clone(f.env), maps.Clone(f.visited)
		n.frames = append(n.frames, &g)
	}
	return &n
}

// let returns TLA+ text that defines a name for expr, and the name.
func (r *run) let(base, expr string) (text, name string) {
	name = base
	for i := 2; r.defined[name]; i++ {
		name = fmt.Sprintf("%s_%d", base, i)
	}
	r.defined[name] = true
	return fmt.Sprintf("LET %s == %s IN\n", name, expr), name
}

// bind gives v the value expr in f.
func (c *compiler) bind(r *run, f *frame, v ssa.Value, expr string) string {
	text, name := r.let(c.name(v), expr)
	f.env[v] = name
	return text
}

func (r *run) setMem(expr string) string {
	text, name := r.let("mem1", expr)
	r.mem = name
	return text
}

func (c *compiler) operand(r *run, v ssa.Value, pos token.Pos) string {
	switch v := v.(type) {
	case *ssa.Const:
		return c.literal(v, pos)
	case *ssa.Global:
		c.global(v, pos)
		return c.name(v)
	case *ssa.Function:
		c.unsupported(pos, "using the function %s as a value", v.Name())
	}
	expr, ok := r.top().env[v]
	if !ok {
		c.unsupported(pos, "%s (internal error: %s has no value)", v, v.Name())
	}
	return expr
}

// walk translates the code from instruction i of b to the end of the step. The
// result is an expression for the new state of the goroutine and memory. For an
// invariant it is the function's result, and for initialization it is memory.
func (c *compiler) walk(r *run, b *ssa.BasicBlock, i int) string {
	var out strings.Builder
	for ; i < len(b.Instrs); i++ {
		switch b.Instrs[i].(type) {
		case *ssa.If:
			if r.skips(b.Instrs[i]) { // neither way does anything relevant
				return out.String() + c.jump(r, b, 0)
			}
		case *ssa.Jump, *ssa.Return:
		default:
			if r.skips(b.Instrs[i]) {
				continue
			}
		}
		text, done := c.exec(r, b, i)
		out.WriteString(text)
		if done {
			return out.String()
		}
	}
	panic("translate: block without a terminator")
}

// exec translates instruction i of b. If done, the text includes everything
// that follows it.
func (c *compiler) exec(r *run, b *ssa.BasicBlock, i int) (text string, done bool) {
	instr := b.Instrs[i]
	pos := c.pos(instr)
	arg := func(v ssa.Value) string { return c.operand(r, v, pos) }
	set := func(v ssa.Value, expr string) (string, bool) { return c.bind(r, r.top(), v, expr), false }

	if op, addr := sharedOp(instr); op != None {
		return c.execShared(r, b, i, op, addr)
	}
	switch in := instr.(type) {
	case *ssa.DebugRef, *ssa.Phi: // a phi gets its value on the jump into its block
		return "", false
	case *ssa.BinOp:
		return set(in, c.binOp(in, arg(in.X), arg(in.Y)))
	case *ssa.UnOp:
		switch {
		case in.Op == token.NOT:
			return set(in, "~"+arg(in.X))
		case in.Op == token.SUB && isInt(in.X.Type()):
			return set(in, wrap(in.Type(), "(0 - "+arg(in.X)+")"))
		}
		c.unsupported(pos, "the unary %s operator on %s", in.Op, in.X.Type())
	case *ssa.Convert:
		if !isInt(in.X.Type()) || !isInt(in.Type()) {
			c.unsupported(pos, "converting %s to %s", in.X.Type(), in.Type())
		}
		return set(in, wrap(in.Type(), arg(in.X)))
	case *ssa.ChangeType:
		c.checkType(in.Type(), pos)
		return set(in, arg(in.X))
	case *ssa.Extract:
		return set(in, fmt.Sprintf("%s[%d]", arg(in.Tuple), in.Index+1))
	case *ssa.Alloc:
		text, _ := set(in, fmt.Sprintf("Len(%s) + 1", r.mem))
		r.fresh[r.top().env[in]] = true
		return text + r.setMem(r.mem+" \\o "+tuple(zeros(elem(in.Type())))), false
	case *ssa.FieldAddr:
		x := arg(in.X)
		check := c.nilCheck(r, b, i, nil, in.X, x)
		off := offset(elem(in.X.Type()).Underlying().(*types.Struct), in.Field)
		text, _ := set(in, fmt.Sprintf("%s + %d", x, off))
		if r.fresh[x] {
			r.fresh[r.top().env[in]] = true
		}
		return check + text, false
	case *ssa.Field:
		st := in.X.Type().Underlying().(*types.Struct)
		c.checkType(in.Type(), pos)
		return set(in, load(arg(in.X), fmt.Sprint(offset(st, in.Field)+1), in.Type()))
	case *ssa.MakeClosure:
		// A closure's value is what it captures: the function itself is known
		// wherever a closure can be called.
		var bindings []string
		for _, v := range in.Bindings {
			bindings = append(bindings, arg(v))
		}
		return set(in, tuple(bindings))
	case *ssa.MakeInterface:
		if onlyPanics(in) {
			return "", false
		}
	case *ssa.Panic:
		// Nothing can recover: calling recover is not supported. So a panic
		// always ends the program, whatever the deferred calls do.
		return c.crash(r, b, i, nil, "panic"+panicValue(in)), true
	case *ssa.If:
		cond := arg(in.Cond)
		r.branches++
		other := r.clone()
		return fmt.Sprintf("IF %s\nTHEN %s\nELSE %s", cond,
			indent(c.jump(r, b, 0)), indent(c.jump(other, b, 1))), true
	case *ssa.Jump:
		return c.jump(r, b, 0), true
	case *ssa.Call:
		fn, closure, args := c.call(r, in)
		r.top().block, r.top().index = b, i
		return c.enter(r, fn, closure, args), true
	case *ssa.Defer:
		return c.pushDefer(r, in)
	case *ssa.RunDefers:
		if r.top().defers == "" || r.top().defers == "<<>>" {
			return "", false
		}
		return c.runDefers(r, b, i), true
	case *ssa.Return:
		var vals []string
		for _, v := range in.Results {
			c.checkType(v.Type(), pos)
			vals = append(vals, arg(v))
		}
		return c.ret(r, vals), true
	}
	c.unsupported(pos, "%s", describe(instr))
	return "", true
}

// execShared translates an operation on memory. If other goroutines could
// notice it, it ends the step.
func (c *compiler) execShared(r *run, b *ssa.BasicBlock, i int, op Op, addr ssa.Value) (string, bool) {
	instr := b.Instrs[i]
	pos := c.pos(instr)
	if op == Spawn {
		if r.mode != stepping {
			c.unsupported(pos, "a go statement in %s", r.mode)
		}
		c.call(r, instr.(*ssa.Go))
		return c.stop(r, shared, b, i, nil), true
	}
	a := c.operand(r, addr, pos)
	text := c.nilCheck(r, b, i, nil, addr, a)
	hidden := private(addr) || r.fresh[a]
	switch op {
	case Read:
		c.checkType(instr.(*ssa.UnOp).Type(), pos)
		if hidden || r.mode != stepping {
			return text + c.bind(r, r.top(), instr.(*ssa.UnOp), load(r.mem, a, elem(addr.Type()))), false
		}
	case Write:
		val := instr.(*ssa.Store).Val
		c.checkType(val.Type(), pos)
		if hidden || r.mode == initializing {
			return text + r.setMem(store(r.mem, a, val.Type(), c.operand(r, val, pos))), false
		}
	}
	switch r.mode {
	case invariant:
		c.unsupported(pos, "an invariant that does more than read variables")
	case initializing:
		c.unsupported(pos, "using a mutex in %s", r.mode)
	}
	return text + c.stop(r, shared, b, i, nil), true
}

// nilCheck returns text that crashes the program if the pointer v, with value
// expr, is nil. The rest of the step must follow it.
func (c *compiler) nilCheck(r *run, b *ssa.BasicBlock, i int, site *ssa.Defer, v ssa.Value, expr string) string {
	if neverNil(v) || r.fresh[expr] {
		return ""
	}
	return fmt.Sprintf("IF %s = 0\nTHEN %s\nELSE ", expr, c.crash(r, b, i, site, "nil pointer dereference"))
}

// PanicError is in TLC's output when code that is not part of a goroutine
// would have panicked.
const PanicError = "tla-go: panic outside a goroutine"

func (c *compiler) crash(r *run, b *ssa.BasicBlock, i int, site *ssa.Defer, text string) string {
	if r.mode != stepping {
		return fmt.Sprintf("Assert(FALSE, %q)", PanicError)
	}
	p := c.point(pointKey{crash, b, i, site})
	p.Text = text
	return fmt.Sprintf("[stack |-> <<[pc |-> %q]>>, mem |-> %s]", p.pc, r.mem)
}

// onlyPanics reports whether an interface value is only made to panic with.
func onlyPanics(v *ssa.MakeInterface) bool {
	for _, use := range *v.Referrers() {
		switch use.(type) {
		case *ssa.Panic, *ssa.DebugRef:
		default:
			return false
		}
	}
	return true
}

func panicValue(in *ssa.Panic) string {
	if m, ok := in.X.(*ssa.MakeInterface); ok {
		if k, ok := m.X.(*ssa.Const); ok && k.Value != nil {
			if k.Value.Kind() == constant.String {
				return ": " + constant.StringVal(k.Value)
			}
			return ": " + k.Value.String()
		}
	}
	return ""
}

// jump follows the succ'th edge out of b.
func (c *compiler) jump(r *run, b *ssa.BasicBlock, succ int) string {
	f, to, pred := r.top(), b.Succs[succ], predIndex(b, succ)
	start := firstNonPhi(to)
	// The phis of a block all take their values at once.
	vals := make([]string, start)
	for i := range vals {
		phi := to.Instrs[i].(*ssa.Phi)
		if r.skips(phi) {
			continue
		}
		c.checkType(phi.Type(), phi.Pos())
		vals[i] = c.operand(r, phi.Edges[pred], phi.Pos())
	}
	for i, v := range vals {
		f.env[to.Instrs[i].(*ssa.Phi)] = v
	}
	if r.mode != stepping {
		if f.visited[to] {
			c.unsupported(c.pos(to.Instrs[start]), "a loop in %s", r.mode)
		}
	} else if f.visited[to] || r.branches > maxBranches {
		return c.stop(r, local, to, start, nil)
	}
	f.visited[to] = true
	return c.walk(r, to, start)
}

// callee returns the function that call runs, which must be known statically.
func (c *compiler) callee(call ssa.CallInstruction) *ssa.Function {
	common := call.Common()
	fn := common.StaticCallee()
	if fn == nil {
		if b, ok := common.Value.(*ssa.Builtin); ok {
			c.unsupported(c.pos(call), "the builtin %s", b.Name())
		}
		c.unsupported(c.pos(call), "calling an interface method or a value of type %s", common.Value.Type())
	}
	if len(fn.Blocks) == 0 {
		c.unsupported(c.pos(call), "calling %s, which is outside the package", fn)
	}
	return fn
}

// call evaluates what call runs: a function, its closure if any, and arguments.
func (c *compiler) call(r *run, call ssa.CallInstruction) (fn *ssa.Function, closure string, args []string) {
	fn = c.callee(call)
	if mc, ok := call.Common().Value.(*ssa.MakeClosure); ok {
		closure = c.operand(r, mc, c.pos(call))
	}
	for i, a := range call.Common().Args {
		c.checkType(fn.Params[i].Type(), c.pos(call))
		args = append(args, c.operand(r, a, c.pos(call)))
	}
	return fn, closure, args
}

// enter starts running fn in a new frame.
func (c *compiler) enter(r *run, fn *ssa.Function, closure string, args []string) string {
	f := r.push(fn)
	for i, p := range fn.Params {
		f.env[p] = args[i]
	}
	for i, v := range fn.FreeVars {
		f.env[v] = fmt.Sprintf("%s[%d]", closure, i+1)
	}
	if r.mode != stepping {
		if len(r.frames) > maxDepth {
			c.unsupported(fn.Pos(), "recursion in %s", r.mode)
		}
	} else if len(r.frames) > maxInlined {
		return c.stop(r, local, fn.Blocks[0], 0, nil)
	}
	f.visited[fn.Blocks[0]] = true
	return c.walk(r, fn.Blocks[0], 0)
}

// ret returns from the top frame.
func (c *compiler) ret(r *run, vals []string) string {
	val := tuple(vals)
	if len(vals) == 1 {
		val = vals[0]
	}
	if len(r.frames) > 1 { // the call was made in this step
		r.frames = r.frames[:len(r.frames)-1]
		f := r.top()
		call, ok := f.block.Instrs[f.index].(*ssa.Call)
		if !ok { // back to RunDefers, for the next deferred call
			return c.stop(r, local, f.block, f.index, nil)
		}
		var out string
		if len(vals) > 0 {
			out = c.bind(r, f, call, val)
		}
		return out + c.walk(r, f.block, f.index+1)
	}
	switch {
	case r.mode == invariant:
		return val
	case r.mode == initializing:
		return r.mem
	case len(vals) == 0 || r.base == "<<>>":
		return r.state(r.base)
	}
	return r.state(fmt.Sprintf("Return(%s, %s)", r.base, val))
}

// state is what a step results in.
func (r *run) state(stack string) string {
	return fmt.Sprintf("[stack |-> %s, mem |-> %s]", stack, r.mem)
}

// deferSites returns the defer statements of fn.
func deferSites(fn *ssa.Function) []*ssa.Defer {
	var sites []*ssa.Defer
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if d, ok := instr.(*ssa.Defer); ok {
				sites = append(sites, d)
			}
		}
	}
	return sites
}

// pushDefer adds a call to the frame's pending calls, as the number of its
// defer statement followed by the values it needs.
func (c *compiler) pushDefer(r *run, in *ssa.Defer) (string, bool) {
	if in.DeferStack != nil {
		c.unsupported(c.pos(in), "defer in a range-over-func loop")
	}
	if c.sites[in] == 0 {
		c.sites[in] = len(c.sites) + 1
	}
	call := []string{fmt.Sprint(c.sites[in])}
	if op, addr := sharedCall(&in.Call); op != None {
		call = append(call, c.operand(r, addr, c.pos(in)))
	} else {
		_, closure, args := c.call(r, in)
		if closure != "" {
			call = append(call, closure)
		}
		call = append(call, args...)
	}
	text, name := r.let("defers", fmt.Sprintf("Append(%s, %s)", r.top().defers, tuple(call)))
	r.top().defers = name
	return text, false
}

// runDefers makes the last pending call, if any, and comes back for the others.
func (c *compiler) runDefers(r *run, b *ssa.BasicBlock, i int) string {
	pending := r.top().defers
	rest := r.clone()
	rest.top().defers = "<<>>"
	var out strings.Builder
	fmt.Fprintf(&out, "IF Len(%s) = 0\nTHEN %s\nELSE ", pending, indent(c.walk(rest, b, i+1)))
	text, call := r.let("call", fmt.Sprintf("Last(%s)", pending))
	out.WriteString(text)
	sites := deferSites(b.Parent())
	for k, site := range sites {
		if c.sites[site] == 0 {
			c.sites[site] = len(c.sites) + 1
		}
		body := c.runDeferred(r.clone(), b, i, site, call)
		if k < len(sites)-1 {
			body = fmt.Sprintf("IF %s[1] = %d\nTHEN %s\nELSE ", call, c.sites[site], indent(body))
		}
		out.WriteString(body)
	}
	return out.String()
}

func (c *compiler) runDeferred(r *run, b *ssa.BasicBlock, i int, site *ssa.Defer, call string) string {
	if op, addr := sharedCall(&site.Call); op != None {
		if r.mode != stepping {
			c.unsupported(c.pos(site), "using a mutex in %s", r.mode)
		}
		check := c.nilCheck(r, b, i, site, addr, call+"[2]")
		return check + c.stop(r, deferred, b, i, site)
	}
	fn, next := c.callee(site), 2
	arg := func() string { next++; return fmt.Sprintf("%s[%d]", call, next-1) }
	var closure string
	if _, ok := site.Call.Value.(*ssa.MakeClosure); ok {
		closure = arg()
	}
	var args []string
	for range site.Call.Args {
		args = append(args, arg())
	}
	f := r.top()
	f.defers = "Front(" + f.defers + ")"
	f.block, f.index = b, i
	return c.enter(r, fn, closure, args)
}

// stop ends the step just before instruction i of b.
func (c *compiler) stop(r *run, kind pointKind, b *ssa.BasicBlock, i int, site *ssa.Defer) string {
	if r.mode != stepping {
		c.unsupported(c.pos(b.Instrs[i]), "defer in %s", r.mode)
	}
	var frames []string
	last := len(r.frames) - 1
	for _, f := range r.frames[:last] {
		frames = append(frames, c.record(c.point(pointKey{resume, f.block, f.index, nil}), f))
	}
	frames = append(frames, c.record(c.point(pointKey{kind, b, i, site}), r.top()))
	if r.base == "<<>>" {
		return r.state(tuple(frames))
	}
	return r.state(r.base + " \\o " + tuple(frames))
}

// record returns the TLA+ value of f stopped at p.
func (c *compiler) record(p *point, f *frame) string {
	fields := []string{fmt.Sprintf("pc |-> %q", p.pc)}
	for _, v := range c.liveAt(p) {
		expr, ok := f.env[v]
		if !ok {
			c.unsupported(v.Pos(), "%s (internal error: live value %s has no value)", v, v.Name())
		}
		fields = append(fields, c.name(v)+" |-> "+expr)
	}
	if f.defers != "" {
		fields = append(fields, "defers |-> "+f.defers)
	}
	if p.kind == resume {
		ret := "0" // set, but not used, by deferred calls
		if call, ok := p.block.Instrs[p.index].(*ssa.Call); ok {
			ret = zeroResult(call.Call.Signature().Results())
		}
		fields = append(fields, "ret |-> "+ret)
	}
	return "[" + strings.Join(fields, ", ") + "]"
}

func zeroResult(results *types.Tuple) string {
	var vals []string
	for v := range results.Variables() {
		vals = append(vals, zeroValue(v.Type()))
	}
	if len(vals) == 1 {
		return vals[0]
	}
	return tuple(vals)
}

// liveAt returns the local values that a frame stopped at p holds.
func (c *compiler) liveAt(p *point) []ssa.Value {
	fn := p.block.Parent()
	if c.live[fn] == nil {
		c.live[fn] = newLiveness(fn)
	}
	var live valueSet
	if call, ok := p.block.Instrs[p.index].(*ssa.Call); ok && p.kind == resume {
		live = c.live[fn].at(p.block, p.index+1)
		delete(live, call)
	} else {
		live = c.live[fn].at(p.block, p.index)
	}
	return slices.SortedFunc(maps.Keys(live), func(a, b ssa.Value) int {
		return strings.Compare(c.name(a), c.name(b))
	})
}

// point returns the point for a place in the code, queueing its step the first
// time it is reached.
func (c *compiler) point(key pointKey) *point {
	if p := c.points[key]; p != nil {
		return p
	}
	fn, instr := key.block.Parent(), key.block.Instrs[key.index]
	if key.site != nil {
		instr = key.site
	}
	p := &point{pointKey: key, pc: fmt.Sprintf("%s_%d", clean(fn.Name()), len(c.points)+1)}
	p.Func, p.Pos = fn.Name(), c.pkg.fset.Position(c.pos(instr))
	switch key.kind {
	case shared:
		var addr ssa.Value
		if p.Op, addr = sharedOp(instr); p.Op == Spawn {
			p.Text = "go " + c.callee(instr.(*ssa.Go)).Name()
		} else {
			p.Text = verbs[p.Op] + " " + describeAddr(addr)
		}
	case deferred:
		var addr ssa.Value
		p.Op, addr = sharedCall(&key.site.Call)
		p.Text = verbs[p.Op] + " " + describeAddr(addr) + " (deferred)"
	case crash:
		p.Op = Crash
	}
	c.points[key] = p
	c.queue = append(c.queue, p)
	return p
}

// sharedOp classifies an instruction that other goroutines may observe.
func sharedOp(instr ssa.Instruction) (Op, ssa.Value) {
	switch in := instr.(type) {
	case *ssa.UnOp:
		if in.Op == token.MUL {
			return Read, in.X
		}
	case *ssa.Store:
		return Write, in.Addr
	case *ssa.Go:
		return Spawn, nil
	case *ssa.Call:
		return sharedCall(&in.Call)
	}
	return None, nil
}

func sharedCall(call *ssa.CallCommon) (Op, ssa.Value) {
	fn := call.StaticCallee()
	if fn == nil || fn.Object() == nil {
		return None, nil
	}
	switch fn.Object().(*types.Func).FullName() {
	case "(*sync.Mutex).Lock":
		if len(call.Args) == 1 {
			return Lock, call.Args[0]
		}
	case "(*sync.Mutex).Unlock":
		if len(call.Args) == 1 {
			return Unlock, call.Args[0]
		}
	}
	return None, nil
}

// global notes that g is in use, so that it gets a place in memory.
func (c *compiler) global(g *ssa.Global, pos token.Pos) {
	if g.Pkg != c.pkg.ssa {
		c.unsupported(pos, "%s, a variable of another package", g)
	}
	if !slices.Contains(c.globals, g) {
		c.globals = append(c.globals, g)
	}
}

// step translates the step that starts at p.
func (c *compiler) step(p *point) step {
	s := step{point: p}
	b, i, instr := p.block, p.index, p.block.Instrs[p.index]
	pos := c.pos(instr)
	r := newRun(stepping, "base", "mem")
	f := r.push(b.Parent())
	f.visited[b] = true
	for _, v := range c.liveAt(p) {
		f.env[v] = "f." + c.name(v)
	}
	if f.defers != "" {
		f.defers = "f.defers"
	}

	switch p.kind {
	case local:
		s.next = c.walk(r, b, i)
		return s
	case resume:
		if call, ok := instr.(*ssa.Call); ok {
			f.env[call] = "f.ret"
			i++
		} // otherwise it is RunDefers, which goes on to the next deferred call
		s.next = c.walk(r, b, i)
		return s
	case deferred:
		s.addr = "Last(f.defers)[2]"
		f.defers = "Front(f.defers)"
	case shared:
		i++
		if _, addr := sharedOp(instr); addr != nil {
			s.addr = c.operand(r, addr, pos)
			s.size = size(elem(addr.Type()))
		}
	}

	var effect string
	switch p.Op {
	case Read:
		in := instr.(*ssa.UnOp)
		effect = c.bind(r, f, in, load("mem", s.addr, in.Type()))
	case Write:
		val := instr.(*ssa.Store).Val
		effect = r.setMem(store("mem", s.addr, val.Type(), c.operand(r, val, pos)))
	case Lock:
		s.guard = fmt.Sprintf("~mem[%s]", s.addr)
		effect = r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = TRUE]", s.addr))
	case Unlock:
		s.guard = fmt.Sprintf("mem[%s]", s.addr)
		effect = r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = FALSE]", s.addr))
	case Spawn:
		fn, closure, args := c.call(r, instr.(*ssa.Go))
		s.born = c.enter(newRun(stepping, "<<>>", "mem"), fn, closure, args)
		r.mem = "born.mem"
	}
	s.next = effect + c.walk(r, b, i)
	return s
}

// pos returns the best known source position of instr. Reads of variables have
// none of their own, so it comes from their debug information or, failing that,
// from the instruction that uses them.
func (c *compiler) pos(instr ssa.Instruction) token.Pos {
	if instr.Pos().IsValid() {
		return instr.Pos()
	}
	if v, ok := instr.(ssa.Value); ok {
		if pos, ok := c.debugPositions(instr.Parent())[v]; ok {
			return pos
		}
	}
	b := instr.Block()
	for _, next := range b.Instrs[slices.Index(b.Instrs, instr):] {
		if next.Pos().IsValid() {
			return next.Pos()
		}
	}
	return b.Parent().Pos()
}

// debugPositions returns the first position at which fn's source uses each value.
func (c *compiler) debugPositions(fn *ssa.Function) map[ssa.Value]token.Pos {
	if m := c.positions[fn]; m != nil {
		return m
	}
	m := map[ssa.Value]token.Pos{}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if d, ok := instr.(*ssa.DebugRef); ok && !d.IsAddr {
				if _, seen := m[d.X]; !seen {
					m[d.X] = d.Expr.Pos()
				}
			}
		}
	}
	c.positions[fn] = m
	return m
}

// name returns the TLA+ name of a global or local value. The numbered prefix
// keeps names unique and clear of TLA+'s reserved words.
func (c *compiler) name(v ssa.Value) string {
	if n, ok := c.names[v]; ok {
		return n
	}
	prefix := "v"
	if _, ok := v.(*ssa.Global); ok {
		prefix = "g"
	}
	n := fmt.Sprintf("%s%d_%s", prefix, len(c.names)+1, clean(v.Name()))
	c.names[v] = n
	return n
}

// clean replaces the characters that TLA+ does not allow in names.
func clean(s string) string {
	return strings.Map(func(r rune) rune {
		if r == '_' || '0' <= r && r <= '9' || 'a' <= r && r <= 'z' || 'A' <= r && r <= 'Z' {
			return r
		}
		return '_'
	}, s)
}

func tuple(vals []string) string { return "<<" + strings.Join(vals, ", ") + ">>" }

func indent(s string) string { return strings.ReplaceAll(s, "\n", "\n  ") }

func describe(instr ssa.Instruction) string {
	switch instr.(type) {
	case *ssa.Send, *ssa.MakeChan, *ssa.Select:
		return "channels"
	case *ssa.MakeInterface, *ssa.ChangeInterface, *ssa.TypeAssert:
		return "interfaces"
	case *ssa.MakeMap, *ssa.MapUpdate, *ssa.Lookup:
		return "maps"
	case *ssa.MakeSlice, *ssa.Slice, *ssa.IndexAddr, *ssa.Index:
		return "slices, arrays and strings"
	}
	return fmt.Sprintf("this code (%T)", instr)
}
