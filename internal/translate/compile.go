package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math"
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
	begin                     // before the model, while packages are initialized
	resume                    // after a call, waiting for its result
	deferred                  // before a shared operation that was deferred
	finish                    // after a function that WaitGroup.Go started
	unwind                    // while a panic runs the deferred calls
	crash                     // where the program has crashed
	exit                      // where a goroutine called runtime.Goexit
)

// Op is what a goroutine does at a point.
type Op int

const (
	None Op = iota // local code only
	Read
	Write
	Lock
	Unlock
	WriteLock // of an RWMutex
	WriteUnlock
	ReadLock
	ReadUnlock
	TryLock
	TryWriteLock
	TryReadLock
	Spawn
	Send
	Receive
	Select
	Close
	Add  // to a WaitGroup
	Done // which is Add(-1)
	Wait
	SpawnDone // WaitGroup.Go
	Atomic    // a call of a function that isAtomic
	AtomicLoad
	AtomicStore
	AtomicSwap
	AtomicCompareAndSwap
	AtomicAdd
	AtomicAnd
	AtomicOr
	OnceBegin
	OnceEnd
	PoolTake
	PoolGive
	CondJoin
	CondWait
	CondSignal
	CondBroadcast
	Append
	Copy
	Clear
	MapGet
	MapSet
	MapLen
	MapDelete
	MapClear
	MapNext
	ChanLen
	Crash
)

var verbs = map[Op]string{Read: "read", Write: "write", Lock: "lock", Unlock: "unlock",
	WriteLock: "lock", WriteUnlock: "unlock", ReadLock: "read-lock", ReadUnlock: "read-unlock",
	TryLock: "try to lock", TryWriteLock: "try to lock", TryReadLock: "try to read-lock",
	Send: "send", Receive: "receive from", Close: "close", Add: "add to", Done: "done", Wait: "wait for",
	AtomicLoad: "load", AtomicStore: "store to", AtomicSwap: "swap", AtomicCompareAndSwap: "compare-and-swap", AtomicAdd: "add to", AtomicAnd: "clear bits of", AtomicOr: "set bits of",
	Append: "append to", Copy: "copy to", Clear: "clear",
	MapGet: "read", MapSet: "write", MapLen: "read", MapDelete: "delete", MapClear: "clear", MapNext: "range over", ChanLen: "read"}

// Point is a place where a goroutine can be between two steps.
type Point struct {
	Op   Op
	Func string
	Pos  token.Position // not valid for code without source of its own
	Text string         // what the goroutine does next; empty for local code

	Idle bool // a timer that has not fired: a goroutine that is not one in Go

	cases []string                        // of a select
	key   func(mem []any, key any) string // shows a key of the map in a loop, or an item of a pool
	val   func(mem []any, val any) string // shows the value of a panic
	clock bool                            // whether it reads the clock
}

// Next returns what a goroutine at p does next, given its frame and memory.
func (p Point) Next(frame map[string]any, mem []any) string {
	if p.val != nil {
		return p.Text + ": " + p.val(mem, frame["val"])
	}
	return p.Text
}

// Did returns what a step from p did, given which way it went and memory after
// it. For a select, that is the case it took, or -1 for the default case. For a
// loop over a map, it is what came next, for Get of a pool, the item, and for a
// look at the clock, the moment.
func (p Point) Did(which any, mem []any) string {
	if p.clock {
		return p.Text + ": " + formatTime([]any{true, which})
	}
	switch p.Op {
	case Select:
		if n := int(which.(float64)); n >= 0 {
			return "select: " + p.cases[n]
		}
		return "select: default"
	case PoolTake:
		if item := which.([]any)[0]; item.([]any)[0] != 0.0 {
			return p.Text + ": " + p.key(mem, item)
		}
		return p.Text + ": empty"
	case MapNext:
		if pick := which.([]any); pick[0] == true {
			return p.Text + ": " + p.key(mem, pick[1])
		}
		return p.Text + ": done"
	}
	return p.Text
}

type pointKey struct {
	kind   pointKind
	block  *ssa.BasicBlock
	index  int
	site   *ssa.Defer // for a deferred operation
	queued bool       // for a WriteLock that waits for the readers to finish
	why    string     // for a crash
}

type point struct {
	pointKey
	pc string
	Point
	recorded bool // whether a frame can stop here
	defers   bool // whether that frame has deferred calls
}

type step struct {
	*point
	guard string
	addr  string // what an operation on memory uses

	accesses []string // to memory, see access
	born     string   // first state of the started goroutine, if any
	next     string   // new state of the goroutine and of memory

	// For a send, receive or select, next is a function of the operation's
	// result and of memory after it.
	alts []alternative

	// For a loop over a map, next is a function of what comes next, and for a
	// look at the clock, of the moment. It is any of these.
	picks string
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
	uses      *usage
	inits     map[*ssa.Function]*relevance // of the package initializers
	names     map[ssa.Value]string         // TLA+ names of globals and local values
	sites     map[*ssa.Defer]int
	callKinds []int // of the pending calls, by the number of their defer statement
	receivers []receiver
	live      map[*ssa.Function]liveness
	positions map[*ssa.Function]map[ssa.Value]token.Pos // from debug information
	entries   []entry
	recovers  bool // whether a goroutine can unwind and the program goes on
	exits     bool // whether it can do so because of runtime.Goexit
}

func (c *compiler) unsupported(pos token.Pos, format string, args ...any) {
	what := fmt.Sprintf(format, args...)
	if from, fn := c.outsideLibrary(pos); fn != nil {
		if !c.pkg.inShim(pos) {
			what = fmt.Sprintf("calling %s: %s (%s)", fn, what, c.pkg.libraryLine(pos))
		}
		pos = from
	}
	panic(&UnsupportedError{Pos: c.pkg.fset.Position(pos), What: what})
}

// frame is a function being run by the current step.
type frame struct {
	fn      *ssa.Function
	env     map[ssa.Value]string
	defers  string // the pending deferred calls, last one last; empty if fn has none
	visited map[*ssa.BasicBlock]bool
	loops   map[*ssa.BasicBlock]string // the operators of the loops being translated
	panic   string                     // the panic, while unwinding from one, and empty otherwise
	block   *ssa.BasicBlock            // the call being made, for all but the top frame
	index   int
}

// mode says what code is being translated for.
type mode int

const (
	stepping  mode = iota // a step of a goroutine
	invariant             // an invariant, which must be a single expression
)

func (m mode) String() string { return [...]string{"a step", "an invariant"}[m] }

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
}

func newRun(m mode, base, mem string) *run {
	return &run{mode: m, base: base, mem: mem, defined: map[string]bool{}, fresh: map[string]bool{}}
}

func (r *run) top() *frame { return r.frames[len(r.frames)-1] }

func (r *run) push(fn *ssa.Function) *frame {
	f := &frame{fn: fn, env: map[ssa.Value]string{}, visited: map[*ssa.BasicBlock]bool{}, loops: map[*ssa.BasicBlock]string{}}
	if len(deferSites(fn)) > 0 {
		f.defers = noDefers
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
		g.env, g.visited, g.loops = maps.Clone(f.env), maps.Clone(f.visited), maps.Clone(f.loops)
		n.frames = append(n.frames, &g)
	}
	return &n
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
func (r *run) let(base, expr string) (text, name string) {
	name = r.newName(base)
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
		if isDuration(v.Type()) {
			c.uses.clock.mention(v)
		} else if types.Identical(v.Type().Underlying(), types.Typ[types.Int64]) && v.Value != nil && !isShim(r.top().fn) {
			c.uses.clock.mentionInt(v)
		}
		return c.literal(v, pos)
	case *ssa.Global:
		v = c.global(v, pos)
		return c.name(v)
	case *ssa.Function:
		return c.funcValue(v, nil, pos)
	}
	expr, ok := r.top().env[v]
	if !ok {
		c.unsupported(pos, "%s (internal error: %s has no value)", v, v.Name())
	}
	return expr
}

// walk translates the code from instruction i of b to the end of the step. The
// result is an expression for the new state of the goroutine and memory. For an
// invariant it is the function's result.
func (c *compiler) walk(r *run, b *ssa.BasicBlock, i int) string {
	var out strings.Builder
	for ; i < len(b.Instrs); i++ {
		switch b.Instrs[i].(type) {
		case *ssa.If:
			if c.skips(r, b.Instrs[i]) { // neither way does anything relevant
				return out.String() + c.jump(r, b, 0)
			}
		case *ssa.Jump, *ssa.Return:
		default:
			if c.skips(r, b.Instrs[i]) || leftOut(b.Instrs[i]) {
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

	c.checkMixing(instr)
	if op, args := sharedOp(instr); op != None {
		return c.execShared(r, b, i, op, args)
	}
	switch in := instr.(type) {
	case *ssa.DebugRef, *ssa.Phi: // a phi gets its value on the jump into its block
		return "", false
	case *ssa.BinOp:
		x, y := arg(in.X), arg(in.Y)
		c.noTime(in.X.Type(), pos)
		var check string
		if types.IsInterface(in.X.Type()) {
			check = c.compareCheck(r, b, i, x, y)
		}
		if nonzero := isBetween(in.Y, 1, math.MaxInt64) || isBetween(in.Y, math.MinInt64, -1); !nonzero && isNumber(in.Y.Type()) && (in.Op == token.QUO || in.Op == token.REM) {
			check = c.must(r, b, i, y+" # "+zeroValue(in.Y.Type()), "integer divide by zero")
		}
		if isShift(in.Op) {
			y = c.count(r, in.Y, pos)
			if !isUnsigned(in.Y.Type()) && !isBetween(in.Y, 0, math.MaxInt64) {
				check = c.must(r, b, i, y+" >= 0", "negative shift amount")
			}
		}
		text := check + c.bind(r, r.top(), in, c.binOp(in, x, y))
		return text + c.learn(r, in, r.top().env[in]), false
	case *ssa.UnOp:
		switch {
		case in.Op == token.NOT:
			return set(in, "~"+arg(in.X))
		case in.Op == token.XOR:
			return set(in, c.bitNot(in.Type(), arg(in.X)))
		case in.Op == token.SUB && isDuration(in.Type()):
			return set(in, "NegDuration("+arg(in.X)+")")
		case in.Op == token.SUB && c.wide(in.X.Type()):
			return set(in, wrapWide(in.Type(), "WideNeg("+arg(in.X)+")"))
		case in.Op == token.SUB && isInt(in.X.Type()):
			return set(in, wrap(in.Type(), "(0 - "+arg(in.X)+")"))
		}
		c.unsupported(pos, "the unary %s operator on %s", in.Op, in.X.Type())
	case *ssa.Convert:
		if !isNumber(in.X.Type()) || !isNumber(in.Type()) {
			c.unsupported(pos, "converting %s to %s", in.X.Type(), in.Type())
		}
		return set(in, c.convert(arg(in.X), in.X.Type(), in.Type()))
	case *ssa.ChangeType:
		c.checkType(in.Type(), pos)
		if isNumber(in.Type()) {
			return set(in, c.convert(arg(in.X), in.X.Type(), in.Type()))
		}
		to, from := in.Type(), in.X.Type()
		if isPointer(to) {
			to, from = elem(to), elem(from)
		}
		if isMoment(to) != isMoment(from) || isPointer(in.Type()) && isDuration(to) != isDuration(from) {
			c.unsupported(pos, "converting %s to %s", in.X.Type(), in.Type())
		}
		return set(in, arg(in.X))
	case *ssa.Extract:
		return set(in, fmt.Sprintf("%s[%d]", arg(in.Tuple), in.Index+1))
	case *ssa.Alloc:
		text, _ := set(in, fmt.Sprintf("Len(%s) + 1", r.mem))
		r.fresh[r.top().env[in]] = true
		return text + r.setMem(r.mem+" \\o "+zeroCells(elem(in.Type()))) + c.track(r, r.top().env[in], elem(in.Type()), "1"), false
	case *ssa.MakeChan:
		return c.makeChan(r, b, i, in), false
	case *ssa.MakeMap: // whatever the size it is given, even if negative
		text, _ := set(in, fmt.Sprintf("Len(%s) + 1", r.mem))
		r.fresh[r.top().env[in]] = true
		m, u := in.Type().Underlying().(*types.Map), &c.uses.clock
		text += r.setMem(fmt.Sprintf("Append(%s, NewMap)", r.mem))
		if key, val := u.valueKind(m.Key()), u.valueKind(m.Elem()); anyKind([]int{key, val}) {
			text += c.trackKinds(r, r.top().env[in], []int{u.kind("map", key, val)}, "1")
		}
		return text, false
	case *ssa.Range:
		return c.startLoop(r, in), false
	case *ssa.FieldAddr:
		x := arg(in.X)
		check := c.nilCheck(r, b, i, nil, in.X, x)
		off := offset(fieldsOf(elem(in.X.Type())), in.Field)
		text, _ := set(in, fmt.Sprintf("%s + %d", x, off))
		if r.fresh[x] {
			r.fresh[r.top().env[in]] = true
		}
		return check + text, false
	case *ssa.Field:
		st := in.X.Type().Underlying().(*types.Struct)
		c.checkType(in.Type(), pos)
		return set(in, load(arg(in.X), fmt.Sprint(offset(st, in.Field)+1), in.Type()))
	case *ssa.IndexAddr:
		return c.indexAddr(r, b, i, in), false
	case *ssa.Index:
		return c.index(r, b, i, in), false
	case *ssa.Slice:
		return c.slice(r, b, i, in), false
	case *ssa.MakeSlice:
		return c.makeSlice(r, b, i, in), false
	case *ssa.SliceToArrayPointer:
		return c.sliceToArray(r, b, i, in), false
	case *ssa.MakeClosure:
		var captured []string
		for _, v := range in.Bindings {
			captured = append(captured, arg(v))
		}
		return set(in, c.funcValue(in.Fn.(*ssa.Function), captured, pos))
	case *ssa.MakeInterface:
		if onlyPanics(in) && !c.recovers {
			return "", false
		}
		return set(in, c.makeInterface(r, in))
	case *ssa.ChangeInterface:
		return set(in, arg(in.X))
	case *ssa.TypeAssert:
		return c.typeAssert(r, b, i, in), false
	case *ssa.Panic:
		if r.mode != stepping || !c.recovers {
			return c.crash(r, b, i, nil, "panic"+panicValue(in)), true
		}
		text, val := r.let("thrown", arg(in.X))
		none := c.runtimePanic("panic called with nil argument (use GODEBUG=panicnil=1 to disable)")
		p := c.point(pointKey{kind: crash, block: b, index: i, why: "panic" + panicValue(in)})
		if p.Text == "panic" {
			p.val = func(mem []any, val any) string { return c.uses.formatValue(mem, val, in.X.Type(), 1) }
		}
		return text + c.throw(r, p, fmt.Sprintf("(IF %s[1] = 0 THEN %s ELSE %s)", val, none, val)), true
	case *ssa.If:
		cond := arg(in.Cond)
		if known := slices.Index([]string{"TRUE", "FALSE"}, cond); known >= 0 {
			return c.jump(r, b, known), true
		}
		r.branches++
		other := r.clone()
		return fmt.Sprintf("IF %s\nTHEN %s\nELSE %s", cond,
			indent(c.jump(r, b, 0)), indent(c.jump(other, b, 1))), true
	case *ssa.Jump:
		return c.jump(r, b, 0), true
	case *ssa.Call:
		if w, ok := in.Call.Value.(*ssa.Builtin); ok && w.Name() == "ssa:wrapnilchk" {
			ptr := in.Call.Args[0]
			return c.nilCheck(r, b, i, nil, ptr, arg(ptr)) + c.bind(r, r.top(), in, arg(ptr)), false
		}
		if isRecover(&in.Call) {
			return c.recovered(r, in), false
		}
		if n, ok := c.length(r, in); ok {
			return set(in, c.fromInt(n))
		}
		if isExtreme(&in.Call) {
			text, x := c.extreme(r, in)
			val, _ := set(in, x)
			return text + val, false
		}
		if fn := in.Call.StaticCallee(); fn != nil && isShim(fn) && len(fn.Blocks) == 0 {
			switch fn.Name() {
			case "itoa", "utoa":
				return set(in, c.uses.text(arg(in.Call.Args[0]), in.Call.Args[0].Type()))
			case "basicText", "stringText":
				return set(in, c.uses.textOf(arg(in.Call.Args[0]), fn.Name() == "basicText"))
			case "typeName":
				return set(in, c.uses.typeNameOf(arg(in.Call.Args[0])))
			case "exit":
				return c.exit(r, b, i), true
			}
			if text, ok := c.timerCall(r, in, fn.Name()); ok {
				return text, false
			}
		}
		callee, args := c.evaluate(r, in)
		r.top().block, r.top().index = b, i
		if fn := c.readingFor(in); fn != nil {
			return c.enter(r, fn, callee, args), true
		}
		return c.perform(r, b, i, nil, &in.Call, callee, args), true
	case *ssa.Defer:
		return c.pushDefer(r, b, i, in)
	case *ssa.RunDefers:
		if r.top().defers == "" || r.top().defers == noDefers {
			return "", false
		}
		return c.runDefers(r, b, i), true
	case *ssa.Return:
		var vals []string
		for _, v := range in.Results {
			c.checkCopy(v, pos)
			vals = append(vals, arg(v))
		}
		return c.ret(r, vals), true
	}
	c.unsupported(pos, "%s", describe(instr))
	return "", true
}

// execShared translates an operation on memory. If other goroutines could
// notice it, it ends the step.
func (c *compiler) execShared(r *run, b *ssa.BasicBlock, i int, op Op, args []ssa.Value) (string, bool) {
	instr := b.Instrs[i]
	pos := c.pos(instr)
	switch op {
	case Spawn:
		c.onlyInSteps(r, pos)
		c.evaluate(r, instr.(*ssa.Go))
		return c.stop(r, shared, b, i, nil), true
	case Atomic:
		if r.mode == stepping && r.atomic == 0 {
			return c.stop(r, shared, b, i, nil), true
		}
		return c.runAtomic(r, b, i), true
	case Close:
		if r.atomic > 0 { // a channel that is never nil or closed twice
			return r.setMem(fmt.Sprintf("[%s EXCEPT ![%s].closed = TRUE]", r.mem, c.operand(r, args[0], pos))), false
		}
		c.onlyInSteps(r, pos)
		return c.stop(r, shared, b, i, nil), true
	case Send, Receive, Select:
		c.onlyInSteps(r, pos)
		if v, ok := instr.(*ssa.UnOp); ok {
			c.checkType(chanElem(v.X), pos)
		}
		return c.stop(r, shared, b, i, nil), true
	case ChanLen:
		if r.mode != stepping {
			n, _ := c.length(r, instr.(*ssa.Call))
			return c.bind(r, r.top(), instr.(*ssa.Call), c.fromInt(n)), false
		}
		return c.stop(r, shared, b, i, nil), true
	case SpawnDone:
		c.started(args[1], pos)
	case Append, Copy, Clear:
		c.onlyInSteps(r, pos)
		for _, a := range args {
			if spreadOf(a) == nil && !private(a) && !isShim(b.Parent()) && !r.fresh[c.operand(r, a, pos)] {
				return c.stop(r, shared, b, i, nil), true
			}
		}
		text, _ := c.bulk(r, instr.(*ssa.Call))
		return text, false
	case MapGet, MapSet, MapLen, MapDelete, MapClear, MapNext:
		return c.execMap(r, b, i, op, args)
	}
	addr := args[0]
	a := c.operand(r, addr, pos)
	text := c.nilCheck(r, b, i, nil, addr, a)
	// The replacements of standard packages take care of their own variables.
	// But errors.As also writes to the variable that it was given.
	_, given := addr.(*ssa.Parameter)
	hidden := private(addr) || r.fresh[a] || isShim(b.Parent()) && !given
	if g, ok := addr.(*ssa.Global); ok && op == Read && c.pkg.variable(g) != g {
		hidden = true
	}
	switch op {
	case AtomicLoad:
		if r.mode != stepping {
			return text + c.bind(r, r.top(), instr.(*ssa.Call), fmt.Sprintf("%s[%s]", r.mem, a)), false
		}
	case Read:
		c.checkCopy(instr.(*ssa.UnOp), pos)
		if hidden || r.mode != stepping {
			return text + c.bind(r, r.top(), instr.(*ssa.UnOp), load(r.mem, a, elem(addr.Type()))), false
		}
	case Write:
		val := instr.(*ssa.Store).Val
		c.checkCopy(val, pos)
		if !private(addr) && !r.fresh[a] {
			c.onlyInSteps(r, pos)
		}
		if hidden {
			return text + r.setMem(store(r.mem, a, val.Type(), c.operand(r, val, pos))), false
		}
	}
	c.onlyInSteps(r, pos)
	return text + c.stop(r, shared, b, i, nil), true
}

func (c *compiler) onlyInSteps(r *run, pos token.Pos) {
	if r.mode != stepping {
		c.unsupported(pos, "an invariant that does more than read variables")
	}
}

// runAtomic runs the call of an atomic function at instruction i of b and goes
// on after it.
func (c *compiler) runAtomic(r *run, b *ssa.BasicBlock, i int) string {
	in := b.Instrs[i].(*ssa.Call)
	callee, args := c.evaluate(r, in)
	r.top().block, r.top().index = b, i
	if r.atomic == 0 {
		r.atomic = len(r.frames) + 1
	}
	return c.perform(r, b, i, nil, &in.Call, callee, args)
}

// started returns the function that WaitGroup.Go starts, and its closure if it
// has one.
func (c *compiler) started(v ssa.Value, pos token.Pos) (*ssa.Function, *ssa.MakeClosure) {
	mc, _ := v.(*ssa.MakeClosure)
	if mc != nil {
		v = mc.Fn
	}
	fn, ok := v.(*ssa.Function)
	if !ok {
		c.unsupported(pos, "calling WaitGroup.Go with a function that is not known here")
	}
	fn = c.pkg.function(fn)
	c.needsBody(fn, pos, "calling")
	c.entered(fn, pos)
	return fn, mc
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

// FormatError is in TLC's output when a value has been formatted that has no
// model as text.
const FormatError = "tla-go: value without a model as text"

func (c *compiler) crash(r *run, b *ssa.BasicBlock, i int, site *ssa.Defer, text string) string {
	if r.mode != stepping {
		return fmt.Sprintf("Assert(FALSE, %q)", PanicError)
	}
	p := c.point(pointKey{kind: crash, block: b, index: i, site: site, why: text})
	if c.recovers {
		return c.throw(r, p, c.runtimePanic(text))
	}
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
	return c.endLoops(r, b.Succs[succ], firstNonPhi(b.Succs[succ])) + c.follow(r, b, succ)
}

func (c *compiler) follow(r *run, b *ssa.BasicBlock, succ int) string {
	f, to, pred := r.top(), b.Succs[succ], predIndex(b, succ)
	start := firstNonPhi(to)
	// The phis of a block all take their values at once.
	vals := make([]string, start)
	for i := range vals {
		phi := to.Instrs[i].(*ssa.Phi)
		if c.skips(r, phi) {
			continue
		}
		c.checkType(phi.Type(), phi.Pos())
		vals[i] = c.operand(r, phi.Edges[pred], phi.Pos())
	}
	if r.mode != stepping && slices.ContainsFunc(to.Preds, to.Dominates) {
		return c.loop(r, to, vals)
	}
	for i, v := range vals {
		f.env[to.Instrs[i].(*ssa.Phi)] = v
	}
	if r.mode != stepping {
		if f.visited[to] {
			c.unsupported(c.pos(to.Instrs[start]), "a goto into a loop in %s", r.mode)
		}
	} else if f.visited[to] || r.branches > maxBranches {
		at := start
		for ; ; at++ { // to the first instruction that does something
			if _, ok := to.Instrs[at].(*ssa.DebugRef); !ok {
				break
			}
		}
		if op, _ := sharedOp(to.Instrs[at]); op == Atomic && r.atomic == 0 {
			return c.stop(r, shared, to, at, nil) // the step would end there in any case
		}
		return c.stop(r, local, to, start, nil)
	}
	f.visited[to] = true
	return c.walk(r, to, start)
}

// loop translates a jump to the start of a loop, where a step cannot be split.
// The loop is a recursive operator of all that can differ between iterations:
// the phis, with values vals, and memory. What follows the loop is part of it.
func (c *compiler) loop(r *run, to *ssa.BasicBlock, vals []string) string {
	f := r.top()
	args := append(slices.DeleteFunc(slices.Clone(vals), func(v string) bool { return v == "" }), r.mem)
	call := func() string { return fmt.Sprintf("%s(%s)", f.loops[to], strings.Join(args, ", ")) }
	if f.loops[to] != "" { // the next iteration
		return call()
	}
	f.loops[to], f.visited[to] = r.newName("loop"), true
	first := call()
	var params []string
	for i, v := range vals {
		if v != "" {
			phi := to.Instrs[i].(*ssa.Phi)
			f.env[phi] = r.newName(c.name(phi))
			params = append(params, f.env[phi])
		}
	}
	r.mem = r.newName("mem1")
	params = append(params, r.mem)
	name := f.loops[to]
	return fmt.Sprintf("LET RECURSIVE %s(%s)\n    %s(%s) ==\n      %s\nIN %s",
		name, strings.Repeat("_, ", len(params)-1)+"_", name, strings.Join(params, ", "),
		indentBy(6, c.walk(r, to, len(vals))), first)
}

// enter starts running fn in a new frame.
func (c *compiler) enter(r *run, fn *ssa.Function, closure string, args []string) string {
	fn = c.variant(fn)
	f := r.push(fn)
	for i, p := range fn.Params {
		f.env[p] = args[i]
	}
	for i, v := range fn.FreeVars {
		f.env[v] = fmt.Sprintf("%s[%d]", closure, i+2) // after the function's number
	}
	if r.mode != stepping {
		if len(r.frames) > maxDepth {
			c.unsupported(fn.Pos(), "recursion in %s", r.mode)
		}
	} else if r.atomic == 0 && (len(r.frames) > maxInlined || r.branches > maxBranches) {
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
		if len(r.frames) < r.atomic {
			r.atomic = 0
		}
		f := r.top()
		if f.panic != "" { // on to its next deferred call
			return c.stop(r, unwind, f.fn.Recover, 0, nil)
		}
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
	case len(vals) == 0 || r.base == "<<>>":
		return r.state(r.base)
	}
	return r.state(fmt.Sprintf("Return(%s, %s)", r.base, val))
}

// state is what a step results in.
func (r *run) state(stack string) string {
	return fmt.Sprintf("[stack |-> %s, mem |-> %s]", stack, r.mem)
}

// noDefers is what a frame has when no deferred calls are pending.
const noDefers = "<<>>"

// deferSites returns the defer statements of fn. It leaves out "defer recover()",
// which does nothing, as no deferred function calls it.
func deferSites(fn *ssa.Function) []*ssa.Defer {
	var sites []*ssa.Defer
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if d, ok := instr.(*ssa.Defer); ok && !isRecover(&d.Call) {
				sites = append(sites, d)
			}
		}
	}
	return sites
}

// pushDefer adds a call to the frame's pending calls, as the number of its
// defer statement followed by the values it needs.
func (c *compiler) pushDefer(r *run, b *ssa.BasicBlock, i int, in *ssa.Defer) (string, bool) {
	var check string
	if r.mode != stepping {
		c.unsupported(c.pos(in), "defer in %s", r.mode)
	}
	if in.DeferStack != nil {
		c.unsupported(c.pos(in), "defer in a range-over-func loop")
	}
	if isRecover(&in.Call) { // see deferSites
		return "", false
	}
	if c.sites[in] == 0 {
		c.sites[in] = len(c.sites) + 1
	}
	if c.mayRecover(in) || !c.exits && c.mayExit(&in.Call, map[*ssa.Function]bool{}) {
		c.uses.recovers = true // from the next translation on
	}
	kinds := []int{0}
	call := []string{fmt.Sprint(c.sites[in])}
	if op, args := sharedCall(&in.Call); op == SpawnDone {
		c.unsupported(c.pos(in), "deferring WaitGroup.Go")
	} else if op == Copy || op == Clear || op == MapClear {
		c.unsupported(c.pos(in), "deferring %s", in.Call.Value.Name())
	} else if op != None {
		for _, a := range args {
			call = append(call, c.operand(r, a, c.pos(in)))
			kinds = append(kinds, c.localKind(a))
		}
	} else {
		callee, args := c.evaluate(r, in)
		if in.Call.IsInvoke() {
			check = fmt.Sprintf("IF %s[1] = 0\nTHEN %s\nELSE ", callee, c.crash(r, b, i, nil, "nil pointer dereference"))
		}
		if hasCallee(&in.Call) {
			call = append(call, callee)
			kinds = append(kinds, c.localKind(in.Call.Value))
		}
		call = append(call, args...)
		for _, a := range in.Call.Args {
			kinds = append(kinds, c.localKind(a))
		}
	}
	for len(c.callKinds) < c.sites[in] {
		c.callKinds = append(c.callKinds, 0)
	}
	c.callKinds[c.sites[in]-1] = c.uses.clock.all(kinds)
	text, name := r.let("defers", fmt.Sprintf("Append(%s, %s)", r.top().defers, tuple(call)))
	r.top().defers = name
	return check + text, false
}

// runDefers makes the last pending call, if any, and comes back for the others.
func (c *compiler) runDefers(r *run, b *ssa.BasicBlock, i int) string {
	pending := r.top().defers
	rest := r.clone()
	rest.top().defers = noDefers
	return fmt.Sprintf("IF Len(%s) = 0\nTHEN %s\nELSE ", pending, indent(c.walk(rest, b, i+1))) + c.runLast(r, b, i)
}

// runLast makes the last pending call. There must be one.
func (c *compiler) runLast(r *run, b *ssa.BasicBlock, i int) string {
	var out strings.Builder
	text, call := r.let("call", fmt.Sprintf("Last(%s)", r.top().defers))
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
	if op, args := sharedCall(&site.Call); op != None {
		c.onlyInSteps(r, c.pos(site))
		var check string
		switch op {
		case Close: // which has its own message for nil
		case MapDelete:
			check = c.hashCheck(r, b, i, site, args[0].Type().Underlying().(*types.Map).Key(), call+"[3]")
		default:
			check = c.nilCheck(r, b, i, site, args[0], call+"[2]")
		}
		return check + c.stop(r, deferred, b, i, site)
	}
	next := 2
	arg := func() string { next++; return fmt.Sprintf("%s[%d]", call, next-1) }
	var callee string
	if hasCallee(&site.Call) {
		callee = arg()
	}
	var args []string
	for range site.Call.Args {
		args = append(args, arg())
	}
	f := r.top()
	f.defers = "Front(" + f.defers + ")"
	f.block, f.index = b, i
	return c.perform(r, b, i, site, &site.Call, callee, args)
}

// stop ends the step just before instruction i of b.
func (c *compiler) stop(r *run, kind pointKind, b *ssa.BasicBlock, i int, site *ssa.Defer) string {
	return c.stopAt(r, pointKey{kind: kind, block: b, index: i, site: site})
}

func (c *compiler) stopAt(r *run, key pointKey) string {
	b, i := key.block, key.index
	if r.mode != stepping {
		c.unsupported(c.pos(b.Instrs[i]), "%s (internal error: a step in %s)", describe(b.Instrs[i]), r.mode)
	}
	frames := c.waiting(r.frames[:len(r.frames)-1])
	frames = append(frames, c.record(c.point(key), r.top(), ""))
	if r.base == "<<>>" {
		return r.state(tuple(frames))
	}
	return r.state(r.base + " \\o " + tuple(frames))
}

// waiting returns the states of frames that wait for a call to return.
func (c *compiler) waiting(frames []*frame) []string {
	var out []string
	for _, f := range frames {
		if f.panic != "" {
			out = append(out, c.record(c.unwindPoint(f.fn), f, "0"))
			continue
		}
		ret := "0" // set, but not used, by deferred calls
		if call, ok := f.block.Instrs[f.index].(*ssa.Call); ok {
			ret = zeroResult(call.Call.Signature().Results())
		}
		out = append(out, c.record(c.point(pointKey{kind: resume, block: f.block, index: f.index}), f, ret))
	}
	return out
}

// record returns the TLA+ value of f stopped at p, with the result it has if p
// is a resume point.
func (c *compiler) record(p *point, f *frame, ret string) string {
	p.recorded, p.defers = true, p.defers || f.defers != ""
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
	if p.unwinds() {
		fields = append(fields, "panic |-> "+f.panic, "ret |-> 0")
	}
	if p.kind == resume {
		fields = append(fields, "ret |-> "+ret)
		if c.recovers && f.defers != "" {
			c.unwindPoint(p.block.Parent()) // a call may panic
		}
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

func (c *compiler) liveness(fn *ssa.Function) liveness {
	if c.live[fn] == nil {
		var results valueSet
		if c.recovers && fn.Recover != nil { // a panic can lead there from anywhere
			results = newLiveness(fn, nil).at(fn.Recover, 0)
		}
		c.live[fn] = newLiveness(fn, results)
	}
	return c.live[fn]
}

// liveAt returns the local values that a frame stopped at p holds.
func (c *compiler) liveAt(p *point) []ssa.Value {
	fn := p.block.Parent()
	var live valueSet
	if v, ok := p.block.Instrs[p.index].(ssa.Value); ok && p.kind == resume {
		live = c.liveness(fn).at(p.block, p.index+1)
		delete(live, v)
	} else {
		live = c.liveness(fn).at(p.block, p.index)
	}
	if rel := c.inits[fn]; rel != nil {
		maps.DeleteFunc(live, func(v ssa.Value, _ bool) bool { return !rel.has(v) })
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
		var args []ssa.Value
		switch p.Op, args = sharedOp(instr); p.Op {
		case Spawn:
			p.Text = "go " + c.pkg.describeCall(instr.(*ssa.Go).Common())
		case SpawnDone:
			fn, _ := c.started(args[1], c.pos(instr))
			p.Text = fmt.Sprintf("go %s in %s", fn.Name(), c.pkg.describeAddr(args[0]))
		case Select:
			cases, _ := commsOf(instr)
			for _, k := range cases {
				p.cases = append(p.cases, c.pkg.describeComm(k))
			}
			p.Text = "select {" + strings.Join(p.cases, ", ") + "}"
		default:
			p.Text = c.pkg.describeOp(p.Op, args...)
			if next, ok := instr.(*ssa.Next); ok {
				t := next.Iter.(*ssa.Range).X.Type().Underlying().(*types.Map).Key()
				p.key = func(mem []any, key any) string { return c.uses.formatValue(mem, key, t, 0) }
			}
			if key.queued {
				p.Text += " (waiting for readers)"
			}
		}
	case deferred:
		var args []ssa.Value
		p.Op, args = sharedCall(&key.site.Call)
		p.Text = c.pkg.describeOp(p.Op, args...) + " (deferred)"
		if key.queued {
			p.Text = c.pkg.describeOp(p.Op, args[0]) + " (deferred, waiting for readers)"
		}
	case finish:
		_, args := sharedOp(instr)
		p.Op, p.Text = Done, c.pkg.describeOp(Done, args[0])
	case crash:
		p.Op, p.Text = Crash, key.why
	case exit:
		p.Text = "runtime.Goexit"
	}
	if isShim(fn) {
		p.Pos = token.Position{}
		if key.kind != crash {
			p.Text = ""
		}
		switch p.Op {
		case Write:
			p.Text = "write the target of errors.As"
		case MapNext:
			p.Text = "Range of a sync.Map"
		}
		if call, ok := instr.(ssa.CallInstruction); ok && isSyncMethod(call.Common()) { // through an interface
			t := elem(call.Common().StaticCallee().Signature.Recv().Type())
			p.Text = fmt.Sprintf("%s a %s", verbs[p.Op], t)
			if key.queued {
				p.Text += " (waiting for readers)"
			}
		}
		if slices.Contains([]Op{Atomic, OnceBegin, OnceEnd, PoolTake, PoolGive, CondJoin, CondWait, CondSignal, CondBroadcast}, p.Op) {
			name := instr.(ssa.CallInstruction).Common().StaticCallee().Name()
			p.key = c.uses.formatItem // for PoolTake
			p.Text, p.Idle, p.clock = shimText[name], name == "atomicFire", strings.HasPrefix(name, "atomicReadClock")
		}
	}
	if at := c.pos(instr); c.pkg.inLibrary(at) {
		p.Pos = token.Position{}
		if p.Text != "" {
			p.Text += " (" + c.pkg.libraryLine(at) + ")"
		}
	}
	c.points[key] = p
	c.queue = append(c.queue, p)
	return p
}

func (p *Package) describeOp(op Op, args ...ssa.Value) string {
	switch op {
	case Send, Receive, Close, Atomic, Append, Copy, Clear, MapClear, MapNext:
		return verbs[op] + " " + p.describeValue(args[0])
	case MapGet, MapSet, MapDelete:
		return verbs[op] + " " + p.describeValue(args[0]) + "[" + p.describeIndex(args[1]) + "]"
	case MapLen, ChanLen:
		return verbs[op] + " len(" + p.describeValue(args[0]) + ")"
	}
	return verbs[op] + " " + p.describeAddr(args[0])
}

// sharedOp classifies an instruction that other goroutines may observe. The
// first argument is what it works on.
func sharedOp(instr ssa.Instruction) (Op, []ssa.Value) {
	switch in := instr.(type) {
	case *ssa.UnOp:
		switch in.Op {
		case token.MUL:
			return Read, []ssa.Value{in.X}
		case token.ARROW:
			return Receive, []ssa.Value{in.X}
		}
	case *ssa.Store:
		return Write, []ssa.Value{in.Addr}
	case *ssa.Send:
		return Send, []ssa.Value{in.Chan}
	case *ssa.Select:
		return Select, nil
	case *ssa.Lookup:
		if isMap(in.X.Type()) {
			return MapGet, []ssa.Value{in.X, in.Index}
		}
	case *ssa.MapUpdate:
		return MapSet, []ssa.Value{in.Map, in.Key}
	case *ssa.Next:
		if !in.IsString {
			return MapNext, []ssa.Value{in.Iter.(*ssa.Range).X}
		}
	case *ssa.Go:
		return Spawn, nil
	case *ssa.Call:
		return sharedCall(&in.Call)
	}
	return None, nil
}

var syncMethods = map[string]Op{
	"(*sync.Mutex).Lock":       Lock,
	"(*sync.Mutex).Unlock":     Unlock,
	"(*sync.RWMutex).Lock":     WriteLock,
	"(*sync.RWMutex).Unlock":   WriteUnlock,
	"(*sync.RWMutex).RLock":    ReadLock,
	"(*sync.RWMutex).RUnlock":  ReadUnlock,
	"(*sync.Mutex).TryLock":    TryLock,
	"(*sync.RWMutex).TryLock":  TryWriteLock,
	"(*sync.RWMutex).TryRLock": TryReadLock,
	"(*sync.WaitGroup).Add":    Add,
	"(*sync.WaitGroup).Done":   Done,
	"(*sync.WaitGroup).Wait":   Wait,
	"(*sync.WaitGroup).Go":     SpawnDone,
	shimPath + "sync.begin":    OnceBegin,
	shimPath + "sync.end":      OnceEnd,
	shimPath + "sync.take":     PoolTake,
	shimPath + "sync.give":     PoolGive,
	shimPath + "sync.join":     CondJoin,
	shimPath + "sync.wait":     CondWait,
	shimPath + "sync.signal":   CondSignal,
	shimPath + "sync.wakeAll":  CondBroadcast,
}

// isSyncMethod reports whether call is of a method that is an operation itself.
func isSyncMethod(call *ssa.CallCommon) bool {
	fn := call.StaticCallee()
	return fn != nil && fn.Signature.Recv() != nil && fn.Object() != nil && syncMethods[fn.Object().(*types.Func).FullName()] != None
}

func sharedCall(call *ssa.CallCommon) (Op, []ssa.Value) {
	if b, ok := call.Value.(*ssa.Builtin); ok && b.Name() == "close" {
		return Close, call.Args
	}
	if op := bulkOp(call); op != None {
		return op, call.Args
	}
	if op := builtinMapOp(call); op != None {
		return op, call.Args
	}
	if b, ok := call.Value.(*ssa.Builtin); ok && b.Name() == "len" && isChan(call.Args[0].Type()) {
		return ChanLen, call.Args
	}
	fn := call.StaticCallee()
	if fn == nil || fn.Object() == nil || len(call.Args) == 0 { // without arguments, it is a bound method
		return None, nil
	}
	if isAtomic(fn) {
		return Atomic, call.Args
	}
	if op := syncMethods[fn.Object().(*types.Func).FullName()]; op != None {
		return op, call.Args
	}
	if op := atomicOp(fn.Object().(*types.Func)); op != None {
		return op, call.Args
	}
	return None, nil
}

// global notes that g is in use, so that it gets a place in memory, and returns
// the variable that stands for it.
func (c *compiler) global(g *ssa.Global, pos token.Pos) *ssa.Global {
	g = c.pkg.variable(g)
	if path := g.Pkg.Pkg.Path(); g.Pkg != c.pkg.ssa && !strings.HasPrefix(path, shimPath) {
		c.require(path)
		if c.pkg.followed[path] == nil {
			c.unsupported(pos, "%s, a variable that has no model", g)
		}
		// Any package that can reach the variable may change it when it is
		// initialized. The standard library is trusted not to do that to its own.
		if imports := c.pkg.imports(); !imports.standard(path) {
			c.require(imports.importers(path)...)
		}
	}
	if by := c.pkg.set[g.Object()]; by != "" {
		c.unsupported(pos, "%s, a variable that is set by %s", c.pkg.qualified(g.Pkg, g.Name()), by)
	}
	if !slices.Contains(c.uses.globals, g) {
		c.uses.globals = append(c.uses.globals, g)
	}
	return g
}

// step translates the step that starts at p.
func (c *compiler) step(p *point) step {
	s := step{point: p}
	b, i, instr := p.block, p.index, p.block.Instrs[p.index]
	pos := c.pos(instr)
	r := newRun(stepping, "base", "mem")
	crashIf := func(cond, why string) string {
		return fmt.Sprintf("IF %s\nTHEN %s\nELSE ", cond, c.crash(r, b, p.index, p.site, why))
	}
	add := func(delta string) string {
		return crashIf(fmt.Sprintf("mem[%s] + %s < 0", s.addr, delta), "sync: negative WaitGroup counter") +
			r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = @ + %s]", s.addr, delta))
	}
	if p.kind == begin {
		s.next = c.enter(r, b.Parent(), "", nil)
		return s
	}
	if p.kind == finish {
		s.addr = "f.wg"
		s.accesses = []string{access(s.addr, "1", true, true)}
		s.next = add("(-1)") + r.state("base")
		return s
	}
	f := r.push(b.Parent())
	f.visited[b] = true
	for _, v := range c.liveAt(p) {
		f.env[v] = "f." + c.name(v)
	}
	if f.defers != "" {
		f.defers = "f.defers"
	}
	if p.unwinds() {
		f.panic = "f.panic"
	}

	switch p.kind {
	case unwind:
		s.next = c.unwind(r)
		return s
	case local:
		s.next = c.walk(r, b, i)
		return s
	case resume:
		if v, ok := instr.(ssa.Value); ok {
			f.env[v] = "f.ret"
			i++
		} // otherwise it is RunDefers, which goes on to the next deferred call
		s.next = c.walk(r, b, i)
		return s
	case deferred:
		s.addr = "Last(f.defers)[2]"
		f.defers = "Front(f.defers)"
	case shared:
		switch p.Op {
		case Send, Receive, Select:
			c.communicate(&s, r, b, i)
			return s
		case Atomic:
			if p.Idle {
				call := &instr.(*ssa.Call).Call
				s.guard = fires(call.StaticCallee(), c.operand(r, call.Args[0], pos))
			}
			if p.clock {
				s.picks = "Moments(mem, Lengths \\cup mem[Clock].lengths)"
				if instr.(*ssa.Call).Call.StaticCallee().Name() == "atomicReadClockForStart" {
					s.picks = "Moments(mem, {})"
				}
			}
			if args := instr.(*ssa.Call).Call.Args; len(args) > 0 && isPointer(args[0].Type()) && isSyncMap(elem(args[0].Type())) {
				s.accesses = []string{access(c.operand(r, args[0], pos), "1", true, true)}
			}
			s.next = c.runAtomic(r, b, i)
			return s
		case Append, Copy, Clear:
			var text string
			text, s.accesses = c.bulk(r, instr.(*ssa.Call))
			s.next = text + c.walk(r, b, i+1)
			return s
		case MapGet, MapSet, MapLen, MapDelete, MapClear, MapNext:
			if next, ok := instr.(*ssa.Next); ok {
				s.picks = c.picks(r, next)
			}
			text, access := c.useMap(r, instr, "pick")
			s.accesses = []string{access}
			s.next = text + c.walk(r, b, i+1)
			return s
		}
		i++
		if _, args := sharedOp(instr); args != nil {
			s.addr = c.operand(r, args[0], pos)
			if p.Op == Read || p.Op == Write {
				s.accesses = []string{access(s.addr, fmt.Sprint(size(elem(args[0].Type()))), p.Op == Write, false)}
			}
		}
	}

	if s.accesses == nil && s.addr != "" && p.Op != Close && p.Op != ChanLen {
		// Operations on locks and the like do not race with each other, but
		// they do with code that assigns to the variable.
		s.accesses = []string{access(s.addr, "1", true, true)}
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
	case WriteLock:
		if p.queued { // the last reader has handed the lock over
			s.guard = fmt.Sprintf("mem[%s] = -1", s.addr)
			break
		}
		s.guard = fmt.Sprintf("mem[%s] >= 0", s.addr)
		text := r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = -1 - @]", s.addr))
		queue := r.clone()
		if p.kind == deferred {
			queue.top().defers = "f.defers"
		}
		key := p.pointKey
		key.queued = true
		effect = text + fmt.Sprintf("IF mem[%s] > 0\nTHEN %s\nELSE ", s.addr, indent(c.stopAt(queue, key)))
	case WriteUnlock:
		s.guard = fmt.Sprintf("mem[%s] = -1", s.addr)
		effect = r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = 0]", s.addr))
	case ReadLock:
		s.guard = fmt.Sprintf("mem[%s] >= 0", s.addr)
		effect = r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = @ + 1]", s.addr))
	case ReadUnlock:
		s.guard = fmt.Sprintf("mem[%s] \\notin {-1, 0}", s.addr)
		effect = r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = IF @ > 0 THEN @ - 1 ELSE @ + 1]", s.addr))
	case TryLock, TryWriteLock, TryReadLock:
		free, locked := "~mem[%s]", "TRUE"
		switch p.Op {
		case TryWriteLock:
			free, locked = "mem[%s] = 0", "-1"
		case TryReadLock:
			free, locked = "mem[%s] >= 0", "@ + 1"
		}
		free = fmt.Sprintf(free, s.addr)
		if p.kind == shared {
			effect = c.bind(r, f, instr.(*ssa.Call), free)
		}
		effect += r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = IF %s THEN %s ELSE @]", s.addr, free, locked))
	case ChanLen:
		n, _ := c.length(r, instr.(*ssa.Call))
		effect = c.bind(r, f, instr.(*ssa.Call), c.fromInt(n))
	case AtomicLoad, AtomicStore, AtomicSwap, AtomicCompareAndSwap, AtomicAdd, AtomicAnd, AtomicOr:
		var call *ssa.CallCommon
		var args []string
		if p.kind == deferred {
			call = &p.site.Call
			for k := range call.Args[1:] {
				args = append(args, fmt.Sprintf("Last(f.defers)[%d]", k+3))
			}
		} else {
			call = &instr.(*ssa.Call).Call
			for _, a := range call.Args[1:] {
				if p.Op == AtomicAdd {
					args = append(args, c.delta(r, a, pos))
				} else {
					args = append(args, c.operand(r, a, pos))
				}
			}
		}
		checks, result, val := c.atomic(&s, call, args, crashIf)
		effect = checks
		if p.kind == shared && result != "" {
			effect += c.bind(r, f, instr.(*ssa.Call), result)
		}
		if val != "" {
			effect += r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = %s]", s.addr, val))
		}
	case OnceBegin:
		s.guard = fmt.Sprintf("mem[%s] # 1", s.addr)
		effect = c.bind(r, f, instr.(*ssa.Call), fmt.Sprintf("mem[%s] = 0", s.addr)) +
			r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = IF @ = 0 THEN 1 ELSE @]", s.addr))
	case OnceEnd:
		effect = r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = 2]", s.addr))
	case PoolTake:
		s.picks = fmt.Sprintf("Takeable(mem[%s])", s.addr)
		effect = c.bind(r, f, instr.(*ssa.Call), "pick[1]") +
			r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = @ \\ {pick}]", s.addr))
	case PoolGive:
		x := c.operand(r, instr.(*ssa.Call).Call.Args[1], pos)
		effect = r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = WithItem(@, %s)]", s.addr, x))
	case CondJoin:
		effect = r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = Append(@, g)]", s.addr))
	case CondWait:
		s.guard = fmt.Sprintf("\\A i \\in DOMAIN mem[%s] : mem[%s][i] # g", s.addr, s.addr)
	case CondSignal:
		effect = r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = SubSeq(@, 2, Len(@))]", s.addr))
	case CondBroadcast:
		effect = r.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = <<>>]", s.addr))
	case Spawn:
		call := instr.(*ssa.Go)
		callee, args := c.evaluate(r, call)
		s.born = c.perform(newRun(stepping, "<<>>", "mem"), b, p.index, nil, &call.Call, callee, args)
		r.mem = "born.mem"
	case Close:
		effect = crashIf(s.addr+" = 0", "close of nil channel") +
			crashIf(fmt.Sprintf("mem[%s].closed", s.addr), "close of closed channel") +
			r.setMem(fmt.Sprintf("[mem EXCEPT ![%s].closed = TRUE]", s.addr))
	case Add:
		if p.kind == deferred {
			effect = add(c.toInt("Last(f.defers)[3]", types.Typ[types.Int]))
		} else {
			effect = add(c.count(r, instr.(*ssa.Call).Call.Args[1], pos))
		}
	case MapDelete: // deferred
		s.accesses = []string{mapAccess(s.addr, true, false)}
		effect = r.setMem(fmt.Sprintf("DeleteEntry(mem, %s, Last(f.defers)[3])", s.addr))
	case Done:
		effect = add("(-1)")
	case Wait:
		s.guard = fmt.Sprintf("mem[%s] = 0", s.addr)
	case SpawnDone: // Add, then a goroutine that calls the function and then Done
		fn, mc := c.started(instr.(*ssa.Call).Call.Args[1], pos)
		var closure string
		if mc != nil {
			closure = c.operand(r, mc, pos)
		}
		after := c.point(pointKey{kind: finish, block: b, index: p.index})
		born := newRun(stepping, fmt.Sprintf("<<[pc |-> %q, wg |-> %s]>>", after.pc, s.addr), "mem")
		added := born.setMem(fmt.Sprintf("[mem EXCEPT ![%s] = @ + 1]", s.addr))
		s.born = added + c.enter(born, fn, closure, nil)
		r.mem = "born.mem"
	}
	if p.unwinds() {
		s.next = effect + c.stop(r, unwind, b, 0, nil)
	} else {
		s.next = effect + c.walk(r, b, i)
	}
	return s
}

// pos returns the best known source position of instr. Reads of variables have
// none of their own, so it comes from their debug information or, failing that,
// from the instruction that uses them.
func (c *compiler) pos(instr ssa.Instruction) token.Pos {
	if next, ok := instr.(*ssa.Next); ok {
		instr = next.Iter.(*ssa.Range)
	}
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
	case *ssa.MakeInterface, *ssa.ChangeInterface, *ssa.TypeAssert:
		return "interfaces"
	}
	return fmt.Sprintf("this code (%T)", instr)
}
