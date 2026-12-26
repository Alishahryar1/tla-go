package translate

import (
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

type pointKind int

const (
	shared pointKind = iota // before a shared operation
	local                   // before local code, to break up loops and long steps
	resume                  // after a call, waiting for its result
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
)

// Point is a place where a goroutine can be between two steps.
type Point struct {
	Op   Op
	Var  string // the package variable that Op uses
	Func string
	Pos  token.Position
	Text string
}

type pointKey struct {
	kind  pointKind
	block *ssa.BasicBlock
	index int
}

type point struct {
	pointKey
	pc     string
	global *ssa.Global
	Point
}

type step struct {
	*point
	guard  string
	assign string // new value of the point's global, if it changes
	spawn  string // stack of the started goroutine, if any
	stack  string // the goroutine's own new stack
}

// Limits on the local code in one step. Reaching one only splits the step.
const (
	maxBranches = 6
	maxInlined  = 6
)

type compiler struct {
	pkg       *Package
	points    map[pointKey]*point
	queue     []*point
	globals   []*ssa.Global
	names     map[ssa.Value]string // TLA+ names of globals and local values
	live      map[*ssa.Function]liveness
	positions map[*ssa.Function]map[ssa.Value]token.Pos // from debug information
}

func (c *compiler) unsupported(pos token.Pos, format string, args ...any) {
	panic(&UnsupportedError{c.pkg.fset.Position(pos), fmt.Sprintf(format, args...)})
}

// frame is a function being run by the current step.
type frame struct {
	env     map[ssa.Value]string
	visited map[*ssa.BasicBlock]bool
	block   *ssa.BasicBlock // the call being made, for all but the top frame
	index   int
}

// run is the state of the current step along one path through the code.
type run struct {
	base     string // the frames below those entered in this step
	frames   []*frame
	branches int
	defined  map[string]bool
	pure     bool // evaluating an invariant, which must be a single expression
}

func newRun(base string) *run {
	return &run{base: base, defined: map[string]bool{}}
}

func (r *run) top() *frame { return r.frames[len(r.frames)-1] }

func (r *run) push() *frame {
	f := &frame{env: map[ssa.Value]string{}, visited: map[*ssa.BasicBlock]bool{}}
	r.frames = append(r.frames, f)
	return f
}

func (r *run) clone() *run {
	n := *r
	n.defined = maps.Clone(r.defined)
	n.frames = nil
	for _, f := range r.frames {
		g := *f
		g.env, g.visited = maps.Clone(f.env), maps.Clone(f.visited)
		n.frames = append(n.frames, &g)
	}
	return &n
}

// bind gives v the value expr and returns the TLA+ text that introduces it.
func (c *compiler) bind(r *run, f *frame, v ssa.Value, expr string) string {
	base := c.name(v)
	name := base
	for i := 2; r.defined[name]; i++ {
		name = fmt.Sprintf("%s_%d", base, i)
	}
	r.defined[name] = true
	f.env[v] = name
	return fmt.Sprintf("LET %s == %s IN\n", name, expr)
}

func (c *compiler) operand(r *run, v ssa.Value, pos token.Pos) string {
	switch v := v.(type) {
	case *ssa.Const:
		return c.literal(v, pos)
	case *ssa.Global:
		c.unsupported(pos, "using the address of %s", v.Name())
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
// result is an expression for the goroutine's new stack or, for an invariant,
// for its result.
func (c *compiler) walk(r *run, b *ssa.BasicBlock, i int) string {
	var out strings.Builder
	for ; i < len(b.Instrs); i++ {
		instr := b.Instrs[i]
		if op, global := c.sharedOp(instr); op != None {
			if !r.pure {
				return out.String() + c.stop(r, shared, b, i)
			}
			if op != Read {
				c.unsupported(c.pos(instr), "an invariant that does more than read variables")
			}
			c.readable(global, c.pos(instr))
			out.WriteString(c.bind(r, r.top(), instr.(ssa.Value), c.name(global)))
			continue
		}

		arg := func(v ssa.Value) string { return c.operand(r, v, c.pos(instr)) }
		set := func(v ssa.Value, expr string) { out.WriteString(c.bind(r, r.top(), v, expr)) }
		switch in := instr.(type) {
		case *ssa.DebugRef, *ssa.Phi: // a phi gets its value on the jump into its block
		case *ssa.BinOp:
			set(in, c.binOp(in, arg(in.X), arg(in.Y)))
		case *ssa.UnOp:
			c.checkType(in.X.Type(), c.pos(in))
			switch in.Op {
			case token.NOT:
				set(in, "~"+arg(in.X))
			case token.SUB:
				set(in, wrap(in.Type(), "(0 - "+arg(in.X)+")"))
			default:
				c.unsupported(c.pos(in), "the unary %s operator", in.Op)
			}
		case *ssa.Convert:
			if !isInt(in.X.Type()) || !isInt(in.Type()) {
				c.unsupported(c.pos(in), "converting %s to %s", in.X.Type(), in.Type())
			}
			set(in, wrap(in.Type(), arg(in.X)))
		case *ssa.ChangeType:
			c.checkType(in.Type(), c.pos(in))
			set(in, arg(in.X))
		case *ssa.Extract:
			set(in, fmt.Sprintf("%s[%d]", arg(in.Tuple), in.Index+1))
		case *ssa.If:
			cond := arg(in.Cond)
			r.branches++
			other := r.clone()
			fmt.Fprintf(&out, "IF %s\nTHEN %s\nELSE %s", cond,
				indent(c.jump(r, b, 0)), indent(c.jump(other, b, 1)))
			return out.String()
		case *ssa.Jump:
			return out.String() + c.jump(r, b, 0)
		case *ssa.Call:
			callee := c.callee(in)
			var args []string
			for _, a := range in.Call.Args {
				args = append(args, arg(a))
			}
			r.top().block, r.top().index = b, i
			return out.String() + c.enter(r, callee, args)
		case *ssa.Return:
			var vals []string
			for _, v := range in.Results {
				c.checkType(v.Type(), c.pos(in))
				vals = append(vals, arg(v))
			}
			return out.String() + c.ret(r, vals)
		default:
			c.unsupported(c.pos(instr), "%s", describe(instr))
		}
	}
	panic("translate: block without a terminator")
}

// jump follows the succ'th edge out of b.
func (c *compiler) jump(r *run, b *ssa.BasicBlock, succ int) string {
	f, to, pred := r.top(), b.Succs[succ], predIndex(b, succ)
	start := firstNonPhi(to)
	// The phis of a block all take their values at once.
	vals := make([]string, start)
	for i := range vals {
		phi := to.Instrs[i].(*ssa.Phi)
		c.checkType(phi.Type(), phi.Pos())
		vals[i] = c.operand(r, phi.Edges[pred], phi.Pos())
	}
	for i, v := range vals {
		f.env[to.Instrs[i].(*ssa.Phi)] = v
	}
	if f.visited[to] && r.pure {
		c.unsupported(c.pos(to.Instrs[start]), "a loop in an invariant")
	}
	if !r.pure && (f.visited[to] || r.branches > maxBranches) {
		return c.stop(r, local, to, start)
	}
	f.visited[to] = true
	return c.walk(r, to, start)
}

// callee returns the function called by call, which must be known statically.
func (c *compiler) callee(call ssa.CallInstruction) *ssa.Function {
	common := call.Common()
	fn := common.StaticCallee()
	if fn == nil {
		if b, ok := common.Value.(*ssa.Builtin); ok {
			c.unsupported(c.pos(call), "the builtin %s", b.Name())
		}
		c.unsupported(c.pos(call), "calling an interface method or function value")
	}
	if len(fn.FreeVars) > 0 {
		c.unsupported(c.pos(call), "a function literal that uses variables of the enclosing function")
	}
	if len(fn.Blocks) == 0 {
		c.unsupported(c.pos(call), "calling %s, which is outside the package", fn)
	}
	return fn
}

// enter starts running fn in a new frame.
func (c *compiler) enter(r *run, fn *ssa.Function, args []string) string {
	f := r.push()
	for i, p := range fn.Params {
		c.checkType(p.Type(), p.Pos())
		f.env[p] = args[i]
	}
	if len(r.frames) > maxInlined {
		if r.pure {
			c.unsupported(fn.Pos(), "recursion or deep calls in an invariant")
		}
		return c.stop(r, local, fn.Blocks[0], 0)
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
		var out string
		if len(vals) > 0 {
			out = c.bind(r, f, f.block.Instrs[f.index].(*ssa.Call), val)
		}
		return out + c.walk(r, f.block, f.index+1)
	}
	if r.pure {
		return val
	}
	if len(vals) == 0 || r.base == "<<>>" {
		return r.base
	}
	return fmt.Sprintf("Return(%s, %s)", r.base, val)
}

// stop ends the step just before instruction i of b.
func (c *compiler) stop(r *run, kind pointKind, b *ssa.BasicBlock, i int) string {
	var frames []string
	last := len(r.frames) - 1
	for _, f := range r.frames[:last] {
		frames = append(frames, c.record(c.point(resume, f.block, f.index), f))
	}
	frames = append(frames, c.record(c.point(kind, b, i), r.top()))
	if r.base == "<<>>" {
		return tuple(frames)
	}
	return r.base + " \\o " + tuple(frames)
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
	if p.kind == resume {
		if results := p.block.Instrs[p.index].(*ssa.Call).Call.Signature().Results(); results.Len() > 0 {
			fields = append(fields, "ret |-> "+c.zero(results))
		}
	}
	return "[" + strings.Join(fields, ", ") + "]"
}

// liveAt returns the local values that a frame stopped at p holds.
func (c *compiler) liveAt(p *point) []ssa.Value {
	fn := p.block.Parent()
	if c.live[fn] == nil {
		c.live[fn] = newLiveness(fn)
	}
	var live valueSet
	if p.kind == resume {
		live = c.live[fn].at(p.block, p.index+1)
		delete(live, p.block.Instrs[p.index].(*ssa.Call))
	} else {
		live = c.live[fn].at(p.block, p.index)
	}
	return slices.SortedFunc(maps.Keys(live), func(a, b ssa.Value) int {
		return strings.Compare(c.name(a), c.name(b))
	})
}

// point returns the point for a place in the code, queueing its step the first
// time it is reached.
func (c *compiler) point(kind pointKind, b *ssa.BasicBlock, i int) *point {
	key := pointKey{kind, b, i}
	if p := c.points[key]; p != nil {
		return p
	}
	fn := b.Parent()
	p := &point{pointKey: key, pc: fmt.Sprintf("%s_%d", clean(fn.Name()), len(c.points)+1)}
	p.Func, p.Pos = fn.Name(), c.pkg.fset.Position(c.pos(b.Instrs[i]))
	if kind == shared {
		p.Op, p.global = c.sharedOp(b.Instrs[i])
		verb := map[Op]string{Read: "read", Write: "write", Lock: "lock", Unlock: "unlock"}[p.Op]
		if p.Op == Spawn {
			p.Text = "go " + c.callee(b.Instrs[i].(*ssa.Go)).Name()
		} else {
			p.Var = p.global.Name()
			p.Text = verb + " " + p.Var
		}
	}
	c.points[key] = p
	c.queue = append(c.queue, p)
	return p
}

// sharedOp classifies an instruction that other goroutines can observe.
func (c *compiler) sharedOp(instr ssa.Instruction) (Op, *ssa.Global) {
	switch in := instr.(type) {
	case *ssa.UnOp:
		if in.Op == token.MUL {
			return Read, c.global(in.X, c.pos(in))
		}
	case *ssa.Store:
		return Write, c.global(in.Addr, c.pos(in))
	case *ssa.Go:
		return Spawn, nil
	case *ssa.Call:
		fn := in.Call.StaticCallee()
		if fn == nil || fn.Object() == nil {
			return None, nil
		}
		switch fn.Object().(*types.Func).FullName() {
		case "(*sync.Mutex).Lock":
			return Lock, c.global(in.Call.Args[0], c.pos(in))
		case "(*sync.Mutex).Unlock":
			return Unlock, c.global(in.Call.Args[0], c.pos(in))
		}
	}
	return None, nil
}

// global returns the package variable at addr.
func (c *compiler) global(addr ssa.Value, pos token.Pos) *ssa.Global {
	g, ok := addr.(*ssa.Global)
	if !ok {
		c.unsupported(pos, "memory other than package variables (here %s)", addr.Type())
	}
	if g.Pkg != c.pkg.ssa {
		c.unsupported(pos, "%s, a variable of another package", g)
	}
	if t := deref(g); !isMutex(t) {
		c.checkType(t, pos)
	}
	if !slices.Contains(c.globals, g) {
		c.globals = append(c.globals, g)
	}
	return g
}

// readable fails for a mutex, which has no value to read or copy.
func (c *compiler) readable(g *ssa.Global, pos token.Pos) {
	if isMutex(deref(g)) {
		c.unsupported(pos, "copying the mutex %s", g.Name())
	}
}

func deref(g *ssa.Global) types.Type { return g.Type().(*types.Pointer).Elem() }

// step translates the step that starts at p.
func (c *compiler) step(p *point) step {
	s := step{point: p}
	instr := p.block.Instrs[p.index]
	r := newRun("base")
	f := r.push()
	f.visited[p.block] = true
	for _, v := range c.liveAt(p) {
		f.env[v] = "f." + c.name(v)
	}
	if p.kind == local {
		s.stack = c.walk(r, p.block, p.index)
		return s
	}

	var prefix string
	if p.kind == resume {
		call := instr.(*ssa.Call)
		if call.Call.Signature().Results().Len() > 0 {
			f.env[call] = "f.ret"
		}
	}
	switch p.Op {
	case Read:
		c.readable(p.global, c.pos(instr))
		prefix = c.bind(r, f, instr.(*ssa.UnOp), c.name(p.global))
	case Write:
		c.readable(p.global, c.pos(instr))
		s.assign = c.operand(r, instr.(*ssa.Store).Val, c.pos(instr))
	case Lock:
		s.guard, s.assign = "~"+c.name(p.global), "TRUE"
	case Unlock:
		s.guard, s.assign = c.name(p.global), "FALSE"
	case Spawn:
		call := instr.(*ssa.Go)
		var args []string
		for _, a := range call.Call.Args {
			args = append(args, c.operand(r, a, c.pos(instr)))
		}
		s.spawn = c.enter(newRun("<<>>"), c.callee(call), args)
	}
	s.stack = prefix + c.walk(r, p.block, p.index+1)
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
	case *ssa.Defer, *ssa.RunDefers:
		return "defer"
	case *ssa.Panic:
		return "panic"
	case *ssa.Send, *ssa.MakeChan, *ssa.Select:
		return "channels"
	case *ssa.Alloc:
		return "a variable whose address is taken, or that a function literal uses"
	case *ssa.MakeClosure:
		return "a function literal that uses variables of the enclosing function"
	case *ssa.FieldAddr, *ssa.Field:
		return "struct fields"
	case *ssa.MakeInterface, *ssa.ChangeInterface, *ssa.TypeAssert:
		return "interfaces"
	case *ssa.MakeMap, *ssa.MapUpdate, *ssa.Lookup:
		return "maps"
	case *ssa.MakeSlice, *ssa.Slice, *ssa.IndexAddr, *ssa.Index:
		return "slices, arrays and strings"
	}
	return fmt.Sprintf("this code (%T)", instr)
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
