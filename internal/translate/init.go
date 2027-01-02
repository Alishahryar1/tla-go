package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// initFrames returns the frames that initialize the packages, the last one to
// run first. Goroutine 1 runs them before the model, like any other code, except
// for what the translator has run ahead.
//
// Real packages initialize much that a model never uses, often with code that
// is not supported, such as a call to regexp.MustCompile. That code is skipped,
// but only if nothing connects it to the variables in use; see relevance.
func (c *compiler) initFrames() []string {
	pkgs := c.initialized()

	inits := make([]*ssa.Function, len(pkgs))
	for i, pkg := range pkgs {
		inits[i] = pkg.Func("init")
	}

	rel := c.newRelevance(inits)
	c.setup = rel

	for _, init := range inits {
		c.inits[init] = rel
	}

	c.alone = !c.uses.early

	defer func() { c.alone = false }()

	for _, pkg := range pkgs {
		for _, name := range slices.Sorted(maps.Keys(pkg.Members)) {
			if global, ok := pkg.Members[name].(*ssa.Global); ok && rel.has(global) {
				// If it is not supported, whatever uses it finds that too.
				_ = catchUnsupported(func() { c.global(global, global.Pos()) })
			}
		}
	}

	return c.runInits(slices.DeleteFunc(inits, func(init *ssa.Function) bool {
		return !slices.ContainsFunc(init.Blocks, func(block *ssa.BasicBlock) bool {
			return slices.ContainsFunc(block.Instrs, func(instr ssa.Instruction) bool { return rel.has(instr) })
		})
	}))
}

// runInits runs initializers ahead, from the last one on, and returns the frames for the
// rest.
func (c *compiler) runInits(inits []*ssa.Function) []string {
	c.ahead = c.newAhead()

	var last []string // of the first one that does not get to its end

	for c.alone && len(inits) > 0 && last == nil {
		last = c.ahead.run(inits[len(inits)-1])
		inits = inits[:len(inits)-1]
	}

	frames := make([]string, 0, len(inits)+len(last))
	for _, init := range inits {
		frames = append(frames, c.record(c.point(startOf(init.Blocks[0]).key(local)), newFrame(init), ""))
	}

	return append(frames, last...)
}

// initialized returns the packages that are initialized, the last one first.
func (c *compiler) initialized() []*ssa.Package {
	pkgs := []*ssa.Package{c.pkg.ssa}

	if len(c.pkg.followed) > 0 {
		for _, path := range slices.Backward(c.pkg.graph.initOrder()) {
			if pkg := c.pkg.followed[path]; pkg != nil {
				pkgs = append(pkgs, pkg)
			}
		}
	}

	for _, path := range shimmed() {
		if shim := c.pkg.shims[path]; shim != nil {
			pkgs = append(pkgs, shim)
		}
	}

	return pkgs
}

// relevance divides the code of the package initializers, and all that it uses,
// into groups that cannot affect each other. Two things are in one group if
// one uses the other in any way, so a group that has none of the variables in
// use cannot change them, not even through pointers, closures or callbacks.
//
// Functions count only if the initializers can run them. Others may well use
// the same variables, but do nothing to them yet.
//
// It is a union-find structure whose nodes are ssa.Values, ssa.Instructions
// and the marks below.
type relevance struct {
	parent map[any]any
	rank   map[any]int          // of the roots, at least the length of the longest path to them
	used   map[any]bool         // the roots of the groups of the variables in use
	vars   map[*ssa.Global]bool // all variables that the initializers can use
	code   map[any]int          // how many functions the groups have, by root
	names  map[any][]string     // those of the variables of the groups, by root
}

// code marks the body of a function, as opposed to a reference to it: having a
// function does nothing until something calls it.
type code struct{ fn *ssa.Function }

// outside marks other packages, which can keep a callback and call it later.
type outside struct{}

// newRelevance returns the groups of the initializers with the variables in use.
func (c *compiler) newRelevance(inits []*ssa.Function) *relevance {
	if c.pkg.facts.setup == nil {
		c.pkg.facts.setup = c.trace(inits)
	}

	rel := *c.pkg.facts.setup
	rel.used = map[any]bool{}

	for _, global := range c.uses.globals {
		rel.used[rel.find(global)] = true
	}

	return &rel
}

// trace finds the groups.
func (c *compiler) trace(inits []*ssa.Function) *relevance {
	rel := &relevance{
		parent: map[any]any{}, rank: map[any]int{}, used: nil, vars: map[*ssa.Global]bool{},
		code: map[any]int{}, names: map[any][]string{},
	}
	trace := &tracer{
		c: c, rel: rel, inits: inits, visited: map[*ssa.Function]bool{},
		calls: nil, external: nil, references: nil,
	}

	for _, init := range inits {
		trace.visit(init)
	}

	for trace.connectReferences() { // which can find new ones
	}

	for function := range trace.visited {
		rel.code[rel.find(code{function})]++
	}

	for global := range rel.vars {
		root := rel.find(global)
		rel.names[root] = append(rel.names[root], global.String())
	}

	for root, names := range rel.names {
		slices.Sort(names)
		rel.names[root] = slices.Clip(names) // as many stops share it
	}

	return rel
}

func (rel *relevance) find(node any) any {
	for {
		parent, ok := rel.parent[node]
		if !ok {
			return node
		}

		if next, ok := rel.parent[parent]; ok {
			rel.parent[node] = next // halves the path for the next time
		}

		node = parent
	}
}

// join puts two nodes in one group and reports whether they were in two.
func (rel *relevance) join(one, other any) bool {
	one, other = rel.find(one), rel.find(other)
	if one == other {
		return false
	}

	if rel.rank[one] > rel.rank[other] {
		one, other = other, one
	}

	if rel.rank[one] == rel.rank[other] {
		rel.rank[other]++
	}

	rel.parent[one] = other

	return true
}

// varsWith returns the names of the variables in the group of node.
func (rel *relevance) varsWith(node any) []string { return rel.names[rel.find(node)] }

// has reports whether node is in the group of a variable in use.
func (rel *relevance) has(node any) bool { return rel.used[rel.find(node)] }

// takesLong reports whether much code may run to initialize a variable, such as a regular
// expression, and only for variables that are not in use yet. For the first translation, which has
// what is near the start, that takes more code.
func (rel *relevance) takesLong(global *ssa.Global, later bool) bool {
	const much, veryMuch = 10, 100 // functions

	limit := veryMuch
	if later {
		limit = much
	}

	return !rel.has(global) && rel.code[rel.find(global)] > limit
}

// tracer finds the groups.
type tracer struct {
	c          *compiler
	rel        *relevance
	inits      []*ssa.Function
	visited    map[*ssa.Function]bool // whose code may run
	calls      []ssa.Instruction
	external   []ssa.Instruction // the calls that may run code of other packages
	references []reference
}

// reference is a use of a function as a value.
type reference struct {
	from ssa.Instruction
	fn   *ssa.Function
}

func hasCode(function *ssa.Function) bool { return len(function.Blocks) > 0 }

// visit adds the code of a function that may run.
func (t *tracer) visit(function *ssa.Function) {
	if t.visited[function] {
		return
	}

	t.visited[function] = true
	whole := !slices.Contains(t.inits, function) // a function runs as a whole

	for _, block := range function.Blocks {
		for _, instr := range block.Instrs {
			if isDebug(instr) {
				continue
			}

			if whole {
				t.rel.join(code{function}, instr)
			}

			t.connectOperands(instr, t.connectCall(instr))

			if boxed, ok := instr.(*ssa.MakeInterface); ok {
				t.referToMethods(boxed)
			}
		}

		t.connectCondition(block)
	}
}

// connectCall connects instr, if it is a call, to the code that it runs, and returns
// the callee.
func (t *tracer) connectCall(instr ssa.Instruction) *ssa.Function {
	call, ok := instr.(ssa.CallInstruction)
	if !ok {
		return nil
	}

	t.calls = append(t.calls, instr)

	callee, _ := t.c.pkg.callee(call.Common())
	_, builtin := call.Common().Value.(*ssa.Builtin)

	switch {
	case callee != nil && (isIsolated(callee) || isShim(callee) && isSyncMethod(call.Common())):
		// What it does with its arguments is no reason to connect
		// it to its other calls, or to calls of other packages.
	case callee != nil && hasCode(callee):
		t.rel.join(instr, code{callee})
		t.visit(callee)
	case !builtin:
		t.external = append(t.external, instr)
	}

	return callee
}

// isIsolated reports whether function is one of a replaced package or fmt that affects
// nothing but its arguments and result. It may run functions among its arguments.
func isIsolated(function *ssa.Function) bool {
	if inPackage(function, pathFmt) { // its variables only save it work
		return function.Signature.Recv() == nil && ast.IsExported(function.Name())
	}

	return isShim(function) && (!hasCode(function) ||
		slices.Contains([]string{"New", "OnceFunc", "Once_Do", readsClock, "Since", "Until"}, function.Name()))
}

func (t *tracer) connectOperands(instr ssa.Instruction, callee *ssa.Function) {
	call, isCall := instr.(ssa.CallInstruction)

	for _, operand := range instr.Operands(nil) {
		switch val := (*operand).(type) {
		case nil, *ssa.Const, *ssa.Builtin:
		case *ssa.Global:
			global := t.c.pkg.variable(val)
			t.rel.vars[global] = true
			t.rel.join(instr, global)
		case *ssa.Function:
			if !isCall || callee == nil || operand != &call.Common().Value { // which callee replaces
				t.refer(instr, t.c.pkg.function(val))
			}
		default:
			t.rel.join(instr, val)
		}
	}
}

func (t *tracer) refer(from ssa.Instruction, function *ssa.Function) {
	if hasCode(function) {
		t.references = append(t.references, reference{from, function})
	}
}

func (t *tracer) referToMethods(boxed *ssa.MakeInterface) {
	prog := t.c.pkg.ssa.Prog
	for method := range prog.MethodSets.MethodSet(boxed.X.Type()).Methods() {
		if function := prog.MethodValue(method); function != nil {
			t.refer(boxed, function)
		}
	}
}

// connectCondition connects code that runs only under a condition to it.
func (t *tracer) connectCondition(block *ssa.BasicBlock) {
	if len(block.Preds) != 1 {
		return
	}

	before := block.Preds[0].Instrs
	if cond, ok := before[len(before)-1].(*ssa.If); ok {
		for _, instr := range block.Instrs {
			t.rel.join(cond, instr)
		}
	}
}

// connectReferences reports whether it has connected anything. A reference matters
// once anything in its group makes a call, and a call to another package may run
// whatever that package was given before.
func (t *tracer) connectReferences() bool {
	calling := map[any]bool{}
	for _, call := range t.calls {
		calling[t.rel.find(call)] = true
	}

	changed, given := false, map[any]bool{}

	for _, ref := range t.references {
		if calling[t.rel.find(ref.from)] {
			changed = t.rel.join(ref.from, code{ref.fn}) || !t.visited[ref.fn] || changed
			t.visit(ref.fn)
			given[t.rel.find(ref.from)] = true
		}
	}

	if slices.ContainsFunc(t.external, func(call ssa.Instruction) bool { return given[t.rel.find(call)] }) {
		for _, call := range t.external {
			changed = t.rel.join(outside{}, call) || changed
		}
	}

	return changed
}

// setAt returns the names of the variables that a package initializer may set with the
// code around instr.
func (c *compiler) setAt(instr ssa.Instruction) []string {
	if instr == nil || c.inits[instr.Parent()] == nil {
		return nil
	}

	return c.inits[instr.Parent()].varsWith(instr)
}

// settings returns the same for where the initializers wait for a call, by pc.
func (c *compiler) settings() map[string][]string {
	settings := map[string][]string{}

	for _, place := range c.points {
		if place.alone && place.kind == resume && c.inits[place.block.Parent()] != nil {
			settings[place.pc] = c.setAt(place.instr)
		}
	}

	return settings
}

// skips reports whether the code is in a package initializer itself, at a value or
// instruction, node, that is not relevant.
func (c *compiler) skips(cur *run, node any) bool {
	rel := c.inits[cur.top().fn]

	return rel != nil && !rel.has(node)
}

// showVars returns a function that shows the package variables, except those of
// the standard library, in a memory that TLC reported.
func (c *compiler) showVars() func(mem Memory) map[string]string {
	type variable struct {
		name string
		addr int
		typ  types.Type
	}

	var vars []variable

	addr := 1

	for _, global := range c.uses.globals {
		typ := elem(global.Type())

		path := global.Pkg.Pkg.Path()
		if global.Pkg == c.pkg.ssa || c.pkg.followed[path] != nil && !c.pkg.graph.standard(path) {
			vars = append(vars, variable{c.pkg.qualified(global.Pkg, global.Name()), addr, typ})
		}

		addr += size(typ)
	}

	return func(mem Memory) map[string]string {
		out := make(map[string]string, len(vars))

		for _, shown := range vars {
			if text := c.uses.format(mem, mem.at(shown.addr, size(shown.typ)), shown.typ, shownDepth); text != "" {
				out[shown.name] = text
			}
		}

		return out
	}
}

// addresses defines the address of each package variable.
func (c *compiler) addresses() string {
	var out strings.Builder

	addr := 1
	for _, global := range c.uses.globals {
		fmt.Fprintf(&out, "%s == %d\n", c.name(global), addr)
		addr += size(elem(global.Type()))
	}

	out.WriteString(c.uses.clock.definitions(addr))

	if c.uses.shared {
		if c.uses.clock.used {
			addr++
		}

		fmt.Fprintf(&out, "SharedBytes == %d\n%s", addr, sharedOperators)
	}

	return out.String() + "KnownKinds == " + c.globalKinds() + "\n"
}

// globalKinds returns the kinds of the cells of the package variables, or none if
// ages are not used.
func (c *compiler) globalKinds() string {
	kinds := []int{0}

	if c.uses.clock.ages() {
		for _, global := range c.uses.globals {
			kinds = append(kinds, c.uses.clock.cellKinds(elem(global.Type()))...)
		}
	}

	var cells []string

	for addr, kind := range kinds {
		if kind != 0 {
			cells = append(cells, fmt.Sprintf("%d :> %d", addr, kind))
		}
	}

	if len(cells) == 0 {
		return emptyTuple
	}

	return strings.Join(cells, " @@ ")
}
