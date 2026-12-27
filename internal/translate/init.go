package translate

import (
	"fmt"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// initFrames returns the frames that initialize the packages, the last one to
// run first. Goroutine 1 runs them before the model, like any other code.
//
// Real packages initialize much that a model never uses, often with code that
// is not supported, such as a call to regexp.MustCompile. That code is skipped,
// but only if nothing connects it to the variables in use; see relevance.
func (c *compiler) initFrames() []string {
	pkgs := []*ssa.Package{c.pkg.ssa}
	if len(c.pkg.followed) > 0 {
		order := c.pkg.imports().initOrder()
		slices.Reverse(order)
		for _, path := range order {
			if pkg := c.pkg.followed[path]; pkg != nil {
				pkgs = append(pkgs, pkg)
			}
		}
	}
	for _, path := range shimmed {
		if shim := c.pkg.shims[path]; shim != nil {
			pkgs = append(pkgs, shim)
		}
	}
	var frames []string
	var inits []*ssa.Function
	for _, pkg := range pkgs {
		inits = append(inits, pkg.Func("init"))
	}
	rel := c.newRelevance(inits)
	for _, init := range inits {
		c.inits[init] = rel
	}
	for i, pkg := range pkgs {
		init := inits[i]
		for _, m := range pkg.Members {
			if g, ok := m.(*ssa.Global); ok && rel.has(g) {
				c.global(g, g.Pos())
			}
		}
		needed := false
		for _, b := range init.Blocks {
			needed = needed || slices.ContainsFunc(b.Instrs, func(in ssa.Instruction) bool { return rel.has(in) })
		}
		if needed {
			f := newRun(stepping, "", "").push(init)
			frames = append(frames, c.record(c.point(pointKey{kind: local, block: init.Blocks[0]}), f, ""))
		}
	}
	return frames
}

// zeroMemory returns the memory before initialization.
func (c *compiler) zeroMemory() string {
	var cells []string
	for _, g := range c.uses.globals {
		cells = append(cells, zeros(elem(g.Type()))...)
	}
	if c.uses.clock.used {
		cells = append(cells, "NewClock")
	}
	return tuple(cells)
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
	used   []*ssa.Global
}

// code marks the body of a function, as opposed to a reference to it: having a
// function does nothing until something calls it.
type code struct{ fn *ssa.Function }

// outside marks other packages, which can keep a callback and call it later.
type outside struct{}

// isolated are the functions of replaced packages that affect nothing but their
// arguments and result, and may run functions among their arguments.
var isolated = []string{"New", "OnceFunc", "Once_Do", "Now", "Since", "Until"}

func (c *compiler) newRelevance(inits []*ssa.Function) *relevance {
	prog := c.pkg.ssa.Prog
	rel := &relevance{parent: map[any]any{}, used: slices.Clone(c.uses.globals)}
	var calls, external []ssa.Instruction
	type reference struct {
		from ssa.Instruction
		fn   *ssa.Function
	}
	var references []reference

	ours := func(fn *ssa.Function) bool { return len(fn.Blocks) > 0 }
	visited := map[*ssa.Function]bool{}
	var visit func(fn *ssa.Function) // adds the code of a function that may run
	visit = func(fn *ssa.Function) {
		if visited[fn] {
			return
		}
		visited[fn] = true
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				if _, ok := instr.(*ssa.DebugRef); ok {
					continue
				}
				if !slices.Contains(inits, fn) { // a function runs as a whole
					rel.join(code{fn}, instr)
				}
				var callee *ssa.Function
				if call, ok := instr.(ssa.CallInstruction); ok {
					calls = append(calls, instr)
					callee, _ = c.pkg.callee(call.Common())
					if callee != nil && isShim(callee) && (len(callee.Blocks) == 0 || slices.Contains(isolated, callee.Name()) || isSyncMethod(call.Common())) {
						// What it does with its arguments is no reason to connect
						// it to its other calls, or to calls of other packages.
					} else if callee != nil && ours(callee) {
						rel.join(instr, code{callee})
						visit(callee)
					} else if _, builtin := call.Common().Value.(*ssa.Builtin); !builtin {
						external = append(external, instr)
					}
				}
				for _, op := range instr.Operands(nil) {
					switch v := (*op).(type) {
					case nil, *ssa.Const, *ssa.Builtin:
					case *ssa.Global:
						rel.join(instr, c.pkg.variable(v))
					case *ssa.Function:
						if v = c.pkg.function(v); v != callee && ours(v) {
							references = append(references, reference{instr, v})
						}
					default:
						rel.join(instr, v)
					}
				}
				if m, ok := instr.(*ssa.MakeInterface); ok {
					methods := prog.MethodSets.MethodSet(m.X.Type())
					for i := range methods.Len() {
						if v := prog.MethodValue(methods.At(i)); v != nil && ours(v) {
							references = append(references, reference{instr, v})
						}
					}
				}
			}
			// Code that runs only under a condition depends on it.
			if len(b.Preds) == 1 {
				from := b.Preds[0].Instrs
				if cond, ok := from[len(from)-1].(*ssa.If); ok {
					for _, instr := range b.Instrs {
						rel.join(cond, instr)
					}
				}
			}
		}
	}

	for _, init := range inits {
		visit(init)
	}

	// A reference matters once anything in its group makes a call, and a call
	// to another package may run whatever that package was given before.
	for changed := true; changed; {
		changed = false
		calling := map[any]bool{}
		for _, call := range calls {
			calling[rel.find(call)] = true
		}
		given := map[any]bool{}
		for _, ref := range references {
			if calling[rel.find(ref.from)] {
				changed = rel.join(ref.from, code{ref.fn}) || !visited[ref.fn] || changed
				visit(ref.fn)
				given[rel.find(ref.from)] = true
			}
		}
		callback := false
		for _, call := range external {
			callback = callback || given[rel.find(call)]
		}
		if callback {
			for _, call := range external {
				changed = rel.join(outside{}, call) || changed
			}
		}
	}
	return rel
}

func (rel *relevance) find(n any) any {
	for {
		p, ok := rel.parent[n]
		if !ok {
			return n
		}
		n = p
	}
}

// join puts a and b in one group and reports whether they were in two.
func (rel *relevance) join(a, b any) bool {
	a, b = rel.find(a), rel.find(b)
	if a != b {
		rel.parent[a] = b
	}
	return a != b
}

// has reports whether n is in the group of a variable in use.
func (rel *relevance) has(n any) bool {
	n = rel.find(n)
	return slices.ContainsFunc(rel.used, func(g *ssa.Global) bool { return rel.find(g) == n })
}

// skips reports whether r is in a package initializer itself, at a value or
// instruction that is not relevant.
func (c *compiler) skips(r *run, n any) bool {
	rel := c.inits[r.top().fn]
	return rel != nil && !rel.has(n)
}

// showVars returns a function that shows the package variables, except those of
// the standard library, in a memory that TLC reported.
func (c *compiler) showVars() func(mem []any) map[string]string {
	type variable struct {
		name string
		addr int
		typ  types.Type
	}
	var vars []variable
	addr := 1
	for _, g := range c.uses.globals {
		t := elem(g.Type())
		path := g.Pkg.Pkg.Path()
		if g.Pkg == c.pkg.ssa || c.pkg.followed[path] != nil && !c.pkg.graph.standard(path) {
			vars = append(vars, variable{c.pkg.qualified(g.Pkg, g.Name()), addr, t})
		}
		addr += size(t)
	}
	return func(mem []any) map[string]string {
		out := map[string]string{}
		for _, v := range vars {
			if s := c.uses.format(mem, mem[v.addr-1:], v.typ, 2); s != "" {
				out[v.name] = s
			}
		}
		return out
	}
}

// addresses defines the address of each package variable.
func (c *compiler) addresses() string {
	var out string
	addr := 1
	for _, g := range c.uses.globals {
		out += fmt.Sprintf("%s == %d\n", c.name(g), addr)
		addr += size(elem(g.Type()))
	}
	return out + c.uses.clock.definitions(addr) + "KnownKinds == " + c.globalKinds() + "\n"
}

// globalKinds returns the kinds of the cells of the package variables, or none if
// ages are not used.
func (c *compiler) globalKinds() string {
	kinds := []int{0}
	if c.uses.clock.ages() {
		for _, g := range c.uses.globals {
			kinds = append(kinds, c.uses.clock.cellKinds(elem(g.Type()))...)
		}
	}
	var cells []string
	for addr, k := range kinds {
		if k != 0 {
			cells = append(cells, fmt.Sprintf("%d :> %d", addr, k))
		}
	}
	if len(cells) == 0 {
		return "<<>>"
	}
	return strings.Join(cells, " @@ ")
}
