package translate

import (
	"fmt"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// initialMemory translates package initialization to an expression for the
// memory that the model starts with.
//
// Real packages initialize much that a model never uses, often with code that
// is not supported, such as a call to regexp.MustCompile. That code is skipped,
// but only if nothing connects it to the variables in use; see relevance.
func (c *compiler) initialMemory() string {
	init := c.pkg.ssa.Func("init")
	rel := c.newRelevance(init)
	for _, m := range c.pkg.ssa.Members {
		if g, ok := m.(*ssa.Global); ok && rel.has(g) && !slices.Contains(c.globals, g) {
			c.globals = append(c.globals, g)
		}
	}
	slices.SortFunc(c.globals, func(a, b *ssa.Global) int { return int(a.Pos() - b.Pos()) })

	var cells []string
	for _, g := range c.globals {
		cells = append(cells, zeros(elem(g.Type()))...)
	}
	r := newRun(initializing, "<<>>", tuple(cells))
	r.relevant = rel
	return c.enter(r, init, "", nil)
}

// relevance divides the code of the package initializer, and all that it uses,
// into groups that cannot affect each other. Two things are in one group if
// one uses the other in any way, so a group that has none of the variables in
// use cannot change them, not even through pointers, closures or callbacks.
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

func (c *compiler) newRelevance(init *ssa.Function) *relevance {
	rel := &relevance{parent: map[any]any{}, used: c.globals}
	pkg := c.pkg.ssa
	var calls, external []ssa.Instruction
	type reference struct {
		from ssa.Instruction
		fn   *ssa.Function
	}
	var references []reference

	visited := map[*ssa.Function]bool{init: true}
	queue := []*ssa.Function{init}
	ours := func(fn *ssa.Function) bool { return len(fn.Blocks) > 0 }
	visit := func(fn *ssa.Function) {
		if ours(fn) && !visited[fn] {
			visited[fn] = true
			queue = append(queue, fn)
		}
	}
	for len(queue) > 0 {
		fn := queue[0]
		queue = queue[1:]
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				if _, ok := instr.(*ssa.DebugRef); ok {
					continue
				}
				if fn != init { // a function runs as a whole
					rel.join(code{fn}, instr)
				}
				var callee *ssa.Function
				if call, ok := instr.(ssa.CallInstruction); ok {
					calls = append(calls, instr)
					callee = call.Common().StaticCallee()
					if callee != nil && ours(callee) {
						rel.join(instr, code{callee})
						visit(callee)
					} else if _, builtin := call.Common().Value.(*ssa.Builtin); !builtin {
						external = append(external, instr)
					}
				}
				for _, op := range instr.Operands(nil) {
					switch v := (*op).(type) {
					case nil, *ssa.Const, *ssa.Builtin:
					case *ssa.Function:
						if v != callee && ours(v) {
							references = append(references, reference{instr, v})
							visit(v)
						}
					default:
						rel.join(instr, v)
					}
				}
				if m, ok := instr.(*ssa.MakeInterface); ok {
					methods := pkg.Prog.MethodSets.MethodSet(m.X.Type())
					for i := range methods.Len() {
						if v := pkg.Prog.MethodValue(methods.At(i)); v != nil && ours(v) {
							references = append(references, reference{instr, v})
							visit(v)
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
				changed = rel.join(ref.from, code{ref.fn}) || changed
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

// skips reports whether r is in the package initializer itself, at a value or
// instruction that is not relevant.
func (r *run) skips(n any) bool {
	return r.relevant != nil && len(r.frames) == 1 && !r.relevant.has(n)
}

// try runs f and returns the UnsupportedError it fails with, if any.
func try(f func()) (err *UnsupportedError) {
	defer func() {
		switch r := recover().(type) {
		case nil:
		case *UnsupportedError:
			err = r
		default:
			panic(r)
		}
	}()
	f()
	return nil
}

// showVars returns a function that shows the package variables in a memory
// that TLC reported.
func (c *compiler) showVars() func(mem []any) map[string]string {
	type variable struct {
		name string
		addr int
		typ  types.Type
	}
	var vars []variable
	addr := 1
	for _, g := range c.globals {
		t := elem(g.Type())
		vars = append(vars, variable{g.Name(), addr, t})
		addr += size(t)
	}
	return func(mem []any) map[string]string {
		out := map[string]string{}
		for _, v := range vars {
			if s := format(mem, v.addr, v.typ, 2); s != "" {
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
	for _, g := range c.globals {
		out += fmt.Sprintf("%s == %d\n", c.name(g), addr)
		addr += size(elem(g.Type()))
	}
	return out
}
