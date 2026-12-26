package translate

import (
	"fmt"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// When a function panics, its goroutine runs the pending deferred calls of
// each function on the stack, the last one first. A frame that does so is at an
// unwind point and holds the panic: where it happened and its value. A deferred
// function that calls recover empties it. Then the other deferred calls run,
// and the function returns.
//
// runtime.Goexit does the same with a value of nil, but recover does not stop it.
// A panic in between replaces it, but only until that is recovered.
//
// If no pending call can recover, the program ends whatever they do. Then the
// panic is reported right where it happens, and so it always is for models that
// do not use recover.

const noFrames = "<<>>"

const recoverOperators = `
\* A panic is its pc, its value and the pc of the Goexit that goes on after it, if any.
Exiting(panic) == panic[2][1] = 0
Panicking(f) == "panic" \in DOMAIN f /\ f.panic # <<>>
CanRecover(stack) ==
  \E i \in DOMAIN stack :
    "defers" \in DOMAIN stack[i] /\ \E k \in DOMAIN stack[i].defers : stack[i].defers[k][1] \in Recovering
RECURSIVE Unwound(_, _)
Replacing(f, panic) == IF Panicking(f) THEN [panic EXCEPT ![3] = f.panic[3]] ELSE panic
\* The stack after a panic, down to the first frame with a deferred call. The frame
\* of a goroutine that WaitGroup.Go started counts as one, if the program goes on.
Unwound(stack, panic) ==
  IF ~Exiting(panic) /\ ~CanRecover(stack) THEN <<[pc |-> panic[1], val |-> panic[2]]>>
  ELSE IF Len(stack) = 0 \/ (Exiting(panic) /\ "wg" \in DOMAIN Last(stack)) THEN stack
  ELSE LET f == Last(stack)
           p == IF Exiting(panic) THEN panic ELSE Replacing(f, panic)
       IN IF "defers" \in DOMAIN f /\ Len(f.defers) > 0 THEN Append(Front(stack), Unwinding(f, p))
          ELSE Unwound(Front(stack), p)
AfterPanic(p) == IF p = <<>> \/ p[3] = "" THEN <<>> ELSE <<p[3], <<0, 0>>, p[3]>>
\* The frame whose deferred call is the function on top of stack.
RECURSIVE Deferrer(_)
Deferrer(stack) ==
  IF Len(stack) > 0 /\ Last(stack).pc \in Wrappers THEN Deferrer(Front(stack)) ELSE Len(stack)
Recovered(stack) ==
  LET i == Deferrer(stack) IN
  IF i > 0 /\ Panicking(stack[i]) THEN stack[i].panic[2] ELSE <<0, 0>>
AfterRecover(stack) ==
  LET i == Deferrer(stack) IN
  IF i > 0 /\ Panicking(stack[i]) THEN [stack EXCEPT ![i].panic = AfterPanic(@)] ELSE stack
`

// recoverRules returns the operators for recover, once all points are known.
func (c *compiler) recoverRules() string {
	if !c.recovers {
		return ""
	}
	var cases, wrappers, sites []string
	for _, p := range c.points {
		if p.kind == resume && isWrapper(p.block.Parent()) {
			wrappers = append(wrappers, fmt.Sprintf("%q", p.pc))
		}
		if p.kind == resume && len(deferSites(p.block.Parent())) > 0 {
			to := c.unwindPoint(p.block.Parent())
			f := &frame{env: map[ssa.Value]string{}, defers: "f.defers", panic: "panic"}
			for _, v := range c.liveAt(to) {
				f.env[v] = "f." + c.name(v)
			}
			cases = append(cases, fmt.Sprintf("IF f.pc = %q THEN %s", p.pc, c.record(to, f, "0")))
		}
	}
	for site, n := range c.sites {
		if c.mayRecover(site) {
			sites = append(sites, fmt.Sprint(n))
		}
	}
	slices.Sort(cases)
	slices.Sort(wrappers)
	slices.Sort(sites)
	return fmt.Sprintf("\nRecovering == {%s}\nWrappers == {%s}\nUnwinding(f, panic) ==\n  %s\n",
		strings.Join(sites, ", "), strings.Join(wrappers, ", "),
		strings.Join(append(cases, "[f EXCEPT !.panic = panic]"), "\n  ELSE ")) + recoverOperators
}

func (c *compiler) unwindPoint(fn *ssa.Function) *point {
	return c.point(pointKey{kind: unwind, block: fn.Recover})
}

// unwinds reports whether a frame that is at p holds a panic. A function has no
// deferred calls to run in its Recover block, except for a panic.
func (p *point) unwinds() bool {
	return p.kind == unwind || p.kind == deferred && p.block == p.block.Parent().Recover
}

// unwind makes the last pending call of a frame that is unwinding. After the
// last one, the function returns if it has recovered.
func (c *compiler) unwind(r *run) string {
	f := r.top()
	b := f.fn.Recover
	rest := r.clone()
	rest.top().defers, rest.top().panic = noDefers, ""
	stack := r.base + " \\o <<f>>"
	return fmt.Sprintf("IF Panicking(f) /\\ (Len(f.defers) = 0 \\/ (~Exiting(f.panic) /\\ ~CanRecover(%s)))\nTHEN %s\nELSE IF Len(f.defers) = 0\nTHEN %s\nELSE ",
		stack, r.state(fmt.Sprintf("Unwound(%s, f.panic)", stack)), indent(c.walk(rest, b, 0))) +
		c.runLast(r, b, 0)
}

// exit returns the state after a call of runtime.Goexit at instruction i of b.
func (c *compiler) exit(r *run, b *ssa.BasicBlock, i int) string {
	c.onlyInSteps(r, c.pos(b.Instrs[i]))
	if !c.exits {
		c.uses.exits = true // from the next translation on
		return r.state(noFrames)
	}
	for _, f := range r.frames[:len(r.frames)-1] {
		if !isShim(f.fn) { // the caller, rather than the replacement of Goexit
			b, i = f.block, f.index
		}
	}
	p := c.point(pointKey{kind: exit, block: b, index: i})
	return c.throw(r, p, nilInterface)
}

// throw returns the state after a panic at p with a value, or nil for Goexit.
func (c *compiler) throw(r *run, p *point, value string) string {
	next := ""
	if p.kind == exit {
		next = p.pc
	}
	panics := fmt.Sprintf("<<%q, %s, %q>>", p.pc, value, next)
	stack := r.base
	for i := len(r.frames) - 1; i >= 0; i-- { // from the last one with pending calls
		if f := *r.frames[i]; f.defers != "" && f.defers != noDefers {
			if f.panic != "" && p.kind != exit {
				panics = fmt.Sprintf("Replacing([panic |-> %s], %s)", f.panic, panics)
			}
			f.panic = panics
			stack += " \\o " + tuple(append(c.waiting(r.frames[:i]), c.record(c.unwindPoint(f.fn), &f, "0")))
			break
		}
	}
	return r.state(fmt.Sprintf("Unwound(%s, %s)", stack, panics))
}

// recovered translates a call of recover, which only does something directly in
// a deferred function that runs because of a panic.
func (c *compiler) recovered(r *run, in *ssa.Call) string {
	if r.mode != stepping || !c.recovers {
		return c.bind(r, r.top(), in, nilInterface)
	}
	f := r.top()
	for i := len(r.frames) - 2; i >= 0; i-- {
		by := r.frames[i]
		if isWrapper(by.fn) {
			continue
		}
		if by.panic == "" {
			return c.bind(r, f, in, nilInterface)
		}
		text := c.bind(r, f, in, fmt.Sprintf("IF %s = <<>> THEN %s ELSE %s[2]", by.panic, nilInterface, by.panic))
		by.panic = fmt.Sprintf("AfterPanic(%s)", by.panic)
		return text
	}
	if r.base == "<<>>" {
		return c.bind(r, f, in, nilInterface)
	}
	text := c.bind(r, f, in, fmt.Sprintf("Recovered(%s)", r.base))
	after, name := r.let("below", fmt.Sprintf("AfterRecover(%s)", r.base))
	r.base = name
	return text + after
}

// runtimePanic returns the value of a panic that is not from the program's own
// code. The message has no details that depend on values, such as an index.
func (c *compiler) runtimePanic(why string) string {
	switch {
	case strings.HasPrefix(why, "sync"): // by package sync or sync/atomic
		n := c.uses.typeNumber(types.Typ[types.String])
		c.uses.boxed[n] = true
		return fmt.Sprintf("<<%d, %s>>", n, quote(why))
	case why == "nil pointer dereference":
		why = "runtime error: invalid memory address or " + why
	case slices.Contains([]string{"send on closed channel", "close of closed channel", "close of nil channel",
		"assignment to entry in nil map", "makechan: size out of range"}, why), strings.HasPrefix(why, "interface conversion"),
		strings.HasPrefix(why, "panic called"):
	default:
		why = "runtime error: " + why
	}
	n := c.uses.typeNumber(c.pkg.shims["errors"].Type("runtimeError").Type())
	c.uses.boxed[n] = true
	return fmt.Sprintf("<<%d, <<%s>>>>", n, quote(why))
}

func isRecover(call *ssa.CallCommon) bool {
	b, ok := call.Value.(*ssa.Builtin)
	return ok && b.Name() == "recover"
}

// mayRecover reports whether the deferred call can stop a panic.
func (c *compiler) mayRecover(site *ssa.Defer) bool {
	if op, _ := sharedCall(&site.Call); op != None {
		return false
	}
	if c.exits { // it might call Goexit, which stops a panic too
		return true
	}
	if fn, _ := c.pkg.callee(&site.Call); fn != nil {
		return callsRecover(fn)
	}
	return slices.ContainsFunc(c.targets(&site.Call), func(t target) bool { return callsRecover(t.fn) })
}

// mayExit reports whether call can end up in runtime.Goexit. This has to be known
// before the call is translated: after a panic, that only happens if the program
// may go on. It skips the functions in seen.
func (c *compiler) mayExit(call *ssa.CallCommon, seen map[*ssa.Function]bool) bool {
	var fns []*ssa.Function
	if fn, _ := c.pkg.callee(call); fn != nil {
		fns = append(fns, fn)
	} else if _, ok := call.Value.(*ssa.Builtin); !ok {
		for _, t := range c.targets(call) {
			fns = append(fns, t.fn)
		}
	}
	for _, fn := range fns {
		if seen[fn] {
			continue
		}
		seen[fn] = true
		if isShim(fn) && fn.Name() == "exit" {
			return true
		}
		if obj := fn.Object(); len(fn.Blocks) == 0 && obj != nil && obj.Pkg() != nil && !c.pkg.imports().standard(obj.Pkg().Path()) {
			c.require(obj.Pkg().Path())
		}
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				if _, ok := instr.(*ssa.Go); ok {
					continue
				}
				if in, ok := instr.(ssa.CallInstruction); ok && c.mayExit(in.Common(), seen) {
					return true
				}
			}
		}
	}
	return false
}

// callsRecover reports whether fn, or the method that it stands for, does.
func callsRecover(fn *ssa.Function) bool {
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			call, ok := instr.(*ssa.Call)
			if !ok {
				continue
			}
			if isRecover(&call.Call) {
				return true
			}
			if isWrapper(fn) {
				if to := call.Call.StaticCallee(); to == nil || callsRecover(to) {
					return true
				}
			}
		}
	}
	return false
}

// isWrapper reports whether fn only calls the method that it stands for. Such
// functions do not count as callers.
func isWrapper(fn *ssa.Function) bool {
	return slices.ContainsFunc([]string{"wrapper for", "bound method wrapper for", "thunk for"},
		func(prefix string) bool { return strings.HasPrefix(fn.Synthetic, prefix) })
}

// variant returns the function to run for fn: in models that use recover, some
// functions of replaced packages have to do more if a call in them panics.
func (c *compiler) variant(fn *ssa.Function) *ssa.Function {
	if c.recovers && isShim(fn) && fn.Pkg != nil {
		if v := fn.Pkg.Func(fn.Name() + "OrPanic"); v != nil {
			return v
		}
	}
	return fn
}
