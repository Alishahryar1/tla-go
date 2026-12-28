package translate

import (
	"fmt"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/Alishahryar1/tla-go/internal/tlc"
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

// noFrames is the stack of a goroutine that is about to start.
const noFrames = emptyTuple

// nextGoroutine is the number of a goroutine that is about to start.
const nextGoroutine = "(Len(stacks) + 1)"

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

	var (
		cases           []numbered
		wrappers, sites []string
	)

	for _, point := range c.allPoints() {
		if point.kind != resume {
			continue
		}

		function := point.block.Parent()
		if isWrapper(function) {
			wrappers = append(wrappers, strconv.Quote(point.pc))
		}

		if len(deferSites(function)) > 0 {
			cases = append(cases, numbered{point, c.unwinding(function)})
		}
	}

	for site, number := range c.sites {
		if c.mayRecover(site) {
			sites = append(sites, strconv.Itoa(number))
		}
	}

	slices.Sort(wrappers)
	slices.Sort(sites)

	return fmt.Sprintf("\nRecovering == {%s}\nWrappers == {%s}\nUnwinding(f, panic) ==\n  %s\n",
		strings.Join(sites, ", "), strings.Join(wrappers, ", "),
		search("f.pc", cases, "[f EXCEPT !.panic = panic]")) + recoverOperators
}

// unwinding returns what a frame f of function turns into after a panic.
func (c *compiler) unwinding(function *ssa.Function) string {
	target := c.unwindPoint(function)

	entered := newFrame(function)
	entered.defers, entered.panic = frameDefers, "panic"

	for _, val := range c.liveAt(target) {
		entered.env[val] = "f." + c.name(val)
	}

	return c.record(target, entered, "0")
}

func (c *compiler) unwindPoint(function *ssa.Function) *point {
	return c.point(startOf(function.Recover).key(unwind))
}

// unwinds reports whether a frame that is at p holds a panic. A function has no
// deferred calls to run in its Recover block, except for a panic.
func (p *point) unwinds() bool {
	return p.kind == unwind || p.kind == deferred && p.block == p.block.Parent().Recover
}

// unwind makes the last pending call of a frame that is unwinding. After the
// last one, the function returns if it has recovered.
func (c *compiler) unwind(cur *run) string {
	start := startOf(cur.top().fn.Recover)
	rest := cur.clone()
	rest.top().defers, rest.top().panic = noDefers, ""
	stack := cur.base + " \\o <<f>>"

	return fmt.Sprintf("IF Panicking(f) /\\ (Len(f.defers) = 0 \\/ (~Exiting(f.panic) /\\ ~CanRecover(%s)))\nTHEN %s\n",
		stack, cur.state(fmt.Sprintf("Unwound(%s, f.panic)", stack))) +
		fmt.Sprintf("ELSE IF Len(f.defers) = 0\nTHEN %s\nELSE ", indent(c.walk(rest, start))) + c.runLast(cur, start)
}

// goexitCall is the function that Goexit calls in its replacement.
const goexitCall = "exit"

// exit returns the state after a call of runtime.Goexit at a spot.
func (c *compiler) exit(cur *run, here spot) string {
	c.onlyInSteps(cur, c.pos(here.instr))

	if !c.exits {
		c.uses.exits = true // from the next translation on

		return cur.state(noFrames)
	}

	return c.throw(cur, c.point(c.callerOf(cur, here).key(exit)), nilInterface)
}

// fail returns the state after the program ends with a status other than 0 at a spot. Nothing
// stops that.
func (c *compiler) fail(cur *run, here spot, status string) string {
	c.onlyInSteps(cur, c.pos(here.instr))

	key := c.callerOf(cur, here).key(crash)
	key.why = "exit status "

	place := c.point(key)
	place.Fails = true
	place.val = func(mem Memory, val tlc.Value) string { return c.uses.formatValue(mem, val, types.Typ[types.Int], 0) }

	return cur.state(fmt.Sprintf("<<[pc |-> %q, val |-> %s]>>", place.pc, status))
}

// callerOf returns the call that led from the code of the program to a spot in a replacement.
func (c *compiler) callerOf(cur *run, here spot) spot {
	for _, frame := range cur.frames[:len(cur.frames)-1] {
		if !isShim(frame.fn) {
			here = frame.at
		}
	}

	return here
}

// throw returns the state after a panic at place with a value, or nil for Goexit.
func (c *compiler) throw(cur *run, place *point, value string) string {
	var next string
	if place.kind == exit {
		next = place.pc
	}

	panics, stack := fmt.Sprintf("<<%q, %s, %q>>", place.pc, value, next), cur.base

	for index, entered := range slices.Backward(cur.frames) {
		if entered.defers == "" || entered.defers == noDefers {
			continue
		}

		// This is the last one with pending calls.
		stopped := *entered
		if stopped.panic != "" && place.kind != exit {
			panics = fmt.Sprintf("Replacing([panic |-> %s], %s)", stopped.panic, panics)
		}

		stopped.panic = panics
		frames := append(c.waiting(cur.frames[:index]), c.record(c.unwindPoint(stopped.fn), &stopped, "0"))
		stack = cur.base + " \\o " + tuple(frames)

		break
	}

	return cur.state(fmt.Sprintf("Unwound(%s, %s)", stack, panics))
}

// recovered translates a call of recover, which only does something directly in
// a deferred function that runs because of a panic.
func (c *compiler) recovered(cur *run, call *ssa.Call) string {
	if cur.mode != stepping || !c.recovers {
		return c.bind(cur, call, nilInterface)
	}

	for _, caller := range slices.Backward(cur.frames[:len(cur.frames)-1]) {
		if isWrapper(caller.fn) {
			continue
		}

		if caller.panic == "" {
			return c.bind(cur, call, nilInterface)
		}

		text := c.bind(cur, call, fmt.Sprintf("IF %s = <<>> THEN %s ELSE %s[2]", caller.panic, nilInterface, caller.panic))
		caller.panic = fmt.Sprintf("AfterPanic(%s)", caller.panic)

		return text
	}

	if cur.base == noFrames {
		return c.bind(cur, call, nilInterface)
	}

	text := c.bind(cur, call, fmt.Sprintf("Recovered(%s)", cur.base))
	after, name := cur.let("below", fmt.Sprintf("AfterRecover(%s)", cur.base))
	cur.base = name

	return text + after
}

// runtimePanic returns the value of a panic that is not from the program's own
// code. The message has no details that depend on values, such as an index.
func (c *compiler) runtimePanic(why string) string {
	if strings.HasPrefix(why, "sync") { // by package sync or sync/atomic
		return fmt.Sprintf("<<%d, %s>>", c.uses.box(types.Typ[types.String]), quote(why))
	}

	number := c.uses.box(c.pkg.shims[pathErrors].Type("runtimeError").Type())

	return fmt.Sprintf("<<%d, <<%s>>>>", number, quote(runtimeMessage(why)))
}

// box notes that a value of type typ is put in an interface, and returns the number
// of typ.
func (u *usage) box(typ types.Type) int {
	number := u.typeNumber(typ)
	u.boxed[number] = true

	return number
}

// runtimeMessage returns the message of the error for a panic of the runtime.
func runtimeMessage(why string) string {
	if why == nilPointer {
		return "runtime error: invalid memory address or " + why
	}

	for _, start := range [...]string{
		"send on closed channel", "close of closed channel", "close of nil channel", "assignment to entry in nil map",
		"makechan: size out of range", "interface conversion", "panic called",
	} {
		if strings.HasPrefix(why, start) {
			return why
		}
	}

	return "runtime error: " + why
}

func isRecover(call *ssa.CallCommon) bool {
	builtin, ok := call.Value.(*ssa.Builtin)

	return ok && builtin.Name() == "recover"
}

// mayRecover reports whether the deferred call can stop a panic.
func (c *compiler) mayRecover(site *ssa.Defer) bool {
	if op, _ := sharedCall(&site.Call); op != None {
		return false
	}

	if c.exits { // it might call Goexit, which stops a panic too
		return true
	}

	if function, _ := c.pkg.callee(&site.Call); function != nil {
		return callsRecover(function)
	}

	return slices.ContainsFunc(c.targets(&site.Call), func(t target) bool { return callsRecover(t.fn) })
}

// mayExit reports whether call can end up in runtime.Goexit. This has to be known
// before the call is translated: after a panic, that only happens if the program
// may go on. It skips the functions in seen.
func (c *compiler) mayExit(call *ssa.CallCommon, seen map[*ssa.Function]bool) bool {
	if function, _ := c.pkg.callee(call); function != nil {
		return c.exitsIn(function, seen)
	}

	if _, ok := call.Value.(*ssa.Builtin); ok {
		return false
	}

	return slices.ContainsFunc(c.targets(call), func(t target) bool { return c.exitsIn(t.fn, seen) })
}

// exitsIn does the same for a function that is called.
func (c *compiler) exitsIn(function *ssa.Function, seen map[*ssa.Function]bool) bool {
	if seen[function] {
		return false
	}

	seen[function] = true
	if isShim(function) && function.Name() == goexitCall {
		return true
	}

	c.requireCode(function)

	for _, block := range function.Blocks {
		for _, instr := range block.Instrs {
			if _, ok := instr.(*ssa.Go); ok {
				continue
			}

			if call, ok := instr.(ssa.CallInstruction); ok && c.mayExit(call.Common(), seen) {
				return true
			}
		}
	}

	return false
}

// requireCode loads the code of function if it has not been, unless it is in the
// standard library.
func (c *compiler) requireCode(function *ssa.Function) {
	obj := function.Object()
	if len(function.Blocks) > 0 || obj == nil || obj.Pkg() == nil {
		return
	}

	if path := obj.Pkg().Path(); !c.pkg.imports().standard(path) {
		c.require(path)
	}
}

// callsRecover reports whether function, or the method that it stands for, does.
func callsRecover(function *ssa.Function) bool {
	wrapper := isWrapper(function)

	for _, block := range function.Blocks {
		for _, instr := range block.Instrs {
			call, ok := instr.(*ssa.Call)
			if !ok {
				continue
			}

			if isRecover(&call.Call) {
				return true
			}

			if method := call.Call.StaticCallee(); wrapper && (method == nil || callsRecover(method)) {
				return true
			}
		}
	}

	return false
}

// isWrapper reports whether function only calls the method that it stands for. Such
// functions do not count as callers.
func isWrapper(function *ssa.Function) bool {
	return slices.ContainsFunc([]string{"wrapper for", "bound method wrapper for", "thunk for"},
		func(prefix string) bool { return strings.HasPrefix(function.Synthetic, prefix) })
}

// variant returns what to run for function: in models that use recover, some
// functions of replaced packages have to do more if a call in them panics.
func (c *compiler) variant(function *ssa.Function) *ssa.Function {
	if c.recovers && isShim(function) && function.Pkg != nil {
		if other := function.Pkg.Func(function.Name() + "OrPanic"); other != nil {
			return other
		}
	}

	return function
}
