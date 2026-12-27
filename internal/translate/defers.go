package translate

import (
	"fmt"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// noDefers is what a frame has when no deferred calls are pending.
const noDefers = emptyTuple

// frameDefers are the pending calls of the frame at the start of a step.
const frameDefers = "f.defers"

// deferSites returns the defer statements of function. It leaves out "defer
// recover()", which does nothing, as no deferred function calls it.
func deferSites(function *ssa.Function) []*ssa.Defer {
	var sites []*ssa.Defer

	for _, block := range function.Blocks {
		for _, instr := range block.Instrs {
			if site, ok := instr.(*ssa.Defer); ok && !isRecover(&site.Call) {
				sites = append(sites, site)
			}
		}
	}

	return sites
}

// siteNumber returns the number of a defer statement.
func (c *compiler) siteNumber(site *ssa.Defer) int {
	if c.sites[site] == 0 {
		c.sites[site] = len(c.sites) + 1
	}

	return c.sites[site]
}

// pushDefer adds a call to the frame's pending calls, as the number of its
// defer statement followed by the values it needs.
func (c *compiler) pushDefer(cur *run, here spot, inst *ssa.Defer) string {
	if cur.mode != stepping {
		c.unsupportedf(c.pos(inst), "defer in %s", cur.mode)
	}

	if inst.DeferStack != nil {
		c.unsupportedf(c.pos(inst), "defer in a range-over-func loop")
	}

	if isRecover(&inst.Call) { // see deferSites
		return ""
	}

	number := c.siteNumber(inst)

	if c.mayRecover(inst) || !c.exits && c.mayExit(&inst.Call, map[*ssa.Function]bool{}) {
		c.uses.recovers = true // from the next translation on
	}

	check, vals, kinds := c.pendingCall(cur, here, inst)

	for len(c.callKinds) < number {
		c.callKinds = append(c.callKinds, 0)
	}

	c.callKinds[number-1] = c.uses.clock.all(append([]int{0}, kinds...))
	call := tuple(append([]string{strconv.Itoa(number)}, vals...))
	text, name := cur.let("defers", fmt.Sprintf("Append(%s, %s)", cur.top().defers, call))
	cur.top().defers = name

	return check + text
}

// pendingCall returns the values that a deferred call needs and their kinds, and
// text that crashes if it panics already when it is deferred.
func (c *compiler) pendingCall(cur *run, here spot, inst *ssa.Defer) (string, []string, []int) {
	var (
		check string
		vals  []string
		kinds []int
	)

	oper, args := sharedCall(&inst.Call)

	switch {
	case oper == SpawnDone:
		c.unsupportedf(c.pos(inst), "deferring WaitGroup.Go")
	case oper.isOneOf(Copy, Clear, MapClear):
		c.unsupportedf(c.pos(inst), "deferring %s", inst.Call.Value.Name())
	case oper != None:
		for _, arg := range args {
			vals = append(vals, c.operand(cur, arg, c.pos(inst)))
			kinds = append(kinds, c.localKind(arg))
		}
	default:
		callee, rest := c.evaluate(cur, inst)
		if inst.Call.IsInvoke() {
			check = c.crashIf(cur, here, callee+"[1] = 0", nilPointer)
		}

		if hasCallee(&inst.Call) {
			vals = append(vals, callee)
			kinds = append(kinds, c.localKind(inst.Call.Value))
		}

		vals = append(vals, rest...)
		for _, arg := range c.arguments(&inst.Call, c.pos(inst)) {
			kinds = append(kinds, c.localKind(arg))
		}
	}

	return check, vals, kinds
}

// runDefers makes the last pending call, if any, and comes back for the others.
// If there cannot be any, the code goes on.
func (c *compiler) runDefers(cur *run, here spot) (string, bool) {
	pending := cur.top().defers
	if pending == "" || pending == noDefers {
		return "", false
	}

	rest := cur.clone()
	rest.top().defers = noDefers

	return fmt.Sprintf("IF Len(%s) = 0\nTHEN %s\nELSE ", pending, indent(c.walk(rest, here.next()))) +
		c.runLast(cur, here), true
}

// runLast makes the last pending call. There must be one.
func (c *compiler) runLast(cur *run, here spot) string {
	var out strings.Builder

	text, call := cur.let("call", fmt.Sprintf("Last(%s)", cur.top().defers))
	out.WriteString(text)

	sites := deferSites(here.block.Parent())
	for index, site := range sites {
		number := c.siteNumber(site)

		branch := cur.clone()
		body := c.unlessUnsupported(branch, func() string { return c.runDeferred(branch, here.deferring(site), call) })

		if index < len(sites)-1 {
			body = fmt.Sprintf("IF %s[1] = %d\nTHEN %s\nELSE ", call, number, indent(body))
		}

		out.WriteString(body)
	}

	return out.String()
}

// firstArg is the index of the first value in a pending call.
const firstArg = 2

func (c *compiler) runDeferred(cur *run, here spot, call string) string {
	common := &here.site.Call
	if op, args := sharedCall(common); op != None {
		return c.stopDeferred(cur, here, op, args, call)
	}

	count := len(c.arguments(common, c.pos(here.site)))

	vals := make([]string, 0, count+1)
	for i := range cap(vals) {
		vals = append(vals, fmt.Sprintf("%s[%d]", call, i+firstArg))
	}

	var callee string
	if hasCallee(common) {
		callee, vals = vals[0], vals[1:]
	}

	frame := cur.top()
	frame.defers = "Front(" + frame.defers + ")"
	frame.at = here.deferring(nil)

	return c.perform(cur, here, common, callee, vals[:count])
}

// stopDeferred ends the step before a deferred shared operation.
func (c *compiler) stopDeferred(cur *run, here spot, oper Op, args []ssa.Value, call string) string {
	c.onlyInSteps(cur, c.pos(here.site))

	var check string

	if oper == MapDelete {
		check = c.hashCheck(cur, here, mapType(args[0].Type()).Key(), call+"[3]")
	} else if oper != Close { // which has its own message for nil
		check = c.nilCheck(cur, here, args[0], call+"[2]")
	}

	return check + c.stop(cur, deferred, here)
}
