package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/Alishahryar1/tla-go/internal/tlc"
)

// Point is a place where a goroutine can be between two steps.
type Point struct {
	Op   Op
	Func string
	Pos  token.Position // not valid for code without source of its own
	Text string         // what the goroutine does next; empty for local code

	Idle  bool // a timer that has not fired: a goroutine that is not one in Go
	Fails bool // the program has ended with an error

	cases []string // of a select
	key   show     // shows a key of the map in a loop, or an item of a pool
	val   show     // shows the value of a panic, or the status of a program that fails
	clock bool     // whether it reads the clock

	random bool // whether it picks a random number
}

// show returns the text of a value, given memory.
type show func(mem Memory, value tlc.Value) string

// Next returns what a goroutine at p does next, given its frame and memory.
func (p Point) Next(frame tlc.Value, mem Memory) string {
	if p.val != nil {
		return p.Panics(frame.Field("val"), mem)
	}

	return p.Text
}

// Panics returns what happens at p, given the value of the panic and memory.
func (p Point) Panics(val tlc.Value, mem Memory) string {
	if p.val != nil {
		return p.Text + p.val(mem, val)
	}

	return p.Text
}

// Did returns what a step from p did, given which way it went and memory after
// it. For a select, that is the case it took, or -1 for the default case. For a
// loop over a map, it is what came next, for Get of a pool, the item, and for a
// look at the clock, the moment.
func (p Point) Did(which tlc.Value, mem Memory) string {
	switch {
	case p.clock:
		return p.Text + ": " + formatMoment("start", which)
	case p.random:
		return p.Text + p.picked(mem, which)
	case p.Op == Select:
		return p.chose(which.Int())
	case p.Op == PoolTake:
		if item := which.Items()[0]; item.Items()[0].Int() != 0 {
			return p.Text + ": " + p.key(mem, item)
		}

		return p.Text + ": empty"
	case p.Op.isOneOf(MapNext, SyncMapNext):
		if pick := which.Items(); pick[0].Bool() {
			return p.Text + ": " + p.key(mem, pick[1])
		}

		return p.Text + ": done"
	default:
		return p.Text
	}
}

// chose returns what a select did, given the case it took.
func (p Point) chose(taken int) string {
	switch {
	case p.Text == "", p.Idle && taken == len(p.cases)-1: // in a replacement, or no more signals
		return ""
	case p.Idle:
		return p.Text
	case taken < 0:
		return "select: default"
	default:
		return "select: " + p.cases[taken]
	}
}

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

type pointKey struct {
	spot

	kind   pointKind
	queued bool   // for a WriteLock that waits for the readers to finish
	why    string // for a crash
	alone  bool   // see compiler.alone
}

func (s spot) key(kind pointKind) pointKey {
	return pointKey{spot: s, kind: kind, queued: false, why: "", alone: false}
}

type point struct {
	pointKey
	Point

	number   int
	pc       string
	done     bool     // whether its step is translated, or it has none
	leads    []*point // the points that its step mentions
	recorded bool     // whether a frame can stop here
	defers   bool     // whether that frame has deferred calls
	repeats  bool     // whether its step can start another round of a loop that may not end
}

// point returns the point for a place in the code.
func (c *compiler) point(key pointKey) *point {
	key.alone = c.alone

	if known := c.points[key]; known != nil {
		c.lead(known)

		return known
	}

	instr := key.instr
	if key.site != nil {
		instr = key.site
	}

	place := new(point)
	place.pointKey = key
	place.number = len(c.points) + 1
	place.Func = key.block.Parent().Name()
	place.Pos = c.pkg.fset.Position(c.pos(instr))
	place.pc = fmt.Sprintf("%s_%d", clean(place.Func), place.number)

	c.describePoint(place, instr)

	if isShim(key.block.Parent()) {
		c.describeShim(place, instr)
	}

	if at := c.pos(instr); c.pkg.inLibrary(at) {
		place.Pos = noPosition()
		if place.Text != "" {
			place.Text += " (" + c.pkg.libraryLine(at) + ")"
		}
	}

	c.points[key] = place
	c.reached = append(c.reached, place)
	c.lead(place)

	return place
}

// lead notes that the step being translated can lead to place.
func (c *compiler) lead(place *point) {
	if c.from != nil {
		c.from.leads = append(c.from.leads, place)
	}
}

// describePoint sets what the goroutine does at place.
func (c *compiler) describePoint(place *point, instr ssa.Instruction) {
	switch place.kind {
	case shared:
		c.describeShared(place, instr)
	case deferred:
		var args []ssa.Value

		place.Op, args = sharedCall(&place.site.Call)

		place.Text = c.pkg.describeOp(place.Op, args) + " (deferred)"
		if place.queued {
			place.Text = c.pkg.describeOp(place.Op, args) + " (deferred, waiting for readers)"
		}
	case finish:
		_, args := sharedOp(instr)
		place.Op, place.Text = Done, c.pkg.describeOp(Done, args)
	case crash:
		place.Op, place.Text = Crash, place.why
	case exit:
		place.Text = "runtime.Goexit"
	case local, begin, resume, unwind:
	}
}

const queuedText = " (waiting for readers)"

func (c *compiler) describeShared(place *point, instr ssa.Instruction) {
	oper, args := sharedOp(instr)
	place.Op = oper

	if oper == Spawn {
		place.Text = "go " + c.pkg.describeCall(as[ssa.Go](instr).Common())

		return
	}

	if oper == SpawnDone {
		callee, _ := c.started(args[1], c.pos(instr))
		place.Text = fmt.Sprintf("go %s in %s", callee.Name(), c.pkg.describeAddr(args[0]))

		return
	}

	if oper == Select {
		cases, _ := commsOf(instr)
		for _, comm := range cases {
			place.cases = append(place.cases, c.pkg.describeComm(comm))
		}

		place.Text = "select {" + strings.Join(place.cases, ", ") + "}"

		return
	}

	place.Text = c.pkg.describeOp(oper, args)
	if place.queued {
		place.Text += queuedText
	}

	if next, ok := instr.(*ssa.Next); ok {
		typ := mapType(rangeOf(next).X.Type()).Key()
		place.key = func(mem Memory, key tlc.Value) string { return c.uses.formatValue(mem, key, typ, 0) }
	}
}

// printText returns what an operation in a function that prints does.
func printText(oper Op, instr ssa.Instruction) string {
	if !oper.isOneOf(Read, ReadText, MapLen) {
		return ""
	}

	_, args := sharedOp(instr)

	typ := args[0].Type()
	if oper == Read {
		typ = elem(typ)
	}

	return fmt.Sprintf("read a %s to print it", shortName(types.Unalias(typ)))
}

// describeSignal does it for a point in the replacement of package signal.
func (p *point) describeSignal(function *ssa.Function) {
	p.Idle = offersSignals(function) && p.kind != crash

	switch {
	case p.Idle && p.Op == Select:
		p.Text = "a signal arrives"
	case p.Op == Read && function.Name() == "numbers":
		p.Text = "read which signals to ask for"
	}
}

// describeShim does the same for a point in a replacement, whose code reports do
// not show.
func (c *compiler) describeShim(place *point, instr ssa.Instruction) {
	place.Pos = noPosition()
	if place.kind != crash {
		place.Text = ""
	}

	if text := shimStep(place.Op, instr); text != "" {
		place.Text = text
	}

	if inPackage(instr.Parent(), shimPath+pathSignal) {
		place.describeSignal(instr.Parent())
	}

	call, ok := instr.(ssa.CallInstruction)
	if !ok {
		return
	}

	if isSyncMethod(call.Common()) { // through an interface
		typ := elem(call.Common().StaticCallee().Signature.Recv().Type())

		place.Text = fmt.Sprintf("%s a %s", place.Op.verb(), typ)
		if place.queued {
			place.Text += queuedText
		}
	}

	if place.Op.isOneOf(
		Atomic, OnceBegin, OnceEnd, PoolTake, PoolGive, CondJoin, CondWait, CondSignal, CondBroadcast, Exit,
	) {
		function := call.Common().StaticCallee()
		name := function.Name()
		place.key = c.uses.formatItem // for PoolTake
		place.Text = shimText(name)
		place.Idle = name == "atomicFire"
		place.clock = strings.HasPrefix(name, "atomicReadClock") || c.uses.clock.files && changesFile(function)
		c.describeRandom(place, call)
	}
}

// shimStep returns what a step in a replacement does, if that does not depend on what it calls.
func shimStep(oper Op, instr ssa.Instruction) string {
	switch function := instr.Parent(); {
	case isPrinter(function):
		return printText(oper, instr)
	case isShower(function) && oper == Read:
		return "read what package fmt shows"
	case inPackage(function, shimPath+pathSort), inPackage(function, shimPath+pathReflLit):
		return sortText(oper)
	case inReflect(function):
		return reflectText(oper)
	case oper == Write:
		return shimWrite(function)
	case oper == SyncMapNext:
		return "Range of a sync.Map"
	default:
		return ""
	}
}

// noPosition is that of code that reports do not show.
func noPosition() token.Position {
	var none token.Position

	return none
}
