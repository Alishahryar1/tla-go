package translate

import (
	"fmt"
	"go/types"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// step is what a goroutine does from one point to the next.
type step struct {
	*point

	guard string
	addr  string // what an operation on memory uses

	accesses []string // to memory, see access
	counted  bool     // whether it adds to rounds, see orders.go
	forgets  bool     // whether touched leaves out the accesses, see Options.EveryOrder
	born     string   // first state of the started goroutine, if any
	next     string   // new state of the goroutine and of memory
	chained  bool     // whether it also does the local steps after it, see chains.go

	// For a send, receive or select, next is a function of the operation's
	// result and of memory after it.
	alts []alternative

	// For a loop over a map, next is a function of what comes next, and for a
	// look at the clock, of the moment. It is any of these.
	picks string
}

// transition is a step while it is being translated.
type transition struct {
	*step

	c   *compiler
	cur *run
}

// step translates the step that starts at place. It returns nil if that is not supported, or
// if it is too soon to tell whether the program gets there.
func (c *compiler) step(place *point) *step {
	var (
		result *step
		why    *UnsupportedError
	)

	receivers := len(c.receivers)

	soon := catchTooSoon(func() {
		why = catchUnsupported(func() { result = c.supportedStep(place) })
	})
	if !soon && why == nil {
		return result
	}

	stop := ""
	if why != nil {
		stop = c.refuseAt(place, why)
	}

	c.receivers = c.receivers[:receivers]
	c.refused = append(c.refused, refusal{place.pc, stop})

	return nil
}

func (c *compiler) supportedStep(place *point) *step {
	result := new(step)
	result.point = place

	c.alone = place.alone
	defer func() { c.alone = false }()

	var cur *run

	cur, result.chained = c.newStepRun(place)
	trans := &transition{step: result, c: c, cur: cur}

	switch place.kind {
	case begin:
		result.next = c.enter(cur, place.block.Parent(), "", nil, nil)

		return result
	case finish:
		trans.addr = "f.wg"
		trans.accesses = []string{access(trans.addr, "1", true, true)}
		result.next = trans.count("(-1)") + cur.state("base")

		return result
	case shared, local, resume, deferred, unwind, crash, exit:
	}

	c.restore(cur, place)

	switch place.kind {
	case unwind:
		result.next = c.unwind(cur)
	case local:
		result.next = c.walk(cur, place.spot)
	case resume:
		here := place.spot

		if val, ok := trans.instr.(ssa.Value); ok {
			cur.top().env[val] = "f.ret"
			here = here.next()
		} // otherwise it is RunDefers, which goes on to the next deferred call

		result.next = c.walk(cur, here)
	case shared, deferred:
		trans.run()
	case begin, finish, crash, exit:
	}

	return result
}

// restore makes the frame that stopped at place the top one.
func (c *compiler) restore(cur *run, place *point) {
	entered := cur.push(place.block.Parent())
	entered.visited[place.block] = true

	for _, val := range c.liveAt(place) {
		entered.env[val] = "f." + c.name(val)
	}

	if entered.defers != "" {
		entered.defers = frameDefers
	}

	if place.unwinds() {
		entered.panic = "f.panic"
	}
}

// run translates a shared operation and what follows it.
func (t *transition) run() {
	if t.kind != deferred && t.runWhole() {
		return
	}

	after := t.start()

	if t.accesses == nil && t.addr != "" && t.Op != Close && t.Op != ChanLen {
		// Operations on locks and the like do not race with each other, but
		// they do with code that assigns to the variable.
		t.accesses = []string{access(t.addr, "1", true, true)}
	}

	effect := t.effect()

	if t.unwinds() {
		t.next = effect + t.c.stop(t.cur, unwind, startOf(t.block))
	} else {
		t.next = effect + t.c.walk(t.cur, after)
	}
}

// start notes what the operation works on. It returns where the code goes on.
func (t *transition) start() spot {
	if t.kind == deferred {
		t.addr = t.deferred(0)
		t.cur.top().defers = "Front(" + frameDefers + ")"

		return t.deferring(nil)
	}

	if _, args := sharedOp(t.instr); args != nil {
		t.addr = t.operand(args[0])
		if t.Op == Read || t.Op == Write {
			t.accesses = []string{access(t.addr, strconv.Itoa(size(elem(args[0].Type()))), t.Op == Write, false)}
		}
	}

	return t.spot.next()
}

// runWhole does it for the operations that are more than an effect on one cell.
func (t *transition) runWhole() bool {
	switch {
	case t.Op == Exit:
		t.next = t.cur.state(noFrames)
	case t.Op.isOneOf(Send, Receive, Select):
		t.communicate()
	case t.Op == Atomic:
		t.runAtomic()
	case t.Op.isOneOf(Append, Copy, Clear, ReadText):
		var text string

		text, t.accesses = t.c.bulk(t.cur, t.instr)
		t.next = text + t.c.walk(t.cur, t.spot.next())
	case t.Op.isOneOf(MapGet, MapSet, MapLen, MapDelete, MapClear, MapClone, MapNext, SyncMapNext):
		if next, ok := t.instr.(*ssa.Next); ok {
			t.picks = t.c.picks(t.cur, next)
			if t.c.oneOrder(next) != nil {
				t.picks = "OnePick(" + t.picks + ")"
			}
		}

		text, access := t.c.useMap(t.cur, t.instr, "pick")
		t.accesses = []string{access}
		t.next = text + t.c.walk(t.cur, t.spot.next())
	default:
		return false
	}

	return true
}

func (t *transition) runAtomic() {
	call := t.call()

	if t.Idle {
		t.guard = fires(call.Call.StaticCallee(), t.operand(call.Call.Args[0]))
	}

	if t.clock {
		t.picks = "Moments(mem, Lengths \\cup mem[1][Clock].lengths)"
		if call.Call.StaticCallee().Name() == readsForStart {
			t.picks = "Moments(mem, {})"
		}
	}

	if t.random {
		t.picks = t.c.randomPicks(t.cur, call)
	}

	if args := call.Call.Args; len(args) > 0 && isPointer(args[0].Type()) && isSyncMap(elem(args[0].Type())) {
		t.accesses = []string{access(t.operand(args[0]), "1", true, true)}
	}

	t.accesses = append(t.accesses, t.c.textAccesses(t.cur, t.spot)...)

	t.next = t.c.runAtomic(t.cur, t.spot)
}

// effect returns text for what the operation does to memory and local values. It
// also sets when it can go ahead.
func (t *transition) effect() string {
	effects := [...]func(*transition) string{
		Read:                 (*transition).read,
		Write:                (*transition).write,
		Lock:                 (*transition).lock,
		Unlock:               (*transition).unlock,
		WriteLock:            (*transition).writeLock,
		WriteUnlock:          (*transition).writeUnlock,
		ReadLock:             (*transition).readLock,
		ReadUnlock:           (*transition).readUnlock,
		TryLock:              (*transition).tryLock,
		TryWriteLock:         (*transition).tryWriteLock,
		TryReadLock:          (*transition).tryReadLock,
		Spawn:                (*transition).spawn,
		Close:                (*transition).close,
		Add:                  (*transition).addToGroup,
		Done:                 (*transition).done,
		Wait:                 (*transition).wait,
		SpawnDone:            (*transition).spawnDone,
		AtomicLoad:           (*transition).useAtomic,
		AtomicStore:          (*transition).useAtomic,
		AtomicSwap:           (*transition).useAtomic,
		AtomicCompareAndSwap: (*transition).useAtomic,
		AtomicAdd:            (*transition).useAtomic,
		AtomicAnd:            (*transition).useAtomic,
		AtomicOr:             (*transition).useAtomic,
		OnceBegin:            (*transition).onceBegin,
		OnceEnd:              (*transition).onceEnd,
		PoolTake:             (*transition).poolTake,
		PoolGive:             (*transition).poolGive,
		CondJoin:             (*transition).condJoin,
		CondWait:             (*transition).condWait,
		CondSignal:           (*transition).condSignal,
		CondBroadcast:        (*transition).condBroadcast,
		MapDelete:            (*transition).mapDelete,
		ChanLen:              (*transition).chanLen,
		Crash:                nil,
	}
	if effect := effects[t.Op]; effect != nil {
		return effect(t)
	}

	return ""
}

func (t *transition) operand(val ssa.Value) string { return t.c.operand(t.cur, val, t.c.pos(t.instr)) }

// call returns the call that is the operation. A deferred one is none.
func (t *transition) call() *ssa.Call { return as[ssa.Call](t.instr) }

// deferred returns argument i of the operation, if it was deferred.
func (t *transition) deferred(i int) string {
	return fmt.Sprintf("Last(%s)[%d]", frameDefers, i+firstArg)
}

// cell returns the value of the cell that the operation uses.
func (t *transition) cell() string { return at("mem", t.addr) }

// assign changes that cell, whose old value is @ in val.
func (t *transition) assign(val string) string { return t.cur.setCell(t.addr, val) }

func (t *transition) crashIf(cond, why string) string { return t.c.crashIf(t.cur, t.spot, cond, why) }

func (t *transition) read() string {
	inst := as[ssa.UnOp](t.instr)

	return t.c.bind(t.cur, inst, load("mem", t.addr, inst.Type()))
}

func (t *transition) write() string {
	val := as[ssa.Store](t.instr).Val

	return t.c.checkShared(t.cur, t.c.pos(t.instr), val.Type(), t.addr, "1") +
		t.cur.setMem(store("mem", t.addr, val.Type(), t.operand(val)))
}

func (t *transition) lock() string {
	t.guard = "~" + t.cell()

	return t.assign(tlaTrue)
}

func (t *transition) unlock() string {
	t.guard = t.cell()

	return t.assign(tlaFalse)
}

func (t *transition) writeLock() string {
	if t.queued { // the last reader has handed the lock over
		t.guard = t.cell() + " = -1"

		return ""
	}

	t.guard = t.cell() + " >= 0"
	text := t.assign("-1 - @")

	queue := t.cur.clone()
	if t.kind == deferred {
		queue.top().defers = frameDefers
	}

	key := t.pointKey
	key.queued = true

	return text + fmt.Sprintf("IF %s > 0\nTHEN %s\nELSE ", t.cell(), indent(t.c.stopAt(queue, key)))
}

func (t *transition) writeUnlock() string {
	t.guard = t.cell() + " = -1"

	return t.assign("0")
}

func (t *transition) readLock() string {
	t.guard = t.cell() + " >= 0"

	return t.assign("@ + 1")
}

func (t *transition) readUnlock() string {
	t.guard = t.cell() + " \\notin {-1, 0}"

	return t.assign("IF @ > 0 THEN @ - 1 ELSE @ + 1")
}

func (t *transition) tryLock() string      { return t.try("~"+t.cell(), tlaTrue) }
func (t *transition) tryWriteLock() string { return t.try(t.cell()+" = 0", "-1") }
func (t *transition) tryReadLock() string  { return t.try(t.cell()+" >= 0", "@ + 1") }

// try makes the cell locked if it is free, and says so.
func (t *transition) try(free, locked string) string {
	var text string
	if t.kind == shared {
		text = t.c.bind(t.cur, t.call(), free)
	}

	return text + t.assign(fmt.Sprintf("IF %s THEN %s ELSE @", free, locked))
}

func (t *transition) spawn() string {
	t.c.startsGoroutine()

	inst := as[ssa.Go](t.instr)
	callee, args := t.c.evaluate(t.cur, inst)
	t.born = t.c.perform(newRun(stepping, noFrames, nextGoroutine), t.spot, &inst.Call, callee, args)
	t.cur.mem = "born.mem"

	return ""
}

// spawnDone is Add, then a goroutine that calls the function and then Done.
func (t *transition) spawnDone() string {
	t.c.startsGoroutine()

	function, made := t.c.started(t.call().Call.Args[1], t.c.pos(t.instr))

	var closure string
	if made != nil {
		closure = t.operand(made)
	}

	after := t.c.point(t.spot.key(finish))
	born := newRun(stepping, fmt.Sprintf("<<[pc |-> %q, wg |-> %s]>>", after.pc, t.addr), nextGoroutine)
	added := born.setCell(t.addr, "@ + 1")
	t.born = added + t.c.enter(born, function, closure, nil, nil)
	t.cur.mem = "born.mem"

	return ""
}

func (t *transition) close() string {
	return t.crashIf(t.addr+" = 0", "close of nil channel") +
		t.crashIf(t.cell()+".closed", "close of closed channel") +
		t.cur.setMem(fmt.Sprintf("[mem EXCEPT !%s.closed = TRUE]", place(t.addr)))
}

func (t *transition) chanLen() string {
	length, _ := t.c.length(t.cur, t.call())

	return t.c.bind(t.cur, t.call(), t.c.fromInt(length))
}

// count adds delta to the counter of a WaitGroup.
func (t *transition) count(delta string) string {
	return t.crashIf(fmt.Sprintf("%s + %s < 0", t.cell(), delta), "sync: negative WaitGroup counter") +
		t.assign("@ + "+delta)
}

func (t *transition) addToGroup() string {
	if t.kind == deferred {
		return t.count(t.c.toInt(t.deferred(1), types.Typ[types.Int]))
	}

	return t.count(t.c.count(t.cur, t.call().Call.Args[1], t.c.pos(t.instr)))
}

func (t *transition) done() string { return t.count("(-1)") }

func (t *transition) wait() string {
	t.guard = t.cell() + " = 0"

	return ""
}

func (t *transition) useAtomic() string {
	var (
		call *ssa.CallCommon
		args []string
	)

	if t.kind == deferred {
		call = &t.site.Call
		for i := range call.Args[1:] {
			args = append(args, t.deferred(i+1))
		}
	} else {
		call = &t.call().Call
		for _, arg := range call.Args[1:] {
			if t.Op == AtomicAdd {
				args = append(args, t.c.delta(t.cur, arg, t.c.pos(t.instr)))
			} else {
				args = append(args, t.operand(arg))
			}
		}
	}

	use := t.atomic(call, args)

	text := use.checks
	if t.kind == shared && use.result != "" {
		text += t.c.bind(t.cur, t.call(), use.result)
	}

	if use.val != "" {
		text += t.assign(use.val)
	}

	return text
}

func (t *transition) onceBegin() string {
	t.guard = t.cell() + " # 1"

	return t.c.bind(t.cur, t.call(), t.cell()+" = 0") + t.assign("IF @ = 0 THEN 1 ELSE @")
}

func (t *transition) onceEnd() string { return t.assign("2") }

func (t *transition) poolTake() string {
	t.picks = "Takeable(" + t.cell() + ")"

	return t.c.bind(t.cur, t.call(), "pick[1]") + t.assign("@ \\ {pick}")
}

func (t *transition) poolGive() string {
	return t.assign("WithItem(@, " + t.operand(t.call().Call.Args[1]) + ")")
}

func (t *transition) condJoin() string { return t.assign("Append(@, g)") }

func (t *transition) condWait() string {
	t.guard = fmt.Sprintf("\\A i \\in DOMAIN %s : %s[i] # g", t.cell(), t.cell())

	return ""
}

func (t *transition) condSignal() string { return t.assign("SubSeq(@, 2, Len(@))") }

func (t *transition) condBroadcast() string { return t.assign(emptyTuple) }

// mapDelete is for a deferred delete. Others are run whole.
func (t *transition) mapDelete() string {
	t.accesses = []string{mapAccess(t.addr, true, false)}

	return t.cur.setMem(fmt.Sprintf("DeleteEntry(mem, %s, %s)", t.addr, t.deferred(1)))
}
