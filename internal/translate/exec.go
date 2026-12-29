package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/Alishahryar1/tla-go/internal/tlc"
)

// PanicError is in TLC's output when code that is not part of a goroutine
// would have panicked.
const PanicError = "tla-go: panic outside a goroutine"

// FormatError is in TLC's output when a value has been formatted that has no
// model as text.
const FormatError = "tla-go: value without a model as text"

// LogError is in TLC's output when a logger gets a writer that has no model.
const LogError = "tla-go: logger that does not write to the terminal"

// WriteError is in TLC's output when an invariant would have changed memory that
// it did not make.
const WriteError = "tla-go: an invariant changes what is not its own"

const nilPointer = "nil pointer dereference"

// exec translates the instruction at a spot. If done, the text includes everything
// that follows it.
func (c *compiler) exec(cur *run, here spot) (string, bool) {
	c.checkMixing(here.instr)

	if text, ok := c.hold(cur, here.instr); ok {
		return text, false
	}

	made := c.release(cur, here.instr)
	text, done := c.execNow(cur, here)

	return made + text, done
}

// execNow does it for an instruction that may need memory.
func (c *compiler) execNow(cur *run, here spot) (string, bool) {
	if op, args := sharedOp(here.instr); op != None {
		return c.execShared(cur, here, op, args)
	}

	switch inst := here.instr.(type) {
	case *ssa.Call:
		return c.execCall(cur, here, inst)
	case *ssa.Defer:
		return c.pushDefer(cur, here, inst), false
	case *ssa.RunDefers:
		return c.runDefers(cur, here)
	case *ssa.If:
		return c.execIf(cur, here, inst), true
	case *ssa.Jump:
		return c.jump(cur, here.block, 0), true
	case *ssa.Return:
		return c.execReturn(cur, inst), true
	case *ssa.Panic:
		return c.execPanic(cur, here, inst), true
	default:
		return c.execLocal(cur, here), false
	}
}

// execLocal translates an instruction that only this goroutine can notice and that
// the next one follows.
func (c *compiler) execLocal(cur *run, here spot) string {
	switch inst := here.instr.(type) {
	case *ssa.DebugRef, *ssa.Phi, *ssa.Store: // a phi gets its value on the jump into its block, see returnsItself
		return ""
	case *ssa.BinOp:
		return c.binOp(cur, here, inst)
	case *ssa.UnOp:
		return c.bind(cur, inst, c.unOp(cur, inst))
	case *ssa.Convert, *ssa.ChangeType:
		return c.execConversion(cur, here)
	case *ssa.Range:
		return c.startLoop(cur, inst)
	case *ssa.Next:
		return c.nextRune(cur, inst)
	}

	if text, ok := c.execMemory(cur, here); ok {
		return text
	}

	if text, ok := c.execValue(cur, here); ok {
		return text
	}

	c.unsupportedf(c.pos(here.instr), "%s", describe(here.instr))

	return ""
}

// execMemory translates the allocation of memory and the calculation of addresses.
func (c *compiler) execMemory(cur *run, here spot) (string, bool) {
	switch inst := here.instr.(type) {
	case *ssa.Alloc:
		return c.alloc(cur, inst), true
	case *ssa.MakeChan:
		return c.makeChan(cur, here, inst), true
	case *ssa.MakeMap:
		return c.makeMap(cur, inst), true
	case *ssa.MakeSlice:
		return c.makeSlice(cur, here, inst), true
	case *ssa.FieldAddr:
		return c.fieldAddr(cur, here, inst), true
	case *ssa.IndexAddr:
		return c.indexAddr(cur, here, inst), true
	case *ssa.Slice:
		return c.slice(cur, here, inst), true
	case *ssa.SliceToArrayPointer:
		return c.sliceToArray(cur, here, inst), true
	default:
		return "", false
	}
}

// execValue translates what makes values from others and takes them apart.
func (c *compiler) execValue(cur *run, here spot) (string, bool) {
	pos := c.pos(here.instr)

	switch inst := here.instr.(type) {
	case *ssa.Extract:
		return c.bind(cur, inst, cur.part(c.operand(cur, inst.Tuple, pos), inst.Index+1)), true
	case *ssa.Field:
		c.checkType(inst.Type(), pos)

		first := strconv.Itoa(offset(structType(inst.X.Type()), inst.Field) + 1)

		return c.bind(cur, inst, inside(c.operand(cur, inst.X, pos), first, inst.Type())), true
	case *ssa.Index:
		return c.index(cur, here, inst), true
	case *ssa.MakeClosure:
		return c.makeClosure(cur, inst), true
	case *ssa.MakeInterface:
		return c.execBox(cur, inst), true
	case *ssa.ChangeInterface:
		return c.bind(cur, inst, c.operand(cur, inst.X, pos)), true
	case *ssa.TypeAssert:
		return c.typeAssert(cur, here, inst), true
	default:
		return "", false
	}
}

func (c *compiler) binOp(cur *run, here spot, inst *ssa.BinOp) string {
	pos := c.pos(inst)
	if onlyNamesUnit(inst) {
		return c.bind(cur, inst, c.operand(cur, inst.X, pos))
	}

	left, right := c.operand(cur, inst.X, pos), c.operand(cur, inst.Y, pos)
	c.noTime(inst.X.Type(), pos)

	if result, ok := cur.operateKnown(inst, left, right); ok {
		return c.bind(cur, inst, result) + c.learn(cur, inst, result)
	}

	check, right := c.checkOperands(cur, here, inst, left, right)
	text := check + c.bind(cur, inst, c.operate(inst.Op, inst.X.Type(), inst.Type(), pos, left, right))

	return text + c.learn(cur, inst, cur.top().env[inst])
}

// checkOperands returns text that crashes if inst does for the values left and right, and
// right as the operator takes it.
func (c *compiler) checkOperands(cur *run, here spot, inst *ssa.BinOp, left, right string) (string, string) {
	pos := c.pos(inst)
	check := c.sameTimes(cur, inst.X.Type(), pos, left, right)

	switch divisor := inst.Y; {
	case types.IsInterface(inst.X.Type()):
		check += c.compareCheck(cur, here, left, right)
	case isDivision(inst.Op) && isNumber(divisor.Type()):
		if !isBetween(divisor, 1, math.MaxInt64) && !isBetween(divisor, math.MinInt64, -1) {
			check = c.must(cur, here, right+" # "+zeroValue(divisor.Type()), "integer divide by zero")
		}
	case isShift(inst.Op):
		right = c.count(cur, inst.Y, pos)
		if !isUnsigned(inst.Y.Type()) && !isBetween(inst.Y, 0, math.MaxInt64) {
			check = c.must(cur, here, right+" >= 0", "negative shift amount")
		}
	}

	return check, right
}

// onlyNamesUnit reports whether inst is a product like time.Duration(n) * time.Nanosecond.
// That does not mean that the program compares times that are a nanosecond apart, see
// mention.
func onlyNamesUnit(inst *ssa.BinOp) bool {
	return inst.Op == token.MUL && isDuration(inst.Type()) && isBetween(inst.Y, 1, 1)
}

func isDivision(oper token.Token) bool { return oper == token.QUO || oper == token.REM }

func (c *compiler) unOp(cur *run, inst *ssa.UnOp) string {
	pos, typ := c.pos(inst), inst.X.Type()

	switch negates := inst.Op == token.SUB; {
	case inst.Op == token.NOT:
		return not(c.operand(cur, inst.X, pos))
	case inst.Op == token.XOR:
		return c.bitNot(inst.Type(), c.operand(cur, inst.X, pos))
	case negates && isReal(typ):
		return c.negate(typ, c.operand(cur, inst.X, pos))
	default:
		c.unsupportedf(pos, "the unary %s operator on %s", inst.Op, typ)

		return ""
	}
}

func (c *compiler) negate(typ types.Type, expr string) string {
	switch {
	case isFloat(typ):
		return c.uses.float("FloatNeg(%s)", expr)
	case isDuration(typ):
		return "NegDuration(" + expr + ")"
	case c.wide(typ):
		return wrapWide(typ, "WideNeg("+expr+")")
	default:
		return wrap(typ, "(0 - "+expr+")")
	}
}

// execConversion translates a conversion that does not involve interfaces.
func (c *compiler) execConversion(cur *run, here spot) string {
	pos := c.pos(here.instr)
	result, _ := here.instr.(ssa.Value)
	val, target := *here.instr.Operands(nil)[0], result.Type()

	if change, ok := result.(*ssa.ChangeType); ok {
		c.checkType(target, pos)

		if !isReal(target) {
			return c.changeType(cur, change)
		}
	}

	if isReal(val.Type()) && isReal(target) {
		text := c.bind(cur, result, c.convert(c.operand(cur, val, pos), val.Type(), target))

		return text + c.learnFrom(cur, val, result, cur.top().env[result])
	}

	if addr, ok := c.convertUnsafe(cur, as[ssa.Convert](here.instr)); ok {
		return c.bind(cur, result, addr)
	}

	text, ok := c.convertText(cur, as[ssa.Convert](here.instr))
	if !ok {
		c.unsupportedf(pos, conversionText, val.Type(), target)
	}

	return text
}

const conversionText = "converting %s to %s"

// changeType translates a conversion that keeps the value, which is not a number.
func (c *compiler) changeType(cur *run, inst *ssa.ChangeType) string {
	from, dest := inst.X.Type(), inst.Type()
	if isPointer(dest) {
		from, dest = elem(from), elem(dest)
	}

	// Times and durations have forms of their own.
	if isMoment(dest) != isMoment(from) || isPointer(inst.Type()) && isDuration(dest) != isDuration(from) {
		c.unsupportedf(c.pos(inst), conversionText, inst.X.Type(), inst.Type())
	}

	return c.bind(cur, inst, c.operand(cur, inst.X, c.pos(inst)))
}

// allocate gives val the address of a new variable with count cells.
func (c *compiler) allocate(cur *run, val ssa.Value, count int) string {
	text := c.bind(cur, val, cur.free(strconv.Itoa(count)))
	cur.fresh[cur.top().env[val]] = true

	return text
}

func (c *compiler) alloc(cur *run, inst *ssa.Alloc) string {
	typ := elem(inst.Type())

	return c.allocate(cur, inst, size(typ)) + cur.extend(zeroCells(typ)) +
		c.track(cur, cur.top().env[inst], typ, "1")
}

// makeMap allocates a map, whatever the size it is given, even if negative.
func (c *compiler) makeMap(cur *run, inst *ssa.MakeMap) string {
	return c.newMap(cur, inst, mapType(inst.Type()), newMap)
}

// newMap allocates a map with the given contents, and makes val its address.
func (c *compiler) newMap(cur *run, val ssa.Value, typ *types.Map, contents string) string {
	clock := &c.uses.clock
	text := c.allocate(cur, val, 1) + cur.extend(tuple([]string{contents}))

	key, elem := clock.valueKind(typ.Key()), clock.valueKind(typ.Elem())
	if key != 0 || elem != 0 {
		text += c.trackKinds(cur, cur.top().env[val], []int{clock.kind("map", key, elem)}, "1")
	}

	return text
}

func (c *compiler) fieldAddr(cur *run, here spot, inst *ssa.FieldAddr) string {
	base := c.operand(cur, inst.X, c.pos(inst))
	check := c.nilCheck(cur, here, inst.X, base)

	text := c.bind(cur, inst, fmt.Sprintf("%s + %d", base, offset(fieldsOf(elem(inst.X.Type())), inst.Field)))
	if cur.fresh[base] {
		cur.fresh[cur.top().env[inst]] = true
	}

	return check + text
}

func (c *compiler) execIf(cur *run, here spot, inst *ssa.If) string {
	cond := c.operand(cur, inst.Cond, c.pos(inst))
	if known := slices.Index([]string{tlaTrue, tlaFalse}, cond); known >= 0 {
		return c.jump(cur, here.block, known)
	}

	var joins []*join
	if cur.mode != stepping {
		joins = joinsAfter(cur, here.block)
	}

	cur.branches++
	other, after := cur.clone(), cur.clone()
	text := fmt.Sprintf("IF %s\nTHEN %s\nELSE %s", cond,
		indent(c.jump(cur, here.block, 0)), indent(c.jump(other, here.block, 1)))

	return c.define(after, joins) + text
}

func (c *compiler) execReturn(cur *run, inst *ssa.Return) string {
	vals := make([]string, len(inst.Results))

	for i, val := range inst.Results {
		c.checkCopy(val, c.pos(inst))
		vals[i] = c.operand(cur, val, c.pos(inst))
	}

	return c.ret(cur, vals)
}

func (c *compiler) execPanic(cur *run, here spot, inst *ssa.Panic) string {
	what := "panic" + panicValue(inst)
	if cur.mode != stepping || !c.recovers {
		return c.crash(cur, here, what)
	}

	text, val := cur.let("thrown", c.operand(cur, inst.X, c.pos(inst)))
	none := c.runtimePanic("panic called with nil argument (use GODEBUG=panicnil=1 to disable)")

	key := here.key(crash)
	key.why = what

	place := c.point(key)
	if place.Text == "panic" {
		place.val = func(mem Memory, val tlc.Value) string {
			return ": " + c.uses.formatValue(mem, val, inst.X.Type(), 1)
		}
	}

	return text + c.throw(cur, place, fmt.Sprintf("(IF %s[1] = 0 THEN %s ELSE %s)", val, none, val))
}

func panicValue(inst *ssa.Panic) string {
	boxed, found := inst.X.(*ssa.MakeInterface)
	if !found {
		return ""
	}

	known, found := boxed.X.(*ssa.Const)
	if !found || known.Value == nil {
		return ""
	}

	if known.Value.Kind() == constant.String {
		return ": " + constant.StringVal(known.Value)
	}

	return ": " + known.Value.String()
}

// onlyPanics reports whether an interface value is only made to panic with.
func onlyPanics(val *ssa.MakeInterface) bool {
	for _, use := range *val.Referrers() {
		switch use.(type) {
		case *ssa.Panic, *ssa.DebugRef:
		default:
			return false
		}
	}

	return true
}

func (c *compiler) execCall(cur *run, here spot, inst *ssa.Call) (string, bool) {
	if text, ok := c.callBuiltin(cur, here, inst); ok {
		return text, false
	}

	if function := inst.Call.StaticCallee(); function != nil && isShim(function) && len(function.Blocks) == 0 {
		switch function.Name() {
		case goexitCall:
			return c.exit(cur, here), true
		case "fail":
			return c.fail(cur, here, c.operand(cur, inst.Call.Args[0], c.pos(inst))), true
		}

		if text, ok := c.callShim(cur, here, inst, function.Name()); ok {
			return text, false
		}
	}

	callee, args := c.evaluate(cur, inst)

	if function := c.wholeFunction(cur, inst); function != nil {
		c.entered(function, c.pos(inst))

		return c.runWhole(cur, inst, function, args), false
	}

	cur.top().at = here

	if function := c.readingFor(inst); function != nil {
		c.entered(function, c.pos(inst))

		return c.enter(cur, function, callee, args, nil), true
	}

	return c.perform(cur, here, &inst.Call, callee, args), true
}

// callBuiltin translates the call of a builtin that is not an operation, or of reflect.TypeFor or a
// cast, or one that makes a text that nobody sees.
func (c *compiler) callBuiltin(cur *run, here spot, inst *ssa.Call) (string, bool) {
	if typ := typeArgument(&inst.Call); typ != nil {
		return c.asType(cur, inst, strconv.Itoa(c.uses.typeNumber(typ))), true
	}

	switch {
	case isField(&inst.Call):
		return c.callField(cur, inst), true
	case isCast(&inst.Call):
		return c.cast(cur, inst), true
	case c.pkg.isPrintedTime(inst):
		return c.bind(cur, inst, `""`), true
	}

	builtin, ok := inst.Call.Value.(*ssa.Builtin)
	if !ok {
		return "", false
	}

	if builtin.Name() == "ssa:wrapnilchk" {
		pointer := inst.Call.Args[0]
		expr := c.operand(cur, pointer, c.pos(inst))

		return c.nilCheck(cur, here, pointer, expr) + c.bind(cur, inst, expr), true
	}

	if isRecover(&inst.Call) {
		return c.recovered(cur, inst), true
	}

	if text, ok := c.callNumber(cur, inst); ok {
		return text, true
	}

	return c.callUnsafe(cur, here, inst)
}

// callNumber translates the call of a builtin that returns a number, or min or max.
func (c *compiler) callNumber(cur *run, inst *ssa.Call) (string, bool) {
	if length, ok := c.length(cur, inst); ok {
		return c.bind(cur, inst, c.fromInt(length)), true
	}

	if isExtreme(&inst.Call) {
		text, val := c.extreme(cur, inst)

		return text + c.bind(cur, inst, val), true
	}

	if size, ok := sizeIn(&inst.Call); ok {
		return c.bind(cur, inst, c.fromInt(strconv.FormatInt(size, decimal))), true
	}

	return "", false
}

// callShim translates the call of a function without a body in a replacement, if it
// is one that is translated here.
func (c *compiler) callShim(cur *run, here spot, inst *ssa.Call, name string) (string, bool) {
	arg := func() string { return c.operand(cur, inst.Call.Args[0], c.pos(inst)) }

	for _, translate := range []func(*run, *ssa.Call, string) (string, bool){c.callText, c.callMath, c.callReflect} {
		if text, ok := translate(cur, inst, name); ok {
			return text, true
		}
	}

	switch name {
	case "itoa", "utoa":
		return c.bind(cur, inst, c.uses.text(arg(), inst.Call.Args[0].Type())), true
	case "isText", "hasText", "isInteger", "isBool", "isPlain":
		return c.bind(cur, inst, c.uses.holds(arg(), shownTypes(name))), true
	case "isSpecial":
		return c.bind(cur, inst, c.uses.isSpecial(arg())), true
	case "basicText", "stringText", "plainText", "numberText", "boolText":
		return c.bind(cur, inst, c.uses.textOf(arg(), name)), true
	case "typeName":
		return c.bind(cur, inst, c.uses.typeNameOf(arg())), true
	case "boxAs":
		return c.bind(cur, inst, c.boxAs(cur, inst)), true
	default:
		return c.timerCall(cur, here, inst, name)
	}
}

// execShared translates a shared operation. If other goroutines could notice it, it
// ends the step.
func (c *compiler) execShared(cur *run, here spot, oper Op, args []ssa.Value) (string, bool) {
	switch {
	case oper == Atomic:
		if cur.mode == stepping && cur.atomic == 0 && !c.ownsText(cur, here) {
			return c.stop(cur, shared, here), true
		}

		return c.runAtomic(cur, here), true
	case oper.isOneOf(Spawn, Close, Send, Receive, Select, ChanLen, Exit):
		return c.execComm(cur, here, oper)
	case oper.isOneOf(Append, Copy, Clear, ReadText):
		return c.execBulk(cur, here, args)
	case oper.isOneOf(MapGet, MapSet, MapLen, MapDelete, MapClear, MapNext, SyncMapNext):
		return c.execMap(cur, here, oper, args)
	case oper == MapClone:
		return c.execClone(cur, here, as[ssa.MakeInterface](args[0]))
	case oper == SpawnDone:
		c.started(args[1], c.pos(here.instr))
	}

	return c.execAddress(cur, here, oper, args[0])
}

// execComm translates an operation on channels, a go statement or the end of the program.
func (c *compiler) execComm(cur *run, here spot, oper Op) (string, bool) {
	pos := c.pos(here.instr)

	if oper == ChanLen && cur.mode != stepping {
		call := as[ssa.Call](here.instr)
		length, _ := c.length(cur, call)

		return c.bind(cur, call, c.fromInt(length)), false
	}

	if oper == Close && cur.atomic > 0 { // of a channel that is never nil or closed twice
		channel := c.operand(cur, as[ssa.Call](here.instr).Call.Args[0], pos)

		return cur.setMem(fmt.Sprintf("[%s EXCEPT !%s.closed = TRUE]", cur.mem, place(channel))), false
	}

	if oper != ChanLen {
		c.onlyInSteps(cur, pos)
	}

	switch inst := here.instr.(type) {
	case *ssa.Go:
		c.evaluate(cur, inst)
	case *ssa.UnOp:
		c.checkType(chanElem(inst.X), pos)
	}

	return c.stop(cur, shared, here), true
}

// execBulk translates an operation on many elements.
func (c *compiler) execBulk(cur *run, here spot, args []ssa.Value) (string, bool) {
	pos := c.pos(here.instr)
	shares := func(arg ssa.Value) bool {
		return !isString(arg.Type()) && spreadOf(arg) == nil && !c.private(arg) && !cur.fresh[c.operand(cur, arg, pos)]
	}

	if cur.mode == stepping && !c.alone && !usesOwnMemory(here.block.Parent()) && slices.ContainsFunc(args, shares) {
		return c.stop(cur, shared, here), true
	}

	text, _ := c.bulk(cur, here.instr)

	return text, false
}

// execAddress translates an operation on what is at addr, if it does anything.
func (c *compiler) execAddress(cur *run, here spot, oper Op, addr ssa.Value) (string, bool) {
	if c.hasOtherStart(addr, here) {
		return "", false
	}

	return c.execAccess(cur, here, oper, addr)
}

// execAccess translates an operation on what is at addr.
func (c *compiler) execAccess(cur *run, here spot, oper Op, addr ssa.Value) (string, bool) {
	instr := here.instr
	pos := c.pos(instr)

	expr := c.operand(cur, addr, pos)
	text := c.nilCheck(cur, here, addr, expr)

	switch inst := instr.(type) {
	case *ssa.UnOp: // a read
		c.checkCopy(inst, pos)

		if cur.mode != stepping || c.hidden(cur, here, addr, expr) {
			return text + c.bind(cur, inst, load(cur.mem, expr, elem(addr.Type()))), false
		}
	case *ssa.Store:
		c.checkCopy(inst.Val, pos)

		if cur.mode != stepping || c.hidden(cur, here, addr, expr) {
			text += c.ownWrite(cur, addr, expr, pos) + c.checkShared(cur, pos, inst.Val.Type(), expr, "1")
			val := c.operand(cur, inst.Val, pos)

			return text + cur.setMem(store(cur.mem, expr, inst.Val.Type(), val)), false
		}
	case *ssa.Call:
		if oper == AtomicLoad && cur.mode != stepping {
			return text + c.bind(cur, inst, at(cur.mem, expr)), false
		}
	}

	c.onlyInSteps(cur, pos)

	return text + c.stop(cur, shared, here), true
}

// hasOtherStart reports whether the initialization of a package stores a value in one of its
// variables, at addr, that has a replacement. That starts with another one.
func (c *compiler) hasOtherStart(addr ssa.Value, here spot) bool {
	global, ok := addr.(*ssa.Global)
	_, stores := here.instr.(*ssa.Store)

	return ok && stores && here.block.Parent() == global.Pkg.Func("init") && c.pkg.variable(global) != global
}

// hidden reports whether no other goroutine can notice a read or write of what is
// at addr, with value expr.
//
// Most replacements of standard packages take care of their own variables. But
// errors.As also writes to the variable that it was given.
func (c *compiler) hidden(cur *run, here spot, addr ssa.Value, expr string) bool {
	if c.alone || c.private(addr) || cur.fresh[expr] {
		return true
	}

	if _, given := addr.(*ssa.Parameter); usesOwnMemory(here.block.Parent()) && !given {
		return true
	}

	global, ok := addr.(*ssa.Global)
	_, reads := here.instr.(*ssa.UnOp)

	return ok && reads && c.pkg.variable(global) != global && c.pkg.embedded[global.Object()] == nil
}

// runAtomic runs the call of an atomic function and goes on after it.
func (c *compiler) runAtomic(cur *run, here spot) string {
	call := as[ssa.Call](here.instr)
	callee, args := c.evaluate(cur, call)

	cur.top().at = here
	if cur.atomic == 0 {
		cur.atomic = len(cur.frames) + 1
	}

	return c.perform(cur, here, &call.Call, callee, args)
}

// started returns the function that WaitGroup.Go starts, and its closure if it
// has one.
func (c *compiler) started(val ssa.Value, pos token.Pos) (*ssa.Function, *ssa.MakeClosure) {
	closure, _ := val.(*ssa.MakeClosure)
	if closure != nil {
		val = closure.Fn
	}

	function, ok := val.(*ssa.Function)
	if !ok {
		c.unsupportedf(pos, "calling WaitGroup.Go with a function that is not known here")
	}

	function = c.pkg.function(function)
	c.needsBody(function, pos)
	c.entered(function, pos)

	return function, closure
}

// crash returns the state after a panic that is not from a panic statement, unless
// the program does not go on.
func (c *compiler) crash(cur *run, here spot, why string) string {
	if cur.mode != stepping {
		return fmt.Sprintf("Assert(FALSE, %q)", PanicError)
	}

	key := here.key(crash)
	key.why = why

	place := c.point(key)
	if c.recovers {
		return c.throw(cur, place, c.runtimePanic(why))
	}

	return fmt.Sprintf("[stack |-> <<[pc |-> %q]>>, mem |-> %s]", place.pc, cur.mem)
}

// crashIf returns text that crashes the program if cond holds. The rest of the step
// must follow it.
func (c *compiler) crashIf(cur *run, here spot, cond, why string) string {
	return fmt.Sprintf("IF %s\nTHEN %s\nELSE ", cond, c.crash(cur, here, why))
}

// must does the same unless cond holds.
func (c *compiler) must(cur *run, here spot, cond, why string) string {
	return c.crashIf(cur, here, "~("+cond+")", why)
}

// nilCheck does the same if the pointer val, with value expr, is nil.
func (c *compiler) nilCheck(cur *run, here spot, val ssa.Value, expr string) string {
	if neverNil(val) || cur.fresh[expr] {
		return ""
	}

	return c.crashIf(cur, here, expr+" = 0", nilPointer)
}

// ownWrite returns text that fails if an invariant writes to memory that it did not
// make. The memory at expr, the value of addr, may be known only to TLC.
func (c *compiler) ownWrite(cur *run, addr ssa.Value, expr string, pos token.Pos) string {
	if ofGlobal(addr) {
		c.onlyInSteps(cur, pos)
	}

	if c.private(addr) {
		return ""
	}

	return cur.ownWriteAt(expr)
}

// ownWriteAt returns text that fails if an invariant writes to memory at addr that it
// did not make. It writes only if all conds hold. The rest of the invariant must follow.
func (r *run) ownWriteAt(addr string, conds ...string) string {
	if r.mode != invariant || r.fresh[addr] {
		return ""
	}

	// What an invariant makes is not in the memory of the state.
	conds = append(conds, "Exists(mem, "+addr+")")

	return fmt.Sprintf("IF %s\nTHEN Assert(FALSE, %q)\nELSE ", strings.Join(conds, " /\\ "), WriteError)
}

// ownWriteTo is ownWriteAt for the elements of a slice.
func (r *run) ownWriteTo(slice string, conds ...string) string {
	if r.fresh[slice] {
		return ""
	}

	return r.ownWriteAt(slice+"[1]", conds...)
}

// ofGlobal reports whether addr is the address of a package variable or a part of it.
func ofGlobal(addr ssa.Value) bool {
	switch node := addr.(type) {
	case *ssa.Global:
		return true
	case *ssa.FieldAddr:
		return ofGlobal(node.X)
	case *ssa.IndexAddr:
		return ofGlobal(node.X)
	default:
		return false
	}
}

// makeClosure makes a function value with the variables that it captures.
func (c *compiler) makeClosure(cur *run, inst *ssa.MakeClosure) string {
	pos := c.pos(inst)

	captured := make([]string, len(inst.Bindings))
	for i, val := range inst.Bindings {
		captured[i] = c.operand(cur, val, pos)
	}

	return c.bind(cur, inst, cur.assemble(c.funcValue(as[ssa.Function](inst.Fn), captured, pos)))
}

// execBox puts a value in an interface, unless that is only for a panic that no
// code can recover the value of.
func (c *compiler) execBox(cur *run, inst *ssa.MakeInterface) string {
	if onlyPanics(inst) && !c.recovers {
		return ""
	}

	return c.bind(cur, inst, c.makeInterface(cur, inst))
}
