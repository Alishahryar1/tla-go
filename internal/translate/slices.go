package translate

import (
	"fmt"
	"go/constant"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A slice is <<address, length, capacity>>, where address is that of its first
// element, and nil is <<0, 0, 0>>. An array is like a struct whose fields are
// its elements.
//
// Go does not say how much capacity append gives a slice that must grow, yet
// that decides which slices share memory later. The model does what Go's runtime
// does on 64-bit machines, so what it finds can really happen. The compiler can
// give more capacity to a slice that never leaves its function.

const nilSlice = "<<0, 0, 0>>"

const sliceOperators = `
Min(a, b) == IF a < b THEN a ELSE b
\* The cells of n zero values.
Zeros(n, zero) == [i \in 1..n * Len(zero) |-> zero[((i - 1) % Len(zero)) + 1]]

\* The sizes in which Go allocates memory.
SizeClasses ==
  <<8, 16, 24, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240, 256, 288, 320,
    352, 384, 416, 448, 480, 512, 576, 640, 704, 768, 896, 1024, 1152, 1280, 1408, 1536, 1792,
    2048, 2304, 2688, 3072, 3200, 3456, 4096, 4864, 5376, 6144, 6528, 6784, 6912, 8192, 9472,
    9728, 10240, 10880, 12288, 13568, 14336, 16384, 18432, 19072, 20480, 21760, 24576, 27264,
    28672, 32768>>
RoundUp(bytes, pointers) ==
  LET header == IF pointers /\ bytes > 512 THEN 8 ELSE 0
      fits(i) == SizeClasses[i] >= bytes + header
  IN IF bytes <= 32760
     THEN SizeClasses[CHOOSE i \in DOMAIN SizeClasses : fits(i) /\ (i = 1 \/ ~fits(i - 1))] - header
     ELSE ((bytes + 8191) \div 8192) * 8192
RECURSIVE GrowLarge(_, _)
GrowLarge(cap, need) ==
  IF cap >= need THEN cap ELSE GrowLarge(cap + ((cap + 768) \div 4), need)
\* The new capacity of a slice for elements of the given number of bytes.
Grow(cap, need, bytes, pointers) ==
  LET n == IF need > 2 * cap THEN need
           ELSE IF cap < 256 THEN 2 * cap ELSE GrowLarge(cap, need)
  IN IF bytes = 0 THEN need ELSE RoundUp(n * bytes, pointers) \div bytes
\* Appends the n elements in cells to s.
AppendTo(m, g, s, n, cells, zero, bytes, pointers) ==
  LET size == Len(zero)
      len == s[2] + n
      cap == Grow(s[3], len, bytes, pointers)
  IN IF len <= s[3]
     THEN [val |-> <<s[1], len, s[3]>>, mem |-> Store(m, s[1] + s[2] * size, cells)]
     ELSE [val |-> <<Free(m, g, cap * size), len, cap>>,
           mem |-> Extend(m, g, Cells(m, s[1], s[2] * size) \o cells \o Zeros(cap - len, zero))]
`

func isSlice(typ types.Type) bool {
	_, ok := typ.Underlying().(*types.Slice)

	return ok
}

func arrayOf(typ types.Type) (*types.Array, bool) {
	array, ok := typ.Underlying().(*types.Array)

	return array, ok
}

// aggregate reports whether a value of type typ is a sequence of cells.
func aggregate(typ types.Type) bool {
	_, isStruct := structOf(typ)
	_, isArray := arrayOf(typ)

	return isStruct || isArray
}

func hasPointers(typ types.Type) bool {
	if inner := atomicElem(typ); inner != nil {
		return hasPointers(inner)
	}

	if structure, ok := structOf(typ); ok {
		for field := range structure.Fields() {
			if hasPointers(field.Type()) {
				return true
			}
		}

		return false
	}

	if array, ok := arrayOf(typ); ok {
		return array.Len() > 0 && hasPointers(array.Elem())
	}

	return !isAny(typ, isNumber, isBool, isMutex, isRWMutex, isOnce)
}

// indexed returns the element type and the TLA+ address of the first element
// and number of elements of expr, a slice or a pointer to an array.
func indexed(typ types.Type, expr string) (types.Type, string, string) {
	if list, ok := typ.Underlying().(*types.Slice); ok {
		return list.Elem(), expr + "[1]", expr + "[2]"
	}

	array, _ := arrayOf(elem(typ))

	return array.Elem(), expr, arrayLen(array)
}

func arrayLen(array *types.Array) string { return strconv.FormatInt(array.Len(), decimal) }

// boundsCheck returns text that crashes unless num, the value of index, is less
// than length. The rest of the step must follow it.
func (c *compiler) boundsCheck(cur *run, here spot, index ssa.Value, num, length string) string {
	size, err := strconv.Atoi(length)
	if err == nil && isBetween(index, 0, int64(size)-1) { // of an array
		return ""
	}

	return c.must(cur, here, fmt.Sprintf("0 <= %s /\\ %s < %s", num, num, length), "index out of range")
}

func (c *compiler) indexAddr(cur *run, here spot, inst *ssa.IndexAddr) string {
	expr, num := c.operand(cur, inst.X, c.pos(inst)), c.count(cur, inst.Index, c.pos(inst))

	var check string
	if isPointer(inst.X.Type()) {
		check = c.nilCheck(cur, here, inst.X, expr)
	}

	elemType, addr, length := indexed(inst.X.Type(), expr)
	check += c.boundsCheck(cur, here, inst.Index, num, length)
	text := c.bind(cur, inst, fmt.Sprintf("%s + %s * %d", addr, num, size(elemType)))
	cur.fresh[cur.top().env[inst]] = cur.fresh[expr]

	return check + text
}

// index translates array[num] where the array is not in memory.
func (c *compiler) index(cur *run, here spot, inst *ssa.Index) string {
	if isString(inst.X.Type()) {
		return c.indexText(cur, here, inst)
	}

	array, ok := arrayOf(inst.X.Type())
	if !ok {
		c.unsupportedf(c.pos(inst), "the [] operator on %s", inst.X.Type())
	}

	c.checkType(inst.Type(), c.pos(inst))
	expr, num := c.operand(cur, inst.X, c.pos(inst)), c.count(cur, inst.Index, c.pos(inst))
	text, first := cur.let("first", fmt.Sprintf("1 + %s * %d", num, size(array.Elem())))

	return c.boundsCheck(cur, here, inst.Index, num, arrayLen(array)) + text +
		c.bind(cur, inst, inside(expr, first, inst.Type()))
}

func (c *compiler) slice(cur *run, here spot, inst *ssa.Slice) string {
	if isString(inst.X.Type()) {
		return c.sliceText(cur, here, inst)
	}

	expr := c.operand(cur, inst.X, c.pos(inst))
	elemType, addr, length := indexed(inst.X.Type(), expr)

	var check string

	capacity, why := expr+"[3]", "slice bounds out of range"
	if isPointer(inst.X.Type()) {
		check, capacity = c.nilCheck(cur, here, inst.X, expr), length
		if array, ok := inst.X.(*ssa.Alloc); ok && array.Comment == "makeslice" {
			why = "makeslice: len out of range"
		}
	}

	bounds := sliceBounds{low: "0", high: length, limit: capacity, valid: ""}
	c.setBounds(cur, inst, &bounds)

	if bounds.valid != "" {
		check += c.must(cur, here, bounds.valid, why)
	}

	text := c.bind(cur, inst, fmt.Sprintf("<<%s + %s * %d, %s - %s, %s - %s>>",
		addr, bounds.low, size(elemType), bounds.high, bounds.low, bounds.limit, bounds.low))
	cur.fresh[cur.top().env[inst]] = cur.fresh[expr]

	return check + text
}

// sliceBounds are those of a slice expression, and when they are valid, if that is
// not known.
type sliceBounds struct{ low, high, limit, valid string }

// setBounds sets the bounds that the slice expression has. The others are given.
func (c *compiler) setBounds(cur *run, inst *ssa.Slice, given *sliceBounds) {
	last := given.limit
	if inst.High == nil {
		last = given.high
	}

	increasing := []string{"0"}

	for _, bound := range [...]struct {
		val  ssa.Value
		text *string
	}{{inst.Low, &given.low}, {inst.High, &given.high}, {inst.Max, &given.limit}} {
		if bound.val != nil {
			*bound.text = c.count(cur, bound.val, c.pos(inst))
			increasing = append(increasing, *bound.text)
		}
	}

	if len(increasing) == 1 {
		return
	}

	conds := make([]string, len(increasing))
	for i, bound := range increasing[1:] {
		conds[i] = increasing[i] + " <= " + bound
	}

	conds[len(conds)-1] = increasing[len(increasing)-1] + " <= " + last
	given.valid = strings.Join(conds, " /\\ ")
}

func (c *compiler) makeSlice(cur *run, here spot, inst *ssa.MakeSlice) string {
	num, capacity := c.count(cur, inst.Len, c.pos(inst)), c.count(cur, inst.Cap, c.pos(inst))

	check := c.must(cur, here, "0 <= "+num, "makeslice: len out of range")
	if inst.Len != inst.Cap {
		check += c.must(cur, here, num+" <= "+capacity, "makeslice: cap out of range")
	}

	elemType := sliceType(inst.Type()).Elem()
	cells := fmt.Sprintf("(%s) * %d", capacity, size(elemType))
	text := c.bind(cur, inst, fmt.Sprintf("<<%s, %s, %s>>", cur.free(cells), num, capacity))
	cur.fresh[cur.top().env[inst]] = true
	text += cur.extend(fmt.Sprintf("Zeros(%s, %s)", capacity, tuple(zeros(elemType))))

	return check + text + c.track(cur, cur.top().env[inst]+"[1]", elemType, capacity)
}

func (c *compiler) sliceToArray(cur *run, here spot, inst *ssa.SliceToArrayPointer) string {
	expr := c.operand(cur, inst.X, c.pos(inst))
	array, _ := arrayOf(elem(inst.Type()))

	return c.must(cur, here, fmt.Sprintf("%d <= %s[2]", array.Len(), expr), "cannot convert slice to a longer array") +
		c.bind(cur, inst, expr+"[1]")
}

// length returns the value of a call of len or cap, if it is supported.
func (c *compiler) length(cur *run, call *ssa.Call) (string, bool) {
	builtin, ok := call.Call.Value.(*ssa.Builtin)
	if !ok || builtin.Name() != builtinLen && builtin.Name() != builtinCap {
		return "", false
	}

	val, isCap := call.Call.Args[0], builtin.Name() == builtinCap
	switch typ := val.Type().Underlying().(type) {
	case *types.Basic:
		return "Len(" + c.operand(cur, val, c.pos(call)) + ")", isString(typ)
	case *types.Slice:
		part := map[bool]string{false: "[2]", true: "[3]"}[isCap]

		return c.operand(cur, val, c.pos(call)) + part, true
	case *types.Array:
		return arrayLen(typ), true
	case *types.Pointer:
		array, _ := arrayOf(typ.Elem())

		return arrayLen(array), true
	case *types.Chan:
		return chanLength(cur.mem, c.operand(cur, val, c.pos(call)), isCap), true
	default:
		return "", false
	}
}

// chanLength returns the length of a channel, or its capacity, which never changes.
func chanLength(mem, channel string, isCap bool) string {
	if isCap {
		return fmt.Sprintf("(IF %s = 0 THEN 0 ELSE %s.cap)", channel, at(mem, channel))
	}

	return fmt.Sprintf("(IF %s = 0 THEN 0 ELSE Len(%s.buf))", channel, at(mem, channel))
}

// bulkOp returns whether call is an append, copy or clear, which work on many
// elements in one step. That hides nothing: another goroutine could only notice
// the parts of it through a data race.
func bulkOp(call *ssa.CallCommon) Op {
	builtin, ok := call.Value.(*ssa.Builtin)
	if !ok {
		return None
	}

	switch name := builtin.Name(); {
	case name == builtinAppend:
		return Append
	case name == builtinCopy:
		return Copy
	case name == builtinClear && isSlice(call.Args[0].Type()):
		return Clear
	default:
		return None
	}
}

// bulk translates an append, copy or clear, and also returns the accesses it
// makes, in terms of its operands.
func (c *compiler) bulk(cur *run, instr ssa.Instruction) (string, []string) {
	if inst, ok := instr.(*ssa.Convert); ok {
		return c.textOfSlice(cur, inst)
	}

	call := as[ssa.Call](instr)
	pos, args := c.pos(call), call.Call.Args

	if function := call.Call.StaticCallee(); function != nil {
		return c.useCells(cur, call, function)
	}

	for _, arg := range args {
		if !isSlice(arg.Type()) && !isString(arg.Type()) {
			c.unsupportedf(pos, "the builtin %s with %s", call.Call.Value.Name(), arg.Type())
		}
	}

	elemType := sliceType(args[0].Type()).Elem()
	c.checkType(elemType, pos)

	target, oper := c.operand(cur, args[0], pos), bulkOp(&call.Call)
	if oper == Append {
		return c.appendTo(cur, call, target, elemType)
	}

	if oper == Copy {
		return c.copyTo(cur, call, target, elemType)
	}

	text := cur.ownWriteTo(target, target+"[2] > 0") + c.checkShared(cur, pos, elemType, target+"[1]", target+"[2]")
	text += cur.setMem(fmt.Sprintf("Store(%s, %s[1], Zeros(%s[2], %s))", cur.mem, target, target, tuple(zeros(elemType))))

	return text, []string{elemAccess(target+"[1]", target+"[2]", elemType, true)}
}

// useCells does so for a call of a replacement that reads or writes all elements of a slice.
func (c *compiler) useCells(cur *run, call *ssa.Call, function *ssa.Function) (string, []string) {
	args, pos := call.Call.Args, c.pos(call)
	target, typ := c.operand(cur, args[0], pos), sliceType(args[0].Type()).Elem()
	accesses := []string{elemAccess(target+"[1]", target+"[2]", typ, !isLook(function))}

	switch {
	case isReflectCall(function, readCellsCall):
		return c.bind(cur, call, fmt.Sprintf("Cells(%s, %s[1], %s[2])", cur.mem, target, target)), accesses
	case isReflectCall(function, writeCellsCall):
		return cur.ownWriteTo(target, target+"[2] > 0") +
			cur.setMem(fmt.Sprintf("Store(%s, %s[1], %s)", cur.mem, target, c.operand(cur, args[1], pos))), accesses
	default:
		return "", accesses
	}
}

// elemAccess returns an access to num elements from addr on.
func elemAccess(addr, num string, typ types.Type, write bool) string {
	return access(addr, fmt.Sprintf("(%s) * %d", num, size(typ)), write, false)
}

func (c *compiler) copyTo(cur *run, call *ssa.Call, target string, typ types.Type) (string, []string) {
	from := c.operand(cur, call.Call.Args[1], c.pos(call))
	if isString(call.Call.Args[1].Type()) {
		return c.copyText(cur, call, target, from)
	}

	num := fmt.Sprintf("Min(%s[2], %s[2])", target, from)
	accesses := []string{elemAccess(target+"[1]", num, typ, true), elemAccess(from+"[1]", num, typ, false)}

	text, num := cur.let("copied", num)
	text += cur.ownWriteTo(target, num+" > 0") + c.checkShared(cur, c.pos(call), typ, target+"[1]", num)
	text += c.bind(cur, call, c.fromInt(num))

	return text + cur.setMem(fmt.Sprintf("Store(%s, %s[1], Cells(%s, %s[1], %s * %d))",
		cur.mem, target, cur.mem, from, num, size(typ))), accesses
}

func (c *compiler) appendTo(cur *run, call *ssa.Call, target string, typ types.Type) (string, []string) {
	num, cells, accesses := c.appended(cur, call, typ)

	accesses = append(accesses, fmt.Sprintf("IF %s[2] + %s <= %s[3] THEN %s ELSE %s", target, num, target,
		access(fmt.Sprintf("%s[1] + %s[2] * %d", target, target, size(typ)),
			fmt.Sprintf("%s * %d", num, size(typ)), true, false),
		access(target+"[1]", fmt.Sprintf("%s[2] * %d", target, size(typ)), false, false)))

	fits := fmt.Sprintf("%s[2] + %s <= %s[3]", target, num, target)
	text := cur.ownWriteTo(target, num+" > 0", fits) +
		c.checkShared(cur, c.pos(call), typ, fmt.Sprintf("%s[1] + %s[2] * %d", target, target, size(typ)), num, fits)

	made, grown := cur.let("grown", fmt.Sprintf("AppendTo(%s, %s, %s, %s, %s, %s, %d, %s)",
		cur.mem, cur.maker, target, num, cells,
		tuple(zeros(typ)), types.SizesFor("gc", "amd64").Sizeof(typ), boolean(hasPointers(typ))))
	text += made + c.bind(cur, call, grown+".val")

	mem := grown + ".mem"
	if kinds := c.uses.clock.cellKinds(typ); c.uses.clock.ages() && cur.mode == stepping && anyKind(kinds) {
		mem = fmt.Sprintf("IF %s[2] + %s <= %s[3] THEN %s.mem ELSE Track(%s.mem, %s.val[1], %s, %s.val[3])",
			target, num, target, grown, grown, grown, layout(kinds), grown)
	}

	return text + cur.setMem(mem), accesses
}

// appended returns the number of elements that an append adds, their cells, and the
// accesses that it takes to read them.
func (c *compiler) appended(cur *run, call *ssa.Call, typ types.Type) (string, string, []string) {
	arg, pos := call.Call.Args[1], c.pos(call)

	if vals := spreadOf(arg); vals != nil {
		cells := make([]string, len(vals))
		for i, val := range vals {
			cells[i] = c.operand(cur, val, pos)
		}

		if aggregate(typ) {
			return strconv.Itoa(len(vals)), strings.Join(cells, " \\o "), nil
		}

		return strconv.Itoa(len(vals)), tuple(cells), nil
	}

	from := c.operand(cur, arg, pos)
	if isString(arg.Type()) {
		return "Len(" + from + ")", c.text("Bytes(%s)", from), nil
	}

	num := from + "[2]"

	return num, fmt.Sprintf("Cells(%s, %s[1], %s * %d)", cur.mem, from, num, size(typ)),
		[]string{elemAccess(from+"[1]", num, typ, false)}
}

// The compiler turns append(s, x, y) into append(s, tmp[:]...), where tmp is a
// new array that holds x and y. An array in memory that nobody reads again only
// makes more states, so the model takes the values themselves and leaves out
// all instructions that deal with the array. The same goes for the functions of fmt.

// spreadOf returns x and y if val is such a tmp[:].
func spreadOf(val ssa.Value) []ssa.Value {
	sliced, isSliced := val.(*ssa.Slice)
	if !isSliced {
		return nil
	}

	array, isAlloc := sliced.X.(*ssa.Alloc)
	if !isAlloc || !isSpread(array) {
		return nil
	}

	for _, use := range *sliced.Referrers() {
		if !spreads(use, val) {
			return nil
		}
	}

	typ, _ := arrayOf(elem(array.Type()))
	vals := make([]ssa.Value, typ.Len())

	for _, use := range *array.Referrers() {
		if use == sliced {
			continue
		}

		index, store := elemStore(use)
		if store == nil {
			return nil
		}

		vals[index] = store.Val
	}

	if slices.Contains(vals, nil) {
		return nil
	}

	return vals
}

// elemStore returns the index of the element of an array that use sets and the
// instruction that does so, or nil if use does anything else.
func elemStore(use ssa.Instruction) (int64, *ssa.Store) {
	addr, isAddr := use.(*ssa.IndexAddr)
	if !isAddr || len(*addr.Referrers()) != 1 {
		return 0, nil
	}

	store, isStore := (*addr.Referrers())[0].(*ssa.Store)
	known, isConst := addr.Index.(*ssa.Const)

	if !isStore || !isConst || store.Addr != addr {
		return 0, nil
	}

	index, _ := constant.Int64Val(known.Value)

	return index, store
}

// isSpread reports whether the compiler made the array for a variadic call.
func isSpread(array *ssa.Alloc) bool { return array.Comment == "varargs" }

// spreads reports whether use passes val, a tmp[:], to append or a function of fmt.
func spreads(use ssa.Instruction, val ssa.Value) bool {
	if call, ok := use.(ssa.CallInstruction); ok {
		if _, ok := formatIn(call.Common()); ok {
			return true
		}
	}

	call, ok := use.(*ssa.Call)

	return ok && bulkOp(&call.Call) == Append && call.Call.Args[0] != val
}

// leftOut reports whether instr deals with an array that the model leaves out, or with
// the terminal.
func leftOut(instr ssa.Instruction) bool {
	if onlyPrints(instr) {
		return true
	}

	val, _ := instr.(ssa.Value)
	if store, ok := instr.(*ssa.Store); ok {
		val = store.Addr
	}

	if addr, ok := val.(*ssa.IndexAddr); ok {
		val = addr.X
	}

	if array, ok := val.(*ssa.Alloc); ok && isSpread(array) {
		for _, use := range *array.Referrers() {
			if sliced, ok := use.(*ssa.Slice); ok {
				val = sliced
			}
		}
	}

	return val != nil && spreadOf(val) != nil
}

// operands returns the values that instr needs in the model.
func operands(instr ssa.Instruction) []ssa.Value {
	if leftOut(instr) {
		return nil
	}

	var vals []ssa.Value
	if next, ok := instr.(*ssa.Next); ok && next.IsString {
		vals = append(vals, rangeOf(next).X)
	}

	for _, operand := range instr.Operands(nil) {
		if *operand == nil || isTerminal(*operand) {
			continue
		}

		if spread := spreadOf(*operand); spread != nil {
			vals = append(vals, spread...)
		} else {
			vals = append(vals, *operand)
		}
	}

	return vals
}
