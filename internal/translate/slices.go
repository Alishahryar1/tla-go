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
Cells(m, addr, n) == IF n = 0 THEN <<>> ELSE SubSeq(m, addr, addr + n - 1)
\* The cells of n zero values.
Zeros(n, zero) == [i \in 1..n * Len(zero) |-> zero[((i - 1) % Len(zero)) + 1]]

\* The sizes in which Go allocates memory.
SizeClasses == <<8, 16, 24, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240, 256, 288, 320, 352, 384, 416, 448, 480, 512, 576, 640, 704, 768, 896, 1024, 1152, 1280, 1408, 1536, 1792, 2048, 2304, 2688, 3072, 3200, 3456, 4096, 4864, 5376, 6144, 6528, 6784, 6912, 8192, 9472, 9728, 10240, 10880, 12288, 13568, 14336, 16384, 18432, 19072, 20480, 21760, 24576, 27264, 28672, 32768>>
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
AppendTo(m, s, n, cells, zero, bytes, pointers) ==
  LET size == Len(zero)
      len == s[2] + n
      cap == Grow(s[3], len, bytes, pointers)
  IN IF len <= s[3]
     THEN [val |-> <<s[1], len, s[3]>>, mem |-> Store(m, s[1] + s[2] * size, cells)]
     ELSE [val |-> <<Len(m) + 1, len, cap>>,
           mem |-> m \o Cells(m, s[1], s[2] * size) \o cells \o Zeros(cap - len, zero)]
`

func isSlice(t types.Type) bool {
	_, ok := t.Underlying().(*types.Slice)
	return ok
}

func arrayOf(t types.Type) (*types.Array, bool) {
	a, ok := t.Underlying().(*types.Array)
	return a, ok
}

// aggregate reports whether a value of type t is a sequence of cells.
func aggregate(t types.Type) bool {
	_, isStruct := structOf(t)
	_, isArray := arrayOf(t)
	return isStruct || isArray
}

func hasPointers(t types.Type) bool {
	if e := atomicElem(t); e != nil {
		return hasPointers(e)
	}
	if st, ok := structOf(t); ok {
		for f := range st.Fields() {
			if hasPointers(f.Type()) {
				return true
			}
		}
		return false
	}
	if a, ok := arrayOf(t); ok {
		return a.Len() > 0 && hasPointers(a.Elem())
	}
	return !isNumber(t) && !isBool(t) && !isMutex(t) && !isRWMutex(t) && !isOnce(t)
}

// indexed returns the element type and the TLA+ address of the first element
// and number of elements of x, a slice or a pointer to an array.
func indexed(t types.Type, x string) (elemType types.Type, addr, length string) {
	if s, ok := t.Underlying().(*types.Slice); ok {
		return s.Elem(), x + "[1]", x + "[2]"
	}
	a, _ := arrayOf(elem(t))
	return a.Elem(), x, fmt.Sprint(a.Len())
}

// must returns text that crashes unless cond holds. The rest of the step must
// follow it.
func (c *compiler) must(r *run, b *ssa.BasicBlock, i int, cond, why string) string {
	return fmt.Sprintf("IF ~(%s)\nTHEN %s\nELSE ", cond, c.crash(r, b, i, nil, why))
}

func (c *compiler) boundsCheck(r *run, b *ssa.BasicBlock, i int, index ssa.Value, n, length string) string {
	if size, err := strconv.ParseInt(length, 10, 64); err == nil && isBetween(index, 0, size-1) { // of an array
		return ""
	}
	return c.must(r, b, i, fmt.Sprintf("0 <= %s /\\ %s < %s", n, n, length), "index out of range")
}

func (c *compiler) indexAddr(r *run, b *ssa.BasicBlock, i int, in *ssa.IndexAddr) string {
	x, n := c.operand(r, in.X, c.pos(in)), c.count(r, in.Index, c.pos(in))
	var check string
	if isPointer(in.X.Type()) {
		check = c.nilCheck(r, b, i, nil, in.X, x)
	}
	elemType, addr, length := indexed(in.X.Type(), x)
	check += c.boundsCheck(r, b, i, in.Index, n, length)
	text := c.bind(r, r.top(), in, fmt.Sprintf("%s + %s * %d", addr, n, size(elemType)))
	r.fresh[r.top().env[in]] = r.fresh[x]
	return check + text
}

// index translates x[n] where x is an array that is not in memory.
func (c *compiler) index(r *run, b *ssa.BasicBlock, i int, in *ssa.Index) string {
	a, ok := arrayOf(in.X.Type())
	if !ok {
		c.unsupported(c.pos(in), "the [] operator on %s", in.X.Type())
	}
	c.checkType(in.Type(), c.pos(in))
	x, n := c.operand(r, in.X, c.pos(in)), c.count(r, in.Index, c.pos(in))
	text, first := r.let("first", fmt.Sprintf("1 + %s * %d", n, size(a.Elem())))
	return c.boundsCheck(r, b, i, in.Index, n, fmt.Sprint(a.Len())) + text +
		c.bind(r, r.top(), in, load(x, first, in.Type()))
}

func (c *compiler) slice(r *run, b *ssa.BasicBlock, i int, in *ssa.Slice) string {
	if isString(in.X.Type()) {
		c.unsupported(c.pos(in), "the [:] operator on %s", in.X.Type())
	}
	x := c.operand(r, in.X, c.pos(in))
	elemType, addr, length := indexed(in.X.Type(), x)
	capacity, check, why := length, "", "slice bounds out of range"
	if isPointer(in.X.Type()) {
		check = c.nilCheck(r, b, i, nil, in.X, x)
		if a, ok := in.X.(*ssa.Alloc); ok && a.Comment == "makeslice" {
			why = "makeslice: len out of range"
		}
	} else {
		capacity = x + "[3]"
	}
	low, high, limit := "0", length, capacity
	bounds := []string{"0"} // which must not decrease
	for _, v := range []struct {
		val  ssa.Value
		text *string
	}{{in.Low, &low}, {in.High, &high}, {in.Max, &limit}} {
		if v.val != nil {
			*v.text = c.count(r, v.val, c.pos(in))
			bounds = append(bounds, *v.text)
		}
	}
	if len(bounds) > 1 {
		if in.High == nil {
			bounds = append(bounds, length)
		} else {
			bounds = append(bounds, capacity)
		}
		var conds []string
		for k := range bounds[1:] {
			conds = append(conds, bounds[k]+" <= "+bounds[k+1])
		}
		check += c.must(r, b, i, strings.Join(conds, " /\\ "), why)
	}
	text := c.bind(r, r.top(), in, fmt.Sprintf("<<%s + %s * %d, %s - %s, %s - %s>>",
		addr, low, size(elemType), high, low, limit, low))
	r.fresh[r.top().env[in]] = r.fresh[x]
	return check + text
}

func (c *compiler) makeSlice(r *run, b *ssa.BasicBlock, i int, in *ssa.MakeSlice) string {
	n, capacity := c.count(r, in.Len, c.pos(in)), c.count(r, in.Cap, c.pos(in))
	check := c.must(r, b, i, "0 <= "+n, "makeslice: len out of range")
	if in.Len != in.Cap {
		check += c.must(r, b, i, n+" <= "+capacity, "makeslice: cap out of range")
	}
	text := c.bind(r, r.top(), in, fmt.Sprintf("<<Len(%s) + 1, %s, %s>>", r.mem, n, capacity))
	r.fresh[r.top().env[in]] = true
	elemType := in.Type().Underlying().(*types.Slice).Elem()
	text += r.setMem(fmt.Sprintf("%s \\o Zeros(%s, %s)", r.mem, capacity, tuple(zeros(elemType))))
	return check + text + c.track(r, r.top().env[in]+"[1]", elemType, capacity)
}

func (c *compiler) sliceToArray(r *run, b *ssa.BasicBlock, i int, in *ssa.SliceToArrayPointer) string {
	x := c.operand(r, in.X, c.pos(in))
	a, _ := arrayOf(elem(in.Type()))
	return c.must(r, b, i, fmt.Sprintf("%d <= %s[2]", a.Len(), x), "cannot convert slice to a longer array") +
		c.bind(r, r.top(), in, x+"[1]")
}

// length returns the value of len(x) or cap(x), if it is supported.
func (c *compiler) length(r *run, in *ssa.Call) (string, bool) {
	b, ok := in.Call.Value.(*ssa.Builtin)
	if !ok || b.Name() != "len" && b.Name() != "cap" {
		return "", false
	}
	x := in.Call.Args[0]
	switch t := x.Type().Underlying().(type) {
	case *types.Slice:
		return c.operand(r, x, c.pos(in)) + map[string]string{"len": "[2]", "cap": "[3]"}[b.Name()], true
	case *types.Array:
		return fmt.Sprint(t.Len()), true
	case *types.Pointer:
		a, _ := arrayOf(t.Elem())
		return fmt.Sprint(a.Len()), true
	case *types.Chan:
		ch := c.operand(r, x, c.pos(in))
		if b.Name() == "cap" { // which never changes
			return fmt.Sprintf("(IF %s = 0 THEN 0 ELSE %s[%s].cap)", ch, r.mem, ch), true
		}
		return fmt.Sprintf("(IF %s = 0 THEN 0 ELSE Len(%s[%s].buf))", ch, r.mem, ch), true
	}
	return "", false
}

// bulkOp returns whether call is an append, copy or clear, which work on many
// elements in one step. That hides nothing: another goroutine could only notice
// the parts of it through a data race.
func bulkOp(call *ssa.CallCommon) Op {
	if b, ok := call.Value.(*ssa.Builtin); ok {
		switch {
		case b.Name() == "append":
			return Append
		case b.Name() == "copy":
			return Copy
		case b.Name() == "clear" && isSlice(call.Args[0].Type()):
			return Clear
		}
	}
	return None
}

// bulk translates an append, copy or clear, and also returns the accesses it
// makes, in terms of its operands.
func (c *compiler) bulk(r *run, in *ssa.Call) (text string, accesses []string) {
	pos := c.pos(in)
	args := in.Call.Args
	for _, a := range args {
		if !isSlice(a.Type()) {
			c.unsupported(pos, "the builtin %s with %s", in.Call.Value.Name(), a.Type())
		}
	}
	elemType := args[0].Type().Underlying().(*types.Slice).Elem()
	c.checkType(elemType, pos)
	k, zero := size(elemType), tuple(zeros(elemType))
	add := func(addr, n string, write bool) {
		accesses = append(accesses, access(addr, fmt.Sprintf("(%s) * %d", n, k), write, false))
	}
	s := c.operand(r, args[0], pos)
	switch bulkOp(&in.Call) {
	case Append:
		var n, cells string
		if vals := spreadOf(args[1]); vals != nil {
			n = fmt.Sprint(len(vals))
			var parts []string
			for _, v := range vals {
				parts = append(parts, c.operand(r, v, pos))
			}
			if cells = tuple(parts); aggregate(elemType) {
				cells = strings.Join(parts, " \\o ")
			}
		} else {
			t := c.operand(r, args[1], pos)
			n, cells = t+"[2]", fmt.Sprintf("Cells(%s, %s[1], %s[2] * %d)", r.mem, t, t, k)
			add(t+"[1]", n, false)
		}
		accesses = append(accesses, fmt.Sprintf("IF %s[2] + %s <= %s[3] THEN %s ELSE %s", s, n, s,
			access(fmt.Sprintf("%s[1] + %s[2] * %d", s, s, k), fmt.Sprintf("%s * %d", n, k), true, false),
			access(s+"[1]", fmt.Sprintf("%s[2] * %d", s, k), false, false)))
		bytes := types.SizesFor("gc", "amd64").Sizeof(elemType)
		var grown string
		text, grown = r.let("grown", fmt.Sprintf("AppendTo(%s, %s, %s, %s, %s, %d, %s)", r.mem, s, n, cells, zero,
			bytes, strings.ToUpper(fmt.Sprint(hasPointers(elemType)))))
		text += c.bind(r, r.top(), in, grown+".val")
		mem := grown + ".mem"
		if kinds := c.uses.clock.cellKinds(elemType); c.uses.clock.ages() && anyKind(kinds) {
			mem = fmt.Sprintf("IF %s[2] + %s <= %s[3] THEN %s.mem ELSE Track(%s.mem, %s.val[1], %s, %s.val[3])",
				s, n, s, grown, grown, grown, layout(kinds), grown)
		}
		return text + r.setMem(mem), accesses
	case Copy:
		from := c.operand(r, args[1], pos)
		n := fmt.Sprintf("Min(%s[2], %s[2])", s, from)
		add(s+"[1]", n, true)
		add(from+"[1]", n, false)
		text, n = r.let("copied", n)
		text += c.bind(r, r.top(), in, c.fromInt(n))
		return text + r.setMem(fmt.Sprintf("Store(%s, %s[1], Cells(%s, %s[1], %s * %d))",
			r.mem, s, r.mem, from, n, k)), accesses
	default: // Clear
		add(s+"[1]", s+"[2]", true)
		return r.setMem(fmt.Sprintf("Store(%s, %s[1], Zeros(%s[2], %s))", r.mem, s, s, zero)), accesses
	}
}

// The compiler turns append(s, x, y) into append(s, tmp[:]...), where tmp is a
// new array that holds x and y. An array in memory that nobody reads again only
// makes more states, so the model takes the values themselves and leaves out
// all instructions that deal with the array. The same goes for fmt.Sprintf.

// spreadOf returns x and y if v is such a tmp[:].
func spreadOf(v ssa.Value) []ssa.Value {
	s, ok := v.(*ssa.Slice)
	if !ok {
		return nil
	}
	array, ok := s.X.(*ssa.Alloc)
	if !ok || array.Comment != "varargs" {
		return nil
	}
	for _, use := range *s.Referrers() {
		if call, ok := use.(*ssa.Call); !ok || bulkOp(&call.Call) != Append && !isFormat(&call.Call) || call.Call.Args[0] == v {
			return nil
		}
	}
	a, _ := arrayOf(elem(array.Type()))
	vals := make([]ssa.Value, a.Len())
	for _, use := range *array.Referrers() {
		if use == s {
			continue
		}
		addr, ok := use.(*ssa.IndexAddr)
		if !ok || len(*addr.Referrers()) != 1 {
			return nil
		}
		k, isConst := addr.Index.(*ssa.Const)
		store, isStore := (*addr.Referrers())[0].(*ssa.Store)
		if !isConst || !isStore || store.Addr != addr {
			return nil
		}
		n, _ := constant.Int64Val(k.Value)
		vals[n] = store.Val
	}
	if slices.Contains(vals, nil) {
		return nil
	}
	return vals
}

// leftOut reports whether instr deals with an array that the model leaves out.
func leftOut(instr ssa.Instruction) bool {
	v, _ := instr.(ssa.Value)
	if store, ok := instr.(*ssa.Store); ok {
		v = store.Addr
	}
	if addr, ok := v.(*ssa.IndexAddr); ok {
		v = addr.X
	}
	if array, ok := v.(*ssa.Alloc); ok && array.Comment == "varargs" {
		for _, use := range *array.Referrers() {
			if s, ok := use.(*ssa.Slice); ok {
				v = s
			}
		}
	}
	return v != nil && spreadOf(v) != nil
}

// operands returns the values that instr needs in the model.
func operands(instr ssa.Instruction) []ssa.Value {
	if leftOut(instr) {
		return nil
	}
	var vals []ssa.Value
	for _, op := range instr.Operands(nil) {
		if *op == nil {
			continue
		}
		if spread := spreadOf(*op); spread != nil {
			vals = append(vals, spread...)
		} else {
			vals = append(vals, *op)
		}
	}
	return vals
}
