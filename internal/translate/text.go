package translate

import (
	"fmt"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A string of Go is a string of TLA+ with one character for each byte, so that Len,
// SubSeq and \o do the same as in Go. TLC keeps every string only once, which makes
// comparing them fast. Printable ASCII stands for itself, and the character for any
// other byte is byteBase further on, since TLA+ has no way to write all of the first
// 256. TLC tells states apart by the low 8 bits of a character, which are the byte.
const (
	byteBase = 0x100
	lowBits  = 0xff
)

const (
	firstPrintable = ' '
	lastPrintable  = '~'
)

// charOf returns the character that stands for a byte.
func charOf(b byte) rune {
	if b < firstPrintable || b > lastPrintable {
		return byteBase + rune(b)
	}

	return rune(b)
}

// quote returns s as a string of TLA+.
func quote(s string) string {
	var out strings.Builder

	out.WriteByte('"')

	for _, b := range []byte(s) {
		if b == '\\' || b == '"' {
			out.WriteByte('\\')
		}

		out.WriteRune(charOf(b))
	}

	out.WriteByte('"')

	return out.String()
}

// unquote undoes quote, given the value of the string of TLA+.
func unquote(s string) string {
	out := make([]byte, 0, len(s))
	for _, char := range s {
		out = append(out, byte(char&lowBits))
	}

	return string(out)
}

// textOperators returns the operators for the bytes and runes of strings.
func textOperators() string {
	all := make([]byte, byteBase)
	for i := range all {
		all[i] = byte(i)
	}

	return "AllBytes == " + quote(string(all)) + textRules
}

const textRules = `
ByteText == [b \in 0..255 |-> SubSeq(AllBytes, b + 1, b + 1)]
ByteCode == [c \in {ByteText[b] : b \in 0..255} |-> CHOOSE b \in 0..255 : ByteText[b] = c]
ByteAt(s, i) == ByteCode[SubSeq(s, i + 1, i + 1)]
Bytes(s) == [i \in 1..Len(s) |-> ByteAt(s, i - 1)]
\* The position of the first byte in which two strings differ, from i on.
RECURSIVE FirstDifference(_, _, _)
FirstDifference(s, t, i) ==
  IF i < Len(s) /\ i < Len(t) /\ SubSeq(s, i + 1, i + 1) = SubSeq(t, i + 1, i + 1)
  THEN FirstDifference(s, t, i + 1) ELSE i
TextLess(s, t) ==
  LET i == FirstDifference(s, t, 0) IN i < Len(t) /\ (i = Len(s) \/ ByteAt(s, i) < ByteAt(t, i))
\* The rune at i and the number of its bytes. Those that are not UTF-8 count one by one.
RuneAt(s, i) ==
  LET a == ByteAt(s, i)
      in(k, low, high) == i + k < Len(s) /\ ByteAt(s, i + k) \in low..high
      rest(k) == ByteAt(s, i + k) - 128
  IN IF a < 128 THEN <<a, 1>>
     ELSE IF a \in 194..223 /\ in(1, 128, 191) THEN <<(a - 192) * 64 + rest(1), 2>>
     ELSE IF a \in 224..239 /\ in(1, IF a = 224 THEN 160 ELSE 128, IF a = 237 THEN 159 ELSE 191) /\ in(2, 128, 191)
     THEN <<(a - 224) * 4096 + rest(1) * 64 + rest(2), 3>>
     ELSE IF a \in 240..244 /\ in(1, IF a = 240 THEN 144 ELSE 128, IF a = 244 THEN 143 ELSE 191)
             /\ in(2, 128, 191) /\ in(3, 128, 191)
     THEN <<(a - 240) * 262144 + rest(1) * 4096 + rest(2) * 64 + rest(3), 4>>
     ELSE <<65533, 1>>
RECURSIVE RunesFrom(_, _)
RunesFrom(s, i) ==
  IF i >= Len(s) THEN <<>> ELSE LET r == RuneAt(s, i) IN <<r[1]>> \o RunesFrom(s, i + r[2])
RuneText(r) ==
  IF r < 0 \/ r > 1114111 \/ r \in 55296..57343 THEN ByteText[239] \o ByteText[191] \o ByteText[189]
  ELSE IF r < 128 THEN ByteText[r]
  ELSE IF r < 2048 THEN ByteText[192 + (r \div 64)] \o ByteText[128 + (r % 64)]
  ELSE IF r < 65536
  THEN ByteText[224 + (r \div 4096)] \o ByteText[128 + ((r \div 64) % 64)] \o ByteText[128 + (r % 64)]
  ELSE ByteText[240 + (r \div 262144)] \o ByteText[128 + ((r \div 4096) % 64)]
       \o ByteText[128 + ((r \div 64) % 64)] \o ByteText[128 + (r % 64)]
\* The texts from low to high, one after the other.
RECURSIVE JoinTexts(_, _, _)
JoinTexts(texts, low, high) ==
  IF low > high THEN ""
  ELSE IF low = high THEN texts[low]
  ELSE LET mid == (low + high) \div 2 IN JoinTexts(texts, low, mid) \o JoinTexts(texts, mid + 1, high)
TextOf(cells, text(_)) == JoinTexts([i \in DOMAIN cells |-> text(cells[i])], 1, Len(cells))
TextOfBytes(cells) == TextOf(cells, LAMBDA b : ByteText[b])
\* The capacity of a new slice for n elements of the given number of bytes.
TextCapacity(n, bytes) == IF n = 0 THEN 0 ELSE RoundUp(n * bytes, FALSE) \div bytes
`

// text notes that the module needs textOperators, and returns a formatted use of one.
func (c *compiler) text(format string, args ...any) string {
	c.uses.texts = true

	return fmt.Sprintf(format, args...)
}

// textElem returns the type of the elements if typ is a slice of bytes or runes.
func textElem(typ types.Type) (types.Type, bool) {
	if !isSlice(typ) {
		return nil, false
	}

	elemType := sliceType(typ).Elem()

	return elemType, isBasic(elemType, types.IsInteger)
}

// isTextOfSlice reports whether inst makes a string from a slice, which reads memory.
func isTextOfSlice(inst *ssa.Convert) bool { return isString(inst.Type()) && isSlice(inst.X.Type()) }

// convertText translates a conversion to or from a string, except from a slice.
func (c *compiler) convertText(cur *run, inst *ssa.Convert) (string, bool) {
	from, target, pos := inst.X.Type(), inst.Type(), c.pos(inst)

	if isUnsafePointer(from) && isInt(target) && inPackage(inst.Parent(), pathFmt) {
		return c.showAddress(cur, inst), true
	}

	if isString(target) && isInt(from) {
		text := c.text("RuneText(%s)", c.toInt(c.operand(cur, inst.X, pos), from))

		return c.bind(cur, inst, text), true
	}

	elemType, ok := textElem(target)
	if !ok || !isString(from) {
		return "", false
	}

	cells := c.text("Bytes(%s)", c.operand(cur, inst.X, pos))
	if !isByte(elemType) {
		cells = c.text("RunesFrom(%s, 0)", c.operand(cur, inst.X, pos))
		if c.wide(elemType) {
			cells = fmt.Sprintf("LET runes == %s IN [i \\in DOMAIN runes |-> Wide(runes[i])]", cells)
		}
	}

	text, cells := cur.let("cells", cells)
	capacity := c.text("TextCapacity(Len(%s), %d)", cells, types.SizesFor("gc", "amd64").Sizeof(elemType))
	full, capacity := cur.let("capacity", capacity)
	text += full + c.bind(cur, inst, fmt.Sprintf("<<%s, Len(%s), %s>>", cur.free(capacity), cells, capacity))
	slice := cur.top().env[inst]
	cur.fresh[slice] = true

	return text + cur.extend(fmt.Sprintf("%s \\o Zeros(%s[3] - %s[2], <<%s>>)",
		cells, slice, slice, zeroValue(elemType))), true
}

func isByte(typ types.Type) bool {
	basic, ok := typ.Underlying().(*types.Basic)

	return ok && basic.Kind() == types.Uint8
}

// textOfSlice translates the conversion of a slice to a string. It also returns the
// accesses to memory.
func (c *compiler) textOfSlice(cur *run, inst *ssa.Convert) (string, []string) {
	from, elemType := c.operand(cur, inst.X, c.pos(inst)), sliceType(inst.X.Type()).Elem()
	cells := fmt.Sprintf("Cells(%s, %s[1], %s[2])", cur.mem, from, from)

	text := c.text("TextOfBytes(%s)", cells)
	if !isByte(elemType) {
		text = c.text("TextOf(%s, LAMBDA r : RuneText(%s))", cells, c.toInt("r", elemType))
	}

	return c.bind(cur, inst, text), []string{elemAccess(from+"[1]", from+"[2]", elemType, false)}
}

// indexText translates s[i] for a string.
func (c *compiler) indexText(cur *run, here spot, inst *ssa.Index) string {
	text, num := c.operand(cur, inst.X, c.pos(inst)), c.count(cur, inst.Index, c.pos(inst))

	return c.must(cur, here, fmt.Sprintf("0 <= %s /\\ %s < Len(%s)", num, num, text), "index out of range") +
		c.bind(cur, inst, c.text("ByteAt(%s, %s)", text, num))
}

// sliceText translates s[i:j] for a string.
func (c *compiler) sliceText(cur *run, here spot, inst *ssa.Slice) string {
	text := c.operand(cur, inst.X, c.pos(inst))
	length := "Len(" + text + ")"

	bounds := sliceBounds{low: "0", high: length, limit: length, valid: ""}
	c.setBounds(cur, inst, &bounds)

	var check string
	if bounds.valid != "" {
		check = c.must(cur, here, bounds.valid, "slice bounds out of range")
	}

	return check + c.bind(cur, inst, fmt.Sprintf("SubSeq(%s, %s + 1, %s)", text, bounds.low, bounds.high))
}

// A loop over a string is the position of its next rune. That is a local value, but
// each ssa.Next changes it.

func overText(loop *ssa.Range) bool { return isString(loop.X.Type()) }

// nextRune translates the step of a loop over a string to its next rune.
func (c *compiler) nextRune(cur *run, next *ssa.Next) string {
	loop, env := rangeOf(next), cur.top().env
	text, start := c.operand(cur, loop.X, c.pos(next)), env[loop]

	found, char := cur.let("rune", c.text("IF %s < Len(%s) THEN RuneAt(%s, %s) ELSE <<0, 0>>", start, text, text, start))
	found += c.bind(cur, next, fmt.Sprintf("<<%s < Len(%s), %s, %s>>",
		start, text, c.fromInt(start), c.fromInt(char+"[1]")))
	moved, end := cur.let(c.name(loop), fmt.Sprintf("%s + %s[2]", start, char))
	env[loop] = end

	return found + moved
}

// textLoops returns the loops over strings that have begun before block, the start
// of another loop or of theirs, in order.
func textLoops(current *frame, block *ssa.BasicBlock) []ssa.Value {
	var loops []ssa.Value

	for val := range current.env {
		loop, ok := val.(*ssa.Range)
		if ok && overText(loop) && loop.Block() != block && loop.Block().Dominates(block) {
			loops = append(loops, val)
		}
	}

	slices.SortFunc(loops, compareValues)

	return loops
}

// copyText translates copy(target, from) for a string. It also returns the accesses
// to memory.
func (c *compiler) copyText(cur *run, call *ssa.Call, target, from string) (string, []string) {
	num := fmt.Sprintf("Min(%s[2], Len(%s))", target, from)
	accesses := []string{access(target+"[1]", num, true, false)}

	text, num := cur.let("copied", num)
	text += cur.ownWriteTo(target, num+" > 0") +
		c.checkShared(cur, c.pos(call), types.Typ[types.Byte], target+"[1]", num)
	text += c.bind(cur, call, c.fromInt(num))

	return text + cur.setMem(c.text("Store(%s, %s[1], Bytes(SubSeq(%s, 1, %s)))", cur.mem, target, from, num)), accesses
}

// textRules returns textOperators if the module uses them.
func (u *usage) textRules() string {
	if !u.texts {
		return ""
	}

	return textOperators()
}
