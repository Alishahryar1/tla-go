package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A composite literal is an allocation, and then a store for each of its parts. TLC would copy
// memory for every one of these. So a run holds new variables back until something else needs
// memory, and until then the stores only change what they start with. A variable that nothing
// uses after that is never in memory. Those are common, as Go builds the elements of an array
// in variables of their own.

// maxHeld is how many cells a variable can have to be held back.
const maxHeld = 1 << 14

// notWritten is the name of memory while variables are held back. The module does not define
// it, so TLC would not take a module whose code uses memory before they are in there.
const notWritten = "memWithoutVariables"

// held is a variable that is not in memory yet.
type held struct {
	made  *ssa.Alloc
	name  string   // its address, which has no definition yet
	cells []string // as of now, or "" for those that are still zero
}

// slot is a place in a variable that this step has made.
type slot struct {
	name   string // the address of the variable
	offset int
}

// hold translates instr if it makes a variable that can be held back, or if it only uses such
// variables.
func (c *compiler) hold(cur *run, instr ssa.Instruction) (string, bool) {
	if cur.unnamed {
		return "", false
	}

	switch inst := instr.(type) {
	case *ssa.Alloc:
		return "", c.holdNew(cur, inst)
	case *ssa.FieldAddr:
		return "", cur.holdPart(inst, inst.X, offset(fieldsOf(elem(inst.X.Type())), inst.Field))
	case *ssa.IndexAddr:
		return "", cur.holdElem(inst)
	case *ssa.Store:
		return "", c.holdStore(cur, inst)
	case *ssa.UnOp:
		return c.holdLoad(cur, inst)
	case *ssa.DebugRef:
		return "", true
	default:
		return "", false
	}
}

// holdNew holds the variable back that inst makes.
func (c *compiler) holdNew(cur *run, inst *ssa.Alloc) bool {
	typ := elem(inst.Type())

	count := size(typ)
	if count == 0 || count > maxHeld || c.tracks(cur, c.uses.clock.cellKinds(typ)) {
		return false
	}

	name := cur.newName(c.name(inst))
	cur.top().env[inst], cur.fresh[name], cur.slots[name] = name, true, slot{name, 0}

	if len(cur.held) == 0 {
		cur.written, cur.mem = cur.mem, notWritten
	}

	cur.held = append(cur.held, held{made: inst, name: name, cells: make([]string, count)})

	return true
}

// holdPart gives inst the address of a part of the variable at base, if this step has made that.
func (r *run) holdPart(inst, base ssa.Value, offset int) bool {
	whole, isNew := r.slots[r.top().env[base]]
	if !isNew {
		return false
	}

	part, addr := slot{whole.name, whole.offset + offset}, whole.name
	if part.offset > 0 {
		addr = fmt.Sprintf("(%s + %d)", part.name, part.offset)
	}

	r.top().env[inst], r.fresh[addr], r.slots[addr] = addr, true, part

	return true
}

// holdElem gives inst the address of an element of an array that this step has made.
func (r *run) holdElem(inst *ssa.IndexAddr) bool {
	index, isConst := inst.Index.(*ssa.Const)
	if !isConst || !isPointer(inst.X.Type()) {
		return false
	}

	array, _ := arrayOf(elem(inst.X.Type()))

	return isBetween(index, 0, array.Len()-1) &&
		r.holdPart(inst, inst.X, int(index.Int64())*size(array.Elem()))
}

// heldCells returns the cells of a variable of type typ at addr if that is in one that is held
// back.
func (r *run) heldCells(addr ssa.Value, typ types.Type) []string {
	place, isNew := r.slots[r.top().env[addr]]
	if !isNew {
		return nil
	}

	index := slices.IndexFunc(r.held, func(h held) bool { return h.name == place.name })
	if index < 0 {
		return nil
	}

	return r.held[index].cells[place.offset : place.offset+size(typ)]
}

// holdStore does what inst does if it writes to a variable that is held back.
func (c *compiler) holdStore(cur *run, inst *ssa.Store) bool {
	typ, pos := inst.Val.Type(), c.pos(inst)

	cells := cur.heldCells(inst.Addr, typ)
	if cells == nil || returnsItself(inst) || c.uses.shared && anyCell(typ, isByte) {
		return false
	}

	c.checkCopy(inst.Val, pos)

	vals := cur.cellsOf(c.operand(cur, inst.Val, pos), typ)
	for i, zero := range zerosOf(typ, len(vals)) {
		cells[i] = vals[i]
		if vals[i] == zero {
			cells[i] = ""
		}
	}

	return vals != nil
}

// cellsOf returns the cells of a value of type typ, or nil if it is not worth it or if it is an
// address that may have no definition yet.
func (r *run) cellsOf(val string, typ types.Type) []string {
	if _, isNew := r.slots[val]; isNew {
		return nil
	}

	if !aggregate(typ) {
		return []string{val}
	}

	if parts, ok := r.parts[val]; ok {
		return parts
	}

	if !isSimple(val) {
		return nil
	}

	cells := make([]string, size(typ))
	for i := range cells {
		cells[i] = fmt.Sprintf("%s[%d]", val, i+1)
	}

	return cells
}

// holdLoad does what inst does if it reads a variable that is held back.
func (c *compiler) holdLoad(cur *run, inst *ssa.UnOp) (string, bool) {
	if inst.Op != token.MUL {
		return "", false
	}

	typ := inst.Type()

	cells := cur.heldCells(inst.X, typ)
	if cells == nil {
		return "", false
	}

	c.checkCopy(inst, c.pos(inst))

	vals := zerosOf(typ, len(cells))
	for i, cell := range cells {
		if cell != "" {
			vals[i] = cell
		}
	}

	if !aggregate(typ) {
		return c.bind(cur, inst, vals[0]), true
	}

	text := listed(typ, cells)
	cur.parts[text] = vals

	return c.bind(cur, inst, text), true
}

// release puts the variables that are held back into memory, before the step goes on with next.
// It returns the text for that.
func (c *compiler) release(cur *run, next ssa.Instruction) string {
	if len(cur.held) == 0 {
		return ""
	}

	var text strings.Builder

	all := cur.held
	cur.held, cur.mem = nil, cur.written

	for _, variable := range all {
		if c.pkg.facts.order.isDone(variable.made, next) {
			continue
		}

		fmt.Fprintf(&text, "LET %s == %s IN\n", variable.name, cur.free(strconv.Itoa(len(variable.cells))))
		text.WriteString(cur.extend(listed(elem(variable.made.Type()), variable.cells)))
	}

	return text.String()
}

// isDone reports whether nothing uses a variable from next on, which is in the same block or
// a later one, or in a function that this one calls.
func (o order) isDone(made *ssa.Alloc, next ssa.Instruction) bool {
	block := made.Block()
	if next.Block() != block {
		return false
	}

	from := o.index(next)

	return onlyParts(made, func(use ssa.Instruction) bool { return use.Block() == block && o.index(use) < from })
}

// order has the indexes of the instructions in large blocks, which a table can have thousands of.
type order map[*ssa.BasicBlock]map[ssa.Instruction]int

// index returns the index of an instruction in its block.
func (o order) index(instr ssa.Instruction) int {
	const large = 32

	block := instr.Block()
	if len(block.Instrs) < large {
		return slices.Index(block.Instrs, instr)
	}

	if o[block] == nil {
		o[block] = make(map[ssa.Instruction]int, len(block.Instrs))
		for index, instr := range block.Instrs {
			o[block][instr] = index
		}
	}

	return o[block][instr]
}

// onlyParts reports whether all uses of the variable at addr read or write it, or parts of it
// that are known, and are ones that isBefore holds for.
func onlyParts(addr ssa.Value, isBefore func(ssa.Instruction) bool) bool {
	return !slices.ContainsFunc(*addr.Referrers(), func(use ssa.Instruction) bool {
		switch inst := use.(type) {
		case *ssa.DebugRef:
			return false
		case *ssa.FieldAddr:
			return !onlyParts(inst, isBefore)
		case *ssa.IndexAddr:
			return !onlyParts(inst, isBefore)
		case *ssa.Store:
			return inst.Val == addr || !isBefore(use)
		case *ssa.UnOp:
			return !isBefore(use)
		default:
			return true
		}
	})
}

// unitOf returns the zero value of an element of typ if that is an array, or else of typ.
func unitOf(typ types.Type) []string {
	if array, ok := arrayOf(typ); ok {
		return zeros(array.Elem())
	}

	return zeros(typ)
}

// zerosOf returns the first count cells of the zero value of typ.
func zerosOf(typ types.Type, count int) []string {
	unit, cells := unitOf(typ), make([]string, count)
	for i := range cells {
		cells[i] = unit[i%len(unit)]
	}

	return cells
}

// listed returns the tuple of the cells of a value of type typ, in which "" is zero. Elements
// that are zero are not written one by one if there are many in a row.
func listed(typ types.Type, cells []string) string {
	const many = 16

	unit := unitOf(typ)

	var parts, list []string

	endList := func() {
		if len(list) > 0 {
			parts, list = append(parts, tuple(list)), nil
		}
	}

	for len(cells) > 0 {
		zeros := slices.IndexFunc(cells, func(cell string) bool { return cell != "" })
		if zeros < 0 {
			zeros = len(cells)
		}

		if zeros -= zeros % len(unit); zeros >= many && zeros > len(unit) {
			endList()

			parts = append(parts, fmt.Sprintf("Zeros(%d, %s)", zeros/len(unit), tuple(unit)))
			cells = cells[zeros:]

			continue
		}

		for i, cell := range cells[:len(unit)] {
			if cell == "" {
				cell = unit[i]
			}

			list = append(list, cell)
		}

		cells = cells[len(unit):]
	}

	endList()

	return strings.Join(parts, " \\o ")
}
