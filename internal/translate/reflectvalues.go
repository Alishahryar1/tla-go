package translate

import (
	"fmt"
	"go/constant"
	"go/types"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"

	"github.com/Alishahryar1/tla-go/internal/tlc"
)

// A reflect.Value is like in Go: the number of a type, and the address of a variable or the value
// itself. The replacement of package reflect works on it with functions that are translated here.
// These work on cells, whatever their type.

// Functions of the replacement that are operations on memory, and tables that are used here.
const (
	readCellsCall  = "readCells"
	writeCellsCall = "writeCells"
	zeroTable      = "Zero"
	boxedTable     = "Boxed"
)

// isReflectCall reports whether function is one of the replacement of reflect, by its name.
func isReflectCall(function *ssa.Function, name string) bool {
	return function.Pkg != nil && inReflect(function) && function.Name() == name
}

// inReflect reports whether function is in the replacement of package reflect or its small version.
func inReflect(function *ssa.Function) bool {
	return inPackage(function, shimPath+pathReflect) || inPackage(function, shimPath+pathReflLit)
}

// inPackage reports whether function is in the package at path.
func inPackage(function *ssa.Function, path string) bool { return packagePath(function) == path }

// packagePath returns the path of the package of function, if it has one.
func packagePath(function *ssa.Function) string {
	if function.Origin() != nil {
		function = function.Origin()
	}

	for function.Parent() != nil {
		function = function.Parent()
	}

	if function.Pkg == nil {
		return ""
	}

	return function.Pkg.Pkg.Path()
}

// reflectText returns what a step in the replacement of reflect does.
func reflectText(oper Op) string {
	const through = " through package reflect"

	switch {
	case oper.isOneOf(Read, ReadText):
		return "read" + through
	case oper.isOneOf(Write, Copy):
		return "write" + through
	case oper.isOneOf(MapGet, MapLen, MapNext):
		return "read a map" + through
	case oper.isOneOf(MapSet, MapDelete):
		return "write a map" + through
	case oper.isOneOf(Send, Receive, Close, Select, ChanLen):
		return "use a channel" + through
	default:
		return ""
	}
}

// sortText returns what a step in the replacement of sort or reflectlite does.
func sortText(oper Op) string {
	switch {
	case oper.isOneOf(Read, ReadText):
		return "read what package sort sorts"
	case oper.isOneOf(Write, Copy):
		return "swap what package sort sorts"
	default:
		return ""
	}
}

// isReflectType reports whether typ is the one of package reflect or its replacement with this name.
func isReflectType(typ types.Type, name string) bool {
	return isNamed(typ, pathReflect, name) || isNamed(typ, shimPath+pathReflect, name) ||
		isNamed(typ, shimPath+pathReflLit, name)
}

// isCast reports whether call is of the generic function that only changes the type of a value.
func isCast(call *ssa.CallCommon) bool {
	function := call.StaticCallee()

	return function != nil && function.Origin() != nil && isReflectCall(function.Origin(), "cast")
}

// cast translates such a call. A time can then be where the types of variables do not tell. That can
// make a program that runs forever have endless states, so code that may never run does not do so.
func (c *compiler) cast(cur *run, call *ssa.Call) string {
	if c.mayWait() && c.uses.clock.used && !c.uses.clock.mixed {
		panic(tooSoon{})
	}

	c.uses.clock.mixed = c.uses.clock.mixed || !c.mayWait()
	c.uses.anyKind = true

	if isUnsafePointer(call.Type()) { // of types that are not known
		c.uses.pointed[0], c.uses.pointed[-1] = true, true
	}

	return c.bind(cur, call, c.operand(cur, call.Call.Args[0], c.pos(call)))
}

// callValue translates the call of a function that works on values whose types are not known.
func (c *compiler) callValue(cur *run, call *ssa.Call, name string) (string, bool) {
	const last = 2 // the index of the third argument

	c.uses.anyKind = true

	pos, args := c.pos(call), call.Call.Args
	arg := func(index int) string { return c.operand(cur, args[index], pos) }
	num := func(index int) string { return c.count(cur, args[index], pos) }

	switch name {
	case "unboxed":
		return c.bind(cur, call, cur.part(arg(0), heldValue)), true
	case "boxed":
		return c.box(cur, call, arg(0), arg(1)), true
	case "shift":
		return c.bind(cur, call, fmt.Sprintf("%s + %s", arg(0), num(1))), true
	case "makeCells":
		return c.makeCells(cur, call, arg(0), num(1)), true
	case "cut":
		return c.bind(cur, call, fmt.Sprintf("SubSeq(%s, %s + 1, %s + %s)", arg(0), num(1), num(1), num(last))), true
	case "pick":
		return c.bind(cur, call, fmt.Sprintf("%s[%s + 1]", arg(0), num(1))), true
	case "numberOfCell":
		return c.bind(cur, call, c.fromInt(arg(0))), true
	case "grown":
		capacity := fmt.Sprintf("Grow(%s, %s, %s, %s)", num(0), num(1), num(last), arg(last+1))

		return c.bind(cur, call, c.fromInt(capacity)), true
	case "noModel":
		c.unsupportedf(pos, "%s", constant.StringVal(as[ssa.Const](args[0]).Value))
	}

	return "", false
}

// box makes an interface that holds a value of the type with a number.
func (c *compiler) box(cur *run, call *ssa.Call, typ, val string) string {
	number, err := strconv.Atoi(typ)
	if err == nil && number > 0 {
		return c.bind(cur, call, cur.assemble([]string{strconv.Itoa(c.uses.box(c.uses.types[number-1])), val}))
	}

	c.uses.open.used, c.tables[boxedTable] = true, true

	return c.refuseIf(cur, []string{fmt.Sprintf("~%s[%s][1]", tableName(boxedTable), typ)},
		c.unsupportedError(c.pos(call), "reflect with a value of a type that only a function or a hidden field has")) +
		c.bind(cur, call, cur.assemble([]string{typ, val}))
}

// makeCells makes num new variables, one after the other.
func (c *compiler) makeCells(cur *run, call *ssa.Call, typ, num string) string {
	row, check := c.rowOf(cur, c.pos(call), zeroTable, typ)
	zero := entryOf(row, fmt.Sprintf("%s[%s]", tableName(zeroTable), typ), "0")
	text, cells := cur.let("cells", fmt.Sprintf("Zeros(%s, %s)", num, zero))

	return check + text + c.bind(cur, call, cur.free("Len("+cells+")")) + cur.extend(cells)
}

// keyKind is how the keys of a map are found.
type keyKind int

const (
	plainKey keyKind = iota // by comparing what they consist of
	anyKey                  // they are interfaces
	floatKey
	mixedKey // they have such things in them
)

func keyKindOf(typ types.Type) keyKind {
	switch {
	case types.IsInterface(typ):
		return anyKey
	case isFloat(typ):
		return floatKey
	case anyCell(typ, func(typ types.Type) bool {
		return types.IsInterface(typ) || isFloat(typ) || isMoment(typ) || isUnsafePointer(typ)
	}):
		return mixedKey
	default:
		return plainKey
	}
}

// fieldCells returns where the fields of a struct start, if they are known.
func fieldCells(_ *usage, typ types.Type) []string {
	structure, ok := structOf(typ)
	if !ok {
		return nil
	}

	out := make([]string, structure.NumFields())
	for i := range out {
		out[i] = strconv.Itoa(offset(structure, i))
	}

	return out
}

// openTypes are those that a program can get from the ones in interfaces with package reflect, and
// then put in interfaces.
type openTypes struct {
	used    bool // whether the program does that with types that are not known
	numbers map[int]bool
}

func (o openTypes) size() int {
	if !o.used {
		return 0
	}

	return 1 + len(o.numbers)
}

// isBoxed reports whether an interface can hold a value of the type with a number.
func (u *usage) isBoxed(number int) bool {
	return u.boxed[number] || u.open.used && u.open.numbers[number] && !types.IsInterface(u.types[number-1])
}

// openTypes finds these types, given all that the code puts in interfaces itself.
func (u *usage) openTypes() {
	if !u.open.used {
		return
	}

	var open func(number int)

	open = func(number int) {
		if u.open.numbers[number] {
			return
		}

		u.open.numbers[number] = true

		for _, next := range u.partsOfType(number) {
			open(next)
		}
	}

	for number := range len(u.types) {
		if u.boxed[number+1] {
			for _, next := range u.partsOfType(number + 1) {
				open(next)
			}
		}
	}

	for number := range u.open.numbers {
		u.clock.boxed = u.clock.boxed || hasTime(u.types[number-1])
	}
}

// partsOfType returns the types of what one gets from a value of the type with a number.
func (u *usage) partsOfType(number int) []int {
	typ := u.types[number-1]
	if typeName(typ) == "" {
		return nil
	}

	var numbers []int

	for _, part := range slices.Concat([]types.Type{elemOf(typ), keyOf(typ)}, visibleFields(typ)) {
		if part != nil {
			numbers = append(numbers, u.numberInTable(part))
		}
	}

	made := u.inTable(typeTables()["PointerTo"], typ) // by Addr and New
	if array, ok := arrayOf(typ); ok {
		made = append(made, strconv.Itoa(u.numberInTable(types.NewSlice(array.Elem())))) // by Slice
	}

	for _, row := range made {
		other, _ := strconv.Atoi(row)
		numbers = append(numbers, other)
	}

	return numbers
}

// visibleFields returns the types of the fields that other packages can use, and of those that
// can have such fields.
func visibleFields(typ types.Type) []types.Type {
	var out []types.Type

	for _, field := range structFields(typ) {
		if field.Exported() || field.Embedded() {
			out = append(out, field.Type())
		}
	}

	return out
}

// formatReflected shows the value that a reflect.Value stands for.
func (u *usage) formatReflected(mem Memory, cells []tlc.Value, depth int) string {
	const (
		inVar   = 1 // as in the replacement
		started = 8
	)

	number := cells[0].Int()
	if number == 0 {
		return "<invalid reflect.Value>"
	}

	flag, _ := strconv.Atoi(formatInt(cells[2], types.Typ[types.Uintptr]))

	switch typ := u.types[number-1]; {
	case flag&started != 0:
		return typeName(typ)
	case flag&inVar != 0:
		return u.format(mem, mem.at(cells[1].Int(), size(typ)), typ, depth)
	default:
		return u.formatValue(mem, cells[1], typ, depth)
	}
}
