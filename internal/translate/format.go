package translate

import (
	"cmp"
	"fmt"
	"go/types"
	"math"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/Alishahryar1/tla-go/internal/tlc"
)

const (
	// maxShown is how many elements of a slice, array or map are shown.
	maxShown = 10
	// shownDepth is how many pointers are followed to show a variable.
	shownDepth = 2
)

// Memory is the memory of a state: the value of each cell by its address.
type Memory map[int]tlc.Value

// at returns count cells from addr on.
func (m Memory) at(addr, count int) []tlc.Value {
	cells := make([]tlc.Value, count)
	for i := range cells {
		cells[i] = m[addr+i]
	}

	return cells
}

// format shows the value of type typ in the first of cells, which are part of
// mem or a value in it, as TLC reported them. It returns "" if values of that
// type are not supported, so that there is nothing to show.
func (u *usage) format(mem Memory, cells []tlc.Value, typ types.Type, depth int) string {
	if structure, ok := structOf(typ); ok {
		return u.formatStruct(mem, cells, typ, structure, depth)
	}

	if array, ok := arrayOf(typ); ok {
		return u.formatElems(mem, cells, array.Elem(), int(array.Len()), depth)
	}

	if isReflectType(typ, "held") { // nothing here tells its type
		return ""
	}

	if inner := atomicElem(typ); inner != nil {
		return u.format(mem, cells, inner, depth)
	}

	if text, ok := formatSync(cells[0], typ); ok {
		return text
	}

	if text, ok := u.formatReference(mem, cells[0], typ, depth); ok {
		return text
	}

	return formatBasic(cells[0], typ)
}

func (u *usage) formatStruct(
	mem Memory, cells []tlc.Value, typ types.Type, structure *types.Struct, depth int,
) string {
	if text, ok := formatContext(cells, typ); ok {
		return text
	}

	if isReflectType(typ, "Value") {
		return u.formatReflected(mem, cells, depth)
	}

	if isPool(typ) {
		return u.formatPool(mem, cells[0].Items())
	}

	if isBuilder(typ) {
		return formatBasic(cells[1], types.Typ[types.String])
	}

	if isCond(typ) {
		lock := u.format(mem, cells[offset(structure, 1):], structure.Field(1).Type(), depth)

		return fmt.Sprintf("{L:%s waiting:%d}", lock, len(cells[0].Items()))
	}

	fields := make([]string, 0, structure.NumFields())

	for i := range structure.NumFields() {
		field := structure.Field(i)
		if text := u.format(mem, cells[offset(structure, i):], field.Type(), depth); text != "" {
			fields = append(fields, field.Name()+":"+text)
		}
	}

	return "{" + strings.Join(fields, " ") + "}"
}

// formatSync shows the state of a type of package sync that has one cell.
func formatSync(cell tlc.Value, typ types.Type) (string, bool) {
	switch {
	case isMutex(typ):
		if cell.Bool() {
			return "locked", true
		}

		return "unlocked", true
	case isRWMutex(typ):
		return formatRWMutex(cell.Int()), true
	case isOnce(typ):
		return [...]string{"unused", "running", "done"}[cell.Int()], true
	case isWaitGroup(typ):
		return strconv.Itoa(cell.Int()), true
	default:
		return "", false
	}
}

// formatRWMutex shows the cell of an RWMutex, see [Memory].
func formatRWMutex(num int) string {
	switch {
	case num > 0:
		return fmt.Sprintf("read-locked(%d)", num)
	case num == 0:
		return "unlocked"
	case num == -1:
		return "locked"
	default:
		return fmt.Sprintf("read-locked(%d)+writer-waiting", -1-num)
	}
}

// nilText is how Go code and reports show nil.
const nilText = "nil"

// formatReference shows a value that refers to other memory.
func (u *usage) formatReference(mem Memory, cell tlc.Value, typ types.Type, depth int) (string, bool) {
	switch {
	case isSyncMap(typ):
		value := types.NewInterfaceType(nil, nil)

		return u.formatMap(mem, cell.Field("entries").Items(), types.NewMap(value, value), depth), true
	case isSlice(typ):
		return u.formatSlice(mem, cell.Items(), sliceType(typ).Elem(), depth), true
	case types.IsInterface(typ), isUnsafePointer(typ):
		value := cell.Items()

		number := value[0].Int()
		if number == 0 {
			return nilText, true
		}

		return u.formatValue(mem, value[1], u.types[number-1], depth), true
	case isFunc(typ):
		if number := cell.Items()[0].Int(); number > 0 {
			return u.funcs[number-1].Name(), true
		}

		return nilText, true
	case isChan(typ), isMap(typ), isPointer(typ):
		if cell.Int() == 0 {
			return nilText, true
		}

		return u.formatTarget(mem, cell.Int(), typ, depth), true
	default:
		return "", false
	}
}

func (u *usage) formatSlice(mem Memory, slice []tlc.Value, typ types.Type, depth int) string {
	addr, count := slice[0].Int(), slice[1].Int()
	if addr == 0 {
		return nilText
	}

	return u.formatElems(mem, mem.at(addr, min(count, maxShown)*size(typ)), typ, count, depth-1)
}

// formatTarget shows what the address of a channel, map or pointer refers to.
func (u *usage) formatTarget(mem Memory, addr int, typ types.Type, depth int) string {
	switch {
	case isPointer(typ) && isNamed(elem(typ), pathReflect, "rtype"):
		return typeName(u.types[addr-1])
	case isChan(typ):
		return formatChan(mem[addr], chanType(typ).Elem())
	case isMap(typ):
		return u.formatMap(mem, mem[addr].Field("entries").Items(), mapType(typ), depth-1)
	case depth == 0 || size(elem(typ)) == 0:
		return "&..."
	default:
		return strings.TrimPrefix("&"+u.format(mem, mem.at(addr, size(elem(typ))), elem(typ), depth-1), "&context ")
	}
}

func formatBasic(cell tlc.Value, typ types.Type) string {
	switch {
	case isString(typ):
		return strconv.Quote(unquote(cell.Text()))
	case isDuration(typ):
		return formatDuration(cell)
	case isMoment(typ):
		return formatTime(cell)
	case isInt(typ):
		return formatInt(cell, typ)
	case isFloat(typ):
		return formatFloat(cell, typ)
	case isBool(typ):
		return strconv.FormatBool(cell.Bool())
	default:
		return ""
	}
}

// formatValue shows a value of type typ as held in a local variable.
func (u *usage) formatValue(mem Memory, val tlc.Value, typ types.Type, depth int) string {
	if aggregate(typ) {
		return u.format(mem, val.Items(), typ, depth)
	}

	return u.format(mem, []tlc.Value{val}, typ, depth)
}

// formatElems shows num elements of type typ, up to maxShown.
func (u *usage) formatElems(mem Memory, cells []tlc.Value, typ types.Type, num, depth int) string {
	if depth < 0 && num > 0 {
		return "[...]"
	}

	elems := make([]string, 0, maxShown)
	for i := range min(num, maxShown) {
		elems = append(elems, u.format(mem, cells[i*size(typ):], typ, depth))
	}

	return "[" + joinShown(elems, num) + "]"
}

// joinShown joins the elements that are shown out of num.
func joinShown(shown []string, num int) string {
	if num > len(shown) {
		shown = append(shown, "...")
	}

	return strings.Join(shown, " ")
}

// formatContext shows the contexts of the replacement of package context by
// their state instead of their fields.
func formatContext(cells []tlc.Value, typ types.Type) (string, bool) {
	named, ok := typ.(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != shimPath+"context" {
		return "", false
	}

	switch name := named.Obj().Name(); name {
	case "node":
		const err = 2 // the index of the field

		if cells[offset(fieldsOf(typ), err)].Items()[0].Int() == 0 {
			return "context active", true
		}

		return "context canceled", true
	case "canceledError":
		return "context Canceled", true
	default:
		return name, true
	}
}

// formatMap shows the entries of a map in the order of their keys.
func (u *usage) formatMap(mem Memory, entries []tlc.Value, typ *types.Map, depth int) string {
	if depth < 0 && len(entries) > 0 {
		return "map[...]"
	}

	type entry struct {
		num       int // the key, if it is a number
		key, text string
	}

	list := make([]entry, len(entries))

	for index, cell := range entries {
		key, val := cell.Items()[0], cell.Items()[1]
		if key.IsInt() {
			list[index].num = key.Int()
		}

		list[index].key = u.formatValue(mem, key, typ.Key(), depth)
		list[index].text = list[index].key + ":" + u.formatValue(mem, val, typ.Elem(), depth)
	}

	slices.SortFunc(list, func(a, b entry) int {
		return cmp.Or(cmp.Compare(a.num, b.num), strings.Compare(a.key, b.key))
	})

	shown := make([]string, 0, maxShown)
	for _, entry := range list[:min(len(list), maxShown)] {
		shown = append(shown, entry.text)
	}

	return "map[" + joinShown(shown, len(list)) + "]"
}

// formatPool shows the items of a pool.
func (u *usage) formatPool(mem Memory, items []tlc.Value) string {
	shown := make([]string, len(items))
	for i, item := range items {
		shown[i] = u.formatItem(mem, item.Items()[0])
	}

	slices.Sort(shown)

	return "[" + strings.Join(shown, " ") + "]"
}

func (u *usage) formatItem(mem Memory, item tlc.Value) string {
	return u.formatValue(mem, item, types.NewInterfaceType(nil, nil), 1)
}

// formatChan shows a channel with elements of type typ.
func formatChan(cell tlc.Value, typ types.Type) string {
	state := "open"
	if cell.Field("closed").Bool() {
		state = "closed"
	}

	if cell.Field("cap").Int() == 0 {
		return state
	}

	buffered := cell.Field("buf").Items()
	vals := make([]string, len(buffered))

	for index, val := range buffered {
		switch {
		case isInt(typ):
			vals[index] = formatInt(val, typ)
		case isFloat(typ):
			vals[index] = formatFloat(val, typ)
		case isBool(typ):
			vals[index] = strconv.FormatBool(val.Bool())
		default:
			vals[index] = "_"
		}
	}

	return "[" + strings.Join(vals, " ") + "] " + state
}

// formatTime shows a value of type time.Time.
func formatTime(cell tlc.Value) string {
	moment := cell.Items()

	switch era := int64(moment[0].Int()); era {
	case 0:
		return formatMoment("start", moment[1])
	case zeroEra:
		return formatMoment("never", moment[1])
	default:
		secs, nanos := moment[1].Items()[0].Int(), moment[1].Items()[1].Int()

		return time.Unix(started+era*period+int64(secs), int64(nanos)).UTC().Format("2006-01-02 15:04:05.999999999")
	}
}

// formatMoment shows the moment that is as long after from as duration.
func formatMoment(from string, duration tlc.Value) string {
	if text := formatDuration(duration); text != "0s" {
		return from + "+" + text
	}

	return from
}

func formatDuration(cell tlc.Value) string {
	seconds, rest := cell.Items()[0].Int(), cell.Items()[1].Int()

	switch { // see durationLiteral
	case rest == second:
		return time.Duration(math.MaxInt64).String()
	case seconds == math.MinInt32:
		return time.Duration(math.MinInt64).String()
	}

	return (time.Duration(seconds)*time.Second + time.Duration(rest)).String()
}
