package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"reflect"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The type of what an interface holds is known as a number. So a reflect.Type is one too: an
// interface that holds a *reflect.rtype, whose address is the number of the type. Nothing uses
// what is there. The replacement of package reflect looks up what it needs in tables, which the
// module has for all types that the program can get to.

const pathReflect = "reflect"

// inSource reports whether a function of package reflect does the same in a model as in Go. All
// others that are not replaced use how the runtime stores types and values.
func inSource(function string) bool {
	return slices.Contains([]string{
		"(reflect.ChanDir).String", "(*reflect.ValueError).Error",
		"(reflect.StructField).IsExported", "(reflect.Method).IsExported",
		"(reflect.StructTag).Get", "(reflect.StructTag).Lookup",
		"reflect.Indirect", "(reflect.Value).Equal",
		"reflect.VisibleFields", "(*reflect.visibleFieldsWalker).walk",
		"(*reflect.rtype).Fields", "(*reflect.rtype).Ins", "(*reflect.rtype).Outs",
		"(*reflect.rtype).OverflowInt", "(*reflect.rtype).OverflowUint",
		"(*reflect.rtype).OverflowFloat", "reflect.overflowFloat32",
	}, function)
}

// dropRuntime removes the code of those others from pkg, which is package reflect. So a program
// that gets to one stops the check. The functions that are left use no variables of the package.
func dropRuntime(pkg *ssa.Package) {
	if pkg == nil {
		return
	}

	drop := func(function *ssa.Function) {
		if function != nil && !inSource(function.String()) {
			function.Blocks = nil
		}
	}

	for _, member := range pkg.Members {
		switch member := member.(type) {
		case *ssa.Function:
			drop(member)
		case *ssa.Type:
			if named, ok := member.Type().(*types.Named); ok {
				for method := range named.Methods() {
					drop(pkg.Prog.FuncValue(method))
				}
			}
		}
	}
}

// hasBody reports whether function has code that a model can use. For generic functions of package
// reflect, dropRuntime cannot tell, as each call has an instance of its own.
func hasBody(function *ssa.Function) bool {
	origin := function.Origin()
	if origin != nil && origin.Pkg != nil && origin.Pkg.Pkg.Path() == pathReflect && !inSource(origin.String()) {
		return false
	}

	return len(function.Blocks) > 0
}

// typeTable is what the module can have a table for. It returns what package reflect does for a
// type as TLA+, or for each of its parts. It returns nothing if that is not known.
type typeTable func(u *usage, typ types.Type) []string

// typeTables returns the tables by name.
func typeTables() map[string]typeTable {
	params, results := (*types.Signature).Params, (*types.Signature).Results

	return map[string]typeTable{
		"Kind":      ofInt(func(typ types.Type) int { return int(kindOf(typ)) }),
		"Size":      ofInt(func(typ types.Type) int { return int(goSizes().Sizeof(typ)) }),
		"Align":     ofInt(func(typ types.Type) int { return int(goSizes().Alignof(typ)) }),
		"NumMethod": ofInt(numMethods),
		"NumField":  ofInt(func(typ types.Type) int { return len(structFields(typ)) }),
		"NumIn":     ofInt(func(typ types.Type) int { return len(tupleOf(typ, params)) }),
		"NumOut":    ofInt(func(typ types.Type) int { return len(tupleOf(typ, results)) }),
		"Len":       ofInt(lengthOf),
		"ChanDir":   ofInt(func(typ types.Type) int { return int(directionOf(typ)) }),

		"Comparable": ofBool(types.Comparable),
		"IsVariadic": ofBool(func(typ types.Type) bool {
			signature, ok := typ.Underlying().(*types.Signature)

			return ok && signature.Variadic()
		}),

		stringMethod: ofText(typeName),
		"Name":       ofText(ownName),
		"PkgPath":    ofText(pathOf),

		"Elem":      ofType(elemOf),
		"Key":       ofType(keyOf),
		"PointerTo": madeFrom(func(typ types.Type) types.Type { return types.NewPointer(typ) }),
		"SliceOf":   madeFrom(func(typ types.Type) types.Type { return types.NewSlice(typ) }),

		"In":    ofParts(func(typ types.Type) []*types.Var { return tupleOf(typ, params) }, typeOfPart),
		"Out":   ofParts(func(typ types.Type) []*types.Var { return tupleOf(typ, results) }, typeOfPart),
		"Field": ofParts(structFields, typeOfPart),

		"FieldName":     ofParts(structFields, func(_ *usage, field *types.Var) string { return quote(field.Name()) }),
		"FieldPkgPath":  ofParts(structFields, func(_ *usage, field *types.Var) string { return quote(hiddenIn(field)) }),
		"FieldEmbedded": ofParts(structFields, func(_ *usage, field *types.Var) string { return boolean(field.Embedded()) }),
		"FieldTag":      fieldTags,
		"FieldOffset":   fieldOffsets,

		"Cells":      ofInt(size),
		"IsCells":    ofBool(aggregate),
		"IsDuration": ofBool(isDuration),
		"Pointers":   ofBool(hasPointers),
		"KeyKind":    ofInt(func(typ types.Type) int { return int(keyKindOf(typ)) }),
		"FieldCell":  fieldCells,
		zeroTable: func(_ *usage, typ types.Type) []string {
			return []string{tuple(zeros(typ))}
		},
		boxedTable: func(uses *usage, typ types.Type) []string {
			return []string{boolean(uses.isBoxed(uses.numberInTable(typ)))}
		},

		"Implements": fitting(func(typ, other types.Type) bool {
			return types.IsInterface(other) && types.Implements(typ, interfaceType(other))
		}),
		"AssignableTo":  fitting(types.AssignableTo),
		"ConvertibleTo": fitting(convertible),
	}
}

func ofInt(get func(types.Type) int) typeTable {
	return func(_ *usage, typ types.Type) []string { return []string{strconv.Itoa(get(typ))} }
}

func ofBool(get func(types.Type) bool) typeTable {
	return func(_ *usage, typ types.Type) []string { return []string{boolean(get(typ))} }
}

func ofText(get func(types.Type) string) typeTable {
	return func(_ *usage, typ types.Type) []string { return []string{quote(get(typ))} }
}

func ofType(get func(types.Type) types.Type) typeTable {
	return func(uses *usage, typ types.Type) []string {
		other := get(typ)
		if other == nil {
			return nil
		}

		return []string{strconv.Itoa(uses.numberInTable(other))}
	}
}

// madeFrom returns the table of the types that a function of package reflect makes. If a type
// comes only from one of these tables, it is not in them itself, as that would never end.
func madeFrom(create func(types.Type) types.Type) typeTable {
	return func(uses *usage, typ types.Type) []string {
		if uses.made[uses.numberInTable(typ)] {
			return nil
		}

		other := create(typ)
		if uses.numbers.At(other) == nil {
			uses.made[uses.numberInTable(other)] = true
		}

		return []string{strconv.Itoa(uses.numberInTable(other))}
	}
}

func ofParts(get func(types.Type) []*types.Var, show func(*usage, *types.Var) string) typeTable {
	return func(u *usage, typ types.Type) []string {
		all := get(typ)

		out := make([]string, len(all))
		for i, part := range all {
			out[i] = show(u, part)
		}

		return out
	}
}

func typeOfPart(u *usage, part *types.Var) string { return strconv.Itoa(u.numberInTable(part.Type())) }

// fitting returns the table of the types for which fits holds, as a set.
func fitting(fits func(typ, other types.Type) bool) typeTable {
	return func(u *usage, typ types.Type) []string {
		var out []string

		for index, other := range u.types {
			if fits(typ, other) {
				out = append(out, strconv.Itoa(index+1))
			}
		}

		return []string{"{" + strings.Join(out, ", ") + "}"}
	}
}

// numberInTable returns the number of typ. A new one does not change what is translated already.
func (u *usage) numberInTable(typ types.Type) int {
	if number, ok := u.numbers.At(typ).(int); ok {
		return number
	}

	u.onlyInTables++

	return u.newNumber(typ)
}

// tableName is what the module calls a table.
func tableName(name string) string { return "Type" + name }

// tableOperators returns the tables that the steps use.
func (c *compiler) tableOperators() string {
	names := slices.Sorted(maps.Keys(c.tables))
	if len(names) == 0 {
		return ""
	}

	c.uses.openTypes()

	all, rows := typeTables(), map[string][]string{}

	// Tables can lead to more types, which then need rows as well.
	for {
		count := len(c.uses.types)

		for _, name := range names {
			rows[name] = nil
			for _, typ := range c.uses.types[:count] {
				rows[name] = append(rows[name], tuple(c.uses.inTable(all[name], typ)))
			}
		}

		if len(c.uses.types) == count {
			break
		}
	}

	var out strings.Builder

	out.WriteString("\\* What package reflect returns for each type, by its number.\n")

	for _, name := range names {
		fmt.Fprintf(&out, "%s == <<%s>>\n", tableName(name), strings.Join(rows[name], ",\n  "))
	}

	return out.String() + "\n"
}

// inTable returns the row of typ. Types of a replacement are not like those of the original.
func (u *usage) inTable(table typeTable, typ types.Type) []string {
	if typeName(typ) == "" {
		return nil
	}

	return table(u, typ)
}

// Functions of the replacement of reflect that turn interfaces, numbers of types and values of
// reflect.Type into each other.
const (
	typeInCall   = "typeIn"
	numberOfCall = "numberOf"
	asTypeCall   = "asType"
)

// callReflect translates the call of a function without a body in the replacement of reflect.
func (c *compiler) callReflect(cur *run, call *ssa.Call, name string) (string, bool) {
	from := func() string { return c.operand(cur, call.Call.Args[0], c.pos(call)) }

	switch name {
	case typeInCall:
		return c.bind(cur, call, cur.part(from(), 1)), true
	case numberOfCall:
		return c.bind(cur, call, cur.part(from(), heldValue)), true
	case asTypeCall:
		return c.asType(cur, call, from()), true
	case "typeInt", "typeBool", "typeText", "typeOther", "partInt", "partBool", "partText", "partOther", "typeFits":
		return c.lookUp(cur, call, name), true
	default:
		return c.callValue(cur, call, name)
	}
}

// asType makes a reflect.Type of the number of a type.
func (c *compiler) asType(cur *run, call *ssa.Call, number string) string {
	boxed := strconv.Itoa(c.rtype(c.pos(call)))

	if !isLiteral(number) {
		return c.bind(cur, call, fmt.Sprintf("IF %s = 0 THEN %s ELSE <<%s, %s>>", number, nilInterface, boxed, number))
	}

	if number == "0" {
		return c.bind(cur, call, nilInterface)
	}

	return c.bind(cur, call, cur.assemble([]string{boxed, number}))
}

// isLiteral reports whether expr is a number that is known.
func isLiteral(expr string) bool {
	_, err := strconv.Atoi(expr)

	return err == nil
}

// rtype returns the number of the type that a reflect.Type holds.
func (c *compiler) rtype(pos token.Pos) int {
	return c.uses.box(types.NewPointer(c.originalType(pathReflect, "rtype", pos)))
}

// lookUp translates a call that finds something in a table. What is known about a known type is
// part of the step instead.
func (c *compiler) lookUp(cur *run, call *ssa.Call, function string) string {
	const last = 2 // the index of the third argument

	pos, args := c.pos(call), call.Call.Args
	table, typ := constant.StringVal(as[ssa.Const](args[1]).Value), c.operand(cur, args[0], pos)

	row, check := c.rowOf(cur, pos, table, typ)

	index := "0"
	if strings.HasPrefix(function, "part") {
		index = c.toInt(c.operand(cur, args[last], pos), types.Typ[types.Int])
	}

	entry := entryOf(row, fmt.Sprintf("%s[%s]", tableName(table), typ), index)

	switch {
	case function == "typeFits":
		entry = c.operand(cur, args[last], pos) + " \\in " + entry
	case isInt(call.Type()):
		entry = c.fromInt(entry)
	}

	return check + c.bind(cur, call, entry)
}

// rowOf returns the row of a table for a type if it is known, and otherwise text that stops the
// check if the table has none.
func (c *compiler) rowOf(cur *run, pos token.Pos, table, typ string) ([]string, string) {
	if row := c.knownRow(table, typ); row != nil {
		return row, ""
	}

	c.tables[table] = true

	return nil, c.refuseIf(cur, []string{fmt.Sprintf("%s[%s] = <<>>", tableName(table), typ)},
		c.unsupportedError(pos, "reflect with a type whose %s is not known here", table))
}

// entryOf returns the entry with an index, from 0, of a row that is known, or else of the one that
// the expression other gives.
func entryOf(row []string, other, index string) string {
	number, err := strconv.Atoi(index)
	if err == nil && 0 <= number && number < len(row) {
		return row[number]
	}

	if row != nil {
		other = tuple(row)
	}

	if err == nil {
		return fmt.Sprintf("%s[%d]", other, number+1)
	}

	return fmt.Sprintf("%s[%s + 1]", other, index)
}

// knownRow returns the row of a table for a type whose number is known, unless that depends on
// what other types there are.
func (c *compiler) knownRow(table, typ string) []string {
	number, err := strconv.Atoi(typ)
	if err != nil || number == 0 || dependsOnOthers(table) {
		return nil
	}

	return c.uses.inTable(typeTables()[table], c.uses.types[number-1])
}

// dependsOnOthers reports whether a row of a table depends on which other types there are.
func dependsOnOthers(table string) bool {
	return slices.Contains([]string{
		boxedTable, "PointerTo", "SliceOf", "Implements", "AssignableTo", "ConvertibleTo",
	}, table)
}

// typeArgument returns the type for which call calls reflect.TypeFor, or nil.
func typeArgument(call *ssa.CallCommon) types.Type {
	function := call.StaticCallee()
	if function == nil || function.Origin() == nil || function.Origin().String() != "reflect.TypeFor" {
		return nil
	}

	return function.TypeArgs()[0]
}

// Go's sizes are those of a processor with 64 bits.
func goSizes() types.Sizes { return types.SizesFor("gc", "amd64") }

func kindOf(typ types.Type) reflect.Kind {
	if basic, ok := typ.Underlying().(*types.Basic); ok {
		return kindOfBasic(basic.Kind())
	}

	for _, known := range []struct {
		typ  types.Type
		kind reflect.Kind
	}{
		{new(types.Array), reflect.Array},
		{new(types.Chan), reflect.Chan},
		{new(types.Signature), reflect.Func},
		{new(types.Interface), reflect.Interface},
		{new(types.Map), reflect.Map},
		{new(types.Pointer), reflect.Pointer},
		{new(types.Slice), reflect.Slice},
		{new(types.Struct), reflect.Struct},
	} {
		if reflect.TypeOf(typ.Underlying()) == reflect.TypeOf(known.typ) {
			return known.kind
		}
	}

	return reflect.Invalid
}

// kindOfBasic returns the kind of a basic type. Except for the last two, both have the same
// numbers for them.
func kindOfBasic(kind types.BasicKind) reflect.Kind {
	if kind == types.String {
		return reflect.String
	}

	if kind == types.UnsafePointer {
		return reflect.UnsafePointer
	}

	return reflect.Kind(kind)
}

// numMethods returns the number of methods that are exported, or all of them for an interface.
func numMethods(typ types.Type) int {
	if types.IsInterface(typ) {
		return interfaceType(typ).NumMethods()
	}

	num := 0

	for method := range types.NewMethodSet(typ).Methods() {
		if method.Obj().Exported() {
			num++
		}
	}

	return num
}

func structFields(typ types.Type) []*types.Var {
	structure, ok := typ.Underlying().(*types.Struct)
	if !ok {
		return nil
	}

	return slices.Collect(structure.Fields())
}

func fieldTags(_ *usage, typ types.Type) []string {
	fields := structFields(typ)

	out := make([]string, len(fields))
	for i := range fields {
		out[i] = quote(structType(typ).Tag(i))
	}

	return out
}

func fieldOffsets(_ *usage, typ types.Type) []string {
	offsets := goSizes().Offsetsof(structFields(typ))

	out := make([]string, len(offsets))
	for i, bytes := range offsets {
		out[i] = strconv.FormatInt(bytes, decimal)
	}

	return out
}

// tupleOf returns the parameters or results of a function type.
func tupleOf(typ types.Type, get func(*types.Signature) *types.Tuple) []*types.Var {
	signature, ok := typ.Underlying().(*types.Signature)
	if !ok {
		return nil
	}

	return slices.Collect(get(signature).Variables())
}

func lengthOf(typ types.Type) int {
	if array, ok := typ.Underlying().(*types.Array); ok {
		return int(array.Len())
	}

	return 0
}

func directionOf(typ types.Type) reflect.ChanDir {
	channel, ok := typ.Underlying().(*types.Chan)
	if !ok {
		return 0
	}

	switch channel.Dir() {
	case types.SendOnly:
		return reflect.SendDir
	case types.RecvOnly:
		return reflect.RecvDir
	case types.SendRecv:
	}

	return reflect.BothDir
}

func elemOf(typ types.Type) types.Type {
	if typ, ok := typ.Underlying().(interface{ Elem() types.Type }); ok {
		return typ.Elem()
	}

	return nil
}

func keyOf(typ types.Type) types.Type {
	if typ, ok := typ.Underlying().(*types.Map); ok {
		return typ.Key()
	}

	return nil
}

// ownName returns the name of a type without its package, or "" if it has no name.
func ownName(typ types.Type) string {
	switch types.Unalias(typ).(type) {
	case *types.Basic, *types.Named:
		name, args, generic := strings.Cut(typeName(typ), "[")

		name = name[strings.LastIndexByte(name, '.')+1:]
		if generic {
			name += "[" + args
		}

		return name
	default:
		return ""
	}
}

// pathOf returns the import path of the package that has a type with a name, or "".
func pathOf(typ types.Type) string {
	if named, ok := types.Unalias(typ).(*types.Named); ok && named.Obj().Pkg() != nil {
		return realPath(named.Obj().Pkg())
	}

	return ""
}

// realPath returns the path that a package has once it is linked.
func realPath(pkg *types.Package) string {
	if pkg.Name() == "main" {
		return "main"
	}

	return strings.TrimPrefix(pkg.Path(), shimPath)
}

// hiddenIn returns the path of the package that has a field, if others cannot use it.
func hiddenIn(field *types.Var) string {
	if field.Exported() {
		return ""
	}

	return realPath(field.Pkg())
}

// convertible reports whether values of type typ convert to other without package unsafe.
func convertible(typ, other types.Type) bool {
	isUnsafe := func(typ types.Type) bool { return kindOf(typ) == reflect.UnsafePointer }

	return types.ConvertibleTo(typ, other) && isUnsafe(typ) == isUnsafe(other)
}
