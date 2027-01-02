package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ast/astutil"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// An unsafe.Pointer is the number of the type of the pointer that it was made from, and the
// address, like an interface that holds the pointer. So a program can keep it and make another
// pointer of it later, as the model knows what is at the address. That must have the same cells
// as what the new pointer points to, or start with them. In Go, a program can do more: it can use
// the bytes of a number as another one, but a model does not have these.

// pointedTo returns the number of the type of a pointer that an unsafe.Pointer is made from.
func (u *usage) pointedTo(typ types.Type) int {
	number := u.typeNumber(types.NewPointer(elem(typ)))
	u.pointed[number] = true

	return number
}

// fitting returns the numbers of the types of pointers that can become typ.
func (u *usage) fitting(typ types.Type) []int {
	var out []int

	for i, from := range u.types {
		if isPointer(from) && sharesLayout(elem(typ), elem(from)) {
			out = append(out, i+1)
		}
	}

	return out
}

// toUnsafe translates the conversion of a pointer to an unsafe one.
func (c *compiler) toUnsafe(cur *run, inst *ssa.Convert) string {
	addr := c.operand(cur, inst.X, c.pos(inst))
	if onlyChangesType(inst) {
		return cur.assemble([]string{"0", addr})
	}

	number := c.uses.pointedTo(inst.X.Type())

	return fmt.Sprintf("IF %s = 0 THEN %s ELSE <<%d, %s>>", addr, nilInterface, number, addr)
}

// mixesPointers reports whether unsafe pointers to the same address can have different types. They
// are equal in Go.
func (u *usage) mixesPointers() bool { return len(u.pointed) > 1 }

// keysWithPointers returns when the value expr of type typ has an unsafe pointer in it: any of
// these holds.
func (u *usage) keysWithPointers(typ types.Type, expr string) []string {
	if !u.mixesPointers() {
		return nil
	}

	var numbers []int

	for i, boxed := range u.types {
		if u.isBoxed(i+1) && anyCell(boxed, isUnsafePointer) {
			numbers = append(numbers, i+1)
		}
	}

	var conds []string

	for _, part := range partsOf(typ, expr) {
		switch {
		case isUnsafePointer(part.typ):
			conds = append(conds, tlaTrue)
		case types.IsInterface(part.typ) && len(numbers) > 0:
			conds = append(conds, fmt.Sprintf("%s[1] \\in {%s}", part.expr, joinNumbers(numbers)))
		}
	}

	return conds
}

// onlyChangesType reports whether inst, a conversion to an unsafe pointer, is only converted to
// pointers that fit what it points to.
func onlyChangesType(inst *ssa.Convert) bool {
	for _, use := range *inst.Referrers() {
		other, ok := use.(*ssa.Convert)
		if !isDebug(use) && (!ok || !isPointer(other.Type()) || !sharesLayout(elem(other.Type()), elem(inst.X.Type()))) {
			return false
		}
	}

	return true
}

// fromUnsafe translates the conversion of an unsafe pointer to another one. The check stops if
// the types do not fit.
func (c *compiler) fromUnsafe(cur *run, inst *ssa.Convert) string {
	val := c.operand(cur, inst.X, c.pos(inst))
	addr := cur.part(val, heldValue)

	if from, ok := inst.X.(*ssa.Convert); ok && isPointer(from.X.Type()) {
		if sharesLayout(elem(inst.Type()), elem(from.X.Type())) {
			return c.bind(cur, inst, addr)
		}

		why := c.unsupportedError(c.pos(inst), conversionText+" through unsafe.Pointer", from.X.Type(), inst.Type())

		return c.refuseIf(cur, []string{addr + " # 0"}, why) + c.bind(cur, inst, addr)
	}

	why := c.unsupportedError(c.pos(inst),
		"converting an unsafe.Pointer to %s, as something else is at its address", inst.Type())
	other := fmt.Sprintf("%s[1] \\notin {%s}", val, joinNumbers(append([]int{0}, c.uses.fitting(inst.Type())...)))

	return c.refuseIf(cur, []string{other}, why) + c.bind(cur, inst, addr)
}

// sharesLayout reports whether memory with a value of type from starts with one of type typ.
func sharesLayout(typ, from types.Type) bool {
	return newLayouts().fit(typ, from)
}

// layouts compares types by what memory has of them.
type layouts struct {
	sizes types.Sizes
	// The pairs of types that are being compared, as types can refer to themselves.
	seen map[[2]types.Type]bool
}

func newLayouts() *layouts {
	return &layouts{sizes: types.SizesFor("gc", "amd64"), seen: map[[2]types.Type]bool{}}
}

// cellAt is a cell of a value, and where it starts in Go.
type cellAt struct {
	offset int64
	typ    types.Type
}

func (l *layouts) fit(typ, from types.Type) bool {
	pair := [2]types.Type{typ, from}
	if types.Identical(typ, from) || l.seen[pair] {
		return true
	}

	known := hasNoTypeParams(typ) && hasNoTypeParams(from)
	if !known || size(typ) > size(from) || l.sizes.Sizeof(typ) > l.sizes.Sizeof(from) {
		return false
	}

	l.seen[pair] = true

	cells, others := l.places(typ, 0), l.places(from, 0)

	return len(cells) <= len(others) && slices.EqualFunc(cells, others[:len(cells)], func(cell, other cellAt) bool {
		return cell.offset == other.offset && l.sameCell(cell.typ, other.typ)
	})
}

// equal reports whether values of both types look the same in memory.
func (l *layouts) equal(typ, other types.Type) bool { return l.fit(typ, other) && l.fit(other, typ) }

// places returns the cells of a value of type typ that starts at start.
func (l *layouts) places(typ types.Type, start int64) []cellAt {
	if isOpaque(typ) {
		return []cellAt{{start, typ}}
	}

	var out []cellAt

	if structure, ok := structOf(typ); ok {
		fields := make([]*types.Var, structure.NumFields())
		for i := range fields {
			fields[i] = structure.Field(i)
		}

		for i, offset := range l.sizes.Offsetsof(fields) {
			out = append(out, l.places(fields[i].Type(), start+offset)...)
		}

		return out
	}

	if array, ok := arrayOf(typ); ok {
		for i := range array.Len() {
			out = append(out, l.places(array.Elem(), start+i*l.sizes.Sizeof(array.Elem()))...)
		}

		return out
	}

	return []cellAt{{start, typ}}
}

// isOpaque reports whether models have a form of their own for values of type typ.
func isOpaque(typ types.Type) bool {
	named, ok := types.Unalias(typ).(*types.Named)

	return ok && (isIn(named, pathSync) || isIn(named, pathAtomic) || isMoment(typ) || isDuration(typ) || isBuilder(typ))
}

// sameCell reports whether a cell of type typ has the same form as one of type other.
func (l *layouts) sameCell(typ, other types.Type) bool {
	if isOpaque(typ) || isOpaque(other) {
		return types.Identical(typ, other)
	}

	one, another := typ.Underlying(), other.Underlying()
	if basic, ok := one.(*types.Basic); ok {
		otherBasic, ok := another.(*types.Basic)

		return ok && l.sameBasic(basic, otherBasic)
	}

	type holder interface{ Elem() types.Type } // a pointer, slice, channel or map

	holds, ok := one.(holder)
	otherHolds, otherOK := another.(holder)

	if !ok || !otherOK || kindOf(one) != kindOf(another) {
		return types.Identical(one, another)
	}

	if isMap(one) && !types.Identical(mapType(one).Key(), mapType(another).Key()) {
		return false
	}

	return l.equal(holds.Elem(), otherHolds.Elem())
}

// sameBasic reports whether both types have the same values, as int and int64 do.
func (l *layouts) sameBasic(typ, other *types.Basic) bool {
	const kinds = types.IsBoolean | types.IsInteger | types.IsUnsigned | types.IsFloat | types.IsComplex | types.IsString

	return typ.Kind() == other.Kind() || typ.Info()&types.IsInteger != 0 &&
		typ.Info()&kinds == other.Info()&kinds && l.sizes.Sizeof(typ) == l.sizes.Sizeof(other)
}

// conversionOf returns what expr converts, if that is all it does, and to which type.
func (g *generator) conversionOf(expr ast.Expr) (ast.Expr, types.Type) {
	call, ok := ast.Unparen(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || !g.pkg.TypesInfo.Types[call.Fun].IsType() {
		return nil, nil
	}

	return call.Args[0], g.typeOf(call)
}

// reinterpreted returns the pointer p of *(*T)(unsafe.Pointer(p)) or its like, without the first *,
// and the type *T.
func (g *generator) reinterpreted(expr ast.Expr) (ast.Expr, types.Type) {
	inner, typ := g.conversionOf(expr)
	if inner == nil || !isPointer(typ) {
		return nil, nil
	}

	pointer, between := g.conversionOf(inner)
	if pointer == nil || !isUnsafePointer(between) || !isPointer(g.typeOf(pointer)) {
		return nil, nil
	}

	return pointer, typ
}

// viewTexts changes each *(*string)(unsafe.Pointer(p)) where p points to a slice of bytes to
// string(String(*p)). That shares the bytes like unsafe.String, and was the way to do so before Go had
// that.
func (g *generator) viewTexts(decl ast.Decl) {
	info := g.pkg.TypesInfo

	astutil.Apply(decl, func(cursor *astutil.Cursor) bool {
		star, ok := cursor.Node().(*ast.StarExpr)
		if !ok {
			return true
		}

		pointer, typ := g.reinterpreted(star.X)
		if pointer == nil || !isString(elem(typ)) || !isBytes(elem(g.typeOf(pointer))) {
			return true
		}

		bytes := elem(g.typeOf(pointer))
		value := info.Types[star]
		value.Type = bytes
		load := &ast.StarExpr{Star: star.Star, X: pointer}
		info.Types[load] = value

		name := &ast.Ident{NamePos: star.Pos(), Name: unsafeString, Obj: nil}
		view := &ast.CallExpr{
			Fun: name, Lparen: star.Pos(), Args: []ast.Expr{load}, Ellipsis: token.NoPos, Rparen: star.End() - 1,
		}
		info.Uses[name] = types.Unsafe.Scope().Lookup(unsafeString)
		info.Types[view] = info.Types[star.X] // as it has no address either
		g.resign(view, []types.Type{bytes}, bytes)
		cursor.Replace(g.conversion(view, elem(typ), view))

		return true
	}, nil)
}

// atomicPointerCall changes a call like
//
//	atomic.LoadPointer((*unsafe.Pointer)(unsafe.Pointer(p)))
//
// to what atomic.Pointer does: unsafe.Pointer(atomic.LoadPointer(p)), where p is a pointer to one
// of another type, and the function works on those.
func (g *generator) atomicPointerCall(call *ast.CallExpr) {
	function, ok := typeutil.Callee(g.pkg.TypesInfo, call).(*types.Func)
	if !ok || atomicOp(function) == None || !strings.HasSuffix(function.Name(), "Pointer") || len(call.Args) == 0 {
		return
	}

	pointer, typ := g.reinterpreted(call.Args[0])
	if pointer != nil && isUnsafePointer(elem(typ)) && isPointer(elem(g.typeOf(pointer))) {
		g.workOn(call, atomicOp(function), pointer)
	}
}

// workOn makes call, an atomic operation on an unsafe pointer, one on what pointer points to.
func (g *generator) workOn(call *ast.CallExpr, oper Op, pointer ast.Expr) {
	target := elem(g.typeOf(pointer))
	params := slices.Repeat([]types.Type{target}, len(call.Args))
	params[0] = types.NewPointer(target)
	value := g.pkg.TypesInfo.Types[call.Args[0]] // that of a conversion too
	value.Type = target
	call.Args[0] = pointer

	for i, arg := range call.Args[1:] {
		converted := g.conversion(call, target, arg)
		g.pkg.TypesInfo.Types[converted] = value
		call.Args[i+1] = converted
	}

	if oper == AtomicStore {
		g.resign(call, params, nil)

		return
	}

	if oper == AtomicCompareAndSwap {
		g.resign(call, params, types.Typ[types.Bool])

		return
	}

	if g.ignored[call] { // and maybe deferred
		g.resign(call, params, target)

		return
	}

	inner := *call
	*call = *g.conversion(call, types.Typ[types.UnsafePointer], &inner)
	g.pkg.TypesInfo.Types[&inner] = g.pkg.TypesInfo.Types[call]
	g.resign(&inner, params, target)
}
