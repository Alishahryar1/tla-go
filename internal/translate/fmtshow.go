package translate

import (
	"fmt"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// The text of a struct, slice or array for %v and %+v often follows from its type. Then a
// generated function puts it together, which takes far fewer steps than package fmt, as that
// finds the type out while the program runs.

// showing is what fmt can do with a value: it calls no methods of what is in unexported fields.
type showing struct {
	hidden bool // whether the value itself is from such a field
	inside bool // whether that is also so for the exported fields in it
	plus   bool // whether to show the names of fields
}

// field returns the access to a field of a value.
func (s showing) field(field *types.Var) showing {
	s.inside = s.inside || !field.Exported() && !field.Embedded()
	s.hidden = s.inside || !field.Exported()

	return s
}

// element returns the access to an element of a value.
func (s showing) element() showing {
	s.inside = s.inside || s.hidden

	return s
}

// shower has the names of the generated functions by type. A name is empty if there can be no
// such function, or not yet.
type shower map[showing]*typeutil.Map

// show returns the name of the function that returns the text of a value of type typ that is
// part of another one.
func (g *generator) show(typ types.Type, how showing) (string, bool) {
	known := g.shows[how]
	if known == nil {
		known = new(typeutil.Map)
		g.shows[how] = known
	}

	if name, ok := known.At(typ).(string); ok {
		return name, name != ""
	}

	known.Set(typ, "") // for types that have themselves in them

	body, ok := g.showBody(typ, how)
	if !ok {
		return "", false
	}

	g.shown++
	name := fmt.Sprintf("show%d", g.shown)
	fmt.Fprintf(g.src[pathErrors], "func %s(v %s) string {\n%s}\n\n", name, g.alias(typ), body)
	known.Set(typ, name)

	return name, true
}

// showBody returns the code of that function.
func (g *generator) showBody(typ types.Type, how showing) (string, bool) {
	if formatsAlone(typ) || isPointer(typ) || lockIn(typ) != "" || isMoment(typ) {
		return "", false
	}

	switch {
	case types.IsInterface(typ):
		return fmt.Sprintf("\treturn nestedText(%q, v)\n", how.format()), !how.hidden
	case how.hidden || !hasText(typ):
		return g.showPlain(typ, how)
	case isError(typ):
		return "\treturn v.Error()\n", true
	default:
		return "\treturn v.String()\n", true
	}
}

// showPlain does it without the methods of the value.
func (g *generator) showPlain(typ types.Type, how showing) (string, bool) {
	switch {
	case isNumber(typ):
		return "\treturn " + digits("v", typ) + "\n", true
	case isString(typ):
		return "\treturn string(v)\n", true
	case isBool(typ):
		return "\tif v {\n\t\treturn \"true\"\n\t}\n\treturn \"false\"\n", true
	default:
		return g.showParts(typ, how)
	}
}

// showParts does it for types that consist of others.
func (g *generator) showParts(typ types.Type, how showing) (string, bool) {
	var elem types.Type

	switch typ := typ.Underlying().(type) {
	case *types.Struct:
		return g.showFields(typ, how)
	case *types.Slice:
		elem = typ.Elem()
	case *types.Array:
		elem = typ.Elem()
	default:
		return "", false
	}

	name, canShow := g.show(elem, how.element())

	return fmt.Sprintf(`	text := "["
	for i := range v {
		if i > 0 {
			text += " "
		}
		text += %s(v[i])
	}
	return text + "]"
`, name), canShow
}

func (g *generator) showFields(structure *types.Struct, how showing) (string, bool) {
	if structure.NumFields() == 0 {
		return "\treturn \"{}\"\n", true
	}

	parts := make([]string, structure.NumFields())

	for index := range parts {
		field := structure.Field(index)

		name, ok := g.show(field.Type(), how.field(field))
		if !ok {
			return "", false
		}

		parts[index] = fmt.Sprintf("%s(%s[%s](v, %d))", name, fieldCall, g.alias(field.Type()), index)
		if how.plus {
			parts[index] = fmt.Sprintf("%q + %s", field.Name()+":", parts[index])
		}
	}

	return "\treturn " + strings.Join(append([]string{`"{"`}, strings.Join(parts, ` + " " + `), `"}"`), " + ") + "\n", true
}

// format returns the verb for a value that is shown so.
func (s showing) format() string {
	if s.plus {
		return "%+v"
	}

	return "%v"
}

// isShower reports whether function is one of the generated ones, or showTarget.
func isShower(function *ssa.Function) bool {
	return isShim(function) && strings.HasPrefix(function.Name(), "show")
}

// formatsAlone reports whether fmt does not show values of type typ as others of its kind.
func formatsAlone(typ types.Type) bool { return hasFormat(typ) || isReflectType(typ, "Value") }

// fieldCall is the name of the generic function that returns a field of a struct, by its index,
// even if only the package of the struct can use it.
const fieldCall = "field"

func isField(call *ssa.CallCommon) bool {
	function := call.StaticCallee()

	return function != nil && function.Origin() != nil && isShim(function.Origin()) &&
		function.Origin().Name() == fieldCall
}

// callField translates such a call.
func (c *compiler) callField(cur *run, call *ssa.Call) string {
	index := int(as[ssa.Const](call.Call.Args[1]).Int64())
	first := strconv.Itoa(offset(structType(call.Call.Args[0].Type()), index) + 1)

	return c.bind(cur, call, inside(c.operand(cur, call.Call.Args[0], c.pos(call)), first, call.Type()))
}

// showAddress translates how package fmt gets the number of an address. In Go, that is another one
// each time the program runs, but here it would always be the same. So the check stops, unless
// nobody can see the text.
func (c *compiler) showAddress(cur *run, inst *ssa.Convert) string {
	addr, pos := cur.part(c.operand(cur, inst.X, c.pos(inst)), heldValue), c.pos(inst)
	why := c.unsupportedError(pos, "the text of a pointer, which is another one each time a program runs")

	for _, frame := range slices.Backward(cur.frames) {
		if isUnseen(frame.fn) {
			return c.bind(cur, inst, c.fromInt(addr))
		}

		if c.isOwn(frame.fn) {
			return c.refuseIf(cur, []string{addr + " # 0"}, why) + c.bind(cur, inst, c.fromInt(addr))
		}
	}

	seen := addr + " # 0"
	if cur.mode == stepping {
		seen, c.uses.unseen = fmt.Sprintf("%s # 0 /\\ ~NobodySees(%s)", addr, cur.base), true
	}

	return c.refuseIf(cur, []string{seen}, why) + c.bind(cur, inst, c.fromInt(addr))
}

// isUnseen reports whether function formats a text that nobody can see.
func isUnseen(function *ssa.Function) bool {
	return isShim(function) && strings.HasPrefix(strings.ToLower(function.Name()), printer)
}

// isOwn reports whether function is from the program, and not from the standard library.
func (c *compiler) isOwn(function *ssa.Function) bool {
	for function.Parent() != nil {
		function = function.Parent()
	}

	if function.Origin() != nil {
		function = function.Origin()
	}

	return function.Pkg != nil && !isShim(function) && !c.pkg.graph.standard(function.Pkg.Pkg.Path())
}

// writeUnseen writes what tells whether nobody can see a text that the last function of a stack
// makes: the one that wants it only prints, and has not called code of the program for it.
func (c *compiler) writeUnseen(out *strings.Builder) {
	if !c.uses.unseen {
		return
	}

	var unseen, own []string

	for _, place := range c.reached {
		switch function := place.block.Parent(); {
		case isUnseen(function):
			unseen = append(unseen, strconv.Quote(place.pc))
		case c.isOwn(function):
			own = append(own, strconv.Quote(place.pc))
		}
	}

	fmt.Fprintf(out, `NobodySees(stack) ==
  \E i \in DOMAIN stack :
     /\ stack[i].pc \in {%s}
     /\ \A j \in (i + 1)..Len(stack) : stack[j].pc \notin {%s}

`, strings.Join(unseen, ", "), strings.Join(own, ", "))
}
