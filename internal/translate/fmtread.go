package translate

import (
	"fmt"
	"go/types"
	"strings"
)

// reader writes the code that reads what fmt reads to show a value.
type reader struct {
	*formatter

	methods bool // whether fmt calls the methods of values
	names   int  // how many variables the code has
}

// readArg adds code that reads an argument, or returns why it cannot.
func (f *formatter) readArg(verb string, typ types.Type, param, val string) string {
	letter := verb[len(verb)-1]
	goSyntax := letter == 'v' && strings.Contains(verb, "#")

	if _, basic := typ.Underlying().(*types.Basic); !basic && f.hasFormatter() {
		return fmt.Sprintf("%%%s for a value that may format itself", verb)
	}

	read := &reader{f, strings.IndexByte("vsqxX", letter) >= 0 && !goSyntax, 0}

	if holdsAny(typ) {
		f.body.WriteString("\t" + read.dynamic(param) + "\n")

		return ""
	}

	code, ok := read.value(typ, val, true, 0)
	if !ok || goSyntax && hasMethod(typ, "GoString", types.Typ[types.String]) {
		return fmt.Sprintf("%%%s for a value of type %s", verb, shortName(typ))
	}

	if code != "" {
		fmt.Fprintf(&f.body, "\t%s, _ := %s.(%s)\n\t%s\n", val, param, f.alias(typ), code)
	}

	return ""
}

// dynamic reads the value in an interface. The check fails if it is one that would
// need code of its own.
func (r *reader) dynamic(val string) string {
	if r.methods {
		return printer + "V(" + val + ")"
	}

	return "if " + val + " != nil { basicText(" + val + ") }"
}

// value returns code that reads what fmt shows of val, a variable or a part of one.
// Reading the variable itself needs no code. fmt follows a pointer only at the top.
func (r *reader) value(typ types.Type, val string, top bool, depth int) (string, bool) {
	const deepest = 10
	if depth > deepest {
		return "", false
	}

	if r.methods && (isError(typ) || hasMethod(typ, stringMethod, types.Typ[types.String])) {
		return r.method(typ, val)
	}

	switch under := typ.Underlying().(type) {
	case *types.Basic, *types.Chan, *types.Signature:
		return "", true
	case *types.Pointer:
		if !top {
			return "", true
		}

		return r.target(under.Elem(), val, depth)
	case *types.Interface:
		return r.dynamic(val), true
	default:
		return r.parts(under, val, depth)
	}
}

// parts does what value does for types that consist of others.
func (r *reader) parts(typ types.Type, val string, depth int) (string, bool) {
	switch under := typ.(type) {
	case *types.Struct:
		return r.fields(under, val, depth)
	case *types.Array:
		return r.elements(under, under.Elem(), val, depth)
	case *types.Slice:
		return r.elements(under, under.Elem(), val, depth)
	case *types.Map:
		return r.entries(under, val, depth)
	default:
		return "", false
	}
}

// target reads what a pointer points to, which fmt shows only for some types.
func (r *reader) target(typ types.Type, val string, depth int) (string, bool) {
	if _, basic := typ.Underlying().(*types.Basic); basic {
		return "", true
	}

	r.names++
	name := fmt.Sprintf("p%d", r.names)
	code, ok := r.value(typ, name, false, depth+1)

	return fmt.Sprintf("if %s != nil { %s := *%s; _ = %s; %s }", val, name, val, name, code), ok
}

// entries reads a map. That needs no order if there is nothing more to read in the
// entries.
func (r *reader) entries(typ *types.Map, val string, depth int) (string, bool) {
	key, keyRead := r.value(typ.Key(), val, false, depth+1)
	elem, elemRead := r.value(typ.Elem(), val, false, depth+1)

	return "_ = len(" + val + ")", keyRead && elemRead && key == "" && elem == ""
}

// method calls the method of val that returns its text.
func (r *reader) method(typ types.Type, val string) (string, bool) {
	if isDuration(typ) || isMoment(typ) { // theirs only read the value
		return "", true
	}

	name, needed := stringMethod, "interface{ String() string }"
	if isError(typ) {
		name, needed = "Error", "error"
	}

	r.names++
	text := fmt.Sprintf("m%d", r.names)
	code := fmt.Sprintf("if %s, _ := any(%s).(%s); %s != nil { %s.%s() }", text, val, needed, text, text, name)

	if _, ok := typ.Underlying().(*types.Pointer); ok { // Go prints <nil> for nil
		code = fmt.Sprintf("if %s != nil { %s }", val, code)
	}

	return code, r.known(typ, name)
}

// elements reads the elements of a slice or an array.
func (r *reader) elements(container, typ types.Type, val string, depth int) (string, bool) {
	r.names++
	elem := fmt.Sprintf("%s[i%d]", val, r.names)
	index := fmt.Sprintf("i%d", r.names)
	code, readable := r.value(typ, elem, false, depth+1)

	if _, array := container.Underlying().(*types.Array); code == "" && array {
		return "", readable // val is a copy already
	}

	if code == "" {
		return fmt.Sprintf("if len(%s) > 0 { look(%s) }", val, val), readable
	}

	return fmt.Sprintf("for %s := range %s { _ = %s; %s }", index, val, elem, code), readable
}

// fields reads the fields of a struct. fmt does not call the methods of what is in an
// unexported field, and code outside the package of the struct cannot use the field.
func (r *reader) fields(structure *types.Struct, val string, depth int) (string, bool) {
	var parts []string

	for field := range structure.Fields() {
		if isMutex(field.Type()) || anyCell(field.Type(), isMutex) {
			return "", false
		}

		inner := *r
		inner.methods = r.methods && field.Exported()

		code, ok := inner.value(field.Type(), val+"."+field.Name(), false, depth+1)
		if !ok || code != "" && !field.Exported() {
			return "", false
		}

		r.names = inner.names

		if code != "" {
			parts = append(parts, code)
		}
	}

	return strings.Join(parts, "; "), true
}
