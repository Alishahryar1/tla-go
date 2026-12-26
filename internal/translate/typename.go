package translate

import (
	"fmt"
	"go/types"
	"strconv"
	"strings"
)

// typeName returns the name that %T shows for t, which is that of package
// reflect, or "" if it is not known.
func typeName(t types.Type) string {
	var w typeNamer
	w.write(t)
	if w.unknown {
		return ""
	}
	return w.String()
}

// realNames has the names of the types of replaced packages that programs can
// tell apart in Go. The rest differ from the original ones.
var realNames = map[string]string{
	"errors.errorString":            "errors.errorString",
	"errors.wrapError":              "fmt.wrapError",
	"errors.wrapErrors":             "fmt.wrapErrors",
	"errors.joinError":              "errors.joinError",
	"context.canceledError":         "errors.errorString",
	"context.deadlineExceededError": "context.deadlineExceededError",
}

type typeNamer struct {
	strings.Builder
	full    bool // whether packages have their path, as in type arguments
	unknown bool
}

func (w *typeNamer) write(t types.Type) {
	switch t := types.Unalias(t).(type) {
	case *types.Basic: // not byte or rune
		w.WriteString(types.Typ[t.Kind()].Name())
	case *types.Named:
		w.named(t)
	case *types.Pointer:
		w.WriteString("*")
		w.write(t.Elem())
	case *types.Slice:
		w.WriteString("[]")
		w.write(t.Elem())
	case *types.Array:
		fmt.Fprintf(w, "[%d]", t.Len())
		w.write(t.Elem())
	case *types.Map:
		w.WriteString("map[")
		w.write(t.Key())
		w.WriteString("]")
		w.write(t.Elem())
	case *types.Chan:
		w.channel(t)
	case *types.Signature:
		w.WriteString("func")
		w.signature(t)
	case *types.Struct:
		w.WriteString("struct {")
		for i := range t.NumFields() {
			w.separate(i)
			if f := t.Field(i); !f.Embedded() {
				if w.full && !f.Exported() {
					w.WriteString(f.Pkg().Path() + ".")
				}
				w.WriteString(f.Name() + " ")
			}
			w.write(t.Field(i).Type())
			if tag := t.Tag(i); tag != "" {
				w.WriteString(" " + strconv.Quote(tag))
			}
		}
		w.end(t.NumFields())
	case *types.Interface:
		w.WriteString("interface {")
		for i := range t.NumMethods() {
			w.separate(i)
			m := t.Method(i)
			if !m.Exported() {
				w.pkg(m.Pkg())
			}
			w.WriteString(m.Name())
			w.signature(m.Signature())
		}
		w.end(t.NumMethods())
	default:
		w.unknown = true
	}
}

// separate comes before field or method i, and end after all n of them.
func (w *typeNamer) separate(i int) {
	if i > 0 {
		w.WriteString(";")
	}
	w.WriteString(" ")
}

func (w *typeNamer) end(n int) {
	if n > 0 {
		w.WriteString(" ")
	}
	w.WriteString("}")
}

func (w *typeNamer) named(t *types.Named) {
	obj := t.Obj()
	pkg := obj.Pkg()
	if pkg == nil { // error
		w.WriteString(obj.Name())
		return
	}
	if path, ok := strings.CutPrefix(pkg.Path(), shimPath); ok {
		name := realNames[path+"."+obj.Name()]
		w.unknown = w.unknown || name == ""
		w.WriteString(name)
		return
	}
	w.unknown = w.unknown || w.full && obj.Parent() != pkg.Scope() // Go numbers local types
	w.pkg(pkg)
	w.WriteString(obj.Name())
	if t.TypeArgs().Len() == 0 {
		return
	}
	full := w.full
	w.full = true
	for i := range t.TypeArgs().Len() {
		w.WriteString([]string{"[", ","}[min(i, 1)])
		w.write(t.TypeArgs().At(i))
	}
	w.WriteString("]")
	w.full = full
}

func (w *typeNamer) pkg(p *types.Package) {
	name := p.Name()
	if w.full {
		name = p.Path()
	}
	w.WriteString(name + ".")
}

func (w *typeNamer) channel(t *types.Chan) {
	w.WriteString(map[types.ChanDir]string{types.SendRecv: "chan ", types.SendOnly: "chan<- ", types.RecvOnly: "<-chan "}[t.Dir()])
	if elem, ok := types.Unalias(t.Elem()).(*types.Chan); ok && t.Dir() == types.SendRecv && elem.Dir() == types.RecvOnly {
		w.WriteString("(")
		defer w.WriteString(")")
	}
	w.write(t.Elem())
}

func (w *typeNamer) signature(t *types.Signature) {
	w.tuple(t.Params(), t.Variadic())
	switch t.Results().Len() {
	case 0:
	case 1:
		w.WriteString(" ")
		w.write(t.Results().At(0).Type())
	default:
		w.WriteString(" ")
		w.tuple(t.Results(), false)
	}
}

func (w *typeNamer) tuple(t *types.Tuple, variadic bool) {
	w.WriteString("(")
	for i := range t.Len() {
		if i > 0 {
			w.WriteString(", ")
		}
		typ := t.At(i).Type()
		if s, ok := typ.(*types.Slice); ok && variadic && i == t.Len()-1 {
			w.WriteString("...")
			typ = s.Elem()
		}
		w.write(typ)
	}
	w.WriteString(")")
}
