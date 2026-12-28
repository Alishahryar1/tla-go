package translate

import (
	"fmt"
	"go/types"
	"strconv"
	"strings"
)

// typeName returns the name that %T shows for typ, which is that of package
// reflect, or "" if it is not known.
func typeName(typ types.Type) string {
	namer := new(typeNamer)

	name := namer.name(typ)
	if namer.unknown {
		return ""
	}

	return name
}

// realName returns the name of a type of a replaced package that programs can
// tell apart in Go, or "" for the others, which differ from the original ones.
func realName(name string) string {
	switch name {
	case "errors.errorString", "context.canceledError":
		return "errors.errorString"
	case "errors.wrapError":
		return "fmt.wrapError"
	case "errors.wrapErrors":
		return "fmt.wrapErrors"
	case "errors.joinError", "context.deadlineExceededError":
		return name
	default:
		return ""
	}
}

type typeNamer struct {
	full    bool // whether packages have their path, as in type arguments
	unknown bool
}

func (n *typeNamer) name(typ types.Type) string {
	switch typ := types.Unalias(typ).(type) {
	case *types.Basic: // not byte or rune
		return types.Typ[typ.Kind()].Name()
	case *types.Named:
		return n.named(typ)
	case *types.Pointer:
		return "*" + n.name(typ.Elem())
	case *types.Slice:
		return "[]" + n.name(typ.Elem())
	case *types.Array:
		return fmt.Sprintf("[%d]%s", typ.Len(), n.name(typ.Elem()))
	case *types.Map:
		return "map[" + n.name(typ.Key()) + "]" + n.name(typ.Elem())
	case *types.Chan:
		return n.channel(typ)
	case *types.Signature:
		return "func" + n.signature(typ)
	default:
		return n.members(typ)
	}
}

// members returns the name of a struct or interface without a name of its own.
func (n *typeNamer) members(typ types.Type) string {
	var (
		kind string
		list []string
	)

	switch typ := typ.(type) {
	case *types.Struct:
		kind = "struct"

		for i := range typ.NumFields() {
			list = append(list, n.field(typ.Field(i), typ.Tag(i)))
		}
	case *types.Interface:
		kind = "interface"

		for method := range typ.Methods() {
			name := method.Name() + n.signature(method.Signature())
			if !method.Exported() {
				name = n.pkg(method.Pkg()) + name
			}

			list = append(list, name)
		}
	default:
		n.unknown = true
	}

	if len(list) == 0 {
		return kind + " {}"
	}

	return kind + " { " + strings.Join(list, "; ") + " }"
}

func (n *typeNamer) field(field *types.Var, tag string) string {
	text := n.name(field.Type())

	if !field.Embedded() {
		text = field.Name() + " " + text
		if n.full && !field.Exported() {
			text = field.Pkg().Path() + "." + text
		}
	}

	if tag != "" {
		text += " " + strconv.Quote(tag)
	}

	return text
}

func (n *typeNamer) named(typ *types.Named) string {
	obj := typ.Obj()

	pkg := obj.Pkg()
	if pkg == nil { // error
		return obj.Name()
	}

	if path, ok := strings.CutPrefix(pkg.Path(), shimPath); ok {
		name := realName(path + "." + obj.Name())
		n.unknown = n.unknown || name == ""

		return name
	}

	n.unknown = n.unknown || n.full && obj.Parent() != pkg.Scope() // Go numbers local types
	name := n.pkg(pkg) + obj.Name()

	if typ.TypeArgs().Len() == 0 {
		return name
	}

	inner := typeNamer{full: true, unknown: n.unknown}

	args := make([]string, typ.TypeArgs().Len())
	for i := range args {
		args[i] = inner.name(typ.TypeArgs().At(i))
	}

	n.unknown = inner.unknown

	return name + "[" + strings.Join(args, ",") + "]"
}

func (n *typeNamer) pkg(pkg *types.Package) string {
	if n.full {
		return realPath(pkg) + "."
	}

	return pkg.Name() + "."
}

func (n *typeNamer) channel(typ *types.Chan) string {
	name := n.name(typ.Elem())

	if typ.Dir() == types.SendOnly {
		return "chan<- " + name
	}

	if typ.Dir() == types.RecvOnly {
		return "<-chan " + name
	}

	if inner, ok := types.Unalias(typ.Elem()).(*types.Chan); ok && inner.Dir() == types.RecvOnly {
		name = "(" + name + ")"
	}

	return "chan " + name
}

func (n *typeNamer) signature(typ *types.Signature) string {
	text := n.tuple(typ.Params(), typ.Variadic())

	switch results := typ.Results(); results.Len() {
	case 0:
		return text
	case 1:
		return text + " " + n.name(results.At(0).Type())
	default:
		return text + " " + n.tuple(results, false)
	}
}

func (n *typeNamer) tuple(tuple *types.Tuple, variadic bool) string {
	names := make([]string, tuple.Len())

	for i := range names {
		typ := tuple.At(i).Type()
		if list, ok := typ.(*types.Slice); ok && variadic && i == len(names)-1 {
			names[i] = "..." + n.name(list.Elem())
		} else {
			names[i] = n.name(typ)
		}
	}

	return "(" + strings.Join(names, ", ") + ")"
}
