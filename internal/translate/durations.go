package translate

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/packages"
)

// For package types, one that is defined as time.Duration is only an integer. The code tells what
// it is, so this looks there and leaves a mark next to the type, for isDuration.

// durationMark is the name of the mark for typ. No type in a program has such a name.
func durationMark(typ types.Object) string { return typ.Name() + " is a duration" }

// durationsFound is the name of the mark in a package that was only listed, once it has the others.
const durationsFound = "durations are marked"

func mark(scope *types.Scope, name string) {
	scope.Insert(types.NewTypeName(token.NoPos, nil, name, types.Typ[types.Invalid]))
}

// findDurations marks the types in a package with code that are defined as durations, and those
// of other packages that it uses.
func (s *source) findDurations(pkg *packages.Package) {
	if len(pkg.Errors) > 0 {
		return
	}

	if pkg.Module != nil { // the standard library has none that others can use
		for _, known := range pkg.TypesInfo.Types {
			s.findDefinition(known.Type)
		}
	}

	definitions := map[types.Object]types.Type{}

	for _, file := range pkg.Syntax {
		ast.Inspect(file, func(node ast.Node) bool {
			if spec, ok := node.(*ast.TypeSpec); ok && pkg.TypesInfo.Defs[spec.Name] != nil {
				definitions[pkg.TypesInfo.Defs[spec.Name]] = pkg.TypesInfo.TypeOf(spec.Type)
			}

			return true
		})
	}

	for obj := range definitions {
		if isDefinedAsDuration(obj, definitions) && !isDuration(obj.Type()) {
			mark(obj.Parent(), durationMark(obj))
		}
	}
}

// isDefinedAsDuration reports whether obj is, or as another type for which that is so.
func isDefinedAsDuration(obj types.Object, definitions map[types.Object]types.Type) bool {
	for next := definitions[obj]; next != nil; {
		if isDuration(next) {
			return true
		}

		named, ok := types.Unalias(next).(*types.Named)
		if !ok {
			return false
		}

		next = definitions[named.Obj()]
	}

	return false
}

// integerType returns the name of typ, or of what it points to, if it is of a type in a package
// that is defined as int64 or as another such type.
func integerType(typ types.Type) *types.TypeName {
	if pointer, ok := types.Unalias(typ).(*types.Pointer); ok {
		typ = pointer.Elem()
	}

	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj().Pkg() == nil || !types.Identical(named.Underlying(), types.Typ[types.Int64]) {
		return nil
	}

	return named.Obj()
}

// findDefinition marks typ, or what it points to, if it is from a package that was only listed
// and is defined as a duration. That takes the declarations in the package, but no code.
func (s *source) findDefinition(typ types.Type) {
	name := integerType(typ)
	if name == nil {
		return
	}

	listed := s.pkgs[name.Pkg().Path()]
	if listed == nil || listed.checked || listed.Module == nil {
		return
	}

	scope := listed.Types.Scope()
	if scope.Lookup(durationsFound) != nil {
		return
	}

	mark(scope, durationsFound)

	copied := *listed.Package
	code := &reading{Package: &copied, checked: true, done: nil}
	s.check(code)
	s.findDurations(code.Package)

	for _, name := range code.Types.Scope().Names() {
		if obj := scope.Lookup(name); obj != nil && isDuration(code.Types.Scope().Lookup(name).Type()) {
			mark(scope, durationMark(obj))
		}
	}
}
