package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// jumping matches a function in assembly that does nothing but jump to another one, which then
// gets its arguments. Such a function is one of another package under a new name.
var jumping = regexp.MustCompile(`(?m)^TEXT\s+·(\w+)\(SB\).*\n\s*(?:JMP|B)\s+([\w∕.]*)·(\w+)\(SB\)`)

// symbol is where a function is: the path of its package, and its name.
type symbol struct{ pkg, name string }

// addJumps finds the functions of pkg that only jump to others.
func (p *Package) addJumps(pkg *packages.Package) error {
	for _, file := range pkg.OtherFiles {
		if filepath.Ext(file) != ".s" {
			continue
		}

		text, err := fs.ReadFile(os.DirFS(filepath.Dir(file)), filepath.Base(file))
		if err != nil {
			return fmt.Errorf("reading the assembly of package %s: %w", pkg.PkgPath, err)
		}

		for _, match := range jumping.FindAllStringSubmatch(string(text), -1) {
			target := strings.ReplaceAll(match[2], "∕", "/")
			if target == "" {
				target = pkg.PkgPath
			}

			p.jumps[symbol{pkg.PkgPath, match[1]}] = symbol{target, match[3]}
		}
	}

	return nil
}

// addLink notes what a go:linkname directive in the package at path says, if that names two
// functions: if the first one has no body, calls of it go to the second one.
func (p *Package) addLink(path string, names []string) {
	if len(names) == 1 {
		return
	}

	slash := strings.LastIndex(names[1], "/") + 1

	pkg, name, ok := strings.Cut(names[1][slash:], ".")
	from, target := symbol{path, names[0]}, symbol{names[1][:slash] + pkg, name}

	if ok && token.IsIdentifier(name) && from != target { // and not a method
		p.jumps[from] = target
	}
}

// behind returns the function that one without a body jumps to, or else that itself. Both can have
// different types. Then the model of one may not do for the other.
func (p *Package) behind(function *ssa.Function) *ssa.Function {
	target, ok := p.jumps[symbol{function.Pkg.Pkg.Path(), function.Name()}]
	if !ok || len(function.Blocks) > 0 || function.Signature.Recv() != nil {
		return function
	}

	for _, pkg := range function.Prog.AllPackages() {
		if pkg.Pkg.Path() != target.pkg {
			continue
		}

		if other := pkg.Func(target.name); other != nil && types.Identical(other.Signature, function.Signature) {
			return p.function(other)
		}
	}

	return function
}
