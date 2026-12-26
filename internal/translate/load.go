// Package translate turns Go packages into TLA+ modules.
//
// It works from go/ssa, not from syntax, so a construct is supported when the
// SSA instructions it compiles to are. Anything else is reported as an
// *UnsupportedError: it is never skipped, because a skipped instruction could
// hide a bug.
package translate

import (
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// Package is a loaded Go package and its //tla: functions.
type Package struct {
	fset       *token.FileSet
	ssa        *ssa.Package
	Models     []*ssa.Function
	Invariants []*ssa.Function

	shims map[string]*ssa.Package // by the path of the package they replace
	calls map[token.Pos]generated // functions for single calls
}

// UnsupportedError reports Go code that cannot be translated yet.
type UnsupportedError struct {
	Pos  token.Position
	What string
}

func (e *UnsupportedError) Error() string {
	return fmt.Sprintf("%s: not supported yet: %s", e.Pos, e.What)
}

// Load loads the package in dir and finds its models and invariants.
func Load(dir string) (*Package, error) {
	cfg := &packages.Config{Mode: packages.LoadSyntax, Dir: dir}
	pkgs, err := packages.Load(cfg, ".")
	if err != nil {
		return nil, fmt.Errorf("loading %s: %w", dir, err)
	}
	if len(pkgs) != 1 {
		return nil, fmt.Errorf("loading %s: found %d packages, want 1", dir, len(pkgs))
	}
	var errs []error
	for _, e := range pkgs[0].Errors {
		errs = append(errs, e)
	}
	if len(errs) > 0 {
		return nil, errors.Join(errs...)
	}

	// GlobalDebug keeps the source position of variable reads.
	prog, ssaPkgs := ssautil.Packages(pkgs, ssa.GlobalDebug|ssa.BareInits|ssa.InstantiateGenerics)
	if ssaPkgs[0] == nil {
		return nil, fmt.Errorf("loading %s: could not build SSA", dir)
	}
	p := &Package{fset: prog.Fset, ssa: ssaPkgs[0]}
	imports := map[string]*types.Package{}
	for path, imported := range pkgs[0].Imports {
		imports[path] = imported.Types
	}
	if err := p.addShims(imports, newGenerator(pkgs[0])); err != nil {
		return nil, err
	}
	prog.Build()

	for _, file := range pkgs[0].Syntax {
		if err := p.addDirectives(file, pkgs[0].TypesInfo); err != nil {
			return nil, err
		}
	}
	if len(p.Models) == 0 {
		return nil, fmt.Errorf("%s has no //tla:model function", dir)
	}
	return p, nil
}

func (p *Package) addDirectives(file *ast.File, info *types.Info) error {
	attached := map[*ast.Comment]bool{}
	for _, decl := range file.Decls {
		fd, ok := decl.(*ast.FuncDecl)
		if !ok || fd.Doc == nil {
			continue
		}
		for _, c := range fd.Doc.List {
			name, ok := strings.CutPrefix(c.Text, "//tla:")
			if !ok {
				continue
			}
			attached[c] = true
			obj := info.Defs[fd.Name].(*types.Func)
			sig := obj.Signature()
			plain := sig.Recv() == nil && sig.TypeParams().Len() == 0 && sig.Params().Len() == 0
			switch strings.TrimSpace(name) {
			case "model":
				if !plain || sig.Results().Len() != 0 {
					return p.errorf(fd.Pos(), "//tla:model function %s must look like func()", fd.Name.Name)
				}
				p.Models = append(p.Models, p.ssa.Prog.FuncValue(obj))
			case "invariant":
				if !plain || sig.Results().Len() != 1 || !types.Identical(sig.Results().At(0).Type(), types.Typ[types.Bool]) {
					return p.errorf(fd.Pos(), "//tla:invariant function %s must look like func() bool", fd.Name.Name)
				}
				p.Invariants = append(p.Invariants, p.ssa.Prog.FuncValue(obj))
			default:
				return p.errorf(c.Pos(), "unknown directive %s", c.Text)
			}
		}
	}
	// A directive that is not on a function would otherwise do nothing, silently.
	for _, group := range file.Comments {
		for _, c := range group.List {
			if strings.HasPrefix(c.Text, "//tla:") && !attached[c] {
				return p.errorf(c.Pos(), "%s is not in the doc comment of a function", c.Text)
			}
		}
	}
	return nil
}

func (p *Package) errorf(pos token.Pos, format string, args ...any) error {
	return fmt.Errorf("%s: %s", p.fset.Position(pos), fmt.Sprintf(format, args...))
}
