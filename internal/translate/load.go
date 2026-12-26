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
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// Package is a loaded Go package and its //tla: functions.
type Package struct {
	dir        string
	fset       *token.FileSet
	ssa        *ssa.Package
	Models     []*ssa.Function
	Invariants []*ssa.Function

	shims map[string]*ssa.Package // by the path of the package they replace
	calls map[token.Pos]generated // functions for single calls

	graph     graph
	followed  map[string]*ssa.Package // other packages that are translated, by path
	library   map[string]bool         // the files of those that are in the standard library
	set       map[types.Object]string // variables that no Go code sets, and the directive that does
	oldTimers bool                    // whether timers behave as before Go 1.23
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
	p := &Package{dir: dir}
	return p, p.load(nil)
}

// load loads the package from its directory, and the packages at paths, which
// share its types.
func (p *Package) load(paths []string) error {
	cfg := &packages.Config{Mode: packages.LoadSyntax | packages.NeedModule, Dir: p.dir}
	pkgs, err := packages.Load(cfg, append([]string{"."}, paths...)...)
	if err != nil {
		return fmt.Errorf("loading %s: %w", p.dir, err)
	}
	if len(pkgs) != 1+len(paths) {
		return fmt.Errorf("loading %s: found %d packages, want %d", p.dir, len(pkgs), 1+len(paths))
	}
	main := slices.IndexFunc(pkgs, func(pkg *packages.Package) bool { return !slices.Contains(paths, pkg.PkgPath) })
	pkgs[0], pkgs[main] = pkgs[main], pkgs[0]
	var errs []error
	for _, pkg := range pkgs {
		for _, e := range pkg.Errors {
			errs = append(errs, e)
		}
	}
	if len(errs) > 0 {
		return errors.Join(errs...)
	}

	// GlobalDebug keeps the source position of variable reads.
	prog, ssaPkgs := ssautil.Packages(pkgs, ssa.GlobalDebug|ssa.BareInits|ssa.InstantiateGenerics)
	if slices.Contains(ssaPkgs, nil) {
		return fmt.Errorf("loading %s: could not build SSA", p.dir)
	}
	*p = Package{dir: p.dir, graph: p.graph, fset: prog.Fset, ssa: ssaPkgs[0],
		oldTimers: hasOldTimers(pkgs[0].Module), followed: map[string]*ssa.Package{}, library: map[string]bool{}, set: map[types.Object]string{}}
	imports := map[string]*types.Package{}
	for i, pkg := range pkgs {
		for path, imported := range pkg.Imports {
			imports[path] = imported.Types
		}
		for _, file := range pkg.Syntax {
			p.addSet(file, pkg)
		}
		if i == 0 {
			continue
		}
		p.followed[pkg.PkgPath] = ssaPkgs[i]
		if p.graph.standard(pkg.PkgPath) {
			for _, file := range pkg.CompiledGoFiles {
				p.library[file] = true
			}
		}
	}
	if err := p.addShims(imports, newGenerator(pkgs)); err != nil {
		return err
	}
	prog.Build()

	for _, file := range pkgs[0].Syntax {
		if err := p.addDirectives(file, pkgs[0].TypesInfo); err != nil {
			return err
		}
	}
	if len(p.Models) == 0 {
		return fmt.Errorf("%s has no //tla:model function", p.dir)
	}
	return nil
}

// addSet finds the variables in file that the compiler or the linker sets.
func (p *Package) addSet(file *ast.File, pkg *packages.Package) {
	for _, group := range file.Comments {
		for _, c := range group.List {
			words := strings.Fields(c.Text)
			switch {
			case words[0] == "//go:linkname" && len(words) > 1:
				if v, ok := pkg.Types.Scope().Lookup(words[1]).(*types.Var); ok {
					p.set[v] = words[0]
				}
			case words[0] == "//go:embed": // for the next variable
				var next *ast.ValueSpec
				ast.Inspect(file, func(n ast.Node) bool {
					if v, ok := n.(*ast.ValueSpec); ok && next == nil && v.Pos() > c.Pos() {
						next = v
					}
					return next == nil
				})
				if next != nil {
					for _, name := range next.Names {
						p.set[pkg.TypesInfo.Defs[name]] = words[0]
					}
				}
			}
		}
	}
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
