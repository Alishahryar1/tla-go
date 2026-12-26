package translate

import (
	"fmt"
	"go/token"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// Other packages are followed, which means loaded from source and translated
// like the checked one, only once a model turns out to need them. Most models
// need few of the packages that their program is made of.

// needed is what translation panics with when it needs more packages.
type needed struct{ paths []string }

// graph is all packages of the program, by path. It has no syntax or types.
type graph map[string]*packages.Package

func loadGraph(dir string) (graph, error) {
	cfg := &packages.Config{Dir: dir, Mode: packages.NeedName | packages.NeedFiles | packages.NeedImports | packages.NeedDeps | packages.NeedModule}
	pkgs, err := packages.Load(cfg, ".")
	if err != nil {
		return nil, fmt.Errorf("loading the imports of %s: %w", dir, err)
	}
	g := graph{}
	packages.Visit(pkgs, nil, func(p *packages.Package) { g[p.PkgPath] = p })
	return g, nil
}

// standard reports whether the package at path is in the standard library.
func (g graph) standard(path string) bool { return g[path] != nil && g[path].Module == nil }

// hasModel reports whether the source of the package at path says all that it
// does. In the standard library, that is not so for packages that use unsafe or
// reflect: they work with the runtime, which can set their variables and
// implement their functions. The two exceptions use it only to compare
// addresses and to clone a map, and that is reported when it is reached.
func (g graph) hasModel(path string) bool {
	p := g[path]
	switch {
	case p == nil || slices.Contains(shimmed, path):
		return false
	case !g.standard(path) || path == "slices" || path == "maps":
		return true
	}
	return p.Imports["unsafe"] == nil && p.Imports["reflect"] == nil
}

// importers returns the packages that import path, directly or not.
func (g graph) importers(path string) []string {
	uses := map[string]bool{path: true}
	var visit func(p *packages.Package) bool
	visit = func(p *packages.Package) bool {
		used, seen := uses[p.PkgPath]
		if seen {
			return used
		}
		for _, imp := range p.Imports {
			used = visit(imp) || used
		}
		uses[p.PkgPath] = used
		return used
	}
	var out []string
	for other, p := range g {
		if visit(p) && other != path {
			out = append(out, other)
		}
	}
	return out
}

// initOrder returns the paths of all packages in the order in which Go
// initializes them: always the first by path whose imports are done.
func (g graph) initOrder() []string {
	var order []string
	done := map[string]bool{}
	paths := make([]string, 0, len(g))
	for path := range g {
		paths = append(paths, path)
	}
	slices.Sort(paths)
	for len(paths) > 0 {
		i := slices.IndexFunc(paths, func(path string) bool {
			for _, imp := range g[path].Imports {
				if !done[imp.PkgPath] {
					return false
				}
			}
			return true
		})
		done[paths[i]] = true
		order = append(order, paths[i])
		paths = slices.Delete(paths, i, i+1)
	}
	return order
}

// require makes the translation start again with the packages at paths, unless
// they are all followed already or have no model.
func (c *compiler) require(paths ...string) {
	paths = slices.DeleteFunc(slices.Clone(paths), func(path string) bool {
		return path == c.pkg.ssa.Pkg.Path() || c.pkg.followed[path] != nil || !c.pkg.imports().hasModel(path)
	})
	if len(paths) > 0 {
		panic(&needed{paths})
	}
}

// imports returns the graph of the program, loading it the first time.
func (p *Package) imports() graph {
	if p.graph == nil {
		g, err := loadGraph(p.dir)
		if err != nil {
			panic(loadError{err})
		}
		p.graph = g
	}
	return p.graph
}

// loadError is what translation panics with when loading packages fails.
type loadError struct{ error }

// needsBody makes sure that fn can be translated.
func (c *compiler) needsBody(fn *ssa.Function, pos token.Pos, doing string) {
	if len(fn.Blocks) > 0 {
		return
	}
	if obj := fn.Object(); obj != nil && obj.Pkg() != nil {
		c.require(obj.Pkg().Path())
	}
	c.unsupported(pos, "%s %s, which has no model", doing, fn)
}

// inLibrary reports whether pos is in the standard library. Reports show such
// code at the call that led there.
func (p *Package) inLibrary(pos token.Pos) bool {
	return pos.IsValid() && p.library[p.fset.Position(pos).Filename]
}

// libraryLine returns the file and line of pos, in the standard library.
func (p *Package) libraryLine(pos token.Pos) string {
	at := p.fset.Position(pos)
	return fmt.Sprintf("%s:%d", filepath.Base(at.Filename), at.Line)
}

// entry is a function that the model calls, and the first place where it does.
type entry struct {
	fn   *ssa.Function
	from token.Pos
}

func (c *compiler) entered(fn *ssa.Function, from token.Pos) {
	if !slices.ContainsFunc(c.entries, func(e entry) bool { return e.fn == fn }) {
		c.entries = append(c.entries, entry{fn, from})
	}
}

// inShim reports whether pos is in a package that stands in for a standard one.
func (p *Package) inShim(pos token.Pos) bool {
	return pos.IsValid() && strings.HasPrefix(p.fset.Position(pos).Filename, "shim/")
}

// outsideLibrary returns the call that leads to pos, which is in the standard
// library or a replacement of it, from code that is not, and the function that
// it calls.
func (c *compiler) outsideLibrary(pos token.Pos) (token.Pos, *ssa.Function) {
	var called *ssa.Function
	for c.pkg.inLibrary(pos) || c.pkg.inShim(pos) {
		var in *entry // the innermost function around pos
		for i, e := range c.entries {
			if s := e.fn.Syntax(); s != nil && s.Pos() <= pos && pos < s.End() && (in == nil || s.Pos() > in.fn.Syntax().Pos()) {
				in = &c.entries[i]
			}
		}
		if in == nil {
			break
		}
		pos, called = in.from, in.fn
	}
	return pos, called
}

// qualified returns the name of something in pkg as code in p would write it.
func (p *Package) qualified(pkg *ssa.Package, name string) string {
	if pkg == nil || pkg == p.ssa || strings.HasPrefix(pkg.Pkg.Path(), shimPath) {
		return name
	}
	return pkg.Pkg.Name() + "." + name
}
