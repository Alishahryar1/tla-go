package translate

import (
	"bytes"
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// Other packages are followed, which means loaded from source and translated
// like the checked one, only once a model turns out to need them. Most models
// need few of the packages that their program is made of.

// graph is all packages of the program, by path. It has the types that they export, but no syntax.
type graph map[string]*packages.Package

// list finds the packages of the program.
func (p *Package) list(ctx context.Context, tags string) error {
	cfg := new(packages.Config)
	cfg.Context = ctx
	cfg.Dir = p.dir
	cfg.Env = environment()
	cfg.BuildFlags = buildFlags(tags)
	cfg.Mode = packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles | packages.NeedImports |
		packages.NeedEmbedFiles |
		packages.NeedDeps | packages.NeedExportFile | packages.NeedTypes | packages.NeedTypesSizes | packages.NeedModule

	pkgs, err := packages.Load(cfg, ".")
	if err != nil {
		return fmt.Errorf("loading %s: %w", p.dir, err)
	}

	if len(pkgs) != 1 {
		return fmt.Errorf("loading %s: %w: %d instead of 1", p.dir, errPackages, len(pkgs))
	}

	p.path, p.graph = pkgs[0].PkgPath, graph{}

	packages.Visit(pkgs, nil, func(other *packages.Package) { p.graph[other.PkgPath] = other })

	return nil
}

// standard reports whether the package at path is in the standard library.
func (g graph) standard(path string) bool { return g[path] != nil && g[path].Module == nil }

// hasModel reports whether the source of the package at path says all that it
// does. In the standard library, that is not so for packages that use unsafe: they
// work with the runtime, which can set their variables and implement their functions.
func (g graph) hasModel(path string) bool {
	pkg := g[path]
	switch {
	case pkg == nil || slices.Contains(shimmed(), path) && !slices.Contains(shimmedInPart(), path):
		return false
	case !g.standard(path) || slices.Contains(readable(), path):
		return true
	}

	return pkg.Imports[pathUnsafe] == nil || !slices.ContainsFunc(pkg.GoFiles, usesUnsafe)
}

// usesUnsafe reports whether the code in file uses package unsafe, or shares a variable with
// another package. Most files that import it as _ only let others call their functions.
func usesUnsafe(file string) bool {
	syntax := parsed(file, parser.ParseComments)

	return slices.ContainsFunc(syntax.Imports, func(spec *ast.ImportSpec) bool {
		return spec.Path.Value == `"unsafe"` && (spec.Name == nil || spec.Name.Name != "_")
	}) || slices.ContainsFunc(syntax.Decls, func(decl ast.Decl) bool {
		general, ok := decl.(*ast.GenDecl)

		return ok && general.Tok == token.VAR && slices.ContainsFunc(general.Specs, func(spec ast.Spec) bool {
			return slices.ContainsFunc(as[ast.ValueSpec](spec).Names, func(name *ast.Ident) bool {
				return isLinked(syntax, name.Name)
			})
		})
	})
}

// isLinked reports whether a comment gives what has this name in the file a name in another
// package too.
func isLinked(syntax *ast.File, name string) bool {
	return slices.ContainsFunc(syntax.Comments, func(group *ast.CommentGroup) bool {
		return slices.ContainsFunc(group.List, func(comment *ast.Comment) bool {
			words := strings.Fields(comment.Text)

			return len(words) > 1 && words[0] == "//go:linkname" && words[1] == name
		})
	})
}

// parsed returns the syntax of a file.
func parsed(file string, how parser.Mode) *ast.File {
	syntax, err := parser.ParseFile(token.NewFileSet(), file, nil, how|parser.SkipObjectResolution)
	if err != nil {
		panic(loadError{err})
	}

	return syntax
}

// readable returns the packages that are exceptions to that. They use it only to compare
// addresses, to clone a map, for errors that the runtime has too, in what is replaced,
// and for values of types that the package does not know. The one about the processor has
// variables that the runtime sets. As it does not in models, these have no processor with
// features that some lack, and so the code for those does not run.
func readable() []string {
	return []string{
		"slices", "maps", pathStrings, pathBytes, pathBinary, pathMath, pathBits, pathRand, pathRandV2, pathLite, pathNumbers,
		pathSlog, pathReflect, pathCPU, pathUnique, pathNet, pathPoll, "hash/crc32",
		"crypto/internal/fips140hash", "crypto/internal/fips140/subtle",
	}
}

// importers returns what those of the graph do. It looks only once, as programs can have many packages.
func (p *Package) importers(path string) []string {
	found, known := p.importing[path]
	if !known {
		found = p.graph.importers(path)
		p.importing[path] = found
	}

	return found
}

// importers returns the packages that import path, directly or not, in order.
func (g graph) importers(path string) []string {
	uses := map[string]bool{path: true}

	var visit func(pkg *packages.Package) bool

	visit = func(pkg *packages.Package) bool {
		used, seen := uses[pkg.PkgPath]
		if seen {
			return used
		}

		for _, imported := range pkg.Imports {
			used = visit(imported) || used
		}

		uses[pkg.PkgPath] = used

		return used
	}

	var out []string

	for _, other := range slices.Sorted(maps.Keys(g)) {
		if visit(g[other]) && other != path {
			out = append(out, other)
		}
	}

	return out
}

// setterOf returns the directive that gives global its value, or nothing if the code does.
func (p *Package) setterOf(global *ssa.Global) string {
	if p.offered[global.Object()] && !p.isTaken(global) {
		return ""
	}

	return p.set[global.Object()]
}

// isTaken reports whether a package uses global, a variable of another one, by a directive that
// names it, or whether its own package has code in assembly.
func (p *Package) isTaken(global *ssa.Global) bool {
	name := global.String()

	taken, known := p.linked[name]
	if !known {
		taken = len(p.graph[global.Pkg.Pkg.Path()].OtherFiles) > 0 || p.graph.links(name)
		p.linked[name] = taken
	}

	return taken
}

// links reports whether a directive in one of the packages names what is called name.
func (g graph) links(name string) bool {
	for _, pkg := range g {
		if pkg.Imports[pathUnsafe] != nil && slices.ContainsFunc(pkg.GoFiles, func(file string) bool {
			return slices.ContainsFunc(linksIn(file), func(words []string) bool { return len(words) > 2 && words[2] == name })
		}) {
			return true
		}
	}

	return false
}

// linksIn returns the words of each such directive in file.
func linksIn(file string) [][]string {
	src, err := fs.ReadFile(os.DirFS(filepath.Dir(file)), filepath.Base(file))
	if err != nil {
		panic(loadError{err})
	}

	var found [][]string

	for line := range strings.Lines(string(src)) {
		if strings.HasPrefix(line, "//go:linkname ") {
			found = append(found, strings.Fields(line))
		}
	}

	return found
}

// setters returns what those of the graph do. It looks only once, as that reads much code.
func (p *Package) setters(path, name string) []string {
	key := path + "." + name

	found, known := p.setBy[key]
	if !known {
		found = p.graph.setters(path, name)
		p.setBy[key] = found
	}

	return found
}

// setters returns the packages in the standard library that set the variable called name of
// the one at path, in order. Unlike others, they are trusted to do that by its name.
func (g graph) setters(path, name string) []string {
	if !ast.IsExported(name) {
		return nil
	}

	sets := func(file string) bool { return setsIn(file, name) }

	var out []string

	for _, other := range slices.Sorted(maps.Keys(g)) {
		if g[other].Imports[path] != nil && g.standard(other) && slices.ContainsFunc(g[other].GoFiles, sets) {
			out = append(out, other)
		}
	}

	return out
}

// setsIn reports whether the code in file sets a variable of another package called name.
func setsIn(file, name string) bool {
	src, err := fs.ReadFile(os.DirFS(filepath.Dir(file)), filepath.Base(file))
	if err != nil {
		panic(loadError{err})
	}

	if !bytes.Contains(src, []byte("."+name)) {
		return false
	}

	syntax, err := parser.ParseFile(token.NewFileSet(), file, src, parser.SkipObjectResolution)
	if err != nil {
		panic(loadError{err})
	}

	found := false

	ast.Inspect(syntax, func(node ast.Node) bool {
		found = found || slices.ContainsFunc(changed(node), func(expr ast.Expr) bool { return isPartOf(expr, name) })

		return !found
	})

	return found
}

// changed returns the variables that node changes, or takes the address of.
func changed(node ast.Node) []ast.Expr {
	switch node := node.(type) {
	case *ast.AssignStmt:
		return node.Lhs
	case *ast.IncDecStmt:
		return []ast.Expr{node.X}
	case *ast.UnaryExpr:
		if node.Op == token.AND {
			return []ast.Expr{node.X}
		}
	}

	return nil
}

// isPartOf reports whether expr is a variable of another package called name, or in it.
func isPartOf(expr ast.Expr, name string) bool {
	switch expr := expr.(type) {
	case *ast.SelectorExpr:
		_, qualified := expr.X.(*ast.Ident)

		return qualified && expr.Sel.Name == name || isPartOf(expr.X, name)
	case *ast.IndexExpr:
		return isPartOf(expr.X, name)
	case *ast.ParenExpr:
		return isPartOf(expr.X, name)
	default:
		return false
	}
}

// initOrder returns the paths of all packages in the order in which Go
// initializes them: always the first by path whose imports are done.
func (g graph) initOrder() []string {
	paths, done := slices.Sorted(maps.Keys(g)), map[string]bool{}
	order := make([]string, 0, len(paths))

	for len(paths) > 0 {
		index := slices.IndexFunc(paths, func(path string) bool {
			for _, imported := range g[path].Imports {
				if !done[imported.PkgPath] {
					return false
				}
			}

			return true
		})
		done[paths[index]] = true
		order = append(order, paths[index])
		paths = slices.Delete(paths, index, index+1)
	}

	return order
}

// require notes that the packages at paths are missing, except for those that are followed
// already or have no model. Translation goes on as if their code were not supported, to find
// what else is missing, and then starts again with all of them.
func (c *compiler) require(paths ...string) {
	for _, path := range paths {
		if path != c.pkg.ssa.Pkg.Path() && c.pkg.followed[path] == nil && c.pkg.graph.hasModel(path) {
			c.uses.missing[path] = true
		}
	}
}

// loadError is what translation panics with when loading packages fails or takes too long.
type loadError struct{ error }

// needsBody makes sure that function can be translated.
func (c *compiler) needsBody(function *ssa.Function, pos token.Pos) {
	if hasBody(function) {
		return
	}

	if obj := function.Object(); obj != nil && obj.Pkg() != nil {
		c.require(obj.Pkg().Path())
	}

	if function.Pkg != nil { // what it jumps to may not be exported
		c.require(c.pkg.jumps[symbol{function.Pkg.Pkg.Path(), function.Name()}].pkg)
	}

	if ofFmt(function) != "" { // the program imports only packages that use fmt
		c.require(pathFmt)
	}

	name := function.String()
	if isShim(function) { // the method M of type T is function T_M
		name = strings.ReplaceAll(strings.TrimPrefix(name, shimPath), "_", ".")
	}

	c.unsupportedf(pos, "calling %s, which has no model", name)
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

func (c *compiler) entered(function *ssa.Function, from token.Pos) {
	if !slices.ContainsFunc(c.entries, func(e entry) bool { return e.fn == function }) {
		c.entries = append(c.entries, entry{function, from})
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

	// A function is entered after the one that calls it, or that it is a literal in.
	before := len(c.entries)

	for c.pkg.inLibrary(pos) || c.pkg.inShim(pos) {
		var inner *entry // the innermost function around pos

		for index, entry := range c.entries[:before] {
			syntax := entry.fn.Syntax()
			if syntax == nil || pos < syntax.Pos() || pos >= syntax.End() {
				continue
			}

			if inner == nil || syntax.Pos() > inner.fn.Syntax().Pos() {
				inner, before = &c.entries[index], index
			}
		}

		if inner == nil {
			break
		}

		pos, called = inner.from, inner.fn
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
