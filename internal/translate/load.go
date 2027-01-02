// Package translate turns Go packages into TLA+ modules.
//
// It works from go/ssa, not from syntax, so a construct is supported when the
// SSA instructions it compiles to are. Anything else is reported as an
// *UnsupportedError if the program can get to it: it is never skipped, because a
// skipped instruction could hide a bug.
package translate

import (
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"go/version"
	"os"
	"runtime"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// Package is a loaded Go package and its //tla: functions.
type Package struct {
	dir        string
	path       string // the import path
	fset       *token.FileSet
	ssa        *ssa.Package
	Models     []*ssa.Function
	Invariants []*ssa.Function

	shims map[string]*ssa.Package // by the path of the package they replace
	calls map[token.Pos]generated // functions for single calls

	graph     graph
	settings  settings
	setBy     map[string][]string        // the packages that set a variable of a standard one, by its name
	importing map[string][]string        // the packages that import others, directly or not, by their paths
	jumps     map[symbol]symbol          // the functions in assembly that only jump to others
	followed  map[string]*ssa.Package    // other packages that are translated, by path
	library   map[string]bool            // the files of those that are in the standard library
	set       map[types.Object]string    // variables that no Go code sets, and the directive that does
	offered   map[types.Object]bool      // variables that another package can set with a directive
	linked    map[string]bool            // whether one does, by their names
	embedded  map[types.Object]*embedded // variables that hold files
	oldTimers bool                       // whether timers behave as before Go 1.23
	heard     bool                       // whether the program can see what a logger writes
	facts     facts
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
func Load(ctx context.Context, dir string) (*Package, error) {
	pkg := new(Package)
	pkg.dir = dir
	pkg.setBy, pkg.importing = map[string][]string{}, map[string][]string{}

	// Most of the time, those that go env shows are the same.
	tags := tagsIn(os.Getenv("GOFLAGS"))

	var (
		found      settings
		noSettings error
	)

	done := make(chan struct{})

	go func() { // at the same time, as both wait for the go command
		defer close(done)

		found, noSettings = settingsIn(ctx, dir)
	}()

	err := pkg.list(ctx, tags)

	<-done

	if noSettings != nil {
		return pkg, errors.Join(err, noSettings)
	}

	pkg.settings = found
	if found.tags != tags {
		err = pkg.list(ctx, found.tags)
	}

	if err != nil {
		return pkg, err
	}

	return pkg, pkg.load(nil)
}

// load loads the package from its directory, and the packages at paths, which
// share its types.
func (p *Package) load(paths []string) error {
	pkgs, err := p.loadSyntax(paths)
	if err != nil {
		return err
	}

	// GlobalDebug keeps the source position of variable reads.
	prog, ssaPkgs := ssautil.Packages(pkgs, ssa.GlobalDebug|ssa.BareInits|ssa.InstantiateGenerics)
	if slices.Contains(ssaPkgs, nil) {
		return fmt.Errorf("loading %s: %w", p.dir, errNoSSA)
	}

	p.reset(ssaPkgs[0], pkgs[0].Module)

	imports := map[string]*types.Package{}

	for index, pkg := range pkgs {
		for path, imported := range pkg.Imports {
			imports[path] = imported.Types
		}

		for _, file := range pkg.Syntax {
			p.addSet(file, pkg)
		}

		err = p.addJumps(pkg)
		if err != nil {
			return err
		}

		if index > 0 {
			p.follow(pkg, ssaPkgs[index])
		}
	}

	addOthers(imports, pkgs)

	gen := newGenerator(pkgs, p.graph.standard)
	p.describeBuild(gen)
	p.describeSystem(gen)

	err = p.describeEmbedded(gen)
	if err != nil {
		return err
	}

	err = p.addShims(imports, gen)
	if err != nil {
		return err
	}

	prog.Build()
	dropRuntime(p.followed[pathReflect])

	return p.findDirectives(pkgs[0])
}

// reset forgets what was known of the code, for pkg as the package in the directory.
func (p *Package) reset(pkg *ssa.Package, mod *packages.Module) {
	*p = Package{
		dir:        p.dir,
		path:       p.path,
		fset:       pkg.Prog.Fset,
		ssa:        pkg,
		Models:     nil,
		Invariants: nil,
		shims:      nil,
		calls:      nil,
		graph:      p.graph,
		settings:   p.settings,
		setBy:      p.setBy,
		importing:  p.importing,
		jumps:      map[symbol]symbol{},
		followed:   map[string]*ssa.Package{},
		library:    map[string]bool{},
		set:        map[types.Object]string{},
		offered:    map[types.Object]bool{},
		linked:     map[string]bool{},
		embedded:   map[types.Object]*embedded{},
		oldTimers:  hasOldTimers(mod),
		heard:      false,
		facts:      newFacts(),
	}
}

// loadSyntax returns the package in the directory and then those at paths.
func (p *Package) loadSyntax(paths []string) ([]*packages.Package, error) {
	pkgs := p.graph.read(append([]string{p.path}, paths...), p.settings.language)

	var errs []error

	packages.Visit(pkgs, nil, func(pkg *packages.Package) {
		if pkg.IllTyped { // or a package that it imports, whose errors come first
			for _, err := range pkg.Errors {
				errs = append(errs, err)
			}
		}
	})

	if len(errs) > 0 && version.Compare(version.Lang(runtime.Version()), p.settings.language) < 0 {
		errs = append(errs, fmt.Errorf("%w: it was built with %s, and the program needs %s",
			errOldTool, version.Lang(runtime.Version()), p.settings.language))
	}

	return pkgs, errors.Join(errs...)
}

// follow makes the code of pkg part of models.
func (p *Package) follow(pkg *packages.Package, translated *ssa.Package) {
	p.followed[pkg.PkgPath] = translated

	if p.graph.standard(pkg.PkgPath) {
		for _, file := range pkg.CompiledGoFiles {
			p.library[file] = true
		}
	}
}

// addSet finds the variables in file that the compiler or the linker sets.
func (p *Package) addSet(file *ast.File, pkg *packages.Package) {
	for _, group := range file.Comments {
		for _, comment := range group.List {
			words := strings.Fields(comment.Text)

			switch directive := words[0]; {
			case directive == "//go:linkname" && len(words) > 1 && pkg.PkgPath != pathCPU:
				if variable, ok := pkg.Types.Scope().Lookup(words[1]).(*types.Var); ok {
					p.set[variable] = directive
					p.offered[variable] = words[1] == words[len(words)-1] // it names no other
				}

				p.addLink(pkg.PkgPath, words[1:])
			case directive == "//go:embed":
				p.addEmbedded(pkg, nextVariables(file, comment.Pos()), comment.Text[len(directive):])
			}
		}
	}
}

// nextVariables returns the names in the first declaration of variables after pos.
func nextVariables(file *ast.File, pos token.Pos) []*ast.Ident {
	var names []*ast.Ident

	ast.Inspect(file, func(node ast.Node) bool {
		if spec, ok := node.(*ast.ValueSpec); ok && names == nil && spec.Pos() > pos {
			names = spec.Names
		}

		return names == nil
	})

	return names
}

// directivePrefix is what the directives of tla-go start with.
const directivePrefix = "//tla:"

// findDirectives finds the models and invariants in pkg.
func (p *Package) findDirectives(pkg *packages.Package) error {
	for _, file := range pkg.Syntax {
		attached := map[*ast.Comment]bool{}

		for _, decl := range file.Decls {
			function, ok := decl.(*ast.FuncDecl)
			if !ok || function.Doc == nil {
				continue
			}

			for _, comment := range function.Doc.List {
				if !strings.HasPrefix(comment.Text, directivePrefix) {
					continue
				}

				attached[comment] = true

				err := p.addDirective(comment, function, as[types.Func](pkg.TypesInfo.Defs[function.Name]))
				if err != nil {
					return err
				}
			}
		}

		err := p.checkAttached(file, attached)
		if err != nil {
			return err
		}
	}

	if len(p.Models) == 0 {
		return fmt.Errorf("%s %w", p.dir, errNoModel)
	}

	return nil
}

// addDirective adds the function with the directive.
func (p *Package) addDirective(directive *ast.Comment, decl *ast.FuncDecl, function *types.Func) error {
	name := strings.TrimSpace(strings.TrimPrefix(directive.Text, directivePrefix))
	sig, results := function.Signature(), function.Signature().Results()
	plain := sig.Recv() == nil && sig.TypeParams().Len() == 0 && sig.Params().Len() == 0

	var form string

	switch name {
	case "model":
		p.Models = append(p.Models, p.ssa.Prog.FuncValue(function))
		plain = plain && results.Len() == 0
		form = "func()"
	case "invariant":
		p.Invariants = append(p.Invariants, p.ssa.Prog.FuncValue(function))
		plain = plain && results.Len() == 1 && types.Identical(results.At(0).Type(), types.Typ[types.Bool])
		form = "func() bool"
	default:
		return &DirectiveError{p.fset.Position(directive.Pos()), "unknown directive " + directive.Text}
	}

	if !plain {
		return &DirectiveError{
			p.fset.Position(decl.Pos()),
			fmt.Sprintf("%s%s function %s must look like %s", directivePrefix, name, function.Name(), form),
		}
	}

	return nil
}

// checkAttached fails if file has a directive that is not on a function. It would
// otherwise do nothing, silently.
func (p *Package) checkAttached(file *ast.File, attached map[*ast.Comment]bool) error {
	for _, group := range file.Comments {
		for _, comment := range group.List {
			if strings.HasPrefix(comment.Text, directivePrefix) && !attached[comment] {
				return &DirectiveError{
					p.fset.Position(comment.Pos()), comment.Text + " is not in the doc comment of a function",
				}
			}
		}
	}

	return nil
}

// DirectiveError reports a directive that is not used as it should be.
type DirectiveError struct {
	Pos  token.Position
	What string
}

func (e *DirectiveError) Error() string { return fmt.Sprintf("%s: %s", e.Pos, e.What) }

// Reasons why a package cannot be loaded.
var (
	errNoModel   = errors.New("has no //tla:model function")
	errNoneFound = errors.New("no package has a //tla:model function")
	errNoSSA     = errors.New("could not build SSA")
	errPackages  = errors.New("found another number of packages than expected")
	errOldTool   = errors.New("this tla-go may be too old for the code")
)
