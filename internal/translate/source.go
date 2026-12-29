package translate

import (
	"errors"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"runtime"
	"slices"
	"sync"

	"golang.org/x/tools/go/packages"
)

// Package go/packages asks the go command each time that it loads something, which takes longer
// than the rest for most programs. So that only lists all packages of the program, once, with the
// types that they export. What a model turns out to need is then read here, in the same way. The
// language server gopls does so too.

// source reads packages. The code of some is needed, and so the packages that import these are
// type-checked too, as they have to use the same types. The others stay as they were listed.
type source struct {
	fset     *token.FileSet
	language string          // the version of Go for packages that are in no module
	wanted   map[string]bool // the packages whose code is needed, by path
	pkgs     map[string]*reading
	files    chan struct{} // has room for as many files as are read at the same time
}

// reading is a package that is being read.
type reading struct {
	*packages.Package

	checked bool // whether it is type-checked
	done    chan struct{}
}

// read returns the packages at paths, with their code. They share the types of what they import.
func (g graph) read(paths []string, language string) []*packages.Package {
	src := &source{
		fset: g[paths[0]].Fset, language: language, wanted: map[string]bool{}, pkgs: map[string]*reading{},
		files: make(chan struct{}, runtime.GOMAXPROCS(0)),
	}
	for _, path := range paths {
		src.wanted[path] = true
	}

	pkgs := make([]*packages.Package, len(paths))
	for index, path := range paths {
		pkgs[index] = src.add(g[path]).Package
	}

	var all sync.WaitGroup

	for _, pkg := range src.pkgs {
		all.Go(func() {
			defer close(pkg.done)

			for _, imported := range pkg.Imports {
				<-src.pkgs[imported.PkgPath].done
			}

			if pkg.checked {
				src.check(pkg)
			}
		})
	}

	all.Wait()

	packages.Visit(pkgs, nil, func(pkg *packages.Package) {
		if src.pkgs[pkg.PkgPath].checked {
			src.findDurations(pkg)
		}
	})

	return pkgs
}

// add prepares to read a package and those that it imports.
func (s *source) add(listed *packages.Package) *reading {
	if known := s.pkgs[listed.PkgPath]; known != nil {
		return known
	}

	copied := *listed
	copied.Imports = make(map[string]*packages.Package, len(listed.Imports))

	pkg := &reading{
		Package: &copied,
		checked: s.wanted[listed.PkgPath] || listed.ExportFile == "" && listed.PkgPath != pathUnsafe,
		done:    make(chan struct{}),
	}
	s.pkgs[listed.PkgPath] = pkg

	for path, other := range listed.Imports {
		imported := s.add(other)
		pkg.Imports[path] = imported.Package
		pkg.checked = pkg.checked || imported.checked
	}

	return pkg
}

// check parses and type-checks a package, after those that it imports.
func (s *source) check(pkg *reading) {
	// Errors in the code are found again, for the right version of Go.
	pkg.Errors = slices.DeleteFunc(slices.Clone(pkg.Errors), func(err packages.Error) bool {
		return err.Kind != packages.ListError
	})
	pkg.Types = types.NewPackage(pkg.PkgPath, pkg.Name)

	s.parse(pkg)

	pkg.TypesInfo = &types.Info{
		Types:        map[ast.Expr]types.TypeAndValue{},
		Instances:    map[*ast.Ident]types.Instance{},
		Defs:         map[*ast.Ident]types.Object{},
		Uses:         map[*ast.Ident]types.Object{},
		Implicits:    map[ast.Node]types.Object{},
		Selections:   map[*ast.SelectorExpr]*types.Selection{},
		Scopes:       map[ast.Node]*types.Scope{},
		InitOrder:    nil,
		FileVersions: map[*ast.File]string{},
	}

	conf := new(types.Config)
	conf.Importer = pkg
	conf.Sizes = pkg.TypesSizes
	conf.IgnoreFuncBodies = !s.wanted[pkg.PkgPath]
	conf.Error = pkg.fail

	conf.GoVersion = s.language
	if pkg.Module != nil && pkg.Module.GoVersion != "" {
		conf.GoVersion = "go" + pkg.Module.GoVersion
	}

	before := len(pkg.Errors)

	err := types.NewChecker(conf, s.fset, pkg.Types, pkg.TypesInfo).Files(pkg.Syntax)
	if err != nil && len(pkg.Errors) == before { // an error that is not in the source
		pkg.fail(err)
	}

	pkg.IllTyped = len(pkg.Errors) > 0
	for _, imported := range pkg.Imports {
		pkg.IllTyped = pkg.IllTyped || imported.IllTyped
	}
}

// parse parses the files of a package.
func (s *source) parse(pkg *reading) {
	files, errs := make([]*ast.File, len(pkg.CompiledGoFiles)), make([]error, len(pkg.CompiledGoFiles))

	var all sync.WaitGroup

	for index, name := range pkg.CompiledGoFiles {
		all.Go(func() {
			s.files <- struct{}{}

			defer func() { <-s.files }()

			files[index], errs[index] = parser.ParseFile(s.fset, name, nil, parser.AllErrors|parser.ParseComments)
		})
	}

	all.Wait()

	for index, file := range files {
		if errs[index] != nil {
			pkg.fail(errs[index])
		}

		if file != nil {
			pkg.Syntax = append(pkg.Syntax, file)
		}
	}
}

// Import returns the types of a package that this one imports.
func (r *reading) Import(path string) (*types.Package, error) {
	if path == pathUnsafe {
		return types.Unsafe, nil
	}

	imported := r.Imports[path]
	if imported == nil || !imported.Types.Complete() {
		return nil, errNotRead
	}

	return imported.Types, nil
}

var errNotRead = errors.New("it is missing, or it imports this package")

// fail notes why the package cannot be used.
func (r *reading) fail(err error) {
	note := func(pos, msg string, kind packages.ErrorKind) {
		r.Errors = append(r.Errors, packages.Error{Pos: pos, Msg: msg, Kind: kind})
	}

	if list, ok := errors.AsType[scanner.ErrorList](err); ok {
		for _, found := range list {
			note(found.Pos.String(), found.Msg, packages.ParseError)
		}
	} else if found, ok := errors.AsType[types.Error](err); ok {
		note(found.Fset.Position(found.Pos).String(), found.Msg, packages.TypeError)
	} else {
		note("-", err.Error(), packages.UnknownError)
	}
}
