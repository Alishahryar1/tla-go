package translate

import (
	"embed"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Some standard packages are replaced, in models, by simpler ones written in
// the Go that this package supports. They are translated like any other code.

//go:embed shim/*.go.txt
var shimFiles embed.FS

var shimmed = []string{"errors", "context", "sync"}

const shimPath = "tla-go/"

// addShims adds the replacements of the packages that p imports, and the
// functions of g.
func (p *Package) addShims(imports map[string]*types.Package, g *generator) error {
	p.shims, p.calls = map[string]*ssa.Package{}, g.calls
	for _, path := range shimmed {
		original := imports[path]
		if original == nil && !(path == "errors" && imports["fmt"] != nil) { // for calls of fmt
			continue
		}
		name := "shim/" + path + ".go.txt"
		src, err := shimFiles.ReadFile(name)
		if err != nil {
			return err
		}
		file, err := parser.ParseFile(p.fset, name, src, parser.SkipObjectResolution)
		if err != nil {
			return err
		}
		files := []*ast.File{file}
		if path == "errors" {
			file, err := parser.ParseFile(p.fset, "shim/calls.go", g.source(), parser.SkipObjectResolution)
			if err != nil {
				return err
			}
			files = append(files, file)
		}
		info := &types.Info{
			Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{},
			Uses: map[*ast.Ident]types.Object{}, Implicits: map[ast.Node]types.Object{},
			Scopes: map[ast.Node]*types.Scope{}, Selections: map[*ast.SelectorExpr]*types.Selection{},
			Instances: map[*ast.Ident]types.Instance{}, FileVersions: map[*ast.File]string{},
		}
		conf := types.Config{Importer: importer{original, g.types}}
		pkg, err := conf.Check(shimPath+path, p.fset, files, info)
		if err != nil {
			return fmt.Errorf("the model of package %s does not fit this version of Go: %w", path, err)
		}
		p.shims[path] = p.ssa.Prog.CreatePackage(pkg, files, info, false)
	}
	return nil
}

// importer finds the packages that a replacement imports: the original, whose
// types it uses, the types at generated calls, and time. The program may not import time itself, and then it
// is not loaded, so its types come from the signatures of package context.
type importer struct{ original, user *types.Package }

func (im importer) Import(path string) (*types.Package, error) {
	switch path {
	case userTypes:
		return im.user, nil
	case im.original.Path():
		return im.original, nil
	case "time":
		pkg := types.NewPackage(path, path)
		signature := func(name string) *types.Signature {
			return im.original.Scope().Lookup(name).(*types.Func).Signature()
		}
		for name, t := range map[string]types.Type{
			"Duration": signature("WithTimeout").Params().At(1).Type(),
			"Time":     signature("WithDeadline").Params().At(1).Type(),
		} {
			obj := types.NewTypeName(token.NoPos, pkg, name, nil)
			types.NewAlias(obj, t)
			pkg.Scope().Insert(obj)
		}
		pkg.MarkComplete()
		return pkg, nil
	}
	return nil, fmt.Errorf("package %s not found", path)
}

func isShim(fn *ssa.Function) bool {
	if fn.Origin() != nil { // an instance of a generic function
		fn = fn.Origin()
	}
	return fn.Pkg != nil && strings.HasPrefix(fn.Pkg.Pkg.Path(), shimPath)
}

// isAtomic reports whether fn runs in one step.
func isAtomic(fn *ssa.Function) bool { return isShim(fn) && strings.HasPrefix(fn.Name(), "atomic") }

// shimText is what steps in a replacement do, as far as reports show them.
var shimText = map[string]string{
	"atomicErr":    "check a context's Err",
	"atomicCancel": "cancel a context",
	"atomicExpire": "timeout of a context",
	"begin":        "call a sync.Once",
	"end":          "finish a sync.Once",
}

// function returns the function to translate for fn.
func (p *Package) function(fn *ssa.Function) *ssa.Function {
	if shim := p.shims["sync"]; shim != nil && fn.Object() != nil && fn.Object().(*types.Func).FullName() == "(*sync.Once).Do" {
		return shim.Func("do")
	}
	if fn.Pkg != nil && fn.Signature.Recv() == nil && fn.Parent() == nil {
		if shim := p.shims[fn.Pkg.Pkg.Path()]; shim != nil && ast.IsExported(fn.Name()) {
			if f := shim.Func(fn.Name()); f != nil {
				return f
			}
		}
	}
	return fn
}

// variable returns the variable to translate for g.
func (p *Package) variable(g *ssa.Global) *ssa.Global {
	if shim := p.shims[g.Pkg.Pkg.Path()]; shim != nil {
		if v := shim.Var(g.Name()); v != nil {
			return v
		}
	}
	return g
}

// duration returns k, an argument for a replacement, or if it is out of TLC's
// range, the nearest value in it. Only the sign of a timeout matters.
func duration(k *ssa.Const) *ssa.Const {
	if n, ok := k.Type().(*types.Named); !ok || n.Obj().Name() != "Duration" || k.Value == nil {
		return k
	}
	limit := constant.MakeInt64(maxTLCInt)
	if constant.Compare(k.Value, token.GTR, limit) {
		return ssa.NewConst(limit, k.Type())
	}
	return k
}
