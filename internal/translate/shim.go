package translate

import (
	"embed"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// Some standard packages are replaced, in models, by simpler ones written in
// the Go that this package supports. They are translated like any other code.

//go:embed shim/*.go.txt shim/os/*.go.txt shim/log/*.go.txt shim/runtime/*.go.txt shim/unicode/*.go.txt shim/internal/*.go.txt shim/encoding/*.go.txt shim/math/*.go.txt shim/math/rand/*.go.txt shim/crypto/*.go.txt shim/crypto/internal/*.go.txt shim/crypto/internal/boring/*.go.txt
var shimFiles embed.FS

const shimPath = "tla-go/"

// addShims adds the replacements of the packages that p imports, and the
// functions of gen.
func (p *Package) addShims(imports map[string]*types.Package, gen *generator) error {
	p.shims, p.calls, p.heard = map[string]*ssa.Package{}, gen.calls, gen.heard

	for _, path := range shimmed() {
		original := imports[path]
		if original == nil && !isShared(path, imports) {
			continue
		}

		files, err := p.parseShim(path, gen)
		if err != nil {
			return err
		}

		info := new(types.Info)
		info.Types = map[ast.Expr]types.TypeAndValue{}
		info.Defs = map[*ast.Ident]types.Object{}
		info.Uses = map[*ast.Ident]types.Object{}
		info.Implicits = map[ast.Node]types.Object{}
		info.Scopes = map[ast.Node]*types.Scope{}
		info.Selections = map[*ast.SelectorExpr]*types.Selection{}
		info.Instances = map[*ast.Ident]types.Instance{}
		info.FileVersions = map[*ast.File]string{}

		conf := new(types.Config)
		conf.Importer = importer{original, gen.types, p.shims, imports}

		pkg, err := conf.Check(shimPath+path, p.fset, files, info)
		if err != nil {
			return fmt.Errorf("the model of package %s does not fit this version of Go: %w", path, err)
		}

		if p.followed[path] != nil { // otherwise private types can be missing
			err = checkMirrors(files[0], pkg, original)
			if err != nil {
				return err
			}
		}

		p.shims[path] = p.ssa.Prog.CreatePackage(pkg, files, info, false)
	}

	return nil
}

// mirror marks the types of a replacement that stand for one of the original with the same
// name. They have the same fields at the same places, up to the last one that they need.
const mirror = "//tla-go:mirror"

var errMirror = errors.New("the model of a package does not fit this version of Go")

// checkMirrors makes sure that these types of pkg are like those of original.
func checkMirrors(file *ast.File, pkg, original *types.Package) error {
	for _, decl := range file.Decls {
		group, ok := decl.(*ast.GenDecl)
		if !ok || group.Doc == nil || group.Doc.List[len(group.Doc.List)-1].Text != mirror {
			continue
		}

		name := as[ast.TypeSpec](group.Specs[0]).Name.Name
		ours, theirs := structIn(pkg, name), structIn(original, name)

		if theirs == nil || !reflects(ours, theirs) {
			return fmt.Errorf("%w: type %s.%s has other fields", errMirror, original.Path(), name)
		}
	}

	return nil
}

// reflects reports whether the fields of ours are the first ones of theirs. Those that are
// not used have no name.
func reflects(ours, theirs *types.Struct) bool {
	if ours.NumFields() > theirs.NumFields() {
		return false
	}

	for i := range ours.NumFields() {
		field, same := ours.Field(i), theirs.Field(i)
		if size(field.Type()) != size(same.Type()) || field.Name() != "_" && field.Name() != same.Name() {
			return false
		}
	}

	return true
}

// structIn returns the struct type called name in pkg, or nil.
func structIn(pkg *types.Package, name string) *types.Struct {
	obj := pkg.Scope().Lookup(name)
	if obj == nil {
		return nil
	}

	structure, _ := obj.Type().Underlying().(*types.Struct)

	return structure
}

// parseShim returns the files of the replacement of the package at path.
func (p *Package) parseShim(path string, gen *generator) ([]*ast.File, error) {
	names := []string{path}
	if path == pathTime {
		names = append(names, "time_text")
	}

	if path == pathOS {
		names = append(names, "os_files", "os_directories")
	}

	files := make([]*ast.File, 0, len(names)+1)

	for _, name := range names {
		name = "shim/" + name + ".go.txt"

		src, err := shimFiles.ReadFile(name)
		if err != nil {
			return nil, fmt.Errorf("reading the model of package %s: %w", path, err)
		}

		file, err := parser.ParseFile(p.fset, name, src, parser.SkipObjectResolution)
		if err != nil {
			return nil, fmt.Errorf("parsing the model of package %s: %w", path, err)
		}

		files = append(files, file)
	}

	if gen.src[path] == nil {
		return files, nil
	}

	calls, err := parser.ParseFile(p.fset, "shim/calls.go", gen.source(path), parser.SkipObjectResolution)
	if err != nil {
		return nil, fmt.Errorf("parsing the calls of package %s: %w", path, err)
	}

	return append(files, calls), nil
}

// isShared reports whether the program needs the replacement of the package at path
// even if it does not import the package: calls of fmt and panics use that of errors,
// and the replacement of bytes uses that of strings.
func isShared(path string, imports map[string]*types.Package) bool {
	return path == pathErrors || path == pathStrings && imports[pathBytes] != nil
}

// importer finds the packages that a replacement imports: the original, whose types it
// uses, the types at generated calls, the replacements of strings and errors, and time.
// The program may not import time itself, and then it is not loaded, so its types come
// from the signatures of the original.
type importer struct {
	original, user *types.Package
	shims          map[string]*ssa.Package
	others         map[string]*types.Package // what else it can import
}

// neededBy returns the packages that the replacement of the one at path imports, besides those
// that they all can.
func neededBy(path string) []string {
	switch path {
	case pathLog, pathSlog:
		return []string{pathOS, pathSync}
	case pathOS:
		return []string{pathFS, pathIO, pathSyscall}
	case pathSignal:
		return []string{pathContext, pathOS, pathRuntime, pathSyscall}
	case pathSyscall:
		return []string{pathOSError}
	default:
		return nil
	}
}

// addOthers adds the packages to imports that the replacements of those there import. They are
// among pkgs, which were read together, and what those import.
func addOthers(imports map[string]*types.Package, pkgs []*packages.Package) {
	all := map[string]*types.Package{}

	packages.Visit(pkgs, nil, func(pkg *packages.Package) { all[pkg.PkgPath] = pkg.Types })

	var add func(path string)

	add = func(path string) {
		for _, needed := range neededBy(path) {
			if imports[needed] == nil && all[needed] != nil {
				imports[needed] = all[needed]
			}

			add(needed)
		}
	}

	for _, path := range slices.Sorted(maps.Keys(imports)) {
		add(path)
	}
}

var errNotImported = errors.New("the model of a package cannot import this one")

// Import implements [types.Importer].
func (im importer) Import(path string) (*types.Package, error) {
	switch path {
	case userTypes:
		return im.user, nil
	case im.original.Path():
		return im.original, nil
	case types.Unsafe.Path():
		return types.Unsafe, nil
	case pathStrings, pathErrors:
		return im.shims[path].Pkg, nil
	case pathTime:
		return im.time(), nil
	default:
		if other := im.others[path]; other != nil {
			return other, nil
		}

		return nil, fmt.Errorf("%w: %s", errNotImported, path)
	}
}

// time returns package time with the types that a replacement needs.
func (im importer) time() *types.Package {
	pkg := types.NewPackage(pathTime, pathTime)

	switch im.original.Path() {
	case pathSlog:
		im.addTime(pkg, "Time", "TimeValue")
	case pathOS:
		im.addTime(pkg, "Time", "Chtimes")
		addDuration(pkg)
	case pathReflect:
		addDuration(pkg)
	default:
		if im.original.Path() == pathSignal {
			im.original = im.others[pathContext]
		}

		im.addTime(pkg, "Duration", "WithTimeout")
		im.addTime(pkg, "Time", "WithDeadline")
	}

	pkg.MarkComplete()

	return pkg
}

// addDuration adds a type Duration to pkg, for replacements that only need to tell that it is
// this one.
func addDuration(pkg *types.Package) {
	obj := types.NewTypeName(token.NoPos, pkg, "Duration", nil)
	types.NewNamed(obj, types.Typ[types.Int64], nil)
	pkg.Scope().Insert(obj)
}

// addTime adds to pkg, as name, the type of the last parameter of a function.
func (im importer) addTime(pkg *types.Package, name, function string) {
	params := as[types.Func](im.original.Scope().Lookup(function)).Signature().Params()
	obj := types.NewTypeName(token.NoPos, pkg, name, nil)
	types.NewAlias(obj, params.At(params.Len()-1).Type())
	pkg.Scope().Insert(obj)
}

func isShim(function *ssa.Function) bool {
	if function.Origin() != nil { // an instance of a generic function
		function = function.Origin()
	}

	return function.Pkg != nil && strings.HasPrefix(function.Pkg.Pkg.Path(), shimPath)
}

// usesOwnMemory reports whether function is in a replacement whose memory only that
// replacement uses, so that it takes care of races itself. What packages bytes, binary, slog, sort,
// runtime and reflect work on belongs to their callers, and so do what is printed or shown as text, what a
// builtin changes in a goroutine of its own, and generators of random numbers.
func usesOwnMemory(function *ssa.Function) bool {
	if !isShim(function) || isPrinter(function) || isShower(function) || runsBuiltin(function) {
		return false
	}

	if isRandom(function) {
		return isAtomic(function)
	}

	if inPackage(function, shimPath+pathOS) && function.Name() == "fill" { // what files are read into
		return false
	}

	return !slices.ContainsFunc([]string{pathBytes, pathBinary, pathSlog, pathReflect, pathReflLit, pathSort, pathRuntime,
		pathSignal},
		func(path string) bool { return inPackage(function, shimPath+path) })
}

// offersSignals reports whether function waits for a signal that the system may send, in a
// goroutine that is not one in Go.
func offersSignals(function *ssa.Function) bool {
	return inPackage(function, shimPath+pathSignal) && (function.Name() == "offer" || function.Name() == "arrival")
}

// isAtomic reports whether function runs in one step.
func isAtomic(function *ssa.Function) bool {
	return isShim(function) && strings.HasPrefix(function.Name(), "atomic")
}

// shownStep is what a function of a replacement that runs in one step does.
type shownStep struct{ function, text string }

// changesFile reports whether the step that function does can change a file, at some time.
func changesFile(function *ssa.Function) bool {
	for _, block := range function.Blocks {
		for _, instr := range block.Instrs {
			call, ok := instr.(*ssa.Call)
			if ok && call.Call.StaticCallee() != nil && call.Call.StaticCallee().Name() == "changeTime" {
				return true
			}
		}
	}

	return false
}

func fileSteps() []shownStep {
	return []shownStep{
		{"atomicOpen", "open a file"},
		{"atomicRead", "read a file"},
		{"atomicWrite", "write to a file"},
		{"atomicSeek", "Seek of a file"},
		{"atomicTruncate", "Truncate of a file"},
		{"atomicTruncatePath", "truncate a file"},
		{"atomicSync", "Sync of a file"},
		{"atomicClose", "close a file"},
		{"atomicChtimes", "Chtimes of a file"},
		{"atomicStat", "look at a file"},
		{"atomicFileStat", "look at a file"},
		{"atomicNumber", "Fd of a file"},
		{"atomicMkdir", "make a directory"},
		{"atomicUnlink", "remove a file"},
		{"atomicRmdir", "remove a directory"},
		{"atomicUnlinkAt", "remove a file"},
		{"atomicRmdirAt", "remove a directory"},
		{"atomicNamesAt", "list a directory"},
		{"atomicRename", "rename a file"},
		{"atomicChdir", "change the working directory"},
		{"atomicFileChdir", "change the working directory"},
		{"atomicGetwd", "ask for the working directory"},
		{"atomicChmod", "change the mode of a file"},
		{"atomicFileChmod", "change the mode of a file"},
		{"atomicList", "list a directory"},
		{"atomicKeep", "keep the list of a directory"},
		{"atomicTake", "read the list of a directory"},
		{"atomicOpenTemp", "make a temporary file"},
		{"atomicMkdirTemp", "make a temporary directory"},
	}
}

// shimText returns what a step in a replacement does, by the name of the function
// that it calls. It is empty for those that reports do not show.
func shimText(function string) string {
	for _, step := range append(fileSteps(), []shownStep{
		{"atomicErr", "check a context's Err"},
		{"atomicCause", "check a context's Cause"},
		{"atomicCancel", "cancel a context"},
		{"atomicExpire", "timeout of a context"},
		{"begin", "call a sync.Once"},
		{"end", "finish a sync.Once"},
		{"quit", "exit"},
		{"take", "Get of a sync.Pool"},
		{"give", "Put of a sync.Pool"},
		{"join", "start to wait for a sync.Cond"},
		{"wait", "wait for a sync.Cond"},
		{"signal", "Signal of a sync.Cond"},
		{"wakeAll", "Broadcast of a sync.Cond"},
		{"atomicFire", "a timer fires"},
		{"atomicSet", "set a timer"},
		{"atomicWake", "wake up"},
		{"atomicNotify", "signal.Notify"},
		{"atomicStop", "signal.Stop"},
		{"atomicMake", "unique.Make"},
		{"atomicIgnore", "signal.Ignore"},
		{"atomicRestore", "signal.Reset"},
		{"atomicLoad", "Load of a sync.Map"},
		{"atomicStore", "Store of a sync.Map"},
		{"atomicLoadOrStore", "LoadOrStore of a sync.Map"},
		{"atomicLoadAndDelete", "LoadAndDelete of a sync.Map"},
		{"atomicDelete", "Delete of a sync.Map"},
		{"atomicSwap", "Swap of a sync.Map"},
		{"atomicCompareAndSwap", "CompareAndSwap of a sync.Map"},
		{"atomicCompareAndDelete", "CompareAndDelete of a sync.Map"},
		{"atomicClear", "Clear of a sync.Map"},
		{"atomicAppend", "write to a strings.Builder"},
		{"atomicAppendBytes", "write to a strings.Builder"},
		{"atomicGrow", "Grow of a strings.Builder"},
		{"atomicReset", "Reset of a strings.Builder"},
		{"atomicText", "read a strings.Builder"},
		{"atomicBytes", "read bytes to show them as text"},
		{"atomicJoin", "read what strings.Join joins"},
		{"atomicNotNil", "read what errors.Join joins"},
		{"atomicPick", pickText},
		{"atomicPickOf", pickText},
		{"atomicPickFloat", pickText},
		{drawStep, "draw a random number"},
		{"atomicLookupEnv", "read an environment variable"},
		{"atomicSetenv", "set an environment variable"},
		{"atomicUnsetenv", "unset an environment variable"},
		{"atomicClearenv", "clear the environment"},
		{"atomicEnviron", "read the environment"},
		{"atomicReadClock", "read the clock"},
		{"atomicReadClockForStart", "read the clock"},
	}...) {
		if step.function == strings.TrimRight(function, "0123456789") { // some have a number
			return step.text
		}
	}

	return ""
}

// function returns the function to translate for fn.
func (p *Package) function(function *ssa.Function) *ssa.Function {
	if function.Pkg == nil || function.Parent() != nil {
		return function
	}

	if other := p.standsFor(function); other != nil {
		return other
	}

	if shim := p.shims[function.Pkg.Pkg.Path()]; shim != nil {
		if f := shim.Func(shimName(function)); f != nil {
			return f
		}
	}

	return p.behind(withoutAssembly(function))
}

// withoutAssembly returns the function of package math in Go that does the same as
// function, if that is written in assembly.
func withoutAssembly(function *ssa.Function) *ssa.Function {
	name, ok := strings.CutPrefix(function.Name(), "arch")
	if !ok || name == "" || function.Pkg.Pkg.Path() != pathMath {
		return function
	}

	if inGo := function.Pkg.Func(strings.ToLower(name[:1]) + name[1:]); inGo != nil {
		return inGo
	}

	return function
}

// shimName returns the name that the replacement of function has: T_M for the method M
// of type T, and inner_f for a function f that is not exported.
func shimName(function *ssa.Function) string {
	name := function.Name()
	if !ast.IsExported(name) {
		name = "inner_" + name
	}

	recv := function.Signature.Recv()
	if recv == nil {
		return name
	}

	typ := recv.Type()
	if ptr, ok := typ.(*types.Pointer); ok {
		typ = ptr.Elem()
	}

	return types.TypeString(typ, func(*types.Package) string { return "" }) + "_" + name
}

// homeOf returns the package whose variable of the same name gives global, one of the errors of
// package os, its value, or nothing. Unlike package os, that has a model.
func homeOf(global *ssa.Global) string {
	switch path := global.Pkg.Pkg.Path(); path {
	case pathOS:
	case pathIO, pathOSError: // these have a source, but replacements only know their types
		return path
	default:
		return ""
	}

	switch global.Name() {
	case "ErrDeadlineExceeded", "ErrNoDeadline":
		return pathPoll
	case "ErrInvalid", "ErrPermission", "ErrExist", "ErrNotExist", "ErrClosed":
		return pathOSError
	default:
		return ""
	}
}

// variable returns the variable to translate for g.
func (p *Package) variable(global *ssa.Global) *ssa.Global {
	if files := p.embedded[global.Object()]; files != nil {
		return p.shims[pathEmbed].Var(files.name)
	}

	if home := p.followed[homeOf(global)]; home != nil {
		return home.Var(global.Name())
	}

	if shim := p.shims[global.Pkg.Pkg.Path()]; shim != nil {
		if v := shim.Var(global.Name()); v != nil {
			return v
		}
	}

	return global
}

// shimmed returns the paths of the packages that are replaced.
func shimmed() []string {
	return append(selfContained(),
		pathErrors, pathOS, pathLog, pathSlog, pathReflect, pathCrypto, pathSyscall, pathSync, pathTime,
		pathRuntime, pathDebug, pathSignal, pathContext, pathUnique, pathPoll,
		pathEmbed)
}

// shimmedInPart returns those of which only some functions are replaced. The others
// are translated from their source.
func shimmedInPart() []string {
	return append(selfContained(), pathLog, pathSlog, pathReflect, pathUnique, pathPoll, pathEmbed)
}

// selfContained returns those of them whose replacements need no other than that of strings.
func selfContained() []string {
	return []string{
		pathStrings, pathBytes, pathBinary, pathMath, pathBits, pathGodebug, pathRand, pathRandV2, pathSort,
		"unicode", "unicode/utf8", pathByteAlg, pathLite, pathNumbers, pathReflLit, pathFIPS, pathInFIPS, pathSig, pathConst,
	}
}
