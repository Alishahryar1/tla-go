package translate

import (
	"context"
	"errors"
	"fmt"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// allBelow ends a pattern that matches a directory and all below it, as for the go command.
const allBelow = "/..."

// Find returns the directories of the packages that args name: a directory is that of a
// package, and a pattern such as ./... stands for all packages that have a //tla: directive.
func Find(ctx context.Context, args []string) ([]string, error) {
	var dirs []string

	for _, arg := range args {
		if !strings.Contains(arg, "...") {
			dirs = append(dirs, filepath.Clean(arg))

			continue
		}

		found, err := findAll(ctx, arg)
		if err != nil {
			return nil, err
		}

		if len(found) == 0 {
			return nil, fmt.Errorf("%s: %w", arg, errNoneFound)
		}

		dirs = append(dirs, found...)
	}

	slices.Sort(dirs)

	return slices.Compact(dirs), nil
}

// findAll returns the directories of the packages with directives that match pattern.
func findAll(ctx context.Context, pattern string) ([]string, error) {
	cfg := new(packages.Config)
	cfg.Mode = packages.NeedName | packages.NeedFiles
	cfg.Tests = true
	cfg.Env = environment()

	// The directory may be in another module than the current one.
	if root, below := strings.CutSuffix(filepath.ToSlash(pattern), allBelow); below && isDir(root) {
		cfg.Dir, pattern = filepath.FromSlash(root), "."+allBelow
	}

	how, err := settingsIn(ctx, cfg.Dir)
	if err != nil {
		return nil, err
	}

	cfg.BuildFlags = buildFlags(how.tags)

	pkgs, err := packages.Load(cfg, pattern)
	if err != nil {
		return nil, fmt.Errorf("finding packages: %w", err)
	}

	var (
		dirs []string
		errs []error
	)

	for _, pkg := range pkgs {
		for _, err := range pkg.Errors {
			errs = append(errs, err)
		}

		for _, file := range pkg.GoFiles {
			has, err := hasDirective(file)
			if has {
				dirs = append(dirs, fromHere(filepath.Dir(file)))
			}

			errs = append(errs, err)
		}
	}

	return dirs, errors.Join(errs...)
}

func isDir(name string) bool {
	info, err := os.Stat(filepath.FromSlash(name))

	return err == nil && info.IsDir()
}

// hasDirective reports whether file has a directive. In a test, that is an error, as it would
// do nothing there, silently.
func hasDirective(file string) (bool, error) {
	fset := token.NewFileSet()

	syntax, err := parser.ParseFile(fset, file, nil, parser.ParseComments|parser.SkipObjectResolution)
	if err != nil {
		return false, fmt.Errorf("finding models: %w", err)
	}

	for _, group := range syntax.Comments {
		for _, comment := range group.List {
			if !strings.HasPrefix(comment.Text, directivePrefix) {
				continue
			}

			if strings.HasSuffix(file, "_test.go") {
				return false, &DirectiveError{fset.Position(comment.Pos()), "models in _test.go files are not checked"}
			}

			return true, nil
		}
	}

	return false, nil
}

// fromHere returns dir as seen from the current directory, if that is possible.
func fromHere(dir string) string {
	here, err := os.Getwd()
	if err != nil {
		return dir
	}

	near, err := filepath.Rel(here, dir)
	if err != nil {
		return dir
	}

	return near
}
