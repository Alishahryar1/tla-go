package translate

import (
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"os/exec"
	"regexp"

	"golang.org/x/tools/go/packages"
)

// The go command changes to another version of Go if a go.mod asks for that. Package packages
// does not notice, see https://go.dev/issue/68495, and takes the standard library for code of
// the version that is installed. So its files say themselves which version they are for, as
// others can with a build constraint.

// language matches the version of the language in that of a toolchain, which can also be one
// that is not released, such as "devel go1.28-0a1b2c3d".
var language = regexp.MustCompile(`\bgo1\.\d+`)

var errNoVersion = errors.New("unknown version of Go")

// languageIn returns the version of the language that the standard library is written in, for
// the module in dir.
func languageIn(ctx context.Context, dir string) (string, error) {
	cmd := exec.CommandContext(ctx, "go", "env", "GOVERSION")
	cmd.Dir = dir

	out, err := cmd.Output()
	if err != nil {
		return "", fmt.Errorf("asking for the version of Go in %s: %w", dir, err)
	}

	version := language.FindString(string(out))
	if version == "" {
		return "", fmt.Errorf("%w: %q", errNoVersion, out)
	}

	return version, nil
}

// markStandard makes cfg mark the files of those of the packages at paths that are in the
// standard library with their version.
func (p *Package) markStandard(cfg *packages.Config, paths []string) {
	files := map[string]bool{}

	for _, path := range paths {
		if p.graph.standard(path) {
			for _, file := range p.graph[path].GoFiles {
				files[file] = true
			}
		}
	}

	if len(files) == 0 {
		return
	}

	cfg.ParseFile = func(fset *token.FileSet, name string, src []byte) (*ast.File, error) {
		file, err := parser.ParseFile(fset, name, src, parser.AllErrors|parser.ParseComments)
		if file != nil && files[name] && file.GoVersion == "" {
			file.GoVersion = p.language
		}

		if list, ok := errors.AsType[scanner.ErrorList](err); ok {
			return file, list // as it is, since package packages shows each of them
		}

		if err != nil {
			return file, fmt.Errorf("parsing %s: %w", name, err)
		}

		return file, nil
	}
}
