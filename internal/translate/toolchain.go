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
	"strings"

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

// settings are those of the go command for a module.
type settings struct {
	language string // the version of Go that the standard library is written in
	tags     string // the build tags
}

func (s settings) buildFlags() []string { return []string{"-tags=" + s.tags} }

// settingsIn returns the settings for the module in dir.
func settingsIn(ctx context.Context, dir string) (settings, error) {
	var found settings

	cmd := exec.CommandContext(ctx, "go", "env", "GOVERSION", "GOFLAGS")
	cmd.Dir = dir

	out, err := cmd.Output()
	if err != nil {
		return found, fmt.Errorf("asking for the settings of Go in %s: %w", dir, err)
	}

	version, flags, _ := strings.Cut(string(out), "\n")

	found.language, found.tags = language.FindString(version), tagsIn(flags)
	if found.language == "" {
		return found, fmt.Errorf("%w: %q", errNoVersion, version)
	}

	return found, nil
}

// pure is the build tag for code without assembly in the packages for cryptography, and in
// many others. That code does the same.
const pure = "purego"

// tagging matches the flag with the build tags in the variable GOFLAGS, which can be in quotes.
var tagging = regexp.MustCompile(`(?:^|\s)(?:'--?tags=([^']*)'|"--?tags=([^"]*)"|--?tags=(\S*))`)

// tagsIn returns the build tags in flags, the value of GOFLAGS, and the one for code without
// assembly. As in Go, the last flag counts, and spaces can be between tags too.
func tagsIn(flags string) string {
	var tags []string

	for _, found := range tagging.FindAllStringSubmatch(flags, -1) {
		tags = strings.Fields(strings.ReplaceAll(strings.Join(found[1:], ""), ",", " "))
	}

	return strings.Join(append(tags, pure), ",")
}

// markStandard makes cfg mark the files of the standard library with their version. All of
// them, since a package that imports one whose code is loaded is type-checked again too.
func (p *Package) markStandard(cfg *packages.Config) {
	files := map[string]bool{}

	for path, pkg := range p.graph {
		if p.graph.standard(path) {
			for _, file := range pkg.GoFiles {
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
			file.GoVersion = p.settings.language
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
