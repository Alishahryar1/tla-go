package translate

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"regexp"
	"strings"
)

// The go command changes to another version of Go if a go.mod asks for that. The standard library
// is then the one of that version, which go env shows. Package go/packages does not notice, see
// https://go.dev/issue/68495.

// language matches the version of the language in that of a toolchain, which can also be one
// that is not released, such as "devel go1.28-0a1b2c3d".
var language = regexp.MustCompile(`\bgo1\.\d+`)

var (
	errNoVersion = errors.New("unknown version of Go")
	errSystem    = errors.New("only code for Linux can be checked, on any system: unset GOOS")
)

// system is the one that programs run on in models, whatever this one is. So the same code gives
// the same result on all computers, and it is the system that most programs in Go are for.
const system = "linux"

// environment returns what the go command needs to read code for that system.
func environment() []string { return append(os.Environ(), "GOOS="+system) }

// settings are those of the go command for a module.
type settings struct {
	version  string // the version of Go
	language string // that of the language, in which the standard library is written
	tags     string // the build tags
}

func buildFlags(tags string) []string { return []string{"-tags=" + tags} }

// settingsIn returns the settings for the module in dir.
func settingsIn(ctx context.Context, dir string) (settings, error) {
	var found settings

	if chosen := os.Getenv("GOOS"); chosen != "" && chosen != system {
		return found, fmt.Errorf("GOOS=%s: %w", chosen, errSystem)
	}

	cmd := exec.CommandContext(ctx, "go", "env", "GOVERSION", "GOFLAGS")
	cmd.Dir = dir

	out, err := cmd.Output()
	if err != nil {
		return found, fmt.Errorf("asking for the settings of Go in %s: %w", dir, err)
	}

	version, flags, _ := strings.Cut(string(out), "\n")

	found.version = strings.TrimSpace(version)
	found.language, found.tags = language.FindString(version), tagsIn(flags)

	if found.language == "" {
		return found, fmt.Errorf("%w: %q", errNoVersion, version)
	}

	return found, nil
}

// pure has the build tags for code in Go alone: without assembly in the packages for cryptography
// and in many others, and without C in net and os/user. These two have code in C only where there is
// a C compiler, so the result would depend on the computer.
const pure = "purego,netgo,osusergo"

// tagging matches the flag with the build tags in the variable GOFLAGS, which can be in quotes.
var tagging = regexp.MustCompile(`(?:^|\s)(?:'--?tags=([^']*)'|"--?tags=([^"]*)"|--?tags=(\S*))`)

// tagsIn returns the build tags in flags, the value of GOFLAGS, and those for code in
// Go alone. As in Go, the last flag counts, and spaces can be between tags too.
func tagsIn(flags string) string {
	var tags []string

	for _, found := range tagging.FindAllStringSubmatch(flags, -1) {
		tags = strings.Fields(strings.ReplaceAll(strings.Join(found[1:], ""), ",", " "))
	}

	return strings.Join(append(tags, pure), ",")
}
