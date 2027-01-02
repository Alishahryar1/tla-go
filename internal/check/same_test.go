package check_test

import (
	"fmt"
	"maps"
	"os/exec"
	"path"
	"regexp"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/txtar"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
)

// Functions are Go code that runs both in Go and in a model. Each of them returns
// an integer.
type functions struct {
	names  []string
	text   string
	others map[string]string
	// The import declarations that text needs.
	imports string
	// What each function returns in Go.
	results []string
}

// load reads the functions of an archive and runs them in Go.
func load(t *testing.T, archive *txtar.Archive) functions {
	t.Helper()

	loaded := read(t, archive)
	loaded.runInGo(t)

	return loaded
}

// read reads the functions of an archive: the file "programs" has their code, and
// the last line of the comment their names.
func read(t *testing.T, archive *txtar.Archive) functions {
	t.Helper()

	_, names, ok := strings.Cut(string(archive.Comment), "Functions: ")
	if !ok {
		t.Fatal("the names of the functions are missing")
	}

	loaded := functions{
		names: strings.Fields(names), text: "", others: map[string]string{}, imports: "", results: nil,
	}

	for _, file := range archive.Files {
		if file.Name == "programs" {
			loaded.text = string(file.Data)
		} else {
			loaded.others[file.Name] = string(file.Data)
		}
	}

	loaded.findImports()

	return loaded
}

func (f *functions) findImports() {
	packages := []string{
		"bufio", "bytes", "container/list", "container/ring", "context", "crypto/hmac", "crypto/md5", "crypto/sha1",
		"crypto/sha256", "crypto/sha512", "crypto/subtle",
		"embed", "encoding/binary", "encoding/hex", "errors", "flag", "fmt", "hash/crc32", "hash/fnv",
		"io", "io/fs", "log", "log/slog", "maps",
		"math", "math/bits", "net/url", "os", "os/signal", "path", "path/filepath", "reflect", "runtime", "runtime/debug",
		"net", "net/netip", "slices", "sort", "strconv", "strings", "sync", "sync/atomic", "syscall", "time",
		"unicode", "unicode/utf8", "unique", "unsafe",
	}

	others := make([]string, 0, len(f.others))
	for _, name := range slices.Sorted(maps.Keys(f.others)) {
		if !strings.HasSuffix(name, ".go") {
			continue
		}

		others = append(others, "p/"+path.Dir(name))
	}

	var needed strings.Builder

	for _, name := range slices.Concat(packages, others) {
		if regexp.MustCompile(`\b` + path.Base(name) + `\.[A-Z]`).MatchString(f.text) {
			fmt.Fprintf(&needed, "import %q\n\n", name)
		}
	}

	f.imports = needed.String()
}

func (f *functions) runInGo(t *testing.T) {
	t.Helper()

	var calls strings.Builder
	for _, name := range f.names {
		fmt.Fprintf(&calls, "\tprintln(\"result\", %s())\n", name)
	}

	text := "package main\n\n" + f.imports + "var hits int\n" + f.text + "\nfunc main() {\n" + calls.String() + "}\n"
	cmd := exec.CommandContext(t.Context(), "go", "run", ".")
	main := program{name: "main", text: text, others: f.others}
	cmd.Dir = main.write(t)
	cmd.Env = append(cmd.Environ(), "GOOS=linux") // on other systems, this needs go_linux_amd64_exec, see go help run

	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go run: %v\n%s", err, out)
	}

	for _, found := range regexp.MustCompile(`result (-?\d+)\r?\n`).FindAllSubmatch(out, -1) {
		f.results = append(f.results, string(found[1]))
	}

	if len(f.results) != len(f.names) {
		t.Fatalf("go run printed %d results, want %d:\n%s", len(f.results), len(f.names), out)
	}
}

// model returns a program that has the functions and rest, in which NAME and
// RESULT stand for the function with an index and what it returns in Go.
func (f *functions) model(index int, rest string) program {
	rest = strings.NewReplacer("NAME", f.names[index], "RESULT", f.results[index]).Replace(rest)

	return program{name: f.names[index], text: "package p\n\n" + f.imports + f.text + rest, others: f.others}
}

// The first model explores every path and so finds any other result. A check ends
// at the first violation, so it takes a second model to show that the function can
// finish at all.
const sameInModel = `
var hits, result int
var done, finished bool

//tla:model
func model() { result = NAME(); done = true }

//tla:model
func finishes() { NAME(); finished = true }

//tla:invariant
func sameAsGo() bool { return !done || result == RESULT }

//tla:invariant
func notFinished() bool { return !finished }
`

// TestSameAsGo checks that the functions in testdata/same return the same in Go
// and in a model.
func TestSameAsGo(t *testing.T) {
	t.Parallel()

	for group, archive := range archives(t, "same") {
		t.Run(group, func(t *testing.T) {
			t.Parallel()

			loaded := load(t, archive)
			for index, name := range loaded.names {
				t.Run(name, func(t *testing.T) {
					shard.Select(t)
					t.Parallel()

					prog := loaded.model(index, sameInModel)

					results, err := check.Check(t.Context(), prog.write(t), options(t))
					if err != nil {
						t.Fatal(err)
					}

					if v := results[0].Violation; v != nil {
						last := v.Steps[len(v.Steps)-1].Vars
						t.Fatalf("got %s %s with %v, but Go returns %s", v.Kind, v.Rule, last, loaded.results[index])
					}

					if v := results[1].Violation; v == nil || v.Rule != "notFinished" {
						t.Fatalf("the model does not finish: %+v", v)
					}
				})
			}
		})
	}
}

// The second invariant must break: that shows that they are evaluated.
const sameInInvariant = `
//tla:model
func model() {}

//tla:invariant
func same() bool { return NAME() == RESULT }

//tla:invariant
func different() bool { return NAME() != RESULT }
`

// TestInvariantsSameAsGo checks that the functions in testdata/invariants return
// the same in Go and in an invariant.
func TestInvariantsSameAsGo(t *testing.T) {
	t.Parallel()

	for group, archive := range archives(t, "invariants") {
		t.Run(group, func(t *testing.T) {
			t.Parallel()

			loaded := load(t, archive)
			for index, name := range loaded.names {
				t.Run(name, func(t *testing.T) {
					shard.Select(t)
					t.Parallel()

					prog := loaded.model(index, sameInInvariant)

					violation := checkOne(t, prog.write(t)).Violation
					if violation == nil || violation.Kind != check.Invariant || violation.Rule != "different" {
						t.Fatalf("got %+v, but Go returns %s", violation, loaded.results[index])
					}
				})
			}
		})
	}
}
