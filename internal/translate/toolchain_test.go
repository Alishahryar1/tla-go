package translate_test

import (
	"context"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"testing/fstest"

	"github.com/Alishahryar1/tla-go/internal/translate"
)

// The test runs its own program again under the name go. This variable tells that one where
// the real one is.
const realGoVar = "TLA_GO_TEST_REAL_GO"

func TestMain(m *testing.M) {
	if program := os.Getenv(realGoVar); program != "" {
		os.Exit(oldGo(program))
	}

	os.Exit(m.Run())
}

// oldGo does what an old go command does if a go.mod asks for a newer one: that one does the
// work, except without modules, as nothing asks for it then. Go 1.17 has no type parameters.
func oldGo(program string) int {
	if os.Getenv("GO111MODULE") == "off" {
		_, _ = fmt.Fprintln(os.Stdout, "[go1.1 go1.16 go1.17]")

		return 0
	}

	cmd := exec.CommandContext(context.Background(), "go")
	cmd.Path, cmd.Err = program, nil
	cmd.Args = append(cmd.Args, os.Args[1:]...)
	cmd.Stdin, cmd.Stdout, cmd.Stderr = os.Stdin, os.Stdout, os.Stderr

	err := cmd.Run()
	if exit, ok := errors.AsType[*exec.ExitError](err); ok {
		return exit.ExitCode()
	}

	if err != nil {
		panic(err)
	}

	return 0
}

// TestNewerToolchain checks that the standard library is read as code for the version of Go
// that a module asks for, and not for an older one that is installed.
func TestNewerToolchain(t *testing.T) {
	program, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}

	t.Setenv(realGoVar, program)
	t.Setenv("PATH", pretendGo(t)+string(os.PathListSeparator)+os.Getenv("PATH"))

	const steps = 1000

	opts := translate.Options{
		Wide: false, Steps: steps, Around: nil, Others: nil, Ran: nil, Known: nil,
		Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
	}

	for name, program := range map[string]string{
		"translated": `package p

import "slices"

//tla:model
func model() { _ = slices.Collect(slices.Values([]int{1})) }
`,
		// Without the export data of math/bits, the packages that import it are read too.
		"only imported": `package p

import (
	"math/bits"
	"math/rand/v2"
)

//tla:model
func model() { _ = bits.Len(uint(rand.N(2))) }
`,
	} {
		pkg := load(t, program, nil)

		_, err := pkg.Translate(t.Context(), pkg.Models[0], opts)
		if err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// pretendGo copies this program to a new directory as go. It returns that directory.
func pretendGo(t *testing.T) string {
	t.Helper()

	self, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}

	file := new(fstest.MapFile)
	file.Mode = 0o700

	file.Data, err = fs.ReadFile(os.DirFS(filepath.Dir(self)), filepath.Base(self))
	if err != nil {
		t.Fatal(err)
	}

	name := "go"
	if runtime.GOOS == "windows" {
		name += ".exe"
	}

	dir := t.TempDir()

	err = os.CopyFS(dir, fstest.MapFS{name: file})
	if err != nil {
		t.Fatal(err)
	}

	return dir
}

// TestBuildTags checks that code without assembly and C is chosen, besides what the build tags of
// the user choose, wherever they set these. Without one, a constant is missing.
func TestBuildTags(t *testing.T) {
	const program = `package p

//tla:model
func model() { _, _, _ = pure, goOnly, mine }
`

	others := map[string]string{
		"pure.go": "//go:build purego\n\npackage p\n\nconst pure = true\n",
		"go.go":   "//go:build netgo && osusergo\n\npackage p\n\nconst goOnly = true\n",
		"mine.go": "//go:build mine\n\npackage p\n\nconst mine = true\n",
	}

	for _, flags := range []string{
		"-tags=other -tags=mine", "--tags=a,mine -trimpath", "'-tags=a mine' -trimpath", `"-tags=mine a"`,
	} {
		t.Setenv("GOFLAGS", flags)
		load(t, program, others)
	}

	file := filepath.Join(t.TempDir(), "env")

	err := os.WriteFile(file, []byte("GOFLAGS=-tags=mine\n"), 0o600)
	if err != nil {
		t.Fatal(err)
	}

	t.Setenv("GOFLAGS", "")
	t.Setenv("GOENV", file)
	load(t, program, others)
}

// TestFindsTagged checks that a pattern matches packages with the files that are checked.
func TestFindsTagged(t *testing.T) {
	t.Setenv("GOFLAGS", "-tags=mine")

	dir := t.TempDir()

	for name, text := range map[string]string{
		"go.mod":  "module p\n\ngo 1.26\n",
		"pure.go": "//go:build purego && mine\n\npackage p\n\n//tla:model\nfunc model() {}\n",
	} {
		err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600)
		if err != nil {
			t.Fatal(err)
		}
	}

	found, err := translate.Find(t.Context(), []string{dir + "/..."})
	if err != nil || len(found) != 1 {
		t.Errorf("found %v, %v, want one package", found, err)
	}
}

// TestSystem checks that code is read as on Linux, and that nobody can choose another system
// and believe that it was checked.
func TestSystem(t *testing.T) {
	const program = `package p

//tla:model
func model() { if !linux { panic("others") } }
`

	others := map[string]string{
		"p_linux.go":   "package p\n\nconst linux = true\n",
		"p_windows.go": "package p\n\nconst linux = false\n",
		"p_darwin.go":  "package p\n\nconst linux = false\n",
	}

	t.Setenv("GOOS", "")
	load(t, program, others)
	t.Setenv("GOOS", "linux")
	load(t, program, others)

	dir := write(t, program, others)

	for _, chosen := range []string{"windows", "darwin"} {
		t.Setenv("GOOS", chosen)

		_, err := translate.Load(t.Context(), dir)
		if err == nil || !strings.Contains(err.Error(), "only code for Linux") {
			t.Errorf("loading for %s: got %v", chosen, err)
		}

		_, err = translate.Find(t.Context(), []string{dir + "/..."})
		if err == nil || !strings.Contains(err.Error(), "only code for Linux") {
			t.Errorf("finding for %s: got %v", chosen, err)
		}
	}
}
