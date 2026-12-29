package translate_test

import (
	"maps"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/translate"
)

// TestFindsMissingPackagesAtOnce checks that one attempt finds all packages that the code
// calls, as the program is loaded again after each.
func TestFindsMissingPackagesAtOnce(t *testing.T) {
	t.Parallel()

	const (
		function = "\n\nfunc F() int { return 1 }\n"
		program  = `package p

import ("p/a"; "p/b"; "p/c"; "p/d")

var x = a.F()

//tla:model
func model() { if x > 1 { x = b.F() }; x += c.V }

//tla:invariant
func inv() bool { return d.F() == 1 }
`
	)

	pkg := load(t, program, map[string]string{
		"a/a.go": "package a" + function,
		"b/b.go": "package b" + function,
		"c/c.go": "package c\n\nvar V = 1\n",
		"d/d.go": "package d" + function,
	})

	if got, want := pkg.Missing(), []string{"p/a", "p/b", "p/c", "p/d"}; !slices.Equal(got, want) {
		t.Errorf("one attempt finds %v, want %v", got, want)
	}
}

// TestReadsStandardPackages checks which packages of the standard library are read.
// Those that work with the runtime are not.
func TestReadsStandardPackages(t *testing.T) {
	t.Parallel()

	const program = `package p

import ("net/url"; "text/template"; "unique")

var choice int
var x any

//tla:model
func model() {
	go func() { choice = 1 }()
	switch choice {
	case 0: x = url.QueryEscape("a")
	case 1: x = template.New("a")
	case 2: x = unique.Make(1)
	}
}
`

	if got, want := load(t, program, nil).Missing(), []string{"net/url", "text/template"}; !slices.Equal(got, want) {
		t.Errorf("reads %v, want %v", got, want)
	}
}

// load loads the package p that has text, from a module that also has the files others.
func load(t *testing.T, text string, others map[string]string) *translate.Package {
	t.Helper()

	pkg, err := translate.Load(t.Context(), write(t, text, others))
	if err != nil {
		t.Fatal(err)
	}

	return pkg
}

// write writes the files of such a module to a new directory and returns that.
func write(t *testing.T, text string, others map[string]string) string {
	t.Helper()

	dir := t.TempDir()
	files := map[string]string{"go.mod": "module p\n\ngo 1.26\n", "p.go": text}
	maps.Copy(files, others)

	for name, text := range files {
		file := filepath.Join(dir, filepath.FromSlash(name))

		err := os.MkdirAll(filepath.Dir(file), 0o750)
		if err != nil {
			t.Fatal(err)
		}

		err = os.WriteFile(file, []byte(text), 0o600)
		if err != nil {
			t.Fatal(err)
		}
	}

	return dir
}
