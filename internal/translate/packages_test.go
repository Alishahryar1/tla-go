package translate_test

import (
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

	const function = "\n\nfunc F() int { return 1 }\n"

	dir := t.TempDir()

	for name, text := range map[string]string{
		"go.mod": "module p\n\ngo 1.26\n",
		"a/a.go": "package a" + function,
		"b/b.go": "package b" + function,
		"c/c.go": "package c\n\nvar V = 1\n",
		"d/d.go": "package d" + function,
		"p.go": `package p

import ("p/a"; "p/b"; "p/c"; "p/d")

var x = a.F()

//tla:model
func model() { if x > 1 { x = b.F() }; x += c.V }

//tla:invariant
func inv() bool { return d.F() == 1 }
`,
	} {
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

	pkg, err := translate.Load(dir)
	if err != nil {
		t.Fatal(err)
	}

	if got, want := pkg.Missing(), []string{"p/a", "p/b", "p/c", "p/d"}; !slices.Equal(got, want) {
		t.Errorf("one attempt finds %v, want %v", got, want)
	}
}
