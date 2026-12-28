package translate_test

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/translate"
)

// parsed returns the only file of a package and its types.
func parsed(t *testing.T, text string) (*ast.File, *types.Package) {
	t.Helper()

	fset := token.NewFileSet()

	file, err := parser.ParseFile(fset, "p.go", "package p\n\n"+text, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}

	pkg, err := new(types.Config).Check("p", fset, []*ast.File{file}, nil)
	if err != nil {
		t.Fatal(err)
	}

	return file, pkg
}

// TestMirrors checks that a version of Go with other private fields than those that a
// replacement uses is an error. Otherwise a model would read the wrong ones.
func TestMirrors(t *testing.T) {
	t.Parallel()

	file, ours := parsed(t, "// T is a T.\n//\n//tla-go:mirror\ntype T struct {\n\t_ bool\n\tb []string\n}\n")

	for _, test := range []struct {
		name, original string
		same           bool
	}{
		{"same", "type T struct { a bool; b []string }", true},
		{"other type of an unused field", "type T struct { a func(); b []string }", true},
		{"more fields", "type T struct { a bool; b []string; c int }", true},
		{"other name", "type T struct { a bool; c []string }", false},
		{"larger unused field", "type T struct { a [2]bool; b []string }", false},
		{"fewer fields", "type T struct { b []string }", false},
		{"no struct", "type T int", false},
		{"no type", "", false},
	} {
		t.Run(test.name, func(t *testing.T) {
			t.Parallel()

			_, original := parsed(t, test.original)

			err := translate.CheckMirrors(file, ours, original)
			if (err == nil) != test.same {
				t.Errorf("the result is %v", err)
			}
		})
	}
}
