package translate_test

import (
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/translate"
)

// TestTranslatesWithoutGo checks that the go command, which is slow, is asked for the packages of
// a program only once.
func TestTranslatesWithoutGo(t *testing.T) {
	const steps = 1000

	opts := translate.Options{
		Wide: false, Steps: steps, Around: nil, Others: nil, Ran: nil, Known: nil,
		Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
	}

	pkg := load(t, `package p

import (
	"bytes"
	"slices"

	"p/other"
)

//tla:model
func model() { _ = bytes.Clone(slices.Collect(other.Values())) }
`, map[string]string{
		"other/other.go": `package other

import (
	"iter"
	"slices"
)

func Values() iter.Seq[byte] { return slices.Values([]byte("a")) }
`,
	})

	t.Setenv("PATH", "")

	_, err := pkg.Translate(t.Context(), pkg.Models[0], opts)
	if err != nil {
		t.Error(err)
	}
}

// TestSaysWhatIsBroken checks that code that Go does not accept is not translated, wherever it is.
func TestSaysWhatIsBroken(t *testing.T) {
	t.Parallel()

	const program = "package p\n\nimport \"p/a\"\n\nvar V = 1\n\n//tla:model\nfunc model() { a.F() }\n"

	for name, broken := range map[string]struct{ program, other, want string }{
		"syntax":           {"package p\n\nfunc F() { x := }\n", "package a\n", "expected operand"},
		"type":             {"package p\n\nvar x int = \"a\"\n", "package a\n", "cannot use"},
		"imported package": {program, "package a\n\nfunc F() { return 1 }\n", "too many return values"},
		"missing package":  {program, "package a\n\nimport \"p/b\"\n\nfunc F() { b.F() }\n", "package p/b is not in std"},
		"cycle":            {program, "package a\n\nimport \"p\"\n\nfunc F() { p.V++ }\n", "import cycle not allowed"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()

			_, err := translate.Load(t.Context(), write(t, broken.program, map[string]string{"a/a.go": broken.other}))
			if err == nil || !strings.Contains(err.Error(), broken.want) {
				t.Errorf("got error %v, want one with %q", err, broken.want)
			}
		})
	}
}
