package translate_test

import (
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/translate"
)

// TestNestedCallsThroughInterfaces checks that the module stays small if a value in an
// interface can hold another one, which can hold another one, and so on. Each call can go
// to any of the types, and a step that has all ways through several calls would be huge.
func TestNestedCallsThroughInterfaces(t *testing.T) {
	t.Parallel()

	const atMost = 1_000_000

	var types, wraps strings.Builder

	for _, name := range []string{"a", "b", "c", "d", "e", "f"} {
		types.WriteString("type " + name + " struct{ shape }\n")
		wraps.WriteString("\ts = " + name + "{s}\n")
	}

	pkg := load(t, `package p

type shape interface{ area() int }
type square struct{ side int }

func (s square) area() int { return s.side }

var x int

`+types.String()+`
//tla:model
func model() {
	var s shape = square{2}
`+wraps.String()+`	x = s.area()
}
`, nil)

	opts := translate.Options{Wide: false, Steps: 1000, Around: nil, Unset: nil, EveryOrder: false}

	spec, err := pkg.Translate(pkg.Models[0], opts)
	if err != nil {
		t.Fatal(err)
	}

	if size := len(spec.TLA); size > atMost {
		t.Errorf("the module has %d bytes, want at most %d", size, atMost)
	}
}
