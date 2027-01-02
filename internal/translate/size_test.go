package translate_test

import (
	"math"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/translate"
)

// TestNestedCallsThroughInterfaces checks that the module stays small if a value in an
// interface can hold another one, which can hold another one, and so on. Each call can go
// to any of the types, and a step that has all ways through several calls would be huge.
func TestNestedCallsThroughInterfaces(t *testing.T) {
	t.Parallel()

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

	checkSize(t, pkg, 1_000_000)
}

// TestSortingLocalSlice checks that the module stays small if code with many branches only
// uses memory that no other goroutine can see, so that nothing in it has to end a step.
func TestSortingLocalSlice(t *testing.T) {
	t.Parallel()

	pkg := load(t, `package p

import "slices"

var x int

//tla:model
func model() {
	var xs []int
	for i := range 30 { xs = append(xs, i*17%31) }
	slices.Sort(xs)
	slices.SortFunc(xs, func(a, b int) int { return a%4 - b%4 })
	x = xs[0]
}
`, nil)

	checkSize(t, pkg, 2_000_000)
}

// TestTables checks that code that fills a table takes little more than its values.
func TestTables(t *testing.T) {
	t.Parallel()

	pkg := load(t, `package p

type pair struct{ key, val int }

var x int

//tla:model
func model() {
	x++ // so that all else is not done before TLC starts
	numbers := []int{`+strings.Repeat("7, ", 1000)+`}
	pairs := [...]pair{`+strings.Repeat("{key: 7, val: 8}, ", 500)+`}
	flags := [5000]bool{4: true, 4990: true}
	x = numbers[x] + pairs[x].val
	if flags[x] { x++ }
}
`, nil)

	checkSize(t, pkg, 40_000)
}

// checkSize checks that the module of the first model of pkg has at most so many bytes.
func checkSize(t *testing.T, pkg *translate.Package, atMost int) {
	t.Helper()

	opts := translate.Options{
		Wide: false, Steps: math.MaxInt, Around: nil, Others: nil, Ran: nil, Known: nil,
		Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
	}

	spec, err := pkg.Translate(t.Context(), pkg.Models[0], opts)
	if err != nil {
		t.Fatal(err)
	}

	if size := len(spec.TLA); size > atMost {
		t.Errorf("the module has %d bytes, want at most %d", size, atMost)
	}
}
