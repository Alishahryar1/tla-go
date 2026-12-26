package check

import (
	"errors"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// invariantPrograms are functions with loops whose results must be the same in
// Go and in an invariant.
const invariantPrograms = `
type node struct { v int; next *node }
type wrapped struct { err error }
func (w *wrapped) Error() string { return "wrapped" }
func (w *wrapped) Unwrap() error { return w.err }

var b = []int{3, 1, 2, 5}
var empty []int
var words = []string{"a", "b"}
var grid = [2][3]int{{1, 2, 3}, {4, 5, 6}}
var list = &node{1, &node{2, &node{4, nil}}}
var base = errors.New("base")
var chain error = &wrapped{&wrapped{base}}

func total() int { n := 0; for _, v := range b { n += v }; return n }
func returns() int { for i, v := range b { if i > 0 && v > 1 { return i } }; return -1 }
func breaks() int { n := 0; for _, v := range b { if v == 2 { break }; n = n*10 + v }; return n }
func continues() int { n := 0; for _, v := range b { if v == 1 { continue }; n = n*10 + v }; return n }
func none() int { for range empty { return 1 }; return 0 }
func counts() int { n := 0; for i := range 4 { n += i }; for i := 10; i > 0; i -= 3 { n += i * 10 }; return n }
func swaps() int { x, y := 0, 1; for range 10 { x, y = y, x+y }; return x }
func nested() int { n := 0; for i := range grid { for j := range grid[i] { n = n*2 + grid[i][j] }; n += 100 }; return n }
func labels() int {
	n := 0
outer:
	for i := range 4 {
		for j := range 4 {
			if j == 3 { continue outer }
			if i == 2 { break outer }
			n = n*3 + i + j
		}
	}
	return n
}
func max(s []int) int { m := s[0]; for _, v := range s { if v > m { m = v } }; return m }
func calls() int { n := 0; for i := range b { n = n*10 + max(b[:i+1]) }; return n + max(b) }
func follows() int { n := 0; for p := list; p != nil; p = p.next { n += p.v }; return n }
func localArray() int { var seen [8]bool; for _, v := range b { if seen[v] { return 0 }; seen[v] = true }; if seen[5] && !seen[4] { return 1 }; return 2 }
func localStruct() int { var s struct { n, m int }; p := &s; for _, v := range b { p.n += v; if p.n > p.m { p.m = p.n - v } }; return s.n*100 + s.m }
func newVariables() int { var fs [3]func() int; for i := range fs { fs[i] = func() int { return i + 2 } }; n := 0; for _, f := range fs { n = n*10 + f() }; return n }
func jumps() int { n := 0
again:
	n += 3
	if n < 10 { goto again }
	return n
}
func wraps() int { var n uint8; for range 30 { n += 10 }; return int(n) }
func contains() int { n := 0; for i, w := range words { if w == "b" { n = i + 1 } }; return n }
func inChain() int { if errors.Is(chain, base) && !errors.Is(chain, chain.(*wrapped).err.(*wrapped).err) { return 1 }; return 2 }
func many() int { n := 0; for i := range 500 { n += i }; return n }
`

func TestInvariantLoopsSameAsGo(t *testing.T) {
	t.Parallel()
	names := []string{"total", "returns", "breaks", "continues", "none", "counts", "swaps", "nested", "labels", "calls",
		"follows", "localArray", "localStruct", "newVariables", "jumps", "wraps", "contains", "inChain", "many"}
	imports, want := runInGo(t, invariantPrograms, names, nil)
	for i, name := range names {
		t.Run(name, func(t *testing.T) {
			shard.Parallel(t)
			// The second invariant must break: that shows that they are evaluated.
			v := checkOne(t, writePackage(t, "package p\n\n"+imports+invariantPrograms+`
//tla:model
func model() {}

//tla:invariant
func same() bool { return `+name+`() == `+want[i]+` }

//tla:invariant
func different() bool { return `+name+`() != `+want[i]+` }
`)).Violation
			if v == nil || v.Kind != Invariant || v.Rule != "different" {
				t.Fatalf("got %+v, but Go returns %s", v, want[i])
			}
		})
	}
}

func TestInvariantLoops(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, src string
		want      Kind
		err       error
	}{
		{"every element", `var mu sync.Mutex
var balances = []int{50, 0}
func take(n int) {
	mu.Lock(); ok := balances[0] >= n; mu.Unlock()
	if ok { mu.Lock(); balances[0] -= n; balances[1] += n; mu.Unlock() }
}
//tla:model
func model() { go take(30); take(30) }
//tla:invariant
func noneNegative() bool { for _, n := range balances { if n < 0 { return false } }; return true }`, Invariant, nil},
		{"every element, fixed", `var mu sync.Mutex
var balances = []int{50, 0}
func take(n int) {
	mu.Lock(); defer mu.Unlock()
	if balances[0] >= n { balances[0] -= n; balances[1] += n }
}
//tla:model
func model() { go take(30); take(30) }
//tla:invariant
func noneNegative() bool { for _, n := range balances { if n < 0 { return false } }; return true }`, "", nil},
		{"index out of range", `var mu sync.Mutex
var b = []int{1, 2}
//tla:model
func model() { mu.Lock(); mu.Unlock() }
//tla:invariant
func inv() bool { for i := range 3 { if b[i] == 0 { return false } }; return true }`, "", ErrPanic},
		{"endless", `var mu sync.Mutex
var x int
//tla:model
func model() { mu.Lock(); mu.Unlock() }
//tla:invariant
func inv() bool { for x == 0 { }; return true }`, "", ErrEndless},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			results, err := Check(t.Context(), writePackage(t, "package p\n\nimport \"sync\"\n\n"+tt.src+"\n"), Options{Jar: tlcJar(t)})
			if !errors.Is(err, tt.err) {
				t.Fatalf("err = %v, want %v", err, tt.err)
			}
			if err != nil {
				return
			}
			var got Kind
			if v := results[0].Violation; v != nil {
				got = v.Kind
			}
			if got != tt.want {
				t.Fatalf("violation = %q, want %q", got, tt.want)
			}
		})
	}
}
