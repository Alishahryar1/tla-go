package check

import (
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// slicePrograms are functions of slices and arrays whose results must be the
// same in Go and in the model. What grows is kept in a package variable: Go may
// give a slice that never leaves its function more capacity.
const slicePrograms = `
type cell struct { a int; s []int }
type grid [2][3]int
type stack struct { items []int }

var ints []int
var ptrs []*int
var bytes []byte
var wide []cell
var texts []string
var table = []int{5, 6, 7}
var names = [...]string{2: "c", 0: "a"}

func (s *stack) push(n int) { s.items = append(s.items, n) }
func (s *stack) pop() int { n := s.items[len(s.items)-1]; s.items = s.items[:len(s.items)-1]; return n }

func digits(s []int) int { n := 0; for _, x := range s { n = n*10 + x }; return n }
func literals() int { s := []int{1, 2, 3}; s[1] = 7; return digits(s)*10 + len(s) }
func appends() int { var s []int; for i := range 6 { s = append(s, i) }; s = append(s, 7, 8); s = append(s, s[:2]...); return digits(s) }
func aliases() int {
	a := make([]int, 2, 4)
	b := append(a, 1)
	c := append(a, 2)
	d := append(c[:4], 3)
	d[0] = 9
	return b[2]*1000 + c[2]*100 + a[0]*10 + len(d)
}
func limited() int { a := []int{1, 2, 3, 4}; b := append(a[:2:2], 9); b[0] = 5; return digits(a)*10 + b[0] }
func reslice() int { a := []int{1, 2, 3, 4, 5}; b := a[1:3]; c := b[1:4]; c[0] = 8; return digits(a)*1000 + digits(b)*10 + cap(c) }
func growth() int { ints = nil; n := 0; for i := range 20 { ints = append(ints, i); n += (i + 1) * (i + 3) * cap(ints) }; return n }
func growthPtrs() int { ptrs = nil; n := 0; for range 5 { ptrs = append(ptrs, &n, nil, nil); n += cap(ptrs) * len(ptrs) * len(ptrs) }; return n }
func growthBytes() int { bytes = append([]byte(nil), 1); n := cap(bytes); bytes = append(bytes, make([]byte, 60)...); return n*1000 + cap(bytes) }
func growthWide() int { wide = nil; n := 0; for i := range 6 { wide = append(wide, cell{a: i}); n = n*10 + cap(wide) }; return n + wide[5].a }
func growthTexts() int { texts = append(texts[:0:0], "a", "b", "c"); n := cap(texts); if texts[2] != "c" { n = 0 }; return n }
func growthLarge() int { ints = append(make([]int, 300), 1); return cap(ints)*10 + ints[300] }
func growthHuge() int { ints = append(make([]int, 4200), 1); n := cap(ints); ptrs = append(make([]*int, 100), nil); return n*1000 + cap(ptrs) }
func spare() int { ints = append([]int(nil), 1, 2, 3); s := ints[:cap(ints)]; return len(s)*10 + s[len(s)-1] }
func copies() int {
	a := []int{1, 2, 3, 4, 5}
	n := copy(a[1:], a)
	b := make([]int, 2)
	m := copy(b, a)
	return digits(a)*1000 + digits(b)*10 + n - m
}
func cleared() int { a := []int{1, 2, 3}; clear(a[1:]); return digits(a) }
func nils() int {
	var s []int
	n := len(s) + cap(s)
	if s == nil { n += 1 }
	if s[:] == nil { n += 10 }
	if s = append(s, s...); s == nil { n += 100 }
	if s = make([]int, 0); s != nil { n += 1000 }
	if (&cell{}).s == nil { n += 10000 }
	return n
}
func structs() int {
	s := []cell{{1, nil}, {2, []int{3, 4}}}
	s[0].a += 5
	p := &s[1]
	s = append(s, *p, cell{a: 8})
	p.a = 9
	s[2].s[0] = 6
	n := 0
	for _, c := range s { n = n*10 + c.a + len(c.s) }
	return n*10 + p.s[0]
}
func arrays() int {
	a := [3]int{1, 2, 3}
	b := a
	b[0] = 7
	p := &a
	for i := range p { p[i]++ }
	s := a[1:]
	s[0] = 9
	eq := 0
	if a == [3]int{2, 9, 4} && a != b { eq = 1 }
	return digits(a[:])*10000 + digits(b[:])*10 + eq
}
func rangeCopy() int { a := [3]int{1, 2, 3}; n := 0; for i, x := range a { a[2] = 9; n = n*10 + x + i }; return n }
func grids() int { var g grid; g[1][2] = 5; h := g; h[1][2]++; row := g[1]; row[0] = 3; return g[1][2]*100 + h[1][2]*10 + row[0] + len(g[0]) }
func arrayValue() [3]int { return [3]int{4, 5, 6} }
func arrayResults() int { i := 2; return arrayValue()[i]*10 + arrayValue()[0] }
func converted() int { s := []int{1, 2, 3}; a := [2]int(s); p := (*[2]int)(s); s[0] = 8; return a[0]*10 + p[0] }
func variadic(xs ...int) int { if xs == nil { return -1 }; return digits(xs) }
func variadics() int { return variadic(1, 2)*100 + variadic([]int{3}...)*10 + variadic() }
func matrix() int { m := make([][]int, 2); for i := range m { m[i] = make([]int, i+1); m[i][i] = i + 4 }; return m[0][0]*10 + m[1][1] + len(m[1])*100 }
func stacks() int { var s stack; for i := range 4 { s.push(i + 1) }; return s.pop()*100 + s.pop()*10 + len(s.items) }
func closures() int { var fs []func() int; for i := range 3 { fs = append(fs, func() int { return i * i }) }; n := 0; for _, f := range fs { n = n*10 + f() }; return n }
func boxes() int { xs := []any{1, "b", nil, []int{4}, [2]int{5, 6}}; n := 0; for _, x := range xs { switch x := x.(type) { case int: n += x; case string: n += 10; case []int: n += x[0] * 100; case [2]int: n += x[1] * 1000; case nil: n += 10000 } }; return n }
func messages() int { c := make(chan []int, 1); d := make(chan [2]int, 1); c <- []int{1, 2}; d <- [2]int{3, 4}; s, a := <-c, <-d; return digits(s)*100 + digits(a[:]) }
func empties() int { s := make([]struct{}, 3); s = append(s, struct{}{}); t := [0]int{}; return len(s)*10 + len(t[:]) }
func initials() int { n := digits(table)*10 + len(names); if names[2] == "c" && names[1] == "" { n++ }; return n }
func size(n int) int { return n }
func made() int { s := make([]int, size(2), size(5)); t := make([]cell, size(3)); s = append(s, 4); return len(s)*1000 + cap(s)*100 + s[2]*10 + len(t) + len(t[2].s) }
func deferred() (n int) { s := []int{1}; defer func(t []int) { n = digits(t)*10 + len(s) }(s); s = append(s, 2); return 0 }
`

func TestSlicesSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, slicePrograms, []string{"literals", "appends", "aliases", "limited", "reslice", "growth",
		"growthPtrs", "growthBytes", "growthWide", "growthTexts", "growthLarge", "growthHuge", "spare", "copies", "cleared", "nils",
		"structs", "arrays", "rangeCopy", "grids", "arrayResults", "converted", "variadics", "matrix",
		"stacks", "closures", "boxes", "messages", "empties", "initials", "made", "deferred"})
}

func TestSliceRules(t *testing.T) {
	t.Parallel()
	const header = `package p

import "sync"

var _ sync.Mutex
var s, u []int
var arr [4]int
var x, y int
var mu sync.Mutex
var wg sync.WaitGroup

`
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"append without a lock", `//tla:model
func model() { for i := range 2 { go func() { s = append(s, i) }() } }`, DataRace, "s"},
		{"append under a lock", `//tla:model
func model() { for i := range 2 { wg.Go(func() { mu.Lock(); defer mu.Unlock(); s = append(s, i) }) }; wg.Wait(); x = len(s); y = 1 }
//tla:invariant
func both() bool { return y == 0 || x == 2 && s[0]+s[1] == 1 }`, "", ""},
		{"two appends into spare capacity", `//tla:model
func model() { base := make([]int, 1, 4); go func() { u = append(base, 1) }(); go func() { _ = append(base, 2) }() }`, DataRace, "append to base"},
		{"two appends that must grow", `//tla:model
func model() { base := make([]int, 1); go func() { u = append(base, 1) }(); go func() { _ = append(base, 2) }() }`, "", ""},
		{"two appends with limited capacity", `//tla:model
func model() { base := make([]int, 1, 4); base = base[:1:1]; go func() { u = append(base, 1) }(); go func() { _ = append(base, 2) }() }`, "", ""},
		{"growing reads the old elements", `//tla:model
func model() { base := make([]int, 2); go func() { u = append(base, 1) }(); base[1] = 5 }`, DataRace, "append to base"},
		{"appended elements are read", `//tla:model
func model() { from := make([]int, 2); go func() { u = append(u, from...) }(); from[1] = 5 }`, DataRace, "append to u"},
		{"a result that is shared after it is returned", `func fill(n int) []int { out := make([]int, 0, 4); for i := range n { out = append(out, i) }; return out }
//tla:model
func model() { got := fill(2); go func() { got[1] = 7 }(); x = got[1] }`, DataRace, "got[1]"},
		{"a slice filled by its own function", `func fill(n int) []int { out := make([]int, 0, 4); for i := range n { out = append(out, i) }; return out }
//tla:model
func model() { for range 2 { go func() { got := fill(2); if got[1] != 1 { panic("wrong") } }() } }`, "", ""},
		{"a slice shared while it is filled", `//tla:model
func model() { out := make([]int, 0, 4); for i := range 2 { out = append(out, i); part := out; go func() { part[0] = 5 }() } }`, DataRace, "part[0]"},
		{"an append overwrites another", `func with(n int) []int { return append(s, n) }
func init() { s = make([]int, 1, 2) }
//tla:model
func model() { a := with(1); _ = with(2); x = a[1] }
//tla:invariant
func kept() bool { return x != 2 }`, Invariant, "append to s"},
		{"different elements", `//tla:model
func model() { s = make([]int, 3); for i := range s { go func() { s[i] = i }() } }`, "", ""},
		{"overlapping parts", `//tla:model
func model() { a, b := arr[:3], arr[2:]; go func() { a[2] = 1 }(); go func() { b[0] = 2 }() }`, DataRace, "write b[0]"},
		{"separate parts", `//tla:model
func model() { a, b := arr[:2], arr[2:]; go func() { a[1] = 1 }(); go func() { b[0] = 2 }() }`, "", ""},
		{"copy of a whole array", `//tla:model
func model() { go func() { b := arr; x = b[0] }(); arr[3] = 1 }`, DataRace, "arr"},
		{"copy races with a write", `//tla:model
func model() { a := make([]int, 3); go func() { copy(a, arr[:2]) }(); a[1] = 1 }`, DataRace, "copy to a"},
		{"copy does not touch the rest", `//tla:model
func model() { a := make([]int, 3); go func() { copy(a, arr[:2]) }(); a[2] = 1 }`, "", ""},
		{"copy races with its source", `//tla:model
func model() { a := make([]int, 3); go func() { copy(a, arr[:]) }(); arr[1] = 1 }`, DataRace, "copy to a"},
		{"clear races with a read", `//tla:model
func model() { a := make([]int, 2); go func() { clear(a) }(); x = a[1] }`, DataRace, "clear a"},
		{"nothing to append", `//tla:model
func model() { base := make([]int, 1, 4); go func() { _ = append(base, base[:0]...) }(); base[0] = 1 }`, "", ""},
		{"empty elements never race", `type pair struct { a int; e struct{}; b int }
//tla:model
func model() { p := &pair{}; go func() { p.e = struct{}{} }(); *p = pair{a: 1} }`, "", ""},
		{"index out of range", `//tla:model
func model() { s = make([]int, 2); i := 2; s[i] = 1 }`, Panic, "index out of range"},
		{"negative index", `//tla:model
func model() { i := x - 1; arr[i] = 1 }`, Panic, "index out of range"},
		{"index of a value out of range", `func f() [2]int { return [2]int{} }
//tla:model
func model() { i := x + 2; x = f()[i] }`, Panic, "index out of range"},
		{"slice out of range", `//tla:model
func model() { s = make([]int, 2, 3); n := 4; s = s[:n] }`, Panic, "slice bounds out of range"},
		{"slice bounds in the wrong order", `//tla:model
func model() { i := 2; s = arr[i:x] }`, Panic, "slice bounds out of range"},
		{"slice of a nil array", `var p *[2]int
//tla:model
func model() { s = p[:] }`, Panic, "nil pointer"},
		{"negative length", `//tla:model
func model() { s = make([]int, x-1) }`, Panic, "makeslice"},
		{"capacity below the length", `//tla:model
func model() { n := 3; s = make([]int, n, x+2) }`, Panic, "makeslice"},
		{"length above a constant capacity", `//tla:model
func model() { n := x + 5; s = make([]int, n, 4) }`, Panic, "makeslice"},
		{"conversion to a longer array", `//tla:model
func model() { s = make([]int, 1); arr = [4]int(s) }`, Panic, "convert slice"},
		{"checked, then used later", `func pop() { mu.Lock(); n := len(s); mu.Unlock(); if n == 0 { return }; mu.Lock(); defer mu.Unlock(); x = s[len(s)-1]; s = s[:len(s)-1] }
//tla:model
func model() { s = []int{1}; go pop(); go pop() }`, Panic, "index out of range"},
		{"checked and used under one lock", `func pop() { mu.Lock(); defer mu.Unlock(); if len(s) == 0 { return }; x = s[len(s)-1]; s = s[:len(s)-1] }
//tla:model
func model() { s = []int{1}; go pop(); go pop() }`, "", ""},
		{"results collected by index", `//tla:model
func model() { out := make([]int, 2); for i := range out { wg.Go(func() { out[i] = i + 1 }) }; wg.Wait(); x = out[0] + out[1]; y = 1 }
//tla:invariant
func sum() bool { return y == 0 || x == 3 }`, "", ""},
		{"one mutex for each element", `var mus [2]sync.Mutex
func add(i int) { mus[i].Lock(); defer mus[i].Unlock(); arr[i]++ }
//tla:model
func model() { go add(0); go add(1); go add(1) }`, "", ""},
		{"the wrong mutex for an element", `var mus [2]sync.Mutex
func add(i, j int) { mus[i].Lock(); defer mus[i].Unlock(); arr[j]++ }
//tla:model
func model() { go add(0, 1); go add(1, 1) }`, DataRace, "arr[j]"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			v := checkOne(t, writePackage(t, header+tt.body)).Violation
			var got Kind
			if v != nil {
				got = v.Kind
			}
			if got != tt.want {
				t.Fatalf("violation = %q, want %q (%+v)", got, tt.want, v)
			}
			if v == nil {
				return
			}
			var actions []string
			for _, s := range append(v.Steps, v.Pending...) {
				actions = append(actions, s.Action)
			}
			if !strings.Contains(strings.Join(actions, "\n"), tt.text) {
				t.Errorf("the report does not mention %q: %q", tt.text, actions)
			}
		})
	}
}

func TestShowsSlices(t *testing.T) {
	shard.Parallel(t)
	v := checkOne(t, writePackage(t, `package p

type item struct { n int; tags []string }
var items []item
var none []int
var pair = [2]bool{true, false}
var done bool

//tla:model
func model() { items = append(items, item{1, []string{"a"}}, item{n: 2}); done = none == nil && pair[0] }
//tla:invariant
func notDone() bool { return !done }`)).Violation
	if v == nil {
		t.Fatal("no violation")
	}
	vars := v.Steps[len(v.Steps)-1].Vars
	for name, want := range map[string]string{
		"items": `[{n:1 tags:["a"]} {n:2 tags:nil}]`,
		"none":  "nil",
		"pair":  "[true false]",
	} {
		if vars[name] != want {
			t.Errorf("%s = %s, want %s", name, vars[name], want)
		}
	}
}
