package check

import (
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

const syncMapPrograms = `
func bits(bs ...bool) (n int) { for _, b := range bs { n *= 2; if b { n++ } }; return n }
func basics() int {
	var m sync.Map
	_, none := m.Load("a")
	m.Store("a", 1)
	m.Store("a", 2)
	v, ok := m.Load("a")
	was, loaded := m.LoadOrStore("a", 3)
	is, loadedB := m.LoadOrStore("b", 4)
	old, had := m.Swap("b", 5)
	_, hadC := m.Swap("c", 6)
	five, _ := m.Load("b")
	six, _ := m.Load("c")
	return bits(five == 5, six == 6, none, v == 2, ok, was == 2, loaded, is == 4, loadedB, old == 4, had, hadC)
}
func deleting() int {
	var m sync.Map
	m.Store(1, "x"); m.Store(2, "y"); m.Store(3, "z")
	v, ok := m.LoadAndDelete(1)
	_, again := m.LoadAndDelete(1)
	m.Delete(2)
	m.Delete(9)
	_, two := m.Load(2)
	_, three := m.Load(3)
	m.Clear()
	_, cleared := m.Load(3)
	return bits(v == "x", ok, again, two, three, cleared)
}
func comparing() int {
	m := &sync.Map{}
	m.Store(1, 10)
	a, b, c := m.CompareAndSwap(1, 11, 12), m.CompareAndSwap(1, 10, 12), m.CompareAndSwap(2, nil, 1)
	d, e, f := m.CompareAndDelete(1, 10), m.CompareAndDelete(1, 12), m.CompareAndDelete(1, nil)
	_, ok := m.Load(1)
	return bits(a, b, c, d, e, f, ok)
}
type key struct { a int; b string }
func keysOfAnyType() (n int) {
	var m sync.Map
	x := 0
	m.Store(1, 1); m.Store("1", 2); m.Store(int8(1), 3); m.Store(key{1, "a"}, 4); m.Store(&x, 5); m.Store(nil, 6)
	for _, k := range []any{1, "1", int8(1), key{1, "a"}, &x, nil, uint(1), key{1, "b"}} {
		n *= 10
		if v, ok := m.Load(k); ok { n += v.(int) }
	}
	return n
}
func ranging() (sum int) {
	var m sync.Map
	for i := range 3 { m.Store(i, i*i+1) }
	m.Range(func(k, v any) bool { sum += k.(int)*10 + v.(int); return true })
	calls := 0
	m.Range(func(k, v any) bool { calls++; return false })
	for k := range m.Range { m.Delete(k); calls += 10 }
	m.Range(func(k, v any) bool { calls += 100; return true })
	return sum*1000 + calls
}
func onceEach() (calls int) {
	var m sync.Map
	m.Store(1, 0); m.Store(2, 0)
	m.Range(func(k, v any) bool { m.Delete(k); m.Store(k, 1); calls++; return calls < 9 })
	m.Range(func(k, v any) bool { calls = calls*10 + v.(int); return true })
	one, two := 0, 0
	m.Range(func(k, v any) bool { m.Clear(); m.Store(k, 1); if k == 1 { one++ } else { two++ }; return one+two < 5 })
	return calls*10 + bits(one <= 1, two <= 1)
}
func badKey(f func()) (n int) { defer func() { if recover() != nil { n = 1 } }(); f(); return 0 }
func failures() int {
	var m, none = &sync.Map{}, (*sync.Map)(nil)
	m.Store(1, []int{1})
	return bits(badKey(func() { m.Store([]int{1}, 1) }) == 1, badKey(func() { m.Load(func() {}) }) == 1,
		badKey(func() { m.CompareAndSwap(1, []int{1}, 2) }) == 1, badKey(func() { m.CompareAndSwap(1, 5, 2) }) == 1,
		badKey(func() { none.Load(1) }) == 1, badKey(func() { none.Range(nil) }) == 1)
}
type registry struct { name string; byID sync.Map; n int }
func inStruct() int {
	r := &registry{name: "r"}
	r.byID.Store(7, r)
	v, _ := r.byID.Load(7)
	v.(*registry).n = 3
	return r.n
}
func concurrent() int {
	var m sync.Map
	var wg sync.WaitGroup
	for i := range 3 { wg.Go(func() { m.Store(i, i); m.LoadOrStore("n", 5) }) }
	wg.Wait()
	n := 0
	m.Range(func(k, v any) bool { n += v.(int); return true })
	return n
}
`

func TestSyncMapSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, syncMapPrograms, []string{"basics", "deleting", "comparing", "keysOfAnyType", "ranging", "onceEach",
		"failures", "inStruct", "concurrent"})
}

func TestSyncMapRules(t *testing.T) {
	t.Parallel()
	const header = "package p\n\nimport \"sync\"\n\nvar m sync.Map\nvar x int\nvar wg sync.WaitGroup\n\n"
	const zero = "\n//tla:invariant\nfunc zero() bool { return x == 0 }"
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"load and then store", `func get() { if _, ok := m.Load("k"); !ok { m.Store("k", 1); mu.Lock(); x++; made := x; mu.Unlock(); if made == 2 { panic("made twice") } } }
var mu sync.Mutex
//tla:model
func model() { go get(); get() }`, Panic, "made twice"},
		{"LoadOrStore", `func get() { if _, ok := m.LoadOrStore("k", 1); !ok { x++; if x == 2 { panic("made twice") } } }
//tla:model
func model() { go get(); get() }`, "", ""},
		{"publishes", `//tla:model
func model() { go func() { x = 1; m.Store(1, 1) }(); if _, ok := m.Load(1); ok && x != 1 { panic("old") } }`, "", ""},
		{"does not publish", `//tla:model
func model() { go func() { m.Store(1, 1); x = 1 }(); if _, ok := m.Load(1); ok { x = 2 } }`, DataRace, "write x"},
		{"values are not guarded", `//tla:model
func model() { m.Store(1, &x); for range 2 { wg.Go(func() { v, _ := m.Load(1); *v.(*int) = 1 }) }; wg.Wait() }`, DataRace, ""},
		{"assigned while in use", `//tla:model
func model() { go m.Store(1, 1); m = sync.Map{} }`, DataRace, "write m"},
		{"assigned during a range", `//tla:model
func model() { m.Store(1, 1); go func() { m = sync.Map{} }(); m.Range(func(k, v any) bool { return true }) }`, DataRace, "write m"},
		{"range during a store", `//tla:model
func model() { m.Store(1, 1); go m.Store(2, 1); n := 0; m.Range(func(k, v any) bool { n++; return true }); if n == 2 { x = 1 } }` + zero, Invariant, "Range of a sync.Map: 2"},
		{"range is no snapshot", `//tla:model
func model() { go func() { m.Store(1, 1); m.Store(2, 1) }(); two, one := false, false; m.Range(func(k, v any) bool { if k == 1 { one = true } else { two = true }; return true }); if two && !one { x = 1 } }` + zero, Invariant, "Range of a sync.Map"},
		{"range finds what stays", `//tla:model
func model() { m.Store(1, 1); m.Store(2, 1); go m.Delete(2); found := false; m.Range(func(k, v any) bool { found = found || k == 1; return true }); if !found { x = 1 } }` + zero, "", ""},
		{"range goes on after Clear", `//tla:model
func model() { m.Store(1, 1); m.Store(2, 1); n := 0; m.Range(func(k, v any) bool { n++; m.Clear(); m.Store(k, 2); if v == 2 { panic("new") }; return true }); if n == 2 { x = 1 } }` + zero, Invariant, "Range of a sync.Map: 2"},
		{"range goes on after Clear by another", `//tla:model
func model() { m.Store(1, 1); m.Store(2, 1); go m.Clear(); one, two := false, false; m.Range(func(k, v any) bool { if k == 1 { _, one = m.Load(1); one = !one } else { two = one }; return true }); if two { x = 1 } }` + zero, Invariant, "Clear of a sync.Map"},
		{"compare and swap once", `//tla:model
func model() { m.Store(1, 0); for i := range 2 { wg.Go(func() { if m.CompareAndSwap(1, 0, i+1) { x++ } }) }; wg.Wait(); if x != 1 { panic("not once") } }`, "", ""},
		{"in an invariant", `//tla:model
func model() { m.Store("a", 1); m.Store("b", 2) }
//tla:invariant
func small() bool { m.Range(func(k, v any) bool { return v.(int) < 2 }); v, ok := m.Load("b"); return !ok || v == 3 }`, Invariant, "Store of a sync.Map"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			res := checkOne(t, writePackage(t, header+tt.body+"\n"))
			expect(t, res, tt.want, tt.text)
			if tt.name == "in an invariant" && res.Violation != nil {
				steps := res.Violation.Steps
				if got := steps[len(steps)-1].Vars["m"]; got != `map["a":1 "b":2]` {
					t.Errorf(`m = %s, want map["a":1 "b":2]`, got)
				}
			}
		})
	}
}
