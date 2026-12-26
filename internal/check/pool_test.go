package check

import (
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// These functions run both as Go code and as models. A Pool may return any of its
// items or none, so their results do not depend on that.
const poolPrograms = `
type buffer struct { n int }
var buffers = sync.Pool{New: func() any { return &buffer{n: 1} }}
type server struct { name string; pool sync.Pool; after int }
func madeByNew() int { return buffers.Get().(*buffer).n }
func withoutNew() (n int) {
	var p sync.Pool
	if p.Get() == nil { n = 1 }
	p.Put(nil)
	if p.Get() == nil { n += 2 }
	p.Put(5)
	if v := p.Get(); v == nil || v == 5 { n += 4 }
	return n
}
func reused() (n int) {
	b := buffers.Get().(*buffer)
	b.n = 1
	buffers.Put(b)
	c := buffers.Get().(*buffer)
	defer buffers.Put(c)
	return c.n
}
func inStruct() int {
	s := &server{name: "a", after: 3}
	s.pool.New = func() any { return s.after }
	s.pool.Put(3)
	return s.pool.Get().(int) + len([]int{s.after})
}
func mixed() (n int) {
	p := &sync.Pool{}
	p.Put("a"); p.Put(1); p.Put("a")
	for range 4 {
		switch v := p.Get().(type) { case string: if v != "a" { return 100 }; case int: if v != 1 { return 200 } }
	}
	return 7
}
`

func TestPoolSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, poolPrograms, []string{"madeByNew", "withoutNew", "reused", "inStruct", "mixed"})
}

func TestPoolRules(t *testing.T) {
	t.Parallel()
	const header = "package p\n\nimport \"sync\"\n\ntype buf struct{ n int }\nvar pool = sync.Pool{New: func() any { return new(buf) }}\nvar x int\nvar wg sync.WaitGroup\n\n"
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"not reset", `//tla:model
func model() { b := pool.Get().(*buf); b.n = 1; pool.Put(b); if pool.Get().(*buf).n == 1 { panic("dirty") } }`, Panic, "dirty"},
		{"may be new", `//tla:model
func model() { b := pool.Get().(*buf); b.n = 1; pool.Put(b); if pool.Get().(*buf).n == 0 { panic("new") } }`, Panic, "new"},
		{"used after Put", `//tla:model
func model() { wg.Go(func() { b := pool.Get().(*buf); pool.Put(b); b.n++ }); b := pool.Get().(*buf); b.n++; wg.Wait() }`, DataRace, ""},
		{"Put twice", `//tla:model
func model() { b := pool.Get().(*buf); pool.Put(b); pool.Put(b); wg.Go(func() { pool.Get().(*buf).n++ }); pool.Get().(*buf).n++; wg.Wait() }`, DataRace, ""},
		{"one at a time", `func use() { b := pool.Get().(*buf); b.n = 0; b.n++; if b.n != 1 { panic("shared") }; pool.Put(b) }
//tla:model
func model() { for range 2 { wg.Go(use) }; use(); wg.Wait() }`, "", ""},
		{"any of them", `//tla:model
func model() { for i := range 3 { pool.Put(&buf{i}) }; if pool.Get().(*buf).n == 1 { panic("second") } }`, Panic, "second"},
		{"none twice", `//tla:model
func model() { a := &buf{5}; pool.Put(a); b, c := pool.Get(), pool.Get(); if b == c { panic("twice") } }`, "", ""},
		{"in a trace", `//tla:model
func model() { pool.Put(3); pool.Put("a"); x = 1 }
//tla:invariant
func zero() bool { return x == 0 }`, Invariant, "sync.Pool"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			res := checkOne(t, writePackage(t, header+tt.body+"\n"))
			expect(t, res, tt.want, tt.text)
			if tt.name == "in a trace" && res.Violation != nil {
				steps := res.Violation.Steps
				if got := steps[len(steps)-1].Vars["pool"]; got != `["a" 3]` {
					t.Errorf(`pool = %s, want ["a" 3]`, got)
				}
			}
		})
	}
}
