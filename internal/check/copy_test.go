package check

import (
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// These functions run both as Go code and as models.
const copyPrograms = `
type guarded struct { mu sync.Mutex; rw sync.RWMutex; wg sync.WaitGroup; once sync.Once; n atomic.Int32; x int }
type outer struct { a guarded; b *guarded }
func newGuarded(x int) *guarded { return &guarded{x: x} }
func newLocks() (n int) {
	o := &outer{a: *newGuarded(3)}
	o.a.mu.Lock(); o.a.rw.RLock()
	o.a.wg.Go(func() { n += o.a.x })
	o.a.wg.Wait()
	o.a.once.Do(func() { n += 10 })
	return n + int(o.a.n.Add(1))*100
}
func usedLocks() (n int) {
	first := newGuarded(1)
	first.once.Do(func() { n++ }); first.n.Store(4); first.mu.Lock(); first.rw.RLock(); first.wg.Add(1)
	get := func() *guarded { return first }
	second := &outer{a: *get()}
	first.mu.Unlock(); first.wg.Done(); first.wg.Wait()
	second.a.once.Do(func() { n += 10 })
	second.a.mu.Unlock(); second.a.rw.RUnlock(); second.a.rw.Lock(); second.a.wg.Done(); second.a.wg.Wait()
	return n + int(second.a.n.Load())*100
}
func finalizers() int {
	g := newGuarded(7)
	runtime.SetFinalizer(g, func(g *guarded) { g.x = 0 })
	runtime.SetFinalizer(g, nil)
	runtime.SetFinalizer(g, (*guarded).reset)
	x := g.x
	runtime.KeepAlive(g)
	return x
}
func (g *guarded) reset() { g.x = 0 }
`

func TestCopySameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, copyPrograms, []string{"newLocks", "usedLocks", "finalizers"})
}

func TestCopyRules(t *testing.T) {
	t.Parallel()
	const header = "package p\n\nimport \"sync\"\n\ntype s struct { mu sync.Mutex; wg sync.WaitGroup }\nvar a = &s{}\nvar b s\nfunc get() *s { return a }\n\n//tla:model\n"
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"new", `func model() { b = *get(); b.mu.Lock() }`, "", ""},
		{"locked", `func model() { a.mu.Lock(); b = *get(); b.mu.Lock() }`, Deadlock, "b.mu"},
		{"while it is locked", `func model() { go func() { a.mu.Lock() }(); b = *get() }`, DataRace, ""},
		{"while it counts", `func model() { go func() { a.wg.Add(1) }(); b = *get() }`, DataRace, ""},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			expect(t, checkOne(t, writePackage(t, header+tt.body+"\n")), tt.want, tt.text)
		})
	}
}
