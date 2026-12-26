package check

import (
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

const atomicPrograms = `
type config struct { a, b int }
type counters struct { name string; hits atomic.Int64; on atomic.Bool; last int }

func integers() (n int) {
	bit := 1
	check := func(ok bool) { if ok { n += bit }; bit *= 2 }
	var a atomic.Int32
	check(a.Load() == 0 && a.Add(5) == 5 && a.Add(-7) == -2 && a.Load() == -2)
	check(a.Swap(9) == -2 && a.Load() == 9)
	check(!a.CompareAndSwap(8, 1) && a.Load() == 9 && a.CompareAndSwap(9, 1) && a.Load() == 1)
	a.Store(40)
	check(a.Load() == 40)
	var b atomic.Int64; var c atomic.Uint32; var d atomic.Uint64; var e atomic.Uintptr
	b.Store(3); c.Store(4); d.Store(5); e.Store(6)
	check(b.Add(1) == 4 && c.Add(1) == 5 && d.Add(1) == 6 && e.Add(1) == 7)
	check(c.Add(^uint32(0)) == 4 && d.Add(^uint64(1)) == 4)
	return n
}
func functions() (n int) {
	var a int32; var b int64; var c uint32; var d uint64; var e uintptr
	atomic.StoreInt32(&a, 3)
	if atomic.AddInt32(&a, 2) == 5 && a == 5 { n += 1 }
	if atomic.SwapInt64(&b, 7) == 0 && atomic.LoadInt64(&b) == 7 { n += 2 }
	if !atomic.CompareAndSwapUint32(&c, 1, 2) && atomic.CompareAndSwapUint32(&c, 0, 2) && c == 2 { n += 4 }
	if atomic.AddUint32(&c, ^uint32(0)) == 1 && atomic.AddUint64(&d, 8) == 8 { n += 8 }
	atomic.StoreUintptr(&e, 5)
	if atomic.LoadUintptr(&e) == 5 { n += 16 }
	s := []int32{1, 2}
	atomic.AddInt32(&s[1], 5)
	if s[0] == 1 && s[1] == 7 { n += 32 }
	return n
}
func booleans() (n int) {
	var b atomic.Bool
	if !b.Load() && !b.Swap(true) && b.Load() { n += 1 }
	if b.CompareAndSwap(true, false) && !b.CompareAndSwap(true, false) && !b.Load() { n += 2 }
	return n
}
func pointers() (n int) {
	var p atomic.Pointer[config]
	first := &config{1, 2}
	if p.Load() == nil && p.CompareAndSwap(nil, first) && p.Load() == first { n += 1 }
	old := p.Swap(&config{3, 4})
	if old == first && p.Load().b == 4 && !p.CompareAndSwap(first, nil) { n += 2 }
	p.Store(nil)
	if p.Load() == nil { n += 4 }
	return n
}
func values() (n int) {
	var v atomic.Value
	if v.Load() == nil { n += 1 }
	v.Store(config{1, 2})
	if c, ok := v.Load().(config); ok && c.b == 2 { n += 2 }
	if v.Swap(config{3, 4}).(config).a == 1 && v.Load() == any(config{3, 4}) { n += 4 }
	return n
}
func inStructs() int {
	cs := make([]counters, 2)
	c := &cs[1]
	c.last = 3
	func() { defer c.hits.Add(4); defer c.on.Store(true); c.hits.Store(10) }()
	if !c.on.Load() || cs[0].on.Load() || cs[0].hits.Load() != 0 { return 0 }
	return int(c.hits.Load())*10 + c.last
}
func once() (n int) {
	var o sync.Once
	for range 3 { o.Do(func() { n++ }) }
	o.Do(func() { n += 100 })
	var other sync.Once
	other.Do(func() { o.Do(func() { n += 100 }); n += 10 })
	f := sync.OnceFunc(func() { n += 1000 })
	f(); f()
	return n
}
`

func TestAtomicSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, atomicPrograms, []string{"integers", "functions", "booleans", "pointers", "values", "inStructs", "once"})
}

func TestAtomicRules(t *testing.T) {
	t.Parallel()
	const header = `package p

import ("sync"; "sync/atomic")

type config struct { a, b int }
var n atomic.Int32
var ready atomic.Bool
var current atomic.Pointer[config]
var value atomic.Value
var once sync.Once
var wg sync.WaitGroup
var x int
var raw int32
`
	tests := []struct {
		name, body string
		want       Kind   // empty for no violation
		text       string // in the report
	}{
		{"counter", `//tla:model
func model() { for range 2 { wg.Go(func() { n.Add(1) }) }; wg.Wait(); if n.Load() != 2 { panic("lost") } }`, "", ""},
		{"load and then store", `//tla:model
func model() { for range 2 { wg.Go(func() { n.Store(n.Load() + 1) }) }; wg.Wait(); if n.Load() != 2 { panic("lost") } }`, Panic, "store to n"},
		{"load in an invariant", `//tla:model
func model() { for range 2 { go func() { n.Add(1); defer n.Add(-1); x := 1; _ = x }() } }
//tla:invariant
func alone() bool { return n.Load() <= 1 }`, Invariant, "add to n"},
		{"functions", `//tla:model
func model() { go atomicAdd(); atomicAdd(); if atomic.LoadInt32(&raw) == 0 { panic("lost") } }
func atomicAdd() { atomic.AddInt32(&raw, 1) }`, "", ""},
		{"plain read", `//tla:model
func model() { go func() { atomic.AddInt32(&raw, 1) }(); if raw > 0 { x = 1 } }`, DataRace, "add to raw"},
		{"plain write", `//tla:model
func model() { go func() { x = int(atomic.LoadInt32(&raw)) }(); raw = 1 }`, DataRace, "load raw"},
		{"plain read of an atomic read", `//tla:model
func model() { go func() { n.Store(atomic.LoadInt32(&raw)) }(); if raw > 0 { x = 1 } }`, "", ""},
		{"publish", `//tla:model
func model() { go func() { x = 5; ready.Store(true) }(); if ready.Load() && x != 5 { panic("early") } }`, "", ""},
		{"publish too early", `//tla:model
func model() { go func() { ready.Store(true); x = 5 }(); if ready.Load() && x != 5 { panic("early") } }`, DataRace, "write x"},
		{"spin lock", `func inc() { for !ready.CompareAndSwap(false, true) {}; x++; ready.Store(false) }
//tla:model
func model() { wg.Go(inc); wg.Go(inc); wg.Wait(); if x != 2 { panic("lost") } }`, "", ""},
		{"spin lock without the swap", `func inc() { for ready.Load() {}; ready.Store(true); x++; ready.Store(false) }
//tla:model
func model() { go inc(); go inc() }`, DataRace, "x"},
		{"whole config", `//tla:model
func model() { current.Store(&config{1, 1}); go func() { current.Store(&config{2, 2}) }(); if c := current.Load(); c.a != c.b { panic("mixed") } }`, "", ""},
		{"config changed in place", `//tla:model
func model() { current.Store(&config{1, 1}); go func() { current.Load().a = 2 }(); if c := current.Load(); c.a != c.b { panic("mixed") } }`, DataRace, "write a config.a"},
		{"nil in a Value", `//tla:model
func model() { value.Store(nil) }`, Panic, "store of nil value into Value"},
		{"two types in a Value", `//tla:model
func model() { value.Store(1); value.Store("a") }`, Panic, "store of inconsistently typed value into Value"},
		{"nil counter", `//tla:model
func model() { var c *atomic.Int32; c.Add(1) }`, Panic, "nil pointer"},
		{"once", `func setup() { once.Do(func() { x++ }); if x != 1 { panic("not ready") } }
//tla:model
func model() { go setup(); go setup(); setup() }`, "", ""},
		{"read without the once", `//tla:model
func model() { go once.Do(func() { x++ }); if x > 0 { x = 2 } }`, DataRace, "write x"},
		{"two onces", `//tla:model
func model() { var a, b sync.Once; go func() { a.Do(func() { x++ }) }(); b.Do(func() { x++ }) }`, DataRace, "write x"},
		{"once in itself", `//tla:model
func model() { once.Do(func() { once.Do(func() {}) }) }`, Deadlock, "call a sync.Once"},
		{"once waits for its caller", `//tla:model
func model() { c := make(chan int); go func() { once.Do(func() { <-c }); c <- 1 }(); once.Do(func() { <-c }) }`, Deadlock, "receive from c"},
		{"once func", `//tla:model
func model() { f := sync.OnceFunc(func() { x++ }); go f(); f(); if x != 1 { panic("not ready") } }`, "", ""},
		{"once in init", `func init() { once.Do(func() { x = 1 }); n.Store(3) }
//tla:model
func model() { once.Do(func() { x = 2 }); if x != 1 || n.Load() != 3 { panic("not initialized") } }`, "", ""},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			v := checkOne(t, writePackage(t, header+tt.body+"\n")).Violation
			var got Kind
			var actions []string
			if v != nil {
				got = v.Kind
				for _, s := range append(v.Steps, v.Pending...) {
					actions = append(actions, s.Action)
					if !strings.HasSuffix(s.Pos.Filename, "p.go") {
						t.Errorf("%q is reported at %s, outside the package", s.Action, s.Pos)
					}
				}
			}
			if got != tt.want {
				t.Fatalf("violation = %q, want %q (%q)", got, tt.want, actions)
			}
			if !strings.Contains(strings.Join(actions, "\n"), tt.text) {
				t.Errorf("the report does not mention %q: %q", tt.text, actions)
			}
		})
	}
}

func TestShowsAtomics(t *testing.T) {
	shard.Parallel(t)
	v := checkOne(t, writePackage(t, `package p

import ("sync"; "sync/atomic")

type state struct { n atomic.Int32; on atomic.Bool; p atomic.Pointer[int]; v atomic.Value; o sync.Once }
var s state

//tla:model
func model() { s.o.Do(func() { s.n.Add(2); s.on.Store(true); s.p.Store(new(int)); s.v.Store("a") }); panic("stop") }
`)).Violation
	if v == nil {
		t.Fatal("no violation")
	}
	first, last := v.Steps[0].Vars["s"], v.Steps[len(v.Steps)-1].Vars["s"]
	if want := "{n:0 on:false p:nil v:nil o:running}"; first != want {
		t.Errorf("at first s is shown as %s, want %s", first, want)
	}
	if want := `{n:2 on:true p:&0 v:"a" o:done}`; last != want {
		t.Errorf("at last s is shown as %s, want %s", last, want)
	}
}
