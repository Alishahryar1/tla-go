package check

import (
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

const lockPrograms = `
func b2i(bs ...bool) (n int) { for _, b := range bs { n *= 2; if b { n++ } }; return n }
func tryMutex() int {
	var mu sync.Mutex
	a, b := mu.TryLock(), mu.TryLock()
	mu.Unlock()
	return b2i(a, b, mu.TryLock())
}
func tryRWMutex() int {
	var rw sync.RWMutex
	a, b, c := rw.TryRLock(), rw.TryRLock(), rw.TryLock()
	rw.RUnlock(); rw.RUnlock()
	return b2i(a, b, c, rw.TryLock(), rw.TryLock(), rw.TryRLock())
}
func tryDeferred() int {
	var mu sync.Mutex
	func() { defer mu.TryLock() }()
	return b2i(mu.TryLock())
}
type guarded struct { l sync.Locker; n int }
func (g *guarded) add(k int) int { g.l.Lock(); defer g.l.Unlock(); g.n += k; return g.n }
func lockers() (n int) {
	var mu sync.Mutex
	var rw sync.RWMutex
	for i, l := range []sync.Locker{&mu, &rw, rw.RLocker(), &struct{ sync.Mutex }{}} {
		g := guarded{l: l, n: i}
		g.add(1)
		n = n*10 + g.add(1)
	}
	return n
}
func readLockers() int {
	var rw sync.RWMutex
	l := rw.RLocker()
	l.Lock(); l.Lock()
	a := rw.TryLock()
	l.Unlock(); l.Unlock()
	return b2i(a, rw.TryLock(), l == rw.RLocker())
}
type tryer interface { sync.Locker; TryLock() bool }
func tryThroughInterface() int {
	var rw sync.RWMutex
	var t tryer = &rw
	return b2i(t.TryLock(), t.TryLock())
}
func waiter() (n int) {
	var wg sync.WaitGroup
	var w interface { Add(int); Done(); Wait() } = &wg
	w.Add(1)
	go func() { n = 5; w.Done() }()
	w.Wait()
	return n
}
func startedLock() int {
	var mu sync.Mutex
	var wg sync.WaitGroup
	wg.Add(1)
	go wg.Done()
	wg.Wait()
	mu.Lock()
	go mu.Unlock()
	mu.Lock()
	return 3
}
func onceValue() int {
	calls := 0
	f := sync.OnceValue(func() int { calls++; return calls * 5 })
	g := sync.OnceValue[string](func() string { calls += 10; return "a" })
	if g() != "a" { return 0 }
	return f()*100 + f() + calls
}
type failure struct{ code int }
func (f *failure) Error() string { return "failed" }
func onceValues() int {
	f := sync.OnceValues(func() (*guarded, error) { return &guarded{n: 4}, &failure{3} })
	g, err := f()
	h, _ := f()
	return b2i(g == h)*100 + g.n*10 + err.(*failure).code
}
var config = sync.OnceValue(func() int { hits++; return hits })
func onceValueAtStart() int { return config()*10 + config() }
func lengths() int {
	c := make(chan int, 3)
	var none chan int
	n := len(c)
	c <- 1; c <- 2
	n = n*10 + len(c)
	<-c
	n = n*10 + len(c)
	close(c)
	return (n*10+len(c))*10 + len(none) + len(make(chan bool))
}
func least(ns ...int) int { m := ns[0]; for _, n := range ns { m = min(m, n) }; return m }
func extremes() int {
	a, b, c := 3, -7, uint8(200)
	return max(a, b)*1000 + min(a, b, 2)*100 + int(max(c, 9)) + max(b, a, 5, a+1) + least(4, 2, 8) + min(a)
}
func longExtremes() int {
	d := 1500 * time.Millisecond
	big := int64(1) << 40
	return int(max(d, time.Second)/time.Millisecond) + int(min(d, time.Second)/time.Second) + int(max(big, 3)>>38) + int(min(big, 3))
}
`

func TestLocksSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, lockPrograms, []string{"tryMutex", "tryRWMutex", "tryDeferred", "lockers", "readLockers",
		"tryThroughInterface", "waiter", "startedLock", "onceValue", "onceValues", "onceValueAtStart",
		"lengths", "extremes", "longExtremes"})
}

func TestOnceValuePanicsSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, `
func value(f func() int) (n int) { defer func() { if recover() != nil { n = 7 } }(); return f() }
func onceValuePanics() int {
	calls := 0
	f := sync.OnceValue(func() int { calls++; panic("no value") })
	return value(f)*100 + value(f)*10 + calls
}
`, []string{"onceValuePanics"})
}

func TestLockRules(t *testing.T) {
	t.Parallel()
	const header = `package p

import "sync"

var mu sync.Mutex
var rw sync.RWMutex
var wg sync.WaitGroup
var x int
`
	tests := []struct {
		name, body string
		want       Kind   // empty for no violation
		text       string // in the report
	}{
		{"one gets it", `func try() { if mu.TryLock() { x++; mu.Unlock() } }
//tla:model
func model() { go try(); go try(); try() }`, "", ""},
		{"it may fail", `//tla:model
func model() { go func() { mu.Lock(); mu.Unlock() }(); if !mu.TryLock() { panic("busy") }; mu.Unlock() }`, Panic, "try to lock mu"},
		{"it may work", `//tla:model
func model() { go func() { mu.Lock(); mu.Unlock() }(); if mu.TryLock() { panic("free") } }`, Panic, "free"},
		{"used without the lock", `func try() { mu.TryLock(); x++ }
//tla:model
func model() { go try(); try() }`, DataRace, "x"},
		{"unlock after a failure", `//tla:model
func model() { mu.Lock(); mu.TryLock(); mu.Unlock(); mu.Unlock() }`, BadUnlock, "unlock mu"},
		{"readers try together", `func try() { if !rw.TryRLock() { panic("busy") }; rw.RUnlock() }
//tla:model
func model() { go try(); try() }`, "", ""},
		{"no reader while a writer waits", `//tla:model
func model() { rw.RLock(); go func() { rw.Lock() }(); if !rw.TryRLock() { panic("writer first") } }`, Panic, "try to read-lock rw"},
		{"no writer while there is a reader", `func write() { if rw.TryLock() { x++; rw.Unlock() } }
//tla:model
func model() { go write(); rw.RLock(); _ = x; rw.RUnlock() }`, "", ""},
		{"trying nil", `//tla:model
func model() { var p *sync.Mutex; p.TryLock() }`, Panic, "nil pointer"},
		{"mutex as a Locker", `func add(l sync.Locker) { l.Lock(); x++; l.Unlock() }
//tla:model
func model() { go add(&mu); go add(&mu) }`, "", ""},
		{"different Lockers", `func add(l sync.Locker) { l.Lock(); x++; l.Unlock() }
//tla:model
func model() { go add(&mu); go add(&rw) }`, DataRace, "write x"},
		{"write with an RLocker", `func add(l sync.Locker) { l.Lock(); x++; l.Unlock() }
//tla:model
func model() { go add(rw.RLocker()); go add(rw.RLocker()) }`, DataRace, "write x"},
		{"locked twice as a Locker", `var l sync.Locker = &mu
//tla:model
func model() { l.Lock(); l.Lock() }`, Deadlock, "lock a sync.Mutex"},
		{"RLocker waits", `var l = rw.RLocker()
//tla:model
func model() { rw.Lock(); l.Lock() }`, Deadlock, "read-lock a sync.RWMutex"},
		{"Locker waits for readers", `//tla:model
func model() { var l sync.Locker = &rw; rw.RLock(); l.Lock() }`, Deadlock, "lock a sync.RWMutex (waiting for readers)"},
		{"unlock of an unlocked Locker", `//tla:model
func model() { var l sync.Locker = &mu; l.Unlock() }`, BadUnlock, "unlock a sync.Mutex"},
		{"one value", `var get = sync.OnceValue(func() *int { x++; return &x })
//tla:model
func model() { p := make(chan *int, 1); go func() { p <- get() }(); q := get(); if <-p != q || *q != 1 { panic("twice") } }`, "", ""},
		{"value too late", `var get = sync.OnceValue(func() int { mu.Lock(); return 1 })
//tla:model
func model() { mu.Lock(); go get(); get() }`, Deadlock, "call a sync.Once"},
		{"length changes", `//tla:model
func model() { c := make(chan int, 1); go func() { c <- 1 }(); if len(c) == 1 { panic("full") } }`, Panic, "read len(c)"},
		{"check then receive", `var c = make(chan int, 1)
func take() { if len(c) > 0 { <-c }; wg.Done() }
//tla:model
func model() { c <- 1; wg.Add(2); go take(); go take(); wg.Wait() }`, Deadlock, "receive from c"},
		{"length in an invariant", `var c = make(chan int, 2)
//tla:model
func model() { go func() { c <- 1 }(); c <- 2 }
//tla:invariant
func notFull() bool { return len(c) < 2 }`, Invariant, "send"},
		{"extremes in an invariant", `//tla:model
func model() { x = 1; x = 5 }
//tla:invariant
func small() bool { return max(x, 2) == 2 && min(x, 0) == 0 }`, Invariant, "write x"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			expect(t, checkOne(t, writePackage(t, header+tt.body+"\n")), tt.want, tt.text)
		})
	}
}
