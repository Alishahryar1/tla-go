package check

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// These functions run both as Go code and as models.
const recoverPrograms = `
type failure struct{ code int }
func (f *failure) Error() string { return "failed" }
func (f *failure) handle(n *int) { if r := recover(); r != nil { *n += f.code } }
type handler interface{ handle(n *int) }
type outer struct{ *failure }

func fail(v any) { panic(v) }
func try(f func()) (r any) { defer func() { r = recover() }(); f(); return "none" }
func text(f func()) string {
	switch r := try(f).(type) {
	case string: return r
	case error: return r.Error()
	}
	return "?"
}

func values() (n int) {
	if try(func() {}) == "none" { n = 1 }
	if try(func() { panic("a") }) == "a" { n += 2 }
	if try(func() { panic(7) }) == 7 { n += 4 }
	f := &failure{5}
	if try(func() { panic(f) }) == f { n += 8 }
	if e, ok := try(func() { fail(f) }).(error); ok && e.Error() == "failed" { n += 16 }
	if e, ok := try(func() { panic(nil) }).(runtime.Error); ok && e != nil { n += 32 }
	return n
}
func results() int {
	named := func() (a, b int) { defer func() { recover(); b = a * 2 }(); a = 4; panic("x") }
	unnamed := func() (int, int) { defer func() { recover() }(); a := 4; fail("x"); return a, a }
	returned := func() (a int) { defer func() { recover() }(); defer func() { panic("late") }(); return 9 }
	a, b := named()
	c, d := unnamed()
	return a*1000 + b*100 + c*10 + d + returned()*10000
}
func neverReturns() int {
	n := 0
	f := func() (a int) { defer func() { recover() }(); a = 4; for { n++; if n > 2 { fail("x") } } }
	return f()*10 + n
}
func order() (n int) {
	add := func(d int) { n = n*10 + d }
	func() {
		defer add(1)
		defer func() { defer add(2); if recover() != nil { add(3) } }()
		defer add(4)
		func() { defer add(5); defer func() { add(6) }(); fail("x") }()
		add(9)
	}()
	add(7)
	return n
}
func direct() (n int) {
	nested := func() any { return recover() }
	func() {
		defer func() { if recover() != nil { n += 1 } }()
		defer func() { if nested() == nil { n += 10 } }()
		defer func() { func() { if recover() == nil { n += 100 } }() }()
		panic("x")
	}()
	func() {
		defer func() { if recover() != nil { n += 1000 } }()
		defer recover()
		panic("x")
	}()
	if recover() == nil { n += 10000 }
	func() { defer recover(); n += 1000000 }()
	defer func() { if recover() == nil { n += 100000 } }()
	return n
}
func onlyOnce() (n int) {
	func() {
		defer func() { if recover() == nil { n += 1 } }()
		defer func() { if recover() != nil { n += 10 }; if recover() == nil { n += 100 } }()
		panic("x")
	}()
	return n
}
func again() (n int) {
	r := try(func() {
		defer func() { r := recover(); if r == "first" { n++ }; panic("second") }()
		panic("first")
	})
	if r == "second" { n += 10 }
	r = try(func() {
		defer func() { panic("third") }()
		panic("first")
	})
	if r == "third" { n += 100 }
	r = try(func() {
		defer func() { if try(func() { panic("inner") }) == "inner" { n += 1000 } }()
		panic("first")
	})
	if r == "first" { n += 10000 }
	return n
}
func after() (n int) {
	func() {
		defer func() { if r := recover(); r == "new" { n += 1 } }()
		defer func() { panic("new") }()
		defer func() { recover() }()
		panic("old")
	}()
	return n
}
func methods() (n int) {
	f := &failure{3}
	func() { defer f.handle(&n); panic("x") }()
	var h handler = f
	func() { defer h.handle(&n); panic("x") }()
	h = outer{f}
	func() { defer h.handle(&n); panic("x") }()
	func() { defer outer{f}.handle(&n); panic("x") }()
	g := f.handle
	func() { defer g(&n); panic("x") }()
	k := (*failure).handle
	func() { defer k(f, &n); panic("x") }()
	return n
}
type counting struct{ add *int }
func (c counting) handle(n *int) { *c.add += 1; hits += *c.add; if r, ok := recover().(int); ok { *n += r * hits } }
type wrapper struct{ handler }
func wrapped() (n int) {
	add := 0
	var h handler = &wrapper{counting{&add}}
	func() { defer h.handle(&n); panic(10) }()
	func() { defer wrapper{h}.handle(&n); panic(100) }()
	g := h.handle
	func() { defer g(&n); panic(1000) }()
	func() { defer handler.handle(h, &n); panic(10000) }()
	return n
}
func orElse[T any](f func() T, other T) (v T) { defer func() { if recover() != nil { v = other } }(); return f() }
func generic() int {
	var none []int
	a := orElse(func() int { return none[hits] }, 5)
	if orElse(func() string { return "a" }, "b") == "a" { a += 10 }
	return a
}
func deep(n int) int {
	defer func() { if n == 2 { recover() } }()
	if n == 5 { panic("deep") }
	return deep(n+1) + 1
}
func depths() int { return deep(0) }
func inLoop() (n int) {
	for i := range 4 {
		func() {
			defer func() { if r, ok := recover().(int); ok { n = n*10 + r } }()
			for k := range i { defer func() { n += k }() }
			if i%2 == 1 { panic(i) }
			n++
		}()
	}
	return n
}
func locals() (n int) {
	x, list := 1, []int{1, 2}
	func() {
		defer func() { recover(); n = x*100 + len(list)*10 + list[0] }()
		x = 5
		list = append(list, 3)
		list[0] = 8
		x = list[x]
	}()
	return n
}
func texts() (n int) {
	var p *failure
	var m map[string]int
	var c chan int
	var e error
	var a any = "s"
	zero, seven := 0, 7
	list := []int{1}
	for i, ok := range []bool{
		text(func() { p.code = 1 }) == "runtime error: invalid memory address or nil pointer dereference",
		text(func() { _ = e.Error() }) == "runtime error: invalid memory address or nil pointer dereference",
		text(func() { m["a"] = 1 }) == "assignment to entry in nil map",
		text(func() { close(c) }) == "close of nil channel",
		text(func() { c := make(chan int); close(c); close(c) }) == "close of closed channel",
		text(func() { c := make(chan int); close(c); c <- 1 }) == "send on closed channel",
		text(func() { zero = 1 / zero }) == "runtime error: integer divide by zero",
		text(func() { list = make([]int, zero-1) }) == "runtime error: makeslice: len out of range",
		text(func() { c = make(chan int, zero-1) }) == "makechan: size out of range",
		text(func() { var wg sync.WaitGroup; wg.Done() }) == "sync: negative WaitGroup counter",
		text(func() { var v atomic.Value; v.Store(nil) }) == "sync/atomic: store of nil value into Value",
	} { n *= 2; if ok { n++ }; if i > 10 { n = 0 } }
	for _, f := range []func(){
		func() { zero = list[seven] },
		func() { list = list[seven:] },
		func() { zero = a.(int) },
		func() { a = map[any]int{list: 1} },
		func() { if a = list; a == a { zero = 1 } },
		func() { p.code = 1 },
	} { n *= 2; if _, ok := try(f).(runtime.Error); ok { n++ } }
	if _, ok := try(func() { panic("a") }).(runtime.Error); !ok { n += 1000000 }
	return n
}
func onces() (n int) {
	var once sync.Once
	if try(func() { once.Do(func() { panic("x") }) }) == "x" { n = 1 }
	once.Do(func() { n += 1000 })
	f := sync.OnceFunc(func() { n += 10; panic("y") })
	for range 3 { if try(f) == "y" { n += 100 } }
	g := sync.OnceFunc(func() { n += 2000 })
	g()
	g()
	return n
}
func locks() (n int) {
	var mu sync.Mutex
	var rw sync.RWMutex
	for range 2 {
		try(func() { mu.Lock(); defer mu.Unlock(); rw.RLock(); defer rw.RUnlock(); panic("x") })
		n++
	}
	mu.Lock()
	rw.Lock()
	return n
}
func channels() (n int) {
	c, done := make(chan any), make(chan bool, 1)
	go func() {
		defer close(done)
		defer func() { c <- recover() }()
		panic("sent")
	}()
	if <-c == "sent" { n = 1 }
	<-done
	go func() { c <- "back" }()
	if try(func() { panic(<-c) }) == "back" { n += 10 }
	go func() { c <- 3 }()
	if try(func() { select { case v := <-c: panic(v) } }) == 3 { n += 100 }
	return n
}
`

func TestRecoverSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, recoverPrograms, []string{"values", "results", "neverReturns", "order", "direct", "onlyOnce", "again", "after", "methods", "wrapped", "generic",
		"depths", "inLoop", "locals", "texts", "onces", "locks", "channels"})
}

func TestRecoverRules(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"recovered", `//tla:model
func model() { defer func() { recover() }(); panic("a") }`, "", ""},
		{"not recovered", `//tla:model
func model() { defer func() { x = 1 }(); panic("boom") }`, Panic, "boom"},
		{"recovered by the caller", `func f() { var p *int; *p = 1 }
//tla:model
func model() { defer func() { recover() }(); f() }`, "", ""},
		{"in another goroutine", `//tla:model
func model() { defer func() { recover() }(); wg.Go(func() { panic("other") }); wg.Wait() }`, Panic, "other"},
		{"only some panics", `func f(v any) { defer func() { if r := recover(); r != "expected" { panic(r) } }(); panic(v) }
//tla:model
func model() { f("expected"); f("surprise") }`, Panic, "surprise"},
		{"an error again", `func f() { defer func() { if r := recover(); r != nil { panic(r) } }(); panic(errors.New("broken")) }
//tla:model
func model() { f() }`, Panic, "broken"},
		{"an index again", `func f(list []int) { defer func() { if r := recover(); r != nil { panic(r) } }(); x = list[x] }
//tla:model
func model() { f(nil) }`, Panic, "index out of range"},
		{"recover that is not reached", `//tla:model
func model() { defer func() { if x > 0 { recover() } }(); panic("missed") }`, Panic, "missed"},
		{"recover in a helper", `func handle() { recover() }
//tla:model
func model() { defer func() { handle() }(); panic("missed") }`, Panic, "missed"},
		{"panic while recovering", `//tla:model
func model() { defer func() { recover(); panic("again") }(); panic("first") }`, Panic, "again"},
		{"lock kept after a panic", `func f() { defer func() { recover() }(); mu.Lock(); if x == 0 { panic("a") }; mu.Unlock() }
//tla:model
func model() { f(); f() }`, Deadlock, "mu"},
		{"lock released by defer", `func f() { defer func() { recover() }(); mu.Lock(); defer mu.Unlock(); if x == 0 { panic("a") } }
//tla:model
func model() { f(); f() }`, "", ""},
		{"wait group not told", `func f() { defer func() { recover() }(); if x == 0 { panic("a") }; wg.Done() }
//tla:model
func model() { wg.Add(1); go f(); wg.Wait() }`, Deadlock, "wg"},
		{"half an update", `var y int
func f() { defer func() { recover() }(); mu.Lock(); defer mu.Unlock(); x++; if x == 2 { panic("a") }; y++ }
//tla:model
func model() { for range 2 { wg.Go(f) }; wg.Wait() }
//tla:invariant
func same() bool { return x-y <= 0 || x == y+1 && x < 2 }`, Invariant, "x"},
		{"race while unwinding", `//tla:model
func model() { go func() { defer func() { recover() }(); defer func() { x = 2 }(); panic("a") }(); x = 1 }`, DataRace, "x"},
		{"send on a channel closed too early", `var c = make(chan int, 1)
var lost bool
func send() { defer func() { if recover() != nil { lost = true } }(); c <- 1 }
//tla:model
func model() { wg.Go(send); close(c); wg.Wait(); if lost { panic("lost a value") } }`, Panic, "lost a value"},
		{"unlock of an unlocked mutex cannot be recovered", `//tla:model
func model() { defer func() { recover() }(); mu.Unlock() }`, BadUnlock, "mu"},
		{"once that panicked", `var once sync.Once
func f() { defer func() { recover() }(); once.Do(func() { panic("a") }); x = 1 }
//tla:model
func model() { wg.Go(f); wg.Go(func() { mu.Lock(); mu.Unlock() }); f(); wg.Wait() }`, "", ""},
		{"recover without a deferred call", `//tla:model
func model() { if recover() == nil { x = 1 }; defer recover(); panic("missed") }`, Panic, "missed"},
		{"panic in init", `func init() { defer func() { recover() }(); panic("a") }
//tla:model
func model() { x = 1 }`, "", ""},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport (\"errors\"; \"sync\")\n\nvar _ = errors.New\nvar mu sync.Mutex\nvar wg sync.WaitGroup\nvar x int\n\n" + tt.body + "\n"
			expect(t, checkOne(t, writePackage(t, src)), tt.want, tt.text)
		})
	}
}

// A panic that nothing can recover is reported where it happens, before the
// deferred calls run.
// Variables that never change are constants to the translator, but the Go
// compiler does not check them.
func TestPanicsWithKnownValues(t *testing.T) {
	t.Parallel()
	for name, tt := range map[string]struct{ body, want string }{
		"division":       {"z := 0; x = 7 / z", "integer divide by zero"},
		"remainder":      {"var z int; x = x % z", "integer divide by zero"},
		"duration":       {"var d time.Duration; x = int(time.Second / d)", "integer divide by zero"},
		"index":          {"i := 3; var a [3]int; a[i] = 1; x = a[0]", "index out of range"},
		"negative index": {"i := -1; var a [3]int; x = a[i]", "index out of range"},
		"index of value": {"i := 3; x = three()[i]", "index out of range"},
		"channel size":   {"n := -1; c := make(chan int, n); close(c)", "makechan: size out of range"},
	} {
		t.Run(name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport \"time\"\n\nvar _ time.Duration\nvar x int\n\nfunc three() [3]int { return [3]int{} }\n\n//tla:model\nfunc model() { " + tt.body + " }\n"
			expect(t, checkOne(t, writePackage(t, src)), Panic, tt.want)
		})
	}
}

func TestPanicWithoutRecover(t *testing.T) {
	shard.Parallel(t)
	src := `package p

var x int

func safe() { defer func() { recover() }(); panic("fine") }

//tla:model
func model() {
	safe()
	defer func() { x = 7 }()
	panic("boom")
}
`
	r := checkOne(t, writePackage(t, src))
	if r.Violation == nil || r.Violation.Kind != Panic {
		t.Fatalf("got %+v, want a panic", r.Violation)
	}
	if last := r.Violation.Pending; len(last) != 1 || last[0].Pos.Line != 11 || last[0].Action != "panic: boom" {
		t.Errorf("pending = %+v, want the panic on line 11", last)
	}
}

func TestRecoverInInvariant(t *testing.T) {
	shard.Parallel(t)
	src := "package p\n\nvar x int\n\n//tla:model\nfunc model() { x = 1 }\n\n//tla:invariant\nfunc inv() bool { return recover() == nil }\n"
	if _, err := Check(t.Context(), writePackage(t, src), Options{Jar: tlcJar(t)}); err != nil && errors.Is(err, ErrPanic) {
		t.Fatal(err)
	}
}

// A report shows a panic that is recovered among the steps, once.
func TestShowsRecoveredPanic(t *testing.T) {
	shard.Parallel(t)
	src := `package p

import "errors"

var x int

func inner() {
	defer func() { x++ }()
	panic(errors.New("broken"))
}

func outer() {
	defer func() { x += len([]int{1}) }()
	defer func() { recover() }()
	inner()
}

//tla:model
func model() { outer(); var m map[int]int; m[x] = 1 }
`
	v := checkOne(t, writePackage(t, src)).Violation
	if v == nil || v.Kind != Panic {
		t.Fatalf("got %+v, want a panic", v)
	}
	var panics []string
	for _, s := range v.Steps {
		if strings.HasPrefix(s.Action, "panic") {
			panics = append(panics, fmt.Sprintf("%d %s", s.Pos.Line, s.Action))
		}
	}
	if len(panics) != 1 || !strings.HasPrefix(panics[0], "9 panic: ") || !strings.Contains(panics[0], "broken") {
		t.Errorf("panics among the steps: %q, want one on line 9", panics)
	}
	if last := v.Pending; len(last) != 1 || last[0].Action != "assignment to entry in nil map" {
		t.Errorf("pending = %+v, want the assignment", last)
	}
}
