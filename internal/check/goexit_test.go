package check

import (
	"errors"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// These functions run both as Go code and as models.
const goexitPrograms = `
func run(f func()) { done := make(chan bool); go func() { defer close(done); f() }(); <-done }
func exit() { runtime.Goexit() }

func runsDefers() (n int) {
	add := func(d int) { n = n*10 + d }
	run(func() {
		defer add(1)
		func() { defer add(2); exit(); add(9) }()
		add(9)
	})
	return n
}
func notRecovered() (n int) {
	run(func() {
		defer func() { n = n*10 + 1 }()
		func() { defer func() { if recover() == nil { n = 2 } }(); runtime.Goexit() }()
		n = 9
	})
	return n
}
func panicWhileExiting() (n int) {
	run(func() {
		defer func() { n = n*10 + 1 }()
		func() {
			defer func() { n = n*10 + 2 }()
			defer func() { if recover() == "a" { n = n*10 + 3 } }()
			defer panic("a")
			runtime.Goexit()
		}()
		n = n*10 + 9
	})
	return n
}
func panicPastExit() (n int) {
	run(func() {
		defer func() { if recover() == nil { n = n*10 + 1 } }()
		func() {
			defer func() { if recover() == "a" { n = n*10 + 2 } }()
			func() { defer func() { panic("a") }(); runtime.Goexit() }()
			n = n*10 + 9
		}()
		n = n*10 + 9
	})
	return n
}
func exitWhilePanicking() (n int) {
	run(func() {
		defer func() { if recover() == nil { n = n*10 + 1 } }()
		func() { defer exit(); panic("a") }()
		n = 9
	})
	return n
}
func exitAfterRecover() (n int) {
	run(func() {
		defer func() { n = n*10 + 1 }()
		defer func() { recover(); runtime.Goexit() }()
		panic("a")
	})
	return n
}
func exitStopsPanic() (n int) {
	run(func() { defer func() { n++ }(); defer runtime.Goexit(); panic("a") })
	return n
}
func exitStopsPanicLater() (n int) {
	run(func() { defer func() { n++ }(); defer func() { func() { defer exit() }() }(); panic("a") })
	return n
}
type exiter interface{ leave() }
type leaver struct{}
func (leaver) leave() { exit() }
func exitInMethod() (n int) {
	var e exiter = leaver{}
	run(func() { defer func() { n++ }(); defer func(int) { e.leave() }(1); panic("a") })
	return n
}
func exitInValue() (n int) {
	f := func(string) { exit() }
	run(func() { defer func() { n++ }(); defer func(int) { f("") }(1); panic("a") })
	return n
}
func deferredExit() (n int) {
	run(func() { defer func() { n++ }(); defer runtime.Goexit(); n = 4 })
	f := runtime.Goexit
	run(func() { defer func() { n++ }(); f() })
	go runtime.Goexit()
	return n
}
func inWaitGroup() (n int) {
	var wg sync.WaitGroup
	for range 2 { wg.Go(exit) }
	wg.Go(runtime.Goexit)
	wg.Wait()
	return 5
}
func inOnce() (n int) {
	var once sync.Once
	run(func() { once.Do(func() { n = 1; runtime.Goexit() }); n = 9 })
	once.Do(func() { n = 9 })
	return n
}
func yields() (n int) { for range 3 { runtime.Gosched(); n++ }; return n }
func stacks() (n int) {
	var pcs [8]uintptr
	if k := runtime.Callers(1, pcs[:]); k > 0 && k <= 8 && pcs[0] != 0 { n = 1 }
	if runtime.Callers(0, nil) == 0 { n += 2 }
	if len(debug.Stack()) > 0 { n += 4 }
	return n
}

type color int
type label string
type named struct{ n int }
func (c *named) String() string { return "named " + string(label("x")) }
type broken struct{}
func (broken) Error() string { return "broken" }
func (broken) String() string { return "not this" }
func show(v any) string { return fmt.Sprintf("<%v>", v) }
func wrap[T any](v T, e any) string { return fmt.Errorf("%v", e).Error() }
func texts() (n int) {
	var none error
	var s fmt.Stringer = &named{1}
	for _, ok := range []bool{
		show(5) == "<5>", show(uint8(200)) == "<200>", show(color(-3)) == "<-3>",
		show("a") == "<a>", show(label("b")) == "<b>", show(true) == "<true>", show(false) == "<false>",
		show(nil) == "<<nil>>", show(none) == "<<nil>>",
		show(broken{}) == "<broken>", show(&named{}) == "<named x>", show(errors.New("e")) == "<e>",
		fmt.Sprintf("%s|%v", s, s) == "named x|named x",
		fmt.Sprintf("%s", any("c")) == "c", fmt.Sprintf("%s", any(broken{})) == "broken", fmt.Sprintf("%s", any(nil)) == "%!s(<nil>)",
		wrap(1, "d") == "d", wrap("a", 7) == "7",
	} { n *= 2; if ok { n++ } }
	return n
}
func indexByte() int { b := []byte{4, 7, 4}; return bytes.IndexByte(b, 7)*100 + bytes.IndexByte(b, 4)*10 + bytes.IndexByte(b, 5) }
`

func TestGoexitSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, goexitPrograms, []string{"runsDefers", "notRecovered", "panicWhileExiting", "panicPastExit",
		"exitWhilePanicking", "exitAfterRecover", "exitStopsPanic", "exitStopsPanicLater", "exitInMethod", "exitInValue", "deferredExit", "inWaitGroup", "inOnce", "yields", "stacks", "texts", "indexByte"})
}

func TestGoexitRules(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"the model itself", `//tla:model
func model() { go func() { x = 1 }(); runtime.Goexit() }`, "", ""},
		{"skips the rest", `//tla:model
func model() { wg.Add(1); go func() { if x == 0 { runtime.Goexit() }; wg.Done() }(); wg.Wait() }`, Deadlock, "wg"},
		{"lock kept", `func f() { mu.Lock(); if x == 0 { runtime.Goexit() }; mu.Unlock() }
//tla:model
func model() { wg.Go(f); wg.Wait(); mu.Lock() }`, Deadlock, "mu"},
		{"shown among the steps", `func f() { defer func() { x++ }(); mu.Lock(); if x == 0 { runtime.Goexit() }; mu.Unlock() }
//tla:model
func model() { wg.Go(f); wg.Wait(); mu.Lock() }`, Deadlock, "runtime.Goexit"},
		{"panic in a deferred call", `//tla:model
func model() { defer func() { panic("late") }(); runtime.Goexit() }`, Panic, "late"},
		{"panic that is not stopped", `func f() { defer func() { if x > 0 { runtime.Goexit() } }(); panic("boom") }
//tla:model
func model() { f() }`, Panic, "boom"},
		{"go panic", `//tla:model
func model() { defer func() { recover() }(); go panic("alone"); mu.Lock() }`, Panic, "alone"},
		{"spinning", `var ready atomic.Bool
//tla:model
func model() { go func() { ready.Store(true) }(); for !ready.Load() { runtime.Gosched() }; panic("got here") }`, Panic, "got here"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport (\"runtime\"; \"sync\"; \"sync/atomic\")\n\nvar _ atomic.Bool\nvar _ = runtime.Goexit\nvar mu sync.Mutex\nvar wg sync.WaitGroup\nvar x int\n\n" + tt.body + "\n"
			expect(t, checkOne(t, writePackage(t, src)), tt.want, tt.text)
		})
	}
}

// What a value looks like is only known for simple types and those that have a
// method for it.
func TestFormatUnknown(t *testing.T) {
	t.Parallel()
	for name, call := range map[string]string{"struct": `Sprintf("%v", any(struct{ n int }{1}))`, "pointer": `Sprintf("%v", any(new(int)))`,
		"slice": `Sprintf("%v", any([]int{1}))`, "number as a string": `Sprintf("%s", any(1))`, "boolean as a string": `Sprintf("%s", any(true))`} {
		t.Run(name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport \"fmt\"\n\nvar s string\n\n//tla:model\nfunc model() { s = fmt.Sprintf(\"%v %s\", any(1), any(\"a\")); s = fmt." + call + " }\n"
			if _, err := Check(t.Context(), writePackage(t, src), Options{Jar: tlcJar(t)}); !errors.Is(err, ErrFormat) {
				t.Fatalf("err = %v, want ErrFormat", err)
			}
		})
	}
}
