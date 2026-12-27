package check

import (
	"errors"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/translate"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// Initialization code that changes a variable of the model must be modelled or
// rejected. Skipping it would check a program that starts in the wrong state.
func TestInitialization(t *testing.T) {
	t.Parallel()
	const (
		modelled = "modelled" // x starts as 5
		rejected = "rejected"
		skipped  = "skipped" // irrelevant, so x starts as 0
	)
	tests := []struct{ name, want, decls string }{
		{"through another variable", modelled, "var alias = &x\nfunc init() { *alias = 5 }"},
		{"through a struct", modelled, "type ref struct{ p *int }\nvar r = &ref{&x}\nfunc init() { *r.p = 5 }"},
		{"through a call", modelled, "var ok = set(&x)\nfunc set(p *int) bool { *p = 5; return true }"},
		{"in a condition", modelled, "var on = true\nvar ok = on && set()\nfunc set() bool { x = 5; return true }"},
		{"by an interface method", modelled, "type setter interface{ set() }\ntype impl struct{}\nfunc (impl) set() { x = 5 }\nvar s setter = impl{}\nfunc init() { s.set() }"},
		{"in a loop", modelled, "func init() { for i := range 3 { x += i }; x += 2 }"},
		{"through a channel", modelled, "var c = make(chan int, 1)\nfunc init() { defer func() { x = <-c }(); c <- 5 }"},
		{"by a goroutine", modelled, "func init() { c := make(chan int); go func() { x = 5; close(c) }(); <-c }"},
		{"through a context", modelled, "var ctx, cancel = context.WithCancel(context.Background())\nfunc init() { cancel(); if ctx.Err() == context.Canceled { x = 5 } }"},
		{"by a function variable", modelled, "var hook = func() { x = 5 }\nfunc init() { hook() }"},
		{"by a function in a map", modelled, "var hooks = map[string]func(){\"a\": set}\nfunc set() { x = 5 }\nfunc init() { hooks[\"a\"]() }"},
		{"by a callback", rejected, "var _ = strings.Map(func(r rune) rune { x = 5; return r }, \"a\")"},
		{"by a method called elsewhere", rejected, "type str struct{}\nfunc (str) String() string { x = 5; return \"\" }\nvar text = fmt.Sprint(str{})"},
		{"through a slice", modelled, "var ps = []*int{&x}\nfunc init() { *ps[0] = 5 }"},
		{"by a Once", modelled, "var once sync.Once\nfunc init() { once.Do(func() { x = 5 }) }"},
		{"by a Once next to other code", modelled, "var up = strings.ToUpper(\"a\")\nvar once sync.Once\nfunc set() { x = 5 }\nfunc init() { once.Do(set) }"},
		{"by a Once with a variable function", modelled, "var once sync.Once\nvar f = func() { x = 5 }\nfunc init() { once.Do(f) }"},
		{"by a OnceFunc", modelled, "var set = sync.OnceFunc(func() { x = 5 })\nfunc init() { set() }"},
		{"by a OnceValue", modelled, "var get = sync.OnceValue(func() int { x = 5; return 1 })\nfunc init() { get() }"},
		{"unused OnceValue", skipped, "var lower = sync.OnceValue(func() string { return strings.ToLower(\"A\") })\nvar set = sync.OnceValue(func() int { x = 5; return 1 })"},
		{"under a Locker", modelled, "var mu sync.Mutex\nvar l sync.Locker = &mu\nfunc init() { l.Lock(); x = 5; l.Unlock() }"},
		{"under a lock next to other code", modelled, "var a, b sync.Mutex\nvar up string\nfunc init() { a.Lock(); up = strings.ToUpper(\"a\"); a.Unlock() }\nfunc init() { b.Lock(); x = 5; b.Unlock() }"},
		{"by an atomic", modelled, "var n atomic.Int32\nfunc init() { n.Store(5); x = int(n.Load()) }"},
		{"by a callback from a Once", rejected, "var once sync.Once\nfunc init() { once.Do(func() { strings.Map(func(r rune) rune { x = 5; return r }, \"a\") }) }"},
		{"through a map", modelled, "var ps = map[string]*int{\"a\": &x}\nfunc init() { for _, p := range ps { *p = 5 } }"},
		{"by other code", rejected, "func init() { fmt.Sscan(\"5\", &x) }"},
		{"messages", skipped, "type config struct{ name string; n int }\nvar cfg = &config{name: \"a\", n: 3}\nvar err = errors.New(\"e\")\nvar names = []string{\"a\", \"b\"}\nvar msg = fmt.Sprintf(\"%d\", cfg.n)"},
		{"interface check", skipped, "type str struct{}\nfunc (str) String() string { x++; return \"\" }\nvar _ fmt.Stringer = str{}\nvar _ fmt.Stringer = (*str)(nil)"},
		{"table of functions", skipped, "var hooks = map[string]func(){\"a\": bump}\nfunc bump() { x++ }"},
		{"loop over a map", skipped, "var sum int\nvar sizes = map[string]int{\"a\": 1, \"b\": 2}\nfunc init() { for _, n := range sizes { sum += n } }"},
		{"unused OnceFunc", skipped, "var up = strings.ToUpper(\"a\")\nvar set = sync.OnceFunc(func() { x = 5 })\nvar other = sync.OnceFunc(func() { up = strings.ToLower(up) })"},
		{"function that never runs", skipped, "type str struct{}\nfunc (str) String() string { x++; return up }\nvar up = strings.ToUpper(\"a\")\nvar s fmt.Stringer = str{}"},
		{"by a function from a function", modelled, "func pick() func() { return set }\nfunc set() { x = 5 }\nvar hook = pick()\nfunc init() { hook() }"},
		{"by a function given to another", modelled, "func run(f func()) { f() }\nfunc init() { run(func() { run(func() { x = 5 }) }) }"},
		{"loop over other data", skipped, "var sum int\nfunc init() { for i := range 3 { sum += i } }"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			start := "5"
			if tt.want == skipped {
				start = "0"
			}
			src := "package p\n\nimport (\"context\"; \"errors\"; \"fmt\"; \"strings\"; \"sync\"; \"sync/atomic\")\n\nvar _ sync.Mutex\nvar _ atomic.Bool\nvar _, _, _, _ = errors.New, fmt.Sprint, strings.Map, context.TODO\n\nvar x int\nvar done bool\n" + tt.decls + `

//tla:model
func model() { done = x == ` + start + ` }

//tla:invariant
func notDone() bool { return !done }
`
			results, err := Check(t.Context(), writePackage(t, src), Options{Jar: tlcJar(t)})
			if tt.want == rejected {
				var unsupported *translate.UnsupportedError
				if !errors.As(err, &unsupported) {
					t.Fatalf("results = %+v, err = %v, want an UnsupportedError", results, err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if v := results[0].Violation; v == nil || v.Rule != "notDone" {
				t.Fatalf("x does not start as %s", start)
			}
		})
	}
}
