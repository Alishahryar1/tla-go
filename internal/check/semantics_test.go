package check

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// writePackage writes src as a package in a module of its own.
func writePackage(t *testing.T, src string) string {
	t.Helper()
	return writeModule(t, src, nil)
}

// writeModule writes the package p and others, given by their directory in p.
func writeModule(t *testing.T, src string, others map[string]string) string {
	t.Helper()
	files := map[string]string{"go.mod": "module p\n\ngo 1.26\n", "p.go": src}
	for name, text := range others {
		files[name+"/"+path.Base(name)+".go"] = text
	}
	dir := t.TempDir()
	for name, text := range files {
		file := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// programs are functions whose results must be the same in Go and in the model.
const programs = `
type Celsius int

func (c Celsius) Double() Celsius { return c * 2 }

func loops() int {
	s := 0
	for i := 0; i < 5; i++ {
		if i == 3 { continue }
		for j := range 4 {
			if j > i { break }
			s += i*10 + j
		}
	}
	return s
}
func swap() int { // phis that depend on each other
	a, b := 0, 1
	for range 10 { a, b = b, a+b }
	return a*1000 + b
}
func fib(n int) int { if n < 2 { return n }; return fib(n-1) + fib(n-2) }
func recursion() int { return fib(9) }
func isEven(n int) bool { if n == 0 { return true }; return isOdd(n - 1) }
func isOdd(n int) bool { if n == 0 { return false }; return isEven(n - 1) }
func mutual() int { if isEven(21) { return 1 }; return 2 }
func divmod(a, b int) (q, r int) { for a >= b { a -= b; q++ }; return q, a }
func results() int { q, r := divmod(47, 5); return q*100 + r }
func wrap8() int { x := int8(120); for range 10 { x++ }; return int(x) }
func wrapU8() int { x := uint8(3); for range 5 { x-- }; return int(x) }
func wrap16() int { x := int16(-32768); x--; y := uint16(65535); y += 2; return int(x) + int(y) }
func negMin() int { x := int8(-128); x = -x; return int(x) }
func mul8() int { x, y := int8(100), int8(3); return int(x * y) }
func convert() int { x := 1000; return int(int8(x))*1000 + int(uint8(-x)) }
func shortCircuit() int {
	hits = 0
	t := touch(false) && touch(true) || touch(true)
	if t && !touch(false) { hits += 100 }
	return hits
}
func touch(b bool) bool { hits++; return b }
func method() int { return int(Celsius(-21).Double()) }
func largest[T int | int8](a, b T) T { if a > b { return a }; return b }
func generic() int { return largest(3, -4)*10 + int(largest(int8(5), int8(6))) }
func literal() int { return func(a, _ int, t0 int) int { return a - t0 }(1, 2, 3) }
func manyIfs() int {
	n := 0
	for i := range 3 {
		if i > 0 { n += 1 }
		if i > 1 { n += 2 }
		if i == 0 { n += 4 }
		if n > 4 { n += 8 }
		if n < 9 { n += 16 }
		if n != 20 { n += 32 }
		if i <= 1 { n += 64 }
		if n >= 90 { n -= 7 }
		if i == 2 { n += 128 }
	}
	return n
}
func d1(n int) int { return d2(n+1) * 2 }
func d2(n int) int { return d3(n+1) * 2 }
func d3(n int) int { return d4(n+1) - 2 }
func d4(n int) int { return d5(n+1) * 2 }
func d5(n int) int { return d6(n+1) - 2 }
func d6(n int) int { return d7(n+1) * 2 }
func d7(n int) int { return d8(n+1) - 2 }
func d8(n int) int { return n }
func deepCalls() int { return d1(1) + d1(2) }
func WF_CHOOSE(EXCEPT, élan int) int { DOMAIN := EXCEPT - élan; return DOMAIN }
func names() int { return WF_CHOOSE(9, 4) }
func switches() int {
	n := 0
	for i := range 5 {
		switch { case i < 1: n += 1; case i == 2: n += 10; fallthrough; case i == 3: n += 100; default: n += 1000 }
	}
	return n
}
`

func TestSameResultsAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, programs, []string{"loops", "swap", "recursion", "mutual", "results", "wrap8", "wrapU8", "wrap16",
		"negMin", "mul8", "convert", "shortCircuit", "method", "generic", "literal", "manyIfs",
		"deepCalls", "names", "switches"})
}

// sameAsGo checks that the named functions of programs return the same in Go
// and in the model.
func sameAsGo(t *testing.T, programs string, names []string) {
	t.Helper()
	moduleSameAsGo(t, programs, names, nil)
}

func moduleSameAsGo(t *testing.T, programs string, names []string, others map[string]string) {
	t.Helper()
	imports, want := runInGo(t, programs, names, others)
	for i, name := range names {
		t.Run(name, func(t *testing.T) {
			shard.Parallel(t)
			// The first model explores every path and so finds any other result. A
			// check ends at the first violation, so it takes a second model to
			// show that the function can finish at all.
			src := "package p\n\n" + imports + "var hits, result int\nvar done, finished bool\n" + programs + `
//tla:model
func model() { result = ` + name + `(); done = true }

//tla:model
func finishes() { ` + name + `(); finished = true }

//tla:invariant
func sameAsGo() bool { return !done || result == ` + want[i] + ` }

//tla:invariant
func notFinished() bool { return !finished }
`
			results, err := Check(t.Context(), writeModule(t, src, others), Options{Jar: tlcJar(t)})
			if err != nil {
				t.Fatal(err)
			}
			if v := results[0].Violation; v != nil {
				t.Fatalf("got %s %s with %v, but Go returns %s", v.Kind, v.Rule, v.Steps[len(v.Steps)-1].Vars, want[i])
			}
			if v := results[1].Violation; v == nil || v.Rule != "notFinished" {
				t.Fatalf("the model does not finish: %+v", v)
			}
		})
	}
}

// runInGo returns what the named functions of programs return in Go, and the
// imports that programs needs.
func runInGo(t *testing.T, programs string, names []string, others map[string]string) (imports string, results []string) {
	t.Helper()
	pkgs := []string{"bytes", "container/list", "container/ring", "context", "errors", "fmt", "io", "maps", "runtime", "runtime/debug", "slices", "strings", "sync", "sync/atomic", "time"}
	for name := range others {
		pkgs = append(pkgs, "p/"+name)
	}
	for _, pkg := range pkgs {
		if regexp.MustCompile(`\b` + path.Base(pkg) + `\.[A-Z]`).MatchString(programs) {
			imports += fmt.Sprintf("import %q\n\n", pkg)
		}
	}
	var calls strings.Builder
	for _, n := range names {
		fmt.Fprintf(&calls, "\tprintln(%s())\n", n)
	}
	dir := writeModule(t, "package main\n\n"+imports+"var hits int\n"+programs+"\nfunc main() {\n"+calls.String()+"}\n", others)
	cmd := exec.Command("go", "run", ".")
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go run: %v\n%s", err, out)
	}
	results = strings.Fields(string(out))
	if len(results) != len(names) {
		t.Fatalf("go run printed %d results, want %d:\n%s", len(results), len(names), out)
	}
	return imports, results
}

func TestReachesEveryOutcome(t *testing.T) {
	t.Parallel()
	// Each addition is two critical sections, so one of them can be lost.
	const src = `package p

import "sync"

var mu sync.Mutex
var count, finished int

func add() {
	mu.Lock(); n := count; mu.Unlock()
	mu.Lock(); count = n + 1; finished++; mu.Unlock()
}

//tla:model
func model() { for range 2 { go add() } }

//tla:invariant
func never() bool { return !(finished == 2 && count == %d) }
`
	for outcome, reachable := range []bool{false, true, true, false} {
		t.Run(fmt.Sprint(outcome), func(t *testing.T) {
			shard.Parallel(t)
			v := checkOne(t, writePackage(t, fmt.Sprintf(src, outcome))).Violation
			if (v != nil) != reachable {
				t.Errorf("count = %d reachable: %v, want %v", outcome, v != nil, reachable)
			}
		})
	}
}

func TestBuiltinRules(t *testing.T) {
	t.Parallel()
	const header = "package p\n\nimport \"sync\"\n\nvar a, b sync.Mutex\nvar x int\nvar on bool\nvar _ = &a\nvar _ = &b\n"
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
	}{
		{"race", `func inc() { x++ }
//tla:model
func model() { go inc(); go inc() }`, DataRace},
		{"race between read and write", `func inc() { a.Lock(); x++; a.Unlock() }
//tla:model
func model() { go inc(); if x > 0 { on = true } }`, DataRace},
		{"different locks", `func f() { a.Lock(); x++; a.Unlock() }
func g() { b.Lock(); x++; b.Unlock() }
//tla:model
func model() { go f(); go g() }`, DataRace},
		{"concurrent reads", `func get() { if x > 0 { a.Lock(); a.Unlock() } }
//tla:model
func model() { go get(); go get() }`, ""},
		{"start orders memory", `func get() { if x > 0 { a.Lock(); a.Unlock() } }
//tla:model
func model() { x = 1; go get() }`, ""},
		{"lock order", `func f() { a.Lock(); b.Lock(); b.Unlock(); a.Unlock() }
func g() { b.Lock(); a.Lock(); a.Unlock(); b.Unlock() }
//tla:model
func model() { go f(); go g() }`, Deadlock},
		{"lock twice", `//tla:model
func model() { a.Lock(); a.Lock() }`, Deadlock},
		{"one goroutine stuck", `func f() { a.Lock() }
//tla:model
func model() { go f(); go f() }`, Deadlock},
		{"finished with a lock held", `//tla:model
func model() { a.Lock() }`, ""},
		{"unlock unlocked", `//tla:model
func model() { a.Lock(); a.Unlock(); a.Unlock() }`, BadUnlock},
		{"unlock by another goroutine", `func f() { a.Unlock() }
//tla:model
func model() { a.Lock(); go f(); a.Lock() }`, ""},
		{"endless loop hides nothing", `func spin() { for {} }
//tla:model
func model() { go spin(); a.Lock(); a.Lock(); }
//tla:invariant
func unlocked() bool { return !on }`, ""},
		{"endless loop and a race", `func spin() { for { } }
func inc() { x = 1 }
//tla:model
func model() { go spin(); go inc(); go inc() }`, DataRace},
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
			if (tt.want == DataRace || tt.want == Deadlock) && len(v.Pending) == 0 {
				t.Error("the report does not say what the goroutines are stuck on or racing for")
			}
		})
	}
}

// Code that is not understood must be an error, never a pass.
func TestUnsupported(t *testing.T) {
	t.Parallel()
	tests := []struct{ name, decls, body, want string }{
		{"copied pool", "var pool sync.Pool", "p := pool; p.Get()", "copying a sync.Pool"},
		{"length of a string", `var s = "a"`, `x = len(s)`, "the builtin len"},
		{"order of strings", `var s = "a"`, `if s < "b" { x = 1 }`, "the < operator on string"},
		{"quoted text in an error", "", `_ = fmt.Errorf("%q", "a")`, "fmt.Errorf with %q in the format"},
		{"flag in a format", "", `_ = fmt.Errorf("%+v", x)`, "fmt.Errorf with %+ in the format"},
		{"unfinished format", "", `_ = fmt.Errorf("a%")`, "fmt.Errorf with % at the end"},
		{"verb that does not fit", "", `_ = fmt.Errorf("%d", "a")`, "fmt.Errorf with %d for a value of type string"},
		{"struct in an error", "type s struct{ n int }", `_ = fmt.Errorf("%v", s{1})`, "fmt.Errorf with %v for a value of type"},
		{"error that formats itself", "type e struct{}; func (e) Error() string { return \"\" }; func (e) Format(fmt.State, rune) {}", `_ = fmt.Errorf("%v", e{})`, "fmt.Errorf with %v for a value of type e"},
		{"interface that may format itself", "type e struct{}; func (e) Format(fmt.State, rune) {}\nvar v any = e{}", `_ = fmt.Sprintf("%v", v)`, "fmt.Sprintf with %v for a value that may format itself"},
		{"duration in an interface", "var v any = time.Second", `_ = fmt.Sprintf("%v", v)`, "String, which has no model"},
		{"text of another package", "var c runtime.Error", `_ = fmt.Errorf("%v", runtime.PanicNilError{})`, "fmt.Errorf with %v for a value of type"},
		{"missing argument", "", `_ = fmt.Errorf("%d %d", x)`, "arguments that do not match"},
		{"extra argument", "", `_ = fmt.Errorf("a", x)`, "arguments that do not match"},
		{"format in a variable", `var f = "a"`, `_ = fmt.Errorf(f)`, "a format that is not constant"},
		{"arguments in a slice", "var args []any", `_ = fmt.Errorf("%v", args...)`, "arguments in a slice"},
		{"type parameter in an error", "func f[T int](v T) error { return fmt.Errorf(\"%v\", v) }", `_ = f(1)`, "a type parameter"},
		{"wrapping in a text", "", `_ = fmt.Sprintf("%w", errors.New("a"))`, "fmt.Sprintf with %w"},
		{"padded number", "", `_ = fmt.Sprintf("%02d", x)`, "fmt.Sprintf with %0 in the format"},
		{"slice in a text", "", `_ = fmt.Sprintf("%v", []int{1})`, "fmt.Sprintf with %v for a value of type []int"},
		{"deferred text", "", `defer fmt.Sprintf("%d", x)`, "fmt.Sprintf in a go or defer statement"},
		{"other function of fmt", "", `_ = fmt.Sprint(x)`, "calling fmt.Sprint, which has no model"},
		{"errors.As as a value", "", `f := errors.As; f(nil, nil)`, "calling errors.As, which has no model"},
		{"target that is not an error", "", `errors.As(errors.New("a"), &x)`, "errors.As with a target of type *int"},
		{"target of unknown type", "var target any", `errors.As(errors.New("a"), target)`, "errors.As with a target of type any"},
		{"function of another package as a value", "var f = runtime.GC", "f()", "using runtime.GC"},
		{"interface of another package", "var i any = new(runtime.Error)", "if i != nil { i.(func())() }; runtime.GC()", "which has no model"},
		{"recursion in an invariant", "func down(n int) bool { return n == 0 || down(n-1) }\n//tla:invariant\nfunc inv() bool { return down(x) }", "x = 1", "recursion in an invariant"},
		{"float", "", "x = int(float64(x) * 1.5)", "float64"},
		{"map of floats", "var m map[float64]int", "m[0] = 1", "values of type float64"},
		{"map of mutexes", "var m map[int]sync.Mutex", "_, _ = m[0]", "copying a sync.Mutex"},
		{"deferred clear", "var m map[int]int", "defer clear(m)", "deferring clear"},
		{"range over a string", `var s = "abc"`, "for range s { x++ }", "a loop over a string"},
		{"changing a map in an invariant", "var m = map[int]int{}\n//tla:invariant\nfunc inv() bool { m[1] = 1; return true }", "x = 1", "an invariant that does more"},
		{"indexing a string", `var s = "abc"`, "x = int(s[x])", "on string"},
		{"bytes of a string", `var s = "abc"`, "x = len([]byte(s))", "converting string to []byte"},
		{"append of a string", "var b []byte", `b = append(b, "ab"...)`, "string"},
		{"deferred copy", "var b []int", "defer copy(b, b)", "deferring copy"},
		{"append in an invariant", "var b []int\n//tla:invariant\nfunc inv() bool { return len(append(b, 1)) == 1 }", "x = 1", "an invariant that does more"},
		{"defer in an invariant", "func f() bool { defer func() {}(); return true }\n//tla:invariant\nfunc inv() bool { return f() }", "x = 1", "defer in an invariant"},
		{"defer in a loop in an invariant", "func f() bool { for range 2 { defer func() { x = 9 }() }; return true }\n//tla:invariant\nfunc inv() bool { return f() }", "x = 1", "defer in an invariant"},
		{"goto into a loop in an invariant", "func f() bool {\nn := x\nif n == 0 { goto b }\na: n++\nb: n += 2\nif n < 10 { goto a }\nreturn n > 0 }\n//tla:invariant\nfunc inv() bool { return f() }", "x = 1", "a goto into a loop in an invariant"},
		{"write in a loop in an invariant", "//tla:invariant\nfunc inv() bool { for i := range 2 { x = i }; return true }", "x = 1", "an invariant that does more"},
		{"other package", `func now() { runtime.GC() }`, "now()", "which has no model"},
		{"TryLock in an invariant", "//tla:invariant\nfunc inv() bool { return mu.TryLock() }", "", "an invariant that does more than read variables"},
		{"comparing an atomic.Value", "var v atomic.Value", "v.CompareAndSwap(1, 2)", "Value).CompareAndSwap"},
		{"copied atomic", "var n atomic.Int32", "m := n; m.Load()", "copying a sync/atomic.Int32"},
		{"copied Once", "var o sync.Once", "m := o; m.Do(nil)", "copying a sync.Once"},
		{"changing an atomic in an invariant", "var n atomic.Int32\n//tla:invariant\nfunc inv() bool { return n.Add(1) > 0 }", "", "an invariant that does more than read variables"},
		{"OnceValue of a type parameter", "func f[T int](v T) T { return sync.OnceValue(func() T { return v })() }", "x = f(1)", "sync.OnceValue with a type that may depend on a type parameter"},
		{"copied Cond", "var c = sync.NewCond(&mu)", "d := *c; d.Signal()", "copying a sync.Cond"},
		{"copied sync.Map", "var m sync.Map", "n := m; n.Store(1, 2)", "copying a sync.Map"},
		{"storing in a sync.Map in an invariant", "var m sync.Map\n//tla:invariant\nfunc inv() bool { m.Store(1, 2); return true }", "", "an invariant that does more than read variables"},
		{"copied RWMutex", "var rw sync.RWMutex", "m := rw; m.Lock()", "copying a sync.RWMutex"},

		{"copied mutex", "", "m := mu; m.Lock()", "copying a sync.Mutex"},
		{"copied struct with a mutex", "type s struct{ mu sync.Mutex }\nvar a = s{}", "b := a; b.mu.Lock()", "copying a sync.Mutex"},
		{"mutex passed to a function", "func f(mu sync.Mutex) { mu.Lock() }", "f(sync.Mutex{})", "copying a sync.Mutex"},
		{"copied mutex as a result", "type s struct{ mu sync.Mutex }\nvar a s\nfunc f() s { return a }", "b := f(); b.mu.Lock()", "copying a sync.Mutex"},
		{"copied wait group", "var wg sync.WaitGroup", "w := wg; w.Wait()", "copying a sync.WaitGroup"},
		{"largest string", `var s = "a"`, `s = max(s, "b")`, "the builtin max with string"},
		{"channel of floats", "var c chan float64", "<-c", "values of type float64"},
		{"channel used in an invariant", "var c chan bool\n//tla:invariant\nfunc inv() bool { return <-c }", "x = 1", "an invariant that does more"},
		{"go statement on a method of sync", "var wg sync.WaitGroup", "go wg.Go(func() {})", "which has no model"},
		{"deferred WaitGroup.Go", "var wg sync.WaitGroup", "defer wg.Go(func() {})", "deferring WaitGroup.Go"},

		{"initial value from elsewhere", "var y = runtime.NumCPU()", "x = y", "which has no model"},

		{"address given away in init", "var y = keep(&x)\nvar kept = map[float64]*int{}\nfunc keep(p *int) int { kept[1.5] = p; return 1 }", "x = 2", "float64"},
		{"unused code is fine", "func unused(c chan int) { close(c) }", "x++", ""},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport (\"context\"; \"errors\"; \"fmt\"; \"runtime\"; \"sync\"; \"sync/atomic\"; \"time\")\n\nvar _ atomic.Bool\nvar _, _, _, _, _ = runtime.NumCPU, errors.New, fmt.Sprint, context.TODO, time.Now\nvar mu sync.Mutex\nvar x int\n" +
				tt.decls + "\n\n//tla:model\nfunc model() { mu.Lock(); mu.Unlock(); " + tt.body + " }\n"
			_, err := Check(t.Context(), writePackage(t, src), Options{Jar: tlcJar(t)})
			if tt.want == "" {
				if err != nil {
					t.Fatal(err)
				}
				return
			}
			var unsupported *translate.UnsupportedError
			if !errors.As(err, &unsupported) || !strings.Contains(err.Error(), tt.want) {
				t.Fatalf("err = %v, want an UnsupportedError about %q", err, tt.want)
			}
			if unsupported.Pos.Line == 0 || filepath.Base(unsupported.Pos.Filename) != "p.go" {
				t.Errorf("no position in the checked code in %v", err)
			}
		})
	}
}

func TestDurationsOutOfRange(t *testing.T) {
	t.Parallel()
	for name, src := range map[string]string{
		"durations":  "import \"time\"\nvar x = 2000000000 * time.Second\n//tla:model\nfunc model() { x += x }",
		"conversion": "import \"time\"\nvar x int64 = 1 << 62\nvar y time.Duration\n//tla:model\nfunc model() { y = time.Duration(x) }",
	} {
		t.Run(name, func(t *testing.T) {
			shard.Parallel(t)
			_, err := Check(t.Context(), writePackage(t, "package p\n"+src+"\n"), Options{Jar: tlcJar(t)})
			if !errors.Is(err, ErrRange) {
				t.Fatalf("err = %v, want ErrRange", err)
			}
		})
	}
}

func TestDirectiveMistakes(t *testing.T) {
	t.Parallel()
	for name, tt := range map[string]struct{ src, want string }{
		"no model":        {"func f() {}", "no //tla:model"},
		"typo":            {"//tla:modle\nfunc f() {}", "unknown directive"},
		"not on function": {"//tla:invariant\nvar x int\n\n//tla:model\nfunc f() {}", "not in the doc comment"},
		"model args":      {"//tla:model\nfunc f(n int) {}", "must look like func()"},
		"invariant type":  {"//tla:model\nfunc f() {}\n\n//tla:invariant\nfunc g() int { return 1 }", "must look like func() bool"},
		"impure":          {"var x int\n\n//tla:model\nfunc f() {}\n\n//tla:invariant\nfunc g() bool { x = 1; return true }", "more than read variables"},
		"compile error":   {"//tla:model\nfunc f() { x = 1 }", "undefined: x"},
	} {
		t.Run(name, func(t *testing.T) {
			shard.Parallel(t)
			_, err := Check(t.Context(), writePackage(t, "package p\n\n"+tt.src+"\n"), Options{Jar: tlcJar(t)})
			if err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Fatalf("err = %v, want it to contain %q", err, tt.want)
			}
		})
	}
}
