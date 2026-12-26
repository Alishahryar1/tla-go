package check

import (
	"errors"
	"path/filepath"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

var otherPackages = map[string]string{
	"shape": `package shape

import "fmt"

type Shape interface { Area() int; scale() int }
type Square struct { Side int; factor int }
func (s Square) Area() int { return s.Side * s.Side * s.scale() }
func (s Square) scale() int { return s.factor + 1 }
func (s *Square) Grow(n int) { s.Side += n; grown++ }
func Scaled(side, factor int) Shape { return Square{side, factor} }
func Scale(s Shape) int { return s.scale() }

var count, grown = start(), 0
var Limit = count * 2
func start() int { return 3 }
func Count() int { return count }
func Grown() int { return grown }

type TooBig struct{ Size int }
func (e *TooBig) Error() string { return fmt.Sprintf("%d is too big", e.Size) }
func Check(n int) error { if n > Limit { return fmt.Errorf("check: %w", &TooBig{n}) }; return nil }

type Name string
func (n Name) String() string { return "<" + string(n) + ">" }
`,
	"stack": `package stack

type Stack[T any] struct { items []T; onPush func(T) }
func New[T any](onPush func(T)) *Stack[T] { return &Stack[T]{onPush: onPush} }
func (s *Stack[T]) Push(v T) { s.items = append(s.items, v); if s.onPush != nil { s.onPush(v) } }
func (s *Stack[T]) Pop() (T, bool) {
	var zero T
	if len(s.items) == 0 { return zero, false }
	v := s.items[len(s.items)-1]
	s.items = s.items[:len(s.items)-1]
	return v, true
}
func Map[A, B any](in []A, f func(A) B) []B { var out []B; for _, v := range in { out = append(out, f(v)) }; return out }
`,
	"deep/outer": `package outer

import "p/deep/inner"

type Pair struct { inner.Counter; Name string }
var Total = inner.Next() * 10
func Bump(p *Pair) int { defer p.Add(1); go func() {}(); return p.Add(5) }
func Sum() int { n := 0; inner.Each(func(i int) { n += i }); return n }
`,
	"deep/inner": `package inner

type Counter struct { n int }
func (c *Counter) Add(n int) int { c.n += n; return c.n }
var next = 1
func Next() int { next++; return next }
func Each(f func(int)) { for i := range 4 { f(i) } }
`,
}

const packagePrograms = `
type count int
func (c count) scale() int { return 100 } // not the method of shape.Shape
func (c count) Area() int { return int(c) }

func methods() int { s := shape.Square{Side: 2}; s.Grow(1); return s.Area()*10 + shape.Grown() }
func interfaces() int {
	var s shape.Shape = shape.Scaled(3, 1)
	var v any = count(1)
	_, ok := v.(shape.Shape)
	if ok { return -1 }
	a := v.(interface{ Area() int })
	return s.Area()*100 + shape.Scale(s)*10 + a.Area()
}
func variables() int { shape.Limit++; return shape.Limit*100 + outer.Total }
func errorTypes() int {
	err := shape.Check(50)
	var big *shape.TooBig
	if !errors.As(err, &big) || shape.Check(1) != nil { return 0 }
	if err.Error() != "check: 50 is too big" { return 1 }
	return big.Size
}
func names() int { if fmt.Sprintf("%v", shape.Name("a")) == "<a>" { return 1 }; return 0 }
func generics() int {
	pushed := 0
	s := stack.New(func(n int) { pushed += n })
	s.Push(3); s.Push(4)
	v, _ := s.Pop()
	names := stack.Map([]int{1, 2}, func(n int) string { return "a" })
	t := stack.New[string](nil); t.Push("b")
	w, ok := t.Pop()
	if !ok || w != "b" { return 0 }
	return pushed*100 + v*10 + len(names)
}
func nested() int { p := &outer.Pair{Name: "a"}; n := outer.Bump(p); return n*100 + p.Add(0)*10 + outer.Sum() }
func values() int { f := shape.Count; g := (*outer.Pair).Add; p := new(outer.Pair); defer shape.Count(); return f()*10 + g(p, 2) }
func inGoroutine() int { c := make(chan int); go func() { c <- shape.Count() }(); return <-c }

func lists() int {
	l := list.New()
	b := l.PushBack(2); l.PushFront(1); l.PushBack(3); l.MoveToFront(b)
	n := 0
	for e := l.Front(); e != nil; e = e.Next() { n = n*10 + e.Value.(int) }
	return n*10 + l.Remove(b).(int) + l.Len()
}
func zeroList() int { var l list.List; l.PushBack("a"); return l.Len() }
func rings() int { r := ring.New(3); for i := range 3 { r.Value = i; r = r.Next() }; n := 0; r.Do(func(v any) { n = n*10 + v.(int) }); return n + 1 }
func sliceFuncs() int {
	s := []int{1, 2, 3}
	slices.Reverse(s)
	if !slices.Contains(s, 2) || slices.Equal(s, []int{1}) { return 0 }
	return s[0]*100 + slices.Index(s, 1)*10 + slices.IndexFunc(s, func(n int) bool { return n < 3 })
}
func mapFuncs() int { m := map[string]int{"a": 1}; maps.Copy(m, map[string]int{"b": 2}); maps.DeleteFunc(m, func(k string, v int) bool { return v == 1 }); return m["b"]*10 + len(m) }
func endOfFile() int { err := fmt.Errorf("read: %w", io.EOF); if errors.Is(err, io.EOF) && err.Error() == "read: EOF" { return 1 }; return 0 }
`

func TestPackagesSameAsGo(t *testing.T) {
	t.Parallel()
	moduleSameAsGo(t, packagePrograms, []string{"methods", "interfaces", "variables", "errorTypes", "names", "generics", "nested", "values", "inGoroutine",
		"lists", "zeroList", "rings", "sliceFuncs", "mapFuncs", "endOfFile"}, otherPackages)
}

// Violations in other packages are found, and shown where they help: at the
// line in question, or for the standard library at the call.
func TestPackageRules(t *testing.T) {
	t.Parallel()
	others := map[string]string{
		"account": `package account

import "sync"

type Account struct { mu sync.Mutex; Balance int }
var Opened int

func (a *Account) Withdraw(n int) {
	a.mu.Lock()
	defer a.mu.Unlock()
	a.Balance -= n
}
func (a *Account) Unsafe(n int) { a.Balance -= n }
func Open() *Account { Opened++; return &Account{Balance: 100} }
func (a *Account) Stuck() { a.mu.Lock(); a.mu.Lock() }
func (a *Account) Close() { a.mu.Unlock() }
func Must(ok bool) { if !ok { panic("not ok") } }
`}
	tests := []struct {
		name, body string
		want       Kind
		file, text string // where the last thing in the report is, and what
	}{
		{"guarded", `func model() { a := account.Open(); go a.Withdraw(60); a.Withdraw(60) }`, "", "", ""},
		{"race in a method", `func model() { a := account.Open(); go a.Unsafe(60); a.Unsafe(60) }`, DataRace, "account.go", "a.Balance"},
		{"race on a variable", `func model() { go account.Open(); account.Open() }`, DataRace, "account.go", "account.Opened"},
		{"race on a variable from outside", `func model() { go func() { account.Opened = 5 }(); account.Opened = 7 }`, DataRace, "p.go", "write account.Opened"},
		{"deadlock", `func model() { account.Open().Stuck() }`, Deadlock, "account.go", "lock a.mu"},
		{"unlock", `func model() { account.Open().Close() }`, BadUnlock, "account.go", "unlock a.mu"},
		{"panic", `func model() { account.Must(false) }`, Panic, "account.go", "not ok"},
		{"invariant", `func model() { account.Open() }
//tla:invariant
func none() bool { return account.Opened == 0 }`, Invariant, "account.go", "write account.Opened"},
		{"guarded list", `func model() { l.PushBack(0); go func() { mu.Lock(); l.PushBack(1); mu.Unlock() }(); mu.Lock(); l.PushBack(2); mu.Unlock() }`, "", "", ""},
		{"race in a list", `func model() { l.PushBack(0); go l.PushBack(1); l.PushBack(2) }`, DataRace, "p.go", "(list.go:"},
		{"nil list", `func model() { var l *list.List; l.PushBack(1) }`, Panic, "p.go", "nil pointer dereference"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport (\"container/list\"; \"sync\"; \"p/account\")\n\nvar _ account.Account\nvar mu sync.Mutex\nvar l = list.New()\n\n//tla:model\n"
			v := checkOne(t, writeModule(t, src+tt.body+"\n", others)).Violation
			if v == nil {
				if tt.want != "" {
					t.Fatalf("no violation, want %q", tt.want)
				}
				return
			}
			steps := append(v.Steps, v.Pending...)
			last := steps[len(steps)-1]
			if v.Kind == Invariant {
				last = v.Steps[len(v.Steps)-1]
			}
			if v.Kind != tt.want {
				t.Fatalf("violation = %q, want %q, after %q", v.Kind, tt.want, last.Action)
			}
			if filepath.Base(last.Pos.Filename) != tt.file || !strings.Contains(last.Action, tt.text) {
				t.Errorf("the report ends with %q at %s, want %q in %s", last.Action, last.Pos, tt.text, tt.file)
			}
			if tt.file == "account.go" && tt.want == Invariant && last.Vars["account.Opened"] != "1" {
				t.Errorf("the variables are shown as %v", last.Vars)
			}
		})
	}
}

// The packages are initialized in Go's order, and code in any package of the
// program can affect the variables of a package that the model uses.
func TestPackageInitialization(t *testing.T) {
	t.Parallel()
	const registry = "package registry\n\nvar Names []string\nvar Hook func()\nfunc Add(name string) { Names = append(Names, name); if Hook != nil { Hook() } }\nfunc First() string { if len(Names) == 0 { return \"\" }; return Names[0] }\n"
	tests := []struct {
		name, imports, want string // what registry.First() returns; no result means rejected
		others              map[string]string
	}{
		{"nothing registers", ``, "", nil},
		{"by an import", `import _ "p/b"`, "b", map[string]string{"b": "package b\n\nimport \"p/registry\"\n\nfunc init() { registry.Add(\"b\") }\n"}},
		{"in order of the paths", `import _ "p/c"; import _ "p/b"`, "b", map[string]string{
			"b": "package b\n\nimport \"p/registry\"\n\nfunc init() { registry.Add(\"b\") }\n",
			"c": "package c\n\nimport \"p/registry\"\n\nfunc init() { registry.Add(\"c\") }\n"}},
		{"imports come first", `import _ "p/b"`, "c", map[string]string{
			"b": "package b\n\nimport \"p/registry\"\nimport _ \"p/c\"\n\nfunc init() { registry.Add(\"b\") }\n",
			"c": "package c\n\nimport \"p/registry\"\n\nfunc init() { registry.Add(\"c\") }\n"}},
		{"by an import of an import", `import _ "p/b"`, "c", map[string]string{
			"b": "package b\n\nimport _ \"p/c\"\n",
			"c": "package c\n\nimport \"p/registry\"\n\nfunc init() { registry.Add(\"c\") }\n"}},
		{"through a variable of a third package", `import _ "p/c"`, "c", map[string]string{
			"b": "package b\n\nimport \"p/registry\"\n\nvar Names = &registry.Names\n",
			"c": "package c\n\nimport \"p/b\"\n\nfunc init() { *b.Names = append(*b.Names, \"c\") }\n"}},
		{"by a hook of a third package", `import _ "p/c"`, "hook", map[string]string{
			"b": "package b\n\nimport \"p/registry\"\n\nfunc init() { registry.Hook = func() { registry.Names[0] = \"hook\" } }\n",
			"c": "package c\n\nimport (\"p/registry\"; _ \"p/b\")\n\nfunc init() { registry.Add(\"c\") }\n"}},
		{"by this package", `import "strings"; func init() { registry.Add("p") }; var up = strings.ToUpper("a")`, "p", nil},
		{"next to code without a model", `import _ "p/b"`, "b", map[string]string{
			"b": "package b\n\nimport (\"os\"; \"p/registry\")\n\nvar home = os.Getenv(\"HOME\")\nfunc init() { registry.Add(\"b\") }\n"}},
		{"with code without a model", `import _ "p/b"`, "rejected", map[string]string{
			"b": "package b\n\nimport (\"os\"; \"p/registry\")\n\nfunc init() { registry.Add(os.Getenv(\"HOME\")) }\n"}},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			others := map[string]string{"registry": registry}
			for name, src := range tt.others {
				others[name] = src
			}
			imports, decls, _ := strings.Cut(tt.imports, "; func")
			if decls != "" {
				decls = "func" + decls
			}
			src := "package p\n\nimport \"p/registry\"\n" + strings.ReplaceAll(imports, "; ", "\n") + "\n\nvar done bool\n" + decls + `
//tla:model
func model() { done = registry.First() == "` + tt.want + `" }
//tla:invariant
func notDone() bool { return !done }
`
			results, err := Check(t.Context(), writeModule(t, src, others), Options{Jar: tlcJar(t)})
			var unsupported *translate.UnsupportedError
			if tt.want == "rejected" {
				if !errors.As(err, &unsupported) || filepath.Base(unsupported.Pos.Filename) != "b.go" {
					t.Fatalf("results = %+v, err = %v, want an UnsupportedError in b.go", results, err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if v := results[0].Violation; v == nil || v.Rule != "notDone" {
				t.Fatalf("the first name is not %q", tt.want)
			}
		})
	}
}

// An error in another package says how the model gets there if that is code of
// the standard library, and otherwise where it is.
func TestPackageErrors(t *testing.T) {
	t.Parallel()
	tests := []struct{ name, body, file, want string }{
		{"in the standard library", `slices.Sort(xs)`, "p.go", "calling slices.Sort"},
		{"in a call of it from another package", `b.Sorted(xs)`, "b.go", "calling slices.Sort"},
		{"in a callback from it", `slices.IndexFunc(xs, func(n int) bool { return "a" < "b"+string(rune(n)) })`, "p.go", "converting"},
		{"in another package", `b.Low(4)`, "b.go", "the builtin len"},
		{"without a model", `b.Env()`, "b.go", "calling os.Getenv, which has no model"},
		{"variable without a model", `_ = os.Args`, "p.go", "os.Args"},
		{"text of a type of another package", `_ = fmt.Sprintf("%v", b.T{})`, "p.go", "fmt.Sprintf with %v for a value of type T"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport (\"fmt\"; \"os\"; \"p/b\"; \"slices\")\n\nvar _, _, _, _ = fmt.Sprint, os.Args, b.Env, slices.Sort[[]int]\nvar xs = []int{2, 1}\n\n//tla:model\nfunc model() { " + tt.body + " }\n"
			_, err := Check(t.Context(), writeModule(t, src, map[string]string{"b": `package b

import ("os"; "slices")

type T struct{ n int }
func Low(n int) int { s := "a"; for range n { s += "b" }; return len(s) }
func Env() string { return os.Getenv("A") }
func Sorted(xs []int) []int { slices.Sort(xs); return xs }
`}), Options{Jar: tlcJar(t)})
			var unsupported *translate.UnsupportedError
			if !errors.As(err, &unsupported) || !strings.Contains(unsupported.What, tt.want) {
				t.Fatalf("err = %v, want an UnsupportedError about %q", err, tt.want)
			}
			if got := filepath.Base(unsupported.Pos.Filename); got != tt.file || unsupported.Pos.Line == 0 {
				t.Errorf("the error is at %s, want it in %s", unsupported.Pos, tt.file)
			}
		})
	}
}

// Some variables get their values without any code that says so.
func TestVariablesSetFromOutside(t *testing.T) {
	t.Parallel()
	tests := []struct{ name, decls, body, want string }{
		{"embedded file", "//go:embed p.go\n\nvar text string", `if text == "" { panic("empty") }`, "text, a variable that is set by //go:embed"},
		{"embedded file in a group", "var (\n\tx int\n\t//go:embed p.go\n\ttext string\n)", `if text == "" { panic("empty") }`, "text, a variable that is set by //go:embed"},
		{"next to an embedded file", "var (\n\t//go:embed p.go\n\ttext string\n\tx int\n)", `x++`, ""},
		{"linked variable", "//go:linkname zeroVal runtime.zeroVal\nvar zeroVal [1024]byte", `if zeroVal[0] == 0 { panic("zero") }`, "zeroVal, a variable that is set by //go:linkname"},
		{"in another package", "var x int", `if b.Text == "" { panic("empty") }`, "b.Text, a variable that is set by //go:embed"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport (_ \"embed\"; _ \"unsafe\"; \"p/b\")\n\nvar _ = b.Text\n" + tt.decls + "\n\n//tla:model\nfunc model() { " + tt.body + " }\n"
			_, err := Check(t.Context(), writeModule(t, src, map[string]string{"b": "package b\n\nimport _ \"embed\"\n\n//go:embed b.go\nvar Text string\n"}), Options{Jar: tlcJar(t)})
			if tt.want == "" {
				if err != nil {
					t.Fatal(err)
				}
				return
			}
			var unsupported *translate.UnsupportedError
			if !errors.As(err, &unsupported) || !strings.Contains(unsupported.What, tt.want) {
				t.Fatalf("err = %v, want an UnsupportedError about %q", err, tt.want)
			}
		})
	}
}
