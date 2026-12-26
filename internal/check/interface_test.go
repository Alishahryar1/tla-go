package check

import (
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// interfacePrograms return the same result in Go however their goroutines are
// scheduled, so the model must reach that result on every path.
const interfacePrograms = `
type shape interface { area() int }
type named interface { shape; name() string }
type square struct { n int }
type rect struct { a, b int }
func (s square) area() int { return s.n * s.n }
func (r *rect) area() int { return r.a * r.b }
func (r *rect) name() string { return "rect" }

func dispatch() (n int) {
	var s shape = square{3}
	n = s.area()
	r := &rect{2, 5}
	s = r
	r.a = 4
	return n*100 + s.area()
}
func assertions() (n int) {
	var s shape = square{2}
	if q, ok := s.(square); ok { n += q.n }
	if _, ok := s.(*rect); !ok { n += 10 }
	if _, ok := s.(named); !ok { n += 100 }
	s = &rect{1, 1}
	if v, ok := s.(named); ok && v.name() == "rect" { n += 1000 }
	return n + s.(*rect).a*10000
}
func typeSwitch() (n int) {
	for i := range 4 {
		var v any
		switch i { case 0: v = 7; case 1: v = true; case 2: v = square{5} }
		switch v := v.(type) {
		case nil: n += 1000
		case int: n += v
		case bool: if v { n += 20 }
		case shape: n += v.area() * 4
		}
	}
	return n
}
func equality() (n int) {
	var a, b any = 1, true
	if a != b { n += 1 }
	b = int8(1)
	if a != b { n += 2 }
	b = 1
	if a == b { n += 4 }
	var s, r shape = square{1}, (*rect)(nil)
	if s == (square{1}) && r != nil { n += 8 }
	var none error
	if none == nil { n += 16 }
	return n
}
func text() (n int) {
	type user struct { name string; age int }
	u := user{"zoë \"\\\n%", 3}
	if u.name == "zoë \"\\\n%" { n += 1 }
	if u.name != "zoe" { n += 2 }
	var zero string
	if zero == "" { n += 4 }
	return n
}

func apply(f func(int) int, n int) int { return f(n) }
func inc(n int) int { return n + 1 }
func adder(by int) func(int) int { return func(n int) int { return n + by } }
func functions() (n int) {
	n = apply(inc, 1)*10 + apply(adder(5), 1)
	fs := struct{ f, g func(int) int }{f: adder(2)}
	if fs.g == nil { fs.g = inc }
	r := rect{3, 4}
	area := r.area
	r.a = 5
	return n*100 + fs.f(1)*10 + fs.g(0) + area()*10000
}
func recursive() int {
	var fact func(int) int
	fact = func(n int) int { if n == 0 { return 1 }; return n * fact(n-1) }
	return fact(5)
}
func deferredValues() (n int) {
	undo := func() { n = n*10 + 1 }
	var s shape = &rect{2, 3}
	func() { defer undo(); defer func(f func(int) int) { n = f(n) }(inc); n = 4 }()
	defer s.area()
	return n
}
func goValues() int {
	c := make(chan int)
	send := func(n int) { c <- n }
	go send(4)
	n := <-c
	var w interface{ put(int) } = sink{c}
	go w.put(5)
	return n*10 + <-c
}
type sink struct { c chan int }
func (s sink) put(n int) { s.c <- n }

var errFull = errors.New("full")
type codeError struct { code int }
func (e *codeError) Error() string { return "code" }
func (e *codeError) Is(target error) bool { return e.code == 2 && target == errFull }
type wrapError struct { err error }
func (e wrapError) Error() string { return e.err.Error() }
func (e wrapError) Unwrap() error { return e.err }
func try(n int) error {
	switch n { case 1: return errFull; case 2, 3: return &codeError{n}; case 4: return wrapError{wrapError{errFull}} }
	return nil
}
func errorValues() (n int) {
	for i := range 5 {
		n *= 10
		err := try(i)
		if err != nil { n += 1 }
		if errors.Is(err, errFull) { n += 2 }
		if e, ok := err.(*codeError); ok { n += e.code + 1 }
	}
	if errors.New("a") == errors.New("a") { n = -1 }
	if try(4).Error() != "full" || errors.Unwrap(try(4)) != (wrapError{errFull}) { n = -2 }
	return n
}
func errorChannel() int {
	c := make(chan error, 2)
	go func() { c <- nil; c <- errFull }()
	if <-c == nil && <-c == errFull { return 1 }
	return 0
}

type base struct { n int }
func (b *base) bump() int { b.n++; return b.n }
type derived struct { *base; shape }
func embedded() int {
	d := derived{&base{3}, square{2}}
	var b interface{ bump() int } = d
	b.bump()
	area := d.shape.area
	d.shape = square{9}
	f := (*base).bump
	return f(d.base)*100 + area()*10 + b.(shape).area()
}
func total[T shape](a, b T) int { return a.area() + b.area() }
func generics() int { return total(square{2}, square{3})*100 + total[shape](square{1}, &rect{2, 2}) }

type key struct{}
func contexts() (n int) {
	if context.Background().Done() == nil && context.Background().Err() == nil && context.TODO() != context.Background() { n = 1 }
	ctx, cancel := context.WithCancel(context.Background())
	if ctx.Err() == nil { n += 2 }
	child, stop := context.WithCancel(ctx)
	other, stopOther := context.WithCancel(ctx)
	stopOther()
	if other.Err() == context.Canceled && ctx.Err() == nil && child.Err() == nil { n += 4 }
	cancel()
	cancel()
	<-child.Done()
	if ctx.Err() == context.Canceled && child.Err() == ctx.Err() { n += 8 }
	stop()
	late, stopLate := context.WithCancel(child)
	defer stopLate()
	if late.Err() != nil { n += 16 }
	return n
}
func contextValues() (n int) {
	ctx, cancel := context.WithCancel(context.WithValue(context.Background(), key{}, 5))
	inner := context.WithValue(ctx, 1, 6)
	cancel()
	<-inner.Done()
	if v, ok := inner.Value(key{}).(int); ok { n = v }
	if v, ok := inner.Value(1).(int); ok { n = n*10 + v }
	if inner.Value(2) == nil && inner.Err() == context.Canceled { n = n*10 + 1 }
	return n
}
func timeouts() (n int) {
	ctx, cancel := context.WithTimeout(context.Background(), time.Millisecond)
	defer cancel()
	child, stop := context.WithCancel(ctx)
	defer stop()
	<-child.Done()
	if child.Err() == context.DeadlineExceeded && errors.Is(ctx.Err(), context.DeadlineExceeded) { n = 1 }
	past, cancelPast := context.WithTimeout(context.Background(), 0)
	if past.Err() == context.DeadlineExceeded { n += 2 }
	cancelPast()
	if past.Err() == context.DeadlineExceeded { n += 4 }
	long, cancelLong := context.WithTimeout(context.Background(), 5*time.Hour)
	_ = long
	cancelLong()
	return n
}
`

func TestInterfacesSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, interfacePrograms, []string{"dispatch", "assertions", "typeSwitch", "equality", "text", "functions",
		"recursive", "deferredValues", "goValues", "errorValues", "errorChannel", "embedded", "generics", "contexts", "contextValues", "timeouts"})
}

const contextHeader = `package p

import ("context"; "errors"; "time")

var _, _ = errors.New, time.Second
var x, y int
var ctx, cancel = context.WithCancel(context.Background())
var c = make(chan int)
`

func TestContextRules(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"never cancelled", `//tla:model
func model() { <-ctx.Done() }`, Deadlock, "receive from ctx.Done()"},
		{"background is never done", `//tla:model
func model() { <-context.Background().Done() }`, Deadlock, "receive from"},
		{"cancelled elsewhere", `//tla:model
func model() { go cancel(); <-ctx.Done() }`, "", ""},
		{"timeout ends the wait", `//tla:model
func model() { t, stop := context.WithTimeout(ctx, 30*time.Second); defer stop(); <-t.Done() }`, "", ""},
		{"leak after cancel", `//tla:model
func model() { go func() { c <- 1 }(); go cancel(); select { case <-c: case <-ctx.Done(): } }`, Deadlock, "send c"},
		{"no leak when the sender listens", `//tla:model
func model() {
	go func() { select { case c <- 1: case <-ctx.Done(): } }()
	go cancel()
	select { case <-c: case <-ctx.Done(): }
}`, "", ""},
		{"cancel orders memory", `//tla:model
func model() { go func() { x = 1; cancel() }(); <-ctx.Done(); x = 2 }`, "", ""},
		{"waiting for one context does not wait for the goroutine", `//tla:model
func model() { go func() { cancel(); x = 1 }(); <-ctx.Done(); x = 2 }`, DataRace, "write x"},
		{"a child may lag behind its parent", `//tla:model
func model() { child, _ := context.WithCancel(ctx); go cancel(); <-ctx.Done(); if child.Err() == nil { x = 1 } }
//tla:invariant
func never() bool { return x == 0 }`, Invariant, "cancel"},
		{"children are cancelled when cancel returns", `//tla:model
func model() { a, _ := context.WithCancel(ctx); b, _ := context.WithCancel(a); go cancel(); cancel(); if b.Err() == nil { panic("late") } }`, "", ""},
		{"children are cancelled in any order", `//tla:model
func model() {
	a, _ := context.WithCancel(ctx); b, _ := context.WithCancel(ctx)
	go cancel()
	<-a.Done()
	if b.Err() == nil { x = 1 }
}
//tla:invariant
func never() bool { return x == 0 }`, Invariant, ""},
		{"children are cancelled in the other order", `//tla:model
func model() {
	a, _ := context.WithCancel(ctx); b, _ := context.WithCancel(ctx)
	go cancel()
	<-b.Done()
	if a.Err() == nil { x = 1 }
}
//tla:invariant
func never() bool { return x == 0 }`, Invariant, ""},
		{"either reason", `//tla:model
func model() { t, stop := context.WithTimeout(ctx, time.Second); stop(); if t.Err() == context.DeadlineExceeded { x = 1 } }
//tla:invariant
func never() bool { return x == 0 }`, Invariant, "timeout"},
		{"cancel wins over the timeout", `//tla:model
func model() { t, stop := context.WithTimeout(ctx, time.Second); stop(); if t.Err() == context.Canceled { x = 1 } }
//tla:invariant
func never() bool { return x == 0 }`, Invariant, "cancel a context"},
		{"one reason only", `//tla:model
func model() { t, stop := context.WithTimeout(ctx, time.Second); stop(); a := t.Err(); if a == nil || a != t.Err() { panic("changed") } }`, "", ""},
		{"a wrapped context starts nothing", `type mine struct { context.Context; id int }
//tla:model
func model() { child, _ := context.WithCancel(mine{ctx, 1}); if child.Err() != nil { panic("early") } }`, "", ""},
		{"a wrapped context passes cancellation on", `type mine struct { context.Context; id int }
//tla:model
func model() { child, _ := context.WithCancel(mine{ctx, 1}); go cancel(); <-child.Done() }`, "", ""},
		{"a context of another kind", `type mine struct { context.Context; done chan struct{} }
func (m mine) Done() <-chan struct{} { return m.done }
func (m mine) Err() error { return context.Canceled }
//tla:model
func model() { m := mine{context.Background(), make(chan struct{})}; child, _ := context.WithCancel(m); go func() { close(m.done) }(); <-child.Done() }`, "", ""},
		{"a context of another kind leaks its follower", `type mine struct { context.Context; done chan struct{} }
func (m mine) Done() <-chan struct{} { return m.done }
//tla:model
func model() { context.WithCancel(mine{context.Background(), make(chan struct{})}) }`, Deadlock, ""},
		{"nil parent", `//tla:model
func model() { context.WithCancel(nil) }`, Panic, "nil parent"},
		{"context in an invariant", `//tla:model
func model() { go func() { x = 1; cancel() }() }
//tla:invariant
func inOrder() bool { return ctx.Err() == nil || x == 1 }`, "", ""},
		{"uncomparable values", `type bad struct { f func() }
//tla:model
func model() { var a, b any = bad{}, bad{}; if a == b { x = 1 } }`, Panic, "uncomparable"},
		{"deferred nil function", `var f func()
//tla:model
func model() { defer f(); x = 1 }`, Panic, "nil pointer"},
		{"nil function in a goroutine", `var f func()
//tla:model
func model() { go f() }`, Panic, "nil pointer"},
		{"panic in init", `func init() { var p *int; x = *p }
//tla:model
func model() { y = x }`, Panic, "nil pointer"},
		{"goroutine from init races with the model", `func init() { go func() { x = 1 }() }
//tla:model
func model() { x = 2 }`, DataRace, "write x"},
		{"invariants do not hold during init", `func init() { x = 1; y = 1 }
//tla:model
func model() { x = 1 }
//tla:invariant
func same() bool { return x == y && x == 1 }`, "", ""},
		{"nil interface", `var e error
//tla:model
func model() { _ = e.Error() }`, Panic, "nil pointer"},
		{"nil function", `var f func()
//tla:model
func model() { f() }`, Panic, "nil pointer"},
		{"wrong type", `var v any = 1
//tla:model
func model() { _ = v.(bool) }`, Panic, "interface conversion"},
		{"race through an interface", `type box struct{ n int }
func (b *box) add() { b.n++ }
//tla:model
func model() { var i interface{ add() } = &box{}; go i.add(); i.add() }`, DataRace, "b.n"},
		{"hook called in init", `var hook = func() { x = 5 }
func init() { hook() }
//tla:model
func model() { if x == 5 { y = 1 } }
//tla:invariant
func never() bool { return y == 0 }`, Invariant, "write y"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			v := checkOne(t, writePackage(t, contextHeader+tt.body)).Violation
			var got Kind
			if v != nil {
				got = v.Kind
			}
			if got != tt.want {
				t.Fatalf("violation = %q, want %q (%+v)", got, tt.want, v)
			}
			if v == nil {
				return
			}
			var actions []string
			for _, s := range append(v.Steps, v.Pending...) {
				actions = append(actions, s.Action)
				if !strings.HasSuffix(s.Pos.Filename, "p.go") {
					t.Errorf("%q is reported at %s, outside the package", s.Action, s.Pos)
				}
			}
			if !strings.Contains(strings.Join(actions, "\n"), tt.text) {
				t.Errorf("the report does not mention %q: %q", tt.text, actions)
			}
		})
	}
}
