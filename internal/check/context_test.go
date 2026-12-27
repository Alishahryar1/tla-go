package check

import (
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

const contextPrograms = `
type ctxKey struct{}
var errFull, errOther = errors.New("full"), errors.New("other")
func bits(bs ...bool) (n int) { for _, b := range bs { n *= 2; if b { n++ } }; return n }
func causes() int {
	ctx, cancel := context.WithCancelCause(context.Background())
	child, stop := context.WithCancel(context.WithValue(ctx, ctxKey{}, 1))
	defer stop()
	before := context.Cause(ctx) == nil && context.Cause(child) == nil
	cancel(errFull)
	cancel(errOther)
	late, stopLate := context.WithCancel(ctx)
	defer stopLate()
	return bits(before, context.Cause(ctx) == errFull, ctx.Err() == context.Canceled, context.Cause(child) == errFull,
		child.Err() == context.Canceled, context.Cause(late) == errFull)
}
func causeOfChild() int {
	ctx, cancel := context.WithCancelCause(context.Background())
	child, stop := context.WithCancelCause(ctx)
	stop(errOther)
	cancel(nil)
	return bits(context.Cause(child) == errOther, context.Cause(ctx) == context.Canceled, context.Cause(context.TODO()) == nil)
}
func causeOfTimeout() int {
	a, stopA := context.WithTimeoutCause(context.Background(), time.Millisecond, errFull)
	defer stopA()
	b, stopB := context.WithTimeout(context.Background(), 0)
	defer stopB()
	c, stopC := context.WithTimeoutCause(context.Background(), time.Hour, errFull)
	stopC()
	<-a.Done()
	return bits(a.Err() == context.DeadlineExceeded, context.Cause(a) == errFull, context.Cause(b) == context.DeadlineExceeded,
		(context.Cause(c) == context.Canceled) == (c.Err() == context.Canceled))
}
type wrapped struct { context.Context }
func (wrapped) Err() error { return errOther }
func causeOfWrapped() int {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	full, cancelFull := context.WithCancelCause(context.Background())
	cancelFull(errFull)
	return bits(context.Cause(wrapped{ctx}) == context.Canceled, context.Cause(wrapped{full}) == errFull,
		context.Cause(wrapped{context.WithoutCancel(full)}) == errOther)
}
func withoutCancel() int {
	ctx, cancel := context.WithCancel(context.WithValue(context.Background(), ctxKey{}, 3))
	free := context.WithoutCancel(ctx)
	child, stop := context.WithCancel(free)
	cancel()
	a := bits(free.Err() == nil, free.Done() == nil, context.Cause(free) == nil, child.Err() == nil)
	stop()
	return a*100 + bits(child.Err() != nil, free.Err() == nil)*10 + free.Value(ctxKey{}).(int)
}
func afterFuncRuns() int {
	ctx, cancel := context.WithCancel(context.Background())
	done := make(chan int)
	stop := context.AfterFunc(ctx, func() { done <- 4 })
	cancel()
	n := <-done
	return n*10 + bits(stop(), stop())
}
func afterFuncStopped() int {
	n := 0
	ctx, cancel := context.WithCancel(context.Background())
	stop := context.AfterFunc(ctx, func() { n = 1 })
	a, b := stop(), stop()
	cancel()
	return bits(a, b)*10 + n
}
func afterFuncLate() int {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	done := make(chan int)
	stop := context.AfterFunc(ctx, func() { done <- 7 })
	return <-done*10 + bits(stop())
}
`

const deadlinePrograms = `
type ctxKey struct{}
var errFull = errors.New("full")
func bits(bs ...bool) (n int) { for _, b := range bs { n *= 2; if b { n++ } }; return n }
func deadlinePasses() int {
	at := time.Now().Add(20 * time.Millisecond)
	ctx, cancel := context.WithDeadline(context.Background(), at)
	defer cancel()
	d, ok := ctx.Deadline()
	early := ctx.Err() == nil
	<-ctx.Done()
	return bits(ok, d.Equal(at), early || !time.Now().Before(at), ctx.Err() == context.DeadlineExceeded, !time.Now().Before(d))
}
func pastDeadline() int {
	ctx, cancel := context.WithDeadlineCause(context.Background(), time.Now().Add(-time.Second), errFull)
	defer cancel()
	zero, stop := context.WithDeadline(context.Background(), time.Time{})
	defer stop()
	d, ok := zero.Deadline()
	old, stopOld := context.WithDeadline(context.Background(), time.Time{}.Add(time.Hour))
	defer stopOld()
	return bits(old.Err() == context.DeadlineExceeded, ctx.Err() == context.DeadlineExceeded, context.Cause(ctx) == errFull, zero.Err() == context.DeadlineExceeded, ok, d.IsZero())
}
func longerThanParent() int {
	outer, stop := context.WithTimeout(context.Background(), time.Hour)
	defer stop()
	longer, stopLonger := context.WithTimeout(outer, 2 * time.Hour)
	defer stopLonger()
	a, okA := outer.Deadline()
	b, okB := longer.Deadline()
	return bits(okA, okB, a.Equal(b))
}
func shorterThanParent() int {
	outer, stop := context.WithTimeout(context.Background(), time.Hour)
	defer stop()
	shorter, stopShorter := context.WithTimeout(context.WithValue(outer, ctxKey{}, 1), time.Minute)
	defer stopShorter()
	a, _ := outer.Deadline()
	b, ok := shorter.Deadline()
	return bits(ok, !b.After(a))
}
func inheritedDeadline() int {
	outer, stop := context.WithTimeout(context.Background(), time.Hour)
	defer stop()
	inner, stopInner := context.WithCancel(context.WithValue(outer, ctxKey{}, 1))
	defer stopInner()
	a, _ := outer.Deadline()
	b, ok := inner.Deadline()
	return bits(ok, a.Equal(b))
}
func noDeadline() int {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	timed, stop := context.WithTimeout(ctx, time.Hour)
	defer stop()
	a, okA := ctx.Deadline()
	b, okB := context.WithoutCancel(timed).Deadline()
	_, okC := context.TODO().Deadline()
	return bits(okA, okB, okC, a.IsZero(), b.IsZero())
}
func deadlineLeft() int {
	ctx, cancel := context.WithTimeout(context.Background(), time.Hour)
	defer cancel()
	var c interface { Deadline() (time.Time, bool) } = ctx
	d, ok := c.Deadline()
	return bits(ok, time.Until(d) <= time.Hour)
}
`

func TestContextSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, contextPrograms, []string{"causes", "causeOfChild", "causeOfTimeout", "causeOfWrapped", "withoutCancel",
		"afterFuncRuns", "afterFuncStopped", "afterFuncLate"})
}

func TestDeadlinesSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, deadlinePrograms, []string{"deadlinePasses", "pastDeadline", "longerThanParent", "shorterThanParent", "inheritedDeadline", "noDeadline", "deadlineLeft"})
}

func TestMoreContextRules(t *testing.T) {
	t.Parallel()
	const second = "ctx, stop := context.WithTimeout(context.Background(), time.Second); defer stop(); d, _ := ctx.Deadline(); "
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"either cause", `var a, b = errors.New("a"), errors.New("b")
//tla:model
func model() { ctx, cancel := context.WithCancelCause(context.Background()); go cancel(a); cancel(b); if context.Cause(ctx) == a { x = 1 } }` + neverHolds, Invariant, "cancel a context"},
		{"a cause comes with the end", `var a = errors.New("a")
//tla:model
func model() { ctx, cancel := context.WithCancelCause(context.Background()); go cancel(a); <-ctx.Done(); if context.Cause(ctx) != a { x = 1 } }` + neverHolds, "", ""},
		{"runs or is stopped", `//tla:model
func model() {
	ctx, cancel := context.WithCancel(context.Background())
	ran := make(chan bool, 1)
	stop := context.AfterFunc(ctx, func() { ran <- true })
	go cancel()
	if !stop() { <-ran } else if len(ran) > 0 { x = 1 }
}` + neverHolds, "", ""},
		{"stop can be too late", `//tla:model
func model() { ctx, cancel := context.WithCancel(context.Background()); stop := context.AfterFunc(ctx, func() {}); go cancel(); if !stop() { x = 1 } }` + neverHolds, Invariant, ""},
		{"runs on its own", `//tla:model
func model() { ctx, cancel := context.WithCancel(context.Background()); context.AfterFunc(ctx, func() { x = 2 }); cancel(); x = 3 }`, DataRace, "write x"},
		{"not before the deadline", `//tla:model
func model() { ` + second + `<-ctx.Done(); if time.Now().Before(d) { x = 1 } }` + neverHolds, "", ""},
		{"some of the time has passed", `//tla:model
func model() { ` + second + `if time.Until(d) < time.Second { x = 1 } }` + neverHolds, Invariant, "read the clock"},
		{"the deadline counts from the call", `//tla:model
func model() { a := time.Now(); ` + second + `if d.Sub(a) > time.Second { x = 1 } }` + neverHolds, Invariant, "read the clock"},
		{"the deadline is not too early", `//tla:model
func model() { a := time.Now(); ` + second + `if d.Sub(a) < time.Second { x = 1 } }` + neverHolds, "", ""},
		{"the parent ends first", `//tla:model
func model() { ` + second + `_ = d; child, stop2 := context.WithTimeout(ctx, time.Minute); defer stop2(); <-child.Done(); if ctx.Err() == nil { x = 1 } }` + neverHolds, "", ""},
		{"the child ends first", `//tla:model
func model() { ` + second + `_ = d; child, stop2 := context.WithTimeout(ctx, time.Millisecond); defer stop2(); <-child.Done(); if ctx.Err() == nil { x = 1 } }` + neverHolds, Invariant, "timeout of a context"},
		{"a deadline in the future", `//tla:model
func model() { at := time.Now().Add(time.Second); ctx, stop := context.WithDeadline(context.Background(), at); defer stop(); if ctx.Err() != nil && time.Now().Before(at) { x = 1 } }` + neverHolds, "", ""},
		{"a deadline that has passed already", `//tla:model
func model() { at := time.Now().Add(time.Second); ctx, stop := context.WithDeadline(context.Background(), at); defer stop(); if ctx.Err() != nil { x = 1 } }` + neverHolds, Invariant, ""},
		{"the timer can be late", `//tla:model
func model() { ` + second + `b := time.Now(); e := time.Now(); if d.Sub(b) < time.Second && b.Before(d) && !e.Before(d) && e.Sub(b) < time.Second && ctx.Err() == nil { x = 1 } }` + neverHolds, Invariant, ""},
		{"free of its parent", `//tla:model
func model() { ctx, cancel := context.WithCancel(context.Background()); cancel(); <-context.WithoutCancel(ctx).Done() }`, Deadlock, "receive from"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := strings.Replace(timeHeader, `import (`, `import ("context"; "errors"; `, 1) + "var _, _ = context.Background, errors.New\nvar _ = time.Second\n" + tt.body
			expect(t, checkOne(t, writePackage(t, src+"\n")), tt.want, tt.text)
		})
	}
}
