package check

import (
	"context"
	"strings"
	"testing"
	"time"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// Loops that go on forever while they look at the clock. A model of one can only be
// checked if it comes back to earlier states, although the time is always new.
func TestClockLoops(t *testing.T) {
	t.Parallel()
	const holds = "\n//tla:invariant\nfunc holds() bool { return x != 1 }\n"
	const cleaner = `type entry struct { expires time.Time }
var items = map[string]entry{}
func set(d time.Duration) { mu.Lock(); defer mu.Unlock(); items["a"] = entry{time.Now().Add(d)} }
func clean() { mu.Lock(); defer mu.Unlock(); now := time.Now(); for k, e := range items { if now.After(e.expires) { delete(items, k) } } }
func run(every time.Duration, stop chan bool) { t := time.NewTicker(every); defer t.Stop(); for { select { case <-t.C: clean(); case <-stop: return } } }
`
	const unixCleaner = `var items = map[string]int64{}
func set(d time.Duration) { mu.Lock(); defer mu.Unlock(); items["a"] = time.Now().Add(d).UnixNano() }
func clean() { mu.Lock(); defer mu.Unlock(); now := time.Now().UnixNano(); for k, e := range items { if e > 0 && now > e { delete(items, k) } } }
func run(every time.Duration, stop chan bool) { t := time.NewTicker(every); defer t.Stop(); for { select { case <-t.C: clean(); case <-stop: return } } }
`
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"a ticker that reads the clock", `//tla:model
func model() { t := time.NewTicker(time.Second); for range t.C { now := time.Now(); mu.Lock(); if now.IsZero() { x = 1 }; mu.Unlock() } }` + holds, "", ""},
		{"a cache", cleaner + `//tla:model
func model() { stop := make(chan bool); go run(time.Minute, stop); set(time.Minute); stop <- true }`, "", ""},
		{"a cache that is never stopped", cleaner + `//tla:model
func model() { go run(time.Minute, nil); set(2 * time.Minute) }`, "", ""},
		{"a cache that loses its entry", cleaner + `//tla:model
func model() { go run(time.Minute, nil); set(2 * time.Minute); mu.Lock(); if len(items) == 0 { x = 1 }; mu.Unlock() }` + holds, Invariant, ""},
		{"a cache with Unix times", unixCleaner + `//tla:model
func model() { go run(10*time.Minute, nil); set(5 * time.Minute) }`, "", ""},
		{"a cache with Unix times that loses its entry", unixCleaner + `//tla:model
func model() { go run(10*time.Minute, nil); set(5 * time.Minute); mu.Lock(); if len(items) == 0 { x = 1 }; mu.Unlock() }` + holds, Invariant, ""},
		{"a cache whose entries can last forever", cleaner + `const forever time.Duration = -1
func add(d time.Duration) { if d != forever { set(d) } }
//tla:model
func model() { go run(time.Minute, nil); add(time.Minute) }`, "", ""},
		{"Unix seconds", `var last int64
//tla:model
func model() { for { time.Sleep(time.Second); now := time.Now().Unix(); mu.Lock(); if now < last { x = 1 }; last = now; mu.Unlock() } }` + holds, "", ""},
		{"latest Unix seconds", `var last int64
//tla:model
func model() { for { time.Sleep(time.Second); now := time.Now().Unix(); mu.Lock(); last = max(last, now); if last != now { x = 1 }; mu.Unlock() } }` + holds, "", ""},
		{"Unix seconds that go on", `var last atomic.Int64
//tla:model
func model() { last.Store(time.Now().Unix()); for range time.Tick(time.Second) { now := time.Now().Unix(); if now-last.Swap(now) == 2 { x = 1 } } }` + holds, Invariant, ""},
		{"an interface with a Unix time", `var last any = int64(0)
//tla:model
func model() { for range time.Tick(time.Second) { now := time.Now().UnixNano(); mu.Lock(); if now < last.(int64) { x = 1 }; last = now; mu.Unlock() } }` + holds, "", ""},
		{"many ticks since the start", `//tla:model
func model() { start := time.Now(); t := time.NewTicker(time.Second); for range t.C { if time.Since(start) > 5*time.Second { mu.Lock(); x = 1; mu.Unlock() } } }` + holds, Invariant, ""},
		{"two times far apart", `var a, b time.Time
//tla:model
func model() { a = time.Now(); for range time.Tick(time.Second) { b = time.Now(); if b.Sub(a) == 4*time.Second { x = 1 } } }` + holds, Invariant, ""},
		{"two times never so close", `var a, b time.Time
//tla:model
func model() { for range time.Tick(time.Second) { a = b; b = time.Now(); if b.Before(a) { x = 1 } } }` + holds, "", ""},
		{"a schedule", `//tla:model
func model() { for { next := time.Now().Add(time.Minute); if d := time.Until(next); d > time.Minute { x = 1 }; time.Sleep(time.Until(next)) } }` + holds, "", ""},
		{"times in a channel", `//tla:model
func model() { c := make(chan time.Time, 1); go func() { for range time.Tick(time.Second) { c <- time.Now() } }(); var last time.Time; for at := range c { if at.Before(last) { x = 1 }; last = at } }` + holds, "", ""},
		{"times in a slice", `//tla:model
func model() { at := make([]time.Time, 2); for i := 0; ; i = 1 - i { time.Sleep(time.Second); now := time.Now(); if now.Before(at[i]) { x = 1 }; at[i] = now } }` + holds, "", ""},
		{"a time in a deferred call", `func log(at time.Time) { mu.Lock(); if time.Now().Before(at) { x = 1 }; mu.Unlock() }
func work() { defer log(time.Now()); mu.Lock(); mu.Unlock() }
//tla:model
func model() { for range time.Tick(time.Second) { work() } }` + holds, "", ""},
		{"a slow request", `func work() { start := time.Now(); mu.Lock(); mu.Unlock(); if time.Since(start) >= 3*time.Second { x = 1 } }
//tla:model
func model() { for range time.Tick(time.Second) { work() } }` + holds, Invariant, ""},
		{"a heartbeat that is late", `var beat time.Time
//tla:model
func model() { beat = time.Now(); go func() { for range time.Tick(time.Second) { mu.Lock(); beat = time.Now(); mu.Unlock() } }(); for range time.Tick(3 * time.Second) { mu.Lock(); if time.Since(beat) > 9*time.Second { x = 1 }; mu.Unlock() } }` + holds, Invariant, ""},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := strings.Replace(timeHeader, `import (`, `import ("sync/atomic"; `, 1) + "var _ atomic.Int32\nvar _ = time.Second\n" + tt.body + "\n"
			ctx, cancel := context.WithTimeout(t.Context(), 40*time.Second)
			defer cancel()
			res, err := Check(ctx, writeModule(t, src, nil), Options{Jar: tlcJar(t)})
			if err != nil {
				t.Fatal(err)
			}
			expect(t, res[0], tt.want, tt.text)
		})
	}
}

// After a pause of two or of five seconds, a program can only tell which it was by a
// time from before. So if states are the same but for such a time, wherever it is,
// they must not count as one.
func TestTimesAreRemembered(t *testing.T) {
	t.Parallel()
	const start, five = "time.Now()", "5*time.Second"
	tests := []struct{ name, decls, before, after string }{
		{"variable", "var at time.Time", "at = " + start, "time.Since(at) == " + five},
		{"local", "", "at := " + start, "time.Since(at) == " + five},
		{"struct", "type s struct { n int; at time.Time }", "p := &s{1, " + start + "}", "time.Since(p.at) == " + five},
		{"local struct", "type s struct { n int; at time.Time }", "v := s{1, " + start + "}", "time.Since(v.at) == " + five},
		{"array", "var at [3]time.Time", "at[1] = " + start, "time.Since(at[1]) == " + five},
		{"slice", "", "at := make([]time.Time, 2, 3); at[1] = " + start, "time.Since(at[1]) == " + five},
		{"slice of some length", "", "n := 2; at := make([]time.Time, n); at[1] = " + start, "time.Since(at[1]) == " + five},
		{"grown slice", "var at []time.Time", "at = append(at, time.Time{}, " + start + ")", "time.Since(at[1]) == " + five},
		{"slice of structs", "type s struct { n int; at time.Time }", "v := make([]s, 1); v = append(v, s{2, " + start + "})", "time.Since(v[1].at) == " + five},
		{"map", "var at = map[string]time.Time{}", `at["a"] = ` + start, `time.Since(at["a"]) == ` + five},
		{"map of structs", "type s struct { n int; at time.Time }", `at := map[int]s{1: {1, ` + start + `}}`, `time.Since(at[1].at) == ` + five},
		{"channel", "", "at := make(chan time.Time, 1); at <- " + start, "time.Since(<-at) == " + five},
		{"tick", "", "at := <-time.After(time.Second)", "time.Since(at) == " + five},
		{"captured", "", "at := " + start + "; f := func() bool { return time.Since(at) == " + five + " }", "f()"},
		{"timer", "", "at := time.NewTimer(5*time.Second); a := time.Now()", "time.Since(a) == 2*time.Second && func() bool { <-at.C; return time.Since(a) == 7*time.Second }()"},
		{"Unix time", "var at int64", "at = time.Now().UnixNano()", "time.Now().UnixNano()-at == 5e9"},
		{"Unix seconds", "var at int64", "at = time.Now().Unix()", "time.Now().Unix()-at == 5"},
		{"local Unix time", "", "at := uint64(time.Now().UnixMilli())", "uint64(time.Now().UnixMilli())-at == 5000"},
		{"atomic Unix time", "var at atomic.Int64", "at.Store(time.Now().Unix())", "time.Now().Unix()-at.Load() == 5"},
		{"Unix time in an interface", "var at any", "at = time.Now().Unix()", "time.Now().Unix()-at.(int64) == 5"},
		{"Unix time in a sync.Map", "var at sync.Map", "at.Store(1, time.Now().Unix())", "func() bool { v, ok := at.Load(1); return ok && time.Now().Unix()-v.(int64) == 5 }()"},
		{"Unix time in a pool", "var at sync.Pool", "at.Put(time.Now().Unix())", "func() bool { v, ok := at.Get().(int64); return ok && time.Now().Unix()-v == 5 }()"},
		{"Unix time in a context", "type key struct{}", "at := context.WithValue(context.Background(), key{}, time.Now().Unix())", "time.Now().Unix()-at.Value(key{}).(int64) == 5"},
		{"Unix time as a key", "", "at := map[int64]bool{time.Now().Unix(): true}", "at[time.Now().Unix()-5]"},
		{"part of a second", "", "at := time.Now().Unix(); time.Sleep(500*time.Millisecond)", "time.Now().Unix()-at == 5"},
		{"remainder of a Unix time", "", "", "time.Now().Unix()%1000 == 5"},
		{"short Unix time", "", "at := uint16(time.Now().Unix())", "uint16(time.Now().Unix())-at == 5"},
		{"Unix time as a duration", "", "at := time.Duration(time.Now().UnixNano())", "time.Duration(time.Now().UnixNano())-at == " + five},
		{"since a fixed moment", "", "at := time.Now().Sub(time.Unix(0, 0))", "time.Now().Sub(time.Unix(0, 0))-at == " + five},
		{"a fixed moment", "", "", "time.Now().Equal(time.Unix(1700000005, 0))"},
		{"a fixed moment besides Unix times", "", "at := time.Now().UnixNano()", "time.Now().UnixNano() > at && time.Now().After(time.Unix(1700000000, 0).Add(4*time.Second))"},
		{"a fixed moment in a variable", "var from int64 = 1700000005", "", "time.Now().Equal(time.Unix(from, 0))"},
		{"a fixed Unix time", "", "", "time.Now().Unix() == 1700000005"},
		{"deadline", "", "ctx, stop := context.WithTimeout(context.Background(), time.Minute); defer stop()", "func() bool { at, _ := ctx.Deadline(); return time.Until(at) == 55*time.Second }()"},
		{"later Unix time", "", "at := max(time.Now().Unix(), 5)", "time.Now().Unix()-at == 5"},
		{"later of two Unix times", "", "at := time.Now().Unix(); time.Sleep(time.Second); at = max(at, time.Now().Unix())", "time.Now().Unix()-at == 5"},
		{"earlier of two Unix times", "", "at := time.Now().Unix()", "min(time.Now().Unix(), at+9)-at == 5"},
		{"longest gap", "", "at := " + start, "max(time.Since(at), time.Second) == " + five},
		{"longest Unix gap", "", "at := time.Now().Unix()", "max(time.Now().Unix()-at, 0) == 5"},
		{"text of a Unix time", "", "", `fmt.Sprintf("%d", time.Now().Unix()) == "1700000005"`},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport (\"context\"; \"fmt\"; \"sync\"; \"sync/atomic\"; \"time\")\n\nvar _, _, _ = fmt.Sprint, atomic.AddInt32, context.Background\nvar _ sync.Mutex\nvar x int\n" + tt.decls + `
//tla:model
func model() {
	` + tt.before + `
	ready := make(chan bool); close(ready)
	select { case <-ready: time.Sleep(2*time.Second); case <-ready: time.Sleep(5*time.Second) }
	<-ready
	if ` + tt.after + ` { x = 1 }
}
//tla:invariant
func zero() bool { return x == 0 }
`
			expect(t, checkOne(t, writeModule(t, src, nil)), Invariant, "")
		})
	}
}

// A deferred call keeps its arguments until it runs.
func TestDeferredTimesAreRemembered(t *testing.T) {
	shard.Parallel(t)
	expect(t, checkOne(t, writeModule(t, `package p

import "time"

var x int

func since(n int, at time.Time) { if time.Since(at) == 5*time.Second { x = 1 } }

//tla:model
func model() {
	defer since(1, time.Now())
	c := make(chan bool); close(c)
	select { case <-c: time.Sleep(2*time.Second); case <-c: time.Sleep(5*time.Second) }
	<-c
}

//tla:invariant
func zero() bool { return x == 0 }
`, nil)), Invariant, "")
}

// After any number of seconds, a program can tell how many there were in more ways
// than by comparing with the durations in it. Then states that differ in it must
// not count as one, even if it is long.
func TestLongTimesAreRemembered(t *testing.T) {
	t.Parallel()
	const six = "n := 0; for range 6 { n++ }; "
	tests := []struct{ name, decls, before, after string }{
		{"as an integer", "", "at := time.Now()", "if int64(time.Since(at)) == 6e9 { x = 1 }"},
		{"in milliseconds", "", "at := time.Now()", "if time.Since(at).Milliseconds() == 6000 { x = 1 }"},
		{"divided", "", "at := time.Now()", "if time.Since(at)/time.Second == 6 { x = 1 }"},
		{"kept", "", "at := time.Now()", "d := time.Since(at); b := time.Now(); for range 6 { time.Sleep(time.Second) }; if d == time.Since(b) { x = 1 }"},
		{"returned", "func age(t time.Time) time.Duration { return time.Since(t) }", "at := time.Now()", "d := time.Duration(0); for range 6 { d += time.Second }; if age(at) == d { x = 1 }"},
		{"counted by adding", "", "at := time.Now()", "now := time.Now(); n := 0; for at.Before(now) { at = at.Add(time.Second); n++ }; if n == 6 { x = 1 }"},
		{"against a sum", "", "at := time.Now()", "d := time.Duration(0); for range 6 { d += time.Second }; if time.Since(at) == d { x = 1 }"},
		{"against a product", "", "at := time.Now()", six + "if time.Since(at) == time.Duration(n)*time.Second { x = 1 }"},
		{"Unix time that grows", "", "at := time.Now().Unix()", "for range 6 { at++ }; if at == time.Now().Unix() { x = 1 }"},
		{"Unix times against a count", "", "at := time.Now().Unix()", six + "if time.Now().Unix()-at == int64(n) { x = 1 }"},
		{"Unix time plus a count", "", "at := time.Now().Unix()", six + "if at+int64(n) == time.Now().Unix() { x = 1 }"},
		{"Unix time minus a count", "", "at := time.Now().Unix()", six + "if at == time.Now().Unix()-int64(n) { x = 1 }"},
		{"by a ticker that is late, 1", "", "t := time.NewTicker(4*time.Second)", "for range 30 { time.Sleep(time.Second) }; <-ready; b := time.Now(); <-t.C; <-t.C; if at := <-t.C; at.Sub(b) == time.Second { x = 1 }"},
		{"by a ticker that is late, 2", "", "t := time.NewTicker(4*time.Second)", "for range 30 { time.Sleep(time.Second) }; <-ready; b := time.Now(); <-t.C; <-t.C; if at := <-t.C; at.Sub(b) == 2*time.Second { x = 1 }"},
		{"by a ticker that is late, 3", "", "t := time.NewTicker(4*time.Second)", "for range 30 { time.Sleep(time.Second) }; <-ready; b := time.Now(); <-t.C; <-t.C; if at := <-t.C; at.Sub(b) == 3*time.Second { x = 1 }"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport \"time\"\n\nvar x int\n" + tt.decls + `
//tla:model
func model() {
	ready := make(chan bool); close(ready)
	` + tt.before + `
	for more := true; more; { select { case <-ready: time.Sleep(time.Second); case <-ready: more = false } }
	` + tt.after + `
}
//tla:invariant
func zero() bool { return x == 0 }
`
			expect(t, checkOne(t, writeModule(t, src, nil)), Invariant, "")
		})
	}
}

// Whether a second of Unix time passes depends on when the current one began.
func TestUnixSecondsBegin(t *testing.T) {
	shard.Parallel(t)
	expect(t, checkOne(t, writeModule(t, `package p

import "time"

var x int

//tla:model
func model() {
	c := make(chan bool); close(c)
	select { case <-c: time.Sleep(600*time.Millisecond); case <-c: time.Sleep(50*time.Millisecond) }
	<-c
	at := time.Now().Unix()
	time.Sleep(900*time.Millisecond)
	if time.Now().Unix() == at { x = 1 }
}

//tla:invariant
func zero() bool { return x == 0 }
`, nil)), Invariant, "")
}
