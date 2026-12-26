package check

import (
	"errors"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// These functions run both as Go code and as models. Their results do not
// depend on how long anything takes.
const clockPrograms = `
func moments() (n int) {
	a := time.Now()
	b := time.Now()
	if !b.Before(a) && b.Sub(a) >= 0 && a.Sub(b) <= 0 && a.Compare(b) <= 0 { n = 1 }
	c := a.Add(time.Hour)
	if c.After(a) && a.Before(c) && !c.Equal(a) && c.Compare(a) == 1 && c.Sub(a) == time.Hour { n += 2 }
	if c.Add(-time.Hour).Equal(a) && a.Compare(a) == 0 && a.Sub(c) == -time.Hour { n += 4 }
	if time.Since(a) >= 0 && time.Until(a) <= 0 && time.Until(c) <= time.Hour && time.Since(c) >= -time.Hour { n += 8 }
	if a.UTC().Equal(a) && a.Local().Equal(a) { n += 16 }
	return n
}
type event struct { at time.Time; n int }
func zeroTimes() (n int) {
	var none time.Time
	now := time.Now()
	if none.IsZero() && !now.IsZero() && none.Before(now) && now.After(none) && none.Compare(now) == -1 { n = 1 }
	if none.Equal(time.Time{}) && none.Sub(none) == 0 && !none.Add(1).IsZero() && none.Add(1).Before(now) { n += 2 }
	if now.Sub(none) > 1000*time.Hour && none.Sub(now) < -1000*time.Hour && time.Since(none) > time.Hour && time.Until(none) < 0 { n += 4 }
	e := event{n: 1}
	if e.at.IsZero() { n += 8 }
	e.at = now
	es := append([]event{{}}, e)
	if es[0].at.IsZero() && es[1].at.Equal(now) && len(es) == 2 { n += 16 }
	m := map[int]time.Time{1: now}
	if m[1].Equal(now) && m[2].IsZero() { n += 32 }
	p := &e.at
	if p.Equal(now) && !p.IsZero() { n += 64 }
	return n
}
type stamped struct { time.Time }
func clockValues() (n int) {
	clock := time.Now
	a := stamped{clock()}
	if !a.IsZero() && !clock().Before(a.Time) { n = 1 }
	later := a.Add
	if later(time.Second).After(a.Time) { n += 2 }
	return n
}
func sleeping() int {
	start := time.Now()
	time.Sleep(2 * time.Millisecond)
	if time.Since(start) >= 2*time.Millisecond { return 1 }
	return 0
}
func timerValue() int {
	start := time.Now()
	at := <-time.After(3 * time.Millisecond)
	if !at.IsZero() && time.Since(start) >= 3*time.Millisecond && !time.Now().Before(at) { return 1 }
	return 0
}
func ticks() (n int) {
	start := time.Now()
	t := time.NewTicker(time.Millisecond)
	<-t.C; <-t.C
	if time.Since(start) >= 2*time.Millisecond { n = 1 }
	t.Reset(3 * time.Millisecond)
	start = time.Now()
	<-t.C
	if time.Since(start) > 0 { n += 2 }
	t.Stop()
	return n
}
func resetAfterFunc() int {
	done := make(chan bool)
	start := time.Now()
	f := time.AfterFunc(time.Hour, func() { done <- time.Since(start) >= time.Millisecond })
	f.Reset(time.Millisecond)
	if <-done { return 1 }
	return 0
}
func contextTimeout() int {
	start := time.Now()
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Millisecond)
	defer cancel()
	<-ctx.Done()
	if time.Since(start) >= 2*time.Millisecond { return 1 }
	return 0
}
func longTimer() int {
	start := time.Now()
	t := time.NewTimer(1<<63 - 1)
	if t.Stop() && time.Since(start) >= 0 { return 1 }
	return 0
}
func waitForDeadline() int {
	deadline := time.Now().Add(time.Millisecond)
	for time.Now().Before(deadline) { }
	return 1
}
`

func TestClockSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, clockPrograms, []string{"moments", "zeroTimes", "clockValues", "sleeping", "timerValue", "ticks",
		"resetAfterFunc", "contextTimeout", "longTimer", "waitForDeadline"})
}

func TestClockRules(t *testing.T) {
	t.Parallel()
	const cache = `type entry struct { expires time.Time; ok bool }
var ttl = 5 * time.Minute
var e entry
func put() { mu.Lock(); defer mu.Unlock(); e = entry{time.Now().Add(ttl), true} }
func get() bool { mu.Lock(); defer mu.Unlock(); return e.ok && !time.Now().After(e.expires) }
`
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"a deadline can pass", cache + `//tla:model
func model() { put(); if !get() { x = 1 } }` + neverHolds, Invariant, "read the clock: start+5m0.000000001s"},
		{"a deadline can still be ahead", cache + `//tla:model
func model() { put(); if get() { x = 1 } }` + neverHolds, Invariant, "read the clock: start"},
		{"checked twice", cache + `//tla:model
func model() { put(); if get() && !get() { x = 1 } }` + neverHolds, Invariant, "read the clock"},
		{"the clock does not go back", cache + `//tla:model
func model() { put(); if !get() && get() { x = 1 } }` + neverHolds, "", ""},
		{"exactly at a deadline", `//tla:model
func model() { d := time.Now().Add(time.Second); now := time.Now(); if !now.Before(d) && !now.After(d) { x = 1 } }` + neverHolds, Invariant, "start+1s"},
		{"longer than a limit", `var last time.Time
//tla:model
func model() { last = time.Now(); if time.Since(last) > time.Minute { x = 1 } }` + neverHolds, Invariant, "start+1m0.000000001s"},
		{"longer than a limit that is worked out", `var last time.Time
var minutes = 3
//tla:model
func model() { limit := time.Duration(minutes) * time.Minute; last = time.Now(); if time.Since(last) > limit { x = 1 } }` + neverHolds, Invariant, "start+3m0.000000001s"},
		{"longer than a limit, twice", `//tla:model
func model() { a := time.Now(); long := time.Since(a) > time.Minute; b := time.Now(); if long && time.Since(b) > time.Hour && b.Sub(a) < time.Hour { x = 1 } }` + neverHolds, Invariant, ""},
		{"older than a cutoff", `var last time.Time
//tla:model
func model() { last = time.Now(); cutoff := time.Now().Add(-time.Minute); if last.Before(cutoff) { x = 1 } }` + neverHolds, Invariant, "start+1m0.000000001s"},
		{"exactly a limit", `//tla:model
func model() { last := time.Now(); if time.Since(last) == time.Minute { x = 1 } }` + neverHolds, Invariant, "start+1m0s"},
		{"between two deadlines", `//tla:model
func model() { a := time.Now().Add(time.Second); b := time.Now().Add(time.Minute); now := time.Now(); if now.After(a) && now.Before(b) { x = 1 } }` + neverHolds, Invariant, ""},
		{"the same moment twice", `//tla:model
func model() { a := time.Now(); b := time.Now(); x = 6 / int(b.Sub(a)) }`, Panic, "integer divide by zero"},
		{"a later moment", `//tla:model
func model() { a := time.Now(); if time.Now().After(a) { x = 1 } }` + neverHolds, Invariant, "start+1ns"},
		{"a moment before the last", `//tla:model
func model() { go func() { t := time.Now(); mu.Lock(); if at.After(t) { x = 1 }; at = t; mu.Unlock() }(); t := time.Now(); mu.Lock(); if at.After(t) { x = 1 }; at = t; mu.Unlock() }
var at time.Time` + neverHolds, Invariant, "start+1ns"},
		{"read while holding a lock", `var at time.Time
func set() { mu.Lock(); defer mu.Unlock(); t := time.Now(); if at.After(t) { x = 1 }; at = t }
//tla:model
func model() { go set(); set() }` + neverHolds, "", ""},
		{"a sleep lasts long enough", `//tla:model
func model() { t := time.Now(); time.Sleep(time.Second); if time.Since(t) < time.Second { x = 1 } }` + neverHolds, "", ""},
		{"sleeps at the same time", `//tla:model
func model() { d := make(chan bool); t := time.Now(); go func() { time.Sleep(time.Second); d <- true }(); time.Sleep(time.Second); <-d; if time.Since(t) == time.Second { x = 1 } }` + neverHolds, Invariant, "start+1s"},
		{"a timeout does not come early", `//tla:model
func model() { t := time.Now(); select { case <-time.After(time.Second): if time.Since(t) < time.Second { x = 1 }; case <-c: } }` + neverHolds, "", ""},
		{"exactly at a deadline that is worked out", `var ttl = time.Minute
//tla:model
func model() { d := time.Now().Add(ttl / 7); if time.Now().Equal(d) { x = 1 } }` + neverHolds, Invariant, "start+8.571428571s"},
		{"a late timer does not turn the clock back", `//tla:model
func model() { r := time.NewTimer(time.Second); t := time.Now(); <-r.C; if time.Now().Before(t) { x = 1 } }` + neverHolds, "", ""},
		{"a reset timer lasts its new time", `//tla:model
func model() { t := time.Now(); r := time.NewTimer(time.Second); r.Reset(time.Minute); <-r.C; if time.Since(t) < time.Minute { x = 1 } }` + neverHolds, "", ""},
		{"a reset ticker ticks at its new pace", `//tla:model
func model() { r := time.NewTicker(time.Hour); r.Reset(time.Second); t := time.Now(); <-r.C; <-r.C; if d := time.Since(t); d > time.Second && d <= 2*time.Second { x = 1 } }` + neverHolds, Invariant, ""},
		{"a context does not time out early", `//tla:model
func model() { t := time.Now(); ctx, stop := context.WithTimeout(context.Background(), time.Second); defer stop(); <-ctx.Done(); if time.Since(t) < time.Second { x = 1 } }` + neverHolds, "", ""},
		{"a race on a time", `var at time.Time
//tla:model
func model() { go func() { at = time.Now() }(); at = time.Now() }`, DataRace, "write at"},
		{"polling until a deadline", `//tla:model
func model() { end := time.Now().Add(time.Second); for !time.Now().After(end) { mu.Lock(); x = 1 - x; mu.Unlock() } }`, "", ""},
		{"compared in an invariant", `var from, to time.Time
//tla:model
func model() { t := time.Now(); mu.Lock(); from, to = t, t.Add(time.Second); mu.Unlock() }
//tla:invariant
func short() bool { return to.IsZero() || to.Sub(from) <= time.Second && !to.Add(1).Before(from) }`, "", ""},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := strings.Replace(timeHeader, `import (`, `import ("context"; `, 1) + "var _ = context.Background\nvar _ = time.Second\n" + tt.body
			expect(t, checkOne(t, writeModule(t, src, nil)), tt.want, tt.text)
		})
	}
}

// A model that does not use points in time has no clock among its states.
func TestClockOnlyIfUsed(t *testing.T) {
	shard.Parallel(t)
	states := func(rest string) int {
		src := timeHeader + `//tla:model
func model() {
	` + rest + `
	go func() { time.Sleep(time.Second); mu.Lock(); x++; mu.Unlock() }()
	t := time.NewTicker(time.Minute)
	<-t.C; <-t.C
	t.Stop()
}`
		return checkOne(t, writeModule(t, src, nil)).States
	}
	without, with := states(""), states("_ = time.Now()")
	if without > 200 || with <= without {
		t.Errorf("%d states without the clock and %d with it", without, with)
	}
}

func TestClockErrors(t *testing.T) {
	t.Parallel()
	tests := []struct{ name, body, want string }{
		{"in an invariant", `x = 1 }
//tla:invariant
func recent() bool { return time.Since(time.Time{}) > 0`, "an invariant that does more than read variables"},
		{"the date", `x = time.Now().Year()`, "Time).Year"},
		{"seconds since 1970", `if time.Now().Unix() > 0 { x = 1 }`, "Time).Unix"},
		{"a fixed time", `if time.Now().After(time.Unix(5, 0)) { x = 1 }`, "time.Unix"},
		{"a type made from it", `type stamp time.Time; s := stamp(time.Now()); _ = s; x = 1`, "converting"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := timeHeader + "//tla:model\nfunc model() { " + tt.body + " }\n"
			_, err := Check(t.Context(), writeModule(t, src, nil), Options{Jar: tlcJar(t)})
			if err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Fatalf("err = %v, want it to mention %q", err, tt.want)
			}
		})
	}
}

// The time since the zero time is the longest duration there is. It can be
// compared, but not calculated with.
func TestClockOutOfRange(t *testing.T) {
	shard.Parallel(t)
	src := timeHeader + "//tla:model\nfunc model() { if time.Since(time.Time{}) - time.Hour > 0 { x = 1 } }\n"
	if _, err := Check(t.Context(), writeModule(t, src, nil), Options{Jar: tlcJar(t)}); !errors.Is(err, ErrRange) {
		t.Fatalf("err = %v, want ErrRange", err)
	}
}

func TestShowsClock(t *testing.T) {
	shard.Parallel(t)
	src := timeHeader + `var at, none time.Time
//tla:model
func model() { at = time.Now().Add(90 * time.Second); if none.IsZero() { x = 1 } }` + neverHolds
	v := checkOne(t, writeModule(t, src, nil)).Violation
	if v == nil {
		t.Fatal("no violation")
	}
	vars := v.Steps[len(v.Steps)-1].Vars
	if vars["at"] != "start+1m30s" || vars["none"] != "never" {
		t.Errorf("the times are shown as %q and %q", vars["at"], vars["none"])
	}
}
