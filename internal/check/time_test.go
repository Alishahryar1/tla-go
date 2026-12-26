package check

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// These functions run both as Go code and as models.
const timePrograms = `
func timer() (n int) {
	t := time.NewTimer(time.Millisecond)
	<-t.C
	if !t.Stop() { n = 1 }
	if !t.Reset(time.Millisecond) { n += 2 }
	<-t.C
	return n
}
func stopTimer() (n int) {
	t := time.NewTimer(time.Hour)
	if t.Stop() { n = 1 }
	if !t.Stop() { n += 2 }
	select { case <-t.C: default: n += 4 }
	if !t.Reset(time.Hour) { n += 8 }
	if t.Reset(time.Millisecond) { n += 16 }
	<-t.C
	return n
}
func after() int {
	<-time.After(time.Millisecond)
	select { case <-time.After(0): return 1 }
}
func afterFunc() (n int) {
	c := make(chan int)
	t := time.AfterFunc(time.Millisecond, func() { c <- 5 })
	n = <-c
	if t.C == nil { n += 10 }
	if !t.Stop() { n += 20 }
	if !t.Reset(time.Millisecond) { n += 40 }
	return n + <-c
}
func stopAfterFunc() (n int) {
	t := time.AfterFunc(time.Hour, func() {})
	defer t.Stop()
	stop := t.Stop
	if stop() { n = 1 }
	if !stop() { n += 2 }
	return n
}
func ticker() (n int) {
	t := time.NewTicker(time.Millisecond)
	defer t.Stop()
	for range t.C { n++; if n == 3 { break } }
	t.Stop()
	select { case <-t.C: n += 10; default: n += 20 }
	t.Reset(2 * time.Millisecond)
	<-t.C
	<-t.C
	if time.Tick(0) == nil { n += 40 }
	<-time.Tick(time.Millisecond)
	return n
}
type stopper interface { Stop() bool }
func stopInterface() int {
	var s stopper = time.NewTimer(time.Hour)
	if s.Stop() { return 1 }
	return 0
}
func sleep() int {
	time.Sleep(time.Millisecond)
	time.Sleep(-time.Second)
	return 1
}
func durations() (n int) {
	hits := 1
	d := time.Duration(hits) * time.Hour
	if d == time.Hour && d > 59*time.Minute && d <= 3600*time.Second && d != 0 { n = 1 }
	if d - 2*time.Hour == -time.Hour && -d < 0 && -d + d == 0 { n += 2 }
	if d + 999999999 > d && d + 1 != d && d - 1 < d && d*3 >= 3*time.Hour { n += 4 }
	if time.Hour * time.Duration(-hits) == -d && time.Duration(-3*hits) * 1500 * time.Millisecond == -4500*time.Millisecond { n += 8 }
	ms := 1500 * time.Microsecond * time.Duration(hits)
	if int(ms) == 1500000 && int64(ms) == 1500000 && ms.Nanoseconds() == 1500000 && int(-ms) == -1500000 && uint8(ms) == 96 { n += 16 }
	if time.Duration(int64(ms) * 1000) == 1500*time.Millisecond && time.Duration(2000000000) == 2*time.Second { n += 32 }
	d += time.Minute
	d -= time.Second
	d++
	if d == 3659*time.Second + 1 { n += 64 }
	return n
}
type config struct { timeout time.Duration; waits [2]time.Duration }
func storedDurations() (n int) {
	hits := 1
	c := config{timeout: 5 * time.Minute}
	if c.waits[1] == 0 { n = 1 }
	c.waits[1] = c.timeout
	if c.waits[1] * 2 == 10*time.Minute { n += 2 }
	m := map[time.Duration]int{time.Hour: 4, 0: 100}
	n += m[time.Duration(hits - hits)] + m[60*time.Minute]
	var i any = c.timeout
	if v, ok := i.(time.Duration); ok && v == 300*time.Second && i == any(5*time.Minute) { n += 8 }
	if v, ok := i.(int64); !ok && v == 0 { n += 16 }
	s := append([]time.Duration{time.Hour}, c.timeout, 1)
	if s[0] - 12*s[1] + s[2] == 1 { n += 32 }
	if c == (config{5*time.Minute, [2]time.Duration{0, 5*time.Minute}}) { n += 64 }
	two := time.Duration(hits + 1)
	if s[two] == 1 && len(s[two:]) == 1 && len(make([]int, two)) == 2 { n += 128 }
	for i := range two { n += int(i) * 256 }
	return n
}
func timedWork() int {
	results := make(chan int, 1)
	go func() { time.Sleep(time.Millisecond); results <- 7 }()
	limit := time.NewTimer(time.Hour)
	defer limit.Stop()
	return <-results
}
`

func TestTimeSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, timePrograms, []string{"timer", "stopTimer", "after", "afterFunc", "stopAfterFunc", "ticker", "stopInterface",
		"sleep", "durations", "storedDurations", "timedWork"})
}

const timeHeader = `package p

import ("sync"; "time")

var mu sync.Mutex
var x int
var c = make(chan int)
var never bool
`

const neverHolds = "\n//tla:invariant\nfunc notYet() bool { return x == 0 }"

func TestTimeRules(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"a timeout leaks the sender", `//tla:model
func model() { go func() { c <- 1 }(); select { case <-c: case <-time.After(5*time.Second): } }`, Deadlock, "send c"},
		{"a buffer keeps the sender from leaking", `//tla:model
func model() { d := make(chan int, 1); go func() { d <- 1 }(); select { case <-d: case <-time.After(5*time.Second): } }`, "", ""},
		{"a timeout can win", `//tla:model
func model() { d := make(chan int, 1); go func() { d <- 1 }(); select { case <-d: case <-time.After(time.Hour): x = 1 } }` + neverHolds, Invariant, "timer"},
		{"a timeout can lose", `//tla:model
func model() { d := make(chan int, 1); go func() { d <- 1 }(); select { case <-d: x = 1; case <-time.After(1): } }` + neverHolds, Invariant, ""},
		{"a timer that is never used", `//tla:model
func model() { time.NewTimer(time.Second) }`, "", ""},
		{"a ticker that is never stopped", `//tla:model
func model() { t := time.NewTicker(time.Second); <-t.C }`, "", ""},
		{"a ticker does not hide a deadlock", `//tla:model
func model() { t := time.NewTicker(time.Second); defer t.Stop(); <-c }`, Deadlock, "receive from c"},
		{"a timer does not hide a deadlock", `//tla:model
func model() { t := time.AfterFunc(time.Second, func() {}); defer t.Stop(); <-c }`, Deadlock, "receive from c"},
		{"a stopped ticker does not close its channel", `//tla:model
func model() { t := time.NewTicker(time.Second); go t.Stop(); for range t.C { } }`, Deadlock, "receive from a Ticker.C"},
		{"a loop with a ticker", `//tla:model
func model() {
	stop := make(chan bool)
	go func() {
		t := time.NewTicker(time.Second)
		defer t.Stop()
		for { select { case <-t.C: mu.Lock(); x = 1 - x; mu.Unlock(); case <-stop: return } }
	}()
	mu.Lock(); x = 0; mu.Unlock()
	close(stop)
}`, "", ""},
		{"a slow receiver gets one tick", `//tla:model
func model() { t := time.NewTicker(1); t.Stop(); n := 0; for range 2 { select { case <-t.C: n++; default: } }; if n > 0 { x = 1 } }` + neverHolds, "", ""},
		{"receiving twice from a timer", `//tla:model
func model() { t := time.NewTimer(time.Second); <-t.C; if !t.Stop() { <-t.C } }`, Deadlock, "receive from a Timer.C"},
		{"draining a stopped timer", `//tla:model
func model() { t := time.NewTimer(time.Second); if !t.Stop() { <-t.C } }`, "", ""},
		{"no stale value after a reset", `//tla:model
func model() { t := time.NewTimer(1); t.Reset(time.Hour); t.Stop(); select { case <-t.C: x = 1; default: } }` + neverHolds, "", ""},
		{"stopping too late", `//tla:model
func model() { t := time.AfterFunc(time.Second, func() { mu.Lock(); x++; mu.Unlock() }); if !t.Stop() { <-c } }`, Deadlock, "receive from c"},
		{"a stopped function does not run", `//tla:model
func model() { t := time.AfterFunc(1, func() { mu.Lock(); x++; mu.Unlock() }); if t.Stop() { mu.Lock(); if x > 0 { panic("ran") }; mu.Unlock() } }`, "", ""},
		{"the function runs in a goroutine of its own", `//tla:model
func model() { time.AfterFunc(time.Second, func() { x = 1 }); x = 2 }`, DataRace, "write x"},
		{"starting a timer orders memory", `//tla:model
func model() { x = 1; t := time.AfterFunc(time.Second, func() { x++ }); if t.Stop() { x = 3 } }`, "", ""},
		{"the function uses its timer too early", `//tla:model
func model() { var t *time.Timer; t = time.AfterFunc(time.Second, func() { if !never { never = true; t.Reset(time.Second) } }) }`, DataRace, "t"},
		{"resets run the function again while it runs", `//tla:model
func model() {
	a := make(chan int)
	t := time.AfterFunc(1, func() { a <- 1; a <- 2 })
	<-a
	t.Reset(1)
	if <-a == 1 { x = 1 }
	<-a; <-a
}` + neverHolds, Invariant, ""},
		{"sleeping does not wait for others", `//tla:model
func model() { go func() { x = 1 }(); time.Sleep(time.Hour); x = 2 }`, DataRace, "write x"},
		{"ticker without an interval", `//tla:model
func model() { time.NewTicker(0) }`, Panic, "non-positive interval for NewTicker"},
		{"reset without an interval", `//tla:model
func model() { t := time.NewTicker(1); t.Reset(-1) }`, Panic, "non-positive interval for Ticker.Reset"},
		{"stop of a timer that was not made", `//tla:model
func model() { var t time.Timer; t.Stop() }`, Panic, "Stop called on uninitialized Timer"},
		{"reset of a timer that was not made", `//tla:model
func model() { new(time.Timer).Reset(1) }`, Panic, "Reset called on uninitialized Timer"},
		{"reset of a ticker that was not made", `//tla:model
func model() { new(time.Ticker).Reset(1) }`, Panic, "Reset called on uninitialized Ticker"},
		{"stop of a ticker that was not made", `//tla:model
func model() { new(time.Ticker).Stop() }`, "", ""},
		{"nil timer", `var none *time.Timer
//tla:model
func model() { none.Stop() }`, Panic, "nil pointer dereference"},
		{"no function", `//tla:model
func model() { time.AfterFunc(1, nil) }`, Panic, "nil pointer dereference"},
		{"a timer from before the model", `type stopper interface { Stop() bool }
var t stopper = time.NewTimer(time.Second)
var stopped = t.Stop()
//tla:model
func model() { if !stopped || t.Stop() { panic("running") } }`, "", ""},
		{"a timer from before the model can fire", `var t = time.AfterFunc(time.Second, func() { x = 1 })
//tla:model
func model() { t.Stop() }` + neverHolds, Invariant, "timer"},
		{"an embedded timer", `type job struct { *time.Timer; every time.Duration }
type stopper interface { Stop() bool }
//tla:model
func model() { j := job{time.NewTimer(1), time.Hour}; <-j.C; j.Reset(j.every); defer j.Stop(); var s stopper = j; if !s.Stop() || s.Stop() { panic("wrong") } }`, "", ""},
		{"a deferred stop of a new timer", `//tla:model
func model() { defer time.AfterFunc(time.Second, func() { c <- 1 }).Stop() }`, Deadlock, "send c"},
		{"a watchdog that is fed", `//tla:model
func model() {
	dead := make(chan bool, 1)
	dog := time.AfterFunc(time.Second, func() { dead <- true })
	for range 2 { if !dog.Reset(time.Second) { <-dead } }
	if !dog.Stop() { <-dead }
	select { case <-dead: x = 1; default: }
}` + neverHolds, "", ""},
		{"the longest timer", `//tla:model
func model() { t := time.NewTimer(1<<63 - 1); t.Stop() }`, "", ""},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			expect(t, checkOne(t, writeModule(t, timeHeader+tt.body, nil)), tt.want, tt.text)
		})
	}
}

// expect checks the violation in res: its kind, and what its report mentions.
func expect(t *testing.T, res Result, want Kind, text string) {
	t.Helper()
	v := res.Violation
	if v == nil {
		if want != "" {
			t.Fatalf("no violation, want %q", want)
		}
		return
	}
	var actions []string
	for _, s := range append(v.Steps, v.Pending...) {
		actions = append(actions, s.Action)
	}
	if v.Kind != want {
		t.Fatalf("violation = %q, want %q: %q", v.Kind, want, actions)
	}
	if !strings.Contains(strings.Join(actions, "\n"), text) {
		t.Errorf("the report does not mention %q: %q", text, actions)
	}
}

// Until Go 1.23, a timer that was stopped or reset could still have a value in
// its channel. Modules that ask for an older version keep that.
func TestTimersOfOldModules(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		old, new   Kind
	}{
		{"stale value after a reset", `func model() { t := time.NewTimer(1); t.Reset(time.Hour); t.Stop(); select { case <-t.C: x = 1; default: } }` + neverHolds, Invariant, ""},
		{"stop after it fired", `func model() { t := time.NewTimer(1); if !t.Stop() { x = 1 } }` + neverHolds, Invariant, ""},
		{"draining", `func model() { t := time.NewTimer(1); if !t.Stop() { <-t.C }; select { case <-t.C: x = 1; default: } }` + neverHolds, "", ""},
		{"stopped ticker", `func model() { t := time.NewTicker(1); t.Stop(); select { case <-t.C: x = 1; default: } }` + neverHolds, Invariant, ""},
	}
	for _, tt := range tests {
		for version, want := range map[string]Kind{"1.22": tt.old, "1.23": tt.new} {
			t.Run(tt.name+" "+version, func(t *testing.T) {
				shard.Parallel(t)
				dir := writeModule(t, timeHeader+"//tla:model\n"+tt.body, nil)
				if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module p\n\ngo "+version+"\n"), 0o644); err != nil {
					t.Fatal(err)
				}
				expect(t, checkOne(t, dir), want, "")
			})
		}
	}
}

func TestTimeErrors(t *testing.T) {
	t.Parallel()
	tests := []struct{ name, body, want string }{
		{"clock", `_ = time.Now()`, "calling time.Now, which has no model"},
		{"comparing times", `t := time.NewTimer(1); a := <-t.C; if a == (time.Time{}) { x = 1 }`, "comparing values of type time.Time"},
		{"comparing structs with times", `a := struct{ at time.Time }{<-time.After(1)}; b := a; if a == b { x = 1 }`, "comparing values of type"},
		{"times in interfaces", `var i any = <-time.After(1); if i == nil { x = 1 }`, "a time.Time in an interface"},
		{"times as keys", `m := map[time.Time]int{}; m[<-time.After(1)] = 1`, "comparing values of type time.Time"},
		{"copied timer", `t := *time.NewTimer(1); t.Stop()`, "copying a time.Timer"},
		{"too long", `d := time.Duration(1<<63 - 1); if d > 0 { x = 1 }`, "the constant"},
		{"duration as a number in place", `d := time.Second; p := (*int64)(&d); *p = 1`, "converting *time.Duration to *int64"},
		{"dividing", `d := time.Second; for range x { d /= 2 }; if d > 0 { x = 1 }`, "the / operator"},
		{"stop in an invariant", `t = time.NewTimer(1) }
var t = time.NewTimer(1)
//tla:invariant
func inv() bool { return t.Stop() || true`, "an invariant that does more than read variables"},
		{"cancel in an invariant", `x = 1 }
var ctx, cancel = context.WithCancel(context.Background())
//tla:invariant
func inv() bool { cancel(); return true`, "an invariant that does more than read variables"},
		{"context deadline", `ctx, _ := context.WithTimeout(context.Background(), 1); ctx.Deadline()`, "the Deadline of a context"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport (\"context\"; \"time\")\n\nvar _, _ = context.TODO, time.Second\nvar x int\n\n//tla:model\nfunc model() { " + tt.body + " }\n"
			_, err := Check(t.Context(), writeModule(t, src, nil), Options{Jar: tlcJar(t)})
			if err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Fatalf("got error %v, want one with %q", err, tt.want)
			}
		})
	}
}

func TestShowsTime(t *testing.T) {
	shard.Parallel(t)
	src := `package p

import "time"

var limit = 90 * time.Second
var timer *time.Timer
var fired bool

//tla:model
func model() { timer = time.NewTimer(limit); <-timer.C; limit -= time.Hour; fired = true }

//tla:invariant
func quiet() bool { return !fired }
`
	v := checkOne(t, writeModule(t, src, nil)).Violation
	if v == nil {
		t.Fatal("no violation")
	}
	var fires int
	for _, s := range v.Steps {
		if s.Action == "a timer fires" {
			fires++
		}
	}
	if fires != 1 {
		t.Errorf("the timer fires in %d steps, want 1: %+v", fires, v.Steps)
	}
	for _, s := range v.Pending {
		if s.Goroutine != 1 {
			t.Errorf("the timer is shown as a goroutine: %+v", s)
		}
	}
	if got := v.Steps[len(v.Steps)-1].Vars["limit"]; got != "-58m30s" {
		t.Errorf("limit is shown as %q", got)
	}
}
