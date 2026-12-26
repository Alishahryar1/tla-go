package check

import (
	"fmt"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// channelPrograms return the same result in Go however their goroutines are
// scheduled, so the model must reach that result on every path.
const channelPrograms = `
func capacities() int {
	var none chan int
	c := make(chan int, 5)
	c <- 1
	close(c)
	n := 3
	return cap(none)*1000 + cap(c)*100 + cap(make(chan bool))*10 + cap(make(chan string, n))
}
type job struct { n int; reply chan<- int }

func buffered() int {
	c := make(chan int, 3)
	c <- 1; c <- 2; c <- 3
	return <-c*100 + <-c*10 + <-c
}
func closed() int {
	c := make(chan int, 2)
	c <- 7
	close(c)
	a, ok1 := <-c
	b, ok2 := <-c
	n := a*10 + b
	if ok1 { n += 100 }
	if ok2 { n += 1000 }
	return n
}
func rangeChan() (s int) {
	c := make(chan int)
	go func() { defer close(c); for i := range 4 { c <- i } }()
	for v := range c { s = s*10 + v }
	return s
}
func handoff() int {
	n, done := 0, make(chan struct{})
	go func() { n = 5; done <- struct{}{} }()
	<-done
	return n
}
func signalByClose() int {
	n, ready := 0, make(chan bool)
	go func() { n = 6; close(ready) }()
	<-ready
	return n
}
func pipeline() int {
	a, b := make(chan int), make(chan int, 1)
	go gen(a, 3)
	go twiceAll(a, b)
	s := 0
	for v := range b { s = s*10 + v }
	return s
}
func gen(out chan<- int, n int) { for i := range n { out <- i + 1 }; close(out) }
func twiceAll(in <-chan int, out chan<- int) { defer close(out); for v := range in { out <- v * 2 } }
func requestReply() int {
	jobs := make(chan job)
	go func() { for j := range jobs { j.reply <- j.n * j.n } }()
	r := make(chan int)
	jobs <- job{3, r}
	a := <-r
	jobs <- job{4, r}
	defer close(jobs)
	return a*100 + <-r
}
func waitGroup() int {
	var wg sync.WaitGroup
	var mu sync.Mutex
	s := 0
	for i := range 3 {
		wg.Add(1)
		go func() { defer wg.Done(); mu.Lock(); defer mu.Unlock(); s += i + 1 }()
	}
	wg.Wait()
	return s
}
func waitGroupGo() int {
	var wg sync.WaitGroup
	c := make(chan int, 2)
	wg.Go(func() { c <- 3 })
	wg.Go(func() { c <- 4 })
	wg.Wait()
	return <-c + <-c
}
func selectDefault() int {
	c := make(chan int, 1)
	n := 0
	for range 2 {
		select { case c <- 5: n += 1; default: n += 10 }
	}
	select { case v := <-c: n += v * 100; default: n += 1000 }
	select { case v, ok := <-c: if ok { n += v }; n += 2000; default: n += 4000 }
	return n
}
func selectNil() int {
	var never chan int
	c, d := make(chan int, 1), make(chan bool, 1)
	c <- 8
	select { case v := <-never: return v; case never <- 1: return 1; case v := <-c: d <- v == 8 }
	select { case v := <-c: return v; case b, ok := <-d: if b && ok { return 9 } }
	return 0
}
func selectBoth() (s int) {
	a, b := make(chan int), make(chan bool)
	go func() { a <- 1 }()
	go func() { b <- true }()
	for range 2 {
		select { case v := <-a: s += v; case v := <-b: if v { s += 10 } }
	}
	return s
}
func selectSend() int {
	a, b, got := make(chan int), make(chan int), make(chan int)
	go func() { select { case v := <-a: got <- v; case v := <-b: got <- v } }()
	select { case a <- 4: case b <- 4: }
	return <-got
}
func chanOfChan() int {
	cc := make(chan chan int, 1)
	c := make(chan int, 1)
	cc <- c
	(<-cc) <- 6
	if cc == nil || c == nil { return 0 }
	return <-c
}
type pair struct { a int; ok bool }
func structs() int {
	c := make(chan pair, 1)
	c <- pair{4, true}
	close(c)
	p := <-c
	q, ok := <-c
	if p.ok && !q.ok && !ok { return p.a*10 + q.a }
	return -1
}
func sizes() int {
	n := 0
	for i := range 3 {
		c := make(chan int, i)
		for full := false; !full; { select { case c <- 1: n++; default: full = true } }
		n *= 10
	}
	return n
}
func workerPool() int {
	jobs, results := make(chan int), make(chan int, 1)
	var wg sync.WaitGroup
	for range 2 { wg.Go(func() { for j := range jobs { results <- j * j } }) }
	go func() { for i := range 3 { jobs <- i + 1 }; close(jobs); wg.Wait(); close(results) }()
	s := 0
	for r := range results { s += r }
	return s
}
func deferred() (n int) {
	var wg sync.WaitGroup
	c := make(chan int, 1)
	func() { defer wg.Wait(); defer wg.Add(-1); defer close(c); wg.Add(1); c <- 3 }()
	for v := range c { n += v }
	return n
}
type server struct { wg sync.WaitGroup; out chan int; n int }
func (s *server) run() { defer func() { s.out <- s.n }(); s.n++ }
func methodValues() int {
	s := &server{out: make(chan int, 1), n: 4}
	s.wg.Go(s.run)
	s.wg.Wait()
	return <-s.out
}
func selectLoop() (s int) {
	data, quit := make(chan int), make(chan struct{})
	go func() { for i := range 3 { data <- i }; close(quit) }()
	for {
		select {
		case v := <-data: s = s*10 + v + 1
		case <-quit: return s
		}
	}
}
func selectMeetsSelect() int {
	a, b, r := make(chan int), make(chan int), make(chan int)
	go func() { select { case v := <-a: r <- v; case b <- 2: r <- 2 } }()
	select { case a <- 2: case v := <-b: if v != 2 { return 0 } }
	return <-r
}
type node struct { in chan int; next *node }
func fields() int {
	last := &node{in: make(chan int, 1)}
	first := &node{make(chan int), last}
	go func(n *node) { n.next.in <- <-n.in + 1 }(first)
	first.in <- 6
	return <-first.next.in
}
func pingPong() int {
	c, n := make(chan int), 0
	go func() { for range 3 { v := <-c; c <- v + 1 } }()
	for range 3 { c <- n; n = <-c }
	return n
}
`

func TestChannelsSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, channelPrograms, []string{"capacities", "buffered", "closed", "rangeChan", "handoff", "signalByClose", "pipeline",
		"requestReply", "waitGroup", "waitGroupGo", "selectDefault", "selectNil", "selectBoth", "selectSend", "chanOfChan",
		"structs", "sizes", "workerPool", "deferred", "methodValues", "selectLoop", "selectMeetsSelect", "fields", "pingPong"})
}

const channelHeader = `package p

import "sync"

var mu sync.Mutex
var wg sync.WaitGroup
var x, y int
var c = make(chan int)
var buf = make(chan int, 1)
`

func TestChannelRules(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"send without receiver", `//tla:model
func model() { c <- 1 }`, Deadlock, "send c"},
		{"receive without sender", `//tla:model
func model() { <-buf }`, Deadlock, "receive from buf"},
		{"full buffer", `//tla:model
func model() { buf <- 1; buf <- 2 }`, Deadlock, "send buf"},
		{"nil channel", `var none chan int
//tla:model
func model() { none <- 1 }`, Deadlock, "send none"},
		{"empty select", `//tla:model
func model() { select {} }`, Deadlock, "select"},
		{"range without close", `//tla:model
func model() { go func() { c <- 1 }(); for v := range c { x = v } }`, Deadlock, "receive from c"},
		{"leak after the first result", `//tla:model
func model() { for i := range 2 { go func() { c <- i }() }; <-c }`, Deadlock, "send c"},
		{"no leak with a buffer", `//tla:model
func model() { r := make(chan int, 2); for i := range 2 { go func() { r <- i }() }; <-r }`, "", ""},
		{"send while holding a lock", `//tla:model
func model() { go func() { mu.Lock(); c <- 1; mu.Unlock() }(); mu.Lock(); <-c; mu.Unlock() }`, Deadlock, "lock mu"},
		{"send on closed", `//tla:model
func model() { go func() { buf <- 1 }(); close(buf) }`, Panic, "send on closed channel"},
		{"blocked send on closed", `//tla:model
func model() { go func() { c <- 1 }(); close(c) }`, Panic, "send on closed channel"},
		{"select send on closed", `//tla:model
func model() { close(buf); select { case buf <- 1: case <-c: } }`, Panic, "send on closed channel"},
		{"closed twice", `//tla:model
func model() { defer close(c); close(c) }`, Panic, "close of closed channel"},
		{"close of nil", `var none chan int
//tla:model
func model() { close(none) }`, Panic, "close of nil channel"},
		{"buffered handoff", `//tla:model
func model() { go func() { x = 1; buf <- 1 }(); <-buf; x = 2 }`, "", ""},
		{"write after send", `//tla:model
func model() { go func() { <-buf; x = 1 }(); buf <- 1; x = 2 }`, DataRace, "write x"},
		{"unbuffered receive orders the sender", `//tla:model
func model() { go func() { x = 1; <-c }(); c <- 1; x = 2 }`, "", ""},
		{"buffered receive does not", `//tla:model
func model() { go func() { x = 1; <-buf }(); buf <- 1; x = 2 }`, DataRace, "write x"},
		{"semaphore of one", `//tla:model
func model() { for range 3 { go func() { buf <- 1; x++; <-buf }() } }
//tla:invariant
func bounded() bool { return x <= 3 }`, "", ""},
		{"semaphore of two", `var sem = make(chan struct{}, 2)
//tla:model
func model() { for range 2 { go func() { sem <- struct{}{}; x++; <-sem }() } }`, DataRace, "x"},
		{"wait group", `//tla:model
func model() { for range 2 { wg.Add(1); go func() { defer wg.Done(); mu.Lock(); x++; mu.Unlock() }() }; wg.Wait(); y = x }
//tla:invariant
func all() bool { return y == 0 || y == 2 }`, "", ""},
		{"add inside the goroutine", `//tla:model
func model() { for range 2 { go func() { wg.Add(1); defer wg.Done(); mu.Lock(); x++; mu.Unlock() }() }; wg.Wait(); mu.Lock(); y = x + 1; mu.Unlock() }
//tla:invariant
func all() bool { return y == 0 || y == 3 }`, Invariant, "wait for wg"},
		{"missing done", `//tla:model
func model() { wg.Add(2); go func() { wg.Done() }(); wg.Wait() }`, Deadlock, "wait for wg"},
		{"no goroutine talks to itself", `//tla:model
func model() { select { case c <- 1: case <-c: } }`, Deadlock, "select {send c, receive from c}"},
		{"full buffer with a receiver elsewhere", `//tla:model
func model() { buf <- 1; go func() { x = <-buf; y = <-buf }(); buf <- 2 }
//tla:invariant
func inOrder() bool { return x != 2 && y != 1 }`, "", ""},
		{"closed but not empty", `//tla:model
func model() { buf <- 5; close(buf); x, ok := <-buf; if !ok || x != 5 { panic("lost") } }`, "", ""},
		{"negative size", `//tla:model
func model() { n := x - 1; <-make(chan int, n) }`, Panic, "makechan: size out of range"},
		{"nil wait group", `var w *sync.WaitGroup
//tla:model
func model() { w.Add(1) }`, Panic, "nil pointer"},
		{"panic in a wait group goroutine", `//tla:model
func model() { wg.Go(func() { panic("boom") }); wg.Wait() }`, Panic, "boom"},
		{"done before the work", `//tla:model
func model() { wg.Add(1); go func() { wg.Done(); x = 1 }(); wg.Wait(); x = 2 }`, DataRace, "write x"},
		{"value sent by pointer", `//tla:model
func model() { p := make(chan *int, 1); n := new(int); go func() { *<-p = 1 }(); p <- n; *n = 2 }`, DataRace, "write"},
		{"negative counter", `//tla:model
func model() { wg.Add(1); wg.Done(); wg.Done() }`, Panic, "negative WaitGroup counter"},
		{"wait group orders memory", `//tla:model
func model() { wg.Go(func() { x = 1 }); wg.Wait(); x = 2 }`, "", ""},
		{"wait group does not order the goroutines", `//tla:model
func model() { wg.Go(func() { x = 1 }); wg.Go(func() { x = 2 }); wg.Wait() }`, DataRace, "write x"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			v := checkOne(t, writePackage(t, channelHeader+tt.body)).Violation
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
			}
			if !strings.Contains(strings.Join(actions, "\n"), tt.text) {
				t.Errorf("the report does not mention %q: %q", tt.text, actions)
			}
		})
	}
}

// Every outcome that Go allows must be reachable, and no other.
func TestChannelOutcomes(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		outcomes   []int // possible final values of y, out of 1 to 4
	}{
		{"select takes any ready case", `
	d := make(chan int, 1); buf <- 1; d <- 2
	select { case v := <-buf: y = v; case v := <-d: y = v }`, []int{1, 2}},
		{"either sender first", `
	go func() { c <- 1 }(); go func() { c <- 2 }()
	y = <-c*2 - 1; <-c`, []int{1, 3}},
		// The receiver may not have started to wait, even if it is about to.
		{"default although a receiver is coming", `
	r := make(chan int, 1)
	go func() { mu.Lock(); x = 1; mu.Unlock(); select { case v := <-c: r <- v; case <-buf: r <- 0 } }()
	mu.Lock(); ready := x == 1; mu.Unlock()
	sent := false
	select { case c <- 1: sent = true; default: buf <- 1 }
	<-r
	switch { case ready && sent: y = 1; case ready: y = 2; case sent: y = 3; default: y = 4 }`, []int{1, 2, 3, 4}},
		{"non-blocking receive from a waiting sender", `
	go func() { select { case c <- 2: case <-buf: } }()
	select { case v := <-c: y = v; default: buf <- 1; y = 1 }`, []int{1, 2}},
		{"two non-blocking sides never meet", `
	done := make(chan bool, 1)
	go func() { select { case c <- 1: x = 3; default: x = 1 }; done <- true }()
	got := 0
	select { case <-c: got = 1; default: }
	<-done
	y = x + got`, []int{1}},
		{"closed while waiting", `
	go func() { buf <- 2; close(buf) }()
	a := <-buf; b, ok := <-buf
	if !ok { y = a + b + 1 }`, []int{3}},
	}
	for _, tt := range tests {
		for v := 1; v <= 4; v++ {
			want := false
			for _, o := range tt.outcomes {
				want = want || o == v
			}
			t.Run(fmt.Sprintf("%s/%d", tt.name, v), func(t *testing.T) {
				shard.Parallel(t)
				got := checkOne(t, writePackage(t, fmt.Sprintf("%s\n//tla:model\nfunc model() {%s\n}\n\n//tla:invariant\nfunc never() bool { return y != %d }\n",
					channelHeader, tt.body, v))).Violation
				if got != nil && got.Rule != "never" {
					t.Fatalf("unexpected violation: %+v", got)
				}
				if (got != nil) != want {
					t.Errorf("y = %d reachable: %v, want %v", v, got != nil, want)
				}
			})
		}
	}
}

func TestShowsWhoReceives(t *testing.T) {
	shard.Parallel(t)
	v := checkOne(t, writePackage(t, channelHeader+`
//tla:model
func model() { go func() { c <- 7 }(); x = <-c }
//tla:invariant
func never() bool { return x != 7 }`)).Violation
	if v == nil {
		t.Fatal("no violation")
	}
	for _, s := range v.Steps {
		if s.Action == "send c (to goroutine 1)" && s.Goroutine == 2 {
			return
		}
	}
	t.Errorf("no step shows goroutine 2 sending to goroutine 1: %+v", v.Steps)
}
