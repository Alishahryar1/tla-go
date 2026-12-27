package check

import (
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

const condPrograms = `
func handsOver() (sum int) {
	var mu sync.Mutex
	cond := sync.NewCond(&mu)
	var queue []int
	go func() {
		for i := 1; i <= 2; i++ { mu.Lock(); queue = append(queue, i); mu.Unlock(); cond.Signal() }
	}()
	for range 2 {
		mu.Lock()
		for len(queue) == 0 { cond.Wait() }
		sum = sum*10 + queue[0]
		queue = queue[1:]
		mu.Unlock()
	}
	return sum
}
type gate struct { mu sync.Mutex; cond sync.Cond; open bool; passed int }
func (g *gate) pass(wg *sync.WaitGroup) {
	defer wg.Done()
	g.cond.L.Lock()
	defer g.cond.L.Unlock()
	for !g.open { g.cond.Wait() }
	g.passed++
}
func (g *gate) unlock() {
	g.mu.Lock()
	defer g.mu.Unlock()
	defer g.cond.Broadcast()
	g.open = true
}
func wakesAll() int {
	g := &gate{}
	g.cond.L = &g.mu
	var wg sync.WaitGroup
	wg.Add(2)
	for range 2 { go g.pass(&wg) }
	g.unlock()
	wg.Wait()
	return g.passed
}
func firstComesFirst() (order int) {
	var mu sync.Mutex
	cond := sync.Cond{L: &mu}
	waits, woken := make(chan bool), make(chan int)
	for i := 1; i <= 3; i++ {
		go func() { mu.Lock(); waits <- true; cond.Wait(); mu.Unlock(); woken <- i }()
		<-waits
	}
	mu.Lock()
	mu.Unlock()
	for range 3 { cond.Signal(); order = order*10 + <-woken }
	return order
}
func readers() int {
	var rw sync.RWMutex
	cond := sync.NewCond(rw.RLocker())
	ready, done := false, make(chan int)
	go func() { cond.L.Lock(); for !ready { cond.Wait() }; cond.L.Unlock(); done <- 5 }()
	rw.Lock(); ready = true; rw.Unlock()
	cond.Broadcast()
	return <-done
}
func nobodyWaits() int {
	cond := sync.NewCond(&sync.Mutex{})
	cond.Signal(); cond.Broadcast()
	return 1
}
func withoutLocker() (n int) {
	defer func() { if recover() != nil { n = 2 } }()
	var cond sync.Cond
	cond.Wait()
	return 1
}
`

func TestCondSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, condPrograms, []string{"handsOver", "wakesAll", "firstComesFirst", "readers", "nobodyWaits", "withoutLocker"})
}

func TestCondRules(t *testing.T) {
	t.Parallel()
	const header = "package p\n\nimport \"sync\"\n\nvar mu sync.Mutex\nvar cond = sync.NewCond(&mu)\nvar x, y int\nvar wg sync.WaitGroup\n\n"
	const take = "func take() { mu.Lock(); for x == 0 { cond.Wait() }; x--; mu.Unlock() }\n"
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"nobody signals", `//tla:model
func model() { mu.Lock(); cond.Wait(); mu.Unlock() }`, Deadlock, "wait for a sync.Cond"},
		{"signal too early", `//tla:model
func model() { go cond.Signal(); mu.Lock(); cond.Wait(); mu.Unlock() }`, Deadlock, "wait for a sync.Cond"},
		{"signal without the lock", `//tla:model
func model() { wg.Go(func() { mu.Lock(); if y == 0 { cond.Wait() }; mu.Unlock() }); mu.Lock(); y = 1; mu.Unlock(); cond.Signal(); wg.Wait() }`, "", ""},
		{"condition changed without the lock", `//tla:model
func model() { wg.Go(func() { mu.Lock(); if y == 0 { cond.Wait() }; mu.Unlock() }); y = 1; cond.Signal(); wg.Wait() }`, DataRace, "write y"},
		{"if instead of for", `func take() { mu.Lock(); if x == 0 { cond.Wait() }; x--; if x < 0 { panic("taken") }; mu.Unlock() }
//tla:model
func model() { go take(); go take(); mu.Lock(); x++; mu.Unlock(); cond.Signal(); mu.Lock(); x++; mu.Unlock(); cond.Broadcast() }`, Panic, "taken"},
		{"for each", take + `//tla:model
func model() { wg.Go(take); wg.Go(take); for range 2 { mu.Lock(); x++; mu.Unlock(); cond.Signal() }; wg.Wait() }`, "", ""},
		{"one signal for two", take + `//tla:model
func model() { wg.Go(take); wg.Go(take); mu.Lock(); x += 2; mu.Unlock(); cond.Signal(); wg.Wait() }`, Deadlock, "wait for a sync.Cond"},
		{"broadcast for two", take + `//tla:model
func model() { wg.Go(take); wg.Go(take); mu.Lock(); x += 2; mu.Unlock(); cond.Broadcast(); wg.Wait() }`, "", ""},
		{"without the lock", `//tla:model
func model() { cond.Wait() }`, BadUnlock, "unlock a sync.Mutex"},
		{"wakes after the lock", `//tla:model
func model() { wg.Go(func() { mu.Lock(); if y == 0 { cond.Wait() }; if y != 2 { panic("early") }; mu.Unlock() }); mu.Lock(); y = 1; cond.Signal(); y = 2; mu.Unlock(); wg.Wait() }`, "", ""},
		{"endless turns", `func turn(me int) { for { mu.Lock(); for x != me { cond.Wait() }; y++; if y != 1 { panic("both") }; y--; x = 1 - me; mu.Unlock(); cond.Broadcast() } }
//tla:model
func model() { go turn(0); turn(1) }`, "", ""},
		{"in a trace", `//tla:model
func model() { mu.Lock(); go func() { mu.Lock(); x = 1; mu.Unlock() }(); cond.Wait() }
//tla:invariant
func zero() bool { return x == 0 }`, Invariant, "start to wait for a sync.Cond"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			res := checkOne(t, writePackage(t, header+tt.body+"\n"))
			expect(t, res, tt.want, tt.text)
			if tt.name == "in a trace" && res.Violation != nil {
				steps := res.Violation.Steps
				if got := steps[len(steps)-1].Vars["cond"]; got != "&{L:&locked waiting:1}" {
					t.Errorf("cond = %s, want &{L:&locked waiting:1}", got)
				}
			}
		})
	}
}
