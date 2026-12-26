package check

import (
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

const rwPrograms = `
type store struct { sync.RWMutex; vals [2]int }
func (s *store) get(i int) int { s.RLock(); defer s.RUnlock(); return s.vals[i] }
func (s *store) set(i, v int) { s.Lock(); s.vals[i] = v; s.Unlock() }
var shared store

func readAndWrite() int { shared.set(0, 4); shared.set(1, 2); return shared.get(0)*10 + shared.get(1) }
func manyReaders() (n int) {
	var rw sync.RWMutex
	rw.RLock(); rw.RLock(); n = 1
	rw.RUnlock(); rw.RUnlock()
	rw.Lock(); n = n*10 + 2; rw.Unlock()
	rw.RLock(); n = n*10 + 3; rw.RUnlock()
	return n
}
func deferredLocks() (n int) {
	var rw sync.RWMutex
	func() { defer rw.Unlock(); defer rw.Lock(); defer rw.RUnlock(); rw.RLock(); n = 1 }()
	func() { defer rw.RUnlock(); defer rw.RLock(); n += 2 }()
	rw.Lock()
	return n
}
`

func TestRWMutexSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, rwPrograms, []string{"readAndWrite", "manyReaders", "deferredLocks"})
}

func TestRWMutexRules(t *testing.T) {
	t.Parallel()
	const header = `package p

import "sync"

var rw sync.RWMutex
var wg sync.WaitGroup
var x, y int
func write() { rw.Lock(); x++; y++; rw.Unlock() }
func read() { rw.RLock(); if x != y { panic("half of a write") }; rw.RUnlock() }
`
	tests := []struct {
		name, body string
		want       Kind   // empty for no violation
		text       string // in the report
	}{
		{"readers and writers", `//tla:model
func model() { go write(); go write(); go read(); read() }`, "", ""},
		{"readers together", `func meet() { rw.RLock(); wg.Done(); wg.Wait(); rw.RUnlock() }
//tla:model
func model() { wg.Add(2); go meet(); go meet() }`, "", ""},
		{"writers never together", `func meet() { rw.Lock(); wg.Done(); wg.Wait(); rw.Unlock() }
//tla:model
func model() { wg.Add(2); go meet(); go meet() }`, Deadlock, "lock rw"},
		{"writer never with a reader", `//tla:model
func model() { wg.Add(2); go func() { rw.Lock(); wg.Done(); wg.Wait(); rw.Unlock() }(); rw.RLock(); wg.Done(); wg.Wait(); rw.RUnlock() }`, Deadlock, "read-lock rw"},
		{"write under a read lock", `func inc() { rw.RLock(); x++; rw.RUnlock() }
//tla:model
func model() { go inc(); go inc() }`, DataRace, "write x"},
		{"write without a lock", `//tla:model
func model() { go read(); x++ }`, DataRace, "x"},
		{"read lock twice", `func twice() { rw.RLock(); rw.RLock(); rw.RUnlock(); rw.RUnlock() }
//tla:model
func model() { go twice(); go twice() }`, "", ""},
		{"read lock twice with a writer", `func twice() { rw.RLock(); rw.RLock(); rw.RUnlock(); rw.RUnlock() }
//tla:model
func model() { go twice(); write() }`, Deadlock, "lock rw (waiting for readers)"},
		{"upgrade", `//tla:model
func model() { rw.RLock(); rw.Lock() }`, Deadlock, "lock rw (waiting for readers)"},
		{"checked under another lock", `func add() { rw.RLock(); ok := x == 0; rw.RUnlock(); if ok { write() } }
//tla:model
func model() { go add(); go add() }
//tla:invariant
func once() bool { return x <= 1 }`, Invariant, "write x"},
		{"read unlock by another goroutine", `//tla:model
func model() { rw.RLock(); go func() { rw.RUnlock() }(); rw.Lock(); x = 1; rw.Unlock() }`, "", ""},
		{"deferred lock that waits", `func late() { defer rw.Unlock(); defer rw.Lock(); y = 1 }
//tla:model
func model() { go late(); rw.RLock(); rw.RUnlock(); write2() }
func write2() { rw.Lock(); x++; rw.Unlock() }`, "", ""},
		{"deferred lock never gets it", `func late() { defer rw.Unlock(); defer rw.Lock() }
//tla:model
func model() { rw.RLock(); go late() }`, Deadlock, "lock rw (deferred, waiting for readers)"},
		{"read unlock of unlocked", `//tla:model
func model() { rw.RLock(); rw.RUnlock(); rw.RUnlock() }`, BadUnlock, "read-unlock rw"},
		{"read unlock of a write lock", `//tla:model
func model() { rw.Lock(); rw.RUnlock() }`, BadUnlock, "read-unlock rw"},
		{"unlock of a read lock", `//tla:model
func model() { rw.RLock(); rw.Unlock() }`, BadUnlock, "unlock rw"},
		{"unlock of unlocked", `//tla:model
func model() { defer rw.Unlock(); write() }`, BadUnlock, "unlock rw (deferred)"},
		{"nil", `//tla:model
func model() { var p *sync.RWMutex; p.RLock() }`, Panic, "nil pointer"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			v := checkOne(t, writePackage(t, header+tt.body+"\n")).Violation
			var got Kind
			var actions []string
			if v != nil {
				got = v.Kind
				for _, s := range append(v.Steps, v.Pending...) {
					actions = append(actions, s.Action)
				}
			}
			if got != tt.want {
				t.Fatalf("violation = %q, want %q (%q)", got, tt.want, actions)
			}
			if !strings.Contains(strings.Join(actions, "\n"), tt.text) {
				t.Errorf("the report does not mention %q: %q", tt.text, actions)
			}
		})
	}
}

func TestShowsRWMutex(t *testing.T) {
	shard.Parallel(t)
	v := checkOne(t, writePackage(t, `package p

import "sync"

var rw sync.RWMutex

//tla:model
func model() { rw.Lock(); rw.Unlock(); rw.RLock(); rw.RLock(); rw.Lock() }
`)).Violation
	if v == nil {
		t.Fatal("no violation")
	}
	var got []string
	for _, s := range v.Steps {
		got = append(got, s.Vars["rw"])
	}
	want := "locked unlocked read-locked(1) read-locked(2) read-locked(2)+writer-waiting"
	if strings.Join(got, " ") != want {
		t.Errorf("rw is shown as %q, want %q", got, want)
	}
}
