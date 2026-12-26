package check

import (
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

const literalPrograms = `
type inner struct { mu sync.Mutex; k int }
type store struct {
	mu   sync.RWMutex
	n    int
	in   inner
	list [2]inner
	once sync.Once
	wg   sync.WaitGroup
	hits atomic.Int64
	m    map[string]int
}
func (s *store) use() int {
	s.mu.Lock(); defer s.mu.Unlock()
	s.in.mu.Lock(); defer s.in.mu.Unlock()
	s.list[1].mu.Lock(); defer s.list[1].mu.Unlock()
	s.once.Do(func() { s.n += 1000 })
	s.wg.Add(1); s.wg.Done(); s.wg.Wait()
	return s.n + s.in.k*10 + s.list[1].k*100 + int(s.hits.Add(1)) + s.m["a"]
}

var global = store{n: 1, in: inner{k: 2}, m: map[string]int{"a": 5}}
var lock = sync.Mutex{}
var many = []store{{n: 1}, {n: 2, list: [2]inner{{}, {k: 3}}}}
var byName = map[string]*store{"a": {n: 3}}
var made = newStore(4)

func newStore(n int) store { return store{n: n} }
func newStores() (store, error) { if len(many) > 5 { return store{}, errors.New("many") }; return newStore(6), nil }

func globals() int { lock.Lock(); lock.Unlock(); return global.use()*10 + global.use() }
func elements() int { return many[0].use()*10000 + many[1].use() + byName["a"].use() }
func local() int { s := store{n: 7, mu: sync.RWMutex{}, in: inner{sync.Mutex{}, 1}}; return s.use() }
func empty() int { s := store{}; return s.use() }
func assigned() int { var s store; s.n = 5; s.once.Do(func() {}); s = store{n: 6}; return s.use() }
func throughPointer() int { p := &store{n: 1}; q := p; *q = store{n: 2}; p.in = inner{k: 4}; return p.use() }
func results() int { a := newStore(8); b, err := newStores(); if err != nil { return 0 }; return a.use()*10000 + b.use() + made.use() }
func inLoop() int { n := 0; for i := range 3 { s := store{n: i}; n = n*7 + s.use() }; return n }
func ofArray() int { a := [2]store{{n: 1}, {n: 2}}; return a[0].use()*10000 + a[1].use() }
`

func TestLiteralsSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, literalPrograms, []string{"globals", "elements", "local", "empty", "assigned", "throughPointer", "results", "inLoop", "ofArray"})
}

// Assigning to a variable with a lock in it is an ordinary write of the lock.
func TestLiteralRules(t *testing.T) {
	t.Parallel()
	const header = `package p

import ("sync"; "sync/atomic")

type store struct { mu sync.Mutex; rw sync.RWMutex; wg sync.WaitGroup; once sync.Once; hits atomic.Int32; n int }
var s = store{n: 1}

//tla:model
`
	tests := []struct {
		name, body string
		want       Kind
		text       string // in the report
	}{
		{"guarded", `func model() { go add(); add(); }
func add() { s.mu.Lock(); s.n++; s.mu.Unlock() }`, "", ""},
		{"while it is locked", `func model() { go func() { s.mu.Lock(); s.mu.Unlock() }(); s = store{n: 2} }`, DataRace, "lock s.mu"},
		{"while it is read-locked", `func model() { go func() { s.rw.RLock(); s.rw.RUnlock() }(); s.rw = sync.RWMutex{} }`, DataRace, "read-lock s.rw"},
		{"while it is waited for", `func model() { go func() { s.wg.Wait() }(); s.wg = sync.WaitGroup{} }`, DataRace, "wait for s.wg"},
		{"while it runs", `func model() { go func() { s.once.Do(func() {}) }(); s.once = sync.Once{} }`, DataRace, "sync.Once"},
		{"while it is added to", `func model() { go func() { s.hits.Add(1) }(); s.hits = atomic.Int32{} }`, DataRace, "add to s.hits"},
		{"while a goroutine finishes", `func model() { s.wg.Go(func() {}); s.wg = sync.WaitGroup{} }`, DataRace, "done s.wg"},
		{"while a deferred unlock is left", `func model() { go func() { s.mu.Lock(); defer s.mu.Unlock() }(); s.mu = sync.Mutex{} }`, DataRace, "lock s.mu"},
		{"another field", `func model() { go func() { s.mu.Lock(); s.mu.Unlock() }(); s.rw = sync.RWMutex{} }`, "", ""},
		{"after all are done", `func model() { s.wg.Add(1); go func() { s.mu.Lock(); s.mu.Unlock(); s.wg.Done() }(); s.wg.Wait(); s.mu = sync.Mutex{} }`, "", ""},
		{"unlock of a new mutex", `func model() { s.mu.Lock(); s = store{}; s.mu.Unlock() }`, BadUnlock, "unlock s.mu"},
		{"runs again", `func model() { s.once.Do(func() { s.n++ }); s.once = sync.Once{}; s.once.Do(func() { s.n++ }); if s.n == 3 { panic("twice") } }`, Panic, "twice"},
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
