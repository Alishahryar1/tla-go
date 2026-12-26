package check

import (
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// memoryPrograms are more functions whose results must be the same in Go and
// in the model: structs, pointers, captured variables and defer.
const memoryPrograms = `
type point struct{ x, y int }
type rect struct { min point; on bool; max point }
type node struct { val int; next *node }
type named struct { label string; point; p *point }

func (p point) sum() int { p.x *= 10; return p.x + p.y }
func (p *point) move(d int) { p.x += d; p.y -= d }
func (p *point) xp() *int { return &p.x }

func structCopy() int {
	a := point{1, 2}
	b := a
	b.x = 5
	a.move(3)
	return a.x*1000 + (a.y+5)*100 + b.x*10 + b.y
}
func nested() int {
	r := rect{max: point{7, 8}}
	r.min = r.max
	r.max.x++
	q := r
	q.min.y = 1
	if r.on || q.on { return -1 }
	return r.min.x*1000 + r.min.y*100 + q.max.x*10 + q.min.y
}
func receivers() int { p := point{1, 2}; s := p.sum(); (&p).move(1); return s*100 + p.x*10 + p.y }
func embedded() int { n := named{point: point{3, 4}}; n.move(1); n.p = &n.point; n.p.x *= 5; return n.sum() + n.x }
func swapPtr(a, b *int) { *a, *b = *b, *a }
func pointers() int { a, b := 3, 4; swapPtr(&a, &b); p := &a; q := p; *q += 5; return a*10 + b }
func fieldPtr() int { p := point{1, 2}; swapPtr(&p.x, &p.y); *p.xp() += 3; return p.x*10 + p.y }
func compare() int {
	a, b := point{1, 1}, point{1, 1}
	p, q := &a, &b
	n := 0
	if p == q { n += 1 }
	if p != &b { n += 2 }
	q = p
	if p == q { n += 4 }
	var z *point
	if z == nil { n += 8 }
	if p != nil { n += 16 }
	return n
}
func list() int {
	var head *node
	for i := range 4 { head = &node{i + 1, head} }
	s := 0
	for n := head; n != nil; n = n.next { s = s*10 + n.val }
	return s
}
func returnsStruct(n int) (point, bool) { return point{n, n * 2}, n > 1 }
func structResults() int { p, ok := returnsStruct(3); if !ok { return 0 }; q, _ := returnsStruct(p.y); return q.x + q.y }
func capture() int {
	n := 1
	add := func(d int) { n += d }
	add(2)
	n *= 10
	add(3)
	return n
}
func captureLoop() int {
	var first *int
	s := 0
	for i := 0; i < 3; i++ { // each iteration has its own i
		if first == nil { first = &i }
		func() { s = s*10 + i }()
	}
	return s*10 + *first
}
func nestedClosures() int { a := 1; func() { b := a + 1; func() { a += b; b++ }(); a += b }(); return a }
func boundMethod() int { p := point{1, 2}; f := p.move; f(3); g := p.sum; p.x = 100; return g() + p.x }
func deferOrder() (n int) {
	for i := range 3 { defer func() { n = n*10 + i }() }
	return 5
}
func deferArgs() (n int) {
	x := 1
	defer func(v int) { n += v }(x)
	x = 50
	defer func() { n += x }()
	return 1000
}
func deferBranch(b bool) (n int) {
	defer func() { n++ }()
	if b { return 10 }
	defer func() { n *= 2 }()
	return 20
}
func deferPaths() int { return deferBranch(true)*100 + deferBranch(false) }
func deferMethod() int { p := point{1, 2}; func() { defer p.move(4); defer p.move(p.x); p.x = 9 }(); return p.x*10 + p.y }
func deferNested() int { trail = 1; outer(); return trail }
func outer() { defer mark(2); inner(); mark(3) }
func inner() { defer mark(4); defer func() { defer mark(5); mark(6) }(); mark(7) }
func mark(n int) { trail = trail*10 + n }
func initialized() int { return computed*100 + shared.x*10 + shared.y + fromInit }
var trail int
var base = 2
var computed = twice(base) + 1
func twice(n int) int { return n * 2 }
var shared = &point{x: 3, y: base}
var fromInit int
func init() { fromInit = computed * 1000; shared.move(1) }
var unusedByModel = map[string]int{"a": 1}
`

func TestMemorySameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, "var unusedMessage = strings.Repeat(\"a\", 3)\n"+memoryPrograms, []string{"structCopy", "nested", "receivers",
		"embedded", "pointers", "fieldPtr", "compare", "list", "structResults", "capture", "captureLoop",
		"nestedClosures", "boundMethod", "deferOrder", "deferArgs", "deferPaths", "deferMethod",
		"deferNested", "initialized"})
}

const accountHeader = `package p

import "sync"

type Account struct {
	owner   string
	mu      sync.Mutex
	balance int
	version int
}

var acct = &Account{balance: 100}
var other Account
var total int
var totalMu sync.Mutex
`

func TestConcurrentMemory(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"account checked under one lock", `
func (a *Account) Withdraw(n int) bool {
	a.mu.Lock()
	defer a.mu.Unlock()
	if a.balance < n { return false }
	a.balance -= n
	return true
}
//tla:model
func model() { for range 3 { go acct.Withdraw(60) } }
//tla:invariant
func nonNegative() bool { return acct.balance >= 0 }`, "", ""},
		{"account checked under two locks", `
func (a *Account) enough(n int) bool { a.mu.Lock(); defer a.mu.Unlock(); return a.balance >= n }
func (a *Account) Withdraw(n int) bool {
	if !a.enough(n) { return false }
	a.mu.Lock()
	defer a.mu.Unlock()
	a.balance -= n
	return true
}
//tla:model
func model() { for range 2 { go acct.Withdraw(60) } }
//tla:invariant
func nonNegative() bool { return acct.balance >= 0 }`, Invariant, "a.balance"},
		{"captured variable", `
//tla:model
func model() { n := 0; go func() { n++ }(); go func() { n++ }() }`, DataRace, "n"},
		{"captured variable with captured lock", `
//tla:model
func model() {
	var mu sync.Mutex
	sum := 0
	for i := range 3 { go func() { mu.Lock(); defer mu.Unlock(); sum += i; if sum > 3 { total = sum } }() }
}
//tla:invariant
func small() bool { return total <= 3 }`, "", ""},
		{"captured variable before go", `
//tla:model
func model() { n := 0; n++; go func() { n++ }() }`, "", ""},
		{"captured variable after go", `
//tla:model
func model() { n := 0; go func() { n++ }(); n++ }`, DataRace, "n"},
		{"different fields", `
//tla:model
func model() { go func() { acct.balance++ }(); go func() { acct.version++ }() }`, "", ""},
		{"copy of a struct and a write to its field", `
type pair struct{ a, b int }
var from, to pair
//tla:model
func model() { go func() { to = from }(); go func() { from.b = 1 }() }`, DataRace, "from"},
		{"aliased pointers", `
func inc(p *int) { *p++ }
//tla:model
func model() { p := &acct.balance; go inc(p); go inc(&acct.balance) }`, DataRace, "p"},
		{"distinct objects", `
func inc(p *int) { *p++ }
//tla:model
func model() { go inc(&acct.balance); go inc(&other.balance); go inc(new(int)) }`, "", ""},
		{"lock of the wrong object", `
func (a *Account) add() { a.mu.Lock(); defer a.mu.Unlock(); total++ }
//tla:model
func model() { go acct.add(); go other.add() }`, DataRace, "total"},
		{"transfer deadlock", `
func transfer(a, b *Account) {
	a.mu.Lock(); defer a.mu.Unlock()
	b.mu.Lock(); defer b.mu.Unlock()
	a.balance--; b.balance++
}
//tla:model
func model() { go transfer(acct, &other); go transfer(&other, acct) }`, Deadlock, "lock b.mu"},
		{"return without unlock", `
func leak(n int) { acct.mu.Lock(); if n == 0 { return }; acct.mu.Unlock() }
//tla:model
func model() { go leak(0); go leak(1) }`, Deadlock, "lock acct.mu"},
		{"deferred twice", `
//tla:model
func model() { acct.mu.Lock(); defer acct.mu.Unlock(); defer acct.mu.Unlock() }`, BadUnlock, "unlock acct.mu"},
		{"nil pointer", `
var missing *Account
//tla:model
func model() { missing.balance = 1 }`, Panic, "nil pointer"},
		{"nil depends on timing", `
var current *Account
func set() { totalMu.Lock(); current = acct; totalMu.Unlock() }
func use() { totalMu.Lock(); defer totalMu.Unlock(); current.balance++ }
//tla:model
func model() { go set(); go use() }`, Panic, "nil pointer"},
		{"nil checked first", `
var current *Account
func set() { totalMu.Lock(); current = acct; totalMu.Unlock() }
func use() { totalMu.Lock(); defer totalMu.Unlock(); if current != nil { current.balance++ } }
//tla:model
func model() { go set(); go use() }`, "", ""},
		{"explicit panic", `
//tla:model
func model() { defer totalMu.Unlock(); totalMu.Lock(); if acct.balance == 100 { panic("full") } }`, Panic, "full"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			v := checkOne(t, writePackage(t, accountHeader+tt.body)).Violation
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
				if s.Pos.Line == 0 {
					t.Errorf("no line for %q", s.Action)
				}
			}
			if !strings.Contains(strings.Join(actions, "\n"), tt.text) {
				t.Errorf("the report does not mention %q: %q", tt.text, actions)
			}
		})
	}
}

func TestShowsStructs(t *testing.T) {
	shard.Parallel(t)
	v := checkOne(t, writePackage(t, accountHeader+`
//tla:model
func model() { acct.mu.Lock(); acct.balance = 7 }
//tla:invariant
func notSeven() bool { return acct.balance != 7 }`)).Violation
	if v == nil {
		t.Fatal("no violation")
	}
	if got, want := v.Steps[len(v.Steps)-1].Vars["acct"], "&{owner:\"\" mu:locked balance:7 version:0}"; got != want {
		t.Errorf("acct = %s, want %s", got, want)
	}
}
