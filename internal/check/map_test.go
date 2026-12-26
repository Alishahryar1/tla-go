package check

import (
	"fmt"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

const mapPrograms = `
type pair struct { a, b int }
type named struct { v any; s string }
type registry struct { byName map[string]*pair; count int }
type set map[int]bool
func (s set) add(n int) set { s[n] = true; return s }
type shape interface{ area() int }
type square int
func (s square) area() int { return int(s * s) }

func basics() (n int) {
	bit := 1
	check := func(ok bool) { if ok { n += bit }; bit *= 2 }
	m := make(map[string]int)
	v, ok := m["a"]
	check(v == 0 && !ok && len(m) == 0)
	m["a"] = 3
	m["b"]++
	m["b"] += 4
	v, ok = m["b"]
	check(v == 5 && ok && len(m) == 2 && m["a"] == 3)
	m["a"] = 0
	v, ok = m["a"]
	check(v == 0 && ok && len(m) == 2)
	delete(m, "a"); delete(m, "x")
	_, ok = m["a"]
	check(!ok && len(m) == 1)
	clear(m)
	check(len(m) == 0 && m["b"] == 0 && m != nil)
	return n
}
func nilMap() (n int) {
	var m map[int]int
	v, ok := m[1]
	delete(m, 1); clear(m)
	for range m { n += 100 }
	if m == nil && len(m) == 0 && v == 0 && !ok { n++ }
	return n
}
func literals() int {
	m := map[int]string{1: "a", 2: "b", -3: "c"}
	g := map[pair]pair{{1, 2}: {3, 4}, {5, 6}: {7, 8}}
	if m[1]+m[2]+m[-3] == "abc" && g[pair{5, 6}].b == 8 && g[pair{5, 7}] == (pair{}) { return len(m)*10 + len(g) }
	return 0
}
func shares() int {
	m := map[int]int{1: 1}
	o := m
	change(o)
	return m[1]*100 + m[2]*10 + len(m)
}
func change(m map[int]int) { m[1] = 5; m[2] = 6; m = nil; _ = m }
func keyTypes() (n int) {
	p, q := &pair{1, 2}, &pair{1, 2}
	byPtr := map[*pair]int{p: 1, q: 2}
	if byPtr[p] == 1 && byPtr[q] == 2 && byPtr[nil] == 0 { n += 1 }
	byArray := map[[2]string]int{{"a", "b"}: 3}
	if byArray[[2]string{"a", "b"}] == 3 && byArray[[2]string{"b", "a"}] == 0 { n += 2 }
	byBool := map[bool]int{true: 4}
	if byBool[true] == 4 && byBool[false] == 0 { n += 4 }
	c := make(chan int)
	byChan := map[chan int]bool{c: true}
	if byChan[c] && !byChan[nil] { n += 8 }
	return n
}
func anyKeys() (n int) {
	m := map[any]int{1: 1, "1": 2, int8(1): 3, true: 4, nil: 5, pair{1, 2}: 6, square(1): 7}
	if len(m) == 7 && m[1] == 1 && m["1"] == 2 && m[int8(1)] == 3 && m[true] == 4 && m[nil] == 5 { n += 1 }
	if m[pair{1, 2}] == 6 && m[pair{2, 1}] == 0 && m[square(1)] == 7 && m[int16(1)] == 0 { n += 2 }
	s := map[named]int{{1, "a"}: 1, {"x", "a"}: 2, {named{2, "b"}, "a"}: 3}
	if s[named{"x", "a"}] == 2 && s[named{named{2, "b"}, "a"}] == 3 && s[named{nil, "a"}] == 0 { n += 4 }
	delete(m, any(1)); delete(m, any("1"))
	if len(m) == 5 && m[int8(1)] == 3 { n += 8 }
	return n
}
func values() (n int) {
	slices := map[string][]int{}
	slices["a"] = append(slices["a"], 1)
	slices["a"] = append(slices["a"], 2)
	if len(slices["a"]) == 2 && slices["a"][1] == 2 && slices["b"] == nil { n += 1 }
	nested := map[int]map[int]int{}
	if nested[1] == nil { nested[1] = map[int]int{} }
	nested[1][2] = 3
	if nested[1][2] == 3 && nested[2][2] == 0 { n += 2 }
	r := registry{byName: map[string]*pair{"x": {1, 2}}}
	r.byName["x"].b = 9
	if r.byName["x"].b == 9 && r.byName["y"] == nil { n += 4 }
	funcs := map[string]func(int) int{"double": func(i int) int { return 2 * i }}
	if funcs["double"](4) == 8 && funcs["half"] == nil { n += 8 }
	shapes := map[string]shape{"s": square(3)}
	if shapes["s"].area() == 9 { n += 16 }
	st := map[int]pair{1: {1, 2}}
	p := st[1]
	p.a = 7
	if st[1].a == 1 { n += 32 }
	return n
}
func methods() int { s := set{}; s.add(1).add(2).add(1); if s[1] && !s[3] { return len(s) }; return 0 }
func ranges() int {
	m := map[int]int{1: 10, 2: 20, 3: 30}
	keys, vals, rounds := 0, 0, 0
	for k, v := range m { keys += k; vals += v }
	for k := range m { keys += k }
	for range m { rounds++ }
	return keys*10000 + vals*10 + rounds
}
func rangeAndDelete() int {
	m := map[int]bool{1: true, 2: false, 3: true, 4: false}
	for k, keep := range m { if !keep { delete(m, k) } }
	if !m[1] || !m[3] { return 0 }
	return len(m)
}
func rangeAndChange() int {
	m := map[int]int{1: 1, 2: 2, 3: 3}
	n := 0
	for k := range m { m[k] *= 2; n += m[k] }
	return n*100 + m[1] + m[2] + m[3]
}
func rangeAndClear() int { n := 0; m := map[int]int{1: 1, 2: 2}; for range m { n++; clear(m) }; return n }
func leavesRange() int {
	m := map[int]int{1: 1, 2: 2, 3: 3}
	n := 0
	for range 3 { for range m { n++; break } }
	for k := range m { if k > 0 { return n*10 + first(m) } }
	return 0
}
func first(m map[int]int) int { for _, v := range m { return v*0 + 1 }; return 0 }
func nestedRange() int { n := 0; m := map[int]int{1: 1, 2: 2}; for a := range m { for b := range m { n = n + a*b } }; return n }
func continuesRange() int {
	n := 0
outer:
	for k := range map[int]int{1: 1, 2: 2, 3: 3} {
		for j := range map[int]int{5: 5} { if k == 2 { continue outer }; n += j }
		n += k
	}
	return n
}
func reassigned() int { m := map[int]int{1: 1, 2: 2}; n := 0; for k := range m { m = nil; n += k }; return n }
func deferred() int { m := map[int]int{1: 1, 2: 2}; func() { k := 1; defer delete(m, k); k = 2; m[3] = 3 }(); return len(m)*10 + m[2] }
func captured() int { m := map[string]int{}; inc := func(s string) { m[s]++ }; inc("a"); inc("a"); inc("b"); return m["a"]*10 + m["b"] }
func initialized() int { return primes[2] + primes[3] + len(primes)*100 + squares[3] }
var primes = map[int]int{2: 20, 3: 30}
var squares = map[int]int{}
func init() { for i := range 4 { squares[i] = i * i } }
var unused = map[string]float64{"a": 1.5}
`

func TestMapsSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, mapPrograms, []string{"basics", "nilMap", "literals", "shares", "keyTypes", "anyKeys", "values", "methods",
		"ranges", "rangeAndDelete", "rangeAndChange", "rangeAndClear", "leavesRange", "nestedRange", "continuesRange",
		"reassigned", "deferred", "captured", "initialized"})
}

func TestMapRules(t *testing.T) {
	t.Parallel()
	const header = `package p

import "sync"

type key struct{ v any }
var mu sync.Mutex
var m = map[string]int{"a": 1}
var none map[string]int
var anys = map[any]int{}
var list any = []int{1}
var x int

`
	tests := []struct {
		name, body string
		want       Kind
		text       string // in the report
	}{
		{"two writes", `//tla:model
func model() { go func() { m["a"] = 2 }(); m["b"] = 3 }`, DataRace, `write m["b"]`},
		{"read and write", `//tla:model
func model() { go func() { m["a"] = 2 }(); x = m["b"] }`, DataRace, `read m["b"]`},
		{"two reads", `//tla:model
func model() { go func() { _ = m["a"] }(); x = m["a"] + len(m); for range m { x++ } }`, "", ""},
		{"delete", `//tla:model
func model() { go delete2(); x = m["a"] }
func delete2() { delete(m, "a") }`, DataRace, `delete m["a"]`},
		{"deferred delete", `//tla:model
func model() { go func() { defer delete(m, "a") }(); x = m["a"] }`, DataRace, `delete m["a"] (deferred)`},
		{"clear", `//tla:model
func model() { go func() { clear(m) }(); x = m["a"] }`, DataRace, "clear m"},
		{"length", `//tla:model
func model() { go func() { m["b"] = 1 }(); x = len(m) }`, DataRace, "read len(m)"},
		{"range", `//tla:model
func model() { go func() { m["b"] = 1 }(); for range m { } }`, DataRace, "range over m"},
		{"nil maps do not race", `//tla:model
func model() { go func() { delete(none, "a"); clear(none) }(); _ = none["a"]; x = len(none) }`, "", ""},
		{"different maps", `//tla:model
func model() { a, b := map[int]int{}, map[int]int{}; done := make(chan bool); go func() { a[1] = 1; done <- true }(); b[1] = 1; <-done; if len(a)+len(b) != 2 { panic("lost") } }`, "", ""},
		{"with a mutex", `func add(k string) { mu.Lock(); defer mu.Unlock(); m[k]++ }
//tla:model
func model() { go add("a"); add("a") }
//tla:invariant
func small() bool { return m["a"] <= 3 }`, "", ""},
		{"check and act", `func once(k string) { mu.Lock(); _, ok := m[k]; mu.Unlock(); if !ok { mu.Lock(); m[k]++; mu.Unlock() } }
//tla:model
func model() { go once("b"); once("b") }
//tla:invariant
func single() bool { return m["b"] <= 1 }`, Invariant, `write m[k]`},
		{"write to nil", `//tla:model
func model() { none["a"] = 1 }`, Panic, "assignment to entry in nil map"},
		{"unhashable key", `//tla:model
func model() { anys[list] = 1 }`, Panic, "hash of unhashable type"},
		{"unhashable key in a struct", `//tla:model
func model() { s := map[key]int{}; x = s[key{list}] }`, Panic, "hash of unhashable type"},
		{"unhashable key in a boxed struct", `//tla:model
func model() { x = anys[key{key{list}}] }`, Panic, "hash of unhashable type"},
		{"unhashable key of a nil map", `//tla:model
func model() { var n map[any]int; delete(n, list) }`, Panic, "hash of unhashable type"},
		{"deferred unhashable key", `//tla:model
func model() { defer delete(anys, list); x = 1 }`, Panic, "hash of unhashable type"},
		{"hashable keys", `//tla:model
func model() { anys[key{1}] = 1; anys[key{key{2}}] = 1; anys[&list] = 1; if len(anys) != 3 { panic("lost") } }`, "", ""},
		{"function that is not in the map", `var hooks = map[string]func(){"a": func() {}}
//tla:model
func model() { hooks["a"](); hooks["b"]() }`, Panic, "nil"},
		{"range that lets go of the lock", `//tla:model
func model() {
	m["b"] = 2
	go func() { mu.Lock(); delete(m, "a"); mu.Unlock() }()
	mu.Lock()
	for k := range m { mu.Unlock(); mu.Lock(); if _, ok := m[k]; !ok { panic("gone") } }
	mu.Unlock()
}`, Panic, `range over m: "a"`},
		{"endless server", `//tla:model
func model() { for { mu.Lock(); for k := range m { if k == "a" { break } }; for range m { }; mu.Unlock() } }`, "", ""},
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

// What a loop over a map can give, according to the Go specification.
func TestMapOrder(t *testing.T) {
	t.Parallel()
	const loop = `n := 0; first := true; for k := range m { n = n*10 + k; if n > 9999 { break }; if first { first = false; %s } }; got = n`
	tests := []struct {
		name, body    string
		can, canNever []int
	}{
		{"any order", "", []int{123, 132, 213, 231, 312, 321}, []int{12, 1, 0, 1123}},
		{"deleted", "delete(m, 3)", []int{12, 21, 312, 321}, []int{123, 132, 32}},
		{"added", "m[4] = 4", []int{123, 1423, 3214, 3241}, []int{4123, 12344, 12}},
		{"deleted and added again", "for i := range 3 { delete(m, i+1) }; m[2] = 2", []int{1, 12, 22, 2}, []int{122, 13}},
		{"cleared", "clear(m); m[1] = 1", []int{1, 11, 2, 21}, []int{12, 22}},
	}
	for _, tt := range tests {
		for i, v := range append(tt.can, tt.canNever...) {
			t.Run(fmt.Sprintf("%s/%d", tt.name, v), func(t *testing.T) {
				shard.Parallel(t)
				violation := checkOne(t, writePackage(t, fmt.Sprintf(`package p

var got = -1

//tla:model
func model() { m := map[int]int{1: 1, 2: 2, 3: 3}; `+loop+` }

//tla:invariant
func never() bool { return got != %d }
`, tt.body, v))).Violation
				if reached := violation != nil && violation.Rule == "never"; reached != (i < len(tt.can)) {
					t.Errorf("reached = %v, violation = %+v", reached, violation)
				}
			})
		}
	}
}

// An invariant must hold for every order of the loops in it.
func TestMapsInInvariants(t *testing.T) {
	t.Parallel()
	const header = `package p

import "sync"

type account struct{ balance int }
var mu sync.Mutex
var m = map[string]int{"a": 1, "b": 2, "c": 3}
var accounts = map[int]*account{1: {5}, 2: {5}}
var ids = []int{1, 2, 3, 2}

func total() int { n := 0; for _, a := range accounts { n += a.balance }; return n }
func distinct(ids []int) bool { seen := map[int]bool{}; for _, id := range ids { if seen[id] { return false }; seen[id] = true }; return len(seen) == len(ids) }
func move(n int) { mu.Lock(); accounts[1].balance -= n; accounts[2].balance += n; mu.Unlock() }

//tla:model
func model() { go move(1); move(2) }

//tla:invariant
`
	tests := []struct {
		name, body string
		holds      bool
	}{
		{"lookup", `func inv() bool { v, ok := m["b"]; _, no := m["x"]; return v == 2 && ok && !no && len(m) == 3 && m["y"] == 0 }`, true},
		{"sum in the middle", `func inv() bool { return total() == 10 }`, false},
		{"every entry", `func inv() bool { for k, v := range m { if v == 0 || k == "" { return false } }; return true }`, true},
		{"last one in some order", `func inv() bool { last := 0; for _, v := range m { last = v }; return last != 1 }`, false},
		{"first one in some order", `func inv() bool { for k := range m { return k != "c" }; return false }`, false},
		{"two loops", `func inv() bool { n := 0; for k := range m { for l := range m { if k == l { n++ } } }; return n == 3 }`, true},
		{"local map", `func inv() bool { return distinct(ids[:3]) && !distinct(ids) }`, true},
		{"local map that changes", `func inv() bool { c := map[string]int{}; for k, v := range m { c[k] = v }; delete(c, "a"); n := len(c); clear(c); return n == 2 && len(c) == 0 }`, true},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			v := checkOne(t, writePackage(t, header+tt.body+"\n")).Violation
			if (v == nil) != tt.holds || v != nil && v.Rule != "inv" {
				t.Errorf("violation = %+v, want holds = %v", v, tt.holds)
			}
		})
	}
}

func TestShowsMaps(t *testing.T) {
	shard.Parallel(t)
	v := checkOne(t, writePackage(t, `package p

type point struct{ x, y int }
var ages map[string]int
var grid = map[point]*point{{2, 1}: {3, 4}, {1, 2}: nil}
var nums = map[int]bool{}
var kinds = map[any]string{1: "int", "b": "string"}
var deep = map[int]map[int]map[int]int{1: {2: {3: 4}}}

//tla:model
func model() { ages = map[string]int{"z": 1}; ages["b"] = 2; for i := range 12 { nums[i] = true }; if len(grid)+len(kinds)+len(deep) == 5 { panic("stop") } }
`)).Violation
	if v == nil {
		t.Fatal("no violation")
	}
	first, last := v.Steps[0].Vars, v.Steps[len(v.Steps)-1].Vars
	if first["nums"] != "map[]" {
		t.Errorf("at first nums is shown as %s", first["nums"])
	}
	for name, want := range map[string]string{
		"ages":  `map["b":2 "z":1]`,
		"grid":  "map[{x:1 y:2}:nil {x:2 y:1}:&{x:3 y:4}]",
		"nums":  "map[0:true 1:true 2:true 3:true 4:true 5:true 6:true 7:true 8:true 9:true ...]",
		"kinds": `map["b":"string" 1:"int"]`,
	} {
		if last[name] != want {
			t.Errorf("%s is shown as %s, want %s", name, last[name], want)
		}
	}
	if !strings.Contains(last["deep"], "map[...]") {
		t.Errorf("deep is shown as %s", last["deep"])
	}
}
