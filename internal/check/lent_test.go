package check_test

import (
	"crypto/sha256"
	"fmt"
	"strconv"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// TestLentVariables checks random programs whose functions pass on, keep and return pointers
// to variables twice: once as usual, and once with each use of what a function is given as a
// step that others can notice. Both must find a data race, or that there is none.
func TestLentVariables(t *testing.T) {
	t.Parallel()

	for seed := range programCount(t, 60) {
		t.Run(strconv.Itoa(seed), func(t *testing.T) {
			shard.Select(t)
			t.Parallel()

			prog := program{name: "", text: lendingProgram(strconv.Itoa(seed)), others: nil}
			dir := prog.write(t)

			opts := options(t)
			lent := outcomeOf(t, dir, opts)

			opts.EveryOrder = true
			all := outcomeOf(t, dir, opts)

			t.Logf("%s with %d states, and %s with %d", lent.kind, lent.states, all.kind, all.states)

			if lent.kind != all.kind {
				t.Errorf("got %s, but %s if nothing is lent:\n%s", lent.kind, all.kind, prog.text)
			}
		})
	}
}

// TestLendingTakesNoSteps checks that a method that changes a variable of its caller takes as
// few states as the same code in the caller.
func TestLendingTakesNoSteps(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const text = `package p

type box struct{ n int }

func (b *box) add() { b.n++ }

//tla:model
func model() {
	for range 2 {
		go func() { var b box; %s; if b.n != 2 { panic("wrong") } }()
	}
}
`

	count := func(code string) int {
		prog := program{name: "", text: fmt.Sprintf(text, code), others: nil}

		return outcomeOf(t, prog.write(t), options(t)).states
	}

	if got, want := count("b.add(); b.add()"), count("b.n++; b.n++"); got != want {
		t.Errorf("got %d states with a method, want %d as without it", got, want)
	}
}

// lendingProgram returns a program in which another goroutine changes what kept points to.
func lendingProgram(name string) string {
	gen := &generator{bytes: sha256.Sum256([]byte("lent " + name)), next: 0, holds: false, loops: false}

	var text strings.Builder

	text.WriteString(`package p

import "sync"

type box struct { n int; next *box }

func inc(n *int) { *n++ }

var (
	mu   sync.Mutex
	kept = new(box)
)

func keep(a *box) { mu.Lock(); kept = a; mu.Unlock() }
func get() *box { mu.Lock(); defer mu.Unlock(); return kept }
`)

	for number := range 3 {
		fmt.Fprintf(&text, "func f%d(a, b *box, n int) *box {\nif n == 0 { return %s }\n%sreturn %s\n}\n",
			number, gen.box(false), gen.lending(3, "n-1"), gen.box(false))
	}

	text.WriteString("//tla:model\nfunc model() {\ngo func() { get().n = 1 }()\na, b := new(box), new(box)\n" +
		gen.lending(4, "2") + "a.n++\nb.n++\n}\n")

	return text.String()
}

// box returns a pointer to a box. It is new only if fresh allows that.
func (g *generator) box(fresh bool) string {
	if fresh && g.pick(4) == 0 {
		return "new(box)"
	}

	return g.one("a", "b")
}

// lending returns up to most statements that use a and b. Calls in them are depth deep.
func (g *generator) lending(most int, depth string) string {
	var text strings.Builder

	for range 1 + g.pick(most) {
		one := g.box(false)
		call := fmt.Sprintf("f%d(%s, %s, %s)", g.pick(3), g.box(true), g.box(true), depth)

		text.WriteString(g.one(call, call, call, one+" = "+call, "defer "+call,
			"keep("+one+")", one+".next = "+g.box(true), "if next := "+one+".next; next != nil { next.n++ }",
			"inc(&"+one+".n)", "func() { "+one+".n++ }()", one+".n++", one+".n++") + "\n")
	}

	return text.String()
}

// TestTemporaryVariables checks that states count as the same if they only differ in what is left
// in variables that nothing can use anymore, such as the last key that a loop got.
func TestTemporaryVariables(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const text = `package p

type pair struct{ key, val int }

var x, sum int

//tla:model
func model() {
	x++ // so that all else is not done before TLC starts
	numbers := map[int]int{1: 1, 2: 2, 3: 3}
	for key, val := range numbers {
		%s
	}
	x++
	x--
	x++
	if sum != 6 { panic("wrong") }
}
`

	count := func(code string) int {
		prog := program{name: "", text: fmt.Sprintf(text, code), others: nil}

		return outcomeOf(t, prog.write(t), options(t)).states
	}

	without := count("_ = key; sum += val")
	if got := count("pairs := [1]pair{{key, val}}; one := pairs[0]; sum += one.val"); got != without {
		t.Errorf("got %d states with temporary variables, want %d as without them", got, without)
	}
}

// TestLocalLoops checks that a loop takes few states if no other goroutine can notice what it does.
func TestLocalLoops(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const text = `package p

var x int

//tla:model
func model() {
	x++ // so that all else is not done before TLC starts
	sum := 0
	for i := range 1000 { sum += i }
	x = sum
	if x != 499500 { panic("wrong") }
}
`

	const enough = 30

	prog := program{name: "", text: text, others: nil}
	if got := outcomeOf(t, prog.write(t), options(t)); got.kind != "ok" || got.states > enough {
		t.Errorf("got %s with %d states, want ok with at most %d", got.kind, got.states, enough)
	}
}

// TestEndlessLocalLoops checks that a goroutine whose loop never ends does not keep the others
// from running, however long its body is.
func TestEndlessLocalLoops(t *testing.T) {
	t.Parallel()

	const text = `package p

var x int

func odd(n int) bool { if n == 0 { return false }; return !odd(n - 1) }

//tla:model
func model() {
	go func() { x++; panic("found") }()
	odd(40)
	for { odd(%d) } // goroutine 1 goes first if it can
}
`

	for _, calls := range []int{0, 1, 24, 45, 50, 90, 175} {
		t.Run(strconv.Itoa(calls), func(t *testing.T) {
			shard.Select(t)
			t.Parallel()

			prog := program{name: "", text: fmt.Sprintf(text, calls), others: nil}
			if got := outcomeOf(t, prog.write(t), options(t)); got.kind != "panic" {
				t.Errorf("got %s with %d states, want panic", got.kind, got.states)
			}
		})
	}
}
