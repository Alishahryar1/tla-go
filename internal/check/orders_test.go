package check_test

import (
	"crypto/sha256"
	"fmt"
	"os"
	"strconv"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
)

// programsVar sets how many random programs the tests check that make some.
const programsVar = "TLA_GO_TEST_PROGRAMS"

// TestOrdersThatDoNotMatter checks random programs twice: once with every order of the steps,
// and once without those that should not matter. Both must find that something is wrong, or
// that nothing is.
func TestOrdersThatDoNotMatter(t *testing.T) {
	t.Parallel()

	for seed := range programCount(t, 100) {
		t.Run(strconv.Itoa(seed), func(t *testing.T) {
			shard.Select(t)
			t.Parallel()

			prog := program{name: "", text: randomProgram(strconv.Itoa(seed)), others: nil}
			dir := prog.write(t)

			opts := options(t)
			less := outcomeOf(t, dir, opts)

			opts.EveryOrder = true
			all := outcomeOf(t, dir, opts)

			t.Logf("%s with %d states, and %s with %d in every order", less.kind, less.states, all.kind, all.states)

			if (less.kind == "ok") != (all.kind == "ok") {
				t.Errorf("got %s, but %s in every order:\n%s", less.kind, all.kind, prog.text)
			}
		})
	}
}

// programCount returns programsVar, or usual if that is not set.
func programCount(t *testing.T, usual int) int {
	t.Helper()

	text := os.Getenv(programsVar)
	if text == "" {
		return usual
	}

	count, err := strconv.Atoi(text)
	if err != nil {
		t.Fatal(err)
	}

	return count
}

type outcome struct {
	kind   string
	states int
}

func outcomeOf(t *testing.T, dir string, opts check.Options) outcome {
	t.Helper()

	results, err := check.Check(t.Context(), dir, opts)
	if err != nil {
		t.Fatal(err)
	}

	if results[0].Violation == nil {
		return outcome{"ok", results[0].States}
	}

	return outcome{string(results[0].Violation.Kind), results[0].States}
}

// A generator writes random programs.
type generator struct {
	bytes [sha256.Size]byte // where the choices come from
	next  int

	holds bool // whether nu is locked around the statement
	loops bool // whether there is a loop around it
}

// pick returns a number below num, which is at most 256.
func (g *generator) pick(num int) int {
	if g.next == len(g.bytes) {
		g.bytes, g.next = sha256.Sum256(g.bytes[:]), 0
	}

	g.next++

	return int(g.bytes[g.next-1]) % num
}

func (g *generator) one(texts ...string) string { return texts[g.pick(len(texts))] }

const declarations = `package p

import (
	"sync"
	"sync/atomic"
)

var (
	mu, nu sync.Mutex
	rw     sync.RWMutex
	wg     sync.WaitGroup
	x, y   int
	s      = make([]int, 2)
	m      = map[int]int{}
	n      atomic.Int32
	sm     sync.Map
	once   sync.Once
	c      = make(chan int, %d)
	d      = make(chan int)
)

//tla:model
func model() {
`

// randomProgram returns a program with a few goroutines, which mostly use the variables
// correctly: x and s with mu, y and m with rw.
func randomProgram(name string) string {
	gen := &generator{bytes: sha256.Sum256([]byte(name)), next: 0, holds: false, loops: false}

	var text strings.Builder

	fmt.Fprintf(&text, declarations, gen.pick(3))

	others, joined := 1+gen.pick(2), gen.pick(2) == 0
	done := ""

	if joined {
		fmt.Fprintf(&text, "wg.Add(%d)\n", others)

		done = "wg.Done()\n"
	}

	// Values that are there only for a moment, and an endless loop, matter in few orders.
	first, last, rule := "", gen.block(3), ""

	switch {
	case gen.pick(3) == 0:
		first, last = "mu.Lock()\nx = 1\nx = 0\nmu.Unlock()\n", "rw.Lock()\ny = 1\ny = 0\nrw.Unlock()\n"+last
		rule = fmt.Sprintf("//tla:invariant\nfunc rule() bool { return %s }\n",
			gen.one("x+y < 4", "x != 1 || y != 1", "x == 0 || y == 0", "s[0] == s[1] || x == 0"))
	case !joined && gen.pick(3) == 0:
		last = "for {\n}\n"
	}

	for range others {
		text.WriteString("go func() {\n" + first + gen.block(4) + done + "}()\n")
	}

	text.WriteString(last)

	if joined {
		text.WriteString("wg.Wait()\nx++\ny++\nif x == 3 { panic(\"three\") }\n")
	}

	text.WriteString("}\n" + rule)

	return text.String()
}

// block returns up to most statements.
func (g *generator) block(most int) string {
	var text strings.Builder
	for range 1 + g.pick(most) {
		text.WriteString(g.statement() + "\n")
	}

	return text.String()
}

func (g *generator) statement() string {
	const kinds = 14

	switch g.pick(kinds) {
	case 0:
		return g.withNu()
	case 1:
		return "n.Add(1)"
	case 2:
		return "if n.Load() == " + g.one("0", "1", "2") + " {\n" + g.block(2) + "}"
	case 3:
		return g.one("c <- 1", "<-c", "c <- 1", "<-c", "d <- 1", "<-d")
	case 4, 5:
		comm := g.one("case c <- 1:\n", "case <-c:\n", "case d <- 2:\n", "case <-d:\n")

		return "select {\n" + comm + g.block(1) + g.one("default:\n", "case <-d:\n") + g.block(1) + "}"
	case 6:
		return g.loop()
	case 7:
		return g.one("close(d)", "nu.Unlock()", "mu.Lock()", "if nu.TryLock() {\n"+g.use()+"\nnu.Unlock()\n}",
			"if nu.TryLock() {\n"+g.use()+"\nnu.Unlock()\n}", g.use(), g.use(), g.use())
	case 8:
		return g.one("sm.Store(1, 1)", "sm.Store(2, 1)", "sm.Delete(1)", "once.Do(func() {\n"+g.use()+"\n})",
			"sm.Range(func(key, _ any) bool {\n"+g.use()+"\nreturn key == 1\n})")
	default:
		return g.use()
	}
}

func (g *generator) withNu() string {
	if g.holds {
		return g.use()
	}

	g.holds = true
	defer func() { g.holds = false }()

	return "nu.Lock()\n" + g.block(2) + "nu.Unlock()"
}

// loop returns a loop that ends, one that only another goroutine can end, or an endless one.
func (g *generator) loop() string {
	if g.loops {
		return g.use()
	}

	g.loops = true
	defer func() { g.loops = false }()

	round := "for range 2 {\n" + g.block(2) + "}"

	return g.one(round, round, round, round,
		"for {\n}",
		"for i := 0; ; i = 1 - i {\n_ = i\n}",
		"for x == 1 {\n}",
		"for n.Load() == 0 {\n}",
		"for {\nmu.Lock()\nif x > 0 {\nmu.Unlock()\nbreak\n}\nmu.Unlock()\n}")
}

// use returns statements that use variables, nearly always with the right lock.
func (g *generator) use() string {
	const forgets = 12

	var lock, unlock, text string

	switch g.pick(5) {
	case 0, 1, 2:
		lock, unlock = "mu.Lock()\n", "\nmu.Unlock()"
		one := func() string {
			return g.one("x = 1", "x++", "x = 1\nx = 0", "s[0] = x", "x = s[1]", "s = append(s, 1)", "copy(s, s[1:])",
				"if x == 3 {\npanic(\"x\")\n}")
		}
		text = one() + "\n" + one()
	case 3:
		lock, unlock = "rw.Lock()\n", "\nrw.Unlock()"
		text = g.one("y = 1", "y++", "y = 1\ny = 0", "m[1] = y", "y = m[1]", "delete(m, 1)", "for k := range m {\ny = k\n}",
			"if y == 2 {\npanic(\"y\")\n}")
	default:
		lock, unlock = "rw.RLock()\n", "\nrw.RUnlock()"
		text = g.one("_ = y", "_ = m[1]", "_ = len(m)")
	}

	if g.pick(forgets) == 0 {
		return text
	}

	return lock + text + unlock
}
