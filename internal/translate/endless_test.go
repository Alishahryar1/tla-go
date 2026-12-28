package translate_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/translate"
)

const loopVariables = `package p

import "sync"

var (
	mu    sync.Mutex
	c     chan int
	x, n  int
	s     []int
	m     map[int]int
	text  string
	small int8
	arr   [3]int
)

//tla:model
func model() {}
`

// TestEndlessLoops checks which loops are taken to end or to synchronize.
func TestEndlessLoops(t *testing.T) {
	t.Parallel()

	var text strings.Builder

	text.WriteString(loopVariables)

	for i, body := range ending() {
		fmt.Fprintf(&text, "\nfunc ends%d(limit int) { %s }\n", i, body)
	}

	for i, body := range unending() {
		fmt.Fprintf(&text, "\nfunc mayNot%d(limit int) { %s }\n", i, body)
	}

	dir := t.TempDir()

	for name, data := range map[string]string{"go.mod": "module p\n\ngo 1.26\n", "p.go": text.String()} {
		err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0o600)
		if err != nil {
			t.Fatal(err)
		}
	}

	pkg, err := translate.Load(dir)
	if err != nil {
		t.Fatal(err)
	}

	found := pkg.MayNotEnd()

	for i, body := range ending() {
		if found[fmt.Sprintf("ends%d", i)] {
			t.Errorf("not known to end: %s", body)
		}
	}

	for i, body := range unending() {
		if !found[fmt.Sprintf("mayNot%d", i)] {
			t.Errorf("taken to end: %s", body)
		}
	}
}

// ending returns loops that end or synchronize.
func ending() []string {
	return []string{
		`for range 3 { x++ }`,
		`for i := range n { x = i }`,
		`for i := range s { x = i }`,
		`for _, v := range s { x += v }`,
		`for i, v := range arr { x += i * v }`,
		`for i := 0; i < limit; i++ { x++ }`,
		`for i := 0; i < len(arr); i++ { if x == 1 { continue }; x++ }`,
		`for i := 0; i <= 5; i++ { x++ }`,
		`for i := len(arr); i > 0; i-- { x++ }`,
		`for i := 9; i >= 0; i-- { x++ }`,
		`for i := 0; i < 3; i++ { for j := 0; j < i; j++ { x++ } }`,
		`for i := range 3 { if i == x { break } }`,
		`for _, r := range text { x = int(r) }`,
		`for { mu.Lock(); x++; mu.Unlock() }`,
		`for v := range c { x = v }`,
		`for { select { case <-c: x++; default: x-- } }`,
		`if x == 1 { return }; x++`,
	}
}

// unending returns loops that may go on forever.
func unending() []string {
	return []string{
		`for { }`,
		`for x == 0 { }`,
		`for { x++ }`,
		`for i := 0; i < x; i++ { }`,                   // which reads x each time
		`for i := 0; i < limit; i += x { x++ }`,        // by any step
		`for i := 0; i < 3; { x++ }`,                   // by none
		`for i := 0; i < 9; i++ { if x == 1 { i-- } }`, // in both directions
		`for i := 0; i < 9; i-- { x++ }`,               // away from the limit
		`for i := 0; i != limit; i++ { x++ }`,          // past the limit
		`for i := uint(9); i >= 0; i-- { x++ }`,        // which always is
		`for i := small; i <= 127; i++ { x++ }`,        // which always is
		`for k := range m { m[k+1] = 1 }`,              // which may go to the new ones
		`for { if x == 1 { mu.Lock(); mu.Unlock() } }`, // only sometimes
		`for { for range 3 { x++ } }`,                  // around one that ends
		`for range 3 { for x == 1 { } }`,               // in one that ends
		`for i := 0; ; i++ { if i < 3 { x++ } else { x-- } }`,
		`i := 0; if x == 1 { goto in }; out: i++; in: x++; if x < 9 { goto out }`,
		`for i := 0; i < 9; i++ { for { i = 0; if x == 1 { break } } }`,
	}
}
