package check_test

import (
	"fmt"
	"reflect"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
)

// TestThreads checks that the number of threads makes no difference to the result, for models
// that are large enough for more than one.
func TestThreads(t *testing.T) {
	t.Parallel()

	for name, limit := range map[string]int{"passes": 120, "fails": 110} {
		t.Run(name, func(t *testing.T) {
			shard.Select(t)
			t.Parallel()

			prog := program{name: name, text: fmt.Sprintf(`package p

import "sync/atomic"

var a, b, c atomic.Int64

//tla:invariant
func small() bool { return a.Load()+b.Load()+c.Load() <= %d }

func count(n *atomic.Int64) { for range 40 { n.Add(1) } }

//tla:model
func model() { go count(&a); go count(&b); count(&c) }
`, limit), others: nil}
			dir := prog.write(t)
			opts := options(t)
			opts.Results = "" // as this is about TLC itself

			var results [2][]check.Result

			for index, threads := range []int{1, 0} {
				opts.Workers = threads

				found, err := check.Check(t.Context(), dir, opts)
				if err != nil {
					t.Fatal(err)
				}

				results[index] = found
			}

			if !reflect.DeepEqual(results[0], results[1]) {
				t.Errorf("one thread found %+v, and many found %+v", results[0], results[1])
			}
		})
	}
}
