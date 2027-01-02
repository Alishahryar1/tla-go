package check_test

import (
	"testing"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
)

// TestLoopsDoNotTakeTurns checks that goroutines do not take turns in each round of their loops.
// Otherwise, these two would have more than 100 * 100 states. What happens after they have gone
// round more often than they may at once is found too.
func TestLoopsDoNotTakeTurns(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	prog := program{name: "", text: `package p

import "sync"

type list struct{ next *list }

func made(n int) *list {
	var l *list
	for range n { l = &list{l} }
	return l
}

func length(l *list) int {
	n := 0
	for ; l != nil; l = l.next { n++ }
	return n
}

//tla:model
func walks() {
	l := made(100)
	var wg sync.WaitGroup
	for range 2 { wg.Go(func() { if length(l) != 100 { panic("other") } }) }
	wg.Wait()
}

//tla:model
func writes() {
	l := made(100)
	go length(l)
	l.next.next = nil
}
`, others: nil}

	results, err := check.Check(t.Context(), prog.write(t), options(t))
	if err != nil {
		t.Fatal(err)
	}

	const most = 2000
	if results[0].Violation != nil || results[0].States > most {
		t.Errorf("got %+v, want at most %d states and no violation", results[0], most)
	}

	if found := results[1].Violation; found == nil || found.Kind != check.DataRace {
		t.Errorf("got %+v, want a data race", results[1])
	}
}
