package check_test

import (
	"testing"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
)

// TestMapLoopsTakeOneOrder checks that large maps do not take many states if the order of the
// loops over them cannot matter. With every order, each of these has more than 2^40.
func TestMapLoopsTakeOneOrder(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	prog := program{name: "", text: `package p

import ("maps"; "strings")

var names = made()

func made() map[int]string {
	names := map[int]string{}
	for i := range 40 { names[i] = strings.Repeat("a", i) }
	return names
}

var numbers = reverse(names)

func reverse(from map[int]string) map[string]int {
	to := make(map[string]int, len(from))
	for number, name := range from { to[name] = number }
	return to
}

//tla:model
func model() {
	sum, even, long, large := 0, 0, map[string]bool{}, false
	for name, number := range numbers {
		sum += number
		if number%2 == 0 { even++ }
		if len(name) > 30 { long[strings.ToUpper(name)] = true }
		if number > 30 { large = true }
	}
	if sum != 780 || even != 20 || len(long) != 9 || !large || numbers["aaa"] != 3 { panic("other") }
	same := map[int]string{}
	maps.Copy(same, names)
	for number := range same { if number < 20 { delete(same, number) } }
	if len(same) != 20 || same[20] != names[20] { panic("other copy") }
}
`, others: nil}

	results, err := check.Check(t.Context(), prog.write(t), options(t))
	if err != nil {
		t.Fatal(err)
	}

	const most = 1000
	if results[0].Violation != nil || results[0].States > most {
		t.Errorf("got %+v, want at most %d states and no violation", results[0], most)
	}
}
