package translate

import (
	"cmp"
	"fmt"
	"slices"
	"strings"
)

// A large program has thousands of points, and in each state TLC has to find what holds for
// the ones that the goroutines are at. It goes through the cases of a CASE one by one, and
// through all of a disjunction. So the module numbers the points, and searches for them in a
// tree of comparisons.

// numbered is what holds for a goroutine at a point, as TLA+.
type numbered struct {
	place *point
	text  string
}

// numberRules returns the numbers of all points, by pc.
func (c *compiler) numberRules() string {
	points := c.allPoints()

	numbers := make([]string, len(points))
	for i, place := range points {
		numbers[i] = fmt.Sprintf("%s |-> %d", place.pc, place.number)
	}

	return "\\* The numbers of the pcs.\nNumbers == [" + strings.Join(numbers, ", ") + "]\n\n"
}

// search returns an expression for what holds at the pc that where is, as TLA+, or other if that is
// none of the points in cases.
func search(where string, cases []numbered, other string) string {
	if len(cases) == 0 {
		return other
	}

	cases = slices.SortedFunc(slices.Values(cases), func(a, b numbered) int {
		return cmp.Compare(a.place.number, b.place.number)
	})

	return fmt.Sprintf("LET point == Numbers[%s] IN\n  %s", where, searchTree(cases, other, "\n  "))
}

// searchTree returns the search for point in cases. Each of its lines starts with newline.
func searchTree(cases []numbered, other, newline string) string {
	if len(cases) == 1 {
		return fmt.Sprintf("IF point = %d THEN %s ELSE %s", cases[0].place.number, cases[0].text, other)
	}

	const parts = 2

	half := len(cases) / parts
	deeper := newline + " "

	return fmt.Sprintf("IF point <= %d%sTHEN %s%sELSE %s", cases[half-1].place.number,
		newline, searchTree(cases[:half], other, deeper), newline, searchTree(cases[half:], other, deeper))
}
