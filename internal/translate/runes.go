package translate

import (
	"fmt"
	"maps"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"

	"golang.org/x/tools/go/ssa"
)

// The functions of package unicode are sets and tables in the model, which has them
// only if it uses them. TLC works each of them out once. They are those of the Go
// version that built this program.

// runeSets has the functions that report whether a rune is of a kind.
func runeSets() map[string]func(rune) bool {
	return map[string]func(rune) bool{
		"isControl": unicode.IsControl, "isDigit": unicode.IsDigit, "isGraphic": unicode.IsGraphic,
		"isLetter": unicode.IsLetter, "isLower": unicode.IsLower, "isMark": unicode.IsMark,
		"isNumber": unicode.IsNumber, "isPrint": unicode.IsPrint, "isPunct": unicode.IsPunct,
		"isSpace": unicode.IsSpace, "isSymbol": unicode.IsSymbol, "isTitle": unicode.IsTitle,
		"isUpper": unicode.IsUpper,
	}
}

// runeTables has the functions from runes to runes.
func runeTables() map[string]func(rune) rune {
	return map[string]func(rune) rune{
		"toUpper": unicode.ToUpper, "toLower": unicode.ToLower, "toTitle": unicode.ToTitle,
		"simpleFold": unicode.SimpleFold,
	}
}

// A runeRange stands for every step'th rune from low to high. A table maps them to
// the runes that are delta further on.
type runeRange struct{ low, high, step, delta rune }

// rangesOf returns ranges of all runes for which delta returns true and a delta.
func rangesOf(delta func(rune) (rune, bool)) []runeRange {
	var ranges []runeRange

	for char := range rune(utf8.MaxRune + 1) {
		diff, ok := delta(char)
		if !ok {
			continue
		}

		if last := len(ranges) - 1; last >= 0 && ranges[last].add(char, diff) {
			continue
		}

		ranges = append(ranges, runeRange{char, char, 1, diff})
	}

	return ranges
}

// add makes char, which is above all others, part of the range if it can.
func (r *runeRange) add(char, delta rune) bool {
	const alternate = 2 // as upper and lower case often do

	step := char - r.high
	if delta != r.delta || step > alternate || r.low != r.high && step != r.step {
		return false
	}

	r.high, r.step = char, step

	return true
}

// runeOperators returns the sets and tables that the module uses.
func (u *usage) runeOperators() string {
	if len(u.runes) == 0 {
		return ""
	}

	var out strings.Builder

	out.WriteString(runeRules)

	sets, tables := runeSets(), runeTables()

	for _, name := range slices.Sorted(maps.Keys(u.runes)) {
		ranges := rangesOf(func(char rune) (rune, bool) {
			if in := sets[name]; in != nil {
				return 0, in(char)
			}

			other := tables[name](char)

			return other - char, other != char
		})

		texts := make([]string, len(ranges))
		for index, part := range ranges {
			texts[index] = fmt.Sprintf("<<%d, %d, %d, %d>>", part.low, part.high, part.step, part.delta)
		}

		const perLine = 6

		lines := make([]string, 0, len(texts)/perLine+1)
		for line := range slices.Chunk(texts, perLine) {
			lines = append(lines, strings.Join(line, ", "))
		}

		fmt.Fprintf(&out, "Runes_%s == <<\n  %s>>\n", name, strings.Join(lines, ",\n  "))
	}

	return out.String()
}

const runeRules = `
\* Runes are given as <<low, high, step, delta>>: every step'th one from low to high.
InRange(r, range) == range[1] <= r /\ r <= range[2] /\ (r - range[1]) % range[3] = 0
IsRune(ranges, r) == \E i \in DOMAIN ranges : InRange(r, ranges[i])
MapRune(ranges, r) ==
  IF IsRune(ranges, r) THEN r + ranges[CHOOSE i \in DOMAIN ranges : InRange(r, ranges[i])][4] ELSE r
`

// isTextFunction reports whether callText translates the function with this name.
func isTextFunction(name string) bool {
	return name == "runeAt" || name == "byteText" || runeSets()[name] != nil || runeTables()[name] != nil
}

// callText translates the call of a function without a body in the replacement of a
// package for text.
func (c *compiler) callText(cur *run, inst *ssa.Call, name string) (string, bool) {
	pos := c.pos(inst)
	arg := func(i int) string { return c.count(cur, inst.Call.Args[i], pos) }

	switch {
	case name == "runeAt":
		text, char := cur.let("rune", c.text("RuneAt(%s, %s)", c.operand(cur, inst.Call.Args[0], pos), arg(1)))

		return text + c.bind(cur, inst, fmt.Sprintf("<<%s, %s>>", c.fromInt(char+"[1]"), c.fromInt(char+"[2]"))), true
	case name == "byteText":
		return c.bind(cur, inst, c.text("ByteText[%s]", c.operand(cur, inst.Call.Args[0], pos))), true
	case runeSets()[name] != nil:
		c.uses.runes[name] = true

		return c.bind(cur, inst, fmt.Sprintf("IsRune(Runes_%s, %s)", name, arg(0))), true
	case runeTables()[name] != nil:
		c.uses.runes[name] = true

		return c.bind(cur, inst, c.fromInt(fmt.Sprintf("MapRune(Runes_%s, %s)", name, arg(0)))), true
	default:
		return "", false
	}
}
