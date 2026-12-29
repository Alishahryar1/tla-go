package translate

import (
	"cmp"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"time"

	"golang.org/x/tools/go/ssa"
)

// A program that waits until the text of a time is 03:00, or the second of the day 34200, does
// something that no other time shows. There are too many times to try each. But what it waits for
// is almost always in its code. So these are the times at which the result of a comparison with
// something in the code changes.

// wanted has the constants in the code that a model can get to, and what was found with them.
type wanted struct {
	texts   []string
	numbers []int64
	found   map[any]moments
}

// moments are days, counted from the one on which the program starts, days of the week, and
// seconds of a day.
type moments struct{ dates, weekdays, seconds []int }

const (
	secondsOfDay = int(day / time.Second)
	daysOfWeek   = int(week / day)

	// daysAhead is how far the search goes. Within 40 years, each date comes on each weekday.
	daysAhead = 40 * 366
)

func (c *compiler) wanted() *wanted {
	known := c.pkg.facts.wanted
	if known[c.model] == nil {
		known[c.model] = findWanted(c.pkg.reachable(c.model))
	}

	return known[c.model]
}

func findWanted(functions []*ssa.Function) *wanted {
	texts, numbers := map[string]bool{}, map[int64]bool{}

	for _, function := range functions {
		for _, block := range function.Blocks {
			for _, instr := range block.Instrs {
				note(instr, texts, numbers)
			}
		}
	}

	return &wanted{slices.Sorted(maps.Keys(texts)), slices.Sorted(maps.Keys(numbers)), map[any]moments{}}
}

// note adds the constants that instr uses, apart from the layouts of texts.
func note(instr ssa.Instruction, texts map[string]bool, numbers map[int64]bool) {
	call, isCall := instr.(*ssa.Call)
	if isCall && (timeMethod(call) == methodFormat || timeMethod(call) == "AppendFormat") {
		return
	}

	for _, operand := range instr.Operands(nil) {
		known, ok := (*operand).(*ssa.Const)
		if !ok || known.Value == nil {
			continue
		}

		if num, exact := constant.Int64Val(constant.ToInt(known.Value)); exact {
			numbers[num] = true
		} else if known.Value.Kind() == constant.String {
			texts[constant.StringVal(known.Value)] = true
		}
	}
}

// once returns what find finds, and remembers it for the next time that the program is translated.
func (w *wanted) once(key any, find func() moments) moments {
	found, ok := w.found[key]
	if !ok {
		found = find()
		w.found[key] = found
	}

	return found
}

// withTexts returns when the text of a time with layout is one in the code.
func (w *wanted) withTexts(layout string) moments {
	return w.once(layout, func() moments {
		first := startOfModels().Truncate(day)
		daily, weekly := sameText(layout, day), sameText(layout, week)

		if !weekly && changesInDay(layout) {
			return w.withDates(layout)
		}

		var found moments

		switch {
		case daily:
			found.seconds = w.matches(secondsOfDay, func(num int) string {
				return first.Add(time.Duration(num) * time.Second).Format(layout)
			})
		case !weekly:
			found.dates = w.matches(daysAhead, func(num int) string { return first.AddDate(0, 0, num).Format(layout) })
		default:
			for num := range daysOfWeek {
				date := first.AddDate(0, 0, num)

				seconds := w.matches(secondsOfDay, func(num int) string {
					return date.Add(time.Duration(num) * time.Second).Format(layout)
				})
				if len(seconds) > 0 {
					found.weekdays = append(found.weekdays, int(date.Weekday()))
					found.seconds = append(found.seconds, seconds...)
				}
			}
		}

		return found
	})
}

// withDates does it for a layout with a date and a time of day.
func (w *wanted) withDates(layout string) moments {
	var found moments

	for _, text := range w.texts {
		date, err := time.Parse(layout, text)
		if err != nil {
			continue
		}

		after := date.UTC().Sub(startOfModels().Truncate(day))
		if after < 0 || after > daysAhead*day {
			continue
		}

		found.dates = append(found.dates, int(after/day))
		found.seconds = append(found.seconds, int(after%day/time.Second), int(after%day/time.Second)+1)
	}

	return found
}

// matches returns the numbers below most at which textOf gives a text in the code or no longer
// does.
func (w *wanted) matches(most int, textOf func(int) string) []int {
	var found []int

	before := false

	for num := range most {
		_, now := slices.BinarySearch(w.texts, textOf(num))
		if now || before {
			if num == 0 || textOf(num) != textOf(num-1) {
				found = append(found, num)
			}
		}

		before = now
	}

	return found
}

// sameText reports whether the text of a time with layout, apart from fractions of a second, is
// the same in each cycle.
func sameText(layout string, cycle time.Duration) bool {
	first := time.Date(2001, time.February, 3, 4, 5, 6, 0, time.UTC)
	end := time.Date(2003, time.January, 1, 0, 0, 0, 0, time.UTC) // until then, all parts have been others

	for date := first; date.Before(end); date = date.Add(cycle) {
		if date.Format(layout) != first.Format(layout) {
			return false
		}
	}

	return true
}

// changesInDay reports whether the text of a time with layout tells the time of day.
func changesInDay(layout string) bool {
	first := time.Date(2001, time.February, 3, 4, 5, 6, 0, time.UTC)

	return slices.ContainsFunc([]time.Duration{time.Second, time.Minute, time.Hour, day >> 1},
		func(after time.Duration) bool { return first.Add(after).Format(layout) != first.Format(layout) })
}

// expression is a number that is made of parts of one time.
type expression struct {
	time  ssa.Value
	parts map[datePart]bool
}

// add adds what val is made of, and reports whether it is only made of parts and constants.
func (e *expression) add(val ssa.Value) bool {
	if call, part, ok := partOfTime(val); ok {
		if e.time == nil {
			e.time = call.Call.Args[0]
		}

		e.parts[part] = true

		return sameTime(e.time, call.Call.Args[0])
	}

	switch val := val.(type) {
	case *ssa.Const:
		return true
	case *ssa.BinOp:
		return calculates(val) && e.add(val.X) && e.add(val.Y)
	case *ssa.Convert, *ssa.ChangeType:
		return holdsDates(val.Type()) && e.add(madeOf(val)[0])
	default:
		return false
	}
}

// calculates reports whether oper is one that valueAt can work out.
func calculates(oper *ssa.BinOp) bool {
	return slices.Contains([]token.Token{token.ADD, token.SUB, token.MUL, token.QUO, token.REM}, oper.Op) &&
		holdsDates(oper.Type())
}

// has reports whether one of the parts is from first to last.
func (e *expression) has(first, last datePart) bool {
	return slices.ContainsFunc(slices.Collect(maps.Keys(e.parts)), func(part datePart) bool {
		return first <= part && part <= last
	})
}

// holdsDates reports whether numbers made of parts of a date fit in typ.
func holdsDates(typ types.Type) bool {
	basic, ok := typ.Underlying().(*types.Basic)

	return ok && slices.Contains([]types.BasicKind{types.Int, types.Int32, types.Int64}, basic.Kind())
}

// sameTime reports whether two values are the same time, or loaded from the same variable.
func sameTime(one, other ssa.Value) bool {
	load, isLoad := one.(*ssa.UnOp)
	second, both := other.(*ssa.UnOp)

	return one == other || isLoad && both && load.X == second.X
}

// partOfTime returns the call that val is a result of, and which part of a time it is.
func partOfTime(val ssa.Value) (*ssa.Call, datePart, bool) {
	index := 0
	if one, ok := val.(*ssa.Extract); ok {
		val, index = one.Tuple, one.Index
	}

	call, ok := val.(*ssa.Call)
	if !ok || timeMethod(call) == "ISOWeek" {
		return nil, 0, false
	}

	parts := partsIn(timeMethod(call))
	if len(parts) == 0 {
		return nil, 0, false
	}

	return call, parts[index], true
}

// valueAt returns the number that val, an expression, has at a time. It has none if it divides by
// zero.
func valueAt(val ssa.Value, date time.Time) (int64, bool) {
	if _, part, ok := partOfTime(val); ok {
		return int64([numParts]int{
			date.Year(), int(date.Month()), date.Day(), int(date.Weekday()), date.YearDay(), 0,
			date.Hour(), date.Minute(), date.Second(),
		}[part]), true
	}

	switch val := val.(type) {
	case *ssa.Const:
		return constant.Int64Val(val.Value)
	case *ssa.BinOp:
		return calculated(val, date)
	default: // a conversion
		return valueAt(madeOf(val)[0], date)
	}
}

func calculated(oper *ssa.BinOp, date time.Time) (int64, bool) {
	left, ok := valueAt(oper.X, date)
	right, both := valueAt(oper.Y, date)

	if !ok || !both || right == 0 && (oper.Op == token.QUO || oper.Op == token.REM) {
		return 0, false
	}

	return constant.Int64Val(constant.BinaryOp(constant.MakeInt64(left), integerOperator(oper.Op),
		constant.MakeInt64(right)))
}

// integerOperator returns the operator for which package constant divides integers as Go does.
func integerOperator(oper token.Token) token.Token {
	if oper == token.QUO {
		return token.QUO_ASSIGN
	}

	return oper
}

// withNumbers returns when the result of comparing val with one of the numbers changes. It is
// made of times of day or of dates.
func withNumbers(val ssa.Value, ofDay bool, numbers []int64) []int {
	first, most, unit := startOfModels().Truncate(day), daysAhead, day
	if ofDay {
		most, unit = secondsOfDay, time.Second
	}

	vals := make([]int64, 0, most)

	for num := range most {
		val, ok := valueAt(val, first.Add(time.Duration(num)*unit))
		if !ok {
			return nil
		}

		vals = append(vals, val)
	}

	least, highest := slices.Min(vals), slices.Max(vals)
	found := map[int]bool{}

	for _, number := range numbers {
		if least <= number && number <= highest {
			maps.Copy(found, changes(vals, number))
		}
	}

	return slices.Sorted(maps.Keys(found))
}

// changes returns where the result of comparing vals with number changes, or, if that is at many
// places, the first place of each result.
func changes(vals []int64, number int64) map[int]bool {
	const most = 150

	all, firsts := map[int]bool{}, map[int]bool{}
	seen := map[int]bool{}

	for index, val := range vals {
		result := cmp.Compare(val, number)
		if index == 0 || result != cmp.Compare(vals[index-1], number) {
			all[index] = true
		}

		if !seen[result] {
			seen[result], firsts[index] = true, true
		}
	}

	if len(all) > most {
		return firsts
	}

	return all
}

// combined looks for the moments that matter for val, if it is a number made of several parts of
// one time, and reports whether it is.
func (s *dateSearch) combined(val ssa.Value) bool {
	expr := &expression{time: nil, parts: map[datePart]bool{}}
	if !expr.add(val) || len(expr.parts) < 2 {
		return false
	}

	ofDay := expr.has(partHour, partSecond)
	if ofDay && expr.has(partYear, partWeek) {
		return false
	}

	if key := (seenPart{val, numParts}); !s.seen[key] {
		s.seen[key] = true
		s.usedIn(val, ofDay, expr)
	}

	return true
}

func (s *dateSearch) usedIn(val ssa.Value, ofDay bool, expr *expression) {
	for _, use := range usesOf(val) {
		oper, isOper := use.(*ssa.BinOp)

		switch {
		case !isOper:
			s.passedOn(val, ofDay, expr)
		case isComparison(oper.Op):
			s.compared(oper, val, ofDay)
		default:
			s.changed(oper, expr)
		}
	}
}

// changed is for a number that is made of such a number.
func (s *dateSearch) changed(oper *ssa.BinOp, expr *expression) {
	if s.combined(oper) {
		return
	}

	for part := range expr.parts {
		s.follow(oper, part, true)
	}
}

// compared is for a comparison of a number made of several parts.
func (s *dateSearch) compared(oper *ssa.BinOp, val ssa.Value, ofDay bool) {
	other := oper.X
	if other == val {
		other = oper.Y
	}

	known, ok := other.(*ssa.Const)
	if !ok {
		s.passedOn(val, ofDay, nil)

		return
	}

	s.add(s.wanted().once(oper, func() moments {
		num, _ := constant.Int64Val(known.Value)

		return inDays(withNumbers(val, ofDay, []int64{num}), ofDay)
	}))
}

// passedOn is for such a number that is compared elsewhere, or with one that is not in the code.
// Then it may be with any number in the code, or one for a whole minute.
func (s *dateSearch) passedOn(val ssa.Value, ofDay bool, expr *expression) {
	s.add(s.wanted().once(val, func() moments {
		found := withNumbers(val, ofDay, s.wanted().numbers)
		if ofDay {
			for num := 0; num < secondsOfDay; num += int(time.Minute / time.Second) {
				found = append(found, num)
			}
		}

		return inDays(found, ofDay)
	}))

	if expr != nil && !ofDay {
		for part := range expr.parts {
			s.found.likely.addAll(part)
		}
	}
}

func inDays(nums []int, ofDay bool) moments {
	if ofDay {
		return moments{dates: nil, weekdays: nil, seconds: nums}
	}

	return moments{dates: nums, weekdays: nil, seconds: nil}
}

// printed is for a part of a date that becomes a part of a text, such as with fmt.Sprintf.
func (s *dateSearch) printed(from datePart) {
	layouts := []string{"2006-01-02", "2006-1-2", "2006/01/02", "20060102", "01-02", "01/02"}
	if from >= partHour {
		layouts = []string{"15:04", "15:04:05", "3:04", "1504", "150405"}
	}

	for _, layout := range layouts {
		s.add(s.wanted().withTexts(layout))
	}
}

func (s *dateSearch) add(more moments) { s.found.add(more) }

func (c *calendar) add(more moments) {
	union := func(one, other []int) []int {
		return slices.Compact(slices.Sorted(slices.Values(slices.Concat(one, other))))
	}

	c.dates, c.seconds = union(c.dates, more.dates), union(c.seconds, more.seconds)
	c.sure.add(partWeekday, more.weekdays...)
}

// checkTexts makes the clock get to the times whose text, which call returns, is in the code.
func (c *compiler) checkTexts(layout ssa.Value) {
	if known, ok := layout.(*ssa.Const); ok {
		c.uses.clock.calendar.add(c.wanted().withTexts(constant.StringVal(known.Value)))

		return
	}

	for _, text := range c.wanted().texts {
		if !sameText(text, day) || changesInDay(text) { // it can be a layout
			c.uses.clock.calendar.add(c.wanted().withTexts(text))
		}
	}
}
