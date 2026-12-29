package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"slices"
	"strconv"
	"strings"
	"time"

	"golang.org/x/tools/go/ssa"
)

// A program can do something only at a certain hour, or on the first day of a month:
//
//	if now := time.Now(); now.Weekday() == time.Sunday && now.Hour() >= 22 {
//
// So the clock gets to the first moment at which each combination of such parts of a date is as
// the program may ask for. Those are the numbers that it compares a part with, and the ones next
// to them, or all if it does something else with it. If that would be too many, those that it
// compares nothing with here are tried one part at a time.
//
// It also gets to the next change of each part, and of each text of a time, so that the program
// can find that it is another day than before. Where it only makes a text or another date from a
// part, that is enough.

// datePart is one of a date, such as the hour.
type datePart int

const (
	partYear datePart = iota
	partMonth
	partDay
	partWeekday
	partYearDay
	partWeek
	partHour
	partMinute
	partSecond
	numParts
)

// partNumbers are some that the program may look for in each part of a date.
type partNumbers [numParts][]int

// calendar has those that it compares a part with, and those that it may do it with elsewhere. It
// also has whole dates, as days after the program starts, and seconds of a day.
type calendar struct {
	sure, likely   partNumbers
	dates, seconds []int
}

// partsIn returns the parts of a date that a method of time.Time returns.
func partsIn(method string) []datePart {
	return map[string][]datePart{
		"Year": {partYear}, "Month": {partMonth}, "Day": {partDay}, "Weekday": {partWeekday},
		"YearDay": {partYearDay}, "Hour": {partHour}, "Minute": {partMinute}, "Second": {partSecond},
		"Date": {partYear, partMonth, partDay}, "Clock": {partHour, partMinute, partSecond},
		"ISOWeek": {partYear, partWeek},
	}[method]
}

// limitsOf returns the first and the last number that a part can have. The clock does not get to
// years that are further away.
func limitsOf(part datePart) (int, int) {
	const (
		lastDay     = 31
		lastYearDay = 366
		lastWeek    = 53
	)

	first := startOfModels().Year()

	return [numParts]int{0: first, partMonth: 1, partDay: 1, partYearDay: 1, partWeek: 1}[part], [numParts]int{
		first + halfEra/int(lastYearDay*day/time.Second), int(time.December), lastDay, int(time.Saturday),
		lastYearDay, lastWeek, int(day/time.Hour) - 1, int(time.Hour/time.Minute) - 1, int(time.Minute/time.Second) - 1,
	}[part]
}

func (p datePart) String() string {
	return [...]string{"years", "months", "days", "weekdays", "days", "weeks", "hours", "minutes", secondsCall}[p]
}

// startOfModels is when a program starts.
func startOfModels() time.Time { return time.Unix(started, 0).UTC() }

// checkDate notes what the program may look for if call returns parts of a date.
func (c *compiler) checkDate(call *ssa.Call) {
	parts := partsIn(timeMethod(call))
	if len(parts) == 0 || isShim(call.Parent()) {
		return
	}

	look := &dateSearch{c, c.uses.clock.calendar, map[seenPart]bool{}}

	if len(parts) == 1 {
		c.uses.clock.turn(parts[0])
		look.follow(call, parts[0], false)
	} else {
		for _, use := range usesOf(call) {
			if val, ok := use.(*ssa.Extract); ok {
				c.uses.clock.turn(parts[val.Index])
				look.follow(val, parts[val.Index], false)
			}
		}
	}

	if names, few := look.found.sure.areFew(); !few {
		c.unsupportedf(c.pos(call), "looking for so many different %s", names)
	}

	c.uses.clock.calendar = look.found
}

// dateSearch goes through what a program does with a part of a date.
type dateSearch struct {
	*compiler

	found calendar
	seen  map[seenPart]bool
}

// seenPart is a value that comes from a part.
type seenPart struct {
	val  ssa.Value
	from datePart
}

// follow notes the numbers that the program looks for in val, which is a part of a date. If
// changed, it is only made from one.
func (s *dateSearch) follow(val ssa.Value, from datePart, changed bool) {
	if s.seen[seenPart{val, from}] {
		return
	}

	s.seen[seenPart{val, from}] = true

	for _, use := range usesOf(val) {
		switch use := use.(type) {
		case *ssa.Convert:
			s.follow(use, from, changed)
		case *ssa.ChangeType:
			s.follow(use, from, changed)
		case *ssa.BinOp:
			s.operator(use, val, from, changed)
		case *ssa.MakeInterface:
			s.printed(from)
		case *ssa.Call:
			if !s.makesText(use) {
				s.found.likely.addAll(from)
			}
		default:
			s.found.likely.addAll(from)
		}
	}
}

func (s *dateSearch) operator(use *ssa.BinOp, val ssa.Value, from datePart, changed bool) {
	if !isComparison(use.Op) {
		if !s.combined(use) {
			s.follow(use, from, true)
		}

		return
	}

	other := use.X
	if other == val {
		other = use.Y
	}

	known, ok := other.(*ssa.Const)

	switch {
	case ok && !changed:
		num, _ := constant.Int64Val(known.Value)
		s.found.sure.add(from, int(num-1), int(num), int(num+1))
	case !changed && isPart(other): // whether it is another day than that of another time
	default:
		s.found.sure.addAll(from)
	}
}

// isPart reports whether val is a part of a date.
func isPart(val ssa.Value) bool {
	if one, ok := val.(*ssa.Extract); ok {
		val = one.Tuple
	}

	call, ok := val.(*ssa.Call)

	return ok && len(partsIn(timeMethod(call))) > 0
}

// makesText reports whether call only makes a text or another date from a number.
func (s *dateSearch) makesText(call *ssa.Call) bool {
	function := call.Call.StaticCallee()
	if function == nil {
		return false
	}

	name := function.String()

	return name == "time.Date" || strings.HasPrefix(name, "strconv.") || timeMethod(call) == "AddDate" ||
		function.Name() == stringMethod && s.pkg.onlyPrinted(call)
}

const (
	day  = 24 * time.Hour
	week = 7 * day
)

// turn makes the clock get to the next change of a part of a date.
func (u *clockUse) turn(part datePart) {
	start := startOfModels()

	switch {
	case part == partYear:
		u.turnsAt(time.Date(start.Year()+1, time.January, 1, 0, 0, 0, 0, time.UTC))
	case part == partMonth:
		u.turnsAt(time.Date(start.Year(), start.Month()+1, 1, 0, 0, 0, 0, time.UTC))
	case part >= partHour:
		u.turnsEvery([]time.Duration{time.Hour, time.Minute, time.Second}[part-partHour])
	default:
		u.turnsEvery(day)
	}
}

func (u *clockUse) turnsEvery(unit time.Duration) {
	u.note(unit)

	text := durationText(int64(unit))
	if !slices.Contains(u.turns, text) {
		u.turns = append(u.turns, text)
	}
}

func (u *clockUse) turnsAt(date time.Time) {
	_, rest := inEra(date)
	u.comes(rest)
}

// Programs start on a Tuesday, this many seconds after midnight.
const startOfClock = 80000

// cycleConstants defines how many seconds a cycle has, and how many the program starts after the
// start of one. Weeks start on a Monday.
func cycleConstants(cycle int64) string {
	return fmt.Sprintf("Cycle == %d\nBefore == %d\n", cycle/second, startsAfter(time.Duration(cycle)))
}

// startsAfter returns how many seconds the program starts after the start of the day or week.
func startsAfter(cycle time.Duration) int {
	if cycle == week {
		return startOfClock + int(day/time.Second)
	}

	return startOfClock
}

// Names of functions without a body in the replacement of package time.
const (
	seesDay  = "everyDay"
	seesWeek = "everyWeek"
	seesAll  = "absolute"
)

// sees notes how much of a time the program can tell, by the name of a function without a body
// in the replacement of package time.
func (u *clockUse) sees(what string) {
	switch what {
	case seesAll:
		u.mixed = true
	case seesWeek:
		u.repeat(week)
	default:
		u.repeat(day)
	}
}

func (u *clockUse) repeat(cycle time.Duration) {
	u.cycle = max(u.cycle, int64(cycle))
	u.note(cycle)
}

// note makes the ages of times exact enough to tell multiples of unit.
func (u *clockUse) note(unit time.Duration) {
	if !slices.Contains(u.nanos, int64(unit)) {
		u.nanos = append(u.nanos, int64(unit))
	}
}

// partial returns the last part of the names of the functions that take the place of function, a
// method of time.Time, if the program cannot tell all of a time from the result.
func partial(function *ssa.Function) string {
	name, ok := strings.CutPrefix(function.Name(), "Time_")
	if ok && slices.Contains([]string{methodFormat, "Truncate", methodRound}, name) {
		return name
	}

	return ""
}

// cycleOf returns the first part, "clock" or "week", for a layout or a duration in the code that
// is the same each day or week.
func cycleOf(call *ssa.Call) string {
	known, ok := call.Call.Args[len(call.Call.Args)-1].(*ssa.Const)
	if !ok {
		return ""
	}

	repeats := func(cycle time.Duration) bool {
		if known.Value.Kind() == constant.String {
			return repeatsText(constant.StringVal(known.Value), cycle)
		}

		nanos, _ := constant.Int64Val(known.Value)

		return nanos <= 0 || int64(cycle)%nanos == 0
	}

	switch {
	case repeats(day):
		return "clock"
	case repeats(week):
		return "week"
	default:
		return ""
	}
}

// repeatsText reports whether the text of a time with layout is the same in each cycle.
func repeatsText(layout string, cycle time.Duration) bool {
	first := time.Date(2001, time.February, 3, 4, 5, 6, 0, time.UTC)
	text := first.Format(layout)

	// Until then, all parts of a date have been others.
	end := time.Date(2003, time.January, 1, 0, 0, 0, 0, time.UTC)

	for date := first; date.Before(end); date = date.Add(cycle) {
		if date.Format(layout) != text {
			return false
		}
	}

	return first.Add(time.Second-1).Format(layout) == text // it has no fraction
}

// checkRounding makes the clock get to where the result of rounding changes.
func (c *compiler) checkRounding(call *ssa.Call) {
	method := timeMethod(call)
	if method != "Truncate" && method != methodRound || isShim(call.Parent()) {
		return
	}

	known, ok := call.Call.Args[1].(*ssa.Const)
	if !ok {
		return
	}

	nanos, _ := constant.Int64Val(known.Value)
	if method == methodRound { // it changes halfway
		nanos = (nanos + 1) >> 1
	}

	if nanos > 0 && int64(day)%nanos == 0 && (nanos%second == 0 || second%nanos == 0) {
		c.uses.clock.turnsEvery(time.Duration(nanos))
	}
}

// checkLayout does it for a text of a time with a layout that is in the code.
func (c *compiler) checkLayout(call *ssa.Call) {
	index := slices.Index([]string{methodFormat, "AppendFormat"}, timeMethod(call))
	if index < 0 || isShim(call.Parent()) || c.pkg.isPrintedTime(call) {
		return
	}

	c.checkTexts(call.Call.Args[index+1])

	known, ok := call.Call.Args[index+1].(*ssa.Const)
	if !ok {
		return
	}

	layout := constant.StringVal(known.Value)
	date := time.Date(2001, time.February, 3, 4, 5, 6, 0, time.UTC)
	differs := func(other time.Time) bool { return other.Format(layout) != date.Format(layout) }

	for _, unit := range []time.Duration{time.Microsecond, time.Millisecond, time.Second, time.Minute, time.Hour, day} {
		if differs(date.Add(unit)) {
			c.uses.clock.turnsEvery(unit)

			return
		}
	}

	switch {
	case differs(date.Add(day >> 1)): // AM or PM
		c.uses.clock.turn(partHour)
	case differs(date.AddDate(0, 1, 0)):
		c.uses.clock.turn(partMonth)
	case differs(date.AddDate(1, 0, 0)):
		c.uses.clock.turn(partYear)
	}
}

func (c *calendar) size() int { return c.sure.size() + c.likely.size() + len(c.dates) + len(c.seconds) }

// definitions defines Calendar, which has the moments at which the program may find what it looks
// for. If that is the same each day or week, they count from the start of one.
func (c *calendar) definitions() string {
	cycle, before := time.Duration(0), 0

	if len(c.sure[partWeekday])+len(c.likely[partWeekday]) > 0 {
		cycle = week
	} else if c.size() > 0 {
		cycle = day
	}

	for _, part := range []datePart{partYear, partMonth, partDay, partYearDay, partWeek} {
		if len(c.sure[part])+len(c.likely[part])+len(c.dates) > 0 {
			cycle = 0
		}
	}

	if cycle > 0 {
		before = startsAfter(cycle)
	}

	moments := c.moments(cycle)
	slices.Sort(moments)

	return fmt.Sprintf("CalendarCycle == %d\nCalendarStart == %d\nCalendar == {%s}\n",
		cycle/time.Second, before, strings.Join(slices.Compact(moments), ", "))
}

func (c *calendar) moments(cycle time.Duration) []string {
	all := c.sure
	for index, nums := range c.likely {
		all.add(datePart(index), nums...)
	}

	if _, few := all.areFew(); few {
		return slices.Concat(all.moments(cycle, c.seconds), c.onDates(&all))
	}

	found := slices.Concat(c.sure.moments(cycle, c.seconds), c.onDates(&c.sure))

	for index, nums := range c.likely {
		var one partNumbers

		one[index] = nums
		found = slices.Concat(found, one.moments(cycle, nil))
	}

	return found
}

// onDates returns the moments on whole dates.
func (c *calendar) onDates(nums *partNumbers) []string {
	times := nums.timesOfDay(c.seconds)
	found := make([]string, 0, len(c.dates)*len(times))

	for _, date := range c.dates {
		found = append(found, momentsOn(startOfModels().Truncate(day).AddDate(0, 0, date), times)...)
	}

	return found
}

// momentsOn returns the times on date that are after the start of the program.
func momentsOn(date time.Time, times []time.Duration) []string {
	found := make([]string, 0, len(times))

	for _, after := range times {
		moment := date.Add(after)
		if era, rest := inEra(moment); era == 0 && !moment.Before(startOfModels()) {
			found = append(found, rest)
		}
	}

	return found
}

// add adds the numbers that the part can have.
func (c *partNumbers) add(part datePart, nums ...int) {
	first, last := limitsOf(part)

	for _, num := range nums {
		if first <= num && num <= last && !slices.Contains(c[part], num) {
			c[part] = append(slices.Clip(c[part]), num)
		}
	}
}

// addAll adds all numbers. The program cannot look for one year of all.
func (c *partNumbers) addAll(part datePart) {
	if part == partYear {
		return
	}

	first, last := limitsOf(part)
	for num := first; num <= last; num++ {
		c.add(part, num)
	}
}

// size returns how many numbers there are.
func (c *partNumbers) size() int {
	num := 0
	for _, nums := range c {
		num += len(nums)
	}

	return num
}

// areFew reports whether the clock can get to all combinations, and which parts they are of.
func (c *partNumbers) areFew() (string, bool) {
	const most = 24 * 60

	num, names := 1, []string{}

	for index, nums := range c {
		if len(nums) > 0 {
			names = append(names, datePart(index).String())
			num *= len(nums)
		}
	}

	if last := len(names) - 1; last > 0 {
		names = []string{strings.Join(names[:last], ", ") + " and " + names[last]}
	}

	return strings.Join(names, ""), num <= most
}

// moments returns the first moment of each combination after the start of the program, and of each
// of the seconds of a day.
func (c *partNumbers) moments(cycle time.Duration, seconds []int) []string {
	if cycle > 0 || c.size()+len(seconds) == 0 {
		return c.cyclicMoments(cycle, seconds)
	}

	// All days of the week come at each date within 40 years, leap days as well.
	const years = 40

	start := startOfModels()
	end := start.AddDate(slices.Max(append(c[partYear], start.Year()))-start.Year()+years, 0, 0)

	var found []string

	times, seen := c.timesOfDay(seconds), map[[partHour]int]bool{}

	for date := start.Truncate(day); date.Before(end); date = date.Add(day) {
		parts, ok := c.dateOf(date)
		if !ok || seen[parts] {
			continue
		}

		if !date.Before(start) { // the first day is over in part
			seen[parts] = true
		}

		found = append(found, momentsOn(date, times)...)
	}

	return found
}

// cyclicMoments returns the seconds after the start of each day or week.
func (c *partNumbers) cyclicMoments(cycle time.Duration, seconds []int) []string {
	if c.size()+len(seconds) == 0 {
		return nil
	}

	days := []int{0}
	if nums := c[partWeekday]; len(nums) > 0 {
		days = nums
	} else if cycle == week {
		days = []int{0, 1, 2, 3, 4, 5, 6}
	}

	times := c.timesOfDay(seconds)
	found := make([]string, 0, len(days)*len(times))

	for _, weekday := range days {
		start := time.Duration(0)
		if cycle == week {
			start = (time.Duration(weekday)*day + week - day) % week // weeks start on a Monday
		}

		for _, after := range times {
			found = append(found, strconv.Itoa(int((start+after)/time.Second)))
		}
	}

	return found
}

// dateOf returns the parts of date that the program looks at, if it may look for them.
func (c *partNumbers) dateOf(date time.Time) ([partHour]int, bool) {
	_, week := date.ISOWeek()
	parts := [partHour]int{
		date.Year(), int(date.Month()), date.Day(), int(date.Weekday()), date.YearDay(), week,
	}

	for index := range parts {
		if len(c[index]) == 0 {
			parts[index] = 0
		} else if !slices.Contains(c[index], parts[index]) {
			return parts, false
		}
	}

	return parts, true
}

// timesOfDay returns the combinations of hours, minutes and seconds, and more seconds of the day.
func (c *partNumbers) timesOfDay(seconds []int) []time.Duration {
	times := []time.Duration{0}
	if len(seconds) > 0 && len(c[partHour])+len(c[partMinute])+len(c[partSecond]) == 0 {
		times = nil
	}

	for index, unit := range []time.Duration{time.Hour, time.Minute, time.Second} {
		nums := c[int(partHour)+index]
		if len(nums) == 0 {
			continue
		}

		more := make([]time.Duration, 0, len(times)*len(nums))

		for _, before := range times {
			for _, num := range nums {
				more = append(more, before+time.Duration(num)*unit)
			}
		}

		times = more
	}

	for _, num := range seconds {
		times = append(times, time.Duration(num)*time.Second)
	}

	return times
}

// checkLocation makes sure that the program does not compare the location of a time: a time does
// not know whether it is time.UTC or time.Local, which are the same here.
func (c *compiler) checkLocation(call *ssa.Call) {
	if timeMethod(call) != "Location" || isShim(call.Parent()) {
		return
	}

	for _, use := range usesOf(call) {
		if oper, ok := use.(*ssa.BinOp); ok && (oper.Op == token.EQL || oper.Op == token.NEQ) {
			c.unsupportedf(c.pos(call), "comparing the location of a time")
		}
	}
}
