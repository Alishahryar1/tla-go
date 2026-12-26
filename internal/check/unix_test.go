package check

import (
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// These functions run both as Go code and as models.
const unixPrograms = `
func digest(t time.Time) int64 { return t.UnixNano()*7 + t.UnixMicro()*5 + t.UnixMilli()*3 + t.Unix() }
func parts() int {
	return int(digest(time.Unix(1_700_000_005, 7)) + digest(time.Unix(0, 0))*11 + digest(time.Unix(-3, -1_500_000_001))*13 + digest(time.Unix(5, 12_345_678_901))*17)
}
func zeroTime() int { return int(digest(time.Time{}) + digest(time.Time{}.Add(-1500*time.Millisecond))) }
func fromParts() (n int) {
	a, b := time.Unix(1_600_000_000, 5), time.UnixMilli(1_600_000_000_001)
	for _, ok := range []bool{b.After(a), b.Sub(a) == 999995, time.UnixMicro(-1).Before(time.Unix(0, 0)), time.UnixMicro(-1).UnixNano() == -1000,
		a.Add(time.Hour).Unix() == 1_600_003_600, time.Unix(0, 0).IsZero(), time.Unix(-62135596800, 0).IsZero(), a.After(time.Time{})} {
		n *= 2
		if ok { n++ }
	}
	return n
}
func now() (n int) {
	a := time.Now()
	b := time.Unix(0, a.UnixNano())
	if b.Equal(a) { n = 1 }
	if a.UnixNano() > 1_500_000_000_000_000_000 { n += 2 }
	if time.Now().UnixNano() >= a.UnixNano() { n += 4 }
	return n
}
`

func TestUnixSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, unixPrograms, []string{"parts", "zeroTime", "fromParts", "now"})
}

func TestUnixRules(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"deadline can pass", `//tla:model
func model() { end := time.Now().Add(time.Second).UnixNano(); if time.Now().UnixNano() > end { panic("late") } }`, Panic, "late"},
		{"time can pass", `//tla:model
func model() { start := time.Now().UnixNano(); if time.Now().UnixNano()-start > int64(time.Minute) { panic("late") } }`, Panic, "late"},
		{"never goes back", `//tla:model
func model() { start := time.Now().UnixNano(); if time.Now().UnixNano() < start { panic("back") } }`, "", ""},
		{"after sleeping", `//tla:model
func model() { start := time.Now().UnixNano(); time.Sleep(time.Second); if time.Now().UnixNano()-start < 1e9 { panic("early") } }`, "", ""},
		{"until a moment", `//tla:model
func model() { end := time.Unix(0, time.Now().UnixNano()+int64(time.Second)); if time.Now().Equal(end) { panic("just then") } }`, Panic, "just then"},
		{"until a moment worked out", `var n int64 = 3
//tla:model
func model() { end := time.Unix(0, time.Now().UnixNano()+n*1e6); if time.Now().Equal(end) { panic("just then") } }`, Panic, "just then"},
		{"part of a duration", `var parts = 2
//tla:model
func model() { d := time.Second / time.Duration(parts); start := time.Now(); if e := time.Since(start); e > d && e < time.Second { panic("between") } }`, Panic, "between"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			expect(t, checkOne(t, writePackage(t, "package p\n\nimport \"time\"\n\n"+tt.body+"\n")), tt.want, tt.text)
		})
	}
}
