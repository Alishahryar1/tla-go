package check

import (
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// These functions run both as Go code and as models.
const divisionPrograms = `
func signs() (n int) {
	for _, x := range []int{7, -7, 6, -6, 0, 1, -1} {
		for _, y := range []int{3, -3, 1, -1, 8, -8} { n = (n*7 + x/y*3 + x%y) % 100003 }
	}
	return n
}
func constants() (n int) {
	for x := -9; x < 10; x++ { n = (n*5 + x/4 + x%4*2 + x/-2 - x%-5 + 100/(x*2+1)) % 100003 }
	return n
}
func narrow() int {
	a, b := int8(-128), int8(-1)
	c, d := uint8(200), uint8(7)
	e, f := int16(-32768), int16(-1)
	return int(a/b)*1000 + int(a%b) + int(c/d)*10 + int(c%d) + int(e/f) + int(e%f)
}
func assigned() int {
	x, y := 1234, uint(99)
	x /= 10
	x %= 50
	y /= 4
	y %= 5
	return x*100 + int(y)
}
func digits() (s int) { for n := 90210; n > 0; n /= 10 { s = s*3 + n%10 }; return s }
func gcd(a, b int) int { if b == 0 { return a }; return gcd(b, a%b) }
func divisor() int { return gcd(1071, 462)*1000 + gcd(-12, 18) }
func half[T int | uint8](x T) T { return x / 2 }
func genericHalf() int { return int(half(-7))*100 + int(half(uint8(255))) }
func ring() (n int) {
	buf, at := [3]int{}, 0
	for i := range 7 { buf[at%len(buf)] = i; at++ }
	for _, v := range buf { n = n*10 + v }
	return n
}
func durationDivision() (n int) {
	hour, one := time.Hour, 1
	if hour/3 == 20*time.Minute { n = 1 }
	if hour/time.Duration(7*one) == 514285714285 && hour%7 == 5 { n += 2 }
	if -hour/7 == -514285714285 && -hour%7 == -5 { n += 4 }
	if hour/-7 == -514285714285 && hour%-7 == 5 && -hour/-7 == 514285714285 { n += 8 }
	n += int(hour/(7*time.Minute)) * 16
	if hour%(7*time.Minute) == 4*time.Minute { n += 1000 }
	d := 10*365*24*time.Hour + 123456789
	if d/100 == 3153600001234567 && d%time.Second == 123456789 && d/d == 1 && d%d == 0 && time.Second/d == 0 { n += 2000 }
	d /= time.Duration(one * 1000)
	if d == 315360000123456 && d.Milliseconds() == 315360000 && (1500 * time.Microsecond).Microseconds() == 1500 { n += 4000 }
	if (-1500 * time.Microsecond).Milliseconds() == -1 { n += 8000 }
	return n
}
`

func TestDivisionSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, divisionPrograms, []string{"signs", "constants", "narrow", "assigned", "digits", "divisor", "genericHalf",
		"ring", "durationDivision"})
}

func TestDivisionRules(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"by zero", `//tla:model
func model() { x = 1 / x }`, Panic, "integer divide by zero"},
		{"remainder by zero", `//tla:model
func model() { x = 1 % x }`, Panic, "integer divide by zero"},
		{"duration by zero", `//tla:model
func model() { d := time.Duration(x); if time.Second/d > 0 { x = 1 } }`, Panic, "integer divide by zero"},
		{"zero divided", `//tla:model
func model() { x = x / 3 + x % 3 }`, "", ""},
		{"checked before", `//tla:model
func model() { if x != 0 && 1/x > 0 { x = 2 } }`, "", ""},
		{"zero only when a goroutine is late", `var n = 1
//tla:model
func model() { go func() { mu.Lock(); n = 0; mu.Unlock() }(); mu.Lock(); x = 6 / n; mu.Unlock() }`, Panic, "integer divide by zero"},
		{"in an invariant", `//tla:model
func model() { for range 4 { x += 2 } }
//tla:invariant
func even() bool { return x%2 == 0 && x/2 <= 4 }`, "", ""},
		{"broken invariant", `//tla:model
func model() { for range 4 { x -= 3 } }
//tla:invariant
func even() bool { return x%4 != -1 }`, Invariant, "write x"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := timeHeader + "var _ = time.Second\n" + tt.body
			expect(t, checkOne(t, writeModule(t, src, nil)), tt.want, tt.text)
		})
	}
}

// The smallest integer that TLC has is the only one without an opposite there.
func TestDivisionOutOfRange(t *testing.T) {
	shard.Parallel(t)
	src := "package p\nvar x = -2147483647\n//tla:model\nfunc model() { x--; x /= -1; if x == 2147483648 { panic(\"right\") } }\n"
	expect(t, checkOne(t, writeModule(t, src, nil)), Panic, "right")
}
