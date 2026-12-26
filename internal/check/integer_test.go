package check

import (
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// These functions run both as Go code and as models. Every one of them needs
// integers that TLC does not have.
const integerPrograms = `
var edges64 = [...]int64{0, 1, -1, 7, -10000, 1<<31 - 1, 1 << 31, -1 << 31, 1e9 + 7, -123456789012345, 1<<62 + 12345, 1<<63 - 1, -1 << 63}
var edges32 = [...]int32{0, 1, -1, 9999, 46341, -46341, 1<<31 - 1, -1 << 31, 1<<31 - 2}

func signed() int {
	h := uint64(14695981039346656037)
	mix := func(v int64) { h = (h + uint64(v)) * 1099511628211 }
	for _, a := range edges64 {
		mix(-a)
		for _, b := range edges64 {
			mix(a + b); mix(a - b); mix(a * b)
			if b != 0 { mix(a / b); mix(a % b) }
			if a < b { mix(1) }
			if a <= b { mix(2) }
			if a > b { mix(3) }
			if a >= b { mix(4) }
			if a == b { mix(5) }
		}
	}
	return int(h)
}
func unsigned() int {
	h := uint64(1)
	for _, x := range edges64 {
		for _, y := range edges64 {
			a, b := uint64(x), uint64(y)
			h = h*1099511628211 + (a + b) + (a - b)*3 + a*b*5
			if b != 0 { h = h*31 + a/b + a%b }
			if a < b { h++ }
			if a >= b { h += 2 }
		}
	}
	return int(h)
}
func narrower() int {
	h := uint64(1)
	for _, a := range edges32 {
		for _, b := range edges32 {
			c, d := uint32(a), uint32(b)
			h = h*1099511628211 + uint64(a+b) + uint64(a-b) + uint64(a*b) + uint64(c+d) + uint64(c-d) + uint64(c*d)
			if b != 0 { h = h*31 + uint64(a/b) + uint64(a%b) + uint64(c/d) + uint64(c%d) }
			if a < b { h++ }
			if c < d { h += 2 }
		}
	}
	return int(h)
}
func conversions() int {
	h := uint64(1)
	for _, x := range edges64 {
		h = h*1099511628211 + uint64(int8(x)) + uint64(int16(x))*3 + uint64(int32(x))*5 + uint64(int(x))*7
		h = h*1099511628211 + uint64(uint8(x)) + uint64(uint16(x))*3 + uint64(uint32(x))*5 + uint64(uintptr(x))*7
	}
	return int(h)
}
func texts() (n int) {
	var big any = int64(-1 << 63)
	for _, ok := range []bool{
		fmt.Sprintf("%d %d", int64(1<<63-1), uint64(1<<64-1)) == "9223372036854775807 18446744073709551615",
		fmt.Sprintf("%v", big) == "-9223372036854775808", fmt.Sprintf("%v", any(uint64(1e19))) == "10000000000000000000",
		fmt.Sprintf("%d", int64(5_000_000_000_007)) == "5000000000007", fmt.Sprintf("%d", -3) == "-3",
	} { n *= 2; if ok { n++ } }
	return n
}
func indexes() int {
	big := 1 << 40
	s := make([]int, 3, 5)
	m := map[int64]int{int64(big): 4}
	for i := range s { s[i] = big + i }
	for i := range 3 { m[int64(big+i)] += i }
	s = append(s, len(m), cap(s), copy(s, s[1:]))
	c := make(chan int, 2)
	c <- s[1]
	type pair struct { a int64; b uint8 }
	if (pair{int64(big), 1}) == (pair{int64(s[0] - 1), 1}) { s[2]++ }
	return <-c + s[2]*3 + s[3]*5 + s[4]*7 + s[5]*11 + m[int64(big)] + m[int64(big+2)]
}
func outOfBounds() (n int) {
	s, big := []int{1}, 1<<32
	for _, f := range []func(){func() { s[big] = 1 }, func() { s[-big] = 1 }, func() { _ = s[:big] }, func() { var z int; _ = big / z }} {
		func() { defer func() { if recover() != nil { n++ } }(); f() }()
	}
	return n
}
func atomics() int {
	var a atomic.Int64
	var b atomic.Uint64
	var c uint32
	a.Store(1 << 50); b.Add(^uint64(0)); atomic.AddUint32(&c, ^uint32(4))
	if !a.CompareAndSwap(1<<50, 1<<51) { return 0 }
	return int(a.Add(-3)) + int(b.Add(^uint64(6))) + int(c)
}
func waits() int {
	big := 1 << 33
	var wg sync.WaitGroup
	var mu sync.Mutex
	n := big
	wg.Add(2)
	for range 2 { go func() { mu.Lock(); n += big; mu.Unlock(); wg.Done() }() }
	wg.Wait()
	select { case <-time.After(time.Second): n++ }
	return n
}
func durations() int {
	d := 1500*time.Millisecond + 7
	n := int64(d)*3 + int64(-d) + d.Nanoseconds() + d.Microseconds()
	e := time.Duration(n) + time.Duration(int64(-3_000_000_001))
	if time.Duration(int64(d)) != d || e.Milliseconds() < 0 { return 0 }
	return int(e)
}
`

func TestLargeIntegersSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, integerPrograms, []string{"signed", "unsigned", "narrower", "conversions", "texts", "indexes", "outOfBounds", "atomics", "waits", "durations"})
}

// These start with small integers, and are checked again when one gets large.
func TestLargeIntegersRules(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		vars       map[string]string
	}{
		{"overflow", `var x = 2000000000
//tla:model
func model() { x += x; if x != 4000000000 { panic("wrong") } }`, "", nil},
		{"wraps around", `var x uint
//tla:model
func model() { x--; if x+1 != 0 || x < 5 { panic("wrong") } }`, "", nil},
		{"wraps at 32 bits", `var x int32 = 2000000000
//tla:model
func model() { x += x; if x > 0 { panic("positive") } }`, "", nil},
		{"shown", `var x, y = 2000000000, []uint64{1}
//tla:model
func model() { x *= -x; y[0] -= 2; panic("end") }`, Panic, map[string]string{"x": "-4000000000000000000", "y": "[18446744073709551615]"}},
		{"in an invariant", `var x = 2000000000
//tla:invariant
func small() bool { return x+x < 5000000000 }
//tla:model
func model() { x += x }`, Invariant, map[string]string{"x": "4000000000"}},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			res := checkOne(t, writePackage(t, "package p\n\n"+tt.body+"\n"))
			expect(t, res, tt.want, "")
			if tt.want == "" {
				return
			}
			steps := res.Violation.Steps
			vars := steps[len(steps)-1].Vars
			for name, want := range tt.vars {
				if vars[name] != want {
					t.Errorf("%s = %s, want %s", name, vars[name], want)
				}
			}
		})
	}
}
