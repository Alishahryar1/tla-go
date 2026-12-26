package check

import (
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// These functions run both as Go code and as models.
const bitPrograms = `
func small() (n int) {
	xs := []int{0, 1, 5, 12, 255, 4096, -1, -2, -7, -4096}
	for _, x := range xs {
		for _, y := range xs { n = (n*31 + x&y + 3*(x|y) + 5*(x^y) + 7*(x&^y)) % 100003 }
		n = (n*31 + ^x) % 100003
	}
	return n
}
func smallShifts() (n int) {
	for _, x := range []int{0, 1, 5, 1000, -1, -7, -1000} {
		for _, k := range []uint{0, 1, 3, 12} { n = (n*31 + x<<k + 3*(x>>k)) % 100003 }
		for _, k := range []int{30, 31, 32, 63, 64, 1000} { n = (n*31 + x>>k) % 100003 }
	}
	return n + 0<<100
}
func bytesAndShorts() (n int) {
	for _, x := range []int{0, 1, 77, 127, 128, 200, 255, 30000, 65535} {
		a, b, c, d := int8(x), uint8(x), int16(x), uint16(x)
		n = (n*31 + int(a&0x55) + int(b|3)*3 + int(c^-2)*5 + int(d&^9)*7 + int(^a) + int(^b)*3 + int(^c)*5 + int(^d)*7) % 100003
		for _, k := range []uint8{0, 1, 7, 8, 9, 15, 16, 200} {
			n = (n*31 + int(a<<k) + int(b<<k)*3 + int(c<<k)*5 + int(d<<k)*7 + int(a>>k)*11 + int(b>>k)*13 + int(c>>k)*17 + int(d>>k)*19) % 100003
		}
	}
	return n
}
func large() int {
	var n uint64
	xs := []uint64{0, 1, 1 << 63, 1<<64 - 1, 0x0123456789abcdef, 0xf0f0f0f0f0f0f0f0, 1 << 13, 1<<52 - 1}
	for _, x := range xs {
		for _, y := range xs { n = n*31 + x&y + 3*(x|y) + 5*(x^y) + 7*(x&^y) }
		n = n*31 + ^x
	}
	return int(n)
}
func largeShifts() int {
	var n uint64
	for _, x := range []uint64{1, 1 << 63, 1<<64 - 1, 0x0123456789abcdef} {
		for _, k := range []int{0, 1, 12, 13, 14, 26, 31, 32, 39, 51, 52, 53, 63, 64, 65, 1000} {
			n = n*31 + x<<k + 3*(x>>k) + 5*uint64(int64(x)>>k)
		}
	}
	return int(n)
}
func words() int {
	var n uint64
	for _, x := range []uint32{0, 1, 1 << 31, 1<<32 - 1, 0x12345678, 0x89abcdef} {
		y := int32(x)
		n = n*31 + uint64(^x) + uint64(x^0xffff0000)*3 + uint64(int64(^y))*5 + uint64(int64(y|1))*7 + uint64(int64(y&^0xff))
		for _, k := range []uint{0, 1, 13, 31, 32, 33, 64} {
			n = n*31 + uint64(x<<k) + 3*uint64(x>>k) + 5*uint64(int64(y<<k)) + 7*uint64(int64(y>>k))
		}
	}
	return int(n)
}
func hugeCounts() (n int) {
	k := uint64(1) << 40
	x := 5
	if x<<k == 0 { n++ }
	if x>>k == 0 { n += 2 }
	if -x>>k == -1 { n += 4 }
	return n
}
func hash() int {
	h := uint32(2166136261)
	for _, c := range []byte{1, 2, 200} { h ^= uint32(c); h *= 16777619 }
	h ^= h >> 13
	h |= h << 5
	return int(h)
}
type flags uint8
const (
	red flags = 1 << iota
	green
	blue
)
func flagSet() int {
	f := red | blue
	f &^= red
	f |= green
	if f&blue != 0 && f&red == 0 { f ^= 128 }
	return int(f)
}
func durations() int {
	var n int64
	d := 100 * time.Millisecond
	for k := range 5 { n = n*3 + int64(d<<k) + int64(d>>k) + int64(-d>>k) }
	return int(n + int64(d&0xffff) + int64(d|1) + int64(d^d) + int64(^d) + int64(d&^0xff))
}
func standard() (n int) {
	at, ok := slices.BinarySearch([]int{1, 3, 5, 7, 9}, 7)
	if ok { n = at }
	return n
}
func atomicBits() (n int) {
	var a atomic.Uint32
	a.Store(0xff)
	n = int(a.And(0x0f)); n = n*300 + int(a.Or(0x30)); n = n*300 + int(a.Load())
	b := int32(-1)
	n = n*3 + int(atomic.AndInt32(&b, 12)) + int(atomic.OrInt32(&b, 1)) + int(b)
	func() { defer a.Or(1<<31 - 1); a.And(0) }()
	return n + int(a.Load())
}
func negativeShift() (n int) {
	k := -1
	for i := range 4 {
		func() {
			defer func() { if recover() != nil { n = n*2 + 1 } }()
			switch i { case 0: n += 1 << k; case 1: n += 8 >> k; case 2: n += int(int8(1) << int64(k)); case 3: n += 1 << (k + 1) }
		}()
	}
	return n
}
`

func TestBitsSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, bitPrograms, []string{"small", "smallShifts", "bytesAndShorts", "large", "largeShifts", "words", "hugeCounts", "hash",
		"flagSet", "durations", "standard", "atomicBits", "negativeShift"})
}

func TestBitRules(t *testing.T) {
	t.Parallel()
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"negative shift", `//tla:model
func model() { k := x - 1; x = 1 << k }`, Panic, "negative shift amount"},
		{"lost flag", `//tla:model
func model() { wg.Go(func() { n.Store(n.Load() | 1) }); n.Store(n.Load() | 2); wg.Wait(); if n.Load() != 3 { panic("lost") } }`, Panic, "lost"},
		{"atomic flags", `//tla:model
func model() { wg.Go(func() { n.Or(1) }); n.Or(2); wg.Wait(); if n.Load() != 3 { panic("lost") } }`, "", ""},
		{"in an invariant", `//tla:model
func model() { for range 4 { x += 2 } }
//tla:invariant
func even() bool { return x&1 == 0 && x>>4 == 0 && x^x == 0 }`, "", ""},
		{"backoff is a limit", `var try = 3
//tla:model
func model() { start := time.Now(); d := time.Second << try; if e := time.Since(start); e > d && e < time.Minute { panic("between") } }`, Panic, "between"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport (\"sync\"; \"sync/atomic\"; \"time\")\n\nvar _ time.Duration\nvar n atomic.Int32\nvar wg sync.WaitGroup\nvar x int\n\n" + tt.body + "\n"
			expect(t, checkOne(t, writePackage(t, src)), tt.want, tt.text)
		})
	}
}
