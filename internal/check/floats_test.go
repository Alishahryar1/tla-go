package check_test

import (
	"fmt"
	"math"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// numbers makes numbers that look random, but are the same in each run.
type numbers uint64

func (n *numbers) bits() uint64 {
	*n ^= *n << 13
	*n ^= *n >> 7
	*n ^= *n << 17

	return uint64(*n)
}

// float returns a number that is not zero. Many have few bits, are close to others, or
// are close to one of the ends of the range.
func (n *numbers) float() float64 {
	const (
		fraction = 1<<52 - 1
		bias     = 1023
	)

	bits := n.bits()

	switch n.bits() % 5 {
	case 0: // any at all
		if val := math.Float64frombits(bits); val-val == 0 && val != 0 {
			return val
		}

		return 1
	case 1: // so small that they have fewer bits
		return math.Float64frombits(bits&fraction | 1)
	case 2:
		return float64(bits%4000)/16 + 1
	case 3: // with zeros at the end
		return -math.Float64frombits((bias-30+bits%60)<<52 | (bits&fraction)>>20<<20)
	default:
		return math.Float64frombits((bias-2+bits%5)<<52 | bits&fraction)
	}
}

// TestFloatsSameAsGo compares the results of operators on many numbers with those that
// the processor gives.
func TestFloatsSameAsGo(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const count = 150

	var rows strings.Builder

	seed := numbers(1)

	for range count {
		left, right := seed.float(), seed.float()
		if seed.bits()%4 == 0 {
			right = -math.Nextafter(left, right)
		}

		rows.WriteString("\t{")

		for _, val := range []float64{
			left, right, left + right, left - right, left * right, left / right, float64(float32(left)),
		} {
			if math.IsInf(val, 0) {
				rows.WriteString(strings.Replace(fmt.Sprintf("%+v, ", val), "Inf", "inf", 1))
			} else {
				fmt.Fprintf(&rows, "%x, ", val)
			}
		}

		fmt.Fprintf(&rows, "%t},\n", left < right)
	}

	prog := program{name: "floats", others: nil, text: `package p

var zero = 0.0
var inf = 1 / zero

var table = [...]struct{ x, y, sum, difference, product, quotient, short float64; less bool }{
` + rows.String() + `}

//tla:model
func model() {
	for _, row := range table {
		x, y := row.x, row.y
		if x+y != row.sum || x-y != row.difference || x*y != row.product || x/y != row.quotient ||
			float64(float32(x)) != row.short || (x < y) != row.less {
			panic("wrong")
		}
	}
}
`}
	if violation := checkOne(t, prog.write(t)).Violation; violation != nil {
		t.Errorf("found %v", violation)
	}
}

// mathModel compares its own results with those in a table, which has to be put in.
const mathModel = `package p

import "math"

var table = [...]struct {
	x, y, sqrt, floor, ceil, round, even, log, cbrt, atan, sin, frac, ldexp, hypot, max uint64
	exp, scale int
	short uint32
}{
%s}

//tla:model
func model() {
	for i, row := range table {
		x, y := math.Float64frombits(row.x), math.Float64frombits(row.y)
		frac, exp := math.Frexp(x)
		for j, pair := range [...]struct{ got float64; want uint64 }{
			{math.Sqrt(math.Abs(x)), row.sqrt}, {math.Floor(x), row.floor}, {math.Ceil(x), row.ceil}, {math.Round(x), row.round},
			{math.RoundToEven(x), row.even}, {math.Log(max(math.Abs(x), 0x1p-1022)), row.log},
			{math.Cbrt(x), row.cbrt}, {math.Atan(x), row.atan},
			{math.Sin(math.Mod(x, 1000)), row.sin}, {frac, row.frac}, {math.Ldexp(x, row.scale), row.ldexp},
			{math.Hypot(math.Mod(x, 1000), math.Mod(y, 1000)), row.hypot}, {math.Max(x, y), row.max},
		} {
			if math.Float64bits(pair.got) != pair.want {
				panic([2]int{i, j})
			}
		}
		short := math.Float32bits(float32(x))
		if exp != row.exp || short != row.short || math.Float32bits(math.Float32frombits(short)) != short {
			panic(i)
		}
	}
}
`

// TestMathSameAsGo does so for functions of package math. Those that use Exp are not
// among them, as the one in assembly rounds in other places than the one in Go. For
// numbers below 2^-1022, the assembly of Log gives wrong results, up to 5% off.
func TestMathSameAsGo(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const count = 60

	var rows strings.Builder

	seed := numbers(7)

	for range count {
		val, other := seed.float(), seed.float()
		size := math.Abs(val)
		normal := max(size, 0x1p-1022)
		frac, exp := math.Frexp(val)
		scale := int(seed.bits()%2400) - 1200

		rows.WriteString("\t{")

		for _, val := range []float64{
			val, other, math.Sqrt(size), math.Floor(val), math.Ceil(val), math.Round(val), math.RoundToEven(val),
			math.Log(normal), math.Cbrt(val), math.Atan(val), math.Sin(math.Mod(val, 1000)), frac, math.Ldexp(val, scale),
			math.Hypot(math.Mod(val, 1000), math.Mod(other, 1000)), math.Max(val, other),
		} {
			fmt.Fprintf(&rows, "%#x, ", math.Float64bits(val))
		}

		fmt.Fprintf(&rows, "%d, %d, %#x},\n", exp, scale, math.Float32bits(float32(val)))
	}

	prog := program{name: "math", others: nil, text: fmt.Sprintf(mathModel, rows.String())}
	if violation := checkOne(t, prog.write(t)).Violation; violation != nil {
		t.Errorf("found %v", violation)
	}
}
