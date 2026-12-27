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
