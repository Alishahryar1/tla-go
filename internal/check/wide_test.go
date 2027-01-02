package check_test

import (
	"fmt"
	"math"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// TestWideOnlyIfNeeded checks that only models that need integers with 64 bits have
// them from the start, since TLC is slower with those.
func TestWideOnlyIfNeeded(t *testing.T) {
	t.Parallel()

	for expr, wide := range map[string]bool{
		"d == e": false, "d != e": false, "d < e": false, "d <= e": false, "d > e": false, "d >= e": false,
		"d + e": false, "d - e": false, "d * 2": false, "d / 2": false, "d % e": false, "-d": false,
		"max(d, e)": false, "n + 1": false, "n & 3": false, "n << 3": false,
		"d & e": true, "d | e": true, "d ^ e": true, "d &^ e": true, "d << 1": true, "d >> 1": true,
		"n + 1<<40": true,
	} {
		t.Run(expr, func(t *testing.T) {
			shard.Select(t)
			t.Parallel()

			prog := program{
				name: "",
				text: fmt.Sprintf("package p\n\nimport \"time\"\n\nvar d, e = time.Second, time.Hour\nvar n int\n"+
					"var x any\n\n//tla:model\nfunc model() { x = %s }\n", expr),
				others: nil,
			}

			pkg, err := translate.Load(t.Context(), prog.write(t))
			if err != nil {
				t.Fatal(err)
			}

			opts := translate.Options{
				Wide: false, Steps: math.MaxInt, Around: nil, Others: nil, Ran: nil, Known: nil,
				Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
			}

			spec, err := pkg.Translate(t.Context(), pkg.Models[0], opts)
			if err != nil {
				t.Fatal(err)
			}

			if spec.Wide != wide {
				t.Errorf("wide integers: %t, want %t", spec.Wide, wide)
			}
		})
	}
}
