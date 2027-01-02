package check_test

import (
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// TestKnownBranchesAreLeftOut checks that the module does not have code that cannot run
// because of values that are known without running the program. Each case has the number
// 12345 only in such code.
func TestKnownBranchesAreLeftOut(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	for name, code := range map[string]string{
		"argument": `func size(s string) int { if s == "" { return 12345 }; return len(s) }
func model() { x = size("ab") }`,
		"result": `func two() (int, bool) { return 1, true }
func model() { n, ok := two(); if !ok { n = 12345 }; x = n }`,
		"no error": `func run() error { return nil }
func model() { if err := run(); err != nil { x = 12345 } }`,
		"an error": `type failed struct{}
func (*failed) Error() string { return "" }
func run() error { return &failed{} }
func model() { if err := run(); err == nil { x = 12345 } }`,
		"type": `func size(v any) int { if s, ok := v.(string); ok { return len(s) + 12345 }; return 1 }
func model() { x = size(1) }`,
		"method": `type sizer interface{ size() int }
type one struct{}
func (one) size() int { return 1 }
func size(v any) int { if s, ok := v.(sizer); ok { return s.size() }; return 12345 }
func model() { x = size(one{}) }`,
		"type switch": `func size(v any) int {
	switch v.(type) { case nil: return 12345; case string: return 12345 }
	return 1
}
func model() { x = size(true) }`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()

			text := "package p\n\nvar x int\n\n" + strings.Replace(code, "func model()", "//tla:model\nfunc model()", 1) + "\n"
			prog := program{name: "", text: text, others: nil}

			pkg, err := translate.Load(t.Context(), prog.write(t))
			if err != nil {
				t.Fatal(err)
			}

			const steps = 1000

			opts := translate.Options{
				Wide: false, Steps: steps, Around: nil, Others: nil, Ran: nil, Known: nil,
				Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
			}

			spec, err := pkg.Translate(t.Context(), pkg.Models[0], opts)
			if err != nil {
				t.Fatal(err)
			}

			if strings.Contains(spec.TLA, "12345") {
				t.Errorf("the module has code that cannot run:\n%s", spec.TLA)
			}
		})
	}
}
