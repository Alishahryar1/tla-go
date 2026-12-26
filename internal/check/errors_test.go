package check

import (
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// errorPrograms return a digit or bit for each fact, so that a wrong one shows.
const errorPrograms = `
type codeError struct { code int }
func (e *codeError) Error() string { return "code" }
type valueError struct { a, b int }
func (e valueError) Error() string { return "value" }
func (e valueError) Timeout() bool { return e.a > 1 }
type asError struct{}
func (asError) Error() string { return "as" }
func (asError) As(target any) bool { if t, ok := target.(**codeError); ok { *t = &codeError{7}; return true }; return false }
type textError string
func (e textError) Error() string { return "text " + string(e) }
type level int
func (l level) String() string { if l == 1 { return "low" }; return "high" }
type id int
type name string

var errFull = errors.New("full")
var errFound = fmt.Errorf("%s found", "not")

func joinedStrings() (n int) {
	s, sep := "a", "\\\"é"
	s += sep
	if s == "a\\\"é" { n += 1 }
	if s+"" == s && ""+"" == "" { n += 2 }
	for range 3 { s += "b" }
	if s == "a" + sep + "bbb" { n += 4 }
	return n
}
func messages() (n int) {
	bit := 1
	check := func(err error, want string) { if err.Error() == want { n += bit }; bit *= 2 }
	check(fmt.Errorf("plain"), "plain")
	check(fmt.Errorf("100%% of %d, %v", -5, uint8(200)), "100% of -5, 200")
	check(fmt.Errorf("%v %t %s", true, 1 > 2, "a\nb"), "true false a\nb")
	check(fmt.Errorf("%v %s %d", level(1), level(2), level(3)), "low high 3")
	check(fmt.Errorf("%d %v %s", id(4), id(5), name("x")), "4 5 x")
	check(fmt.Errorf("%w: %v: %s", errFull, &codeError{1}, valueError{}), "full: code: value")
	check(fmt.Errorf("%v", textError("t")), "text t")
	var none error
	check(fmt.Errorf("%v|%w|%s", none, none, none), "<nil>|%!w(<nil>)|%!s(<nil>)")
	check(errFound, "not found")
	return n
}
func wraps() (n int) {
	inner := fmt.Errorf("a: %w", errFull)
	err := fmt.Errorf("b: %w", inner)
	if errors.Is(err, errFull) { n += 1 }
	if errors.Unwrap(err) == inner { n += 2 }
	if err.Error() == "b: a: full" { n += 4 }
	if hidden := fmt.Errorf("%v", errFull); !errors.Is(hidden, errFull) && errors.Unwrap(hidden) == nil { n += 8 }
	if fmt.Errorf("a") != fmt.Errorf("a") { n += 16 }
	both := fmt.Errorf("%w and %w", errFound, inner)
	if errors.Is(both, errFull) && errors.Is(both, errFound) && !errors.Is(both, err) { n += 32 }
	if errors.Unwrap(both) == nil { n += 64 }
	var none error
	if u, ok := fmt.Errorf("%w%w", none, inner).(interface{ Unwrap() []error }); ok && len(u.Unwrap()) == 1 { n += 128 }
	return n
}
func as() (n int) {
	err := fmt.Errorf("x: %w", fmt.Errorf("y: %w", &codeError{3}))
	var c *codeError
	if errors.As(err, &c) { n = c.code }
	var v valueError
	if errors.As(err, &v) || errors.As(nil, &v) { n = -1 }
	if errors.As(fmt.Errorf("%w", valueError{2, 4}), &v) { n = n*10 + v.a + v.b }
	var t interface{ Timeout() bool }
	if errors.As(valueError{2, 4}, &t) && t.Timeout() { n = n*10 + 1 }
	if errors.As(err, &t) { n = -1 }
	return n
}
func asMethod() (n int) {
	c := &codeError{1}
	if errors.As(fmt.Errorf("%w", asError{}), &c) { n = c.code }
	var v valueError
	if !errors.As(asError{}, &v) { n = n*10 + 1 }
	return n
}
func asLocalType() int {
	type local struct { error; n int }
	var l local
	if errors.As(fmt.Errorf("%w", local{errFull, 6}), &l) { return l.n }
	return 0
}
func asType() (n int) {
	if c, ok := errors.AsType[*codeError](fmt.Errorf("%w", &codeError{3})); ok { n = c.code }
	if c, ok := errors.AsType[*codeError](asError{}); ok { n = n*10 + c.code }
	if _, ok := errors.AsType[valueError](errFull); !ok { n = n*10 + 1 }
	if e, ok := errors.AsType[valueError](errors.Join(errFull, valueError{4, 5})); ok { n = n*10 + e.b }
	return n
}
func join() (n int) {
	if errors.Join() == nil && errors.Join(nil, nil) == nil { n += 1 }
	err := errors.Join(errFull, nil, &codeError{5})
	if err.Error() == "full\ncode" { n += 2 }
	if errors.Is(err, errFull) && !errors.Is(err, errFound) { n += 4 }
	var c *codeError
	if errors.As(fmt.Errorf("%w", err), &c) { n += c.code * 10 }
	return n
}
func wrapIn[T any](v T, err error) error { return fmt.Errorf("in: %w", err) }
func inGeneric() int { if err := wrapIn(1, errFull); errors.Is(err, errFull) && err.Error() == "in: full" { return 1 }; return 0 }
type rangeError struct { at, size int }
func (e *rangeError) Error() string { return fmt.Sprintf("%d is outside %v", e.at, span{0, e.size}) }
type span struct { from, to int }
func (s span) String() string { return fmt.Sprintf("[%d,%d)", s.from, s.to) }
var label = fmt.Sprintf("%s-%d", "a", 1)

func texts() (n int) {
	bit := 1
	check := func(got, want string) { if got == want { n += bit }; bit *= 2 }
	check(fmt.Sprintf("plain"), "plain")
	check(fmt.Sprintf(""), "")
	check(fmt.Sprintf("%d%%, %v %t %s", 5, -1, true, "x"), "5%, -1 true x")
	check(fmt.Sprintf("%v and %s", span{1, 2}, &span{3, 4}), "[1,2) and [3,4)")
	check((&rangeError{7, 3}).Error(), "7 is outside [0,3)")
	check(fmt.Errorf("at: %w", &rangeError{7, 3}).Error(), "at: 7 is outside [0,3)")
	var none error
	check(fmt.Sprintf("%v %s", none, errFull), "<nil> full")
	check(label, "a-1")
	check(fmt.Sprintf("%s", fmt.Sprintf("%s%s", "a", "b")) + "c", "abc")
	return n
}
func largeNumbers() (n int) {
	bit := 1
	check := func(got, want string) { if got == want { n += bit }; bit *= 2 }
	a, b, c, d := uint8(255), int8(-128), uint16(65535), int32(-2147483647)
	check(fmt.Sprintf("%d %d %d %d", a, b, c, d), "255 -128 65535 -2147483647")
	a++
	b--
	check(fmt.Sprintf("%v %v", a, b), "0 127")
	return n
}
func unsupported() int { if errors.Is(fmt.Errorf("%w", errors.ErrUnsupported), errors.ErrUnsupported) { return 1 }; return 0 }
`

func TestErrorsSameAsGo(t *testing.T) {
	t.Parallel()
	sameAsGo(t, errorPrograms, []string{"joinedStrings", "messages", "wraps", "as", "asMethod", "asLocalType", "asType", "join", "inGeneric", "unsupported", "texts", "largeNumbers"})
}

func TestErrorRules(t *testing.T) {
	t.Parallel()
	const header = `package p

import ("errors"; "fmt")

type codeError struct { code int }
func (e *codeError) Error() string { if e.code == 0 { return "none" }; return "code" }
var found = &codeError{}
var x int
var err = fmt.Errorf("x: %w", &codeError{3})
var base = errors.New("base")
`
	tests := []struct {
		name, body string
		want       Kind // empty for no violation
		text       string
	}{
		{"race on the target", `//tla:model
func model() { go errors.As(err, &found); errors.As(err, &found) }`, DataRace, "write the target of errors.As"},
		{"race with the target", `//tla:model
func model() { go func() { errors.As(err, &found) }(); found = nil }`, DataRace, "write found"},
		{"targets of their own", `//tla:model
func model() { for range 2 { go func() { var c *codeError; if !errors.As(err, &c) || c.code != 3 { panic("not found") } }() } }`, "", ""},
		{"race in an Error method", `//tla:model
func model() { go func() { found.code = 1 }(); _ = fmt.Errorf("a: %v", found) }`, DataRace, "found.code"},
		{"nil target", `//tla:model
func model() { var c **codeError; errors.As(err, c) }`, Panic, "target must be a non-nil pointer"},
		{"race in the arguments of a text", `//tla:model
func model() { go func() { found.code = 1 }(); _ = fmt.Sprintf("%d", found.code) }`, DataRace, "read found.code"},
		{"race in a String method", `type counter struct { n int }
func (c *counter) String() string { return fmt.Sprintf("n=%d", c.n) }
var shared = &counter{}
//tla:model
func model() { go func() { shared.n++ }(); _ = fmt.Sprintf("%v", shared) }`, DataRace, "read c.n"},
		{"text in an invariant", `//tla:model
func model() { x = 1; x = 2 }
//tla:invariant
func small() bool { return fmt.Sprintf("x=%d", x) != "x=2" }`, Invariant, "write x"},
		{"wrapped error in an invariant", `var last error
//tla:model
func model() { last = fmt.Errorf("a: %w", base) }
//tla:invariant
func known() bool { return last == nil || errors.Is(last, base) }`, "", ""},
		{"type of an error in an invariant", `var last error
//tla:model
func model() { last = base; last = err }
//tla:invariant
func never() bool { _, ok := errors.AsType[*codeError](last); return !ok }`, Invariant, "write last"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			v := checkOne(t, writePackage(t, header+tt.body+"\n")).Violation
			var got Kind
			var actions []string
			if v != nil {
				got = v.Kind
				for _, s := range append(v.Steps, v.Pending...) {
					actions = append(actions, s.Action)
					if !strings.HasSuffix(s.Pos.Filename, "p.go") {
						t.Errorf("%q is reported at %s, outside the package", s.Action, s.Pos)
					}
				}
			}
			if got != tt.want {
				t.Fatalf("violation = %q, want %q (%q)", got, tt.want, actions)
			}
			if !strings.Contains(strings.Join(actions, "\n"), tt.text) {
				t.Errorf("the report does not mention %q: %q", tt.text, actions)
			}
		})
	}
}
