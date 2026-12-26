package check

import (
	"errors"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// The types are in a package of their own, as that of the program is called main
// when it runs in Go and p when it is a model.
const shapes = `package shapes

import "fmt"

type Point struct{ X, Y int }
type Side int
type Grid [2][]Point
type Shape interface{ Area() int }
type Box[T any] struct{ V T }
type Pair[K comparable, V any] struct { K K; V V }

func (Point) Area() int       { return 1 }
func (p *Point) Error() string { return "point" }
func (b *Box[T]) Kind() string { return fmt.Sprintf("%T", b.V) }

func Local() any {
	type inner struct{ n int }
	return inner{}
}
func Hidden() any { return []interface{ B(); a() }{} }
func HiddenInBox() (a, b any) {
	return Box[interface{ B(); a(); c(d int) }]{}, Box[struct{ n int; M any }]{}
}
`

// These functions run both as Go code and as models.
const typeNamePrograms = `
func same(got, want string) int {
	if got == want { return 1 }
	return 0
}
func kindOf[T any](v T) string { return fmt.Sprintf("%T|%T", v, &v) }
func basicTypes() int {
	return same(fmt.Sprintf("%T %T %T %T %T %T %T %T", 1, "a", true, 'x', byte(1), uint64(1), nil, time.Second), "int string bool int32 uint8 uint64 <nil> time.Duration")
}
func namedTypes() int {
	return same(fmt.Sprintf("%T %T %T %T", shapes.Point{}, &shapes.Point{}, shapes.Side(3), shapes.Grid{}), "shapes.Point *shapes.Point shapes.Side shapes.Grid")
}
func compositeTypes() int {
	return same(fmt.Sprintf("%T|%T|%T", []int{}, [3]*shapes.Point{}, map[string][]any{}), "[]int|[3]*shapes.Point|map[string][]interface {}") +
		2*same(fmt.Sprintf("%T|%T", []error{}, []interface{ A() int; B(int, ...string) (int, error) }{}), "[]error|[]interface { A() int; B(int, ...string) (int, error) }")
}
func chanTypes() int {
	return same(fmt.Sprintf("%T|%T|%T|%T", make(chan int), make(<-chan int), make(chan<- (<-chan int)), make(chan (<-chan int))), "chan int|<-chan int|chan<- <-chan int|chan (<-chan int)")
}
func funcTypes() int {
	return same(fmt.Sprintf("%T|%T|%T", func() {}, func(a, b int, rest ...string) (n int, err error) { return }, func(x any) func() { return nil }), "func()|func(int, int, ...string) (int, error)|func(interface {}) func()")
}
func structTypes() int {
	return same(fmt.Sprintf("%T|%T|%T", struct{}{}, struct { n int; T []string }{}, struct { shapes.Point; m *shapes.Point }{}), "struct {}|struct { n int; T []string }|struct { shapes.Point; m *shapes.Point }") +
		2*same(fmt.Sprintf("%T", struct { a int "json:\"a\"" }{}), "struct { a int \"json:\\\"a\\\"\" }")
}
func genericTypes() int {
	b := &shapes.Box[int]{}
	return same(fmt.Sprintf("%T %T", b, shapes.Pair[string, shapes.Box[bool]]{}), "*shapes.Box[int] shapes.Pair[string,p/shapes.Box[bool]]") +
		2*same(fmt.Sprintf("%T", shapes.Box[*shapes.Side]{}), "shapes.Box[*p/shapes.Side]") + 4*same(b.Kind(), "int") +
		8*same(fmt.Sprintf("%T", map[shapes.Box[shapes.Side]]shapes.Side{}), "map[shapes.Box[p/shapes.Side]]shapes.Side")
}
func inGenericCode() int {
	return same(kindOf("a"), "string|*string") + 2*same(kindOf(shapes.Point{}), "shapes.Point|*shapes.Point") + 4*same(kindOf([]any{}), "[]interface {}|*[]interface {}")
}
func throughInterfaces() (n int) {
	var none error
	var s shapes.Shape = shapes.Point{}
	for _, v := range []any{1, "a", s, &shapes.Point{}, none, []int{}} {
		n *= 2
		switch fmt.Sprintf("%T", v) { case "int", "shapes.Point", "[]int", "<nil>": n++ }
	}
	return n*2 + same(fmt.Sprintf("%T", s), "shapes.Point")
}
func errorTypes() int {
	a := errors.New("a")
	return same(fmt.Sprintf("%T %T %T %T", a, fmt.Errorf("w %w", a), fmt.Errorf("c"), fmt.Errorf("%w %w", a, a)), "*errors.errorString *fmt.wrapError *errors.errorString *fmt.wrapErrors") +
		2*same(fmt.Sprintf("%T %T %T", errors.Join(a, a), context.Canceled, context.DeadlineExceeded), "*errors.joinError *errors.errorString context.deadlineExceededError")
}
func inErrors() int { return same(fmt.Errorf("bad %T: %d%% of %v", shapes.Point{}, 5, "x").Error(), "bad shapes.Point: 5% of x") }
func otherNames() int { return same(fmt.Sprintf("%T", shapes.Local()), "shapes.inner") + 2*same(fmt.Sprintf("%T", shapes.Hidden()), "[]interface { B(); shapes.a() }") }
func hiddenInBox() int {
	a, b := shapes.HiddenInBox()
	return same(fmt.Sprintf("%T", a), "shapes.Box[interface { B(); p/shapes.a(); p/shapes.c(int) }]") + 2*same(fmt.Sprintf("%T", b), "shapes.Box[struct { p/shapes.n int; M interface {} }]")
}
`

func TestTypeNamesSameAsGo(t *testing.T) {
	t.Parallel()
	moduleSameAsGo(t, typeNamePrograms, []string{"basicTypes", "namedTypes", "compositeTypes", "chanTypes", "funcTypes", "structTypes", "genericTypes",
		"inGenericCode", "throughInterfaces", "errorTypes", "inErrors", "otherNames", "hiddenInBox"}, map[string]string{"shapes": shapes})
}

// The models of some standard types have other names than the types, and Go numbers
// local types.
func TestTypeNameUnknown(t *testing.T) {
	t.Parallel()
	for name, body := range map[string]string{
		"standard":            `s = fmt.Sprintf("%T", context.Background())`,
		"local type argument": `type inner struct{}; s = fmt.Sprintf("%T", box[inner]{})`,
	} {
		t.Run(name, func(t *testing.T) {
			shard.Parallel(t)
			src := "package p\n\nimport (\"context\"; \"fmt\")\n\nvar _ context.Context\nvar s string\n\ntype box[T any] struct{ v T }\n\n//tla:model\nfunc model() { " + body + " }\n"
			if _, err := Check(t.Context(), writePackage(t, src), Options{Jar: tlcJar(t)}); !errors.Is(err, ErrFormat) {
				t.Fatalf("err = %v, want ErrFormat", err)
			}
		})
	}
}
