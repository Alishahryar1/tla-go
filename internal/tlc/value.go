package tlc

import "fmt"

// Value is a value in a state, as TLC wrote it in JSON.
//
// Its methods panic if it is not of the type that they return. The generated
// module decides the type of every value, so that would be a mistake in tla-go.
type Value struct {
	decoded any
}

// NewValue returns what [encoding/json] decoded as a Value.
func NewValue(decoded any) Value { return Value{decoded} }

// Int returns a number.
func (v Value) Int() int {
	val, ok := v.decoded.(float64)
	if !ok {
		panic(v.mistake("a number"))
	}

	return int(val)
}

// Bool returns TRUE or FALSE.
func (v Value) Bool() bool {
	val, ok := v.decoded.(bool)
	if !ok {
		panic(v.mistake("a truth value"))
	}

	return val
}

// Text returns a string.
func (v Value) Text() string {
	val, ok := v.decoded.(string)
	if !ok {
		panic(v.mistake("a string"))
	}

	return val
}

// Items returns the elements of a sequence or set.
func (v Value) Items() []Value {
	list, ok := v.decoded.([]any)
	if !ok {
		panic(v.mistake("a sequence or set"))
	}

	items := make([]Value, len(list))
	for i, item := range list {
		items[i] = Value{item}
	}

	return items
}

// IsList reports whether v is a sequence or set.
func (v Value) IsList() bool {
	_, ok := v.decoded.([]any)

	return ok
}

// IsInt reports whether v is a number.
func (v Value) IsInt() bool {
	_, ok := v.decoded.(float64)

	return ok
}

// Field returns a field of a record.
func (v Value) Field(name string) Value {
	field, ok := v.Lookup(name)
	if !ok {
		panic(fmt.Sprintf("TLC reported %v without the field %s", v.decoded, name))
	}

	return field
}

// Lookup returns a field of a record if it is there.
func (v Value) Lookup(name string) (Value, bool) {
	record, isRecord := v.decoded.(map[string]any)
	if !isRecord {
		panic(v.mistake("a record"))
	}

	field, ok := record[name]

	return Value{field}, ok
}

// mistake says that v is not what the caller wants.
func (v Value) mistake(want string) string {
	return fmt.Sprintf("TLC reported %v (%T) instead of %s", v.decoded, v.decoded, want)
}
