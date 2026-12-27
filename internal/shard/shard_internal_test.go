package shard

import (
	"fmt"
	"testing"
)

func TestEveryNameIsInOnePart(t *testing.T) {
	t.Parallel()

	for _, parts := range []uint32{1, 2, 4, 7, 20} {
		const tests = 1000

		sizes := make([]uint32, parts)
		for i := range tests {
			sizes[partOf(fmt.Sprintf("TestGroup/case_%d", i), parts)]++
		}

		for part, size := range sizes {
			if size < tests/2/parts {
				t.Errorf("part %d of %d has only %d of %d tests", part, parts, size, tests)
			}
		}
	}
}

func TestParse(t *testing.T) {
	t.Parallel()

	for _, test := range []struct {
		shard       string
		part, parts uint32
		ok          bool
	}{
		{"", 0, 1, true},
		{"1/4", 0, 4, true},
		{"4/4", 3, 4, true},
		{"0/4", 0, 0, false}, // would run nothing
		{"5/4", 0, 0, false},
		{"-1/4", 0, 0, false},
		{"0/0", 0, 0, false},
		{"1", 0, 0, false},
		{"/4", 0, 0, false},
		{"one/4", 0, 0, false},
	} {
		part, parts, err := parse(test.shard)
		if part != test.part || parts != test.parts || (err == nil) != test.ok {
			t.Errorf("parse(%q) = %d, %d, %v", test.shard, part, parts, err)
		}
	}
}
