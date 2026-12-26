package shard

import (
	"fmt"
	"testing"
)

func TestEveryNameIsInOnePart(t *testing.T) {
	for _, parts := range []int{1, 2, 4, 7, 20} {
		sizes := make([]int, parts)
		for i := range 1000 {
			sizes[partOf(fmt.Sprintf("TestGroup/case_%d", i), parts)]++
		}
		for part, n := range sizes {
			if n < 500/parts {
				t.Errorf("part %d of %d has only %d of 1000 tests", part, parts, n)
			}
		}
	}
}

func TestParse(t *testing.T) {
	for _, tt := range []struct {
		part, parts         string
		wantPart, wantParts int
		ok                  bool
	}{
		{"", "", 0, 1, true},
		{"0", "4", 0, 4, true},
		{"3", "4", 3, 4, true},
		{"4", "4", 0, 0, false}, // would run nothing
		{"-1", "4", 0, 0, false},
		{"0", "0", 0, 0, false},
		{"1", "", 0, 0, false},
		{"", "4", 0, 0, false},
		{"one", "4", 0, 0, false},
	} {
		part, parts, err := parse(tt.part, tt.parts)
		if part != tt.wantPart || parts != tt.wantParts || (err == nil) != tt.ok {
			t.Errorf("parse(%q, %q) = %d, %d, %v", tt.part, tt.parts, part, parts, err)
		}
	}
}
