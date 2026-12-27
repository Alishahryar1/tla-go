// Package shard divides the tests into parts that run on different machines.
//
// TEST_SHARD is the part to run and the number of parts, from 1/8 to 8/8 for eight.
// Without it, all tests run.
package shard

import (
	"errors"
	"fmt"
	"hash/crc32"
	"os"
	"strconv"
	"strings"
	"testing"
)

var errNoPart = errors.New("not a part of the tests")

// Select skips t if it belongs to another part. A test with subtests must not
// call it, but its subtests should: a test that does not call it runs in every
// part.
func Select(t *testing.T) {
	t.Helper()

	part, parts, err := parse(os.Getenv("TEST_SHARD"))
	if err != nil {
		t.Fatal(err)
	}

	if own := partOf(t.Name(), parts); own != part {
		t.Skipf("in part %d", own+1)
	}
}

// parse returns the part, from 0, and the number of parts.
func parse(shard string) (uint32, uint32, error) {
	if shard == "" {
		return 0, 1, nil
	}

	const decimal, bits = 10, 32

	part, parts, _ := strings.Cut(shard, "/")
	number, err1 := strconv.ParseUint(part, decimal, bits)
	count, err2 := strconv.ParseUint(parts, decimal, bits)

	if err1 != nil || err2 != nil || number < 1 || number > count {
		return 0, 0, fmt.Errorf("%w: TEST_SHARD=%q", errNoPart, shard)
	}

	return uint32(number - 1), uint32(count), nil
}

// partOf depends only on name, so each test is in one part.
func partOf(name string, parts uint32) uint32 {
	return crc32.ChecksumIEEE([]byte(name)) % parts
}
