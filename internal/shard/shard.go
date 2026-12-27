// Package shard divides the tests into parts that run on different machines.
//
// TEST_SHARDS is the number of parts and TEST_SHARD the one to run, from 0.
// Without them, all tests run.
package shard

import (
	"errors"
	"fmt"
	"hash/crc32"
	"os"
	"strconv"
	"testing"
)

var errNoPart = errors.New("not a part of the tests")

// Select skips t if it belongs to another part. A test with subtests must not
// call it, but its subtests should: a test that does not call it runs in every
// part.
func Select(t *testing.T) {
	t.Helper()

	part, parts, err := parse(os.Getenv("TEST_SHARD"), os.Getenv("TEST_SHARDS"))
	if err != nil {
		t.Fatal(err)
	}

	if own := partOf(t.Name(), parts); own != part {
		t.Skipf("in part %d", own)
	}
}

func parse(part, parts string) (uint32, uint32, error) {
	if part == "" && parts == "" {
		return 0, 1, nil
	}

	const decimal, bits = 10, 32

	index, err1 := strconv.ParseUint(part, decimal, bits)
	count, err2 := strconv.ParseUint(parts, decimal, bits)

	if err1 != nil || err2 != nil || index >= count {
		return 0, 0, fmt.Errorf("%w: TEST_SHARD=%q, TEST_SHARDS=%q", errNoPart, part, parts)
	}

	return uint32(index), uint32(count), nil
}

// partOf depends only on name, so each test is in one part.
func partOf(name string, parts uint32) uint32 {
	return crc32.ChecksumIEEE([]byte(name)) % parts
}
