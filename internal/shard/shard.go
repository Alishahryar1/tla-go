// Package shard divides the tests into parts that run on different machines.
//
// TEST_SHARDS is the number of parts and TEST_SHARD the one to run, from 0.
// Without them, all tests run.
package shard

import (
	"fmt"
	"hash/fnv"
	"os"
	"strconv"
	"testing"
)

// Parallel runs t in parallel with other tests, or skips it if it belongs to
// another part. A test with subtests must not call it, but its subtests should:
// a test that does not call it runs in every part.
func Parallel(t *testing.T) {
	t.Helper()
	part, parts, err := parse(os.Getenv("TEST_SHARD"), os.Getenv("TEST_SHARDS"))
	if err != nil {
		t.Fatal(err)
	}
	if n := partOf(t.Name(), parts); n != part {
		t.Skipf("in part %d", n)
	}
	t.Parallel()
}

func parse(part, parts string) (int, int, error) {
	if part == "" && parts == "" {
		return 0, 1, nil
	}
	n, err1 := strconv.Atoi(part)
	of, err2 := strconv.Atoi(parts)
	if err1 != nil || err2 != nil || n < 0 || n >= of {
		return 0, 0, fmt.Errorf("TEST_SHARD=%q is not a part of TEST_SHARDS=%q", part, parts)
	}
	return n, of, nil
}

// partOf depends only on name, so each test is in one part. Go's own tests are
// divided the same way.
func partOf(name string, parts int) int {
	h := fnv.New32a()
	h.Write([]byte(name))
	return int(h.Sum32() % uint32(parts))
}
