#!/usr/bin/env bash
# Compares how fast two builds of tla-go check the same models:
#
#   packages/speed.sh old/tla-go new/tla-go [times]
#
# They take turns, since the speed of a machine changes over time, and the one of another
# machine is different anyway. It fails if a model surely takes a quarter longer than before.
set -euo pipefail

times=${3:-4} # with less, nothing is sure
export TLA2TOOLS_JAR=$(realpath "${TLA2TOOLS_JAR:-$(dirname "$0")/../.tools/tla2tools.jar}")

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

mkdir "$out/bin-old" "$out/bin-new"
cp "$1" "$out/bin-old/tla-go$(go env GOEXE)"
cp "$2" "$out/bin-new/tla-go$(go env GOEXE)"

cd "$(dirname "$0")"

go test -c -o "$out/speed.test" .

for _ in $(seq "$times"); do
  for version in old new; do
    PATH="$out/bin-$version:$PATH" "$out/speed.test" -test.run '^$' -test.bench . -test.benchtime 1x > "$out/run" || {
      echo "The $version version failed:"
      cat "$out/run"
      exit 1
    }
    cat "$out/run" >> "$out/$version"
  done
done

benchstat() {
  go run golang.org/x/perf/cmd/benchstat@v0.0.0-20261209194708-331cfee220ce "$@" "old=$out/old" "new=$out/new"
}

benchstat

# The columns are the name, the old time, its spread, the new time, its spread and the change,
# which is ~ if it can be chance.
benchstat -format csv 2> /dev/null | awk -F, '
  /sec\/op/ { times = 1; next }
  /^$/ { times = 0 }
  times && $1 != "geomean" { models++ }
  times && $1 != "geomean" && $6 ~ /^\+/ && $6 + 0 > 25 { print $1 " is slower: " $6; slower = 1 }
  END { if (!models) print "benchstat compared nothing"; exit slower || !models }'
