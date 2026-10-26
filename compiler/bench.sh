#!/bin/sh
# Measures `lus check` of the library and the examples: the instructions
# the run retires, the time it takes, and the counts `--timings` prints.
# Instructions vary by a few tenths of a percent between runs, where time
# varies by several percent, so a change is read off the instructions.
# Cycles come from the same run and show what instructions miss (cache
# misses, stalls); the peak is the largest resident size of the runs.
#
#   bench.sh save    measures and keeps the result as the baseline
#   bench.sh         measures and compares with the baseline
set -eu
cd "$(dirname "$0")"
cargo build --release --quiet
BASE=target/bench/baseline
mkdir -p target/bench
run() {
    ./target/release/lus check --timings --root std=../std --root examples=../examples ../std ../examples
}
best=""
for _ in 1 2 3; do
    measured=$( { /usr/bin/time -l sh -c 'exec "$0" "$@" >/dev/null 2>target/bench/timings' ./target/release/lus check --timings --root std=../std --root examples=../examples ../std ../examples; } 2>&1 )
    seconds=$(printf '%s\n' "$measured" | awk '/real/ {print $1}')
    instructions=$(printf '%s\n' "$measured" | awk '/instructions retired/ {print $1}')
    cycles=$(printf '%s\n' "$measured" | awk '/cycles elapsed/ {print $1}')
    rss=$(printf '%s\n' "$measured" | awk '/maximum resident set size/ {print int($1 / 1048576)}')
    if [ -z "$best" ] || [ "$(printf '%s %s\n' "$instructions" "$best" | awk '{print ($1 < $2)}')" = 1 ]; then
        best=$instructions
        best_seconds=$seconds
        best_cycles=$cycles
    fi
    if [ -z "${peak:-}" ] || [ "$rss" -gt "$peak" ]; then
        peak=$rss
    fi
done
{
    printf 'instructions %s\n' "$best"
    printf 'cycles %s\n' "$best_cycles"
    printf 'peak MB %s\n' "$peak"
    printf 'seconds %s\n' "$best_seconds"
    grep '^count ' target/bench/timings | sed 's/^count //; s/: / /'
} > target/bench/now
if [ "${1:-}" = save ]; then
    cp target/bench/now "$BASE"
    echo "baseline saved:"
    cat "$BASE"
    exit 0
fi
if [ ! -f "$BASE" ]; then
    echo "no baseline: run bench.sh save first"
    cat target/bench/now
    exit 1
fi
# One row for each line: the name, the baseline, now, and the change.
join -j 1 -t '|' \
    "$(sed -E 's/ ([0-9.]+)$/|\1/' "$BASE" | sort > target/bench/a && echo target/bench/a)" \
    "$(sed -E 's/ ([0-9.]+)$/|\1/' target/bench/now | sort > target/bench/b && echo target/bench/b)" |
    awk -F '|' '{
        change = ($2 == 0) ? 0 : ($3 - $2) / $2 * 100
        printf "%-22s %16s %16s %+8.2f%%\n", $1, $2, $3, change
    }'
