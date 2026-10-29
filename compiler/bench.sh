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
#
# On macOS the figures come from `/usr/bin/time -l`. On Linux the time and the
# peak come from GNU time, `/usr/bin/time -v`, and the instructions and cycles
# from `perf stat` where it runs; where it does not, both are 0 and a change
# is read off the counts and the time.
set -eu
mode=${1:-}
cd "$(dirname "$0")"
cargo build --release --quiet
BASE=target/bench/baseline
mkdir -p target/bench
check="./target/release/lus check --timings --root std=../std --root examples=../examples ../std ../examples"
# Prints `seconds instructions cycles rss_bytes` of one run of the check.
measure() {
    case "$(uname -s)" in
    Darwin)
        out=$( { /usr/bin/time -l sh -c "exec $check >/dev/null 2>target/bench/timings"; } 2>&1 )
        printf '%s %s %s %s\n' \
            "$(printf '%s\n' "$out" | awk '/real/ {print $1}')" \
            "$(printf '%s\n' "$out" | awk '/instructions retired/ {print $1}')" \
            "$(printf '%s\n' "$out" | awk '/cycles elapsed/ {print $1}')" \
            "$(printf '%s\n' "$out" | awk '/maximum resident set size/ {print $1}')"
        ;;
    *)
        if command -v perf >/dev/null 2>&1 && perf stat -e instructions true >/dev/null 2>&1; then
            out=$( { /usr/bin/time -v perf stat -x, -e instructions,cycles sh -c "exec $check >/dev/null 2>target/bench/timings"; } 2>&1 )
            instructions=$(printf '%s\n' "$out" | awk -F, '/instructions/ {print $1}')
            cycles=$(printf '%s\n' "$out" | awk -F, '/cycles/ {print $1}')
        else
            out=$( { /usr/bin/time -v sh -c "exec $check >/dev/null 2>target/bench/timings"; } 2>&1 )
            instructions=0
            cycles=0
        fi
        printf '%s %s %s %s\n' \
            "$(printf '%s\n' "$out" | awk '/Elapsed \(wall clock\)/ {n = split($NF, t, ":"); s = t[n] + 60 * t[n - 1]; if (n == 3) s += 3600 * t[1]; print s}')" \
            "$instructions" "$cycles" \
            "$(printf '%s\n' "$out" | awk '/Maximum resident set size/ {print $NF * 1024}')"
        ;;
    esac
}
best=""
for _ in 1 2 3; do
    set -- $(measure)
    seconds=$1
    instructions=$2
    cycles=$3
    rss=$(( $4 / 1048576 ))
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
if [ "$mode" = save ]; then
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
