#!/bin/sh
# Runs each program of this directory three ways and measures it: built by
# `lus build` with the facts its proofs give LLVM, built with
# `--no-attributes`, and its C file through the same clang at -O2. Before
# anything is timed, the three must print the same lines and end with the
# same status.
#
# Instructions retired are the number to read: on this machine they vary by
# a few tenths of a percent between runs, where time varies by several
# percent while other work runs. Time is the second number: user time, the
# time the processor spent on the program, which other work moves less than
# the time on the wall. Each binary runs once to warm the caches, then RUNS
# times, and the median of each number is kept. The counts include the start
# of the process, about 8M instructions, so each program runs long enough for
# that to be under 1%.
#
#   run.sh save [NAME...]   measures and keeps the result as the baseline
#   run.sh [NAME...]        measures and compares with the baseline
#
# With no NAME it runs every program: each NAME.lus beside a NAME.c.
set -eu
cd "$(dirname "$0")"
RUNS=${RUNS:-5}
CLANG=${LUS_CLANG:-clang}
OUT=../compiler/target/bench/run
BASE=../compiler/target/bench/run-baseline
mode=compare
if [ "${1:-}" = save ]; then
    mode=save
    shift
fi
if [ $# -eq 0 ]; then
    set -- $(for f in *.c; do [ -f "${f%.c}.lus" ] && echo "${f%.c}"; done)
fi
(cd ../compiler && cargo build --release --quiet)
lus=../compiler/target/release/lus
mkdir -p "$OUT"
: > "$OUT/now"
# The warning about Apple's clang is said once for each build; any other
# line of standard error stops the run.
build() {
    if ! "$lus" build --root std=../std --root bench=. "$@" 2>"$OUT/errors"; then
        grep -v "Apple's own numbering" "$OUT/errors" >&2
        exit 1
    fi
}
for name in "$@"; do
    build -o "$OUT/$name.lus" "$name.lus"
    build --no-attributes -o "$OUT/$name.bare" "$name.lus"
    "$CLANG" -O2 -o "$OUT/$name.c" "$name.c"
    for kind in lus bare c; do
        status=0
        "$OUT/$name.$kind" > "$OUT/$name.$kind.out" || status=$?
        echo "exit $status" >> "$OUT/$name.$kind.out"
    done
    for kind in bare c; do
        if ! cmp -s "$OUT/$name.lus.out" "$OUT/$name.$kind.out"; then
            echo "$name: the $kind build gives another result than lus:"
            diff "$OUT/$name.lus.out" "$OUT/$name.$kind.out" || true
            exit 1
        fi
    done
    for kind in lus bare c; do
        : > "$OUT/samples"
        for i in $(seq 0 "$RUNS"); do
            measured=$( { /usr/bin/time -l "$OUT/$name.$kind" >/dev/null; } 2>&1 || true)
            # The first run warms the caches and is not kept.
            [ "$i" = 0 ] && continue
            printf '%s\n' "$measured" | awk '
                /instructions retired/ { i = $1 }
                / real / { t = $3 * 1000 }
                END { print i, t }' >> "$OUT/samples"
        done
        printf '%s %s %s %s\n' "$name" "$kind" \
            "$(cut -d ' ' -f 1 "$OUT/samples" | sort -n | awk '{ v[NR] = $1 } END { print v[int((NR + 1) / 2)] }')" \
            "$(cut -d ' ' -f 2 "$OUT/samples" | sort -n | awk '{ v[NR] = $1 } END { print v[int((NR + 1) / 2)] }')" \
            >> "$OUT/now"
    done
done
# One row for each program: millions of instructions of each build, how many
# times C's the Luminus build retires, how many times the build with facts the
# build without them retires, and the median user time in milliseconds.
table() {
    awk '
        { n[$1] = 1; ins[$1, $2] = $3; ms[$1, $2] = $4; ins["total", $2] += $3; ms["total", $2] += $4 }
        !seen[$1]++ { order[++count] = $1 }
        END {
            order[++count] = "total"
            printf "%-14s %10s %10s %10s %7s %7s   %7s %7s %7s\n", "", "Mi lus", "Mi bare", "Mi C", "lus/C", "lus/bare", "ms lus", "ms bare", "ms C"
            for (k = 1; k <= count; k++) {
                p = order[k]
                printf "%-14s %10.1f %10.1f %10.1f %7.3f %7.3f   %7d %7d %7d\n", p,
                    ins[p, "lus"] / 1e6, ins[p, "bare"] / 1e6, ins[p, "c"] / 1e6,
                    ins[p, "lus"] / ins[p, "c"], ins[p, "lus"] / ins[p, "bare"],
                    ms[p, "lus"], ms[p, "bare"], ms[p, "c"]
            }
        }' "$1"
}
table "$OUT/now"
if [ "$mode" = save ]; then
    cp "$OUT/now" "$BASE"
    echo "baseline saved"
    exit 0
fi
if [ ! -f "$BASE" ]; then
    echo "no baseline: run run.sh save first"
    exit 1
fi
# The change of each build of each program measured now, against the
# baseline: instructions, then time.
echo
awk '
    NR == FNR { ins[$1, $2] = $3; ms[$1, $2] = $4; next }
    ($1, $2) in ins {
        printf "%-14s %-5s %+8.2f%% instructions %+8.2f%% time\n", $1, $2,
            ($3 - ins[$1, $2]) / ins[$1, $2] * 100,
            (ms[$1, $2] == 0) ? 0 : ($4 - ms[$1, $2]) / ms[$1, $2] * 100
    }' "$BASE" "$OUT/now"
