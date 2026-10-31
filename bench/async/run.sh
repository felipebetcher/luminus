#!/bin/sh
# Builds the async programs of this directory in Luminus, C and Rust, checks
# that every variant prints its line and ends with status 0, and measures
# each one.
#
#   run.sh [NAME...]   NAME is many, skynet, yield_many, pingpong, prodcons
#                      or timers; with none, all of them
#   run.sh echo        the echo servers, each driven by loadgen
#
# A variant of NAME is a file NAME_X.lus (Luminus on the driver X), a file
# NAME_X.c (C), or a binary NAME_X of rust/ (Rust). NAME_all_*, NAME_full_*
# and NAME_long_* are the same program with every task alive at once, or
# with two tasks that live as long as the program; they print NAME's line.
# The variants that run a thread per task (Luminus on `workers`, C on
# `threads`) do less work, the counts of `small` below.
#
# Instructions retired are the number to read, divided by the operations a
# program does (`ops`): a task spawned and joined, a yield, a round, a value
# sent, a timer. The counts include the start of the process, measured
# alone as the row `empty`. Each binary runs once to warm the caches, then
# RUNS times, and the median of each number is kept. On macOS the counts come
# from `/usr/bin/time -l`; on Linux, `linux.sh` replaces `measure`.
#
# Each line of a measure is
#   NAME VARIANT instructions cycles peak_bytes alloc_count alloc_bytes wall_ms
# with `-` where a number is not measured, and the lines
#   NAME VARIANT size BYTES
#   NAME VARIANT task_bytes BYTES
# The table at the end is made from them.
set -eu
cd "$(dirname "$0")"
RUNS=${RUNS:-5}
CLANG=${LUS_CLANG:-clang}
OUT=${OUT:-../../compiler/target/bench/async}
ECHO_PORT=${ECHO_PORT:-47001}
ECHO_CONNS=${ECHO_CONNS:-50}
ECHO_RATE=${ECHO_RATE:-20000}
ECHO_SECONDS=${ECHO_SECONDS:-5}
export ECHO_PORT
mkdir -p "$OUT"
PATH=$HOME/.cargo/bin:$PATH

case $(uname) in
    Darwin)
        drivers="inline evented workers"
        alloc_lib="$OUT/count_alloc.dylib"
        "$CLANG" -O2 -dynamiclib -o "$alloc_lib" count_alloc.c
        preload() { DYLD_INSERT_LIBRARIES="$alloc_lib" "$@"; }
        size_of() { stat -f %z "$1"; }
        ;;
    *)
        drivers="inline evented workers ring"
        alloc_lib="$OUT/count_alloc.so"
        "$CLANG" -O2 -shared -fPIC -o "$alloc_lib" count_alloc.c -ldl
        preload() { LD_PRELOAD="$alloc_lib" "$@"; }
        size_of() { stat -c %s "$1"; }
        ;;
esac

median() {
    sort -n | awk '{ v[NR] = $1 } END { print v[int((NR + 1) / 2)] }'
}

# The macOS measure: instructions, cycles, peak footprint and time from
# `/usr/bin/time -l`, and the heap from count_alloc.
measure() {
    name=$1
    variant=$2
    shift 2
    : > "$OUT/samples"
    for i in $(seq 0 "$RUNS"); do
        /usr/bin/time -l "$@" >/dev/null 2>"$OUT/time" || true
        # The first run warms the caches and is not kept.
        [ "$i" = 0 ] && continue
        awk '
            / real / { t = $1 * 1000 }
            /instructions retired/ { i = $1 }
            /cycles elapsed/ { c = $1 }
            /peak memory footprint/ { p = $1 }
            END { print i, c, p, t }' "$OUT/time" >> "$OUT/samples"
    done
    preload "$@" >/dev/null 2>"$OUT/alloc" || true
    count=$(awk '/^alloc_count/ { print $2 }' "$OUT/alloc")
    bytes=$(awk '/^alloc_bytes/ { print $2 }' "$OUT/alloc")
    echo "$name $variant $(cut -d ' ' -f 1 "$OUT/samples" | median) $(cut -d ' ' -f 2 "$OUT/samples" | median)" \
        "$(cut -d ' ' -f 3 "$OUT/samples" | median) ${count:--} ${bytes:--} $(cut -d ' ' -f 4 "$OUT/samples" | median)"
    echo "$name $variant size $(size_of "$1")"
}

# Variants of NAME beyond those found here, as "label command" lines;
# linux.sh may give some.
extra_variants() {
    :
}

# ---- Building ---------------------------------------------------------------

(cd ../../compiler && cargo build --release --quiet)
lus=../../compiler/target/release/lus
(cd rust && cargo build --release --quiet && cargo build --release --quiet --features cell-sizes --target-dir target/sizes)
if [ "$(uname)" = Linux ] && [ -d rust-uring ]; then
    (cd rust-uring && cargo build --release --quiet)
fi
"$CLANG" -O2 -o "$OUT/loadgen" loadgen.c
printf 'int main(void) { return 0; }\n' > "$OUT/empty.c"
"$CLANG" -O2 -o "$OUT/empty" "$OUT/empty.c"

# The warning about Apple's clang is said once for each build; any other
# line of standard error stops the run.
build_lus() {
    if ! "$lus" build --root std=../../std -o "$1" "$2" bell.c 2>"$OUT/errors"; then
        grep -v "Apple's own numbering" "$OUT/errors" >&2
        exit 1
    fi
}

build_c() {
    case $2 in
        *uring.c) "$CLANG" -O2 -pthread -o "$1" "$2" -luring ;;
        *) "$CLANG" -O2 -pthread -o "$1" "$2" ;;
    esac
}

# Every variant of NAME: a label and a binary, one pair to a line.
variants() {
    name=$1
    for d in $drivers; do
        [ -f "${name}_$d.lus" ] || continue
        [ "$OUT/lus_${name}_$d" -nt "${name}_$d.lus" ] || build_lus "$OUT/lus_${name}_$d" "${name}_$d.lus"
        echo "lus_$d $OUT/lus_${name}_$d"
    done
    for kind in long all full; do
        for d in $drivers; do
            [ -f "${name}_${kind}_$d.lus" ] || continue
            [ "$OUT/lus_${name}_${kind}_$d" -nt "${name}_${kind}_$d.lus" ] || build_lus "$OUT/lus_${name}_${kind}_$d" "${name}_${kind}_$d.lus"
            echo "lus_${kind}_$d $OUT/lus_${name}_${kind}_$d"
        done
    done
    for f in "${name}"_*.c; do
        [ -f "$f" ] || continue
        rest=${f#"${name}_"}
        rest=${rest%.c}
        case $rest in
            uring | *_uring) [ "$(uname)" = Linux ] || continue ;;
            *) ;;
        esac
        # NAME_X of another program, as yield_many is not a variant of many.
        case $rest in
            all_* | full_* | long_* | machine | evented | pool | threads | uring) ;;
            *) continue ;;
        esac
        build_c "$OUT/c_${name}_$rest" "$f"
        echo "c_$rest $OUT/c_${name}_$rest"
    done
    for b in rust/target/release/"${name}"_* rust-uring/target/release/"${name}"_*; do
        [ -x "$b" ] || continue
        rest=${b##*/}
        rest=${rest#"${name}_"}
        case $rest in
            all_* | full_* | long_* | futures | tokio_ct | tokio_mt | tokio_uring) ;;
            *) continue ;;
        esac
        echo "rs_$rest $b"
    done
    extra_variants "$name"
}

# Whether a variant runs a thread per task, and so does the smaller count.
small() {
    case $1 in
        lus_workers | c_threads) echo 1 ;;
        *) echo 0 ;;
    esac
}

# The line a program prints, and the operations it does.
expect() {
    case $1 in
        many) echo "many: the sum is right" ;;
        skynet) echo "skynet: the sum is right" ;;
        yield_many) echo "yield_many: 640000 yields" ;;
        pingpong) [ "$2" = 1 ] && echo "pingpong: 20000 rounds" || echo "pingpong: 100000 rounds" ;;
        prodcons) echo "prodcons: the sum is right" ;;
        timers) [ "$2" = 1 ] && echo "timers: 10000 fired" || echo "timers: 100000 fired" ;;
    esac
}

ops() {
    case $1 in
        many) [ "$2" = 1 ] && echo 20000 || echo 1000000 ;;
        # A node and its ten leaves.
        skynet) [ "$2" = 1 ] && echo 22000 || echo 1100000 ;;
        yield_many) echo 640000 ;;
        pingpong) [ "$2" = 1 ] && echo 20000 || echo 100000 ;;
        prodcons) echo 1000000 ;;
        timers) [ "$2" = 1 ] && echo 10000 || echo 100000 ;;
    esac
}

# ---- The echo servers ---------------------------------------------------------

# Runs a server under /usr/bin/time and loadgen against it; prints the
# server's instructions and peak footprint, then what loadgen printed.
echo_once() {
    seconds=$1
    shift
    /usr/bin/time -l "$@" >"$OUT/server.out" 2>"$OUT/time" &
    server=$!
    "$OUT/loadgen" "$ECHO_PORT" "$ECHO_CONNS" "$ECHO_RATE" "$seconds" > "$OUT/load"
    wait "$server" || true
    if [ "$(cat "$OUT/server.out")" != "echo: $ECHO_CONNS connections served" ]; then
        echo "the server $* printed another line:" >&2
        cat "$OUT/server.out" >&2
        exit 1
    fi
    awk '/instructions retired/ { i = $1 } /peak memory footprint/ { p = $1 } END { print i, p }' "$OUT/time"
    cat "$OUT/load"
}

echo_variants() {
    for d in evented workers ring; do
        [ -f "echo_$d.lus" ] || continue
        [ "$d" = ring ] && [ "$(uname)" != Linux ] && continue
        [ "$OUT/lus_echo_$d" -nt "echo_$d.lus" ] || build_lus "$OUT/lus_echo_$d" "echo_$d.lus"
        echo "lus_$d $OUT/lus_echo_$d"
    done
    for f in echo_*.c; do
        rest=${f#echo_}
        rest=${rest%.c}
        [ "$rest" = uring ] && [ "$(uname)" != Linux ] && continue
        build_c "$OUT/c_echo_$rest" "$f"
        echo "c_$rest $OUT/c_echo_$rest"
    done
    for b in rust/target/release/echo_* rust-uring/target/release/echo_*; do
        [ -x "$b" ] || continue
        echo "rs_${b##*/echo_} $b"
    done
}

# One line for each server: the median over RUNS runs of the server's
# instructions per request, its peak footprint, and the latencies loadgen
# saw, measured from the time each request was due.
run_echo() {
    echo_variants > "$OUT/echo_variants"
    : > "$OUT/echo"
    while read -r label bin; do
        : > "$OUT/echo_samples"
        for i in $(seq 0 "$RUNS"); do
            echo_once "$ECHO_SECONDS" "$bin" > "$OUT/echo_one"
            [ "$i" = 0 ] && continue
            awk '
                NR == 1 { ins = $1; peak = $2; next }
                { v[$1] = $2 }
                END { printf "%.0f %d %d %d %d %d %d\n", ins / v["requests"], peak, v["p50_us"], v["p99_us"], v["p999_us"], v["max_us"], v["errors"] }' \
                "$OUT/echo_one" >> "$OUT/echo_samples"
        done
        preload "$bin" >/dev/null 2>"$OUT/alloc" &
        server=$!
        "$OUT/loadgen" "$ECHO_PORT" "$ECHO_CONNS" "$ECHO_RATE" "$ECHO_SECONDS" > "$OUT/load"
        wait "$server" || true
        allocs=$(awk 'NR == FNR && /^alloc_count/ { c = $2 } NR != FNR && /^requests/ { r = $2 } END { printf "%.2f", c / r }' "$OUT/alloc" "$OUT/load")
        row="$label"
        for k in 1 2 3 4 5 6 7; do
            row="$row $(cut -d ' ' -f "$k" "$OUT/echo_samples" | median)"
        done
        echo "$row $allocs $(size_of "$bin")" >> "$OUT/echo"
    done < "$OUT/echo_variants"
    printf '%-16s %10s %10s %8s %8s %8s %8s %6s %10s %10s\n' "" "ins/req" "peak KB" "p50 us" "p99 us" "p999 us" "max us" "errors" "allocs/req" "bin KB"
    awk '{ printf "%-16s %10d %10d %8d %8d %8d %8d %6d %10s %10d\n", $1, $2, $3 / 1024, $4, $5, $6, $7, $8, $9, $10 / 1024 }' "$OUT/echo"
}

# Linux replaces `measure`, `echo_once` and `extra_variants` here.
[ "$(uname)" = Linux ] && . ./linux.sh

if [ "${1:-}" = echo ]; then
    run_echo
    exit 0
fi

# ---- The programs ---------------------------------------------------------------

if [ $# -eq 0 ]; then
    set -- many skynet yield_many pingpong prodcons timers
fi
: > "$OUT/now"
measure empty c "$OUT/empty" >> "$OUT/now"
for name in "$@"; do
    variants "$name" > "$OUT/variants"
    # Every variant prints its line before anything is measured.
    while read -r label bin; do
        want="$(expect "$name" "$(small "$label")")"
        status=0
        got=$("$bin" 2>/dev/null) || status=$?
        if [ "$got" != "$want" ] || [ "$status" != 0 ]; then
            echo "$name $label: printed \"$got\" and ended with $status, not \"$want\" and 0" >&2
            exit 1
        fi
    done < "$OUT/variants"
    while read -r label bin; do
        case $bin in
            rust/target/release/*) sizes=rust/target/sizes/release/${bin##*/} ;;
            *) sizes=$bin ;;
        esac
        task=$(BENCH_SIZES=1 "$sizes" 2>&1 >/dev/null | awk '/^task_bytes/ { print $2 }')
        measure "$name" "$label" "$bin" >> "$OUT/now"
        echo "$name $label task_bytes ${task:--}" >> "$OUT/now"
        echo "$name $label ops $(ops "$name" "$(small "$label")")" >> "$OUT/now"
    done < "$OUT/variants"
done

# One table for each program: instructions per operation with the start of
# the process taken out, cycles per operation, the peak footprint, heap
# allocations and bytes per operation, the size of the binary and of one
# task's state, and the median time on the wall.
awk '
    $2 == "c" && $1 == "empty" && $3 != "size" { base = $3; basec = $4; next }
    $1 == "empty" { next }
    $3 == "size" { size[$1, $2] = $4; next }
    $3 == "task_bytes" { task[$1, $2] = $4; next }
    $3 == "ops" { ops[$1, $2] = $4; next }
    {
        if (!(($1) in seen)) { seen[$1] = 1; names[++n] = $1 }
        key = $1 SUBSEP $2
        if (!(key in row)) { order[$1, ++count[$1]] = $2 }
        row[key] = $0
    }
    END {
        for (k = 1; k <= n; k++) {
            p = names[k]
            printf "\n%s\n%-18s %9s %9s %9s %10s %10s %9s %8s %8s\n", p, "", "ins/op", "cyc/op", "peak KB", "allocs/op", "bytes/op", "bin KB", "task B", "wall ms"
            for (j = 1; j <= count[p]; j++) {
                v = order[p, j]
                split(row[p, v], f, " ")
                o = ops[p, v]
                cyc = (f[4] == "-") ? "-" : sprintf("%.0f", (f[4] - basec) / o)
                al = (f[6] == "-") ? "-" : sprintf("%.2f", f[6] / o)
                by = (f[7] == "-") ? "-" : sprintf("%.1f", f[7] / o)
                printf "%-18s %9.0f %9s %9d %10s %10s %9d %8s %8d\n", v, (f[3] - base) / o, cyc, f[5] / 1024, al, by, size[p, v] / 1024, task[p, v], f[8]
            }
        }
    }' "$OUT/now"
