# The Linux measures, which run.sh sources after its own.
#
# Instructions come from valgrind: callgrind's count of the instructions the
# program ran in user space, every thread added. A virtual machine often has
# no hardware counter, and the count is the same from run to run. Valgrind
# runs the threads of a program one at a time, so a thread that spins while
# it waits counts what it spun under valgrind's schedule, not the machine's.
# The peak of resident memory and the time come from runs without valgrind,
# under GNU time; the system calls from one run under `strace -c -f`.
#
# `measure` prints run.sh's line with `-` for cycles, and adds
# `NAME VARIANT N` to $OUT/syscalls. After run.sh, `syscall_table` and
# `echo_syscall_table` print the system calls per operation:
#
#   OUT=../../compiler/target/bench/async sh -c '. ./linux.sh; syscall_table'

# Valgrind counts each byte a `rep stosb` or `rep movsb` writes as an
# instruction, where the processor retires the instruction once; glibc's
# memset and memcpy use them from 2 KB on. The tunables keep glibc on its
# vector loops, whose instructions valgrind counts as the processor does.
COUNTED_GLIBC=glibc.cpu.x86_rep_stosb_threshold=0x7fffffffffffffff:glibc.cpu.x86_rep_movsb_threshold=0x7fffffffffffffff

instructions() {
    GLIBC_TUNABLES=$COUNTED_GLIBC valgrind --tool=callgrind --callgrind-out-file=/dev/null "$@" 2>&1 >/dev/null \
        | awk '/Collected :/ { print $NF }'
}

# The system calls of one run of the command, every thread added.
syscalls() {
    strace -f -c -o "$OUT/strace" "$@" >/dev/null 2>&1 || true
    awk '/ total$/ { print $(NF - 2) }' "$OUT/strace"
}

measure() {
    name=$1
    variant=$2
    shift 2
    # run.sh measures `empty` first.
    [ "$name" = empty ] && : > "$OUT/syscalls"
    : > "$OUT/samples"
    for i in $(seq 0 "$RUNS"); do
        start=$(date +%s%N)
        /usr/bin/time -f '%M' -o "$OUT/time" "$@" >/dev/null 2>&1 || true
        end=$(date +%s%N)
        # The first run warms the caches and is not kept.
        [ "$i" = 0 ] && continue
        echo "$(tail -n 1 "$OUT/time") $(((end - start) / 1000000))" >> "$OUT/samples"
    done
    preload "$@" >/dev/null 2>"$OUT/alloc" || true
    count=$(awk '/^alloc_count/ { print $2 }' "$OUT/alloc")
    bytes=$(awk '/^alloc_bytes/ { print $2 }' "$OUT/alloc")
    peak=$(($(cut -d ' ' -f 1 "$OUT/samples" | median) * 1024))
    echo "$name $variant $(instructions "$@") - $peak ${count:--} ${bytes:--} $(cut -d ' ' -f 2 "$OUT/samples" | median)"
    echo "$name $variant size $(size_of "$1")"
    echo "$name $variant $(syscalls "$@")" >> "$OUT/syscalls"
}

# System calls per operation, the start of the process taken out.
syscall_table() {
    awk '
        FILENAME ~ /syscalls$/ { calls[$1, $2] = $3; if (!(($1) in seen)) { seen[$1] = 1; names[++n] = $1 } if (!(($1, $2) in had)) { had[$1, $2] = 1; order[$1, ++count[$1]] = $2 } next }
        $3 == "ops" { ops[$1, $2] = $4 }
        END {
            base = calls["empty", "c"]
            for (k = 1; k <= n; k++) {
                p = names[k]
                if (p == "empty") continue
                printf "\n%s\n%-18s %10s %10s\n", p, "", "calls", "calls/op"
                for (j = 1; j <= count[p]; j++) {
                    v = order[p, j]
                    printf "%-18s %10d %10.3f\n", v, calls[p, v], (calls[p, v] - base) / ops[p, v]
                }
            }
        }' "$OUT/syscalls" "$OUT/now"
}

# The echo servers. Valgrind and strace slow a server many times over, so
# its instructions and system calls are counted in a run of their own at
# ECHO_SLOW_RATE requests a second, where each server keeps up; the peak and
# the latencies come from a run at ECHO_RATE without either.
ECHO_SLOW_RATE=${ECHO_SLOW_RATE:-1000}
ECHO_SLOW_SECONDS=${ECHO_SLOW_SECONDS:-10}

# The requests loadgen sent while `$@` served them; what `$@` wrote on
# standard error is left in $OUT/slow.
serve_slow() {
    "$@" >/dev/null 2>"$OUT/slow" &
    server=$!
    "$OUT/loadgen" "$ECHO_PORT" "$ECHO_CONNS" "$ECHO_SLOW_RATE" "$ECHO_SLOW_SECONDS" | awk '/^requests/ { print $2 }'
    wait "$server" || true
}

echo_once() {
    seconds=$1
    shift
    counted="$OUT/echo_counted_${1##*/}"
    if [ ! -f "$counted" ] || [ "$1" -nt "$counted" ]; then
        requests=$(serve_slow env GLIBC_TUNABLES=$COUNTED_GLIBC valgrind --tool=callgrind --callgrind-out-file=/dev/null "$@")
        ins=$(awk '/Collected :/ { print $NF }' "$OUT/slow")
        requests_traced=$(serve_slow strace -f -c -o "$OUT/strace" "$@")
        calls=$(awk '/ total$/ { print $(NF - 2) }' "$OUT/strace")
        echo "$ins $requests $calls $requests_traced" > "$counted"
    fi
    /usr/bin/time -f '%M' -o "$OUT/time" "$@" >"$OUT/server.out" 2>/dev/null &
    server=$!
    "$OUT/loadgen" "$ECHO_PORT" "$ECHO_CONNS" "$ECHO_RATE" "$seconds" > "$OUT/load"
    wait "$server" || true
    if [ "$(cat "$OUT/server.out")" != "echo: $ECHO_CONNS connections served" ]; then
        echo "the server $* printed another line:" >&2
        cat "$OUT/server.out" >&2
        exit 1
    fi
    # run.sh divides the first number by the requests of this run.
    requests=$(awk '/^requests/ { print $2 }' "$OUT/load")
    echo "$(awk -v r="$requests" '{ printf "%.0f", $1 / $2 * r }' "$counted") $(($(tail -n 1 "$OUT/time") * 1024))"
    cat "$OUT/load"
}

# System calls per request of each echo server, from its counted run.
echo_syscall_table() {
    printf '\necho\n%-18s %10s\n' "" "calls/req"
    for f in "$OUT"/echo_counted_*; do
        awk -v b="${f##*/echo_counted_}" '{ printf "%-18s %10.2f\n", b, $3 / $4 }' "$f"
    done
}
