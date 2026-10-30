# Linux measures for run.sh, which sources this file on Linux.
#
# Instructions come from valgrind (callgrind's count of the instructions the
# program ran in user space, every thread added), not from a hardware counter:
# a virtual machine often has no PMU, and the count is the same from run to
# run. Valgrind runs the threads of a program one at a time, so a thread that
# spins while it waits counts what it spun under valgrind's schedule, not the
# machine's. The other numbers come from runs without valgrind: the peak of
# resident memory from GNU time, the system calls from `strace -c -f`, the
# heap from count_alloc.so preloaded.
#
#   measure NAME VARIANT BIN [ARG...]
#       NAME VARIANT instructions - maxrss_bytes alloc_count alloc_bytes wall_ms
#       NAME VARIANT syscalls N
#       NAME VARIANT size BYTES
#
# maxrss and wall are the medians of RUNS runs after one warm run.

RUNS=${RUNS:-5}
LINUX_OUT=${LINUX_OUT:-../../compiler/target/bench/async}
mkdir -p "$LINUX_OUT"

count_alloc_so() {
    so="$LINUX_OUT/count_alloc.so"
    if [ ! -f "$so" ] || [ count_alloc.c -nt "$so" ]; then
        ${CC:-clang} -O2 -shared -fPIC -o "$so" count_alloc.c -ldl
    fi
    echo "$so"
}

median() {
    sort -n | awk '{ v[NR] = $1 } END { print v[int((NR + 1) / 2)] }'
}

instructions() {
    valgrind --tool=callgrind --callgrind-out-file=/dev/null "$@" 2>&1 >/dev/null \
        | awk '/Collected :/ { print $NF }'
}

syscalls() {
    strace -f -c -o "$LINUX_OUT/strace" "$@" >/dev/null 2>&1 || true
    awk '/ total$/ { print $(NF - 2) }' "$LINUX_OUT/strace"
}

measure() {
    name=$1
    variant=$2
    shift 2
    : > "$LINUX_OUT/samples"
    for i in $(seq 0 "$RUNS"); do
        start=$(date +%s%N)
        /usr/bin/time -f '%M' -o "$LINUX_OUT/time" "$@" >/dev/null 2>&1 || true
        end=$(date +%s%N)
        [ "$i" = 0 ] && continue
        echo "$(cat "$LINUX_OUT/time") $(( (end - start) / 1000000 ))" >> "$LINUX_OUT/samples"
    done
    rss=$(( $(cut -d ' ' -f 1 "$LINUX_OUT/samples" | median) * 1024 ))
    wall=$(cut -d ' ' -f 2 "$LINUX_OUT/samples" | median)
    : > "$LINUX_OUT/alloc"
    if [ -f count_alloc.c ]; then
        LD_PRELOAD=$(count_alloc_so) "$@" >/dev/null 2>"$LINUX_OUT/alloc" || true
    fi
    count=$(awk '/^alloc_count/ { print $2 }' "$LINUX_OUT/alloc")
    bytes=$(awk '/^alloc_bytes/ { print $2 }' "$LINUX_OUT/alloc")
    echo "$name $variant $(instructions "$@") - $rss ${count:--} ${bytes:--} $wall"
    echo "$name $variant syscalls $(syscalls "$@")"
    echo "$name $variant size $(stat -c %s "$1")"
}
