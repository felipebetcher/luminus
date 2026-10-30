# Async benchmarks: Luminus against C and Rust

Branch `bench/async`. Programs and harness in `bench/async/`; `bench/async/run.sh` builds every variant, checks that each prints its line and ends with status 0, and measures it. `run.sh echo` runs the echo servers under `loadgen`. The Linux rows (epoll, io_uring) are measured from this branch in another place and go in their own tables.

## Machine and versions

- Apple M5 (4 performance and 6 efficiency cores), 32 GB, macOS 27.0.1.
- Luminus `lus` built `cargo build --release` at the commit of this branch; `lus build` hands its IR to the clang below at -O2.
- C: Apple clang 21.0.0 (clang-2100.3.34.2), `-O2 -pthread`.
- Rust: rustc 1.96.0, `cargo build --release` with the release defaults (opt-level 3, codegen-units 16, no LTO); tokio 1.54.1, futures 0.3.34, pinned in `rust/Cargo.lock`.
- Each binary ran once to warm up, then 5 times; the median is kept. Nothing else ran on the machine during the runs.

## How to read the tables

- **ins/op**: instructions retired (`/usr/bin/time -l`), minus those of an empty C program (the start of a process, about 8.3M here), divided by the operations of the program. The main number. It counts the kernel side of system calls too.
- **cyc/op**: cycles the same way. A stand-in for time per operation that other work on the machine moves less than the wall.
- **peak KB**: peak memory footprint of the process.
- **allocs/op, bytes/op**: calls to `malloc` and friends and the bytes asked, counted by `count_alloc.c` through `DYLD_INSERT_LIBRARIES`, per operation. Thread stacks are `mmap`ed and not counted.
- **bin KB**: size of the binary.
- **task B**: the bytes of one task's state. Luminus: the seat of a task in its group, `(size of GroupCell - head) / seats`, or the `TaskCell`, read from the `malloc` in the IR of `lus build --emit-ir`. Rust: `size_of_val` of the future handed to `spawn`; tokio's heap cell around it is in the text. C: `sizeof` of the task struct.
- **wall ms**: median time on the wall, secondary. On this machine `real` is often two to three times the CPU time of a short run, so read cycles first.

Variant names: `lus_X` is Luminus on the driver X; `c_machine` is C state machines with no OS waiting (the analog of `inline`), `c_evented` state machines over kqueue (of `evented`), `c_pool` a pool of 4 threads (of tokio multi_thread), `c_threads` a thread per task (of `workers`); `rs_futures` is `futures::executor::LocalPool`, `rs_tokio_ct` tokio current_thread, `rs_tokio_mt` tokio multi_thread with 4 workers. `_all_`, `_full_`, `_long_` are the variants with every task alive at once, the whole skynet tree, or two long-lived tasks; only C and Rust have them. `lus_workers` and `c_threads` do the smaller counts of a thread per task (20,000 tasks, 2,000 nodes, 20,000 rounds, 10,000 timers), and their ins/op is per their own operations.

Luminus task B: the seat of a task in its group (`many`, `yield_many`, `timers`: `GroupCell(one, 64)` is 7,200 bytes, 112 a seat; `skynet`: `GroupCell(leaf, 10)` is 1,072, 104 a seat), or the `TaskCell` of the partner and its bell (`pingpong`: 120 + 16). A seat is the `TaskCell`: a header of five words (40), the mailbox where the driver writes the reply (56, the size of the largest reply), the result (8) and the state (8, 0 for a leaf with no `await`). The group's cell is allocated once, so a task in a group makes no allocation. Rust task B is the future; the heap cell tokio makes around it is 128 bytes for a future of 16, 256 for 24 to 152, 384 for 216 (one allocation); futures makes four allocations of 256 bytes in all for one spawn.

## The programs

| program | what one operation is | N (thread per task) |
|---|---|---|
| many | a task spawned, yielded once, joined; at most 64 alive (`_all_`: 1,000,000 alive) | 1,000,000 (20,000) |
| skynet | a task: 100,000 nodes run one after another, each awaited as a child of one root under one `block_on` (the macOS rows: each node the root of its own `block_on`), each spawning 10 leaves that give r*10+i; an op is a node or a leaf (`_full_`: the tree of 10^6 leaves, all spawned) | 1,100,000 (22,000) |
| yield_many | a yield: 64 tasks each yield 10,000 times | 640,000 |
| pingpong | a round, awaited as a child of one root under one `block_on` (the macOS rows: each round the root of its own `block_on`): make a one-shot signal, spawn a partner that waits on it, signal, join (`_long_`: two long-lived tasks wake each other) | 100,000 (20,000) |
| prodcons | a value sent from a producer task to a consumer over a channel of 64 | 1,000,000 |
| timers | a task that sleeps until t0 + i·10 µs; at most 64 alive (`_all_`: all alive) | 100,000 (10,000) |

Luminus builds each from what `std` has: groups of `std/driver.lus` for many, skynet, yield_many and timers, a `Bell` made for each round for pingpong. There is no Luminus prodcons (defects.md 50).

## Results, macOS arm64

### many

| variant | ins/op | cyc/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_inline | 331 | 117 | 1184 | 0.00 | 0.1 | 34 | 112 | 20 |
| lus_evented | 2668 | 765 | 1264 | 0.00 | 0.1 | 51 | 112 | 350 |
| lus_workers | 81234 | 49668 | 2304 | 1.00 | 44.0 | 34 | 112 | 110 |
| c_all_evented | 374 | 67 | 32592 | 1.00 | 32.1 | 33 | 32 | 20 |
| c_all_machine | 367 | 65 | 32592 | 1.00 | 32.1 | 32 | 32 | 20 |
| c_all_pool | 1135 | 673 | 9248 | 1.00 | 40.1 | 33 | 40 | 120 |
| c_evented | 290 | 47 | 1232 | 1.00 | 32.1 | 33 | 32 | 10 |
| c_machine | 285 | 49 | 1248 | 1.00 | 32.1 | 32 | 32 | 10 |
| c_pool | 1242 | 722 | 1360 | 1.00 | 40.1 | 33 | 40 | 120 |
| c_threads | 100799 | 63409 | 2352 | 1.00 | 11.6 | 33 | 8 | 260 |
| rs_all_futures | 2626 | 580 | 325184 | 4.00 | 275.3 | 473 | 24 | 210 |
| rs_all_tokio_ct | 3031 | 728 | 270544 | 1.00 | 268.4 | 770 | 40 | 520 |
| rs_all_tokio_mt | 4688 | 3280 | 260352 | 1.00 | 264.1 | 771 | 40 | 320 |
| rs_futures | 2120 | 326 | 1344 | 4.00 | 256.0 | 474 | 24 | 70 |
| rs_tokio_ct | 2918 | 653 | 1296 | 1.00 | 256.1 | 788 | 40 | 650 |
| rs_tokio_mt | 6081 | 4561 | 1456 | 1.00 | 256.1 | 788 | 40 | 570 |

### skynet

| variant | ins/op | cyc/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_inline | 253 | 102 | 1248 | 0.18 | 117.9 | 33 | 104 | 20 |
| lus_evented | 1811 | 616 | 1328 | 0.18 | 117.9 | 50 | 104 | 150 |
| lus_workers | 75173 | 62036 | 1440 | 1.09 | 157.4 | 34 | 104 | 8450 |
| c_evented | 256 | 33 | 1344 | 0.91 | 36.4 | 33 | 40 | 0 |
| c_full_evented | 396 | 69 | 71008 | 1.01 | 56.6 | 33 | 56 | 10 |
| c_full_machine | 392 | 70 | 71024 | 1.01 | 56.6 | 32 | 56 | 10 |
| c_full_pool | 1240 | 905 | 61776 | 1.01 | 64.7 | 33 | 64 | 80 |
| c_machine | 250 | 31 | 1312 | 0.91 | 36.4 | 32 | 40 | 0 |
| c_pool | 8542 | 7204 | 1424 | 1.00 | 48.1 | 33 | 48 | 1120 |
| c_threads | 82512 | 51947 | 1488 | 1.00 | 18.5 | 33 | 16 | 140 |
| rs_full_futures | 2834 | 625 | 638720 | 4.04 | 512.0 | 472 | 272 | 160 |
| rs_full_tokio_ct | 2509 | 648 | 290608 | 1.01 | 262.6 | 769 | 152 | 380 |
| rs_full_tokio_mt | 3037 | 2226 | 91376 | 1.01 | 258.6 | 769 | 152 | 280 |
| rs_futures | 1556 | 241 | 1344 | 3.64 | 225.5 | 474 | 16 | 60 |
| rs_tokio_ct | 2834 | 771 | 1296 | 0.91 | 116.4 | 788 | 16 | 1190 |
| rs_tokio_mt | 6495 | 3833 | 1440 | 0.91 | 116.4 | 788 | 16 | 780 |

### yield_many

| variant | ins/op | cyc/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_inline | 90 | 16 | 1184 | 0.00 | 0.1 | 34 | 112 | 0 |
| lus_evented | 1507 | 471 | 1280 | 0.00 | 0.1 | 51 | 112 | 180 |
| lus_workers | 99 | 33 | 2320 | 0.00 | 0.1 | 34 | 112 | 0 |
| c_evented | 37 | 11 | 1232 | 0.00 | 0.1 | 33 | 32 | 0 |
| c_machine | 34 | 10 | 1232 | 0.00 | 0.1 | 32 | 32 | 0 |
| c_pool | 716 | 697 | 1328 | 0.00 | 0.1 | 33 | 40 | 30 |
| c_threads | 7540 | 13013 | 2256 | 0.00 | 0.1 | 33 | 8 | 290 |
| rs_futures | 427 | 91 | 1280 | 0.00 | 0.0 | 473 | 40 | 10 |
| rs_tokio_ct | 854 | 199 | 1280 | 0.00 | 0.1 | 770 | 56 | 190 |
| rs_tokio_mt | 819 | 403 | 1424 | 0.00 | 0.1 | 770 | 56 | 20 |

### pingpong

| variant | ins/op | cyc/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_inline | 1225 | 257 | 1296 | 3.00 | 240.7 | 34 | 120 + 16 | 0 |
| lus_evented | 10445 | 3556 | 1360 | 3.00 | 240.7 | 51 | 120 + 16 | 80 |
| lus_workers | 93406 | 47966 | 1344 | 4.00 | 283.6 | 34 | 120 + 16 | 240 |
| c_evented | 726 | 115 | 1280 | 2.00 | 64.7 | 33 | 48 | 0 |
| c_long_evented | 220 | 59 | 1200 | 0.00 | 0.7 | 33 | 72 | 0 |
| c_long_machine | 210 | 53 | 1216 | 0.00 | 0.7 | 32 | 72 | 0 |
| c_long_pool | 1729 | 1107 | 1296 | 0.00 | 0.7 | 33 | 88 | 10 |
| c_machine | 708 | 108 | 1280 | 2.00 | 64.7 | 32 | 48 | 0 |
| c_pool | 79574 | 69058 | 1536 | 3.00 | 112.7 | 33 | 56 | 860 |
| c_threads | 92593 | 47717 | 1280 | 2.00 | 131.6 | 33 | 8 | 230 |
| rs_futures | 2787 | 483 | 1376 | 5.00 | 328.1 | 474 | 24 | 10 |
| rs_long_futures | 3465 | 509 | 1280 | 4.00 | 64.1 | 492 | 120 | 10 |
| rs_long_tokio_ct | 2355 | 579 | 1280 | 0.00 | 0.5 | 788 | 136 | 40 |
| rs_long_tokio_mt | 2978 | 1193 | 1424 | 0.00 | 0.7 | 788 | 136 | 10 |
| rs_tokio_ct | 16226 | 5377 | 1328 | 2.00 | 192.5 | 789 | 24 | 1160 |
| rs_tokio_mt | 51536 | 32388 | 1472 | 2.00 | 192.7 | 789 | 24 | 650 |

### prodcons

| variant | ins/op | cyc/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| c_evented | 26 | 11 | 1216 | 0.00 | 0.1 | 33 | 48 | 0 |
| c_machine | 25 | 5 | 1200 | 0.00 | 0.1 | 32 | 48 | 0 |
| c_pool | 74 | 45 | 1280 | 0.00 | 0.1 | 33 | 56 | 0 |
| rs_futures | 497 | 66 | 1264 | 1.02 | 24.3 | 492 | 104 | 10 |
| rs_tokio_ct | 718 | 177 | 1296 | 0.00 | 0.1 | 811 | 216 | 200 |
| rs_tokio_mt | 1285 | 713 | 1440 | 0.00 | 0.1 | 811 | 216 | 120 |

### timers

| variant | ins/op | cyc/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_inline | 6901 | 2498 | 1184 | 0.00 | 0.8 | 34 | 112 | 1000 |
| lus_evented | 15289 | 5543 | 1280 | 0.00 | 0.8 | 51 | 112 | 1000 |
| lus_workers | 87390 | 62240 | 2384 | 1.01 | 47.9 | 34 | 112 | 110 |
| c_all_evented | 12727 | 5162 | 5952 | 1.00 | 48.7 | 33 | 32 | 1000 |
| c_all_machine | 4889 | 2110 | 5936 | 1.00 | 48.7 | 33 | 32 | 1000 |
| c_all_pool | 20453 | 10899 | 7568 | 1.00 | 56.7 | 33 | 40 | 1000 |
| c_evented | 12719 | 4655 | 1232 | 1.00 | 32.7 | 33 | 32 | 1000 |
| c_machine | 4628 | 1869 | 1232 | 1.00 | 32.7 | 33 | 32 | 1000 |
| c_pool | 21152 | 11055 | 1392 | 1.00 | 40.7 | 33 | 40 | 1000 |
| c_threads | 84254 | 56448 | 2368 | 1.01 | 15.2 | 33 | 8 | 100 |
| rs_all_tokio_ct | 4262 | 1758 | 28256 | 1.00 | 265.8 | 792 | 136 | 1000 |
| rs_all_tokio_mt | 6399 | 4795 | 27264 | 1.00 | 264.7 | 793 | 136 | 1000 |
| rs_tokio_ct | 3937 | 1360 | 1296 | 1.00 | 256.5 | 792 | 136 | 1000 |
| rs_tokio_mt | 7996 | 5670 | 1456 | 1.00 | 256.7 | 792 | 136 | 1000 |

### echo

50 connections, 20,000 requests a second for 5 s (100,000 requests of 32 bytes), from `loadgen`, which schedules each request ahead and measures from the time it was due (no coordinated omission). ins/req is all the server's instructions, the kernel's included, over the requests, so the cost of its system calls and of its waits are in it. Medians of 5 runs.

| server | ins/req | peak KB | p50 µs | p99 µs | p999 µs | max µs | errors | allocs/req | bin KB |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_evented | 59495 | 1264 | 14 | 24 | 53 | 511 | 0 | 0.00 | 67 |
| lus_workers | 39824 | 2224 | 15 | 26 | 64 | 212 | 0 | 0.00 | 34 |
| c_evented | 37574 | 1200 | 15 | 64 | 742 | 2864 | 0 | 0.00 | 34 |
| c_threads | 34372 | 2080 | 27 | 523 | 15135 | 19307 | 0 | 0.00 | 33 |
| rs_tokio_ct | 55621 | 1312 | 15 | 37 | 116 | 548 | 0 | 0.00 | 860 |
| rs_tokio_mt | 57317 | 1456 | 15 | 103 | 1491 | 3030 | 0 | 0.01 | 860 |

## Findings

**The `inline` driver is as cheap as hand-written C.** A task spawned, yielded and joined costs 331 instructions against 285 for C state machines and 2,120 for `futures::LocalPool`; a yield 90 against 34; a skynet task 253 against 250. A yield on `inline` is answered at once, and a spawn runs the child to its end inside the spawn, so this is the cost of a step, a request and a reply with nothing to queue.

**`evented` costs about what tokio's current_thread costs, and 5 to 40 times what C over kqueue costs.** Per task: 2,668 against tokio 2,918 and C 290; per yield 1,507 against tokio 854 and C 37; per skynet task 1,811 against 2,834 and 256. A sample of a long yield_many and the IR show where it goes: each yield moves the task's 112-byte `Seat` out of the seat array and back (`swap_seat`, `put_seat`), copies `Parked` and `Reply` values of 136 bytes, and parks the task as `.Yielding` with a deadline of 0, so a round of yields is woken by a `turn`: a `kevent` with a timeout of 0, a read of the clock, and `expire`, which reads the deadline of every seat ever used (`expire` in `std/evented.lus` loops over `fresh`). C keeps a yielded task on its run queue. `evented` also waits in the poller only when its ring is empty and the root is not woken; C now follows that rule, and on Linux `evented` makes one `epoll_wait` per 64 tasks of many.

**A `block_on` on `evented` sets the loop up each time.** `run_loop` allocates its arrays on the stack (256 seats of 112 bytes, five tables of 256 words, a watch table of 8,192 words, about 100 KB) and wipes the seats at each call. A `block_on` of a root that yields once costs 7,700 instructions on `evented` and 31 on `inline` (100,000 of them, measured apart). skynet and pingpong call it once per node and per round: it is three quarters of pingpong's 10,445 instructions a round (C 726; tokio 16,226, which builds no loop but parks and unparks its thread) and about a third of a skynet node's 20,000.

**Timers cost one wait each.** The deadlines are 10 µs apart. Luminus (`inline` 6,901, `evented` 15,289) and C (`machine` 4,628, `evented` 12,719) wait for each one in the system; tokio's wheel has a resolution of 1 ms, so it fires about a hundred per wake-up (3,937). On `evented` each fire also reads every seat's deadline.

**`workers` is a thread per task, as C with a thread per task is.** Both cost 75,000 to 100,000 instructions a task, the start and join of a thread. Two differences: a yield on `workers` is answered at once and costs nothing (99), where C calls `sched_yield` (7,540); and `join_next` on `workers` sleeps a tick of 1 ms (`driver.tick`), so skynet, which waits on its group 2,000 times, takes 8.4 s on the wall against 0.14 s for C.

**Memory: no allocation per task in a group, but a fixed window.** A Luminus task in a group lives in its seat, 112 bytes, in a cell allocated once: 0 allocations per task, where tokio makes one of 256 bytes, futures four, C one of 32 to 56. The window is fixed: at most 64 tasks in a group (`driver.seat_bit`) and at most 256 on a loop of `evented` or `ring`; past 256 the process exits with status 70 at the spawn. So the rows with every task alive (`_all_`, `_full_`) have no Luminus row. With 1,000,000 tasks alive C peaks at 32 MB, tokio at 260-270 MB, futures at 325 MB; 1,000,000 Luminus seats would be 112 MB. The seat is large for what a task holds: 56 of its 112 bytes are the mailbox, as large as the largest reply of any request, and 40 the header (five words; the design said four).

**Binaries are small.** 33-51 KB for Luminus, the size of C's; 470-860 KB for Rust.

**Echo.** The Luminus server on `evented` has the lowest tail of the six (p99 24 µs, p999 53 µs) at 20,000 requests a second, and spends 59,500 instructions a request against 37,600 for C over kqueue and 55,600 for tokio current_thread. Most of a request's instructions are the kernel's (a read, a write and the waits); how many system calls each server makes is for the Linux rows (strace). The thread-per-connection C server has a p999 of 15 ms: 50 threads woken in turn. The Luminus handler echoes what each read gives with `.Read` and `.Write` requests, since `io.read_exact` and `io.write_all` in a loop are refused (defects.md 48).

**Where the comparison is not like for like.** The macOS rows of skynet and pingpong run one `block_on` per node or round in every language, the shape the programs had while Luminus could not await a child that spawns (defects.md 46, fixed); this adds the cost of `block_on` to each, which on `evented` is large. The programs now await each node or round under one root in every language (below, Linux). skynet is still one level deep, because a spawned task that opens a group is too deep (defects.md 45). pingpong signals once a round and joins, because two long-lived tasks cannot signal each other (defects.md 50); `_long_` is the real two-way ping-pong in C and Rust. The C pool's `block_on` hands each root to a worker through a condition variable, which makes `c_pool` slow on skynet and pingpong (8,542 and 79,574); tokio's `block_on` runs the root on the calling thread. The Rust window of 64 is a `VecDeque` of handles, awaited oldest first, which was cheaper than `JoinSet` here.

## skynet and pingpong with one root, Linux x86_64

The programs as they are now: one `block_on` whose root awaits each round
or node as a child, in Luminus, C and Rust. Instructions are callgrind's,
with glibc's `rep stosb` and `rep movsb` turned off so a string operation
counts as the instructions it runs (`linux.sh`); threads run one at a time
under callgrind, so the rows of threads count the work and not its
contention. Peak is GNU time's resident peak, allocations are
`count_alloc.so`'s, and task B is the cell of a task, for Luminus the
partner's `TaskCell` and its bell (pingpong) or a seat of the group
(skynet). C's `_uring` rows need liburing, which this machine lacks. No
wall time.

| variant | pingpong ins/op | peak KB | allocs/op | bytes/op | task B | skynet ins/op | peak KB | allocs/op | bytes/op | task B |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_inline | 968 | 1304 | 2.00 | 120.0 | 104 + 16 | 302 | 1308 | 0.09 | 97.5 | 104 |
| lus_evented | 3697 | 1524 | 2.00 | 120.0 | 104 + 16 | 1491 | 1524 | 0.09 | 97.5 | 104 |
| lus_ring | 3925 | 1440 | 2.00 | 120.0 | 104 + 16 | 1562 | 1440 | 0.09 | 97.5 | 104 |
| lus_workers | 3422 | 1620 | 3.00 | 160.2 | 104 + 16 | 3010 | 1836 | 1.55 | 291.2 | 104 |
| c_machine | 474 | 1360 | 2.00 | 64.0 | 48 | 168 | 1364 | 0.91 | 36.4 | 40 |
| c_evented | 484 | 1296 | 2.00 | 64.0 | 48 | 171 | 1364 | 0.91 | 36.4 | 40 |
| c_pool | 928 | 1748 | 2.00 | 80.1 | 56 | 487 | 1748 | 0.91 | 43.6 | 48 |
| rs_futures | 1981 | 2232 | 5.00 | 328.0 | 24 | 1290 | 2264 | 3.64 | 225.5 | 16 |
| rs_tokio_ct | 2900 | 2780 | 2.00 | 192.3 | 24 | 1433 | 2744 | 0.91 | 116.4 | 16 |
| rs_tokio_mt | 5085 | 3064 | 2.00 | 192.4 | 24 | 1936 | 2956 | 0.91 | 116.4 | 16 |

lus_workers does 20,000 rounds and 2,000 nodes. Against one `block_on` per
round or node, measured the same way: on `evented` one root takes pingpong
from 9,192 instructions a round to 3,697 and skynet from 1,929 per op to
1,491, and one allocation a round or node fewer; on `inline` it costs more,
968 against 894 a round and 302 against 237 per op. A stop of an awaited child goes through
two steps where a root's goes through one: the child's step returns its
`Step` by memory, writing every slot of the sum (the slots its variant
does not use are zero, since every word of a value is `noundef`, lang.md
5), and the parent takes it apart and builds the same `.Wait(want)` in its
own result, which the driver reads again; that is about 35 instructions a
stop, against the `TaskCell` and the setup of a `block_on` that the old
shape paid once a round.

## Defects met

In `defects.md`, sections 45 to 51: a spawned task that opens a group is LUS9002 (skynet as a tree); a child that spawns and joins cannot be awaited, LUS5003 (fixed: rounds and nodes are children now); a group's member with an `unbounded` loop is refused where it is placed, LUS5003 (fixed: the echo handler loops `unbounded`); `io.read_exact` awaited in a loop keeps its arguments unread, LUS2001 or LUS9002 (the echo handler uses requests); a `within` the checker finds for a request is "a value with no name", LUS2044; no two long-lived tasks can signal each other, and there is no channel (open defect 8: no prodcons, pingpong as rounds); and smaller ones.

## Left for Linux

The epoll and io_uring rows: Luminus on `evented` (epoll) and `ring`, C over epoll and over liburing (`NAME_uring.c`), Rust on tokio-uring (`rust-uring/`), and the echo servers on each. `linux.sh`, which `run.sh` sources on Linux, counts instructions with callgrind (the virtual machine has no hardware counter), memory with GNU time, heap allocations with `count_alloc.so`, and system calls with `strace -c -f`: the system calls per request of each echo server, and how often each loop waits, which this machine cannot count without root.
