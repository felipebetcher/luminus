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
| skynet | a task: in Luminus a tree, the root placing 100,000 nodes as members of a group of 10 seats and each node its 10 leaves in a group of its own, leaf (r, i) giving r*10+i, at most 110 tasks alive; in C and Rust 100,000 nodes one after another, each awaited by one root under one `block_on`, each spawning its 10 leaves; in the macOS rows below, in every language, each node the root of its own `block_on`; an op is a node or a leaf (`_full_`: the tree of 10^6 leaves, all spawned) | 1,100,000 (22,000) |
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


The rows above are macOS, with each node the root of its own `block_on`. The tree, measured on Linux x86_64 (the cloud virtual machine, instructions by callgrind as `linux.sh` counts them, the start of the process taken out), beside the one-level program it replaced and C on the same machine:

| variant | ins/op | peak KB | allocs/op | bytes/op | bin KB |
|---|--:|--:|--:|--:|--:|
| lus_inline, tree | 373 | 1380 | 0.09 | 97.5 | 33 |
| lus_evented, tree | 2518 | 1536 | 0.09 | 97.5 | 62 |
| lus_ring, tree | 2623 | 1616 | 0.09 | 97.5 | 78 |
| lus_inline, `block_on` per node | 237 | 1368 | 0.18 | 117.8 | 21 |
| lus_evented, `block_on` per node | 7560 | 1528 | 0.18 | 117.8 | 53 |
| c_machine | 169 | 1364 | 0.91 | 36.4 | 16 |
| c_evented | 172 | 1364 | 0.91 | 36.4 | 16 |

A leaf's seat is 104 bytes, as before (`GroupCell(leaf, 10)` is 1,072, one allocation a node); the root's `GroupCell(mid, 10)` and its `TaskCell` are 6,592 bytes together, allocated once. On `evented` the tree costs a third of the one-level program, which set the loop up at each node's `block_on`. On `inline` it costs 136 instructions an op more: a node is now a member, placed, spawned, waited on with `join_next` and released, where a `block_on` on `inline` cost 31. The check of `skynet_inline.lus` peaks at 304 MB: 188 MB is `std/driver.lus` (its `next` alone adds 84 MB), and the steps of `mid` and `tree` add 82 and 35 MB, which grow with the code the step lowering writes again at each child's `await` (defects.md 60).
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

**A `block_on` on `evented` sets the loop up each time.** `run_loop` allocates its arrays on the stack (256 seats of 112 bytes, five tables of 256 words, a watch table of 8,192 words, about 100 KB) and wipes the seats at each call. A `block_on` of a root that yields once costs 7,700 instructions on `evented` and 31 on `inline` (100,000 of them, measured apart). skynet and pingpong call it once per node and per round: it is three quarters of pingpong's 10,445 instructions a round (C 726; tokio 16,226, which builds no loop but parks and unparks its thread) and about a third of a skynet node's 20,000. skynet no longer does on Linux: it is a tree under one `block_on` (above).

**Timers cost one wait each.** The deadlines are 10 µs apart. Luminus (`inline` 6,901, `evented` 15,289) and C (`machine` 4,628, `evented` 12,719) wait for each one in the system; tokio's wheel has a resolution of 1 ms, so it fires about a hundred per wake-up (3,937). On `evented` each fire also reads every seat's deadline.

**`workers` is a thread per task, as C with a thread per task is.** Both cost 75,000 to 100,000 instructions a task, the start and join of a thread. Two differences: a yield on `workers` is answered at once and costs nothing (99), where C calls `sched_yield` (7,540); and `join_next` on `workers` sleeps a tick of 1 ms (`driver.tick`), so skynet, which waits on its group 2,000 times, takes 8.4 s on the wall against 0.14 s for C.

**Memory: no allocation per task in a group, but a fixed window.** A Luminus task in a group lives in its seat, 112 bytes, in a cell allocated once: 0 allocations per task, where tokio makes one of 256 bytes, futures four, C one of 32 to 56. The window is fixed: at most 64 tasks in a group (`driver.seat_bit`) and at most 256 on a loop of `evented` or `ring`; past 256 the process exits with status 70 at the spawn. So the rows with every task alive (`_all_`, `_full_`) have no Luminus row. With 1,000,000 tasks alive C peaks at 32 MB, tokio at 260-270 MB, futures at 325 MB; 1,000,000 Luminus seats would be 112 MB. The seat is large for what a task holds: 56 of its 112 bytes are the mailbox, as large as the largest reply of any request, and 40 the header (five words; the design said four).

**Binaries are small.** 33-51 KB for Luminus, the size of C's; 470-860 KB for Rust.

**Echo.** The Luminus server on `evented` has the lowest tail of the six (p99 24 µs, p999 53 µs) at 20,000 requests a second, and spends 59,500 instructions a request against 37,600 for C over kqueue and 55,600 for tokio current_thread. Most of a request's instructions are the kernel's (a read, a write and the waits); how many system calls each server makes is for the Linux rows (strace). The thread-per-connection C server has a p999 of 15 ms: 50 threads woken in turn. The Luminus handler echoes what each read gives with `.Read` and `.Write` requests, since `io.read_exact` and `io.write_all` in a loop are refused (defects.md 48).

**Where the comparison is not like for like.** In the macOS rows skynet and pingpong run one `block_on` per node or round in every language, because Luminus could not spawn a task that opens a group nor await a child that spawns (defects.md 45, 46, both fixed; skynet is a tree in the Linux rows); this adds the cost of `block_on` to each, which on `evented` is large. pingpong signals once a round and joins, because two long-lived tasks cannot signal each other (defects.md 50); `_long_` is the real two-way ping-pong in C and Rust. The C pool's `block_on` hands each root to a worker through a condition variable, which makes `c_pool` slow on skynet and pingpong (8,542 and 79,574); tokio's `block_on` runs the root on the calling thread. The Rust window of 64 is a `VecDeque` of handles, awaited oldest first, which was cheaper than `JoinSet` here. pingpong, and skynet in C and Rust, now await each round or node under one root (below, Linux).

## skynet and pingpong with one root, Linux x86_64

One `block_on` whose root awaits each round or node as a child, in
Luminus, C and Rust. skynet in Luminus was then one level deep, the nodes
awaited in turn as in C and Rust; it is a tree now (defects.md 45, fixed),
and these rows are not yet measured again. Instructions are callgrind's,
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

## Results, Linux x86-64

Measured at e5aa584b of this branch: pingpong and skynet are still one `block_on` a round or a node.

### Machine and versions

- Intel Xeon, family 6 model 207 (Emerald Rapids), 2.1 GHz, 4 vCPUs and 15 GB under KVM (Firecracker), kernel 6.18.44, Ubuntu 24.04, glibc 2.39. The guest has no PMU (`dmesg`: "no PMU driver, software events only"), so there is no `perf stat`.
- Luminus `lus` built `cargo build --release`; `lus build` hands its IR to Ubuntu clang 21.1.8 at -O2. C: the same clang, `-O2 -pthread`, `-luring` (liburing 2.5) for `*_uring.c`. Rust: rustc 1.96.0, release defaults; tokio 1.54.1, futures 0.3.34, tokio-uring 0.5.0 (`rust-uring/Cargo.lock`).
- valgrind 3.22.0, strace 6.8. Each binary ran once to warm up, then 5 times for peak and wall; the median is kept. Nothing else ran on the machine during the runs.

### How these tables differ from the macOS ones

- **ins/op** is callgrind's count, minus an empty C program (227,000 here), over the operations. It counts **user space only**: the kernel's side of a system call is not in it, where the macOS count has it. So `c_threads` and `lus_workers` look cheap here: creating a thread, a futex wait and `sched_yield` are kernel work. Read **calls/op** beside it.
- Valgrind counts each byte of a `rep stosb` or `rep movsb` as an instruction; glibc's memset and memcpy use them from 2 KB up. `linux.sh` runs valgrind with glibc's tunables set to keep its vector loops, so a memset counts the instructions of a vector loop, as many as a processor running that loop retires. Without them `lus_evented` pingpong read 71,139 a round, nearly all of it the wipe of the 64 KB watch table in each `block_on`.
- Valgrind runs threads one at a time, so in the rows with threads a waiting thread counts what it spun under valgrind's schedule.
- **calls/op**: system calls of the whole run (`strace -c -f`), minus the empty program's 35, over the operations.
- **peak KB**: maximum resident set (GNU time), not the macOS footprint, so 1.3 to 1.6 MB of a C or Luminus row is mostly the C library and the loader.
- Variants added on Linux: `lus_ring` (Luminus on `std/ring.lus`), `c_uring` (the C evented program whose loop waits with `io_uring_enter` through liburing, `poller_uring.h`), `rs_tokio_uring`. `c_evented` waits with `epoll_wait`, with a timerfd for deadlines below a millisecond.
- task B for Luminus pingpong: the partner's `TaskCell` (104) and its bell (16); the round's own root cell is 120, which is why a round allocates 240 bytes.

#### many

| variant | ins/op | calls/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_inline | 384 | 0.000 | 1,440 | 0.00 | 0.0 | 25 | 112 | 46 |
| lus_evented | 3,025 | 0.016 | 1,596 | 0.00 | 0.0 | 53 | 112 | 362 |
| lus_workers | 2,899 | 8.010 | 2,136 | 1.00 | 41.5 | 25 | 112 | 496 |
| lus_ring | 3,244 | 0.000 | 1,524 | 0.00 | 0.0 | 69 | 112 | 379 |
| c_all_evented | 433 | 0.000 | 48,408 | 1.00 | 32.0 | 16 | 32 | 93 |
| c_all_machine | 429 | 0.000 | 48,408 | 1.00 | 32.0 | 15 | 32 | 88 |
| c_all_pool | 748 | 0.076 | 3,224 | 1.00 | 40.0 | 17 | 40 | 1646 |
| c_all_uring | 433 | 0.000 | 48,428 | 1.00 | 32.0 | 16 | 32 | 100 |
| c_evented | 243 | 0.000 | 1,432 | 1.00 | 32.0 | 16 | 32 | 24 |
| c_machine | 239 | 0.000 | 1,432 | 1.00 | 32.0 | 15 | 32 | 21 |
| c_pool | 627 | 0.066 | 1,816 | 1.00 | 40.0 | 17 | 40 | 2304 |
| c_threads | 3,357 | 9.010 | 2,200 | 1.00 | 9.1 | 16 | 8 | 473 |
| c_uring | 243 | 0.000 | 1,452 | 1.00 | 32.0 | 16 | 32 | 22 |
| rs_all_futures | 2,376 | 0.002 | 322,344 | 4.00 | 322.3 | 543 | 24 | 677 |
| rs_all_tokio_ct | 2,603 | 0.036 | 393,500 | 1.00 | 280.8 | 838 | 40 | 607 |
| rs_all_tokio_mt | 2,747 | 0.030 | 385,444 | 1.00 | 264.0 | 838 | 40 | 890 |
| rs_futures | 1,841 | 0.000 | 2,256 | 4.00 | 256.0 | 545 | 24 | 480 |
| rs_tokio_ct | 1,933 | 0.047 | 2,724 | 1.00 | 256.0 | 842 | 40 | 272 |
| rs_tokio_mt | 2,090 | 0.168 | 2,956 | 1.00 | 256.0 | 842 | 40 | 862 |
| rs_all_tokio_uring | 2,605 | 0.036 | 393,672 | 1.00 | 280.8 | 943 | 40 | 597 |
| rs_tokio_uring | 1,884 | 0.047 | 2,788 | 1.00 | 256.0 | 940 | 40 | 291 |

#### skynet

| variant | ins/op | calls/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_inline | 237 | 0.000 | 1,436 | 0.18 | 117.8 | 20 | 104 | 49 |
| lus_evented | 1,928 | 0.000 | 1,596 | 0.18 | 117.8 | 53 | 104 | 396 |
| lus_workers | 2,848 | 9.016 | 1,892 | 1.64 | 311.5 | 24 | 104 | 4521 |
| lus_ring | 1,665 | 0.000 | 1,544 | 0.18 | 117.8 | 65 | 104 | 235 |
| c_evented | 172 | 0.000 | 1,432 | 0.91 | 36.4 | 16 | 40 | 18 |
| c_full_evented | 422 | 0.000 | 70,936 | 1.01 | 56.6 | 16 | 56 | 107 |
| c_full_machine | 418 | 0.000 | 70,936 | 1.01 | 56.6 | 16 | 56 | 100 |
| c_full_pool | 590 | 0.028 | 71,632 | 1.01 | 64.7 | 17 | 64 | 529 |
| c_full_uring | 422 | 0.000 | 70,956 | 1.01 | 56.6 | 16 | 56 | 100 |
| c_machine | 169 | 0.000 | 1,432 | 0.91 | 36.4 | 15 | 40 | 24 |
| c_pool | 737 | 4.101 | 1,808 | 1.00 | 48.0 | 17 | 48 | 12865 |
| c_threads | 3,898 | 10.004 | 1,900 | 1.64 | 198.8 | 16 | 16 | 1054 |
| c_uring | 172 | 0.000 | 1,452 | 0.91 | 36.4 | 16 | 40 | 18 |
| rs_full_futures | 2,347 | 0.004 | 615,708 | 4.04 | 554.9 | 543 | 272 | 787 |
| rs_full_tokio_ct | 2,539 | 0.021 | 427,384 | 1.01 | 273.9 | 845 | 152 | 656 |
| rs_full_tokio_mt | 2,850 | 0.085 | 136,576 | 1.01 | 258.6 | 845 | 152 | 843 |
| rs_futures | 1,311 | 0.000 | 2,292 | 3.64 | 225.5 | 546 | 16 | 338 |
| rs_tokio_ct | 1,520 | 0.091 | 2,776 | 0.91 | 116.4 | 849 | 16 | 277 |
| rs_tokio_mt | 1,912 | 1.113 | 3,000 | 0.91 | 116.4 | 849 | 16 | 4284 |
| rs_full_tokio_uring | 2,497 | 0.021 | 427,548 | 1.01 | 273.9 | 942 | 152 | 593 |
| rs_tokio_uring | 1,600 | 0.091 | 2,800 | 0.91 | 116.4 | 948 | 16 | 278 |

#### yield_many

| variant | ins/op | calls/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_inline | 83 | 0.000 | 1,440 | 0.00 | 0.0 | 25 | 112 | 8 |
| lus_evented | 1,553 | 0.016 | 1,596 | 0.00 | 0.0 | 53 | 112 | 110 |
| lus_workers | 83 | 0.001 | 2,008 | 0.00 | 0.1 | 25 | 112 | 10 |
| lus_ring | 1,725 | 0.000 | 1,524 | 0.00 | 0.0 | 69 | 112 | 130 |
| c_evented | 22 | 0.000 | 1,432 | 0.00 | 0.0 | 16 | 32 | 8 |
| c_machine | 20 | 0.000 | 1,432 | 0.00 | 0.0 | 15 | 32 | 7 |
| c_pool | 195 | 0.007 | 1,872 | 0.00 | 0.0 | 17 | 40 | 128 |
| c_threads | 10 | 1.001 | 2,244 | 0.00 | 0.0 | 16 | 8 | 150 |
| c_uring | 22 | 0.000 | 1,452 | 0.00 | 0.0 | 16 | 32 | 6 |
| rs_futures | 407 | 0.000 | 2,248 | 0.00 | 0.0 | 545 | 40 | 87 |
| rs_tokio_ct | 513 | 0.024 | 2,660 | 0.00 | 0.1 | 840 | 56 | 47 |
| rs_tokio_mt | 630 | 0.003 | 3,012 | 0.00 | 0.1 | 840 | 56 | 61 |
| rs_tokio_uring | 512 | 0.024 | 2,836 | 0.00 | 0.1 | 941 | 56 | 47 |

#### pingpong

| variant | ins/op | calls/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_inline | 892 | 0.000 | 1,436 | 3.00 | 240.0 | 21 | 104 + 16 | 10 |
| lus_evented | 9,190 | 0.000 | 1,592 | 3.00 | 240.0 | 49 | 104 + 16 | 247 |
| lus_workers | 3,331 | 9.021 | 1,748 | 4.00 | 280.2 | 21 | 104 + 16 | 1014 |
| lus_ring | 5,911 | 0.000 | 1,544 | 3.00 | 240.0 | 65 | 104 + 16 | 67 |
| c_evented | 512 | 0.000 | 1,432 | 2.00 | 64.0 | 16 | 48 | 6 |
| c_long_evented | 125 | 0.000 | 1,432 | 0.00 | 0.0 | 16 | 72 | 7 |
| c_long_machine | 115 | 0.000 | 1,432 | 0.00 | 0.0 | 16 | 72 | 5 |
| c_long_pool | 501 | 8.521 | 1,688 | 0.00 | 0.1 | 17 | 88 | 1524 |
| c_long_uring | 125 | 0.000 | 1,452 | 0.00 | 0.0 | 16 | 72 | 5 |
| c_machine | 494 | 0.000 | 1,432 | 2.00 | 64.0 | 16 | 48 | 7 |
| c_pool | 2,998 | 17.255 | 1,688 | 3.00 | 112.1 | 16 | 56 | 6980 |
| c_threads | 3,908 | 9.028 | 1,744 | 2.00 | 104.2 | 16 | 8 | 1005 |
| c_uring | 512 | 0.000 | 1,452 | 2.00 | 64.0 | 16 | 48 | 7 |
| rs_futures | 2,039 | 0.000 | 2,256 | 5.00 | 328.0 | 549 | 24 | 57 |
| rs_long_futures | 2,322 | 0.000 | 2,228 | 4.00 | 64.1 | 556 | 120 | 62 |
| rs_long_tokio_ct | 1,562 | 0.033 | 2,796 | 0.00 | 0.3 | 848 | 136 | 28 |
| rs_long_tokio_mt | 1,500 | 0.030 | 2,944 | 0.00 | 0.4 | 848 | 136 | 79 |
| rs_tokio_ct | 3,796 | 1.001 | 2,816 | 2.00 | 192.3 | 857 | 24 | 82 |
| rs_tokio_mt | 5,368 | 5.986 | 2,996 | 2.00 | 192.4 | 857 | 24 | 4054 |
| rs_long_tokio_uring | 1,563 | 0.033 | 2,760 | 0.00 | 0.3 | 944 | 136 | 36 |
| rs_tokio_uring | 4,329 | 1.001 | 2,728 | 2.00 | 192.3 | 955 | 24 | 111 |

#### prodcons

| variant | ins/op | calls/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| c_evented | 17 | 0.000 | 1,432 | 0.00 | 0.0 | 16 | 48 | 5 |
| c_machine | 17 | 0.000 | 1,432 | 0.00 | 0.0 | 16 | 48 | 5 |
| c_pool | 24 | 0.137 | 1,868 | 0.00 | 0.0 | 17 | 56 | 261 |
| c_uring | 17 | 0.000 | 1,452 | 0.00 | 0.0 | 16 | 48 | 5 |
| rs_futures | 456 | 0.000 | 2,272 | 1.02 | 24.3 | 553 | 104 | 65 |
| rs_tokio_ct | 465 | 0.016 | 2,704 | 0.00 | 0.0 | 873 | 216 | 93 |
| rs_tokio_mt | 487 | 0.865 | 2,924 | 0.00 | 0.0 | 873 | 216 | 425 |
| rs_tokio_uring | 469 | 0.016 | 2,868 | 0.00 | 0.0 | 968 | 216 | 105 |

#### timers

| variant | ins/op | calls/op | peak KB | allocs/op | bytes/op | bin KB | task B | wall ms |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_inline | 466 | 1.000 | 1,256 | 0.00 | 0.1 | 25 | 112 | 2266 |
| lus_evented | 3,984 | 0.026 | 1,412 | 0.00 | 0.1 | 53 | 112 | 1006 |
| lus_workers | 3,018 | 9.020 | 2,136 | 1.01 | 43.0 | 25 | 112 | 228 |
| lus_ring | 4,407 | 0.113 | 1,520 | 0.00 | 0.1 | 69 | 112 | 1005 |
| c_all_evented | 838 | 0.153 | 7,524 | 1.00 | 48.0 | 16 | 32 | 1007 |
| c_all_machine | 770 | 0.092 | 7,524 | 1.00 | 48.0 | 16 | 32 | 1007 |
| c_all_pool | 1,134 | 0.362 | 6,936 | 1.00 | 56.1 | 17 | 40 | 1005 |
| c_all_uring | 871 | 0.119 | 7,552 | 1.00 | 48.0 | 16 | 32 | 1007 |
| c_evented | 485 | 0.151 | 1,252 | 1.00 | 32.1 | 16 | 32 | 1005 |
| c_machine | 392 | 0.093 | 1,252 | 1.00 | 32.1 | 16 | 32 | 1005 |
| c_pool | 980 | 0.377 | 1,816 | 1.00 | 40.1 | 17 | 40 | 1004 |
| c_threads | 3,448 | 9.021 | 2,072 | 1.01 | 10.3 | 16 | 8 | 228 |
| c_uring | 511 | 0.110 | 1,280 | 1.00 | 32.1 | 16 | 32 | 1005 |
| rs_all_tokio_ct | 2,968 | 0.046 | 41,744 | 1.00 | 285.2 | 860 | 136 | 1010 |
| rs_all_tokio_mt | 3,162 | 0.114 | 41,040 | 1.00 | 264.4 | 860 | 136 | 1010 |
| rs_tokio_ct | 2,252 | 0.143 | 2,816 | 1.00 | 256.3 | 864 | 136 | 1007 |
| rs_tokio_mt | 2,385 | 0.304 | 3,088 | 1.00 | 256.4 | 865 | 136 | 1007 |
| rs_all_tokio_uring | 2,969 | 0.052 | 42,000 | 1.00 | 285.3 | 950 | 136 | 1010 |
| rs_tokio_uring | 2,265 | 0.159 | 2,652 | 1.00 | 256.3 | 957 | 136 | 1008 |

#### echo

50 connections, 20,000 requests a second for 5 s (100,000 requests of 32 bytes) from `loadgen`, measured from the time each request was due. Medians of 5 runs. Valgrind and strace slow a server many times over, so **ins/req** (user space, the start of the process included, about 25 a request for C) and **calls/req** come from one run of their own at 1,000 requests a second for 10 s, which every server keeps up with under them.

| server | ins/req | calls/req | peak KB | p50 µs | p99 µs | p999 µs | max µs | errors | allocs/req | bin KB |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| lus_evented | 3,762 | 6.93 | 1,484 | 21 | 2,281 | 6,312 | 9,518 | 0 | 0.00 | 58 |
| lus_workers | 919 | 3.90 | 2,260 | 23 | 826 | 3,692 | 8,056 | 0 | 0.00 | 29 |
| lus_ring | 4,924 | 1.96 | 1,528 | 21 | 2,097 | 4,999 | 7,438 | 0 | 0.00 | 74 |
| c_evented | 178 | 4.02 | 1,428 | 20 | 2,051 | 6,553 | 11,528 | 0 | 0.00 | 16 |
| c_threads | 196 | 2.09 | 1,936 | 20 | 351 | 4,088 | 8,880 | 0 | 0.00 | 16 |
| c_uring | 314 | 1.89 | 1,548 | 21 | 2,044 | 5,484 | 8,311 | 0 | 0.00 | 16 |
| rs_tokio_ct | 2,455 | 4.01 | 2,820 | 21 | 6,386 | 19,205 | 22,284 | 0 | 0.00 | 938 |
| rs_tokio_mt | 3,451 | 4.14 | 3,144 | 20 | 1,819 | 5,823 | 8,899 | 0 | 0.00 | 938 |
| rs_tokio_uring | 8,293 | 5.74 | 2,816 | 25 | 3,156 | 9,817 | 12,073 | 0 | 0.00 | 1,003 |

The tail is the machine's, not the servers': a thread that only reads the clock on an idle vCPU of this guest sees about 25 pauses a second longer than 1 ms (the longest 3.9 ms), the host taking the vCPU away. p50 is the number to compare; p99 and beyond move by several ms from run to run for every server.

### Findings on Linux

**Luminus `inline` is within a factor of 2 of C state machines on x86, and 5 times cheaper than Rust.** A task spawned, yielded and joined: 384 against 239 for C and 1,841 to 1,933 for futures and tokio; a yield 83 against 20 and 408 to 513; a skynet task 237 against 169; a pingpong round 892 against 494. As on macOS, no allocation per task in a group, where tokio makes one of 256 bytes and futures four.

**`evented` and `ring` cost what tokio costs per task, 12 times C's, and 3 times tokio's per yield.** many: 3,025 (`evented`) and 3,244 (`ring`) a task, against 1,933 (tokio current_thread), 1,885 (tokio-uring) and 243 (C over epoll or io_uring). yield_many: 1,553 and 1,725 a yield, against 513 and 22. A profile of many on `ring` puts 21% in `swap_seat` (two calls a task, 341 instructions each), 16% in `begin`, 15% in `visit`, 12% in `settle`: the helpers of the loop take the whole `Tasks` record of sixteen fields by value and give it back, and each moves a 112-byte `Seat` out and in. `ring` and `evented` share that code, so they cost the same.

**A `block_on` on `evented` wipes 64 KB, on `ring` 10 KB.** `evented` clears its watch table (8,192 words) at each `block_on`, `ring` has no watch table and clears five tables of 256 words (about 670 instructions). A pingpong round, one `block_on`, costs 9,190 on `evented`, 5,911 on `ring`, 3,796 on tokio and 512 in C. skynet, one `block_on` a node: 1,928 a task on `evented`, 1,665 on `ring`.

**`ring` makes no system call where no task waits on the kernel; `evented` polls once per 64 tasks.** many and yield_many: 0 calls on `ring`, 0.016 a task or yield on `evented` (15,625 and 10,000 `epoll_wait` with a timeout of 0), 0.024 to 0.047 on tokio, 0 in C, which waits only when its run queue is empty.

**`evented` sleeps to the millisecond on Linux.** `poller.lus` gives `epoll_wait` its timeout in milliseconds, rounded up, so on timers, whose deadlines are 10 µs apart, `evented` wakes 2,643 times in 1 s and fires about 38 timers a wake, each up to 1 ms late. `ring` gives `io_uring_enter` a timeout in nanoseconds and wakes 11,000 times (0.113 a timer), as C over epoll with a timerfd (0.151) or io_uring (0.110) and tokio (0.143). Per timer: 3,984 on `evented`, 4,407 on `ring`, 485 to 511 in C, 2,252 on tokio.

**Echo: `ring` makes the fewest system calls of any server, and Luminus spends the most user instructions.** A request on `ring` is 1.96 system calls (a read and a write are entries of the ring, sent with the wait in one `io_uring_enter`), the same as C over liburing (1.89) and half of epoll's (C 4.02, tokio 4.01). `evented` makes 6.93. strace of one run gives, per request: two `read`s, the first `EAGAIN`; two `epoll_ctl`, of which one fails (2,990 errors in 6,031 calls), so the interest is armed again at each wait and its first try is refused; about two `epoll_wait`; one `write`. tokio-uring makes 5.74. In user space a request costs 3,762 instructions on `evented` and 4,924 on `ring`, against 178 and 314 in C and 2,455 and 8,293 on tokio and tokio-uring: the same loop costs as above, a step, a `settle` and the moves of the seat at each request. Latency: p50 21 µs on every single-thread server.

**Memory and size.** Peak RSS 1.3 to 1.6 MB for every Luminus row on one thread, the C rows' 1.3 to 1.5 MB, against 2.2 to 3.1 MB for Rust. Binaries: 20 to 74 KB for Luminus (`ring` the largest), 15 to 17 KB for C, 540 to 1,030 KB for Rust.

**`workers` against C threads.** Both start a thread per task: 8 to 9 system calls a task (on `workers`: `clone3`, `madvise`, four `rt_sigprocmask`, `set_robust_list`, `rseq`), about 3,000 user instructions. A yield on `workers` is answered at once (83, no call), where C calls `sched_yield` (1.00 a yield). skynet on `workers` takes 4.5 s on the wall against 1.1 s in C, the tick of 1 ms in `join_next`, as on macOS.

### Measurement problems met on Linux

- No PMU in the guest: instructions come from valgrind, user space only.
- Valgrind counts a `rep stosb` per byte: the tunables in `linux.sh` fix it (e5aa584b).
- `run.sh` sourced `linux.sh` before it defined the echo functions, so the macOS `echo_once` ran on Linux (e5aa584b).
- `run.sh`'s table took the line `empty c size N` as the empty program's count, so it never took the start of the process out. On macOS that is 8.3M instructions over the operations: about 8 an operation for 1,000,000, 415 to 830 for the rows of a thread per task. Fixed with these tables; the macOS tables above are as they were measured.
- The guest's own pauses make echo's p99 and beyond the machine's.

No defect of the checker or the library blocked a Linux program: every `ring` variant is its `evented` twin with the driver's name changed, and builds and runs.

### Left undone

- Echo with more connections than one group holds (64): the Luminus servers take 50.
- Cycles per operation: no counter here.
- pingpong and skynet in their new shape (one `block_on`, rounds and nodes as children): measured on the branch that changed them, not here.

## After the drivers were made cheaper (branch `perf/evented-in-place`)

Linux x86-64, the same machine and the same measures as "Results, Linux x86-64" above (`linux.sh` with glibc on its vector loops; callgrind, user space only, minus the empty program; peak RSS of GNU time; `count_alloc.so`; `strace -f -c`). The "before" columns are the library at `c13d8b36`, measured here, and agree with the tables above to the instruction. The programs are those of `bench/async` at `c13d8b36`: pingpong and skynet still run one `block_on` a round and a node.

### What changed

| | before | after |
|---|--:|--:|
| `Header` (`link`, `run`, `waiter`) | 40 B, 5 words | 24 B, 3 words |
| `TaskCell(one)` (a task of many, yield_many) | 112 B | 96 B |
| `GroupCell(one, 64)` | 7,200 B | 6,176 B |
| seat of `evented` / `ring` (a task to step) | 112 B | 32 B |
| what a task whose request waits keeps beside its seat (`Sleeper`) | in the seat | 112 B, touched only by a request that waits |
| the loop's state passed to each of its functions | 18 words by value, in and out | 1 word, the address of a 112-byte cell |
| `block_on` set-up on `evented` | 64 KB watch table and 4 tables of 2 KB zeroed, 256 seats written and read | counts reset; tables made once by `open`; seats never wiped |
| mailbox `Letter`, `Request`, `Step`, `Bound`, `Op` | 48, 56, 64, 16, 40 B | unchanged |

- `evented`, `ring`: the tables live on the heap from `open` to `close`; the seats are written in order on the stack, and their type says the cells below the count used are seats and the rest empty, so a run empties only what it used. The loop's counts are in one cell whose address its functions take, with the tokens of its arrays beside it. A seat is the three words that step a task; a parked request sits at the same index of a second array. A yield is answered where the step is taken in and the task goes to the back of the ring. The loop visits its ring a pass at a time and asks the poller (or `io_uring_enter`) at the end of a pass only where nothing is queued and the root cannot run, or, without waiting, where a request waits on it or on a deadline and 61 tasks ran since the last look (`ring`: where an entry is to be sent or the kernel holds a request).
- `evented`: a registration is modified first and added only where the poller does not hold it; `poller.lus` waits with `epoll_pwait2`, to the nanosecond (an `ENOSYS` kernel falls back to `epoll_wait`).
- `workers`: a group's wait sleeps on the futex of the group's `waiter` word, which the next member to end wakes, instead of a tick of 1 ms.
- The task cell: `flags` is gone (nothing read it at run time) and `start` is folded into `link`.

### Results

Instructions per operation, before → after. Peak RSS, allocations and bytes per operation are within 10% of before for every row (peak 1.3 to 1.6 MB on one thread, 1.6 to 2.1 MB on `workers`; skynet and pingpong allocate 16 and 32 bytes fewer per operation, the smaller `TaskCell`).

| program | `evented` | `ring` | `workers` | `inline` | C over epoll | tokio ct |
|---|--:|--:|--:|--:|--:|--:|
| many (a task) | 3,025 → 993 | 3,244 → 1,142 | 2,898 → 2,915 | 384 → 404 | 243 | 1,933 |
| skynet (a node or leaf) | 1,928 → 692 | 1,665 → 791 | 2,862 → 2,772 | 237 → 221 | 172 | 1,520 |
| yield_many (a yield) | 1,553 → 275 | 1,725 → 328 | 83 → 83 | 83 → 83 | 22 | 513 |
| pingpong (a round) | 9,190 → 2,275 | 5,911 → 2,697 | 3,326 → 3,329 | 892 → 892 | 512 | 3,796 |
| timers (a timer) | 3,705 → 2,652 | 3,757 → 3,263 | 3,016 → 3,027 | 466 → 478 | 477 | 2,252 |

System calls per operation, before → after: many and yield_many on `evented` 0.016 → 0 (15,625 and 10,000 `epoll_wait` with a timeout of 0 → none); every other `evented` and `ring` row of many, skynet, yield_many and pingpong is 0 → 0. timers on `evented`: 0.028 → 0.097 calls a timer, since a wait now ends at its deadline to the nanosecond and fires fewer timers late, as `ring` (0.116 → 0.135) and C with a timerfd (0.151) do. skynet on `workers`: 2,031 `clock_nanosleep` of a millisecond → none, and 234 → 313 `futex` calls; its instructions do not change, since the time went to sleeping.

Echo, 50 connections (ins/req and calls/req from the slow counted run, as above):

| server | ins/req | calls/req |
|---|--:|--:|
| lus_evented | 3,762 → 2,441 | 6.93 → 5.98 |
| lus_ring | 4,924 → 4,132 | 1.96 → 1.97 |
| lus_workers | 919 → 839 | 3.90 → 3.95 |
| c_evented, c_uring | 178, 316 | 4.00, 1.98 |
| tokio ct, tokio-uring | 2,460, 8,369 | 4.02, 5.86 |

On `evented` a request is now one `epoll_ctl` (two before, one of them failing), two `read`s (the second `EAGAIN`), a `write` and about two waits.

### Where the rest goes

A yield on `evented` is 275 instructions against 22 in C. A profile: the `Request` and the `Stepped` the task's step returns, by value, through `step_task`, `settle` and `begin` (a `Request` is 56 bytes and a `Step` 64, the largest kind of request whatever the task asks); the root's loop, whose state holds the root's parked request; and the task's own step, which makes the invariants of its mailbox. What is left needs the request written where the driver reads it, and the reply where the task reads it, which changes the `Machine` contract and its lowering in the compiler; and a mailbox sized by the requests a machine can make, which needs either the reply in the frame's state at the stop that awaits it, or a layout rule for a family over an erased index limited to values known where the program is built.

### The seat count at `open`, and a spawn on a full loop that waits

`driver.open` takes `tasks` (default `default_tasks` = 2^20). `evented` allocates its seat tables once for that count and writes a cell only once a task first takes its seat. Same measures as above. "Before" is the library at `a6057ac2` (`feat/channel`, which holds the cheaper drivers); the programs are those of `bench/async` there (pingpong and skynet are one `block_on`, with rounds and nodes as children).

Address space against memory touched (`many_evented`, 64 tasks live at most, a million spawned):

| `tasks` | mapped by `mmap` | peak RSS |
|---|--:|--:|
| 2^20 (default) | 178.1 MB | 1,576 KB |
| 64 | 2.1 MB | 1,576 KB |

The 176 MB of the default (32 B seat + 112 B sleeper + 4 words, 176 B a seat) are reserved and not touched: peak RSS is the same to the kilobyte. The bytes per operation below count that one allocation spread over the operations (184 B a task of many is 178 MB over a million); the number of allocations per operation is unchanged.

Instructions per operation on `evented`, before → after:

| program | before | rows of words, cycle | word tables, cycle | word tables, front and tail (kept) |
|---|--:|--:|--:|--:|
| many (a task) | 1,030 | 1,234 | 1,176 | 1,049 |
| skynet (a node or leaf) | 780 | 936 | 901 | 790 |
| yield_many (a yield) | 293 | 339 | 315 | 300 |
| pingpong (a round) | 2,625 | 3,140 | | 2,755 |
| timers (a timer) | 2,892 | 3,141 | | 2,577 |

- Rows: one table of `(next, mark, until, spare)` rows was read and written whole at each change of one word: +20%.
- Cycle: a ring with only its tail in the loop's cell (to keep the cell at eight words of one type, the most the checker states facts between) cost a read and a write more per queue and unqueue. Packing the poller and bell counts into one word gave the room for `front` back.
- `perform` called from the retry paths too was no longer inlined into `begin`: +110 a spawn. A key `again` gives `begin` a copy of its own.
- What is left, 1 to 5%: the check `i < fresh` at each word of a seat table, where the tables were 256 cells and the check `i < 256`; and in pingpong the root's retry path, which can now seat a spawn that waited. The check stays: the index comes from the ring, a mark or a key, and no proof here says it is below `fresh`; a ghost list of the ring with that fact would erase it at the cost of a proof at each queue.
- timers falls by 11%: its `epoll_pwait2` calls vary from run to run with the clock (11.2 k to 11.7 k for 100 k timers), and so does the work of a wake.
- Peak RSS and allocations per operation are unchanged in every row.

`ring`, the same change (five word tables, a seat's flight the fifth), one run each (valgrind's count does not vary):

| program | before | after | peak KB before → after | system calls/op |
|---|--:|--:|--:|--:|
| many (a task) | 1,166 | 1,179 | 1,520 → 1,572 | 0 → 0 |
| skynet (a node or leaf) | 878 | 901 | 1,516 → 1,568 | 0 → 0 |
| yield_many (a yield) | 337 | 343 | 1,520 → 1,572 | 0 → 0 |
| pingpong (a round) | 3,154 | 3,240 | 1,516 → 1,568 | 0.0002 → 0.0003 |
| timers (a timer) | 3,044 | 3,033 | 1,516 → 1,544 | 0.121 → 0.127 |

- +1 to +3% instructions, from the check `i < fresh` at each word of a seat table, as on `evented`.
- Peak RSS +52 KB: the first page of each of the seven seat tables, touched by the first task, and the allocator's bookkeeping of seven large blocks. It does not grow with `tasks`.
- Allocations per operation are unchanged; the bytes per operation are the one allocation of the tables (193 MB at the default, 184 B a seat) spread over the operations.
- Lowering a mask of 2^32 - 1 (`grouped & 4294967295`) never ended once another mask's type was among the keys of the program (compiler defect, reported); both drivers take the low half by a conversion to 32 bits.

### Seat indices proved below the seats in use

The task state's type names the count of seats in use, `Tasks(places, f)`; the ring's links and the stack of spares hold only indices below it (`AllBelow`), and `front`/`tail` are below it while a seat is queued, so every access of a seat table on the path of a step needs no run-time check. A key from outside (a `.Cancel`, a wake's `who - 2`, a completion's key on `ring`) is checked once where it enters (`seat_below`); `give_seat` keeps its check of `spares`. "Before" is the branch at `c01e9207` (with the step lowering of `perf/step-linear`), one run each:

| program | `evented` before → after | `ring` before → after |
|---|--:|--:|
| many (a task) | 1,084 → 1,036 | 1,233 → 1,189 |
| skynet (a node or leaf) | 1,094 → 1,052 | 1,269 → 1,224 |
| yield_many (a yield) | 291 → 271 | 344 → 325 |
| pingpong (a round) | 2,746 → 2,655 | 3,232 → 3,124 |
| timers (a timer) | 2,866 → 2,824 | 3,403 → 3,692 |

Peak RSS, allocations and system calls per operation unchanged. timers follows the clock: its wakes, calls and peak vary from run to run (`ring` 3,403 → 3,692 is that, not the change). A yield now costs less than before the seat count at `open` (293 at `a6057ac2`).

### The request and the reply in the task's mail, and a cheap park

Three changes, one run each, on Linux x86-64:
- the backend rule of lang.md 5 (`0d6dea3f`, `c854ebcf`): a sum written to memory writes its tag and its constructor's fields only;
- item 2: the step writes its request into the task's mail and reads its reply there; a yield is answered where it lies (`driver.asked_yield`);
- the cheap park: a request that waits stays in the mail and the loop works on it in place; the sleeper table is gone, a parked seat holds `.Woke`'s fields and the mail's address.

Instructions per operation:

| program | driver | seat proof (`21a64f02`) | + sum-write rule (`d49bdfab`) | + item 2 (`8cf98370`) | + cheap park |
|---|---|--:|--:|--:|--:|
| yield_many (a yield) | evented | 271 | 242 | 205 | 209 |
| yield_many | ring | 325 | 294 | 248 | 259 |
| many (a task) | evented | 1,036 | 921 | 899 | |
| many | ring | 1,189 | 1,079 | 1,047 | 954 |
| pingpong (a round) | evented | 2,655 | 2,371 | 2,426 | 2,166 |
| pingpong | ring | 3,124 | 2,872 | 2,943 | 2,579 |
| yield_many | inline | 84 | 72 | 75 | |
| pingpong | inline | | 893 | 832 | |

A park, on prodcons on `evented` with the channel's retry set to 0 (15,624 parks in a million messages): 89.4 M instructions before the sum-write rule, 85.0 M after it, 86.0 M after item 2, 76.5 M after the cheap park, about 830 fewer a park in all. Finding the waiter (`take_ring`, `bell_rang`) was under 5% of a park; the rest was the request moved by value as the whole sum.

Memory: the task cell grows by 16 bytes with item 2 (`Mail`, 64 bytes, in place of `Letter`, 48); skynet allocates 15 bytes more an operation. A seat takes 72 bytes of the tables on `evented` and 80 on `ring`, against 176 and 184, so the default count reserves about 75 and 84 MB of address space. Peak RSS is unchanged.

### The mail in the task's frame, one cell per kind (item 5)

The `TaskCell` loses its 64-byte mail: a stop that awaits a request holds the mail of its own operation's kind in the frame's slots, one cell per kind the machine's own stops await. A task cell that only yields goes from 112 to 88 bytes (header 24, result 8, state 16, the yield's mail 40). Base: `91f53dc4d` with its own compiler; after: `perf/mail-by-kind`. One run each.

| program | driver | bytes/op before → after | instructions/op before → after |
|---|---|--:|--:|
| skynet (a node or leaf) | inline | 97.5 → 39.3 | 346 → 268 |
| skynet | evented | 166.2 → 115.6 | 830 → 739 |
| skynet | ring | 173.7 → 123.2 | 994 → 909 |
| skynet | workers | 287.6 → 230.8 | 3,766 → 3,482 |
| many (a task) | inline | 0 → 0 | 378 → 230 |
| many | evented | 75.6 → 84.0 | 796 → 693 |
| many | ring | 83.9 → 92.3 | 947 → 852 |
| yield_many (a yield) | inline | | 75 → 50 |
| yield_many | evented | | 208 → 196 |
| yield_many | ring | | 259 → 264 |
| pingpong (a round) | inline | 120 → 96 | 832 → 642 |
| pingpong | evented | 876 → 936 | 2,153 → 1,949 |
| pingpong | ring | 959 → 1,019 | 2,547 → 2,310 |

- skynet allocates a task cell per leaf: 58 bytes fewer per operation on every driver.
- many's, yield_many's and pingpong's bytes per operation on `evented`/`ring` are the one allocation of the seat tables at `open`, spread over the operations: a seat grew from 72 to 80 bytes on `evented` (88 on `ring`) since it keeps the request's kind, so the reservation grew with it. Peak RSS is unchanged in every row (1,436 to 1,588 KB on one thread).
- A stop that awaits a request whose operation the code does not show holds the mail of every kind (576 bytes on x86-64): only generic code reaches it.
- Further, with a layout rule (lang.md 2.10, 2.4, with the user): the mail inside the stop's own variant, overlapping the other stops' locals, would take a yield-only task to about 48 bytes; tags sized by their count and nested sums sharing a tag (lang.md 5) would take a yield's reply from 32 bytes to 8.

### The mail in its stop's constructor of the state (item 5 (b))

A stop that awaits a request holds its mail in its own constructor of the
state, where no token is live across the `await` and the function has no
erased parameter; elsewhere the mail stays in the slots. The frame keeps its
tag apart at the smallest width (`#[tagged]`), and sums have narrow tags
(`feat/sum-niches`, merged here). Base: `bf74acd0f` with its own compiler;
after: `08fa9ab29`. One run each.

Task cells, from the size cases (bytes):

| task | before (b) | (b), word tags | (b), narrow tags |
|---|--:|--:|--:|
| only yields | 88 | 88 | 72 |
| yields, then reads 64 bytes (erased parameter: mails in the slots) | 160 | 160 | 144 |

The benchmarks, instructions per operation, base → after:

| program | inline | evented | ring | workers |
|---|--:|--:|--:|--:|
| many | 234 → 237 | 707 → 709 | 868 → 868 | 2,677 → 2,685 |
| skynet | 275 → 275 | 754 → 759 | 931 → 935 | 3,506 → 3,479 |
| yield_many | 50 → 50 | 202 → 198 | 271 → 266 | 50 → 50 |
| pingpong | 642 → 650 | 1,958 → 1,965 | 2,325 → 2,330 | 3,082 → 3,153 |
| timers | 379 → 381 | 2,247 → 2,051 | 2,599 → 2,357 | 2,893 → 2,907 |

- Bytes and allocations per operation are the same in every row on one
  thread: skynet's leaves await nothing, so they hold no mail, and the
  yielding tasks of yield_many live in group seats made once. Peak RSS
  moves by one page or less, but timers on `evented` (1,388 → 1,560 KB).
- timers is 9% cheaper on `evented` and `ring`; the narrow tags are in the
  same build, so the share of each is not measured. The rest is within 1%,
  but pingpong on `workers` (+2%, a run on threads).
- The base benchmarks link today's `bell.c`, which changed since `bf74acd0f`.

### Tasks parked on a read (`parked`)

`bench/async/parked_evented.lus` and `parked_ring.lus` with
`parked_client.c`: the server accepts every connection into a seat of one
group, and the task of each reads once into a 32-byte buffer of its own;
the client opens every connection before it sends a byte, so every task
waits on its read at once. 4,000 connections on `evented` (its watch table
then held 4,096 descriptors, defects.md 77) and on `ring`, 10,000 on `ring`.
Base: `bf74acd0f` with its own compiler and std; after: `37625f1cf`
merged with the fix of the sum layout. One run each.

| run | peak RSS KB, base → after | heap bytes, base → after |
|---|--:|--:|
| `evented`, 4,000 | 2,288 → 2,288 | 84,533,856 → 84,533,808 |
| `ring`, 4,000 | 2,196 → 2,324 | 92,856,168 → 92,856,120 |
| `ring`, 10,000 | 3,732 → 3,732 | 93,721,696 → 93,721,648 |

- Each task costs 144.3 bytes of heap, base and after: (93,721,648 −
  92,856,120) / 6,000, its seat in the group and its buffer. The rest of
  the heap is the loop's tables, made for 1,048,576 tasks at `open` and
  never touched, so peak RSS stays near 2 MB.
- The 48 bytes less are the root task's frame. A task of `parked` is
  unchanged: it keeps the `Alloc` of its buffer across the read, a token
  live at the stop, so its mail stays in the slots; and with one stop a
  mail in the slots or in the stop is the same bytes. The mail in the stop
  saves where stops of two kinds overlap, and only where no token is live
  across them.
- The `ring` row at 4,000 moved by 128 KB in one run; the others match to
  the page.

With no table of descriptors on `evented` (defects.md 77), one run of
10,000 connections on Linux: peak RSS 3,568 KB, heap 85,333,800 bytes in
10,009 allocations, every read with its bytes. The heap is the 4,000 run's
less the 65,536 bytes of the watch table, and 144.25 bytes for each task
more, as before. System calls under `strace`: 9,938 `epoll_ctl`, 4,968 of
them the modification that fails on a new descriptor before its add, and
80 `epoll_pwait2`.

## Producer-consumer and two long-lived tasks over a channel (Linux)

Measured with `run.sh prodcons pingpong`, RUNS=3, on the cloud machine
(x86_64 Linux, 4 cores), at `feat/channel` after the parking of `.Notify` on
`evented` and `ring`. Instructions are valgrind's (callgrind, user space,
every thread added: it runs the threads one at a time, so a thread that
waits counts what it spun under its schedule). System calls are from one run
under `strace -c -f`, the start of the process included (35 to 63 for a
program that makes none of its own). Wall time is not evidence and is left
out.

Sizes: `Channel(u64, n)` is 72 bytes and `n` cells of 8: the lock word, two
bells of 16, then the head, the length and the capacity, three bytes of
flags padded to 8. A slot is the size of a message, 8 for a `u64`. No message
allocates.

prodcons: a million `u64` from a producer task to a consumer, over 64
cells (`inline`: over a million, since it runs the producer to its end
inside its spawn).

| variant | ins/msg | peak KB | allocs/msg | syscalls |
|---|---|---|---|---|
| lus_inline | 51 | 8996 | 0 | 37 |
| lus_evented | 98 | 1520 | 0 | 40 |
| lus_workers | 59 | 1756 | 0 | 1,025,588 |
| c_machine | 17 | 1364 | 0 | 35 |
| c_evented | 17 | 1364 | 0 | 40 |
| c_uring | 17 | 1384 | 0 | 50 |
| c_pool | 24 | 1748 | 0 | 148,864 |
| rs_futures | 456 | 2232 | 1.02 | 63 |
| rs_tokio_ct | 465 | 2592 | 0 | 15,707 |
| rs_tokio_mt | 487 | 2992 | 0 | 892,299 |
| rs_tokio_uring | 469 | 2764 | 0 | 15,715 |

pingpong_long: two tasks, each spawned once, pass a number back and forth
100,000 times, over two channels of one cell (Luminus), a `Notify` each
(Rust), a permit flag with one parked waiter (C).

| variant | ins/round | peak KB | allocs/round | syscalls |
|---|---|---|---|---|
| lus_long_evented | 5070 | 1520 | 0 | 40 |
| lus_long_ring | 5546 | 1596 | 0 | 41 |
| lus_long_workers | 997 | 1756 | 0 | 203,160 |
| c_long_machine | 115 | 1364 | 0 | 35 |
| c_long_evented | 125 | 1364 | 0 | 40 |
| c_long_uring | 125 | 1384 | 0 | 50 |
| c_long_pool | 501 | 1748 | 0 | 895,611 |
| rs_long_futures | 2322 | 2228 | 4.00 | 63 |
| rs_long_tokio_ct | 1562 | 2756 | 0 | 3,361 |
| rs_long_tokio_mt | 1500 | 3124 | 0 | 7,515 |
| rs_long_tokio_uring | 1563 | 2800 | 0 | 3,369 |

The per-round `pingpong` (a new bell and a spawned partner each round) is
in the same run: lus_inline 961, lus_evented 2578, lus_ring 2902, lus_workers
3404 ins/round, against c_machine 494 and rs_tokio_ct 3796.

Findings:

- On one thread a channel makes no system call: a ring from a task of the
  same loop is found at the next pass. prodcons costs 51 to 98 instructions
  a message, 3 to 6 times C's state machine and a fifth of tokio's: a
  `try_lock`, the ring's index arithmetic and an `unlock` per message, and
  on `evented` the step of the task at each park.
- pingpong_long costs 5070 instructions a round on `evented` against tokio's
  1562: each round parks each side once, and every pass of the loop takes
  each parked task's sleeper out and puts it back to look at its bell (the
  `Sleeper` record is moved whole), then steps the task through the mailbox.
  A bell's look that reads the parked request in place, and a park that
  keeps the bell's address beside the mark, would remove most of it.
- On `workers` the consumer wakes once a message (1,025,588 system calls
  for a million): it empties the ring, says it waits, and the producer's
  next send rings it. A receive that spins a little before it waits, or a
  ring only after a batch, is the fix; tokio's multi-thread runtime shows the
  same count.
- `inline`'s peak is the ring of a million cells, 8 MB.


## After the drivers were made cheaper (branch `perf/evented-in-place`)

Linux x86-64, the same machine and the same measures as "Results, Linux x86-64" above (`linux.sh` with glibc on its vector loops; callgrind, user space only, minus the empty program; peak RSS of GNU time; `count_alloc.so`; `strace -f -c`). The "before" columns are the library at `c13d8b36`, measured here, and agree with the tables above to the instruction. The programs are those of `bench/async` at `c13d8b36`: pingpong and skynet still run one `block_on` a round and a node.

### What changed

| | before | after |
|---|--:|--:|
| `Header` (`link`, `run`, `waiter`) | 40 B, 5 words | 24 B, 3 words |
| `TaskCell(one)` (a task of many, yield_many) | 112 B | 96 B |
| `GroupCell(one, 64)` | 7,200 B | 6,176 B |
| seat of `evented` / `ring` (a task to step) | 112 B | 32 B |
| what a task whose request waits keeps beside its seat (`Sleeper`) | in the seat | 112 B, touched only by a request that waits |
| the loop's state passed to each of its functions | 18 words by value, in and out | 1 word, the address of a 112-byte cell |
| `block_on` set-up on `evented` | 64 KB watch table and 4 tables of 2 KB zeroed, 256 seats written and read | counts reset; tables made once by `open`; seats never wiped |
| mailbox `Letter`, `Request`, `Step`, `Bound`, `Op` | 48, 56, 64, 16, 40 B | unchanged |

- `evented`, `ring`: the tables live on the heap from `open` to `close`; the seats are written in order on the stack, and their type says the cells below the count used are seats and the rest empty, so a run empties only what it used. The loop's counts are in one cell whose address its functions take, with the tokens of its arrays beside it. A seat is the three words that step a task; a parked request sits at the same index of a second array. A yield is answered where the step is taken in and the task goes to the back of the ring. The loop visits its ring a pass at a time and asks the poller (or `io_uring_enter`) at the end of a pass only where nothing is queued and the root cannot run, or, without waiting, where a request waits on it or on a deadline and 61 tasks ran since the last look (`ring`: where an entry is to be sent or the kernel holds a request).
- `evented`: a registration is modified first and added only where the poller does not hold it; `poller.lus` waits with `epoll_pwait2`, to the nanosecond (an `ENOSYS` kernel falls back to `epoll_wait`).
- `workers`: a group's wait sleeps on the futex of the group's `waiter` word, which the next member to end wakes, instead of a tick of 1 ms.
- The task cell: `flags` is gone (nothing read it at run time) and `start` is folded into `link`.

### Results

Instructions per operation, before → after. Peak RSS, allocations and bytes per operation are within 10% of before for every row (peak 1.3 to 1.6 MB on one thread, 1.6 to 2.1 MB on `workers`; skynet and pingpong allocate 16 and 32 bytes fewer per operation, the smaller `TaskCell`).

| program | `evented` | `ring` | `workers` | `inline` | C over epoll | tokio ct |
|---|--:|--:|--:|--:|--:|--:|
| many (a task) | 3,025 → 993 | 3,244 → 1,142 | 2,898 → 2,915 | 384 → 404 | 243 | 1,933 |
| skynet (a node or leaf) | 1,928 → 692 | 1,665 → 791 | 2,862 → 2,772 | 237 → 221 | 172 | 1,520 |
| yield_many (a yield) | 1,553 → 275 | 1,725 → 328 | 83 → 83 | 83 → 83 | 22 | 513 |
| pingpong (a round) | 9,190 → 2,275 | 5,911 → 2,697 | 3,326 → 3,329 | 892 → 892 | 512 | 3,796 |
| timers (a timer) | 3,705 → 2,652 | 3,757 → 3,263 | 3,016 → 3,027 | 466 → 478 | 477 | 2,252 |

System calls per operation, before → after: many and yield_many on `evented` 0.016 → 0 (15,625 and 10,000 `epoll_wait` with a timeout of 0 → none); every other `evented` and `ring` row of many, skynet, yield_many and pingpong is 0 → 0. timers on `evented`: 0.028 → 0.097 calls a timer, since a wait now ends at its deadline to the nanosecond and fires fewer timers late, as `ring` (0.116 → 0.135) and C with a timerfd (0.151) do. skynet on `workers`: 2,031 `clock_nanosleep` of a millisecond → none, and 234 → 313 `futex` calls; its instructions do not change, since the time went to sleeping.

Echo, 50 connections (ins/req and calls/req from the slow counted run, as above):

| server | ins/req | calls/req |
|---|--:|--:|
| lus_evented | 3,762 → 2,441 | 6.93 → 5.98 |
| lus_ring | 4,924 → 4,132 | 1.96 → 1.97 |
| lus_workers | 919 → 839 | 3.90 → 3.95 |
| c_evented, c_uring | 178, 316 | 4.00, 1.98 |
| tokio ct, tokio-uring | 2,460, 8,369 | 4.02, 5.86 |

On `evented` a request is now one `epoll_ctl` (two before, one of them failing), two `read`s (the second `EAGAIN`), a `write` and about two waits.

### Where the rest goes

A yield on `evented` is 275 instructions against 22 in C. A profile: the `Request` and the `Stepped` the task's step returns, by value, through `step_task`, `settle` and `begin` (a `Request` is 56 bytes and a `Step` 64, the largest kind of request whatever the task asks); the root's loop, whose state holds the root's parked request; and the task's own step, which makes the invariants of its mailbox. What is left needs the request written where the driver reads it, and the reply where the task reads it, which changes the `Machine` contract and its lowering in the compiler; and a mailbox sized by the requests a machine can make, which needs either the reply in the frame's state at the stop that awaits it, or a layout rule for a family over an erased index limited to values known where the program is built.

## The channel after the spin, `ring`'s doorbell and the cheaper loops (Linux)

`run.sh prodcons pingpong`, RUNS=3, the same machine as the channel tables
above, at `feat/channel` `a6057ac2`: the channel side spins 32 tries before
it sleeps, `ring` keeps an eventfd read in its ring, and the loops of
`perf/evented-in-place` (`61d4b994`) are merged. Instructions are
callgrind's, user space; system calls from one run under `strace -c -f`.

| variant | ins/op before | ins/op after | peak KB | allocs/op | syscalls before | syscalls after |
|---|--:|--:|--:|--:|--:|--:|
| prodcons lus_inline | 51 | 51 | 8996 | 0 | 37 | 37 |
| prodcons lus_evented | 98 | 67 | 1524 | 0 | 40 | 40 |
| prodcons lus_workers | 59 | 253 | 1628 | 0 | 1,025,588 | 46,696 |
| pingpong_long lus_long_evented | 5070 | 1552 | 1520 | 0 | 40 | 40 |
| pingpong_long lus_long_ring | 5546 | 1691 | 1584 | 0 | 41 | 45 |
| pingpong_long lus_long_workers | 997 | 17,272 | 1628 | 0 | 203,160 | 17,061 |
| pingpong_long rs_long_tokio_ct | 1562 | 1562 | 2736 | 0 | 3,361 | 3,361 |

Sizes: `Channel(u64, n)` is 72 bytes and `n` cells of 8, as before. A
message that is a heap cell with its `Access` and `Alloc` is 8 bytes, the
address: the tokens have none. No message allocates.

- `workers`: a message cost a futex wait and a wake, one system call each
  way. With the spin, prodcons makes 0.047 calls a message, 22 times fewer,
  and pingpong_long 0.17 a round, against 2.03. Its instruction counts rose,
  and are not the machine's: valgrind runs one thread at a time, so a side
  that spins spins its 32 tries while the other is not scheduled, which on
  four cores runs at once. The per-message numbers on `workers` to read are
  the system calls.
- `evented` and `ring` on one thread: a spin is a yield, so the other side
  runs between two tries and a side rarely parks. With the cheaper loops of
  `perf/evented-in-place`, pingpong_long costs 1552 and 1691 instructions a
  round, tokio's current-thread runtime 1562. prodcons on `evented` costs 67
  a message, 4 times C's state machine and a seventh of tokio's.
- `ring`, a ring from another thread: a thread that sends five numbers 10 ms
  apart to a task asleep on the loop (`a_thread_wakes_a_task_asleep_on_ring`)
  makes 6 calls of `io_uring_enter`, one per wake and one at the end, where
  the tick of 1 ms made 44 that timed out; and each wake comes at the ring.
  The 4 calls pingpong_long on `ring` gained are the doorbell's: `eventfd2`
  and `close` at `open` and `close`, and one `write` and one
  `io_uring_enter` at the end of the run.

## Groups of any size, and every task alive (Linux)

Branch `feat/wide-groups`, on the cloud machine (x86_64 Linux, 4 cores). A
group's masks are ⌈n/64⌉ words in its cell, the size `n` the program's.
Instructions are callgrind's, user space, glibc on its vector loops, minus
the empty program, once each (deterministic). Peak is the median of three
runs of GNU time's maximum resident set. Allocations from
`count_alloc.so`. An op is a task of `many` (1,000,000) or a node or leaf of
`skynet` (1,100,000). C over uring is not measured: liburing is not on the
machine. Rust is the release build of `bench/async/rust`.

Every task alive:

| variant | ins/op | peak KB | allocs/op | bytes/op |
|---|--:|--:|--:|--:|
| many_all lus_all_evented | 1,229 | 267,196 | 0 | 280.9 |
| many_all lus_all_ring | 1,351 | 275,112 | 0 | 289.2 |
| many_all c_all_machine | 429 | 48,340 | 1.000 | 32.0 |
| many_all c_all_evented | 433 | 48,340 | 1.000 | 32.0 |
| many_all rs_all_futures | 2,376 | 322,336 | 4.000 | 322.3 |
| many_all rs_all_tokio_ct | 2,603 | 393,564 | 1.000 | 280.8 |
| skynet lus_full_evented, two levels | 1,148 | 146,624 | 0.091 | 438.2 |
| skynet lus_full_ring, two levels | 1,308 | 148,268 | 0.091 | 453.4 |
| skynet lus_full_evented, depth 6 | 793 | 71,932 | 0.100 | 222.3 |
| skynet lus_full_ring, depth 6 | 987 | 72,836 | 0.100 | 237.3 |
| skynet c_full_machine | 418 | 70,868 | 1.010 | 56.6 |
| skynet c_full_evented | 422 | 70,868 | 1.010 | 56.6 |
| skynet rs_full_futures | 2,347 | 615,712 | 4.040 | 554.9 |
| skynet rs_full_tokio_ct | 2,539 | 427,456 | 1.010 | 273.9 |

- `many_all`: a million tasks in one group of a million seats. A task costs
  about what it costs with 64 alive (1,090 on `evented`): a look and a
  place each read the word they reach first, and `low` and the rotating
  start keep them there. The rows are with the marks (1,201 and 1,323
  without).
- The two-level rows are skynet's own tree with every task alive: the root
  places all 100,000 nodes in one group before it joins any, each node its
  ten leaves, 1,100,001 tasks. C's and Rust's are a tree of fan-out 10 and
  depth 6 (1,111,111 tasks). `skynet_full` is now that tree too (the
  depth-6 rows, branch `perf/group-wake`): it checks since the formation
  walk reads a type once for the binders it names. Before the wake by key
  98.8% of its instructions were `ends_wake`: at each end the loop visited
  every seat it ever used and woke each task waiting on a group, 111,111
  of them among 1.1 million seats, which no callgrind run finished. Now a
  wait lends the driver the group's `waiter`, the driver writes its key
  there, and the member that ends hands it back: an end wakes one task.
- Bytes per op count the seat tables of the loop (2^20 seats, 2^21 for
  `skynet_full`) and the group's cell spread over the operations; both are
  one allocation, mapped as the seats are used.

Peak memory against the tasks alive, a million tasks spawned and joined
in a group of `n` seats, at most `n` alive (`many` on `evented`):

| alive at once | peak KB | per live task over 64 alive |
|--:|--:|--:|
| 64 | 1,524 | |
| 1,000 | 1,780 | 274 B |
| 10,000 | 4,028 | 252 B |
| 100,000 | 27,964 | 264 B |
| 1,000,000 | 267,196 | 266 B |

The pages follow the live count, not the seats reserved: the loop
reserves 2^20 seats in every row. A live task is about 265 bytes, a seat of
the loop's tables (176) and the rest its seat in the group, against
47 for C (one `malloc` a task) and 280 to 390 for tokio.

The cost at 64 seats or fewer (one word): before groups of any size (the
library at `perf/evented-in-place`), the first version of them, and now
(with the marks below):

| program | before | first | now |
|---|--:|--:|--:|
| many, evented | 1,084 | 1,188 | 1,090 |
| many, ring | 1,233 | 1,313 | 1,214 |
| skynet, evented | 1,094 | 1,214 | 1,090 |
| skynet, ring | 1,269 | 1,389 | 1,260 |

Peak and allocations are unchanged. The first version cost `next` its
inlining: LLVM's threshold is 225 and `next` cost 245. It is inlined
again, at 185: the look of the first word is one `&` with the bits at and
above the start or below it, one `ctz` and one seat, and what serves more
than one word (`low`, `held`, the marks) is behind a test of the number of
words, a constant of the cell's type, which folds. `join_next`'s look
(`ended_mask`) names no seat and is inlined too.

### One ended member among a million sleeping ones

`sparse` (scratchpad program, not in `bench/async`): a group of a million
seats; 999,999 members sleep until stopped; then 10,000 times the root
places a member that yields once and ends, and waits for it alone with
`join_next` and `next`. Per answer, the run with 10,000 rounds less the
run with none, callgrind, on `evented`:

| | ins/answer | of which the group's looks |
|---|--:|--:|
| 64 seats, 63 sleepers | 2,318 → 2,322 | |
| a million seats, scan of the words | 400,029 | 343,068 |
| a million seats, marks | 57,128 | about 300 |

Each look without marks read every word of `ended` and of `live`, 15,625
each, twice before each sleep. With marks it reads the start's word and a
word or two a level, three levels at a million seats. The other 56,961
instructions an answer are `evented`'s, the same with or without marks:
the member's yield goes through the heap of a million sleeping deadlines
(`swap_sleeper` 24,800, `wake_stopped` 11,600, `take_sleeper` 8,800,
`give_up` 5,900, `settle` 3,904). That was the table of sleepers of
`perf/evented-in-place` at `0651c63b`. On `3993d2aa`, where a parked
request stays in its mail and the table is gone, the same program costs
7,887 an answer, and 7,600 of them are not the answer's: the run with
rounds stops a million parked sleepers at its end (999,999 calls of
`give_up` from `wake_stopped`), where the run with none stops them before
they park. A yield among a million sleepers costs about 300.

Prior art: Linux's `sbitmap` scans its words from a per-CPU hint and has
no level above them (it serves a queue's tags, a few thousand bits); Xen's
2-level event channels put a selector word over the pending bits; Go's
page allocator keeps a radix tree of summaries over every page. The marks
are Go's and Xen's answer for a search among millions.

With every task alive (dense), the marks cost little: `many_all` is 1,229
on `evented` (1,201 without marks) and 1,351 on `ring` (1,323): a member
sets a mark only where its word was zero, once each 64 ends here, and
`next` at a million seats is a call of its own (cost 470).

## Compiler performance: checking programs with large groups

For the round that makes the compiler faster. Wall time of `lus check`
on the cloud machine (4 vCPUs), `checked` profile, one run each.

- The time does not depend on the size of a group. `many_all` checks in
  43 to 46 s at 64 seats and at a million; `std/driver.lus` alone in 7 s.
  The 7 s against 44 s first read as a cost of `n` were the library
  against a whole program. The unfoldings counted at 64 and at a million
  were the same, 9,536,020, and the library before groups of any size
  checked the same program in 41 s. `group_words(n)` and `end_words(n)`
  are computed on closed numbers in binary, so a `replicate` or a
  `mark_levels` at a million costs what it costs at 64.
- What takes the time is the program, not the group: each machine's
  `place`, `placed`, `next` and `release` are checked at its own `F`, and
  most of the 44 s is the elaborator and the core checker over the
  member's tokens. The depth-6 `skynet_full` (six machines, five levels
  of groups) checks in about 78 s, of which the kernel is 11 s.
- The `2^64 - 1` trap. A closed `18446744073709551615` given where a `u64`
  is a type's argument (the `narrow` of a look, written as a literal, and
  so `nat(narrow)` in `pick_is: Eq(nat(pick), bitwise(.And, 64, ...))`)
  made a build run for more than 20 minutes, in conversion, unfolding
  `repeat_of` and `bitwise` on that number; it was stopped, not finished.
  `pow2` at a closed width and the arithmetic are computed in binary; the
  bit functions of the prelude are not, as far as this was seen. A `const
  sub_wrap(a = 0, b = 1)`, which the checker computes, is the same number.
  The library builds every such word at run time from a word it read
  (`or(above, below)`, `or(word, not(word))`). To look at in the compiler
  round: how many steps `bitwise` and `half` take on a closed number, and
  whether they can be computed in binary as `add` and `div` are.
- A type met again at the fields of each level of a recursive family
  (`L0`..`L5`, ten constructors each) hit `MAX_FORMERS_READ` in the
  formation walk (LUS9002) before the fix that reads it once for the
  binders it names (`compiler/tests/holes/ok/a_type_named_again_at_the_fields_of_each_level`).
