# Luminus async library vs embassy, async-executor/async-task, minimal Rust executors

Read-only study for `audit.md`. Nothing in the repository was changed. Sources, in my scratch dir:
embassy `embassy-executor-v0.10.0` (commit 84444a1; crates.io 0.10.0, 2026-03-20; time-driver 0.2.2, embassy-time 0.5.1),
async-executor tag `v1.14.0` (543403e), async-task tag `v4.7.1` (3065c37), pollster `1.0.1` (abe4438, HEAD),
futures-lite `2.6.1` (3dc587f), futures-rs HEAD 706e29b (futures-executor `0.4.0-alpha.0` in the tree; 0.3.34 released),
Rust Async Book HEAD 840327a (`examples/02_04_executor`). Luminus: branch `research/concurrency`, HEAD 791ef0b8.

**How I counted.** No `tokei`/`cloc`/`rustc` on this machine, so a 30-line script (`scripts/count.py`, kept in my tmp dir)
counted `src/` only, cut at a top-level `#[cfg(test)]`, no `tests/`, `benches/`, `examples/`.
Columns: *lines* (all), *non-blank* (comments kept), *code* (no blank, no `//`/`///`/`//!`/`/* */`).
*unsafe* = occurrences of the word `unsafe` outside comments (`unsafe fn`, `unsafe impl`, blocks).
Luminus has no `unsafe` keyword: its trust boundary is `extern`.
Byte sizes are computed by hand from the field lists (no compiler here), except the Luminus ones, read from `.rir` layouts.

**Caveat on every comparison.** A Rust executor does not contain the state-machine transform (rustc does it) nor
`Future`/`Waker`/`Pin` (core does it), and none of that is counted. `driver.lus` does contain the *types* of what the checker
generates (`Machine`, `StepOf`, `TaskCell`, `Slot`, `Future`), and it carries proofs. So Luminus's line count is not
"executor only"; the table below separates what I can.

---

## 1. Comparison table

| | lines | non-blank | code | unsafe | notes |
|---|---:|---:|---:|---:|---|
| **Luminus** `std/driver.lus` | 1228 | 1170 | 980 | 0 | 190 comment lines, 58 blank |
| `std/inline.lus` | 299 | 276 | 241 | 0 | driver `inline` |
| `std/workers.lus` | 316 | 296 | 258 | 0 | driver `threads` |
| **Luminus total (3 files)** | **1843** | 1742 | **1479** | 0 | + 43 lines of C (futex bell), 2 `extern` (driver.lus:56,58) |
| of which runtime bodies (my estimate) | ~300 | | | | by hand from line ranges; the rest is types, signatures, ghost state |
| **embassy-executor** all `src/` minus `fmt.rs` | 2988 | 2618 | 1714 | 103 | incl. 7 platform flavours, trace |
| – one configuration's core (`spawner`, `raw/{mod,run_queue,state_atomics,waker,util}`, `lib`, `metadata`) | 1646 | 1440 | 968 | 58 | |
| – `raw/` only (header, storage, pool, executor, queue, state, waker) | 1011 | 879 | 539 | 49 | the part that is "the executor" |
| – `platform/*` (avr, cortex_ar, cortex_m, riscv32, spin, std, wasm) | 719 | 629 | 399 | 27 | pender, thread/interrupt flavours |
| embassy-executor-macros | 839 | 747 | 548 | 7 | `#[task]`, `#[main]` |
| embassy-time-driver (trait `Driver`) | 178 | 165 | 39 | 5 | 2 methods |
| embassy-executor-timer-queue + time-queue-utils | 449 | 393 | 265 | 14 | integrated + generic queue |
| embassy-time (no `fmt`, no `driver_*`) | 982 | 835 | 641 | 3 | `Timer`, `Duration`, `Instant`, `Ticker` |
| **async-task** `src/` | 2757 | 2476 | 1267 | 48 | most of `runnable.rs` (945) is docs: 299 code |
| **async-executor** `src/` | 1732 | 1563 | 785 | 21 | `lib.rs` 607 code + `static_executors.rs` 178 |
| **async-executor + async-task** | **4489** | 4039 | **2052** | 69 | plus deps `concurrent-queue`, `slab`, `fastrand`, `futures-lite` |
| Async Book executor (Executor, Spawner, Task, ArcWake, run) | 108 | 98 | 62 | 0 | needs `futures` crate; no result, no join |
| + its `TimerFuture` (02_03_timer) | 91 | 83 | 51 | 0 | needed to wait on anything |
| **pollster** 1.0.1 `src/lib.rs` | 86 | 75 | 50 | 0 | `block_on` + `FutureExt` |
| **futures_lite::future::block_on** | 50 | | ~35 | 0 | body in `future.rs:53-102`; dep `parking` |
| **futures-executor** `src/` (0.4.0-alpha tree) | 1044 | 936 | 578 | 9 | `block_on` = 3 lines over `run_executor` (22) + `ThreadNotify` (30) |
| futures-task `src/` | 816 | 695 | 501 | 64 | `Waker`/`ArcWake`/`FutureObj`/`Spawn` |

| per task | bytes beyond the future/frame itself | notes |
|---|---|---|
| Luminus | `Bell` = 16 (`count`, `waiter`) in the `TaskCell`; result slot `T`; slots of awaited children `C` (0 if none) | `.rir`: `layout TaskCell = struct { Frame, i64, Bell }`, `Bell = struct { i64, i64 }` |
| Luminus handle `Task` | `inline`: 0 (all fields erased); `threads`: tagged `Started(ptr)` \| `Unstarted(Job={ptr, Request, code})` \| `Ended` | `Listen` is a token, no bytes |
| embassy `TaskHeader` (no timers) | 32-bit target: 16; 64-bit: 32 | `state` (u8, or u32 on 32-bit atomics), `run_queue_item` (1 ptr), `executor` (1 ptr), `poll_fn` (1 ptr), `metadata` (0 unless features) |
| embassy `TaskHeader` (with `embassy-time`) | 32-bit: 40; 64-bit: 80 | `timer_queue_item` = `[usize; 6]`, `repr(align(8))`; the queue-utils crate forces `timer-item-size-6-words` (`embassy-time-queue-utils/Cargo.toml:25`); default is 0 words (`timer-queue/src/lib.rs:65-73`) |
| async-task `Header` | 32 (no `std`) / 40 (`std`, `propagate_panic: bool`) on 64-bit | `state` usize 8 + `awaiter: Option<Waker>` 16 + `vtable: &'static` 8 (+ `metadata: M`, `()` by default); one heap block: `Header \| S (schedule closure) \| union{F, Result<T,Panic>}` (`raw.rs`, `eval_task_layout`) |
| async-executor extra | `Arc<State>` in schedule closure (8) + `AsyncCallOnDrop` cleanup (Arc + index, 16) + one `Slab<Waker>` entry in `State.active` (≥16 + tag) | `lib.rs:246-262`, `668-683` |
| Async Book / minimal | `Arc<Task>` (counts 16) + `Mutex<Option<BoxFuture>>` (fat pointer 16, plus the boxed future) + a `SyncSender` clone (8): approx., not measured | heap per task |

---

## 2. embassy-executor

**What it is.** A static, no-heap, single-owner executor for microcontrollers. A task is a `static` `TaskStorage<F>`
(`raw/mod.rs:221`, `repr(C)`: `TaskHeader` then `UninitCell<F>`). `#[task]` makes one (or `pool_size = N`, a `TaskPool<F, N>`
array, `raw/mod.rs:383`) and a function returning `Result<SpawnToken, SpawnError>`. `Spawner::spawn(token)` (`spawner.rs:162`)
enqueues it. The run queue is a lock-free intrusive stack (`cordyceps::TransferStack`, `run_queue.rs`) linked through
`TaskHeader.run_queue_item`; `Executor::poll` takes all and polls each. The waker is a pointer to the header plus one static
`RawWakerVTable` of four entries (`raw/waker.rs:1-49`, `VTABLE = {clone, wake, wake, drop}`; `drop` is a no-op and
`task_from_waker` recovers the header by comparing the vtable pointer). `wake` = `State::run_enqueue` (a `fetch_or` of one
bit) + `Pender::pend` (`sev`, an NVIC pend, `Thread::unpark`...). Task state is one word with two bits (`SPAWNED`,
`RUN_QUEUED`, `state_atomics.rs`); three implementations of it (atomics, ARM-specific atomics, critical-section).
Timers are not in the executor: `embassy-time-driver::Driver { now(); schedule_wake(at, &Waker) }` is registered with a macro;
the integrated queue stores one `TimerQueueItem` per task header (so `Timer` finds its task from `cx.waker()`).

**Public surface to spawn and run.** `#[embassy_executor::task]`, `#[embassy_executor::main]`, `Spawner` (`spawn`, `make_send`,
`for_current_executor`), `SendSpawner`, `SpawnToken`, `SpawnError` (`Busy`), `Executor` (per platform: `new`, `run`,
`run_until` on std; `InterruptExecutor`: `start`, `on_interrupt`, `spawner`, on Cortex-M); raw level: `TaskStorage`,
`TaskPool`, `AvailableTask`, `TaskRef`, `Executor::new(ctx)`, `poll`, `wake_task`, trait `Pender`; `Metadata`/`MetadataRef`
(name, priority, deadline), `TaskId`, `ExecutorId`. Time: `Timer::after*`, `Duration`, `Instant`, `with_timeout`, `Ticker`.
**Spawn one task and wait for its result:** the executor cannot. A task's output must be `()` or `!`
(`_export::TaskReturnValue`, `lib.rs:276-282`); a result goes through an `embassy-sync` `Signal`/`Channel`
(`Signal::signal`, `wait`: 144 lines). Program:

```rust
#[embassy_executor::task] async fn job(s: &'static Signal<..>) { s.signal(1 + 2) }
#[embassy_executor::main] async fn main(sp: Spawner) { sp.spawn(job(&SIG).unwrap()); let v = SIG.wait().await; }
```

**Features.** wakers yes (static vtable); cancellation **no** (a task ends by itself; `SpawnToken` dropped unspawned is a
run-time `panic!`, `spawner.rs:51-56`); detach: every task is detached; panics: `panic_handler`, no unwinding; priorities:
features `scheduler-priority`, `scheduler-deadline` (sorted queue); `!Send` `Spawner` vs `SendSpawner` (a `Send` bound on the
args, not the future: see the comment in `raw/mod.rs`, `__initialize_async_fn`); work stealing no; timers yes (separate crates, ~1600 lines with `embassy-time`);
wake-from-interrupt yes (the point of the design); multi-core: one `Executor` per core, `SendSpawner` across; JoinHandle no.
**Flavours** are Cargo features: `platform-{cortex-m,cortex-ar,riscv32,std,wasm,avr,spin}`, `executor-{thread,interrupt}`,
`turbowakers`, `trace`, `portable-atomic`, `metadata-name`. The `cfg` explosion is why 7 platform files and 3 state files exist.
**unsafe:** 103 occurrences; `raw/mod.rs` alone has 30. The contract is "the task storage is `'static` and not moved".

---

## 3. async-executor + async-task

**async-task** (`Runnable` + `Task`). One `Header` per task and a `TaskVTable` of 7 function pointers + a layout record
(`schedule`, `drop_future`, `get_output`, `drop_ref`, `destroy`, `run`, `clone_waker`; `raw.rs:28-49`), one static per
`(F, T, S, M)` instance. The 64-bit `state` word has nine fields (`SCHEDULED RUNNING COMPLETED CLOSED TASK AWAITER REGISTERING
NOTIFYING` + a reference count from bit 8, `state.rs`) which encode: queued, running, done, cancelled, handle alive,
awaiter registered, awaiter being woken, and the count of `Runnable`s + wakers. The `awaiter` slot holds the `Waker` of whoever
awaits the `Task`. `spawn(future, schedule) -> (Runnable, Task<T>)`; `Runnable::run()` polls once, `schedule()` re-queues,
`waker()`. The scheduling policy is the caller's closure (`Schedule` trait, `WithInfo`). The panic is caught and kept in
the output slot (`Result<T, Panic>`), `Builder::propagate_panic`. `Builder::metadata`, `spawn_local` (`!Send` with a thread check),
`spawn_unchecked` (non-`'static`).
**Public surface (`async-task`):** `spawn`, `spawn_local`, `spawn_unchecked`, `Builder`, `Runnable` (`run`, `schedule`, `waker`,
`into_raw`, `from_raw`, `metadata`), `Task<T,M>` (it is a `Future`; `detach`, `cancel` (async), `fallible`, `is_finished`,
`metadata`), `FallibleTask`, `Schedule`, `ScheduleInfo`. unsafe: 48.

**async-executor** adds the scheduler. `Executor<'a>` is `State` behind an `Arc` made lazily: one global
`ConcurrentQueue<Runnable>`, `local_queues: RwLock<Vec<Arc<ConcurrentQueue>>>` (one per `Runner`, i.e. per thread inside `run`),
`notified: AtomicBool`, `sleepers: Mutex<Sleepers>` (wakers of idle threads), `active: Mutex<Slab<Waker>>` (every live task,
so `Drop` can wake and drop all) (`lib.rs:668-683`). `Runner::runnable` steals half of the global queue, then from the other
local queues at a random start (`fastrand`), `steal()` at `lib.rs:1071`. `Ticker` parks a thread in `sleepers` when nothing is
found. `LocalExecutor` is the same wrapped in `PhantomData<Rc<()>>` with `spawn` that needs no `Send`.
`StaticExecutor`/`StaticLocalExecutor` (`static_executors.rs`, 484 lines): no `Arc`, `leak()` for `'static`.
**Public surface:** `Executor` (`new`, `spawn`, `spawn_many`, `run`, `tick`, `try_tick`, `is_empty`), `LocalExecutor` (same),
`StaticExecutor`, `StaticLocalExecutor` (`leak`, `spawn_scoped`), `Task`, `FallibleTask`.
**Spawn one task and wait for its result:**

```rust
let ex = Executor::new();
let t = ex.spawn(async { 1 + 2 });            // Task<i32>
let v = futures_lite::future::block_on(ex.run(t));
```

(`ex.run(fut)` is itself an async fn that polls the queues while `fut` is pending.)

**Features.** wakers yes (header vtable, `Arc<State>`); cancellation yes (`drop(Task)` cancels, `Task::cancel().await`
returns `Option<T>`, `fallible()` returns `None` if cancelled); detach `Task::detach()`; panics caught and re-raised at the
awaiter (`propagate_panic(true)` in `spawn_inner`, `lib.rs:246-262`); priorities no; `Send` and `!Send` executors (two
types, two `spawn`s, and `spawn` requires `Send + 'a`); work stealing yes (the only one of the three); timers no (smol's
`async-io`); wake-from-interrupt: any thread may wake (atomics), interrupt context not a goal; multi-core: run `ex.run()` on
N threads; JoinHandle = `Task<T>` itself (cancel on drop, `detach` to opt out). Allocation: one `Box`-like block per task (`alloc`),
plus `Slab` growth; `StaticExecutor` removes the `Arc` but not the per-task allocation.

---

## 4. Minimal hand-written executors and the `block_on` floor

**Async Book executor** (`examples/02_04_executor/src/lib.rs`, 108 lines, 62 code, with the `futures` crate for `BoxFuture`,
`ArcWake`, `waker_ref`): `Executor { ready_queue: Receiver<Arc<Task>> }`, `Spawner { task_sender }`,
`Task { future: Mutex<Option<BoxFuture<'static,>>>, task_sender }`, `impl ArcWake for Task` (send the `Arc` back on the
channel), `Executor::run` (recv, lock, poll, put back if pending). Output is `()`, there is no join (the book's
`main` just calls `drop(spawner); executor.run()`), 0 `unsafe`. Needs a `TimerFuture` (91 more lines) to wait on anything.
**pollster** (`block_on` only): 86 lines, 50 code, 0 unsafe: a `thread_local!` `Waker` made from `Arc<Signal{Thread}>`,
`Wake::wake` = `thread.unpark()`, `loop { poll; park }` (`lib.rs`, 14-line `block_on`). `FutureExt::block_on`, `#[pollster::main]` macro crate.
**futures_lite::future::block_on**: the same in 50 lines (`future.rs:53-102`), with a cached `(Parker, Waker)` per thread and a
fresh pair when nested; dep `parking`. **futures::executor::block_on**: 3 lines over `run_executor` (`local_pool.rs:83-106`):
`enter()` guard (no nested executors), a thread-local `ThreadNotify { thread, unparked: AtomicBool }`, `loop { poll; while !unparked.swap(false) { park() } }`.
`LocalPool`/`ThreadPool` are the full ones (`local_pool.rs` 396 lines, `thread_pool.rs` 356).
Features: wakers yes; the floor has no spawn, no cancel, no detach, no panic policy, no timers; one thread; the `Send` bound is on the user.

---

## 5. Luminus (what is actually there)

**Task storage.** The caller allocates a cell: `memory.alloc(T = F.Cell(Kept, args, F.start(Kept, args)))`
(`tests/build/a_task_borrows_a_buffer_on_one_thread/main.lus`). `TaskCell(S, T, first, C) = { state, result, ended: Bell, children }`
(`driver.lus:278`). Nothing else per task: no header, no queue link, no vtable, no state word, no waker. The state word is
replaced by the *type*: `CellAfter` (`:285`) says which accesses of the cell exist at `.Wait` and at `.Done`.

**Spawn and wait for one task's result** (same test, `lend`): `fut = f(args)` (builds, runs nothing: `Pending` token);
`driver.spawn(fut, at = cell, rt, on)` (`driver.lus:1088`); `driver.join(at = cell, on, task)` (`:1157`);
`memory.move_out(at = cell.result.ref)`; `memory.free(at = cell)`; around it `driver.open(D = inline)` (`:842`) and `driver.close`
(`:868`). That is five calls plus `open`/`close`; `rt`, `on`, `root`, `may`, `heap`, `done`, `host` are threaded in and out of every
signature (the `lend` function takes 13 parameters and returns a 7-field result). The proof arguments of `spawn`
(`plain`, `moves`, `capturable`, `gives`, `slots`, `holds`, `fresh`) are inferred at the call.

**Surface a user must know.** `driver.lus` has 53 `pub` names. The path for "spawn, join, run": `Driver`/`inline`/`threads`,
`open`, `close`, `Instance`, `Handle`, `Task`, `Future`, `spawn`, `join`, `reap`, `run`, `share`, `merge`, `event`/`close_event`,
`sleep`, `pause`, and the request/reply vocabulary `Leaf`, `Answer`, `Request`, `Reply`, `Raced` plus the bell set
(`Bell`, `Listen`, `Ring`, `Fired`, `make_event`, `end_event`, `wait_event`, `wake_event`). A body needs `await` (postfix, lang.md 2.5),
`Kept` (the `Later` of both drivers), `TaskCell`. `Machine` (`:374`, 13 fields) is made by the checker; a user does not write it.

**The `Driver` record** (`driver.lus:614-817`) has 18 fields: 6 formers (`Loop`, `Shared`, `Later`, `Running`, `Ticket`, `Moves`),
`hold`, and 11 functions (`open`, `close`, `turn`, `park`, `finish`, `submit`, `try_claim`, `reap`, `claim`, `event`,
`close_event`). Compare: embassy needs one `Pender::pend` and `Driver::{now, schedule_wake}`; async-task one `Schedule` closure.

**Driver as written, observed:**
- `inline` (`inline.lus`): `submit` performs the request in place (`perform`, `:134`), so no ticket exists (`NoTicket`,
  `:67`, a type with no constructor); `park` and `try_claim` are `match ticket { }` (`:172,207`); `turn` returns `left = 0`
  (`:80-83`); `reap`/`claim` just return the value (`:250-274`); loop state is `u8`.
- `threads` (`workers.lus`): `submit` always returns a ticket (`:161-166`); `park` starts a thread running `work`
  (`:209`), a loop that performs each request and steps to the end (`:97-141`); `reap`/`claim` join the thread
  (`:257-264,286-293`); `turn` returns `left = 0` (`:154-157`); `try_claim` always gives the ticket back (`:169-173`).
- Neither driver has a queue. `D.turn`/`run` (`driver.lus:899`) and `try_claim` exist for a loop-owning driver that is not written
  (the file says so: "no function of the record runs a task to its end", `:602`). Both existing drivers answer them with
  constants.
- A race `Any(first, second)` performs the first leaf and keeps the second on **both** drivers (`inline.lus:141-145`; lang.md 4.11, last
  paragraph; `workers.lus:11`). `Resume`/`Cancel` ask the kept leaf again or give it back unperformed (`inline.lus:146-155`).
  So `Raced`, `Later`, `Kept`, `hold` describe a concurrency that no driver yet has.
- `sleep` is `nanosleep` on the asking thread (`inline.lus:118-124`): on `inline` it blocks every other task of the instance.

---

## 6. Feature map

| feature | embassy | async-task/executor | minimal / floor | Luminus |
|---|---|---|---|---|
| waker | static vtable, header ptr | header vtable, `Arc` | `Arc<Wake>` or thread `unpark` | **none**. The driver pushes the reply down: `Wake.Replied` (`driver.lus:266`), `StepOf` (`:325`). Closest: `Bell`/`wake_event` (`:71`), `Leaf.Notify` (`:136`) |
| run queue | intrusive lock-free stack | `ConcurrentQueue` + local queues | channel | **none** (`turn` constant 0, `inline.lus:80`, `workers.lus:154`); `Loop`/`turn`/`run` declared (`driver.lus:630-647,899`) |
| spawn | `Spawner::spawn(token)`; `Busy` if pool full | `Executor::spawn` -> `Task` | `Spawner::spawn` | `driver.spawn` (`:1088`), cell given by caller; no `Busy` (alloc failure is the caller's `Option`); no thread -> `.Unstarted`, `reap` stops the program (`workers.lus:262`) |
| result / JoinHandle | none (`()`/`!`, use `Signal`) | `Task<T>` is the `Future` | none | `Task` + `join` (blocking on `Bell`, `driver.lus:1157`), `reap` (poll, `:1030`), `claim`; the result stays in the cell |
| cancel | none | drop `Task`, `cancel()`, `fallible()` | none | **task: none.** leaf: `Request.Cancel` (`:199`), `cancelled` (`:245`), `.Cancelled` in `Stopped`; only a kept race leaf (`inline.lus:151`) |
| detach | all tasks detached | `detach()` | all detached | **none, by design**: `Task` holds a `Listen` token, so it is joined or reaped, never dropped (`:837`, LUS4001) |
| drop of unspawned | run-time `panic!` | n/a | n/a | check-time: `Pending` token (`:517`) |
| panic | handler, no unwind | caught, re-raised at the awaiter | unwinds | no unwind; `Exited` (the stop of the program) passes up in every `Result` (`:1069`); a stopped thread -> `join` gives `exit(status = 1)` (`:1192`) |
| priorities | `scheduler-priority`, `scheduler-deadline` | no | no | no |
| `Send` / `!Send` | `Spawner` vs `SendSpawner` | `Executor` vs `LocalExecutor` (two types, two `spawn`) | user's | **one** field `Moves(S)`: `Objective(S)` for `threads`, `Unit` for `inline` (`workers.lus:316`, `inline.lus:299`); `inline` tasks may hold an `Access` (lang.md 4.11) |
| work stealing | no | yes | no | no |
| timers | `embassy-time` + `Driver` + queue | none (async-io) | a `TimerFuture` | `Leaf.Sleep` (`:135`): blocking `nanosleep` in `perform_leaf`; no clock, no deadline, no queue, no timeout |
| wake from interrupt | yes, the design goal | any thread | no | no; a bell is rung from any thread by a futex syscall (`wake_event` takes no driver handle, `:69`) |
| multi-core | `Executor` per core, `SendSpawner` | N threads run `ex.run()` | no | `threads`: one OS thread per task after its first wait (`workers.lus:209`); no pool |
| select / race | `embassy-futures::select` (user combinator, drops the loser) | `futures-lite::future::or` | `select!` | `Request.Any`/`Raced`/`Resume`/`Cancel` in the driver API; performs first, keeps second |
| I/O | not in the executor | not in the executor (async-io) | no | `Leaf.Read/Write/Accept` in the driver (`:107-138`), `Answer` returns the buffer's `Access` |
| awaiting a child | future composition | future composition | same | `.await` on a future: child cell is a `Slot` in the parent's cell (`:506`); no recursion (lang.md 2.5) |
| heap | none | one block per task | `Box` per task | none (cells given) |
| unsafe | 103 | 69 | 0-9 | 0; `extern` x2 + 43 lines C |

---

## 7. Why each size/surface difference exists

Legend: **P** a proof Luminus carries that they do not; **F** a feature they have that Luminus lacks; **C** plain complexity.

| difference | kind | reason |
|---|---|---|
| Luminus `driver.lus` is 1228 lines, ~300 of them runtime bodies | **P** | ~66 lines of `rights` ghost law (`:522-587`), `Handle`/`Right`/`share`/`merge`/`open`/`close` (`:819-896`), `Fired`, `Free`/`unblocked`, `Filled`, `NoMask`, `Capturable`, `Eq(Asks(...))` in every signature. Embassy's equivalent is `unsafe` contracts in comments |
| `Machine`, `StepOf`, `CellAfter`, `Slot` (~260 lines) | **P** + moved work | in Rust these are rustc's generator transform and `core::future`; not counted there |
| `Leaf`/`Answer`/`Reply` (~180 lines) | **P** (tokens returned) + **C** | a read's reply gives back the buffer's `Access`, a write's gives its cells; Rust's `Waker` carries no such thing. The index families that make `Answer(leaf)` one layout are Luminus-specific cost |
| embassy 7 platform files + 3 state files + macros | **F** | interrupts, SEV, NVIC, critical sections, 8/32-bit atomics, `no_std` targets. Luminus targets none of those |
| embassy time crates (~1600 lines: `embassy-time` 982, queue-utils 345, driver 178, timer-queue 104) | **F** | timer queue, clock driver, `Ticker`, `with_timeout`; Luminus has only a blocking sleep |
| embassy metadata/priority/deadline | **F** | scheduler features |
| async-executor 1732 + async-task 2757 lines | **F** | work stealing, sleepers, cancellation, panic capture, `awaiter` registration protocol (`REGISTERING`/`NOTIFYING` bits), `Send`/`!Send` pair, static variants, `spawn_many`, docs (two thirds of `runnable.rs` is docs and blanks: 299 code of 945) |
| their `unsafe` counts | **P** | Luminus replaces `unsafe` contracts with ghost state and linear tokens; the trust moves to 2 `extern` and 43 lines of C |
| Luminus per-task 16 B (`Bell`) vs embassy 16-80 B and async-task 32-40 B + Arc/slab | **P** + **F** | no state word, run-queue link, vtable, executor pointer or waker: the type tracks the states; no queue because no driver has one. Luminus *has* the `Bell` because a join must wait on something |
| Luminus `Driver` has 18 fields | **C** | 11 functions for a ticket protocol (`submit`/`try_claim`/`park`/`turn`/`finish`/`claim`/`reap`) that neither driver exercises beyond constants |
| no cancel, no detach, no panic capture | **F** (they have) / **P** (Luminus refuses) | cancel-on-drop needs `Drop`, which Luminus has none of (no hidden calls); a task that could be dropped would leak its cell and tokens |
| no `Busy` / pool size | **P**-adjacent | cells are the caller's, so the count is the caller's `alloc` |
| user-program length: 5 calls and 13 threaded parameters vs 3 lines | **P** | `rt`, `on`, `root`, `may`, `heap`, `host` are states the checker needs to see go in and out (linearity, trace) |
| no timers/priorities/stealing/interrupt wake | **F** | not designed yet; the `Leaf` vocabulary could host a timer but `perform_leaf` blocks |

---

## 8. Lessons (no cuts proposed)

**What the Rust libraries leave out that Luminus has.**
1. **What a task waits on is data.** Rust executors see only "woken or not"; the I/O or timer lives in another crate and talks to the task through a
   `Waker`. Luminus makes the wait a typed `Request` the driver performs, so the driver knows what blocks, and the reply can return
   linear tokens (a buffer's `Access`). Cost: the `Leaf/Answer/Reply/Request/Raced` vocabulary (~250 lines) in the core library.
2. **A task handle that cannot be dropped.** embassy panics at run time on a dropped `SpawnToken`; async-task cancels or detaches silently.
   Luminus rejects a dropped `Task` when checking and returns the cell and its accesses at join.
3. **A result slot and child slots in the one cell, with their ownership stated per state** (`CellAfter`, `Kids`): embassy has no result;
   async-task has the `union{F,T}` but proves nothing about it.
4. **No heap taken by the library** and no per-task allocation: only embassy matches it (statically). async-task needs one `alloc` per task.
5. **A checked trace** (`Host`/`done` in every step) and `Exited` in the types; none of them has an analogue.
6. **A `Moves` fact per driver** instead of a `Send` bound on spawn signatures: a single field decides what state a task may hold.

**What they do with one mechanism where Luminus uses two (or more).**
1. **Readiness.** One `Waker` serves timers, I/O, join, channels and re-polling; embassy even finds the timer slot from it. Luminus has the
   driver-answered `Request/Reply` *and* the futex `Bell` (`Listen`/`Ring`/`Fired`), joined by a bridge leaf `.Notify`.
2. **Completion.** async-task: the `Task<T>` is a future, its awaiter is a waker in the header; one path. Luminus: `finish` (ended in
   spawn), `join` (wait on bell + `claim`), `reap` (poll) and `claim` in the driver record, with a `Fired` witness between them.
3. **Scheduling.** embassy: `wake_task` = one bit flip + push + `pend`, and one `poll` loop. Luminus: `submit`, `try_claim`, `park`, `turn`
   and `Ticket`, five fields for what a queueing driver would do; neither driver has one.
4. **Select/race.** Rust: a combinator over two futures, no executor involvement (`embassy-futures::select`, `futures-lite::or`; the loser is
   dropped). Luminus: four request constructors plus `Raced`, `Later`, `hold` in the driver API, and a linear kept leaf with `Resume`/`Cancel`.
5. **Task state.** embassy 2 bits; async-task 9 bits in one word. Luminus spreads it over the type (`CellAfter`), `Bell.count`, `Worker`'s tag,
   `Running`, `Ticket`, and the ghost `Right`.

**One mechanism in Luminus where Rust uses two.** `Moves` for `Send`/`!Send` (Rust: two executor types or two spawners, and two `spawn`
signatures); `Driver`/`Machine` as constants for what Rust does with `dyn`/vtables *and* Cargo features (embassy's `cfg` flavours): every call
is direct in both cases, but Luminus needs no feature matrix.

**Two observations for `audit.md` (facts only).**
- The loop half of the `Driver` record (`Loop`, `Shared`, `turn`, `try_claim`, `Ticket`, `run`) is exercised by no existing driver beyond constants
  (`u8` state, `left = 0`, ticket refuted or returned). The design for a loop-owning driver (an event loop with a ring, as `driver.lus:8-11`
  says) is not instantiated.
- The race `Any` is sequential on both drivers, so a timeout written as `Any(Sleep, Read)` would sleep first. The Rust libraries get a real
  race only because a timer is a separate future the reactor wakes.

**Sources**: embassy-executor `raw/mod.rs:105-117` (header), `:221` (storage), `:383` (pool); `raw/waker.rs:1-49`; `raw/state_atomics.rs`;
`spawner.rs:25-56,162,223`; `lib.rs:276-282`; `platform/cortex_m.rs:155-232`. async-task `header.rs:14-26`, `raw.rs:28-49,101-126`,
`state.rs`, `task.rs` (`detach`, `cancel`), `runnable.rs` (`Builder`, `Runnable`). async-executor `lib.rs:246-262,668-683,1071`.
pollster `src/lib.rs`; futures-lite `src/future.rs:53-102`; futures-executor `local_pool.rs:48-106,317`; Async Book `examples/02_04_executor`.
Luminus: `std/driver.lus`, `std/inline.lus`, `std/workers.lus`, `docs/lang.md` 2.5 (`:1818`) and 4.11 (`:10208`), build test
`compiler/tests/build/a_task_borrows_a_buffer_on_one_thread`, `tasks_on_the_threads_driver.rir`.
