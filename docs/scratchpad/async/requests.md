# Requests, replies and cancellation: a proposal

Area: what a task asks of a driver and what it gets back (lang.md 4.11, "Requests and replies"), the operating-system model under it, and what a server and a client need.
Base: `research/concurrency` at 791ef0b8. Nothing in the repository was changed. Scratch checks were run with `compiler/target/release/lus` from the job's tmp directory.

## 0. The decisions in one page

1. **A request is one operation with a bound.** `Request(op, bound)`, and `bound = (until, stop)`: a deadline and a stop bell. The tree (`One`, `Any`, `Resume`, `Cancel`) goes. So do `Raced`, the `Reply` family over requests, `Later`, `hold` and `Kept`. (D1)
2. **A timeout and a stop are ways a request ends, not second operations in flight.** The reply is `Stopped.TimedOut` or `Stopped.Cancelled`. The tokens come back and nothing was consumed. (D2, D3)
3. **Safety of cancel is one rule on every driver: exactly one reply per request, built only after the system is done with the buffer, tokens back in every outcome.** No other rule is needed. A task cannot be dropped with a request out, because the request is in the state and the state is in a cell that only `join` gives back. (D3)
4. **The deadline is an absolute `u64` of nanoseconds on the monotonic clock.** `Instant` and `Duration` of `system.lus` become that integer. `never` is `u64::MAX`. (D4)
5. **A stop is level-triggered and one bell per task.** A request that names a bell that already rang ends `.Cancelled` at once without being performed. The scope of tasks (`tasks.md`) rings each child's bell. (D5)
6. **No n-way wait at the leaf.** n-way waiting is at the task level: one bell and a `u64` mask of finished children, n at most 64, no allocation. A read of one socket versus another is two tasks. (D6)
7. **One `Op` type serves readiness and completion.** The operations are completion-shaped (`Read`, `Write`, `Accept`, `Connect`, `Notify`, `Sleep`, `Yield`) and one is readiness (`Ready`). A completion driver maps `Ready` to `POLL_ADD`. A readiness driver maps `Read` to "try the call, park on `WouldBlock`". The buffer's `Access` is in the operation, so nobody holds it while the system may write to it. (D7)
8. **The smallest std for a server and a client:** `set_nonblocking`, modes on `listen_tcp` and a new `socket_tcp`, `Accept` gives a non-blocking connection, `Connect`, `shutdown_write`, and two async helpers `read_exact` and `write_all`. Two drivers beside `inline` and `threads`: `evented` (epoll and kqueue, edge-triggered) and `ring` (io_uring). (D8, D9)
9. **Names:** `Leaf` → `Op`, `Answer` → `Reply`, `Pause` → `Yield`, `Later` gone. `Request`, `Wake`, `Step`, `Stopped`, `Notify`, `Sleep` stay. (D10)

What is lost: two operations in flight in one task. Section D6 says what replaces it and what it costs.

## 1. What the code does today, measured

Sizes are from `memory.size` through `lus check` (the error message of a false `Eq(size(T), 0)` prints the number).

| Type | Bytes now |
|---|---|
| `Leaf` | 32 |
| `Request(Kept)` | 72 |
| `Step(Kept)` | 80 |
| `Answer(_)` | 32 |
| `Instant` | 16 |
| `Stopped` | 24 |

Facts about the code that decide things:

- **No server can be written.** `Leaf.Accept` takes `Open(file, .NonBlocking)`, and no call of `system.lus` gives that. Worse, `Answer.Accept` gives `Accepted(.Blocking)`, and `Free(.Blocking)` is `Empty`, so a connection that was accepted can never be the file of a request. Both ends of the loop are closed.
- **A race keeps its loser only until the next `await`.** The state holds `Later` only erased behind `hold` (LUS2044). `contract.md` checked it: a loser kept across another `await` is refused. So `.Resume` and `.Cancel` can only follow the race directly. The only thing the tree buys over two tasks is two operations in flight for one step.
- **The only use of `.Any` in the repository is sleep against sleep** (`tasks_written_with_await`, `..._on_threads`, `tasks_on_the_inline_driver`, `tasks_on_the_threads_driver`).
- **`inline` and `threads` race by performing the first leaf and keeping the second.** On both the second never runs concurrently, so the race there is a sequence, not a race.
- **`cancelled` builds `.Cancelled` with `after = before`.** Real drivers can lose the race against the work: the read finished. `Answer.Read` allows `.Cancelled` with a non-empty `fresh`, which would be data lost. The type does not forbid it.
- **A request that carries tokens has no builder.** `driver.sleep` and `driver.pause` exist because they carry none. I tried `read` with the equation `same: Eq(want, .One(.Read(...)))`: LUS2001, the equation names `access` and the call has moved it (`access'1`). The `.Read` is written inline at the `await`, with its twelve fields. This is a point for `surface.md`.
- **A default on a binder of run-time type is refused** (LUS2022, scratch test with `bound: Bound = never`). So a bound is written at every call. That fits the language: what you read is what runs.
- **Bells have one listener and one ringer** (`Listen`, `Ring`). `Bell.waiter` is one word, "where a loop that cannot wait on a word leaves its handle". That is exactly a one-observer design, and D5 uses it.

## 2. Prior art, in the terms that matter here

Sources are in the two fact sheets this proposal rests on (io_uring man pages and kernel header, liburing wiki, epoll(7), kqueue(2), mio and tokio source, CancelIoEx docs, tokio-uring, monoio, glommio source, libuv docs, Zig 0.16 `Io.zig`, Trio, anyio, Kotlin, SE-0304, .NET, Go `context`, JEP 505, boats' and Sabrina Jewson's posts). What I could not confirm is marked.

**io_uring.** One 64-byte SQE and one 16-byte CQE per request. `user_data` is passed through unchanged: the user owns the table from id to task. Batching: many SQEs in one `io_uring_enter`; with `SQPOLL` none. Cancel is a request of its own (`IORING_OP_ASYNC_CANCEL`, by `user_data`, fd or any). It yields two CQEs in no fixed order: the cancel's (`0`, `-ENOENT`, `-EALREADY`) and the target's (`-ECANCELED`, sometimes `-EINTR`, or its real result). "Cancelation is inherently racy": the target may finish normally. Started disk I/O generally cannot be cancelled. Closing an fd does not cancel pending requests; closing the ring does. The man pages say nothing about the buffer; the rule is inferred: it is safe again after the target's own CQE. A per-request deadline is a linked `IORING_OP_LINK_TIMEOUT` (one more SQE per request; its CQE is `-ETIME` or `-ECANCELED`). Multishot accept (5.19) and recv (6.0) end with a final `-ECANCELED` CQE. Provided buffer rings (`IORING_REGISTER_PBUF_RING`, 5.19) exist because a recv submitted before the data arrives must fix its buffer early, which "doesn't scale very well and leads to excessive memory consumption" (liburing wiki). Why completion: the wiki says a poller swapped for io_uring "does not lead to an outcome that fully takes advantage of what io_uring offers"; the loop itself has to change. Axboe's own text on why: unconfirmed.

**epoll and kqueue.** Readiness. Level by default; `EPOLLET` and kqueue `EV_CLEAR` are edge. The page says: use non-blocking fds and wait only after the call returned `EAGAIN`. Draining one fd can starve the others; `EPOLLONESHOT` and `EV_DISPATCH` need a re-arm call per wait. A registration belongs to (fd, open file description), so closing an fd does not always remove it. Readiness can be spurious. `accept4` with `SOCK_NONBLOCK` saves a `fcntl` on Linux; macOS has no `accept4` and no epoll. mio: `Poll`, `Registry`, `Token`, `Interest`, edge-triggered, "perform the operation repeatedly until it returns `WouldBlock`". tokio keeps one `ScheduledIo` per resource: readiness bits plus a tick, cleared on `WouldBlock`, so a second operation on the same fd needs no call to `epoll_wait`. libuv indexes its watchers by fd.

**IOCP.** Completion. `CancelIoEx` only marks. The `OVERLAPPED` must not be freed until the operation completes, and the operation ends normally, aborted, or in another error. Not a target here (arm64-apple and x86_64-linux), but it agrees with io_uring on the rule: cancel is a request, and the target still answers.

**tokio-uring, monoio, glommio.** All take the buffer by value and give it back with the result (`BufResult<usize, T>`). boats: blocking in `Drop` is unsound because "any object can be leaked in Rust", pinning does not stop user code touching the buffer, and logical ownership by the kernel "is the only way". On drop: tokio-uring keeps the state until the CQE (`Lifecycle::Ignored`); monoio submits `AsyncCancel` and discards its CQE, and its `MaybeFd` closes an fd that a cancelled accept still produced; glommio delays freeing until the target's CQE and links a `LinkTimeout`, mapping `-ECANCELED` to `TimedOut`. All three re-invent, with a runtime state, what a linear `Access` says in the type.

**libuv.** `uv_cancel` works on a few request types and fails if the request is running. The callback gets `UV_ECANCELED`. "The request's memory must not be freed until the callback has been called." `uv_close` cancels pending connects and writes, asynchronously.

**Cancellation.** Rust cancels by dropping a future, which loses what the future held (the async-drop problem; still nightly-only in 2026). tokio documents which futures are cancel-safe: `read` and `accept` are, `read_exact` and `write_all` are not (data loss). Trio and anyio: scopes with a deadline and a cancel flag, level-triggered, deadlines absolute, `shield` for cleanup; a raised `Cancelled` means the operation did not happen. Kotlin and Swift: cooperative; a cancelled child group starts cancelled. .NET: one token per operation, linked sources. Go: `context` with a deadline, the earlier of parent and own wins. Zig 0.16: `cancel` is "await plus a request to interrupt"; `Select.cancel` returns outstanding results until `null` so none leak; `Batch` is the caller-storage n-way wait; `Io.Timeout` is `none | duration | deadline`. Java JEP 505: the timeout is a scope property.

**Multi-way waiting.** Go `select` keeps its cases in a stack array and sorts locks by address. tokio `select!` holds the futures in a tuple on the stack, starts at a random branch, and its source lists "up to 64 branches". Zig `Select(U)` takes a caller buffer. io_uring itself has no select: n SQEs, first CQE wins, cancel the rest.

What I take from it: every system that moved to completion (io_uring, IOCP, tokio-uring, monoio, glommio) ended with *cancel is a request and the target still answers with the buffer*. Every system with sound cancellation of resources (Trio, Zig, glommio) puts the deadline in the operation or the scope, absolute, and makes a stopped operation say that it did nothing.

## 3. Decisions

### D1. A request is one operation with a bound

**Proposed.**

```
pub Op = type {
    pub Read(...), pub Write(...),            // as today
    pub Accept(file: Descriptor, open: Open(file, .NonBlocking)),
    pub Connect(file: Descriptor, open: Open(file, .NonBlocking), to: Endpoint),
    pub Ready(file: Descriptor, waits: Waits, open: Open(file, waits), free: Free(waits), interest: Interest),
    pub Notify(ev: Ref(Bell), listen: Listen(ev)),
    pub Sleep,
    pub Yield,
};
pub Bound   = type { pub Bound(until: u64, stop: Option((ev: Ref(Bell), listen: Listen(ev)))) };
pub Request = type { pub Request(op: Op, bound: Bound) };
pub Reply   = type (want: Request) { ... one family indexed by the request ... };
```

`Step` and `Wake` stay: `Wait(want: Request)` and `Replied(want, reply, same)`.

**Why.** The tree gives a task two operations in flight, but only until the next `await` (LUS2044). That is exactly `when_any` of P2300: stop the other, then finish when it has finished. The common uses of a second operation are a timeout and a stop, and a bound says them in the same `await`: read, timeout and stop are three sources in one request, which `Any` of two leaves cannot say at all. A bound costs no second operation in flight and no cancel round trip.

**Cost in machine terms.** `Request` 72 → 48 bytes (op 32, bound 16). `Step` 80 → 56. No `Raced`, no kept leaf: a parked task holds one request and nothing else. A bound with `until = never` and no stop costs the driver one compare of a word and one test of a tag.

**What the checker proves.** Today: the reply's index equals what the step asked (`Eq(asked, .Some(want))`), plus a linear `rest` that only the next `await` may use. Proposed: the first only. One linear obligation per request, the request itself.

**Projects.**
- io_uring: one op plus `LINK_TIMEOUT` and `ASYNC_CANCEL`. The bound is those two, said in the request. Same shape, with the id left to the driver.
- Go: `ctx` is passed to the call and carries both a deadline and a cancel. Same idea: the bound belongs to the call.
- Zig `Io.Timeout` is a field of the operation.
- Rust's `select!` plus `timeout`: the wrapper form. Rejected here, because it is two futures where the checker has to track a loser.

**Rejected.**
- *Keep the tree* (`One`, `Any`, `Resume`, `Cancel`). It carries `Later` through `Machine`, `State`, `Asks`, `StepOf`, `Slot`, `Driver` and `Running`, `hold`, and LUS2044, for something two tasks do.
- *Keep `Any` as `when_any`* (`contract.md`'s proposal, with `Later` gone). It is sound, and I do not fight it if it stays. I rejected it because every race costs a cancel of the loser: on io_uring one `ASYNC_CANCEL` SQE and one CQE per iteration of a read loop. Duplex read and write in one task is the one use it adds, and tokio and Go both split that into two tasks.
- *Flat tickets* (`Start(op)` gives a ticket, `Wait(ticket)`). They are how io_uring and IOCP work, and they allow overlap of work and I/O in one task. A ticket in a state needs `Later` to have a layout in the program (LUS2044 forbids it today), and each submit is an extra stop and resume (about a step boundary: a state write and a dispatch). Not needed for sockets, where the kernel already buffers. A pipeline over a file overlaps through a second task. If a measured program needs it, `Start` is additive. I list it in D11.

**Changes.** lang.md 4.11 "Requests and replies" is rewritten. The bullets of `Machine` lose `Later`, and the `hold` paragraph, the `inline` paragraph on `Kept` and the sentence "On both a race performs its first leaf" go (these are sessions `surface.md` and `contract.md`'s text; I list them so the edits are not missed). rationale.md 4.11: "A request is one leaf or a race of two…" is replaced by D1; "Cancel is a request, not a drop" keeps its reason and gets D3's rule. std: `driver.lus` (`Leaf` → `Op`, `Request`, `Reply`, `Bound`, no `Raced`, no `one`/`any`/`resume`/`cancel`, no `cancelled` built by hand), `inline.lus` (`perform` loses `Resume` and `Cancel`), `workers.lus` (`Waiting` holds a `Request`, not `Request(Kept)`). Tests: the four tests that race two sleeps become a sleep with a stop and a read with a deadline.

### D2. A bound is a deadline and a stop, and ending by either is an outcome of the request

**Proposed.** `Stopped = Failed(error) | Cancelled | TimedOut`. A request that reaches `until` ends `.TimedOut`, except `Sleep`, which ends `.Ok(Unit)` at `until` (a sleep is a wait for nothing, so its deadline is its end). A request whose `stop` bell rang ends `.Cancelled`.

**Contract on every reply (the type says it).** A reply with `Stopped.Cancelled` or `Stopped.TimedOut` has `fresh = .Nil` and the buffer as it was: the `Answer.Read` of today splits in two constructors, `Came` and `Stopped`, and `Stopped` is indexed to give back `before` itself. I checked this shape with `lus check` (a copy of `Answer.Read` with the two constructors, `Self(...)` index, `access: Access(buffer, before)` in the stopped one): it elaborates. A write that went partly ends `.Ok(Wrote(written < count))`, never `.Cancelled`. An accept that the system completed before the cancel won ends `.Ok(Accepted(...))`, and its `Open` is a linear token, so the descriptor cannot leak. This is the case monoio needed `MaybeFd` for.

**Why.** tokio's cancel-safety lists show the failure: an operation that can be cancelled with its data already taken. Trio says it in a sentence: a raised `Cancelled` means the operation did not happen. Here the type says it, and each driver proves it once.

**Rejected.** *`Cancelled` with partial progress.* `read_exact` and `write_all` are the loops that have progress, and they return it themselves (D8). A single operation has none.

### D3. How cancellation is proved safe

One rule, and the checker already has what it needs:

> **Every request gets exactly one reply. The reply is built only after the system no longer touches the buffer. Every reply gives the tokens back.**

- **A stop in the middle of a race.** There is no race inside a task (D1). A task is in one request. The stop makes that request end.
- **A cancelled read whose buffer the system still owns.** No one holds the `Access` while the request is out: it is in the request, and the request is in the state and in the driver's parked record. So no read, write or free of the buffer type-checks. The driver builds the reply from the target's own completion. On io_uring: the stop rang, the driver submits `ASYNC_CANCEL` for that `user_data`, and the reply is built from the *target's* CQE, which is `-ECANCELED`, or the real result if the work finished first, or (for disk I/O that cannot be cancelled) the real result later. The cancel's own CQE (`0`, `-ENOENT`, `-EALREADY`) is read and dropped. `-EALREADY` means wait for the target. On a readiness driver the system never owns the buffer before the call, so a cancelled request is answered at once and nothing was consumed.
- **A task dropped while a request is out.** It cannot be built. The request is in the task's state. The state is in a cell. The cell's memory is freed only through `join` or `reap`, which give the cell's accesses back at `.Done`, when no request is out. `Task` holds a `Listen` and is a token (LUS4001 if dropped). `close` takes `Handle(inst, 1)`, so no `join` is possible after it. So `close` on an instance implies every task ended. The one exit that skips this is `exit`: the process ends. A ring is closed then and the system cancels what is pending (the man page: "manual cancelation before shutdown is not required"). That is the same line as `threads`: the program stops.
- **A cancelled accept that still produced a descriptor:** D2.
- **Liveness is not claimed** (settled). A stop that is never rung and `until = never` wait for ever. `TimedOut` is safe, not timely: a driver may answer late.

What the checker proves, in the terms asked: today per request, one index equation plus the linear `rest`; flat tickets would add one linear ticket per operation and the rule that a ticket is not in a state; proposed, one index equation. The proof that a stopped reply gave nothing is a field of the `Stopped` constructor, built by the driver, so it is the driver's one lemma, not the program's.

**Rejected.** *Cancel by dropping the future* (already rejected in rationale.md): Rust's async-drop problem, still open in 2026, is exactly this. *A runtime cancel flag checked at suspension points* (Kotlin, Swift): it leaves the in-flight operation to finish, which for a socket read may be never.

### D4. The deadline is an absolute `u64` of nanoseconds

**Proposed.** `Instant` and `Duration` in `system.lus` are `u64` nanoseconds on the monotonic clock (what `now(.Monotonic)` gives). `never = 18446744073709551615`. `sleep_until(t)`, `after(now, d)` (checked add, `never` on overflow), `elapsed`. The `Sleep` operation has no field; its end is `bound.until`.

**Why.**
- Absolute composes. Njs (Trio): a per-call timeout does not compose, because a slow first step silently lengthens the whole. The deadline of a connect, a write and a read is one number. Go keeps the earlier of two deadlines; here it is `min`, one instruction.
- Retry loops and periodic ticks do not drift: `until = until + period`.
- io_uring has `IORING_TIMEOUT_ABS`, tokio has `timeout_at`, Trio's deadline is "an absolute time on the run's clock", Zig has `Timeout.deadline`.
- Machine terms: one word, one compare per loop turn. The pair `(seconds, nanoseconds)` costs 16 bytes, a normalization on every add, and overflow proofs on two fields. `u64` ns spans 584 years. Go (`int64` ns) and C++ `chrono` do the same.
- The conversion to `timespec` is a division by a constant at the system call only.

**Rejected.** *Relative `Duration` only* (today's `Sleep(duration)`): a retry or a nested timeout restarts the clock. *Both forms in the operation* (Zig's `Timeout`): two ways to say it, and the relative one is `after(now(), d)` written at the call, where the clock read is visible.

**Changes.** `system.lus`: `Instant`, `Duration`, `now`, `elapsed`, `sleep`, `Woken`; lang.md section 6 text on time. The `nanoseconds` below one second rule of `Duration` goes with the pair.

### D5. A stop is a level, and it is the task's own bell

**Proposed.**
- Every task has a stop bell, `stop: Bell` in `TaskCell` (16 bytes beside `ended`). Its `Listen` goes to the task with its arguments; the `Ring` is kept by whoever may stop it (`Task` holds it).
- A request names it in `bound.stop`, and gets the `Listen` back in the reply, as `Notify` does today.
- **Level-triggered.** The driver checks the bell before it performs: a bell that has rung gives `.Cancelled` at once, with nothing done. This is Trio's rule and Swift's ("tasks added to a cancelled group start cancelled"). It closes the race "stop rang before the request was made", and a loop cannot hang on a stopped task.
- **Shield is the absence of the name.** The cleanup of a stopped task passes `stop = .None` and a fresh `until`. Nothing hidden: a reader sees which requests can be stopped.
- A scope stops its children by ringing each child's bell. The parent knows its children (`tasks.md` owns this).

**Why one bell per task and not a shared token.** The `Listen` is a singleton token, so one observer per bell needs no new token and no parts. `Bell.waiter` already holds one doorbell. A shared token (.NET, Go `ctx`) needs many listeners: a `Listen` cut by parts, and a list of doorbells in the bell. The cost of one bell per task is O(children) at the stop, which is what Swift and Java do too (a parent cancels each child). If `tasks.md` finds it needs a shared one, `Listen(ev, part)` is the extension, as `Access` has parts.

**How each driver sees the bell (driver work, noted so it is known to be possible).**
- `inline`: nothing else runs during a request, so the bell is checked before the call. The deadline is the timeout of `poll(2)`.
- `threads`: the worker polls the fd and a doorbell fd; ringing writes the doorbell (kept in `Bell.waiter`).
- `evented`: the bell's doorbell is the loop's eventfd (Linux) or `EVFILT_USER` (kqueue).
- `ring`: the bell's word is the futex of `IORING_OP_FUTEX_WAIT` (Linux 6.7 and later: from memory, unconfirmed here), or the loop's eventfd as above.

**Bell word, as `contract.md` proposes.** A bell is one 32-bit state (0 not rung, 1 rung, 2 a waiter sleeps) and one waiter word (0 for a thread asleep on the futex, the loop's doorbell for an event loop); `ring` is a `swap` to 1 and makes a system call only when the old state was 2. This fits D5 as it stands: the level check of a driver is "state is not 0", one load; the doorbell is what the stop's one `Listen` registers in the waiter word; `ring` stays one direct C function for every driver. It also removes today's futex call on every `wake_event`. One consequence: with one observer per bell (above), the waiter word never needs to hold more than one doorbell.

**Rejected.** *A stop as an `Any` with a `Notify` leaf* (what the code can say today): not a three-way, and every read needs a second await to give the tokens back. *An ambient cancel scope the runtime keeps* (Trio, Kotlin): a hidden effect on every call. *A cancel flag with no bell* (.NET `IsCancellationRequested`): the driver cannot wake on a flag.

### D6. n-way waiting is at the task level

**What programs need.** In order of how common:
1. one operation with a deadline: D1;
2. one operation with a stop (accept against shutdown, read against shutdown): D1;
3. a wait for any of n children (a worker pool, a fan-out): task level;
4. one task over n sockets (an event loop written by hand): tasks are cheap, so n tasks.

A race of two I/O operations of one task is the only thing D1 loses, and the repository has no use of it.

**Layout without allocation, for n children.** One bell and one `u64` mask in the scope, plus the children's cells (which the program owns). A child that ends does `fetch_or(mask, 1 << i)` and rings the bell. The parent waits on the bell, takes the whole mask with one `swap(0)`, and takes bit `ctz(mask)`. For more than 64 children, an array of words, with the same code per word. Cost per finished child: one atomic or, one ring; per wake: one swap and one count of trailing zeros. This is tokio's 64-branch limit made a layout, and Zig's `Group` (O(1) overhead to spawn n) without the allocator. Fairness: start the scan at a rotating bit (Go and tokio pick at random; rotating is deterministic, which suits a checker). The names and the exact API belong to `tasks.md`.

**Rejected.** *An n-ary `Any` of leaves in `Request`.* A leaf is 32 bytes, so n leaves are in the request value or in an array; the reply must say which of n came and give back all the other n−1 tokens; the type needs a heterogeneous list. Go's `select` and tokio's `select!` work because the arms are channels or futures of one task each. Zig's `Batch` (caller storage, at least one completion) is the operation-level n-way wait; for us the same buffer is a set of tasks.

### D7. One `Op` for readiness and completion

**Can one request type serve both?** Yes, if it is shaped as completion. libuv and Boost.Asio do this over readiness (the driver performs the call when the fd is ready and gives the result). The other way costs a zero-length read to learn readiness. mio says the same in the other direction: "IOCP uses a completion model instead of a readiness model", and its API is readiness-first, so it needs a second layer on Windows.

| | `evented` (epoll, kqueue) | `ring` (io_uring) | `threads` / `inline` |
|---|---|---|---|
| `Read`, `Write`, `Accept` | call at once (optimistic); on `WouldBlock` park the request on the fd's registration, retry at readiness, edge-triggered | `READ`/`RECV`, `WRITE`/`SEND`, `ACCEPT` | `poll(2)` with the deadline, then the call |
| `Connect` | non-blocking `connect`, park for writable, read `SO_ERROR` | `CONNECT` | same as evented, blocking on `poll` |
| `Ready(file, interest)` | park on the registration, no call | `POLL_ADD` | `poll(2)` |
| `Sleep`, deadlines | heap of `(until, slot)`, the loop's wait timeout is the nearest | same heap and the wait timeout; no SQE per timer | `poll` timeout |
| a stop | remove the parked request, reply at once | `ASYNC_CANCEL`, reply from the target's CQE | doorbell fd |
| what owns the buffer meanwhile | no one: the system gets it only inside the call | the kernel, from submit to the target's CQE | the call |

In every column the buffer's `Access` is in the request while it is out, and the reply gives it back. The programs are the same text.

**`Ready` is in the set because of two uses.**
1. *Many idle connections.* A completion read fixes its buffer when it is made: 10,000 idle connections with 4 KiB each pin 40 MB. A C server on epoll holds no buffer while idle. `Ready`, then take a buffer from a pool, then `Read`, has that profile. This is the reason tokio is readiness-first and the reason io_uring added provided buffer rings (`PBUF_RING`, `IOSQE_BUFFER_SELECT`, `-ENOBUFS` when the group is empty).
2. *Code that does the call itself:* a C library on a non-blocking descriptor (TLS says "wants read" and the caller waits for readable).

`Interest` is `Readable | Writable` (mio's and tokio's name). The reply says ready, hung up or failed; the next call tells what happened (epoll(7): hangup and error are reported as ready).

**Edge, not level, in `evented`.** The driver loops on a call until `WouldBlock` before it waits. With level-triggering an fd that has data and no request parked would wake the loop on every turn. One-shot (`EPOLLONESHOT`, `EV_DISPATCH`) needs a `epoll_ctl` per wait: one extra system call per request. mio and tokio are edge-triggered for these reasons; libuv is level-triggered and pays by moving its interest set on every turn. One persistent registration per fd, made when the fd is first used in a request, removed in `close_descriptor`'s driver hook. Per-fd registrations are a table indexed by fd (libuv's `watchers[fd]`), sized at `open`: an fd is below `RLIMIT_NOFILE`, so the bound is known. `submit` has no `Heap`, so the driver does not grow a table in a step.

**What buffer ownership looks like across a submission, per driver.**
- *ring:* `submit` writes the SQE (64 bytes: opcode, fd, address and length from the `Read` op, `user_data` = slab index). The `Access` stays in the parked record. The CQE (16 bytes) gives `res`. The reply is built from `res` and the same `Access`, with `after` and `fresh` from `res`.
- *evented:* the parked record holds the op (32 bytes) and the cell address and the step (two words). The call runs in the loop, inside the driver, with the `Access`.
- A buffer that must not move: a `Ref` is an address and the cell does not move (section 2.10), so the pointer in an SQE stays valid. tokio-uring needs `unsafe trait IoBuf` for `stable_ptr`; here it is the type of `Ref`.

**Deferred, additive:** a `ReadAny(file, pool)` over provided buffer rings (the reply would give an `Access` to a pool slot), registered buffers and files (`READ_FIXED`), multishot accept and recv, `Close`. Each is one more `Op` constructor and changes nothing else. None is needed for a correct server, and `Ready` gives the memory profile of the first.

### D8. The smallest std for a server and a client

Server: listen, accept, read, write, a timeout, close. Client: socket, connect, write, read, close.

Add to `system.lus`:
- `set_nonblocking(file, waits, open) -> open: Open(file, .NonBlocking)`. It takes `Open(file, w)` and gives it back at the new index. It is `fcntl(F_SETFL, O_NONBLOCK)`. The flag belongs to the open file description, so dup'd fds share it: say so in the comment. A `set_blocking` is not needed.
- `listen_tcp(at, backlog, mode: Waits)` and `socket_tcp(mode: Waits) -> Opened(mode)`. On Linux `SOCK_NONBLOCK | SOCK_CLOEXEC`; on macOS `fcntl` after (there is no `accept4`). Today every descriptor the library opens is `.Blocking`.
- `Accept` gives `Accepted(.NonBlocking)`: `accept4(SOCK_NONBLOCK | SOCK_CLOEXEC)` on Linux, `fcntl` on the new fd on macOS. Today it gives `.Blocking`, and no request can use that connection.
- `shutdown_write(file, waits, open)`: `shutdown(SHUT_WR)`. A client or a server that has finished sending needs it for a clean end; closing alone cannot say "I am done sending, still reading".
- `Stopped.TimedOut` (D2); time as `u64` (D4).

Add as async functions of `std/io.lus`, over the operations, no new machinery:
- `read_exact(file, open, buffer, access, n, bound)` and `write_all(...)`. Both **return progress**: `(count, buffer, access, result)`. That is the cancel-safe form tokio's docs ask for (`write_all_buf` with a cursor). The `Open` and the `Access` are given back in every outcome.

Everything else (`bind` options, `SO_REUSEPORT`, UDP, `getaddrinfo`, `Close` as an operation) is not demanded by the goal and stays out. `close_descriptor` is a plain call: close on a socket does not wait.

Two drivers beside `inline` and `threads`, over externs and the same `Driver` record (`contract.md`):
- `evented.lus`: `std/poller.lus` is its extern layer: `Poller` (an epoll or kqueue fd, held by an `Open`), `add(file, key: u64, interest)`, `remove`, `wait(events, until)`. Names are mio's (`Poll`, `Registry`, `Token`, `Interest`) cut to what is used: `Poller`, `Interest`, `Event`, `key`. Chosen with `match target`, as `StatusOn` is.
- `ring.lus`: `std/uring.lus` has `io_uring_setup`, `io_uring_enter` and `io_uring_register` through `syscall`, `mmap` for the three regions, and atomics (`atomic.lus` exists) for the ring heads and tails. No liburing: a C library would be a second trust boundary of unknown size. Linux only.
- `threads` stays the driver with the least machinery. `inline` stays the driver that needs none. A program that picks at run time `match`es over const drivers (already so).

### D9. What each driver keeps per task, in bytes

| | `inline` | `threads` | `evented` | `ring` |
|---|---|---|---|---|
| Per parked task | 0 (never parks) | a thread and `Job` (request 48 B, cell, step) | slot: request 48 B + cell word + step word = about 64 B; 16 B more if `until` is finite (heap entry) | slab slot: cell word + step word = 16 B; the SQE is 64 B in the ring, the CQE 16 B |
| Per fd | 0 | 0 | one registration (readiness bits, one reader and one writer slot), in a table indexed by fd | 0 |
| Per request, system calls | 1 `poll` if the bound is finite, then the call | the same, on a worker | the call; `epoll_ctl` once per fd; `epoll_wait` once per turn, shared | 0 when batched: one `io_uring_enter` per turn |
| A stop costs | nothing (checked before) | one doorbell write | one remove | one `ASYNC_CANCEL` SQE and its CQE, and the wait for the target's CQE |

These are sizes and counts I can state from the layouts. I did not measure instructions: nothing was built, and I found no source with instruction counts per request (the fact sheet says so too).

Timers: a binary heap of `(until, slot)` pairs, 16 bytes, in the loop's state and sized at `open`; a `Sleep` or a bounded request costs one insert, O(log n), and a cancel is lazy (a generation in the slot). tokio uses a hierarchical wheel (6 levels of 64 slots, 1 ms); a wheel is O(1) and needs 1 ms granularity. Start with the heap: one structure, no granularity rule, and nothing in the language depends on it. Change only if a measured program shows the heap's log n. I prefer the heap over `LINK_TIMEOUT` on `ring` as well: that costs a second SQE per request (and a CQE for the timer) on every request that has a deadline, and the heap is the same code as in `evented`.

### D10. Names

| Now | Proposed | Why |
|---|---|---|
| `Leaf` | `Op` | io_uring `IORING_OP_*`, tokio-uring `Op`, Zig `Io.Operation`. A leaf is a leaf of a tree, and there is no tree. |
| `Answer`, `Reply` | `Reply` (one family, indexed by the request) | Pairs with `Request`, and `Wake.Replied` already says it. |
| `Request`, `Wake`, `Step`, `Notify`, `Sleep` | same | `Notify` is tokio's. |
| `Pause` | `Yield` | `yield_now` (Rust), `yield()` (Kotlin), `Task.yield()` (Swift), `sched_yield`. `yield` is not reserved in lang.md 2.1. |
| `Stopped` | keep; add `.TimedOut` | `Cancelled`, `Failed(error)`, `TimedOut` are the guessable constructors (`ETIMEDOUT`, `ErrorKind::TimedOut`, `io_uring -ECANCELED`). The type name is taste (D12). |
| `Later`, `hold`, `Kept` | gone | |
| new `Bound(until, stop)` | `Bound` | A bound on how long. `Deadline` alone would not hold the stop; `Cancel` collides with an op name an LLM guesses for `ASYNC_CANCEL`. |
| new `Interest` | `Interest` | mio, tokio. |
| new `Poller`, `Event` | `Poller` | `Poll` is mio's but `poll(2)` is a call here. |
| `never`, `after`, `sleep_until` | | Go's `time.After` returns a channel; here `after(now, d)` is the instant at which `d` ends. |
| driver names | `evented`, `ring` (beside `inline`, `threads`) | `evented` is the word Zig uses for `Io.Evented`; `ring` is the thing, the same as the session's brief. |

`Ticket` and `n` are the driver's record (`contract.md`), not the program's.

### D11. Not proposed now, with the reason

- **Start without wait (tickets).** Overlap of CPU and I/O in one task. Needs a ticket that lives in a state (LUS2044 today) and costs a stop and a resume per submit. A second task covers it. Additive when a measured program asks.
- **Linked operations** (`IOSQE_IO_LINK`): chain "read then write" in one submission. A performance feature of one driver; the language-visible form would be a request of two operations, which is the tree again.
- **Provided buffers, registered buffers, multishot:** D7, additive.
- **A `Close` operation:** `close` on a socket does not wait.
- **Shield as a function:** it is the absence of the bell (D5).

### D12. Taste (not decided by an objective reason)

1. `Op` over `Operation`, `IoOp`. (Short, io_uring's word.)
2. `Reply` over `Completion`. `Completion` is io_uring's and libxev's word, `Reply` pairs with `Request`.
3. The type name `Stopped` for the error side. `IoError` would be more guessable but hides that a stop is not an error of the system.
4. `Yield` over `Pause`.
5. Binary heap over a wheel for the first drivers.
6. One bell per task, or a shared one with `Listen` cut by parts (D5). I chose one per task for the cost; `tasks.md` may need the other.

## 3a. The settled rules, tested against this area

The user allows arguing them where the argument is real. I tested each against what D1 to D12 need. I found no argument to change any, and I say why, so the integrator does not have to ask.

- **`await` is postfix.** Nothing here touches it. A request is awaited as `request.await` as today.
- **The checker guarantees safety only, never liveness.** Deadlines and stops do not change it: `TimedOut` and `Cancelled` are safe outcomes, not promises of timing. A bound with `never` and no stop may wait for ever, and the checker does not say otherwise. What a bound adds is a *way out that the program can write*, which the settled rule never forbade. A liveness proof would need the environment (peers, clocks) in the logic, which no proof here can have.
- **A step never holds `Blocking`.** It is what makes D3 simple: nothing that waits on a peer runs in a step, so every wait is a request that has a bound. If a step could block, a stop and a deadline could not reach it. The one cost is that a `Mutex` in a step cannot be locked (it takes `Blocking`); a short lock is a request on a bell, or the work runs in a task of its own. I do not argue against it.
- **The trace of effects lives in `Host(done)`.** Not my area. A request's system calls are the driver's, and the driver's loop appends what each step did. A reply built from a CQE adds no event of the step.

Rules of the current text that I do argue to change (each is in D1 to D8): the race in the request (D1), `Answer.Read` allowing `Cancelled` with bytes (D2), `Accepted(.Blocking)` from `Accept` (D8), `Instant` and `Duration` as pairs (D4), and "all descriptors the library opens are `.Blocking`" (D8). What each costs to change is in its section; none of them touches a settled rule.

## 4. Things I found that belong to other sessions

- **`surface.md` (await surface):** a request with tokens cannot have a builder with an equation today (LUS2001, `access'1`). A read must be written inline with all its fields at the `await`. `driver.read(...)` with the proof fields found would be the single largest gain in the text an LLM writes. Also LUS2022: no default on a run-time binder, so `bound` is written at every call. I think that is right.
- **`contract.md` (record):** D1 removes `Later` from `Driver`, `hold`, and the `Later` parameter of `Machine`, `State`, `Cell`, `Children`, `Kids`, `Asks`, `StepOf`, `Slot`, `Running`. `Ticket(inst, n, want)` keeps `n` as the slab index, which has to be a runtime value (today `n: Nat` is erased; `try_claim` needs it at run time for a ring). `submit` has no `Heap`: tables are sized at `open`.
- **`tasks.md` (tasks):** the interface I need: `TaskCell` gets `stop: Bell`; `spawn` gives the task its `Listen` and keeps the `Ring` in `Task`; a scope rings each child's bell; the mask-and-bell layout of D6 for n children. `join` must stay the only way to give the cell back. A stopped task unwinds by its own code, which may need a shielded request (`stop = .None`) to flush and close.
- **`Bell`:** an evented driver needs `Bell.waiter` to hold its doorbell. It is a `u64` today and is "where a loop that cannot wait on a word leaves its handle". No change of type, but the C functions `lus_wait_event` and `lus_wake_event` must wake a doorbell when `waiter` is set.
- **Tests that name `.Any`, `.Resume`, `.Cancel`, `Raced`:** `tasks_written_with_await`, `tasks_written_with_await_on_threads`, `tasks_on_the_inline_driver`, `tasks_on_the_threads_driver`, `std/driver.lus`, `std/inline.lus`, and the corpus and `.rir` snapshots.

## 5. Order of work

1. `system.lus`: `u64` time, `TimedOut`, `set_nonblocking`, modes on `socket_tcp` and `listen_tcp`, `Accept` gives `.NonBlocking`, `shutdown_write`. Each is independent and testable by a plain program.
2. `driver.lus`: `Op`, `Bound`, `Request`, `Reply`, the `Stopped` constructor of `Reply.Read`; `inline` performs a bounded request with `poll`. This is the change that removes `Later`, with `surface.md` and `contract.md`.
3. `io.lus`: `read_exact`, `write_all`.
4. `evented.lus` and `poller.lus`; then a server test: accept, read with a deadline, write, stop by a bell.
5. `ring.lus` and `uring.lus`; the same test.
6. Measure: bytes per task and per fd (table D9), system calls per request, and a loop of N connections against the same program in C on epoll. Only here does the heap or the wheel get decided.

## 6. Checks I ran

- `memory.size` of `Leaf` 32, `Request(Kept)` 72, `Step(Kept)` 80, `Instant` 16, `Stopped` 24, `Error` 16, `Answer(.Pause)` 32.
- A scratch module with `Op` (`Read`, `Sleep`, `Yield`), `Bound(until: u64, stop: Option(Ref(Bell)))`, `Request(op, bound)` and `Done(op)` with `Came` and `Stopped` constructors (the stopped one gives `before` back): it elaborates. `size(Request) = 48`, `size(Bound) = 16`, `size(Op) = 32`.
- `read` as a builder with an equation: LUS2001. A default `bound: Bound = never`: LUS2022.
- I did not build or run anything, and I did not touch the compiler's lowering of `Later`; D1's removal of `Later` from the `Machine` is what `surface.md` and `contract.md` must confirm against it.
