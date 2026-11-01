# Audit of the async library of Luminus: inventory and a list of cuts

Branch `research/concurrency` at 791ef0b8. Research only: no file of the repository was changed and nothing was committed. Report of `audit.md` to the integrator. Two helper reports hold the raw data:  (measurements, with the commands) and  (the Rust executors).

## 0. Summary

1. **The library is two small drivers inside the shape of a third that does not exist.** `inline` and `threads` have about 85 and 80 lines that do work out of 299 and 316. The rest of the three files (1843 lines) is the record that a loop driver (epoll, `io_uring`, an interrupt-woken queue) would need: `Loop`, `Shared`, `Ticket`, `turn`, `run`, `submit`, `try_claim`, `park`, rights. Both drivers answer them with constants. No file of `std`, `examples` or `bench` uses the library at all: only 24 test files do.
2. **The one cost on the machine is the bell.** A spawn and a join on `inline` is about 1680 retired instructions; 1440 of them (85%) are a `__ulock_wake` system call at the end of every task, with no waiter. The bell is also 16 of the 24 bytes of the smallest cell, and every program must link a 43-line C futex (16 fixtures carry the same file). The bell is redundant: a thread is already ended by `threads.join`, and `inline` has nothing to wait for.
3. **`rt` and `on` cost nothing after `clang -O2`** (measured). Their cost is source: four binders and two result fields in every function that drives, 6 of 11 header lines, and `open` and `close` in every `main`. Checking is cheap (12% of the check of `std` + `examples`, all imports counted; one async function adds 0.56 to 0.80 G instructions).
4. **Dead today:** `try_claim`, `event`, `close_event`, `run`, `turn`, `Needs`, `step_child`, four unused type names, the leaves `Pause`, `Notify`, `Cancel`, and the I/O leaves `Read`, `Write`, `Accept` (never built by a test). `Any` is a sequence on both drivers: `.Second` never runs.
5. **Proposed cuts** (6): the safe ones are 1 to 4. 5 to 7 need a decision.

| # | Cut | Library lines | Programs |
|---|---|---|---|
| 1 | Delete what has no caller | about 160 | none |
| 2 | `spawn` and `join` only: `spawn_step`, `reap` leave the API | about 100 | 7 fixtures rewritten |
| 3 | The driver writes `join`; the bell leaves the task | about 130 | 16 fixtures lose the C file; no syscall per task; 16 bytes a task |
| 4 | The seven proof binders come from `Machine` | about 45 | hand spawns shrink by 25 lines |
| 5 | No instance, handle or rights (variant 5b: partless handle) | about 230 (5b: 100) | signatures lose 4 binders; `main` loses `open`/`close` |
| 6 | A task runs from its first state on one thread: no tickets, no `park` | about 280 | one observable difference on `threads` |
| 7 | Races: no `Later`, no `hold`; `Any` is removed until a driver can race (7a) | about 150 (7b: 90) | none today; `.One(answer = ..)` goes |

All together about 1000 of 1843 lines, within a range of 800 to 1100 for the overlaps. What I would not cut is in 6.
## 1. Inventory

Scope note. `std/machine.lus` (796 lines) is the file of machine integers. It has nothing of async in it: no `Machine`, no driver, no `Later`. The async `Machine` is a record of `driver.lus`. So the inventory covers `driver.lus`, `inline.lus` and `workers.lus` (1843 lines in all), and `threads.lus` (118 lines) where it is used by `workers`.

How the columns were made.

- **Lines** are the lines of the definition, comments and blanks left out (script: `defs.py`, in the job tmp). `driver.lus` has 1228 lines, 976 of them code. `inline.lus` has 299 and 235 of code. `workers.lus` has 316 and 251 of code.
- **Proof lines** are the code lines that name an erased value, an equation, a token that no instruction moves, or a fact: `Eq`, `Filled`, `Access`, `Right`, `Ring`, `Listen`, `Fired`, `NoMask`, `Capturable`, `Objective`, `Free`, `0 T`, `.Refl`, `ghost.*`. It is a lower bound: `inst`, `part`, `thread`, `root`, `may`, `done` and `host` are ghost too, and the count does not include them. By this count `driver.lus` has 295 proof lines (30%), `inline.lus` 74 (31%) and `workers.lus` 93 (37%). Of the 250 lines of the task functions (`spawn_step`, `reap`, `spawn`, `join`), 59 are named proof and most of the rest is the same binders again, written to pass them through.
- **Uses** are counted by grep over `std`, `examples`, `bench`, `compiler/tests` (`.lus` only) and `docs/lang.md`. Names that are also common words (`open`, `join`, `run`) are counted by their qualified form (`driver.join`). The result at the head of the section: **no file of `std`, `examples` or `bench` uses `driver.lus`, `inline.lus` or `workers.lus` at all.** Only `compiler/tests` does: 24 `.lus` files with `async function`, of which 18 open a driver. There is no example of async in `examples/`.

### 1.1 `driver.lus` (1228 lines)

| Group | Items | Code lines | Proof lines | Used by |
|---|---|---|---|---|
| Bells | `Bell`, `Listen`, `Ring`, `Fired`, `make_event`, `end_event`, `wait_bell`, `ring_bell` (the two externs), `wait_event`, `wake_event` | 27 | 16 | `spawn_step` (ring), `join`, `reap` (end), `workers.work`. No program calls one. The `Notify` leaf is the only user-facing door and no test builds it. Every program that spawns needs the two C functions behind `wait_bell` and `ring_bell` linked (see 3). |
| Requests | `Free`, `unblocked`, `reblocked`, `Leaf`, `Answer`, `Request`, `Raced`, `one`, `any`, `resume`, `cancel`, `Reply`, `sleep`, `pause`, `cancelled` | 144 | 66 | The compiler names `Leaf`, `Request`, `Reply`, `Wake`. In tests: `sleep` in 17 files, `.One` and `.Sleep` everywhere; `.Any` 4 files; `.Resume` 4 files; `.Cancel` 0; `.Notify` 0; `.Pause` 0; `pause` 0; `.Accept` 0 (the grep hit is `system_sockets`, not a leaf); `.Read`/`.Write` as leaves 0 (the hit is `dekker_flags`, an atomic). Of six leaves, only `Sleep` is ever built in a test. |
| Step types and `Machine` | `Step`, `Wake`, `NoChildren`, `TaskCell`, `CellAfter`, `StepOf`, `Machine`, `step_child`, `start_machine`, `step_machine`, `Slot`, `Pending`, `Future` | 190 | 69 | All are named by `lus_elab/src/machine.rs` except `step_child` (called only by `step_machine`) and the field `Needs` of `Machine`, which the compiler always fills with `Unit` and nothing reads. |
| Rights | `rights_join`, `rights_assoc`, `rights_comm`, `rights`, `Right` | 51 | 10 | `open` (start), `share`, `merge`, `close`, and the `right`/`Handle` binder of 14 functions. `share`/`merge`: 4 test files, each calls them once, back to back, then `close`. |
| The record | `Driver` (22 fields: `Loop`, `Shared`, `Later`, `Running`, `Ticket`, `Moves`, `open`, `close`, `turn`, `park`, `finish`, `submit`, `try_claim`, `reap`, `claim`, `event`, `close_event`, `hold`) | 204 | 61 | The two drivers. `try_claim`: no caller anywhere. `event`, `close_event`: no caller in a test or in `std`. `turn`: the only caller is `run`, and no test calls `run` (0 files); both drivers answer `left = 0`. |
| Handle types | `Instance`, `Handle`, `Task` | 14 | 5 | 18 test files for `Handle`. |
| Instance functions | `open`, `close`, `share`, `merge`, `run`, `event`, `close_event` | 94 | 9 | `open`/`close`: 18 files. `share`/`merge`: 4. `run`: 0. `event`/`close_event` (the wrappers): 0. |
| Task functions | `spawn_step`, `reap`, `spawn`, `join` | 250 | 59 | `spawn`/`join`: 11 files. `spawn_step`/`reap`/`start_machine`: 7 files, all of them written before `spawn` could take an async function (hand-written steps and machines). |

### 1.2 `inline.lus` (299 lines, 235 of code, 74 proof)

| Item | Lines | What it does | Real content? |
|---|---|---|---|
| `perform_leaf` + `perform` | 60 | Performs a leaf with the blocking call of `system.lus`; a race performs the first leaf. | Yes. The only real code of the file. |
| `submit` | 7 | `perform`, then `.Ok`. | Yes. |
| `Kept`, `later`, `kept` | 8 | The leaf itself, kept for a race. | Yes, for races. |
| `open`, `close`, `turn` | 11 | A byte; the right is forgotten; `left = 0`. | No. Same text in `workers`. |
| `Finished`, `finish`, `reap`, `claim` | 79 | Wrap the result of a task that already ended, then unwrap it. | Proof plumbing: each is a type with five fields to say "ended". |
| `NoTicket`, `try_claim`, `park` | 39 | A type with no constructor, and two functions that `match ticket { }`. | Refuted. They exist because the record asks for them. 33 lines of `park` are a signature for a function that never runs. |
| `event`, `close_event` | 18 | `memory.alloc(Bell)`, `make_event`; the reverse. | Same text in `workers`. |
| `Idle`, `Nowhere` | 2 | Types `u8`. | Dead: no reference anywhere. |
| `failed`, `nowhere` | 7 | helpers. | Yes. |

Of 299 lines, about 85 do work. The rest is the record's shape.

### 1.3 `workers.lus` (316 lines, 251 of code, 93 proof)

| Item | Lines | What it does | Real content? |
|---|---|---|---|
| `work` | 45 | The loop of a worker thread: perform, step, ring at the end. | Yes. It is the second copy of the loop of `spawn_step` (see 2.3). |
| `park` | 38 | Builds a `Job`, starts a thread that runs `work`. | Yes. 18 of its lines are named proof. |
| `Job`, `Done`, `Worker`, `Waiting` | 47 | Types that carry a task to a thread and back. | Plumbing. |
| `open`, `close`, `turn`, `event`, `close_event` | 29 | Same text as `inline`. | No. |
| `submit` | 6 | Gives every request back as a ticket (`.Error(ticket)`), `n = 0`. | The one line that makes `threads` different from `inline`. |
| `try_claim` | 5 | `.Error(ticket)`. | Dead (no caller). |
| `finish`, `reap`, `claim` | 74 | Unwrap `Ended`, join the thread. `reap` and `claim` differ in one line. | Duplicate pair. |
| `Loop`, `Shared` | 2 | `u8`. | Dead: the record takes the type from `open`. |

Exactly equal text between the two drivers: `open`, `close`, `turn`, `event`, `close_event`, `nowhere`, the `hold` lambda. Equal but for one constructor name: `finish`. Together about 45 lines, written twice, and `reap`/`claim` again twice inside each driver.

### 1.4 What the compiler names

`lus_elab/src/machine.rs` (6666 lines) names these paths of `std.driver`: `Machine`, `Future` (and its constructor `Pending`), `Slot`, `Request`, `Reply`, `Leaf`, `Wake`, `StepOf`, `TaskCell`, `start_machine`, `step_machine`. A cut of any of these needs a change of the compiler. Nothing else of `driver.lus` is named by it. So the cuts below are free of the compiler, except the ones that say so.
## 2. What the audit finds

### 2.1 What nothing uses

| Item | Where | Lines | Evidence |
|---|---|---|---|
| `try_claim` (field, and its body in both drivers) | `driver.lus:713`, `inline.lus:169`, `workers.lus:169` | 30 | No caller in any file. `lang.md` 4.11 names it once. |
| The index `n: Nat` of `Ticket`, and `NoTicket`'s use of it | record, `submit`, `park` | 6 | Only `try_claim` and `park` read a ticket; `threads` always gives `n = 0`. |
| `event`, `close_event`, as fields and as wrappers | `driver.lus:797,804,1200,1214`, both drivers | 85 | 0 callers in `std`, `examples`, tests. The two bodies are equal in both drivers and only call `memory.alloc(Bell)` and `make_event`, which are public. |
| `run`, and the `turn` it calls | `driver.lus:899`, both drivers | 29 | 0 callers. Both `turn`s answer `left = 0`. A driver whose tasks end inside `spawn` has nothing to turn. |
| The field `Needs` of `Machine` | `driver.lus:378`, `machine.rs:6471` | 3 | The compiler writes `Unit`; nothing reads it. |
| `Idle`, `Nowhere` (`inline`), `Loop`, `Shared` (`workers`) | the two files | 4 | No reference. |
| `pause`, the leaf `.Pause` | `driver.lus:238` | 7 | 0 callers. (The leaf is how a task yields; keep it, or cut it with cut 7.) |
| `.Cancel` and `cancelled` | `driver.lus:245`, `inline.lus` | 20 | 0 test files. |
| `Notify` leaf and the bell as a request | `driver.lus:136` | 10 | 0 test files. On `inline` it can only return at once or block the one thread for ever. |
| `Accept`, `Read`, `Write` leaves, and `Free`, `unblocked`, `reblocked` | `driver.lus` | 120 | No test builds one. They are the wrapped half of `system.lus` and are written, not run. (Cut only if `requests.md` decides so; they are the leaves an I/O program would use.) |
| `step_child` | `driver.lus:412` | 32 | One caller, `step_machine`, which is the only name the compiler uses. |
| `spawn_step`, `reap`, `start_machine` as public API | `driver.lus` | 150 | Only the 7 fixtures written before `spawn` could take a future. No example, no `std` file. |
| `share`, `merge` | `driver.lus:882` | 13 | 4 fixtures, each shares then merges at once. No program holds two handles. |

The first six rows are pure deletions with no change of behaviour: about 160 lines. With `step_child`, `pause`, `.Cancel` and `Notify` it is about 225. Nothing that a program runs today is lost.

### 2.2 What two things do that one could

1. **Three ways to end a task.** `join` waits on the task's bell and then calls `D.claim`. `reap` calls `D.reap`. `claim` and `reap` are the same function in each driver (`workers.lus:235` and `:268` differ by one line; `inline.lus:228` and `:254` likewise). On `threads` both end in `threads.join`, which waits for the thread to end. So on `threads` the task is waited on twice, by the bell and by the thread. On `inline` nothing is waited on, and `join` still calls the C futex. The doc says `reap` "claims a task that has ended without waiting", but on `threads` it blocks on the thread. One `join`, written by the driver, does all of it.
2. **Two step loops.** `spawn_step` (`driver.lus:930`, 94 lines) and `work` (`workers.lus:97`, 45 lines) are the same loop: step, `match next`, on `.Done` ring the bell and give the result, on `.Wait` answer the request and go again. The one difference is who answers: `D.submit`, or `perform`.
3. **`Instance` and `Handle`.** A handle is an address and a right. An instance is a state of the loop. Both are one byte in both drivers and nothing reads either. A program must pass both through every call.
4. **`spawn_step` and `spawn`.** `spawn` takes a future apart, writes the cell and calls `spawn_step` with 28 binders. The step is the only input that differs.
5. **Two words for a reply.** `Answer(leaf)` and `Reply(want)`; `One(leaf, answer)` wraps an `Answer`. A program that awaits one sleep writes `.One(answer = .Sleep(result = slept))`. Three constructors to reach a `Result`.

### 2.3 What the two drivers duplicate and could share

| Duplicated | Size | Share by |
|---|---|---|
| `open`, `close`, `turn`, `event`, `close_event`, `nowhere`, the `hold` lambda, `Kept` | 45 lines each | Leave them out of the record (cuts 1, 5 and 6). Nothing then needs a copy. |
| `finish`, `reap`, `claim` of both drivers | 30 + 58 | One `join` (cut 3). |
| `spawn_step` / `work` | 94 + 45 | One loop (cut 6). |
| The `Kept` type: `workers` imports `Kept` from `inline` | – | Both drivers use the same `Later`. The field `Later` has never taken a second value (cut 7). |

### 2.4 A lemma or wrapper that a better rule would make unnecessary

| Item | Rule that removes it |
|---|---|
| `plain: NoMask(S)`, `gives: NoMask(T(first))`, `slots: NoMask(C)`, `holds: function ... NoMask(Kids(at, state))`, `moves: Moves(S)`, `capturable`, `args_capturable` (seven binders of `spawn`, five of them also of `spawn_step` and of `park` in the record and in both drivers) | `lang.md` 2.5 says what a stop cannot keep (LUS2044). Add to that list: a `Mask` or an `Opened` in the state, the arguments, the result or the kids. The compiler then proves `NoMask` once for each `Machine` (as four erased fields of the record, decided where the machine is concrete), and `spawn` reads them from `F`. `threads.park` asks them only to pass `plain` to `threads.spawn` for its `Job`. On `inline` all of them are dead, since `park` is refuted. About 45 lines of binders, and 25 lines in every hand-written spawn of a fixture. |
| `unblocked`, `reblocked`, `free: Free(waits)` in two leaves and two answers | `lang.md` 4.2: `May(waits)` is `Unit` at `.Never` and `.NonBlocking`. A leaf that holds `waits` as a value could say `waits: Quiet`, with `Quiet = .Never or .NonBlocking`, and the two conversions go. It touches `system.lus` (`Open(file, waits)`). About 40 lines. Take this only if `requests.md` keeps the I/O leaves. |
| The `Bell` as the end of every task: `ended: Bell`, `Ring`, `Listen`, `Fired`, `wake_event`, `wait_event`, `end_event` in `spawn_step`, `spawn`, `join`, `reap`, `finish`, `park`, `Finished`, `Job`, `Done`, `Worker`, `work` | A `join` that the driver writes. A thread is already ended by `threads.join`, and `inline` has nothing to wait for. See cut 3. About 120 lines, 16 bytes per task, and a futex call per task end. |
| `rights_assoc`, `rights_comm` and the `Law` of `rights` | `arc.lus` already holds `Handle(id, part)` with halves and sums by hand. A `Frac` law in `ghost.lus` would serve both. This adds a helper, so it is listed here and not proposed. The lemmas are needed only because a handle can be shared, and nothing shares one (cut 5). |
| The state of `inline` is a byte (`rt: u8`, `at: Ref(u8)`) | The rationale says `Unit` has class `0` and `Loop` counts as `1`. A rule in `lang.md` that a field of kind `Type` takes a type of class `*` of no fields, with no byte and no register, removes both values from every program. Needed only if cut 5 is refused. |
| A cell of `TaskCell(T, first, C)` that carries `C: Type = NoChildren` | Not a lemma, but a default that every async function with no child spells out as `Cell(Kept, .Args, f.start(Kept, .Args))`. See 3. |

### 2.5 A type or binder that only carries a proof to one place

| Item | Carried to | Note |
|---|---|---|
| `fresh: Eq(Asks(first), .None)` | the `.Start` of the first `Wake` | A fact of the machine (`Asks(start) = .None`), passed as a binder on every spawn and found by search. It could be a field of `Machine`. |
| `asks: Eq(Asks(current), .Some(value = want))` | the `.Replied` that the step reads | It says "the reply is to what was asked". It is one equation, forwarded through 9 places (`CellAfter`, `Job`, `park` in the record and in both drivers, `work`, `spawn_step`, `Wake`). It is needed while a step reads the reply by its index; noted, not proposed. |
| `word: Access(cell.ended.ref, .Bell(count = 0, waiter = 0))` | `spawn_step` | Gone with the bell. Fixtures that hand-write a spawn write `mut cell.ended = .Bell(count = 0, waiter = 0)` too. |
| `Task.listen: Listen(at.ended.ref)` | `join` | Gone with the bell. |
| `Running` (per driver: `Finished`, `Worker`) | `join` | Needed: it is what the driver keeps of a task. After cut 3 it is the one thing the record keeps per task. |
| `Pending` and `Future.same` | `spawn` | Needed (the future is linear so it is not dropped; settled by LUS4001). |
| `filled: Filled(state)` | `StepOf`, `CellAfter`, `begin`, `park`, `Job` | The rationale (4.11) says why it is needed. It is carried through 11 signatures; it could be a field of the `TaskCell` access (`Access(at.state.ref, .Init(state))` could imply it). That is a change of `Access`, so only noted. |

### 2.6 What the record asks of a driver that no driver uses

Both drivers are, in effect, one function `perform` and a way to put a task on a thread. All else in `Driver` is the shape of a third driver, the loop driver (epoll, `io_uring`, an interrupt-woken queue on a small chip), which does not exist and that nothing in `std`, `examples` or `bench` needs. For that driver the record has `Loop`, `Shared`, `Ticket`, `turn`, `submit` with a ticket, `park`, `try_claim`, `Running` and rights. Today they cost: the 22 fields; the 28-binder signatures; four binders in every program function; two values (`rt`, `on`) in every call; `open` and `close` in every `main`; and a large part of the 1843 lines (6 gives the count). `CLAUDE.md` says to reason from every use of the language, not only from `std`. The loop driver is a real use (embassy is one). The point is that the first loop driver will know what it needs; the record that exists was written before it and has already two dead fields (`try_claim`, `event`). The choice is in cuts 5 and 6.
## 3. What a program writes to use a driver

Source: the fixtures `tasks_written_with_await` (inline) and `tasks_written_with_await_on_threads`, `a_task_holds_an_open_file` (threads). No `examples/` file uses async. `N` marks noise that an LLM would not guess. `G` marks a name or shape it guesses at once.

### 3.1 One task, on `inline`, from `open` to `close`

```
(Event, Host, Blocking, Exited, exit, puts, open_heap, close_heap) = std.effects;   // host plumbing, outside this audit
(Ref, Access, Heap) = std.memory;
(Name) = std.ghost;                              // N  a ghost name, for `inst`
(ThreadId, Mask) = std.invariant;                // N  `thread` and `root`
(Instance, Handle) = std.driver;                 // N  two types that hold one byte and one address
(Duration) = std.system;
(inline, Kept) = std.inline;                     // G inline;  N Kept
memory = std.memory;
driver = std.driver;

naps = async function -> u64 {                // G
    .One(answer = .Sleep(result = slept)) =      // N  three constructors to reach one Result
        driver.sleep(duration = short).await;    // G sleep, await
    match slept { .Ok { ... } .Error { ... } };
    2
};

sleep_twice = function (                         // N  eleven lines of header, one function of the program
    inst: Name,                                  // N
    thread: ThreadId,                            // N
    rt: Instance(inline, inst, thread),          // N  the driver's name is in every signature
    on: Handle(inline, inst, 1),                 // N  `1` is the whole right
    root: Mask(thread, .Top),                    // host plumbing
    may: Blocking, heap: Heap, done: List(Event), host: Host(done),
) -> Result((rt: Instance(inline, inst, thread), on: Handle(inline, inst, 1), root: Mask(thread, .Top),
             may: Blocking, heap: Heap, host: Host(append(_, done))), Exited) {
    .Some(value = (at = sleeper)) =
        memory.alloc(T = naps.Cell(Kept, .Args, naps.start(Kept, .Args))).made else {   // N  Kept, .Args, .start, .Cell
        .None { .Error(reason = exit(status = 1)) }
    };
    .Ok(value = (rt = spawned, on = handed, task = napped)) =                            // N  a new name for rt and on at every call
        driver.spawn(fut = naps(), at = sleeper, rt, on) else { .Error(reason) { .Error(reason) } };  // G spawn, fut, at
    .Ok(value = (on = reaped)) =
        driver.join(at = sleeper, on = handed, task = napped) else { .Error(reason) { .Error(reason) } };  // G join
    match sleeper.result == 2 { .Yes { ... } .No { ... } };                              // G the result is in the cell
    memory.free(at = sleeper);                                                           // G
    .Ok(value = (rt = spawned, on = reaped))
};

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    open_heap();
    .Some(value = (rt = here, on = handle)) = driver.open(D = inline).made else {        // N  `D = inline`, `.made`, `rt`, `on`
        .None { .Error(reason = exit(status = 1)) }
    };
    .Ok(value = (rt = once, on = first)) = sleep_twice(rt = here, on = handle) else { .Error(reason) { .Error(reason) } };
    driver.close(rt = once, on = first);                                                 // G close
    close_heap();
    .Ok(value = { })
};
```

Plus, to link at all: a C file of 43 lines (`lus_wait_event`, `lus_wake_event`: a futex and an `__ulock`, two `#if`s). **16 of the 25 fixtures that have a C file carry the same file, byte for byte.** `join` and `spawn` call it for the bell of the task, also on `inline`, where nothing waits. An LLM cannot be expected to write it, and a program that never makes a bell by hand should not need it. This is the largest single noise.

Count for one task: 9 import lines, 3 lines for the task, 11 of header and 17 of body for the function that drives it, 8 lines of `main`. About 48 lines, of which an LLM needs five: allocate, spawn, join, read, free. About 30 are noise (the header, `Kept`, the renamed `rt` and `on`, `open` and `close`, and the C file).

### 3.2 The same task on `threads`

Change `(inline, Kept) = std.inline` to `(Kept) = std.inline; (threads) = std.workers;` and every `inline` to `threads`: in `Instance(...)`, in `Handle(...)`, and `D = threads`. Nothing else changes, as `lang.md` 4.11 says. Notes:

- **N** The program names `std.inline` to get `Kept` even on `threads`. `Kept` belongs to neither driver; both use it as their `Later`.
- **N** The signature of every function names the driver. To change the driver one edits every header. The two fixtures `tasks_on_the_inline_driver` and `tasks_on_the_threads_driver` are 288 and 292 lines that differ in the word `inline` and `threads`. No fixture writes `D: const Driver`, so the generic form (the point of a const `Driver`) has no user.
- **N** A token among the arguments (an `Open`) must be objective on `threads` and need not be on `inline`. The error that says so is the `Moves` binder of `spawn`, which no program writes; it is inferred.
- The task of `threads` runs its first step on the thread that spawns, and goes to a thread of its own at its first wait.

### 3.3 With a hand-written spawn (the 7 fixtures)

These write `driver.start_machine`, `mut cell.state = begun`, `mut cell.ended = .Bell(count = 0, waiter = 0)`, then `spawn_step` with 24 binders, among them seven proofs (`fresh`, `plain`, `moves`, `capturable`, `gives`, `slots`, `holds`), and end with `driver.reap(...)`, then `.Ok = ended else {...}`. The 31 lines of `spawn_on_inline` in `a_task_sleeps_in_a_loop` are one copy of this. It is the worst surface in the library and no `async function` needs it: `spawn` does the same in one line.

### 3.4 What the program writes to wait on two things

```
.Any(raced) = .Any(first = .Sleep(duration = short), second = .Sleep(duration = long)).await;
match raced {
    .First(reply = .Sleep(result = came), rest) { ... .Resume(answer = .Sleep(result = slept)) = .Resume(rest).await; ... }
    .Second(reply = .Sleep(result = came), rest) { ... }
}
```

**N** `.Any`, `.First`/`.Second`, `rest`, `.Resume(rest)`, `.One`, `answer`, `reply`: seven words an LLM does not guess for "wait on whichever comes first" (it guesses `select`, `race` or `timeout`). And on both drivers the `.Second` branch never runs (the first leaf is performed, the second is kept): the program is two sequential waits.

### 3.5 Names

| Name | Guessable? | Note |
|---|---|---|
| `Driver`, `spawn`, `join`, `open`, `close`, `sleep`, `await`, `async`, `Future`, `inline`, `threads`, `Task` | yes | Tokio, Rust, JS. |
| `Handle` | partly | In Rust a `JoinHandle` is the task's; here it is the instance's, and the task's is `Task`. |
| `Instance` | partly | Not a word an LLM brings for "the loop of a driver". It holds a byte. |
| `Kept`, `Later`, `hold`, `Moves`, `Asks`, `Kids`, `Running`, `Leaf` | no | Invented. `Kept` has no meaning outside the file; `Leaf` is a request of one operation (Rust: `Poll`, Go: `op`). |
| `Bell`, `Listen`, `Ring`, `Fired` | no | `Event`/`Notify`/`Signal` would be guessed. `Bell` also names `event` and `make_event` for the same thing: three words for one. |
| `Pending` | wrong | In Rust `Poll::Pending` means "not ready". Here `Pending(F)` means "the future has not run". An LLM that knows Rust reads it the other way. |
| `park` | wrong | `thread::park` blocks the thread. Here it hands the task to a thread. |
| `reap`, `claim`, `finish`, `Answer` vs `Reply` | no | `reap` and `claim` and `join` are one act. `Answer` and `Reply` are one word twice. |
| `.One`, `.Any`, `.Resume`, `.Cancel`, `Raced`, `.First`, `.Second` | partly | `Cancel` yes. `Any` is `select`; `One` has no meaning outside the sum. |
## 4. What it costs today

Machine: arm64 Apple, Apple clang 21. The numbers are for this machine only. Full tables and the commands are in the helper report . `lus build --emit-ir` writes the IR before optimisation; `clang -O2` runs after. Three views were counted: pre-O2 (what the code says), O2 (what runs) and NI (O2 with `noinline`, to see a function's own cost).

### 4.1 Bytes of state

| Type | Bytes | Note |
|---|---|---|
| `TaskCell`, a task that never waits | 24 | result 8 + `Bell` 16 |
| `TaskCell`, one `pause` or `sleep` or a race | 32 | state 8 (a tag) + result 8 + bell 16 |
| `TaskCell` of a parent with one child | 56 or 64 | its own 32 + the child's whole cell as a `Slot` |
| `Bell` | 16 | `count`, `waiter`. `waiter` is never read by the C file. |
| `Leaf` | 32 | |
| `Request`, `Reply` | 72 | the same for every index: the layout does not follow it |
| `Wake`, `Step` | 80 | tag + `Reply` / `Request`. A `Wake` is 80 bytes where the reply of a `.Pause` is a `Unit`. |
| `Future` | 0 | plus the arguments |
| `Instance`, `Loop`, `Shared` | 1 each | |
| `Handle` | 8 | an address |
| `Task` on `inline` | 0 | all tokens |
| `Task` on `threads` (`Worker`) | 96 | `Started` or `Unstarted(Job)` or `Ended`, in one sum |
| `Waiting` / `Job` / thread start block | 72 / 88 / 104 | only when a task parks |

The bell is 16 of the 24 bytes of the smallest cell and 16 bytes of every child `Slot`. Rust: embassy's header is 16 bytes (32 on a 64-bit target), async-task's 32 to 40.

### 4.2 Instructions

| Program | `inline` O2 asm | `threads` O2 asm |
|---|---|---|
| `open` + `close` | 2 | 2 |
| a task with no await | 34 | 34 |
| one `pause` await | 35 | 649 |
| one child await | 37 | 686 |
| two `pause` awaits | 355 | 665 |
| a race | 562 | 1047 |

- **`open` and `close` are free after `clang -O2`.** `rt` (`u8`) and `on` (`Ref(u8)`) are carried by seven functions in the emitted IR, in `{i8, ptr}` structs and phis. `clang -O2` folds `rt` to 0 and `on` to the static byte, `close` is empty, and nothing ever stores to the byte. Even with no inlining, dead-argument removal drops them (`spawn` is 2 instructions). So `Instance` and `Handle` cost source, IR and checker time, and no instruction.
- **A task that does not wait folds away entirely**, on both drivers: what is left is `malloc`, two stores to the bell, the two bell calls, the result and `free`. One `pause` on `inline` folds too (35). The fold is a result of a whole program the optimiser can see through. A step that hands up a leaf with a runtime reply keeps `spawn_step` (64), the step (39 to 148), `submit` (24), `perform` (115) and `perform_leaf` (72 to 138).
- **On `threads`, a task that parks costs about 92,600 retired instructions (11.5 µs)**: `pthread_create`, the worker loop, `pthread_join` and the bell. The code that is ours is `spawn_step` 200, `park` 157, `work` 56, `thread_entry` 143, `submit` 94.
- **Monomorphisation.** `spawn`, `join`, `spawn_step`, `park`, `work`, `claim` are instantiated once per task type: two tasks give two `spawn_step` (64 each on `inline`, 234 on `threads`) and two `park` (157). `submit`, `perform`, `perform_leaf` exist once.
- **Calls through a pointer.** The step is called through a pointer in `spawn_step` and `work` before O2. After O2: none on `inline`; two on `threads` (the step in the worker loop, and the closure in `thread_entry`). The `Driver` record itself is direct, as designed.
- **Dead code that O2 keeps.** `last_os_error` (130 instructions, an errno table) stays in every program that can sleep or read. `perform_leaf` (138), with `accept`, `read`, `write`, `poll`, `nanosleep`, stays in every `threads` program that parks a task, whatever it awaits, because the worker performs requests of any kind: 268 of the 649 instructions of one `pause` on `threads`, and 2688 of its bytes of code. Before O2, the smallest program has 1179 IR instructions in 40 functions on `inline` (2255 in 44 on `threads`) and about 1000 are the I/O surface that it cannot reach.

### 4.3 Where the cost is

| Cost | Size | Cut |
|---|---|---|
| The `__ulock_wake` system call in `lus_wake_event`, at the end of every task, with no waiter | **1440 of 1680 retired instructions** (85%) of one spawn and join on `inline`. Without it: about 15 instructions over `malloc` and `free` (228). | 3 |
| The bell in the cell | 16 bytes a task, 16 a `Slot` | 3 |
| `join` on `inline` still calls `lus_wait_event` (3 instructions) for a bell that has rung | small | 3 |
| Thread creation on `threads` | 92,600 instructions a parked task | not the library's; a pool would be a feature |
| `perform_leaf` + `last_os_error` in every program that waits | 268 instructions, 2.7 to 4.3 KB of code | the leaves are `requests.md`'s |
| Per-task copies of `spawn_step`, `park`, `work` | 64 to 234 instructions each | 6 (one loop) |
| Ticket protocol on `threads` | `submit` 94, `park` 157, `claim` 19, a 96-byte `Worker` passed by value | 6 |

On the machine the library is cheap except for one thing, the bell's system call. The rest of the weight is source and checker time.

### 4.4 The checker

`compiler/bench.sh` was not run: it starts with `cargo build --release` and writes `target/bench/now` in the repository, and it checks `std` and `examples` as one run, so it cannot isolate the async files. The same measure was taken by hand (`/usr/bin/time -l` around `lus check --timings`, lowest of three).

| Run | Instructions | Time | Statements |
|---|---|---|---|
| `std` + `examples` (what `bench.sh` checks) | 103.5 G | 4.28 s | 8530 |
| the dependencies of `driver.lus` alone | 5.07 G | 0.25 s | 3670 |
| + `std/driver.lus` | 7.85 G | 0.37 s | 4062 |
| `std/inline.lus` (with driver) | 8.40 G | 0.38 s | 4169 |
| `std/workers.lus` (with inline, threads, driver) | 12.61 G | 0.57 s | 4328 |
| the fixture on `inline` / on `threads` | 12.11 G / 16.39 G | 0.59 s / 0.78 s | 4872 / 5031 |

Marginal cost: `driver.lus` 2.78 G (126 ms, 392 statements), `inline.lus` 0.55 G (107 statements), `workers.lus` 4.17 G (144 statements, about five times `inline.lus` per statement: more unfoldings), one async function 0.56 G (one await) to 0.80 G (a race). The async files with their imports are 12.6 G of 103.5 G (12%), of which 5.07 G is dependencies that the rest of `std` needs. In every row the time is elaboration ("types and holes"); the kernel is 4 to 10% of it. So the library is cheap to check, and the cost that grows is per async function (126 to 175 statements, 12 to 17 thousand unfoldings each).

Cuts 1 to 6 remove a large part of the statements of the three files. The cost per statement is not flat (`workers.lus` is five times `inline.lus`), so no figure is given: it has to be measured after the cuts.
## 5. Comparison with the Rust executors

Helper report  has the full study: versions embassy-executor 0.10.0, async-executor 1.14.0, async-task 4.7.1, pollster 1.0.1, futures-lite 2.6.1, the Async Book executor. Counts are `src/` only, with no tests, cut at `#[cfg(test)]`, by a script (no `tokei` here). Rust byte sizes are computed by hand.

| | Lines | Code lines | `unsafe` | Per task, beyond the future | Spawn and wait for a result |
|---|---|---|---|---|---|
| **Luminus** (3 files) | 1843 | 1479 | 0 (2 `extern`, 43 lines of C) | `Bell` 16 | 5 calls and 13 threaded parameters |
| embassy-executor, all `src/` | 2988 | 1714 | 103 | header 16 (32 on 64-bit), 40 or 80 with timers | cannot: a task returns `()`; a `Signal` carries the result |
| embassy `raw/` only | 1011 | 539 | 49 | | |
| async-task + async-executor | 4489 | 2052 | 69 | header 32 to 40, an `Arc`, a slab entry | `let t = ex.spawn(f); block_on(ex.run(t))` |
| Async Book executor (no join) | 108 | 62 | 0 | an `Arc<Task>`, a boxed future | no result |
| pollster (`block_on` only) | 86 | 50 | 0 | none | `block_on(f)` |

About 300 of the 1843 Luminus lines have a runtime body. The rest are types, signatures and ghost state. In total lines Luminus is smaller than embassy-executor with its platforms and than async-task plus async-executor, but larger than embassy's `raw/` (1011) and the floors. Per task it ties with embassy's header (16 bytes) and has no heap. The Rust executors do not contain the state-machine transform (rustc) or `Future`, `Waker`, `Pin` (core), and Luminus carries the types of the transform in `driver.lus` (`Machine`, `StepOf`, `TaskCell`, `Slot`, about 260 lines). So the line counts do not compare like for like.

Why each difference exists (P a proof Luminus carries that they do not; F a feature they have that Luminus lacks; C plain complexity):

| Difference | Kind | Reason |
|---|---|---|
| `driver.lus` is 1228 lines and about 300 of the 1843 are runtime | P | `rights` (66 lines), `Handle`, `Fired`, `Free`, `Filled`, `NoMask`, `Capturable`, `Eq(Asks(..))` in every signature. Embassy has `unsafe` contracts in comments. |
| `Leaf`, `Answer`, `Reply` (about 180 lines) | P and C | A read's reply gives back the buffer's `Access`. A `Waker` carries nothing. The indexed families that give one layout are cost of Luminus. |
| embassy: 7 platform files, 3 state files, 1600 lines of time | F | Interrupts, `no_std` targets, timer queue. Luminus targets none. |
| async-task + async-executor: 4489 lines | F | Work stealing, cancellation, panic capture, `Send` and `!Send` pair, static variants. |
| Per task 16 bytes against 16 to 80 | P and F | No state word, queue link, vtable, executor pointer or waker, since the type tracks the states and no driver has a queue. Luminus has the bell because `join` waits on something (cut 3 removes it). |
| `Driver` has 18 fields | C | Eleven functions for a ticket protocol that neither driver uses beyond constants. |
| No cancel, no detach, no panic capture | F and P | Cancel on drop needs `Drop`, which Luminus has none of. A dropped task would leak its cell and tokens (LUS4001). |
| 5 calls and 13 threaded parameters | P | `rt`, `on`, `root`, `may`, `heap`, `host` are states the checker needs to see go in and out. Of these, `rt` and `on` are the driver's and are in cut 5. |

What the Rust libraries leave out and Luminus has: a wait as typed data the driver performs, a task handle that cannot be dropped, a result slot and child slots with ownership per state, no heap taken by the library, and a checked trace. These are the reasons not to copy their size.

What they do with one mechanism where Luminus uses two or more, which is where the cuts are:

| Rust | Luminus |
|---|---|
| One `Waker` for timers, I/O, join, channels | `Request`/`Reply` and the futex `Bell`, joined by the leaf `Notify` (cut 3) |
| `Task<T>` is a future: one path to completion | `finish`, `join`, `reap`, `claim` and a `Fired` witness (cuts 2, 3) |
| One wake-and-poll loop | `submit`, `try_claim`, `park`, `turn`, `Ticket` (cuts 1, 6) |
| A race is a combinator over two futures | `Any`, `Raced`, `Resume`, `Cancel`, `Later`, `hold` (cut 7) |
| Executor and LocalExecutor, `Spawner` and `SendSpawner` | One field `Moves` (Luminus is the shorter here; keep) |

Two facts from the study. Neither driver uses the loop half of the record: `Loop` is a `u8`, `turn` answers `left = 0`, `try_claim` is refuted or returns its ticket, and `run` has no caller. And `Any(Sleep, Read)` is not a timeout today, because the first leaf is performed and the second kept, and sleep is a blocking `nanosleep`.
## 6. Cuts and folds

Order is from safe to a decision of the user. Line counts are of the three files, comments included, and are estimates from the spans in 1; they overlap a little, so the total at the end is a range. "Programs" means the 24 `.lus` files of `compiler/tests` that use async: there is no other program. Every cut that changes a `std` file also changes `compiler/tests/corpus/{driver,inline,workers}.ast` and the `.rir`/`.c` snapshots of the fixtures (`LUS_BLESS=1`).

### Cut 1. Delete what has no caller (no rule changes)

- **Removes.** `try_claim` (field and both bodies), the index `n` of `Ticket`, `event` and `close_event` (fields, wrappers, four bodies), the field `Needs` of `Machine` (and `machine.rs:6471`), `Idle`, `Nowhere`, `Loop`, `Shared` of the drivers, `step_child` (fold into `step_machine`). About 160 lines.
- **Keeps possible.** All of it. A bell is made with `memory.alloc(Bell)` and `make_event`, which stay public. `step_machine` stays, which is what the compiler names.
- **Breaks.** Nothing in a program. `compiler/tests/corpus` snapshots.
- **Rule touched.** `lang.md` 4.11: two bullets of "The record of a driver" (`try_claim`; `event`, `close_event`), one of `Machine` (`Needs`), and the sentence on `try_claim`.

### Cut 2. One way to start a task: `spawn`; one way to end it: `join`

- **Removes.** `spawn_step` as a public name (its body becomes the loop of `spawn`), `reap`, and the use of `start_machine` by a program. About 100 lines of library, and about 250 of the 7 fixtures that hand-write a spawn (`spawn_on_inline` alone is 31 lines).
- **Keeps possible.** A hand-written machine: `Machine` is a record, a program may build one and give its future to `spawn`. The `StepOf` contract stays tested, by a fixture that builds a `Machine` by hand once.
- **Breaks.** The 7 fixtures (`tasks_on_the_*_driver`, `a_child_*`, `a_parent_*`, `a_state_keeps_*`, `a_task_sleeps_in_a_loop`) are rewritten on `spawn` and `join`.
- **Rule touched.** `lang.md` 4.11, "Spawning and joining" and "The loop of a driver" ("`spawn_step` runs a task's steps..." becomes `spawn`); rationale 4.11, the entries "A program spawns an async function by its future" (its rejected `spawn_step` form) and "A driver's loops are plain functions".

### Cut 3. The driver writes `join`; the bell leaves the task

- **Removes.** The field `ended: Bell` of `TaskCell` (16 bytes a task), `Ring`/`Listen`/`Fired` from `Task`, `Finished`, `Job`, `Done`, `Worker`, `park`, `finish`, `work`; the fields `reap` and `claim` (one `join` takes their place: for `inline` it unwraps, for `threads` it is `threads.join`); the `wait_event` in `join`, the `wake_event` at the end of every task, and the C file that every program must link. About 130 lines beyond cuts 1 and 2.
- **Keeps possible.** The bell itself as a program's primitive (`Bell`, `Listen`, `Ring`, `make_event`, `wait_event`, `wake_event`, and the leaf `Notify`). Waiting for a task on any thread: `threads.join` is a `pthread_join`, which orders the result as the bell did. A future loop driver writes its own `join`, with a bell or a futex of its own.
- **Breaks.** The 16 fixtures with the same C file lose it (a program that uses `Notify` still links it). `spawn_step` fixtures already gone by cut 2.
- **Rule touched.** `lang.md` 4.11, "Bells" (the first sentence, "A task's bell...") and "Spawning and joining" (`join` "waits for the task to end, on its bell"); the field `ended` of `TaskCell`. Rationale 4.11: the bell stays as an entry of its own.
- **Why it is right for the low level.** Measured (4.3): on `inline` a spawn and a join cost about 1680 retired instructions, and 1440 of them (85%) are the one `__ulock_wake` system call that `lus_wake_event` makes at every task end, with no waiter. The rest is about 15 instructions over `malloc` and `free`. The bell is also 16 of the 24 bytes of the smallest cell, and 16 bytes of every child `Slot`. The doc says `reap` claims "without waiting"; on `threads` it waits for the thread. The code and the doc disagree, and this cut makes the doc true.

### Cut 4. The seven proof binders of `spawn` come from the machine

- **Removes.** `plain`, `gives`, `slots`, `holds`, `moves` (a fact of the driver at the machine's state), `capturable` and `args_capturable` as binders of `spawn`, and of `park` in the record and in both drivers. About 45 lines, and 25 lines in every hand-written spawn.
- **Keeps possible.** All. The fact is decided once, at the async function, where the types are concrete.
- **Breaks.** A `Machine` written by hand supplies four more fields. The compiler: `machine.rs` emits them (about the size of `Needs`). Not free, but it is where the facts are decided today, in each caller.
- **Rule touched.** `lang.md` 2.5 "What a stop cannot keep" (LUS2044): add "a `Mask` or an `Opened` in the state, the arguments, the result or a slot". 4.11 "The record of a driver" (the binders of `park`). Rationale 4.11, "`Capturable(Args)` is the step's, not the machine's".

### Cut 5. No instance, no handle, no rights (decision for the user)

- **Removes.** `Instance`, `Handle`, `Right`, the ghost `rights` law with its two lemmas, `share`, `merge`, `open`, `close`, `run`, `turn`, `Loop`, `Shared`, and the `inst`, `thread`, `rt`, `on` binders and the `rt` and `on` results of `spawn`, `join` and of every function of a program that drives. About 230 lines of library. In every such function: four binders and two result fields, 6 of the 11 header lines. In `main`: `open`, `close`. At run time: nothing is saved after `clang -O2` (measured, 4.2: `rt` and `on` fold to constants and `close` is empty); the cost is in the emitted IR (seven functions carry them, with `insertvalue` chains and phis), in the source, and in the checker. In the 18 fixtures that open a driver: about 12 lines each.
- **Keeps possible.** Both drivers whole. The program says `driver.spawn(D = inline, fut, at)` or takes `D: const Driver`, as the const record intends.
- **Breaks.** The 18 fixtures, 4 of them tests of `share` and `merge`. `lang.md` 4.9 if it uses `rights` as its example. A loop driver, which needs a state and a way for several threads to reach it, would bring an instance back with it. That is why this is a decision and not a deletion. The first loop driver will know the shape (`Instance` with `Loop`, a `Handle` with parts as `arc.lus` has), and a record written for it will have no dead fields.
- **Variant 5b.** Keep one linear, partless `Handle(D, inst)` that `open` gives and `close` takes, drop `rights`, `share`, `merge`, `run`, `turn`. About 100 lines and no change to the signature of programs.
- **Rule touched.** `lang.md` 4.11 "Rights and handles" and "The record" (`Loop`, `Shared`, `open`, `close`, `turn`); rationale 4.11 "The right to use an instance is a ghost piece over parts" and "`inline`'s loop state is a byte". The rule of `CLAUDE.md` "a proof feature is welcome only if it erases to zero" is met in the end, by the optimiser, not by the language: in the emitted IR `Instance` and `Handle` are a byte and an address that every call carries. So the case for this cut is the surface and the checker, not the machine.

### Cut 6. A task runs from its first state on one thread (decision for the user, owner `contract.md`)

- **Removes.** The ticket protocol: `Ticket`, `submit` (as a record field; `inline`'s `perform` stays and is called by the loop), `try_claim` (cut 1), `park`, `finish`, `Running`'s `Unstarted`/`Ended`, `Waiting`, `Job`, `Done`, `NoTicket`, the second step loop. One shared loop `drive(perform, first state) -> result` in `driver.lus` replaces `spawn_step` and `work`. `inline.spawn` calls `drive`. `threads.spawn` calls `threads.start` with `drive` as `run`, and `threads.finish` joins: both exist and are used by `examples/flag.lus`, `mutex_counter.lus`, `arc_shared.lus`. About 280 lines net, after adding the shared loop. `threads.start` runs the work on the caller when no thread could be made, so the `Unstarted` case, and the `reap` that stops the program, go away: the work is done either way.
- **Keeps possible.** Both drivers, with the same observable results. Everything a program can write today.
- **Breaks.** One observable: the first step of a task on `threads` runs on the new thread, not on the thread that spawns. A program that prints in the first step before the first `await` and joins at once sees the same output; a program that does other work between spawn and join sees the print at another time. The state of the task must be objective at spawn, which `spawn` already asks (`moves`). A loop driver (epoll, `io_uring`) needs tickets, `park` and `turn`; it would add them as its own record when it exists.
- **Rule touched.** `lang.md` 4.11 "The loop of a driver" and "`threads`"; rationale 4.11 "A driver's loops are plain functions, and the record holds no loop but by name" and the rule 2.8 on held names (its one user is `workers.park`; `threads.start` takes `drive` as a plain function value, so the exception is still needed for `run`'s loop, but then has one user less).

### Cut 7. What a race keeps: no `Later`, no `hold` (decision for `requests.md`)

On both drivers `Any(a, b)` performs `a` and keeps `b`: the `.Second` branch never runs, and `.Resume` asks `b` after. So a race is two awaits in a row, and `Raced`, `Later`, `Kept`, `later`, `kept`, `hold` and the `.Any`/`.Resume`/`.Cancel` constructors describe a concurrency that no driver has. Two ways:

- **7a. Remove the race until a driver can race.** `Request` has `One` only; `Raced`, `Resume`, `Cancel`, `Any`, `one`/`any`/`resume`/`cancel`, `cancelled`, `Later`, `hold`, `Kept` and the `Later` binder (3 lines in about 25 signatures) go. About 150 lines. The checker's state loses its `Held` fields (`machine.rs`). A program waits on two things with two awaits, as it does today.
- **7b. Keep `Any`, fix `Later` to the leaf.** `Later` stops being a field; `hold` goes, because the layout of the kept leaf is the language's. About 90 lines. `Any` stays a sequence.

My reading: 7a, until a driver exists whose `submit` can start both. Then `Any` comes back with the semantics it needs, and a test that `.Second` is reachable. It is `requests.md`'s question; the audit only reports that today it is dead.

### Totals

| Step | Library lines out | Programs |
|---|---|---|
| Cuts 1 to 4 (no decision) | about 435 | 7 fixtures rewritten and 16 lose the C file; signatures keep their shape |
| Cut 5 | about 230 | signatures lose `inst`, `thread`, `rt`, `on`; `main` loses `open`/`close` |
| Cut 6 | about 280 | one observable difference on `threads` |
| Cut 7a | about 150 | none today |
| **All** | **about 1000 of 1843 (a range of 800 to 1100 for the overlaps)** | |

What stays is `Machine`, `StepOf`, `TaskCell`, `Slot`, `Future`, `Pending`, `Wake`, `Step`, `Request` with its leaves, `Answer`, `Reply`, `spawn`, `join`, the two small drivers, and the bell as a primitive: about 800 to 900 lines, about half of it type signatures that carry the proofs Rust has no analogue for (ownership of the cell per state, the buffer given back in a reply, a task that cannot be dropped).

### What I would not cut

- `Pending` and `Future.same`: the check that a future is awaited or spawned (LUS4001) costs nothing at run time.
- `TaskCell`'s `state`, `result`, `children`, the `Slot` and the cell given by the caller: no allocation by the library, which only embassy matches.
- `Moves`: one field where Rust has two executor types.
- The const `Driver` and const `Machine`: direct calls.
- `Filled(state)` through `StepOf`, `CellAfter`, `begin`: it costs nothing and the rationale says why.
- `step_machine` and `start_machine`: the compiler names them.

### Renames an LLM would guess (not features)

| Now | Guessable form | Why |
|---|---|---|
| `Pending(F)` | `Unrun(F)` or `NotStarted(F)` | In Rust, `Pending` is "not ready". |
| `park` | `hand_off` | In Rust, `park` blocks. (Gone with cut 6.) |
| `Kept`, `Later` | none after cut 7 | |
| `Bell`, `make_event`, `Listen`, `Ring`, `Fired` | `Event`, `Notify` | Three words (`Bell`, `event`, `Ring`) name one thing. |
| `.One(answer = ..)`, `Answer`/`Reply` | one word, `Reply`, and for one leaf no wrapper | A program should write `.Sleep(result = slept) = driver.sleep(..).await`. This removes the constructors `One`, and is possible only if cut 7a leaves one request shape, since `Reply` is indexed by `Request`. |
| `Any` | `select` | If it comes back. |
## 7. Rules of `lang.md` that the cuts touch or would be better for

The user said nothing established is off limits. These are the rules where the library is the way it is because of a rule, and the rule has a cheaper form.

| # | Rule now | Change | Why | Cuts that gain |
|---|---|---|---|---|
| R1 | 4.11 "A task's bell ... `join` waits on it": the end of a task is signalled by a `Bell` in every `TaskCell` | The end of a task is the driver's: `join` is a field of `Driver`. The bell is a program's primitive and no part of the task. | The signal exists twice: the bell and the thread join. The bell costs 16 bytes a task, a wake call at each end, and a C file in every program. A driver knows how its tasks end. | 3 |
| R2 | 2.5 "What a stop cannot keep": a list of what a state may not hold | Add `Mask` and `Opened` in the state, arguments, result and slots. The compiler proves `NoMask` once per machine, as fields of `Machine`. | Seven binders of `spawn` and `park` pass `NoMask`, `Capturable`, `Moves` from the caller, who finds them by search. They are facts of the machine, known where it is made. | 4 |
| R3 | 4.11 "The right to use an instance is a ghost piece over parts"; every program threads `inst`, `rt`, `on` | A driver with no state has no instance. The program names `D` alone. A driver with state gets an instance when it exists, and the instance is a parameter of its own functions. | `Instance` and `Handle` hold a byte and an address in the emitted IR; `clang -O2` removes them, so the cost is surface (4 binders and 2 result fields in every function that drives) and checker time, not the machine. The rights law exists to let two threads hold parts of an instance that has nothing to protect. | 5 |
| R4 | 1.3 / 2.15 (class): a field of kind `Type` counts as class `1`, so `inline`'s loop state is `u8` and not `Unit` (rationale 4.11, "`inline`'s loop state is a byte") | Only needed if R3 is refused. A type of class `*` with no field fills a field of kind `Type`, with no byte and no register. | The workaround of a dummy byte is a rule of the language leaking into the library. | 5b |
| R5 | 2.8 "a held name runs nothing": a record may name a function that loops | Stays as long as a record names a loop. After cut 6, only `run` of a future loop driver needs it; `threads.start` takes the loop as a plain function value. | One user less. If no record names a loop, the exception could be dropped; that is for the first loop driver to decide. | 6 |
| R6 | 4.11 "A request is one leaf or a race of two": `Later`, `hold`, `Resume`, `Cancel` | A race is a request when a driver can race. Today it is a sequence. | See cut 7. | 7 |
| R7 | 4.11 "`Answer` and `Reply`" are two families, and `One(leaf, answer)` wraps an `Answer` in a `Reply` | After 7a, `Reply` of `One(leaf)` is `Answer(leaf)`. The program writes `.Sleep(result = slept)` and not `.One(answer = .Sleep(result = slept))`. | Three constructors to reach one `Result`, on every await. This is the noise an LLM meets most often, and it is only there to index races. | 7a |

If the user wants only one rule changed, take R1. It is the only one with a measured machine cost (4.3): a system call at every task end, 85% of a spawn and a join on `inline`, 16 bytes of every cell, and a C file in every program. R3 is next, and is a cut of surface and of checker time, not of machine cost.

## 8. Follow-ups found on the way

These are not part of the audit.

- **Core/kernel disagreement.** `memory.alloc(T = Task(inline, inst, cell0))` passes `lus check` and is refused by the kernel with LUS7001 ("a class written on a type does not fit the type"). `Task` is `tracked`. The same position with `NoTicket` gets the right LUS2019 from the checker. Repro in the helper report  (probe program in its job).
- **Internal error.** A program with a first error LUS2020 (a bare name in a loop's `self(...)`) also prints LUS9003 "an id that this store does not hold". Repro in `measurements.md`.
- **Docs and code disagree.** `lang.md` 4.11 says `reap` claims a task "without waiting"; on `threads` it joins the thread. `lang.md` 4.11 also says `Needs` is "what it asks of the driver", and nothing sets it.
- **The bell syscall** (`lus_wake_event` always calls `__ulock_wake`) is the dominant runtime cost of `inline`. Even if cut 3 is refused, the C file could skip the call when no waiter is set (the field `waiter` is unused, and could be that flag).
- **Sleep and the first leaf.** `Sleep` is a blocking `nanosleep` on the asking thread, so `Any(Sleep, Read)` is not a timeout. For `requests.md`.
- **The `threads` driver reaches the whole I/O leaf matrix** (268 instructions, up to 4.3 KB of code) in every program that parks a task, whatever it awaits.
- **`machine.lus` is not part of async.** The task named it; the `Machine` is in `driver.lus`.

## 9. Method and limits

- Proof lines (1) are a lower bound by a pattern, not a classification by hand.
- Line savings of the cuts are estimates from the spans in 1 and overlap; no cut was tried.
- The measurements are of one machine (arm64, Apple clang 21), one build of the compiler, and trivial programs: the folds of 4.2 will not hold for a task that does real I/O.
- `bench.sh` was not run (it builds and writes in the repository); its measurement was repeated by hand without those writes.
- The comparison counts `src/` only and its Rust byte sizes are by hand.
- Cuts 5 to 7 reverse entries of `rationale.md` 4.11 (the rights piece, the byte loop state, the race request, `hold`). The arguments for them are in 6 and 7. Entries not touched: `await` after a dot, safety only, a step holds no `Blocking`, the trace in `Host(done)`.
