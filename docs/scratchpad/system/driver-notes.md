# Driver notes: 2c written in real Luminus

The low-level layer of 2c, with no new syntax and the bare `Host`. Steps
are written by hand. Everything below checks in `lus_core` and
`lus_kernel`, and the program builds and runs. Nothing is committed.

## What there is

- `std/effects.lus`: `pub extern Blocking: tracked Type`. `main` holds one
  from its first statement and may leave it, as it does the first `Mask`.
  The compiler parts: `first_blocking` in the builtins, declared when
  `effects.Blocking` is noted (`lus_elab/src/top.rs`), bound around `main`
  (`lus_elab/src/function.rs`), leavable in `lus_core/src/check/usage.rs`,
  and `Held::Blocking` with `Why::Blocking` in `lus_kernel/src/held.rs`.
- `std/system.lus`: `Waits`, `Open(file, waits)`, `Opened(waits)`,
  `Accepted(waits)`, `May(waits)`, `Forever(milliseconds)`, `Stopped`.
  - `may` is asked by `open_file`, `connect_tcp`, `read_bytes`,
    `write_bytes`, `receive_bytes`, `send_bytes` and `accept_connection`.
  - `wait_readable` and `wait_writable` ask it through `Forever`.
  - `sleep` and the rest ask nothing.
  - Descriptors are `.Blocking` today: there is no `fstat` in `open_file`
    and no `O_NONBLOCK` on sockets. That is true of the runtime as it is.
- `std/driver.lus`:
  - bells, with `wait_event`/`wake_event` over two C symbols;
  - `Leaf`, and `Answer(leaf)`, an indexed family;
  - `Request(Later)`, `Raced(Later, first, second)`, `Reply(Later, want)`,
    an indexed family, `Step(Later)` and `Wake(Later, asked)`, all over the
    driver's `Later`;
  - `TaskCell(S, T, first)`, `CellAfter`, `StepOf`;
  - the rights (a ghost law over parts) and the record `Driver`;
  - `Instance`, `Handle(D, inst, part)`, `Task`;
  - the plain `open`, `close`, `share`, `merge`, `run`, `spawn`, `reap`,
    `event`, `close_event`.
- `std/inline.lus`: the inline driver. Its `Later` is `Kept`, the leaf
  itself, and its `park` is refuted, since no ticket exists.
- `std/workers.lus`: the `threads` driver. Each task runs on a thread of
  its own, parked at its first request (see below).
- `compiler/tests/build/tasks_on_the_threads_driver/`: the same program on
  `threads`.
- `compiler/tests/build/tasks_on_the_inline_driver/`: a task that sleeps
  twice, and a task that races two sleeps and then `.Resume`s the other.
  Each is spawned, reaped and freed, and a handle is shared and merged
  before `close`.

## The design as it stands, and why each part differs from 2c

1. **`Leaf` and `.Any` of two.** A `tracked type` erases its runtime fields
   (LUS4001 on reading one), so `Wants` could not carry requests. Tying
   `Request` and `Wants` by a forward declaration is LUS5004. A race is of
   two leaves; more would need a chain of cells.
2. **`Raced` says which leaf came.** It has two constructors, and the tag is
   `which`. With `(which, want: 0 Request, reply: Reply(want), …)` a step
   cannot take `reply` apart.
3. **`Later` is a former of the record.**
   - `Request`, `Raced`, `Reply`, `Step` and `Wake` take it as a parameter.
   - A ring driver keeps a ticket there; `inline` keeps the leaf (`Kept`).
   - The binder is erased (`function (kept: 0 Leaf) -> Type`), as a type
     former's binder of a used-once type is.
   - `Reply`'s indices are built by `one`, `any`, `resume` and `cancel`:
     `.One(leaf)` alone does not say which `Later` it is at, and `Self`
     takes the index only.
4. **`Answer` and `Reply` are indexed families.** As functions to `Type`,
   `Wake.Replied`'s reply had no layout (LUS6002, stuck on an erased
   request). A family has one layout at every index (lang.md 5).
5. **`Wake` is indexed by what the task asked, with the equation as a
   field**, and `StepOf` takes `Asks: 0 function (state: S) ->
   Option(Request(Later))`. `CellAfter` carries the step's equation
   `Eq(Asks(after), .Some(want))`. This is N5's `Asked`. A step matches a
   `memory.read` equation per branch to tie the read value to the erased
   `state`.
6. **`TaskCell(S, T, first)`.** With `result: T(state)` the field's cell is
   a some-type (lang.md 2.10), and the state changes at every step.
7. **The steps run in the plain `driver.spawn`; the record has `park` and
   `finish`.** This is the design, not a workaround. lang.md 2.8 stays as
   it is: a record that holds a definition that may not end may not end
   itself, and a key never reduces to it (LUS2029). So no record function
   loops.
   - `spawn` runs the steps on the spawning thread and asks `D.submit` for
     each request.
   - A ticket parks the task with `D.park`, and `D.finish` wraps a task
     that ended before it was parked.
   - `spawn` asks `D.Block` (`Launch` is gone) and fails only by `Exited`.
   - Decided since: a name held in a field of a record no longer makes the
     record one that may not end (see "lang.md changes", 2.8). The loop of
     `spawn` stays in the plain function. The `threads` driver's `park`
     names its worker's loop, which the new rule allows.
   - The two ways 2.8 could have gone, as weighed then:
     - *As it is.* A key is a value that ends. A driver's loops live in
       plain functions over `D`. A ring driver's `turn` is one turn and
       `run` is the plain loop. Nothing in the record may wait forever.
     - *Exempt a name held in a field.* As rule 6 of 1.3 does for actions,
       a key whose fields name a definition that may not end would still
       reduce, since holding a name runs nothing. The record could then
       hold `spawn` with its loop, as 2c wrote it. The cost is that a
       `const` may then reach a call that may not end, through a field,
       where it must stop as stuck; 2.15 would need that rule.
8. **Rights are a ghost piece over parts, outside the record.**
   - `rights: Law(Option(Part))` joins parts by `part_sum`, its invariant
     keeps the whole at most 1, and it has no step.
   - `Right(inst, part)` is its `Token`. `driver.open` starts it at 1, and
     the instance's name is that ghost state's name.
   - `share` is `ghost.cut` into two `part_half`s, and `merge` is
     `ghost.join`. `close` asks `Handle(D, inst, 1)`, so no instance closes
     while a handle is out. Closing with a half is refused (checked by hand:
     LUS2001, `Handle(…, 1)` expected, `part_half(1)` found).
   - A Nat counter cannot do this. `cut` keeps the count, so one handle
     cannot become two; and no piece can grow without the instance's
     authority, which `share` does not have.
   - The record's functions that reach the instance take `right:
     Right(inst, part)` at any part. `Right`, `share` and `merge` left the
     record.
9. **`inline`'s handles point at one static byte**, and its loop state is
   a byte: `Unit` is of class `0` there, and its binder would differ from
   the record's `Loop`, which counts as `1`.
10. **Smaller changes.**
    - `NoMask` stands for `NoThread`, and `Fired`'s constructor is private.
    - `wait_event` is a plain function over a private extern that cannot
      fail.
    - `submit`'s error is `(n, ticket)`, and `reap`'s word is `(bell: 0
      Bell, word: …)`, since a hole in a field type has nothing to solve
      it.
    - `Free` with `unblocked`/`reblocked` makes and ends a `May(waits)`.
    - The system tests moved their body into `run(host, may: Blocking)`,
      since `main` may leave a token only where all paths agree (the first
      `Mask` has the same limit). Their `.rir` diff is that wrapper only.

## Compiler changes made in this round

- **Actions (core).** A former applied to a type that only *counts as*
  tracked is not known to be used once (rule 2 of lang.md 1.3), so it
  makes no action.
  - The core now keeps a third formula per former, with only what is known
    counted (`known_formulas` in `lus_core/src/signature.rs`,
    `lus_core/src/class.rs`).
  - A field written `tracked` still counts, by its mark.
  - Fixture: `a_handle_holds_a_right_its_key_counts_as_tracked`.
- **Uses through a tracked function (kernel).** A binding of a call of a
  tracked function is code and counts its tokens, as lang.md 1.3 rule 6
  says ("a call of a tracked function is no term, whatever its type").
  - `calls_tracked` in `lus_kernel/src/action.rs`, used in `typing.rs`.
  - Fixture: `a_tracked_call_counts_the_token_it_takes`.
- **A field of an instance in a type (kernel).** `holds_action` reads only
  the projected field of a constructor value, not the names held in its
  other fields (`field_of_constructor` in `lus_kernel/src/action.rs`).
  - Fixture: `a_former_of_an_instance_stands_in_a_type`, which fails
    without the fix with the old LUS7001.
- **A `match` met again on a piece is Self (core and kernel).**
  - The walks behind `NoMask`, `depth`, `Splits`, `Objective` and the
    kernel's formation checks opened `AllFull` again at every tail of the
    list until their limit (LUS9002).
  - A `match` met again with the same id, the same environment, and as
    scrutinee a variable bound inside the walk of the held one, is now
    `Self`, by induction, as a `type` met again is (lang.md 3.6).
  - `on_a_piece` in `lus_kernel/src/formation.rs` and
    `lus_core/src/walk.rs`.
  - This fixed the kernel's `cast` over a family with `Filled(after)` and
    the core's `NoMask` over `Filled(Array(u8, n))`. `Filled` is back in
    the read and write leaves.
- **A stuck `-> tracked Type` has no bytes (backend).** `open_with` in
  `lus_backend/src/lower/erase.rs` judges a field's class on the type as
  it evaluates, before forcing. A call of a definition that does not
  reduce then has the class its sort declares, before the `match` it
  unfolds to (rule 2 of lang.md 1.3).
  - Fixture: `a_token_former_stuck_on_a_value_has_no_bytes`, which fails
    without the fix with LUS6002.
  - `May` and `Forever` are back to `Unit` in their non-blocking branch,
    as in 2b, and the `Nobody` token is gone.

## Open

- **A function of a record that takes only a counts-as token.** By the
  letter of 1.3 rule 6, such a function is no action, so a call through
  the key is a term. At an instance that takes a real token it is an
  action, and the backend fails to lower it (LUS9003, "a core term that
  cannot be"):
  ```
  Ops = * type { Ops(Right: tracked Type, pass: function (right: Right) -> (right)) };
  Hold = type (O: Ops) { Hold(at: u64, right: O.Right) };
  through = function (O: const Ops, on: Hold(O)) -> (on) {
      .Hold(at, right = r) = on;
      (right = back) = O.pass(right = r);
      (on = .Hold(at, right = back))
  };
  ```
  Marking the binder `tracked` in the record does not help: the instance
  then cannot write the mark (LUS2018), and its type differs from the
  record's. This is a language question. The rights no longer hit it,
  since they left the record.
- **Equality holes do not unfold a projection of an instance.**
  `fresh: Eq(naps_ask(.Fresh), .None)` at `Option(Request(inline.Later))`
  fails to be decided (LUS3002), though conversion proves it. The program
  writes `fresh = .Refl`.
- **A start's decided hole.** `ghost.start(…, state = .Some(value = 1))`
  with its `PartLe(1, 1)` hole decided is refused by the kernel: "the
  kernel reads another problem for a decided hole than its certificate was
  found for" (LUS7001). The code writes `holds =
  le_succ_both(le_zero())`.
- **`threads.spawn` and `start` now give `run` a `may: Blocking`** beside
  its `Mask`, and take it back at the thread's end (std/threads.lus).
  - `start` asks the caller's `Blocking` too, since where no thread is made
    it runs `run` on the caller's thread.
  - The 16 callers were updated mechanically, `may: Blocking` beside
    `root` and `may` in the result, with no line added where a test marks
    lines.
  - The `.rir` snapshots did not change: the token is erased.
- **Done since.**
  - LUS4025 keeps `Blocking` out of stored types: `Blocking` is beside
    `Mask` and `Opened` in the core's `NoMask` walk
    (`lus_core/src/depth.rs`) and the kernel's formation walk
    (`lus_kernel/src/formation.rs`). Fixture:
    `check/fail/a_blocking_stored_in_a_type`.
  - `threads.join` and `finish` ask `may: Blocking`, and the callers read
    `.result`. The record's `reap` and `claim` ask `may: Block(thread)`
    for the same reason, since the `threads` driver joins there.
- **Not changed.** `mutex.lock` does not ask `may`. `EventOf` is left out,
  with no Host index.
- **lang.md and rationale.md need entries.** `main`'s `Blocking` (4.2),
  the known-only class of a former, the `match`-on-a-piece rule (3.6), the
  class of a stuck token former in layout, and everything above that is a
  design decision.
- **Not run.** rustfmt, clippy and the full suite.

## lang.md changes

- **2.8, "May not end"**, after "A mention is enough, a call is not
  needed: …", add:
  > A name given as a field of a constructor or a tuple is held there and
  > runs nothing, as in an instance of a trait (rule 6 of 1.3): a record that
  > holds a definition that may not end ends itself, and it may be a key. In
  > an erased position, and in a `const`, such a record stands only as an
  > argument of a type former, which reads its identity, and as the base of
  > a projection of a field that ends. A projection of the field that may not
  > end is a mention of that definition, and so is the record anywhere else,
  > where what takes it may project it: an error there (LUS5003). Where it
  > runs, a call through such a field is a call of what may not end, and a
  > record given to a key of a call that runs is the instance the callee is
  > built for.
  - Rationale, for rationale.md 2.8: a driver is a record of functions, and
    the one that runs a task to its end loops. Without this, no such record
    could be a key, and `Handle(D, inst)` could not be a type. What 2.8
    protects is that nothing that may not end stands for a proof or
    unfolds where the checker computes. A held name is unfolded only when
    the field is projected and run, so the projection is where the rule
    looks. A function given the record could project it, so it stays
    refused there. A type former reads the record for its identity.
    Rejected: exempting the record everywhere (`g(O = ops)` with `g` an
    erased function that runs `O.forge` would stand for a proof of `Empty`);
    and keeping 2.8 as it was (no driver that loops in its record could
    exist, as the `threads` driver showed).

- **4.2, "Threads"**, in the code block, `run`'s type becomes:
  ```
      run: function (state: S, thread: ThreadId, host: Host, root: Mask(thread, .Top), may: Blocking)
          -> (host, root, may, result: R(state)),
  ```
  The bullet that starts "The thread has a `Host` and a `Mask` at `.Top` of
  its own" becomes: "The thread has a `Host`, a `Mask` at `.Top` and a
  `Blocking` of its own (sections 4.8 and 4.2), which `run` takes and gives
  back, but on a path that stops the program (above). They end with the
  thread." The bullet on `start` says "with that thread's identity,
  `Host`, `Mask` at `.Top` and `Blocking`".
  - Rationale, for rationale.md 4.2: a thread is an agent that may wait on
    another, so it holds the right to wait as it holds its `Mask`. It is
    given to the thread by `spawn` and ends with it, and it is never stored.
    `start` runs the work on the caller's thread where no thread is made,
    so it asks the caller's.
- **4.2, "Threads", `join`**: the declaration becomes
  ```
  pub extern join: function (R: Type, thread: Thread(R), may: Blocking) -> (may, result: R);
  ```
  and a sentence follows it: "`join` waits for another thread, which may
  never end, so it asks the `Blocking` of the thread that joins and gives
  it back; `finish` asks it too." The bullet on `start` and `finish` reads
  "`finish` joins the one, with the caller's `Blocking`, or gives the other".
  - Rationale: a join is a wait on another agent, the thread joined, which
    is what `Blocking` is the right to (2b of the design). A driver whose
    steps share a loop gives them no `Blocking`, so none of them can join.
- **4.8 and the LUS4025 row of the table of errors**: "a mask or an open
  invariant is stored" covers a `Blocking` too. The text reads: "A `Mask`,
  an `Opened` and a `Blocking` are of the thread that holds them: none of
  them is a field of a `type`, and `NoMask(S)` says that `S` mentions
  none."
  - Rationale: a `Blocking` stored in a state or a cell could reach a step
    that runs on a loop and must not wait. Kept out of storage, it is only
    ever the binder or the result of a function, so the step that waits is
    the one whose signature says so.
- **4.2, "What `main` holds"**: "Four kinds of token are in scope in `main`
  from its first statement, with no name: the access to each cell of static
  memory, the `Device` of each declared value, the `Mask` of the first
  thread, `Mask(invariant.first, .Top)` (section 4.8), and its `Blocking`."
  "What `main` may leave" adds the `Blocking`. The rationale is the one
  above, for the first thread.

## The narrowed 2.8 rule in the compiler

- **Core.**
  - `lus_core/src/check/ends.rs`: `term_may_not_end_at` skips a bare name
    given to a constructor or a tuple. It skips a record that holds what
    may not end where it is given to a type former (`forms_a_type`), and
    reads a projection off a record whose fields are known as a mention of
    that field only (`held_field`). It counts the record itself anywhere
    else (`holds_may_not_end`).
  - `lus_core/src/check/closed.rs`: the table the elaborator reduces with
    does not count a held name, so a key reduces to such a record and a
    projection of the looping field stops at that definition.
  - `lus_core/src/check/usage.rs`: a constructor's argument that is a bare
    name of what may not end, and a key of a call that runs given such a
    record, are not read as erased positions.
- **Kernel, written apart.**
  - `lus_kernel/src/ending.rs`: `facts_of` keeps held names out of the
    mentions, puts type-former arguments in `formed` and projections in
    `projected`, and `own_reason` reads them by the same rule.
    `mention_in` refuses such a record where what stands must end.
    `projection_in` refuses a projection of the looping field there.
  - `lus_kernel/src/typing.rs`: `app_type` types an exempt argument by its
    global's type and conversion, without the mention check, and
    `proj_type` asks `projection_in`.
- **Fixtures.**
  - `check/fail/a_field_that_may_not_end_projected_in_a_type`: LUS5003 at
    `ops.forever(x)` in a binder type, while `Held(ops)` and
    `Eq(ops.count, 3)` in another binder check.
  - `check/fail/a_field_that_may_not_end_projected_in_a_proof`: LUS5003 at
    `no: Empty = ops.forge(x)` and at `ops` in `forged(ops, x)` there.
  - The positive case is the `threads` driver and its program.

## The `threads` driver (std/workers.lus)

- **How it works.** `submit` gives every request asked on the spawning
  thread back as a ticket (`Waiting`). `park` starts a thread on a `Job`
  that holds:
  - the cell's address,
  - the accesses to its state and its slot,
  - the Ring of its bell,
  - the request, the step, and `Asks`' equation.

  The worker (`work`) performs each request at once with
  `inline.perform` and its own `Blocking`, and steps the task to its end. It
  rings the bell and gives the cell's tokens back as the thread's result.
  `reap` and `claim` join the thread. `Later` is `Kept`, as for `inline`,
  and `Block` is `Blocking`.
- **What the record and the plain `spawn` gained.**
  - `reap` and `claim` give `Result(…, Exited)`, since a worker may stop
    the program. The plain `reap` passes it up.
  - `park` and `spawn` ask `objective: Objective(S)` and `gives:
    NoMask(T(first))`. The worker's `run` is a lambda over `work`, a
    generic function, which is not instantiated when passed as a value. The
    lambda captures the erased `first`, so `S` must be objective (lang.md
    3.8), and the thread's state holds the result's slot, so `T(first)`
    must mention no `Mask` (LUS4025).
  - A lambda captures nothing that runs, so the cell's address is a field
    of the `Job`, and `Job`'s index is fixed by it.
- **The worker's result has one byte, `ended: u8`.** A function whose
  result holds a variant of no size cannot be lowered. That was found with
  `threads.spawn`, but it is any function, not the thread. The fix was not
  small, so the byte stays. The repro, 20 lines, refused with LUS6002 at
  `work`'s result:
  ```
  (Host, Blocking, Exited, exit, puts) = std.effects;
  (ThreadId, Mask) = std.invariant;
  threads = std.threads;

  Gate = tracked type { Gate };
  Back = function (state: u64) -> Type { Result((gate: Gate), Exited) };

  work = function (state: u64, thread: ThreadId, host: Host, root: Mask(thread, .Top), may: Blocking)
      -> (host, root, may, result: Back(state)) {
      puts(text = "the thread ran");
      (result = .Ok(value = (gate = .Gate)))
  };

  main = function (host: Host) -> Exited {
      .Ok(value = worker) = threads.spawn(state = 3, run = work) else { .Error { exit(status = 2) } };
      .Ok(value = (gate = back)) = threads.join(thread = worker).result else { .Error(reason) { reason } };
      .Gate = back;
      puts(text = "joined");
      exit(status = 0)
  };
  ```
  - The refusal comes from `outs_raw` in `lus_backend/src/lower/body.rs`,
    called by `declare`. `held_raw` says the result holds something held
    in memory, then `lay_here` asks the layout of a type of no size.
    `Result((gate: Gate), Exited)` has one constructor that is ever built
    and holds only a token, so it is an untagged variant of no size.
  - A first try, making `holds_held` answer `false` for a variant whose
    constructors have no leaves, did not change the refusal, so the path
    is longer than that. It was taken out.
  - It fails the same with the change to `open_with` reverted, so it is
    older than this work.
- **A task no thread could be made for** is kept unstarted (`Unstarted`),
  and its `reap` stops the program with status 1. `park` has no `Host` and
  no `Blocking` to run it on the spawning thread.
- **The race's state holds its rest behind an erased function** (`0
  function (u: Unit) -> Kept(…)`), in both programs. `Objective` reads
  erased fields, and `Kept` holds a `Leaf`, whose `Read` holds an
  `Access`, which is no objective content.

## Commands and results of this round

- `lus check --root std=std std` → exit 0. The same over `examples` →
  exit 0.
- `cargo nextest run -p lus_core --cargo-profile checked -E
  'test(/class|action/)'` → 110 passed.
- `cargo nextest run -p lus_cli --test build --cargo-profile checked -E
  'test(/(every_program_builds_and_runs_as_expected_with_and_without_facts|dump_rir_of_every_program_is_its_snapshot)::(tasks_on_the_inline_driver|system_files|system_sockets|a_tracked_call_counts_the_token_it_takes|a_token_former_stuck_on_a_value_has_no_bytes|a_handle_holds_a_right_its_key_counts_as_tracked|a_former_of_an_instance_stands_in_a_type)$/)'`
  → 14 passed.
- The same filter on `tasks_on_the_inline_driver` alone after the `Later`
  change → 2 passed.
- After the narrowed 2.8 rule and the `threads` driver:
  - `cargo nextest run -p lus_cli --test build --cargo-profile checked -E
    'test(/(every_program_builds_and_runs_as_expected_with_and_without_facts|dump_rir_of_every_program_is_its_snapshot)::(tasks_on_the_inline_driver|tasks_on_the_threads_driver|system_files|system_sockets|a_tracked_call_counts_the_token_it_takes|a_token_former_stuck_on_a_value_has_no_bytes|a_handle_holds_a_right_its_key_counts_as_tracked|a_former_of_an_instance_stands_in_a_type|held_thread_state|a_thread_stops_the_program|held_thread|sequential|dekker|dekker_flags|prophecy|an_order_a_key_passes_on|arc_shared|flag|halves|mutex_counter)$/)'`
    → 40 passed.
  - `cargo nextest run -p lus_cli --test check_fail --cargo-profile
    checked -E
    'test(/a_field_that_may_not_end_projected|a_load_at_an_order|may_not_end|unbounded/)'`
    → 27 passed.
  - `cargo nextest run -p lus_cli --test kernel --test kernel_library
    --cargo-profile checked` → 283 passed: the kernel refuses nothing of
    any build, holes or ladder program, nor of std/ and examples/.
  - `cargo nextest run -p lus_core -p lus_kernel --cargo-profile checked
    -E 'test(/end|recursion|may_not|action|class/)'` → 442 passed.
- After the `threads.spawn` change:
  - `lus check` of std/, of examples/ and of each of the 16 callers: all
    check. The three `check/fail` cases give their intended LUS4026.
  - `cargo nextest run -p lus_cli --test build --cargo-profile checked -E
    'test(/(every_program_builds_and_runs_as_expected_with_and_without_facts|dump_rir_of_every_program_is_its_snapshot)::(held_thread_state|a_thread_stops_the_program|held_thread|sequential|dekker|dekker_flags|prophecy|an_order_a_key_passes_on|arc_shared|flag|halves|mutex_counter|tasks_on_the_inline_driver|system_files|system_sockets|a_tracked_call_counts_the_token_it_takes|a_token_former_stuck_on_a_value_has_no_bytes|a_handle_holds_a_right_its_key_counts_as_tracked|a_former_of_an_instance_stands_in_a_type)$/)'`
    → 38 passed.
  - `cargo nextest run -p lus_cli --test check_fail --cargo-profile
    checked -E 'test(/a_load_at_an_order/)'` → 9 passed.
