# Externs

What this round decides about the trust boundary: which `extern`s of
`std/` stay, which become definitions, and why. Decided here, written in
`lang.md` and `rationale.md` as each piece lands.

## Where it starts

229 `extern`s in `std/` at 53a5655b: 51 names, 1 of the checker
(`static`), 177 with a statement. Every one of the 177 has a lemma in
`model/` with the same statement (`model/README.md`). So none is an axiom:
what is trusted is the reading of each name, the checker, and the
transcription of 177 statements from `.lus` to `.v`, which is done by hand.

## The criterion

An `extern` becomes a definition when both hold:

1. **It follows from other externs inside the language.** A move whose
   token has no inside cannot be proved: `Access` is a name, so a rule of
   `Access` has nothing to compute on. A token that is a tuple or a `type`
   has an inside, and its rules are proofs.
2. **The model reads the definition as it read the name.** The gain is in
   `std/`: fewer statements transcribed by hand, and rules the kernel
   checks instead of believes. If the model has to prove more to read the
   definition than it proved for the externs, nothing was gained.

Two facts of the model fix where the line falls:

- `Access` is not objective (`lang.md` 3.8): it says what its thread has
  seen. `Own` is objective. So `Access` is never an `Own`, whatever the
  algebra: an `Own` goes bare into an `.Atomic` invariant, and an `Access`
  that could would let a thread read a cell whose last write it has not
  seen. The model's `access` is gpfsl's non-atomic points-to, sealed
  (`na.v:36`), and its fractional and agreement laws are gpfsl's. The 17
  moves of `Access` stay externs; so do `Alloc` (gpfsl's `block`) and
  `Seen` (not objective). This is why "primitives only, the rest proved"
  stops where it stops: under weak memory the points-to is view-dependent,
  and the view logic is the model's.
- A token the model defines itself, over gpfsl, is ours to define in
  Luminus too, when 1 and 2 hold: `Pending`, `Released`, `Device`,
  `Frozen`, `Stake`, the masks. Each is decided below.

## Decided

**A. `set` and `set_at` go** (−2). 2.10 "Forgetting" already empties a
content of class `*` where `.Uninit` is asked, and `write` asks it. So a
write over a `*` content is `forget` (tracked, no code) then `write`: the
same store. The model proves `set` without `T: * Type` ("Not used").
2.10 changes "a write over a content of class `*` is `set`" to "is
`forget` then `write`"; section 5 and the backend table lose a row; the
sugar `mut p.deref = e` writes `write`.

**B. One `rmw` for `fetch_add` and `fetch_sub`, and one `seq_rmw`** (−2).
The model is one lemma already: `cell_rmw l γ rule z t V q op` over
`rmw_eval` (`atomics/cell.v:1795`), and `rmw_thread` covers both. LLVM's
`atomicrmw` is one instruction with an op. `Rmw = 0 type { Add, Sub }`;
`rmw_value(op, value, by)` and `RmwFits(op, value, by)` are definitions by
match, as `Owed` and `Runs` are; `added`/`taken` become one
`Eq(nat(new), rmw_value(op, nat(value), nat(by)))`. Later ops
(`Exchange`, `Or`, `And`, `Xor`) add a constructor and a case of
`rmw_eval` in the model, not an extern of 25 binders.

**C. The bounds of integers at either sign** (−2). `int_bound_low` and
`int_bound_high` are stated at `.Signed` only, and `nat_bound` repeats the
unsigned case. `range_low` and `range_high` already exist at any sign and
`convert` uses them. `int_range_low` and `int_range_high` replace the
three; `nat_bound` and `nat_inj` are proved from `int_nat`, `int_inj` and
the order of `Int`. 3.1 reads the bound of an unsigned off `nat_bound`
today; it reads it off the lemma, which is a term (rationale 3.1, "The
evidence of a decided term may be a term").

**D. `Pending` and `Released` are tuples** (−5).
`Pending(P, thread) = (v: View, will: Acquires(v, thread), kept: At(P, v))`
and `Released` the same over `Releases`. It is the definition the model
uses: gpfsl's `acq_mod tid P := ∃ 𝓥, own tid (◯𝓥) ∗ @{𝓥.acq} P`
(`relacq.v:26`), and `pending_at` is `acq_at_intro` of it. Then
`pending_at` and `released_at` are the constructor, `pending_objective` is
`at_objective`, the four `_pair`/`_unpair` are `at_pair`/`at_unpair` with
`at_mono` over `ViewLe(a, join(a, b))`, and `released_view` is
`releases_in: Releases(v, thread) + Mask(thread, bound) -> (In(v), mask)`.
Two laws come in, `acquires_join` and `releases_join`: the views of a
thread are a lattice (`latT`), so both hold. The model proves the two
directions of `acq_mod P ⊣⊢ ∃V, acq_mod (⊒V) ∗ @{V} P` once, by
`acq_mod_eq`. The checker builds the tuple as it builds the content of an
invariant: by the search over fields. `fence` keeps its binders.

**E. A mask has a top** (−4). `Bound = 0 type { Top, At(level: Nat) }`,
`Below(level, bound)` by match (`Unit` at `.Top`, `Lt(level, b)` at
`.At(b)`), and `Mask(thread, bound: Bound)`. `RootMask(thread)` is
`Mask(thread, .Top)`; `Above`, `take_mask` and `give_mask` go, and with
them the 83 calls of `take_mask(bound = 2); ... give_mask();` in `std/`
and `examples/`. Iris and PulseCore have no root mask: the root is the
mask at ⊤. The one reason 4.8 gives for `RootMask`, that none is made
while an invariant is open, holds as before: `open` lowers `.Top` to
`.At(level)` and `close` restores what `Opened` records. `main` has
`Mask(first, .Top)` in scope with no name; `run` of `spawn` takes and gives
`Mask(thread, .Top)`. In the model, `Mask th Top` reads as `RootMask th`
(`std/invariant.v:38`), and `open` at `.Top` does inside what `take_mask`
did.

**F. `Device` is a `tracked type` with a private constructor, and its six
laws are definitions** (−6). The model reads `device T l q` as `True`
(`std/device.v:68`): a register is not memory of the machine, and the
token is a discipline, as `Heap` is. `split_device`, `join_device`,
`cut_device`, `mend_device`, `as_cell_device` and `as_array_device` are
then written as `open_heap` is: take the token, give the tokens. The
checker writes their calls as before (rationale 4.6: a call of a
definition is counted as a call of a declaration). 3.8 lists `Device` as
not objective; the model says it is, and a `type` with no field is, so
3.8 moves it. `device.read` and `device.write` stay instructions.

**G. The link between `std/` and `model/` is checked by name.** The real
risk of the boundary is the hand transcription, not the count. A script
in `model/` reads every `extern` of `std/`, every row of the tables of
`model/README.md`, and every `Lemma` of `theories/`, and fails when an
extern has no row, a row names a lemma that is not there, or a lemma of a
row changed its binders since the row was written (a hash of the statement
beside the row). It runs in `compiler/check.sh`. It does not read the
statements; that would be a translator of Luminus types to `vProp`, which
is the model's `types.v` written again.

After A to F: 208 externs, 156 with a statement.

## Kept, and why

- **`Access` and its 17 moves, `Alloc`, `Seen`, `Cell`, `Turn`, `Wrote`.**
  The criterion above: view-dependent, or gpfsl's sealed primitives. The
  `_at` forms of a read and a write stay instructions: `a[i]` is "one
  load" by section 5, and a definition over `index` and `read` would make
  it a call that the optimizer removes, which "what you read is what runs"
  does not lean on.
- **`Frozen`, `freeze`, `thaw`, `below_frozen`.** The model defines
  `frozen` as an invariant at the namespace `memN`
  (`frozen.v:20`), which is below every `Mask` of the language: `thaw`
  opens it at any mask. Derived from `invariant.lus` it would take a
  `Mask(thread, bound)`, so every function that reads a string literal
  would carry one. The most common operation of a program would pay for
  three externs.
- **`Stake`, `split_stake`, `join_stake`, `Permanent`.** The model reads
  `Stake` as `stake n (DfracOwn q)` and `Permanent` as `DfracDiscarded`
  (`std/moves.v:88`): Iris's `cinv_own`, an `own` of a discardable
  fraction. Luminus cannot write that algebra today for two reasons.
  `Algebra` asks a total core (`core_left`), and a fraction has no unit:
  the carrier would be `Option`-like with `.None` as unit and
  `.Discarded` as the core of itself, which `ghost.lus` does not have.
  And `part_sum` has no proof of `assoc` and `comm` in Luminus: `Part` is
  a continued fraction, and those are rational arithmetic over it. When
  `Part` has its laws, `Stake` is the first token to move; `Alloc` is
  gpfsl's and does not follow.
- **`SeqCell` and its seven.** A second cell, whose `Eq(got, value)` does
  not follow from `Cell` at any order. `.Sequential` on a `Cell` stays
  too: it adds no fact over `.AcquireRelease` (4.10), but a location that
  C code touches at `seq_cst` is touched at `seq_cst` from here, and the
  proof uses only what acquire and release give. No extern is spent on
  it. Rationale 4.10 says this.
- **`address_as` beside `retype`.** Two primitives for one address at
  another type. `address_as` is erased and owes no bound, which `Valid`
  asks; `retype` runs and owes `Le(size(U), size(T))`, which keeps every
  `Ref` below `2^64`. Rationale 2.10 says one primitive; it says two, and
  why.
- **`spread`, `gather`.** They exist because the empty cell of an array
  has two spellings, `.Uninit` and `[.Uninit; n]`, and so do the `whole`
  premises of `as_uninit` and the steps of `Filled`. The fix is in 2.10:
  the content of an array is a list, always. A change of 2.10 and of
  `layout.v`, not of this round. Debt, named.
- **`with_address`'s `not_null` and `fits`.** The model does not use
  them, but `Option(Ref(T))` is a nullable pointer in C (section 5), so a
  `Ref` is never null, and the premise keeps it.
- **`Trade`'s `bound` and `shallow`.** Not for the model; for `depth`
  (3.6). Already said in the README of the model.
- **`machine.lus` operators, one extern each.** Each is a row of the
  backend's table (rationale 5); `rmw` differs because no operator
  stands for it.

## Pieces of work, in order

Done on `externs`, each with `check.sh` and the model green after the
merge: A, C and G (`externs-memory`), B and D (`externs-atomic`), F
(`externs-device`), E (`externs-masks`). Counts after them: 205 externs,
46 names, 158 with a statement.


Each piece is one commit series: `lang.md` and `rationale.md` in place,
the `.lus`, the model's lemma or reading, `compiler/check.sh` green.

1. **A**, `set`. Touches 2.10, section 5, `memory.lus`, the sugar in
   `lus_elab`, the backend table, `instructions.v` (one lemma fewer).
2. **C**, the bounds. `machine.lus`, 2.11, `widths.v`.
3. **B**, `rmw`. `atomic.lus`, 4.10, section 5, `std/atomic.v`,
   `seq_*` the same.
4. **D**, `Pending`/`Released`. `atomic.lus`, 4.10, `atomics/views.v`
   (`acquires_join`, `releases_join`, the two directions of the
   definition), and the search of the checker must build the tuple.
5. **F**, `Device`. `device.lus`, 4.2, 3.8, `std/device.v` loses six
   lemmas and keeps the reading.
6. **E**, the masks. `invariant.lus`, 4.8, every `.lus` that takes or
   gives a mask, `std/invariant.v`, `std/moves.v`. Last, since it moves
   the most lines.
7. **G**, the check. `model/check_externs.sh` or a small Rust test under
   `compiler/`, in `check.sh`.

## How a piece is built and checked

The machine has 10 cores and 32 GB, at a load of about 2 before any
work. Measured on 53a5655b: a cold `cargo build --workspace -j4` is 43 s;
`lus check` of `std/` and `examples/` with the dev build is 11 s on one
core; the full `check.sh` is about 8,000 tests, 25 minutes on four cores
(`scratchpad/speed`); the model, `make -j4` from nothing, is in
`model-build` below.

- **Pieces run in series, one session at a time, in place.** The model's
  `.vo` files are build products that a worktree would have to make again
  from the gpfsl sources, and two sessions in one folder would wait on
  cargo's lock for the build directory and mix their commits. The pieces
  are small enough that a series ends in about two weeks of agent time,
  and nothing waits on nothing.
- **Builds take four cores**: `CARGO_BUILD_JOBS=4`, `cargo nextest run
  -j4`, `make -j4` in `model/`, never two of these at once. Check
  `uptime` before a full run and wait while the load is above 6.
- **A change is tested where it lives, then once in full.** While a piece
  is open: the test files that name what changed (`cargo nextest run -p
  lus_elab --test elab_devices --cargo-profile checked`), `lus check` of
  `std/` and `examples/`, and `make theories/std/device.vo` for the one
  model file. `check.sh` and `make` of the whole model run once, after
  every piece of a batch is merged into `externs`, in the main folder, and
  never in a worktree while another session works. A piece whose kernel
  or core rules did not change does not rerun the kernel's suite between
  edits of a `.lus`.
- **Which tests name a piece.** A: `lus_elab` memory and tokens tests,
  `lus_backend/tests/body_tokens.rs`, `lus_kernel/tests/orders.rs`.
  B: `elab_atomic_add.rs`, `elab_sequential.rs`,
  `lus_backend/tests/instructions.rs`, `lus_kernel/tests/mutants.rs`,
  `lus_core/src/check/order.rs` tests. C: `lus_core` arith tests.
  D: the elab atomic tests. F: `elab_devices.rs`, `lus_kernel/tests/devices.rs`,
  `formation.rs`. E: `formation.rs`, `held.rs`, `refuse/root.rs`,
  `lus_backend/tests/widths.rs`, and every `.lus` under `compiler/tests`.
  `grep -rl <name> compiler/crates/*/tests compiler/tests` before each
  piece, since this list goes stale.

## Found while landing

- **D.** A `Pending` given back with no name goes into scope as its
  fields (2.7), and `fence`'s `P` takes its default `Unit` before the
  search builds the tuple from them. So `drop` of `arc.lus` names the
  result of `pending_at`. A search that builds a tuple from fields before
  a default is applied would take the unnamed form again; that is a rule
  of 2.3 and a change in `lus_elab`, not of this round.
- **D and F remove names too.** `Pending`, `Released` and `Device` were
  names and are definitions or types now, so the count of externs falls
  by 9 for D and F together, not by 7; the count of statements falls as
  planned. The target after A to F is 206 externs, 156 with a statement.
- **F.** A `tracked type` whose constructor is not exported is never
  built by the search (4.6, "Building"): with `Device` a type, the search
  built one from its constructor inside `device.lus`, and outside it
  reported LUS4022 for what was LUS4018.

- **E.** Where the bound is a variable, `Below(level, bound)` does not
  reduce and no rule reads it off the facts in scope as 3.1 read
  `Lt(level, bound)`, so generic code writes `above = above`, as it
  already wrote `runs = runs` for a variable kind. One rule would take
  both away: a hole whose goal is a stuck definition is answered by a
  hypothesis of that type in scope, by conversion. It is a rule of 2.3
  and a change in both checkers, for a round of its own.
- **E.** A token `main` may leave, used on one branch and left on the
  other, is refused at the join (`arc_shared.lus` now aborts where
  `arc.new` finds no memory). Whether such a token may be left on one
  branch is a rule of 1.1 and 4.2 to decide.
- **E.** `depth` (3.6) read the bound of a `Mask` as a `Nat`; at `.Top`
  or at a bound that does not reduce it is an atom, so no level is
  decided above it. Written in 3.6.
- **G.** The check read the `File` column of a row with `qualified`,
  which cut `std/moves.v` to `std`, so five moves of invariants were
  hashed from `invariants/world.v`. Fixed; the hashes are re-recorded.

## Under discussion

- `Part` with its laws proved in Luminus, which unblocks `Stake` as
  `Own`, and gives 3.1 `part_sum` commutative on open parts. Rational
  arithmetic over the continued fraction, or a second representation with
  a proof of canonicity. Not this round.
- The content of an array as a list, always (2.10). Removes `spread`,
  `gather` and the `whole` premises. Not this round.
