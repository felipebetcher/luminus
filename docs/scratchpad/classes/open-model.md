# Open items: model

The 33 claims of "Not settled by what could be run or read" in
`findings-pass.md`, settled on trunk `09e7d2ce` with a release build and
by reading the code against `lang.md`. L<n> is an entry of `findings.md`
at 12e2a18, R<n> a line of the README at 12e2a18, a letter one claim of
the entry. Where the split into claims is unclear, the reading is given.

## Not a defect by lang.md

- **L195e**, `const m` written for a key only after an `as` pattern: 2.15,
  a key is closed and a `const T` value fits a `const T` binder; both
  forms have one value form and the kernel takes both. Three instances
  after an `as` run with the right values.
- **L235a**, `known_at_index` defines `got` before the pattern: 2.10 and
  3.1, a read gives the value its steps find; core and kernel check the
  match again, so a disagreement would be LUS7001. Its path passes the
  kernel and prints the right value.
- **L716d**, `b8` and `ptrtoaddr` run on no LLVM here: section 5 asks them
  only where the LLVM in use has them; the backend turns them on for 22
  and 23 and is tested as text. No such LLVM is installed: a gap of
  coverage.
- **L716e**, the interpreter runs a spawned thread to its end: 4.2 gives
  no order between two `Host`s until a `join`, so that is one schedule it
  allows; the interpreter is a test tool, `lus run` builds with clang.
- **L785b**, a list literal, a repeat and the address of a field under an
  `Opened`: 4.8 and the row LUS4024 admit them; binding one makes a local
  cell, which is refused (LUS4024). Lends are retired (LUS4009).
- **L1143c**, `below_frozen` would follow from `thaw`: 4.6 lists it among
  the facts of `memory.lus`, and `thaw` asks `Splits(T)`, which 3.7
  refuses for a content with a `Host`, `Own`, `Cell`, …; so it is a basic
  fact. The model proves it (`frozen.v`).

- **L564b**, a bound call quoted and evaluated again is a new value
  (`quote_bound` and the renamer give a fresh `LetId`): 1.3 rule 6, such a
  call stands in code only and never in a type, and the kernel makes a new
  placeholder at each evaluation (`eval.rs`, `new_value`). So the core
  agrees with the kernel; keeping the identity would equate what the
  kernel keeps apart (settled with data #241).

## Closed

- **L224f**, `cong` over a bare list under `Init(Array, x)`: 1b99906a,
  test `elab_contents_goals.rs::two_contents_of_an_array_equal_cell_by_cell_are_equal_at_the_array`.
- **L235c**, a value of an asked `.Init(v)` holding unknowns a rewind
  undid: 4f48e6b9 (`forget_undone`), fixture
  `check/fail/a_content_written_in_the_call_is_compared_with_the_cells`.
- **L248b**, `dlist.lus` 17 to 23 s, 120 s in the kernel test: now 2.9 to
  3.3 s in all (`--timings`); the cache is cleared at each definition
  (`begin_definition`).
- **L265c**, `pub top: u64 = close(h = open(x = 1));`: LUS4021 as 2.2 asks,
  77436a83.
- **L284c**, `nat(len)` and `nat(held.len)` identified through an equation
  at `u64`: e0396c9a, test
  `elab_tokens_arrays.rs::a_read_at_a_field_equal_to_the_index_written_reads_what_was_written`.
- **L284d**, a split on an undecided `Eq(i, j)` for any goal: b7e77405,
  fixtures `holes/ok/a_read_over_a_write_at_an_undecided_index` and
  `holes/fail/a_read_over_a_write_whose_sides_differ`.
- **L420**, the table of 2.4 for a field of a class not known: 9f43310e
  (`held_in`); the case is LUS2019/LUS2018 in source now.
- **L497c**, a default on an implicit binder of an erased callee before
  unification: dcb9b598, e587d7ce, test
  `elab_instances.rs::the_expected_type_fixes_a_binder_of_an_erased_callee_before_its_default`.
- **L497d**, a waiting request that sees a default: cfcc406e, test
  `kernel.rs::a_hypothesis_fixes_a_binder_before_its_default`.
- **L497e**, a binder whose type becomes `Unit` when a request is
  answered: cfcc406e, test
  `kernel.rs::a_token_stuck_on_an_unknown_waits_for_the_propositions`.
- **L504d**, no core test of the fixes in `usage.rs` and `closed.rs`:
  95703125 adds them (`closed.rs`, `usage.rs`).
- **L521f**, an error path prints `cell._`: not reproduced; errors name
  the fields of a cell (`path_text`, `cell_field_text`).
- **L529a**: 9ffcfc78, tests in `elab_in_place.rs`. **L529b**, a search out
  of budget read as "not equal": 22364289, a limit of the compiler
  (LUS9003). **L529c**, `cast_before` under branch definitions:
  b1483226, fixture `check/fail/a_cast_before_an_error_in_a_branch_is_decided_outside_it`.
- **L564a**, the strict evaluator and a call that is no term: 7af7e417,
  test `computed.rs::the_kernel_counts_the_steps_the_checker_counted`.
- **L570**, `take` writes a token's path at any depth: f0626558.
- **L575**, a waiting request that opens a type of two constructors:
  2733edb8, test `elab_settled.rs::a_request_that_waits_finds_a_token_the_search_opens`.
- **L627c**, index and slice addresses in the strict evaluator: 8d7bdb25,
  fcd86502, test
  `elab_const.rs::a_function_the_checker_runs_reads_and_writes_through_the_address_of_an_element`.
- **L627j**, a leak inside a `const`: 59977fd0, fixture
  `check/fail/a_const_that_leaks_the_heap_of_the_checker` (LUS4001).
- **L732b**, a loop that is an action decided by a set filled while
  typing: 379f624f, test
  `refuse/actions.rs::a_loop_that_is_an_action_never_unfolds_in_a_global_typed_before_it`.
- **L785g**, length tests that need core terms built by hand: e87abc0b,
  28e7ff4e, `lus_kernel/tests/refuse/lengths.rs` (18 tests).
- **L812a**, passes that read `binder.ty` refuse a computed tuple type:
  321aee2a, 9b6056f3, `eval::binder_type`, tests `cut_types.rs`.
- **L832b**, the `atomic.rs` branch change has no test: e87abc0b, test
  `refuse/atomic.rs::the_kind_of_an_opened_is_read_where_a_branch_refines_it`.
- **L837b**, `marks.rs` counts only the value form of a `const`: efa5a53c.
- **R1851b**, pass errors print the wrong module: errors of an imported
  file are placed in that file, text and json.
- **R1857a**, `Value` drops by recursion: da869555, tests
  `a_deep_value_is_dropped_without_a_deep_stack` and
  `a_long_environment_is_dropped_without_a_deep_stack`.

## Real defects, sent to the lead that owns the file, now closed

- **L514d**, to backend #243: a call that is no term was not bound in
  front when a member's forward declaration came before the late
  action's. Closed by 0aaaef3c, on the trunk at aac7ae31.

## Found on the way, sent, now closed

- To elab #239: a hole inside a value given to an erased binder was
  LUS2021. Closed by 218b870c, on the trunk at eb988cf1.
- To backend #243: the address of an erased field of a cell was LUS9003,
  not LUS2038. Closed by 4939a399, fixture `the_address_of_an_erased_field`.
- From kernel #287's two claims:
  - to backend #243: the length of an erased array was not known without
    `std.memory` loaded. `array_len` is in the prelude now, with `Array`:
    903f0ad7, rule in `lang.md` 2.10 and `rationale.md` 2.10.
  - to backend #243: `array_as_content` read the written mark, not the
    held class, and a local array in an erased function was made a cell.
    Both closed by a7d934d0, which also fixes the message of
    `has_the_length`.
  - to elab #239: a cast argument for an erased array binder left a
    length-proof unknown. Closed by 26af3e56 (made cheaper by 658259ea),
    on the trunk at eb988cf1.

## Left items of the model

- **left.md:83**, the number of an address: `lang.v` said a number counts
  cells of one word; the cells are bytes since the machine of bytes, and
  `model/README.md` was right. The comment of `lang.v` is fixed. Step 5 of
  bytes is done: what it left, a cell that could still hold a word, step 7
  closes.
- **left.md:65**, the 25 `TODO` and `FIXME` comments in
  `model/theories/gpfsl/`: upstream's, kept as gpfsl wrote them, and said
  so in `model/README.md` ("What was copied").

## State now (resumed 2026-10-24)

Branch `classes-atkt1t-cf59qc` (and `-j27yuw`, the same commits). Trunk
merged at the start.

**Closed:**
- **left.md:71, any tracked content in an invariant:** 03e927a8. A code
  for each former of `types.v`, `CRun` added (a run of bytes: integers,
  `Byte`, `Ref`, `Option(Ref)`, plain types with a tag). The users moved
  over (`threads/spawn.v`). The order of levels stays: the two `Fail`
  checks hold, and a token reads no mask. README "What it gives up" and
  the paragraph on codes updated.
- **left.md:70, `.Sequential`:** aff6050a. Found that the machine's
  `SeqCst` is stronger than RC11 and than arm64 in two cases, and the
  second (a `.Relaxed` load, then a `.Sequential` load) is allowed on
  arm64 even with the `dmb ish` after the store: the `SeqCell` rules were
  unsound against the lowering. herd7 repro on Board, f_2z454mnt3g
  (`aarch64.cat`, `rc11.cat`, and the machine as `luminus.cat`). Settled
  with backend #396: a `Cell` at `.Sequential` is read as `AcqRel`
  (`reads_at`, `writes_at`, `cell_orders_not_sequential`, `*_order`
  lemmas in `std/atomic.v`) and lowers with no barrier; the `seq_*`
  instructions keep `SeqCst`, with `dmb ishld` before the read and `dmb
  ish` after the write on arm64. Backend writes lang.md 5, rationale 5
  and `atomic.rs`. OCaml does the same for its atomics (Note [MM] of
  `runtime/memory.c`).
- **left.md:83, :65:** already closed on the trunk at 8209da63 (below).
- **left.md:81, Peterson:** neither `lang.md` nor the library asks for it;
  only `proposal.md` said it would be proved. No extern states it.
- **D73 review** for loops #397: no soundness defect; one FOUND of
  completeness (no `map_insert`, `map_delete`, `map_ext`).
- Counts of externs checked against `std/` after the merge: unchanged.
- Full build from clean at aff6050a: 625 of 625 `Print Assumptions`
  closed under the global context.

- **The types of several constructors** (found here): `types.v` read only
  plain ones, through `run`, so the externs of `memory.lus` were not proved
  at a cell of `Option(Access(at, value))` and the like. `variants.v` has a
  former for each shape of section 5, `tagged`, `untagged` and `one_word`,
  generic over the `type`s of the records of the constructors, with every
  law of `type`; `tagged_records_layout` says the layout is the checker's.
  Their codes are in `tokens.v` (`CTagged`, `CUntagged`, `COneWord`).
- **`whole` at the one-word shape** (found here, FOUND to data #390): an
  empty constructor with a field held at `0` made `from_to_bytes` false.
  data writes `.OneWord(empty, full, none, held)` and `whole` over `none`
  (69f9f8d4); `layout.v` mirrors it.
- **The test audit of `lus_kernel`:** 9d498932, 46 tests dropped (1,445 →
  1,399 in nextest), line coverage of `src` unchanged at 90.90%. `a_vec_
  grows_and_is_read_in_the_checker` stays: the vector is already the
  smallest that copies an item; its time is the check of `std.vec`.
- **D73 review:** loops #397 takes the FOUND (`map_insert`, `map_delete`,
  `map_ext`, `agreed_known_same`).

## README "Reported, not confirmed", tried again on trunk 8a16afba

Each entry with what the trunk does now. A case that passed with no test
of a whole program is pinned by a `tests/holes/ok` case.

- `mut x = 1` and `mut r.item = 5` (LUS2002): pass. Pinned by
  `holes/ok/a_local_rebound_to_a_literal` and
  `a_field_of_a_local_rebound_to_a_literal`; the field form also by
  `lus_elab/tests/elab_rebind.rs`.
- Nested branches that each fill a cell: pass,
  `elab_nested.rs::a_cell_that_each_branch_fills_inside_a_block_is_full_after_it`
  (67540293), run again green.
- Arguments that grow at each nesting: stop at the walk's limit,
  `formation.rs::a_type_whose_arguments_grow_at_each_level_is_never_found_clear`
  and `a_reach_that_does_not_end_stops_at_the_limit_of_the_kernel`
  (8d5ff11), green. That is the rule of 3.6.
- A fuel inferred across a cycle of forward declarations: refused by rule.
  rationale 2.14 rejects an inferred measure across a cycle, and LUS5001
  says how each member writes its fuel.
- A call by the forward name in a function that has a label: reproduced,
  FOUND to elab #393; fixed by 4cb0ad3c (the label and the forward name
  are both back edges), fixture
  `holes/ok/a_forward_name_in_a_labelled_function_with_a_fuel`.
- An array with `update`s of stuck contents: what 3.1 and 3.5 state
  passes, `elab_full.rs::an_array_updated_over_cells_not_known_is_read_whole_where_they_are_filled`
  (67540293), green.
- Hole goals without module paths: a goal over another module prints
  `memory.size(u64)`; the prelude's names stand bare, as they are in scope.
  Pass errors are placed in the imported file (R1851b, above). The core
  printer writes no `p.val`.
- A tuple index against a tuple index, a let-bound tuple: R1853a above,
  `matching.rs::a_bound_tuple_matched_ties_its_names_to_its_fields`, green.
- `abort` as an exit: `match abort(status = 1) { }` with a vector and a
  local cell that cannot die in scope passes, as 2.6 says. Pinned by
  `holes/ok/a_branch_that_aborts_with_a_cell_that_cannot_die_in_scope`, and
  by `build/key_table`, `prophecy`, `sequential`.
- A loop's own result in the kernel: checked,
  `refuse/typing.rs::a_loop_whose_body_has_not_its_result_is_refused`.
- `Value` drops by recursion: R1857a above, green. `const count_down(n =
  100000)`: speed, moved (left.md, "Moved"). The step counts of the two
  evaluators: `computed.rs::the_kernel_counts_the_steps_the_checker_counted`
  (7af7e417), green.
- `lus check --root case=.`: no longer prints "lus: : not found". With a
  path it checks, with none it prints the usage, an empty root is LUS1013,
  and a missing file is "lus: nothing.lus: not found".
- Names from before `Content`: `lus_decide` ones gone (ed95eb7). No
  `FreeArray` and no `ERASED_*` in `lus_backend`; `Op::FreeArray` of
  `lus_core/src/strict/memory.rs` is the operation of today's
  `memory.free_array`, and the `ERASED_*` of `lus_diag` name LUS codes.
- The mutant "used binding at `0`": built, `Mutation::LetToZero`
  (e4a685c7), walk's.

- **The constant shape through `.ref`** (daeaea03, after layout's c9fddbdc
  on trunk c390dd2e): the generator reads the constant by name or through
  `entry = table.ref`. T2 2188 of 2188, 200 of 200 seeds.

- **Trunk e27cfd82:** T2 2197 of 2197, 200 of 200 seeds. Trunk eeb7a0ea
  merged after; externs of `std/` unchanged at both. Item 5 waits on elab's
  4eac535f; fa156de6 and db3d4923 are on the trunk.

- **Trunk 9d1ae3db** (LUS6011, a code address crosses to C): nothing in
  the model moves. `threads.spawn` and `join` are instructions of the
  table, lowered per state over `pthread_create` (lang.md 5), which
  LUS6011 exempts, and `spawn_spec` reads that lowering; no other extern
  the model proves takes or gives a function that runs. Externs unchanged.
- **Trunk 2777be5f** (a held array copied into a record field): 200 of 200
  seeds; externs unchanged.
- **Trunk c57b5711** (backend's fill of held values): 200 of 200 seeds;
  externs of `std/` unchanged.

- **A call that is a term, in hand (layout's new 2.10 rule):** covered. The
  model reads every value that a function that runs takes or gives as its
  words with `ty_rep v 1` and `ty_filled v` (README "The form of a
  statement"), whatever made it; `held`, `held_bounded` and `layout_apart`
  (`std/bytes.v`) take only that. The callee of such a call runs and gives
  its result at `1`/`*`, and each running argument is in hand or a number,
  so the result is a value a running function gave: the same premise, no
  new statement. That a body gives a filled result is the checker's part,
  as for every call; the model has no lemma per function of the program.

## The done-when, read on trunk 978bff1e

1. No lend, `Ptr`, twin or `Const`: met for the constructs. No grammar,
   checker, kernel or backend form is left; the hits are history ("Was",
   "Rejected"), the backend's `Ty::Ptr` (the LLVM pointer), and `const` of
   2.15. Open, for #389: the library function `vec.lend` (std/vec.lus:390,
   a Trade, not a lend), `examples/lend.lus`, and elab's tests that follow
   it keep the word. Also `compiler/Cargo.toml:28` names "M0.7".
   Ruled by #389: `vec.lend` and its example and tests keep the word
   (library code, not the construct); "M0.7" goes with messages' 71813cfa.
2. `check.sh`: met. Run here, exit 0: 7948 passed, 0 failed, 0 ignored. No
   `#[ignore]`, no `LATER`, `WAITS` or `KNOWN` list, no skip flag.
3. `lus check` of `std` and `examples`: met. Release, exit 0, nothing
   printed; kernel 2.1 s of 24 s (speed moved to the next round).
4. Every program builds and prints its `.expected` both ways: met. 19 of 19
   examples have a case, 53 more in `tests/build`; `build.rs` runs each with
   and without attributes (T2 2188 of 2188). Differential 200 of 200;
   mutants 159 of 159.
5. No LUS9001 reachable: not met on 978bff1e, being closed. Sites and claims:
   - `memory.rs:4219` scrutinee: reachable (a fixture), gone in c390dd2e.
   - `block.rs:698` nested unbound, `expr.rs:772`, `block.rs:2106`,
     `matching.rs:3143/3260` parser errors: unreachable, elab 4eac535f makes
     them LUS9003 with the reason.
   - `inductive.rs:1231` a type naming a local: LUS9003 in messages'
     fa156de6.
   - `lower/body/memory.rs:1278` held array not in one piece: unreachable
     since a03a48d9, LUS9003 in loops' db3d4923.
   - `memory.rs:3466` `.ref`, `block.rs:2042` index write, `expr.rs:263`
     list, `tokens.rs:2461` cast: only in a library without `Ref`, `List` or
     `cast`; with `std/` unreachable (probed).
6. Externs: met (639 of 639 closed).

Item 5 again on trunk d1dad6e9 (with 4eac535f, fa156de6, db3d4923, dc501054):
met but for the four sites of a library that lacks a name (`.ref`
memory.rs:3506, index write block.rs:2047, list expr.rs:263, cast
tokens.rs:2494), which messages #395 turns into an error of the rule. No other
emitter of LUS9001 is left, and no test expects it.
On trunk 31cd91cf the four are LUS1004 (layout 0016a75d): no emitter of
LUS9001 is left, and no test expects it. The code itself, its rows and the
helper with no caller go with messages' aa19b620.
On trunk 56f8477b LUS9001 is retired: no code, test or fixture names it; its
row in lang.md reads "retired", and rationale says why. Item 5 met.

## Step 18, corpus

Split with walk #391: model takes the differential generator
(`lus_testkit/src/generate.rs`, `lus_cli/tests/differential.rs`) and
parity; walk keeps D86 (`agree.rs`) and the mutants. clang 21 installs in
this container from apt.llvm.org, so the backend tests run here
(`LUS_CLANG=clang-21`).

- **The generator writes the new syntax:** six shapes added, each built
  with and without the facts and run through both evaluators:
  the `.Sequential` cell (`seq_share`, store, load, `compare_exchange`,
  `fetch_add`/`fetch_sub` where the value is known, each op under
  `in_none`/`at_elim`, the root mask taken and given back), `std.bytes`
  (`bytes_of`, `freeze_bytes`, `bytes.value`), a tail call by `self`, a
  top-level `const` array read in place, `alloca`, and an address
  exposed and taken back. `fill_case` now reaches counts past 4,096.
- **200 seeds:** 192 pass. The other eight (12, 41, 75, 86, 107, 117,
  165, 188) are one defect, LUS9002 in a dead branch after a shift
  (`v = x >> 26; match v < 6268809593410401455 { ... v - 6268... }`),
  FOUND to backend. No seed gives a wrong value.
- **Found by the generator:** the LUS9002 above, fixed by backend's
  38852398 (the key table compared two record types by conversion past
  its depth; build case `deep_fact_key`): 200 of 200 seeds pass on
  18259597 with this generator. And `entry = table.ref; match i < 4 {
  .Yes { entry[i] } ... }` was LUS4023, fixed by layout's c9fddbdc.
  `constant_case` reads `table[i]` until that reaches the trunk; then it
  goes back to `.ref`.
- `memory.size(T = u64)` is LUS2020: `size` takes its argument by
  position, as 2.3 says. Not a defect.
- Parity of the two checkers and the backend tests: green under clang 21
  on trunk 41ce3211.
- Counts of externs after trunk 41ce3211: unchanged (`memory` 58,
  `prelude` 10).
- **Parity measured** under clang 21 on trunk 41ce3211 (`parity.rs`): the
  loop of `binary_search` is 10 instructions to C's 11 on arm64, 11 to 12
  on x86-64, one load each, no call, no trap. Blessed with `LUS_BLESS=1`:
  the four goldens come out byte for byte the same, so they stand.
- **Trunk 978bff1e** (backend's LUS9002 fix on it): 200 of 200 seeds pass;
  T2 green (lus_testkit, lus_cli: 2188 of 2188 under clang 21). Externs of
  `std/` unchanged.
- **The mutex with tickets** (loops 1d4439b0, 6d4947b9; read for #389 and
  #397): no defect in `std/mutex.lus`. A ghost token inside the `At` of an
  `.Atomic` content is sound: ghost ownership is objective. `issued(total)`
  is a valid algebra (validity admits a frame, so it closes downward), and
  every `.Held` state needs a ticket whoever does the exchange. Remark,
  not a defect: `Lt(0, tickets)` is not needed for soundness.
- **Found here, mine: an `Own` of ghost state had no code.** A content of
  an invariant that holds an `Own` of any algebra (the mutex's tickets,
  `arc.lus`, `slots.lus`) was not covered by the model of `invariant.lus`:
  `tokens.v` had only `TCount`/`THandle`, the model's own count of `arc`.
  Closed: `pieces.v`, one camera for the pieces of every algebra over `M`
  (equal where the pieces join to the same value at each algebra, valid
  where they are of one algebra and join to a valid value), in `memG` at the
  erased values; `std/ghost.v` restated on it (same statements, no
  `algebraΣ` per program); `TOwn L γ a` in `tokens.v` (`own_code`, objective).
  `atomics/mutex.v` restated with tickets: `shared_store_held` gives the old
  content to the holder of the `Turn`; `mutex_cancel` takes every ticket and
  gives the flag at 0 with the data (`tickets_too_many`); the client ends the
  mutex with no lock. Full build: 639 of 639 `Print Assumptions` closed.
- **The count of `Print Assumptions`:** 632 at d3287eb4, 639 at bc135415,
  counted over every file (`assumptions.v` of `theories/`, `atomics/`,
  `std/`, `threads/`, and `wide.v`, `bytes.v`, `wide_lifting.v`). The
  "612" said before counted the four `assumptions.v` only. Gone: 3, for
  the camera of one algebra (`ghost.carrier_ra_mixin`,
  `ghost.carrier_update`, `ghost.subG_algebraΣ`), replaced by the one
  camera of `pieces.v`. Added: 10 (`pieces.pieces_ra_mixin`,
  `pieces_ucmra_mixin`, `piece_valid`, `piece_join`, `piece_update`,
  `shared_store_held`, `tickets`, `tickets_too_many`, `tokens.own_code`,
  `own_code_objective`). No extern lost its lemma: `ghost.make`, `cut`,
  `join`, `valid`, `update`, `forget` keep their statements word for word;
  only the camera in their context changed (`piecesUR M` for `carrierR
  A`).
- **"Reported, not confirmed" again on trunk 41ce3211:** the 24 tests
  that pin the list above pass (nextest, `lus_elab`, `lus_kernel`), the
  `holes/ok` cases pass in T2, `lus check --root case=.` prints the
  usage, and no name from before `Content` is back. Nothing reproduces.

## State at the pause (2026-10-21)

Branch `classes-atkt1t-cf59qc`. Everything below is on it.

**Closed:**
- The 33 claims of "not settled" and kernel #287's two claims: above.
  Each defect is sent and closed on the trunk.
- `left.md:83` (a number counts bytes) and `left.md:65` (the TODOs of
  gpfsl are upstream's): on the trunk at 8209da63.
- The test audit of group D, fed to walk #242 for its batch 2 and not yet
  on the trunk:
  - `lus_decide`: 43fe368c, 172 → 139 tests, coverage unchanged at 93.67%.
  - `lus_core`: 145d9d34, 1,269 → 1,161 tests, coverage 88.77% → 88.76%,
    which is exactly the dead code removed.
  - The clock tests: 172f8939 (strict counts steps) and 9f9902c4 (omega
    bounds its work by 4·n³).

**In progress:**
- **The test audit of `lus_kernel`:** not started in substance. Its run
  was cut at the baseline coverage, and no file was changed.
  - Base it on the trunk at 4483c6c2 or later, where the split of
    `mutants.rs` is a `harness = false` target.
  - Leave these files, which other sessions change: `src/value.rs` and
    `src/eval.rs` (kernel #287); `tests/source.rs` and
    `tests/computed.rs` (data #241); `tests/mutants.rs`;
    `tests/tracked_fields.rs`, `agree.rs`, `const_steps.rs`,
    `open_branches.rs`, `lengths_given.rs`, `array_lists.rs`,
    `key_places.rs` (#287); `tests/nested_invariants.rs` (#289); and the
    `every_why` test module of `src/lib.rs`.
  - A kernel test that repeats a core test stays.
  - Also to look at, without editing: `computed.rs`
    `a_vec_grows_and_is_read_in_the_checker` (39 s). Would a smaller vector
    keep what it checks?
- **`left.md:71`, any tracked content in an invariant:** `wip` at abb25d81,
  merged in 80971f3e. The model does not build with it.
  - `invariants/tokens.v` has a code for each type former of `types.v`:
    word, integer, byte, ref, option_ref, unaligned, array, record over a
    list of field codes, erased, token and whole token.
  - Left: move the users of the codes over (the generic sections, the
    signature of soundness, `CAny` in `std/invariant.v`, `std/moves.v`,
    `std/atomic.v`, `threads/*`, `atomics/*`), prove the laws of each new
    code, check that the stratification stays sound, update
    `model/README.md` "What it gives up", and run the full build with every
    `Print Assumptions` closed.

**Next:**
- **`left.md:70`, RC11's `seq_cst`:** state RC11's order in the model and
  prove the weaker statement of `.Sequential`. Then tell backend #243 that
  the full barrier after a `.Sequential` store on arm64 can go: the
  standard mapping is `stlr` with no extra `dmb`.
- **The model's counts:** 229 externs, 177 assumed, all "same". Keep them
  in step with `std/` after each merge of the trunk.
