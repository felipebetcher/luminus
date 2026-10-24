# Open items of walk (#242, then #391)

Each item is closed, with its commit, or moved to the next round, with why.
Commits are on `classes-atkt1t-6ga50z` and, unless marked, on the trunk.

## Closed

- **S3, one walk over the formation of a type.** Kernel 21bcdcb, core 4354054.
  `Objective(Loop(.No))` refused; `holds_code` by the same rule.
- **NoMask (4.8).** Core c63dbb5 and the walk; kernel aea4b60; std 99b0512.
- **L: `magnitude_same`, `AtomicUpdate`.** In the prelude and `trade.lus`, with
  lang.md 4.9 and rationale.
- **C (core) and K (kernel) of language-left.md**, every item but those of S2
  step 1 and the lengths of lists: see the commits of `fix(core)` and
  `fix(kernel)` through 9cef94d.
- **LUS4028, the rule of capture.** Strict, in both checkers apart: every
  mention, any class, a type variable only by a fact, a token held at 0
  objective (model: `objective_capture`). 2.5, 3.8 and rationale; arc and
  `vec.lend` take `Objective(T)`.
- **Rule 6 of 1.3.** A closed argument read as it computes (92d5f75); a field
  read off a closed record (core 2e89ec6, kernel 4a56d92); loops and
  definitions by one reading (`running.rs`).
- **The findings pass, core:** L483b (3.6 depth computed), L521d, L812e
  (visibility), L587 (46af37e), L431, L627a/b/d/e/f/m (2.15 memory), L827
  (lazy delta, both checkers).
- **The findings pass, kernel:** R1844 (8d5ff11), the tests built by hand
  (e87abc0), L837a/b (strict evaluator; 379f624, ec70159), L732b (action loops
  from the term), the `stays` call (a233d62).
- **The old vocabulary and the ignored tests.** 8abb2b5: no lend, `Ptr`, twin
  or `Const` of the old language; no `#[ignore]`; the mutant table is an
  example.
- **Speed, first batch.** Kernel 4.0 → 3.1 s (b244f33); core passes
  1.86 → 0.84 s (410b7d3), on the trunk at fbb0cbca. cfdea49 (the scan for a
  call that is no term) goes through data's next feed.

- **Speed, second batch, as far as it went.** Kernel 9.49G → 7.84G Ir on
  vec.lus (df98a4a); a spine and a call's arguments of one or two kept in place,
  `Few<T>`, 6.58G → 6.38G Ir of `check_program` on vec.lus, malloc and free
  29.9% → 22.6% of the kernel, wall 7.63 → 7.37 s (6960d4a, through data's
  group A).
- **L644e, kernel side.** `in_hand` stops at a constant's name (data 464f67d);
  on the trunk with group A (37b150f).
- **Group D, first batch.** On the trunk at 4483c6c, T4 green (check.sh 7922
  passed, 1766 s). Audits of lus_diag 27, lus_testkit 5, lus_syntax 66,
  lus_elab 49 (loops), lus_cli 9, lus_backend 4 (this session), coverage of
  non-test lines unchanged in each; one test per case of each corpus
  (libtest-mimic, `<old test>::<case>`); `compiler/.config/nextest.toml`
  names a test over 60 s. Suite under nextest: 5905 tests in 2992 s before,
  7874 in 1525 s after, slowest 841 s → 192 s. And the three items below.

- **left.md:42, L640.** A direct test of the part `clone` met as a stale
  unknown: `elab_tokens_by_part.rs`, seen failing with LUS9003 without the
  quote-then-eval of `wanted` in `another_part` (f46623d, in group D).
- **left.md:43, L657c.** Two `.Sequential` invariants one inside the other:
  the accepted case and LUS4029 were in `elab_atomic_invariant.rs`; the
  shared count (LUS4024) is added there, and both in lus_kernel `atomic.rs`
  from source (6787427, in group D).
- **left.md:60, the `LATER` of `check_fail.rs`.** Rule 5 of 1.3 asks at most
  one constructor that fits, not fields at `0`, so the checker is right and
  the case was stale. The same program is accepted in `elab_erased.rs`; the
  case and `LATER` go (a5d080d, in group D).

- **Group D, third batch.** On the trunk at 99039713, T4 green (check.sh,
  7775 passed): D86, the empty lists of waiting cases (bd9574d7, 24e8c867),
  left.md:62, the step-17 `Access` refusal, model's b089b10f (lus_kernel
  audit; the model built here with no axiom).
- **Group D, sixth batch.** On the trunk at 74c77433, T4 green (check.sh,
  7986 passed): model's 0c1f5fe5 (the generator's constant shape through
  `entry = table.ref`).
- **Group D, fifth batch.** On the trunk at eeb7a0ea, T4 green (check.sh,
  7978 passed): origin/classes-y7xtmu and kernel's 45fadf31.
- **Group D, fourth batch.** On the trunk at b559b1ff, T4 green (check.sh,
  7966 passed): the mutants of the new rules and their judge, kernel's
  d642cf96/8ef1db0f/6d45bfc3, model's 2c7d7e87 (built here, no axiom).
- **The first train.** The trunk went to 7c8bb004 by fast-forward, T4
  green (check.sh, 7783 passed).
- **Group D, second batch.** 4483c6c..5b923a4 (L566 in elab and kernel, the
  reasons of `KNOWN`, the lus_decide and lus_core audits, two step-counting
  tests), merged with the trunk 4c3c3ba and the notes of D73 and D86:
  candidate 7c8bb004. T3 green (fmt, clippy, nextest 7783 passed, 1949 s).
- **left.md:42, :43, :60** are on the trunk: bbe67d93 (L640), 5f295be7
  (L657c), a5d080d2 (the stale `LATER` case).
- **left.md:61**, an array or a repeat in a branch with `as`, was LUS9003
  (repro sent to elab); messages closed it at 59ba786 (`elab_as_arrays.rs`),
  on its way through group B.
- **D86, `agree.rs`.** Types are compared on well-formed terms only; the
  eight malformed terms are refusals the kernel gives for the rule each
  breaks (`Mismatch`, `Coverage` with its constructor, `Malformed`,
  `Class`); `KNOWN` is gone. Source forms: `mismatch_in_a_declared_binding`
  (LUS2001), `a_constructor_with_no_branch` (LUS2014),
  `a_branch_that_indices_rule_out` (LUS2003), and two new fixtures,
  `a_mark_the_type_cannot_have` (LUS2018) and
  `too_few_fields_for_a_tuple_pattern` (LUS2008). Branches out of order have
  none. 2b3a5fc2 on `walk-d86`, T1 green; T2 with the next batch.
- **left.md:80**, the step-17 refusals. Backend closed it first (3b8bb71b,
  `a_last_handle_with_no_fence_ends_the_invariant_and_not_the_cell`), so my
  copy of `arc.lus` for the same refusal went. "A `Stake` moved by a
  `.Relaxed` write refused" is stale against lang.md 4.10 (8678-8681), which
  lets `.Relaxed` move what is objective, a `Stake` among it. What 4.10
  refuses is an `Access` moved so:
  `holes/fail/an_access_released_with_no_fence_is_not_objective`, LUS3007 at
  `released_objective` (0e7a29ea).
- **left.md:62**, the stale comments of `zonk.rs` and `elab.rs` (2b3a5fc2);
  the one of `elab_fail.rs` goes with the empty lists below.

## Open, in progress

- **compiler.md against the code, for the close** (trunk 9d1ae3db). §4
  read in full: 4.1-4.2 and 4.3-4.4 each by an audit, its findings checked
  here before they went out. FOUND to data (8: lus_core in 4.1-4.3, among
  them `Frozen` and the `Above` of memory.lus listed as tokens, and
  `lus_core::valid` placing record fields by its own rule), to elab (7: the
  search, moves and facts of 4.2, and the 16-field depth missing from §6),
  to kernel (the externs trusted of bytes in 4.4 lack `value_piece`,
  `value_number`, `as_*`, `pack`/`unpack` laws, `retype`; two stale
  comments of `size.rs`), to backend (one module path). §3.6 and §5 on
  LUS6011 hold; §5's count, 120 rows and 20 retired, holds. §3.3 has no
  claim that the value in hand or LUS2038 contradicts.
  Data fixed its eight in 00966992 (read here). Elab passed the seven of
  4.2 to data, whose section it is, and checks the 16-field limit itself.
  Kernel's feed ead9e346 fixes 4.4 and `size.rs`, and carries the kernel
  side of "a call given values is in hand" (53971074, with lang.md
  5f192adb); merged here, T2 green on lus_kernel and lus_cli (3662).
  Backend fixed the module path (2c98af61), data points 1-6 of 4.2
  (cd9e1d53); point 7, the 16-field limit, is elab's.
- **The close, one candidate, walk the only integrator.** Merged on this
  branch over the trunk a2fb8978: layout 2ff015cc (two LUS9002), data
  38764281 (compiler.md 4; `open_branch` under a key's copy). To come:
  backend's `fix-keys` with 2c98af61. Data's 3413d1df is merged on top
  of 38764281 (written hypotheses read as index unification reads them). Elab's
  bc51ab12 is merged: LUS4023 (dbde65e4) and the 16-field point, fixed
  (the search reads every field; a type that holds itself or the depth
  limit gives LUS9002), with its row in compiler.md 6. Tests-profile's `checked` profile (42528df)
  came first and is merged: the T4 runs under it. Then the speed README, `git rm -r docs/scratchpad/classes/`
  and one T4.
- **What the close waited on (before the plan above):** layout's LUS9002 fixes (through elab),
  elab's LUS4023, data's `open_branch` under a key's copy, then backend's
  `fix-keys` with the helpers dropped.
- **Paths into `docs/scratchpad/classes/`** outside it: none. `CLAUDE.md`
  names `docs/scratchpad/<round>/` in general, which stays.
- **Rule of the train (from #389):** the trunk is pushed only after
  `check.sh` exits 0 on that exact commit, read from its exit code; a
  second worktree has its own `CARGO_TARGET_DIR`. Each of my trunk pushes
  read `exit 0` from the code of `check.sh` on the commit pushed, and my
  side worktree builds into `/workspace/target-a`.
- **Kernel's a006ed69** (the kernel side of 2.6: hypotheses checked before
  the refinement) rides data's 2.6 candidate with elab's side, not this
  branch.

- **The mutants of the new rules** (`lus_kernel/tests/mutants.rs`,
  2a15c952). Four mutations that must be refused, each refused for its own
  rule: an order its instruction does not admit (`Order`), at the call or
  through keys that pass it on (the build case `an_order_a_key_passes_on`
  gives the corpus one); a key given a variable (`Key`); a `const` with
  another value form (`Const`); the table of actions turned over
  (`Actions`, L471b). At a direct call, a wrong order is refused by the
  types first (a load's result names its order); only a key passed on
  reaches the check of instances.
- **The judge of the mutants was wrong.** It rebuilt the signature by hand
  and lost modules, devices, known names and objectivity; with it the
  kernel refused unrelated globals in 7 programs (std+examples among
  them), so every must-refuse mutant there passed for refused at the last
  check. Now a clone with one body replaced (`replace_global_body`, behind
  lus_core's `testing`, c1594306; asked data). Two mutants it had hidden
  were flaws of the mutations, not of the kernel: a part swapped for one
  of the same value, and a list given the proof of a list that is the same
  through a `let` or an array view. No accepted mutant is left: no FOUND
  for the kernel from the mutants.
- **FOUND to kernel, closed by 45fadf31:** `check_program` given a subset
  of the globals admitted an order passed on by a global outside the
  subset; the order walk now types such a global when it reaches it.
- **With 45fadf31 the order mutant of `an_order_a_key_passes_on` is
  refused for `Order` at the check of `main` alone**, as the whole run
  refuses it.
- **A capture mutant was tried and dropped**: a variable bound in a lambda
  or a local function replaced by an outer one of the same type, held in
  the program. In the corpus (5 places) the kernel refuses it by
  `Mismatch` first: the variable stands in the type of a binding. It tests
  typing, not the capture of 2.5, which kernel's `captures` suite reaches
  by changing one term of an accepted program.
- **Not built as mutants yet:** the rules of memory forms and tokens with
  no mutation (`Dies`, `Whole`, `Cut`, `NoPart`, `Cell`, `Atomic`,
  `Sequential`, `Stored`, `Subjective`, `Hidden`, `Capture`, `Chosen`).
  The fixtures of `lus_kernel/tests/refuse` cover them one by one. D73's
  kinds of field are in std, so the generic mutations reach them.
- **Step 18 with model.** Model takes the differential generator and
  parity; walk keeps the mutants.

## Moved to the next round

The owner put the speed of the checker and the kernel after a complete
language. What was in flight:

- **One environment frame per call in the kernel.** About 1M of 10.6M blocks
  are cells of one bound value; estimate 2–3% of the kernel. Touches the users
  of `Env::split`.
- **Native integer operations in the kernel's strict evaluator** (2.11, steps
  of 2.15 unchanged), and a cache of "is a type" or of inferred types by term
  and context. Not started.
- **The core's `may_not_end` walk.** A seen set made it slower by Ir and was
  reverted (98c06cd); no other change tried.
- **Delayed parts of the core's strict evaluator** keep only the variables
  their term mentions. Waited on data's core-items; not started.
- **The fact in a field of data** was the open case of LUS4028 and is closed by
  the strict rule; nothing moved.
