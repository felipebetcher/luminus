# Open items of walk (#242)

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

## Open, in progress

- **Group D, second batch.** Commits 4483c6c..5b923a4 on this branch (merged
  in 7a4b41a), cherry-picked onto the trunk 4483c6c:
  - e5d1354 (elab 4f14333) and 28ff2ff (kernel 39d654a): L566, a field of a
    value held tracked, as the table of 2.4 says; they gate together.
  - c01183c (kernel 0426367): why each case of `agree.rs` `KNOWN` is by design;
    91ecc6f (kernel 17d0b63): open-kernel.md.
  - 6d4de12 (model 43fe368): lus_decide audit, 172 → 139 tests.
  - 5c19bb2 (model 145d9d3): lus_core audit, 1,269 → 1,161, four dead
    functions; 109501d and 5b923a4: the strict loop and the omega chain count
    steps or work, not seconds.

  T3 green on 4483c6c..6d4de12 (fmt, clippy, nextest 7891 passed). T4 was
  stopped at its start by the pause. To resume: merge the trunk into
  5b923a4, run `LUS_CLANG=/usr/bin/clang-21 compiler/check.sh`, and push to
  `classes-atkt1t` as a fast-forward.
- **Group D, what is left.** Model's lus_kernel audit (#244, on 4483c6c, not
  yet fed); it goes in a third batch, cherry-picked onto the trunk.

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
