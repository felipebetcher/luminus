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

- **L644e, kernel side.** `in_hand` stops at a constant's name (data 464f67d,
  `cells.rs`, `tests/in_hand.rs`, `tests/mutants.rs`); lands with group A.
- **Group D, the tests.** Audits of every crate (loops, model, this session's
  agent) and one test per case of each corpus (libtest-mimic) with a nextest
  slow-timeout of 60 s. Before: 5905 tests in 2992 s on 4 loaded cores.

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
