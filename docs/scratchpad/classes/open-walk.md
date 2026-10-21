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

## Open, in progress

- **Speed, second batch.** Kernel by instruction count (9.49G → 7.84G on
  vec.lus so far); native integer operations in the kernel's strict evaluator
  (2.11, steps of 2.15 unchanged); a cache of "is a type" or of inferred types
  by term and context; the core's `may_not_end` walk; delayed parts of the
  core's strict evaluator, after data's core-items.
- **L644e, kernel side.** `ConstantFrozen` and `cells::array_content` from the
  text of 2.10, 2.15 and 4.6; lands with the core's side.

## Moved to the next round

- **The fact in a field of data** was the open case of LUS4028 and is closed by
  the strict rule; nothing moved.
