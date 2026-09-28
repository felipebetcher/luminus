# Review of E4: recursion, with the fuel inferred

The WP is `c2.md` E4, landed in commit `9f01937` (its brief was
`briefs/e4.md`; the kernel side, K6, is `c079027`). Read the row E4 of
`plan.md` section 7.

Read `c2.md` R1, E4 and K6; `recursion.md` S4 to S9; `calls.md` C4;
`plan.md` 3.2 (the bullets "Termination" and "An inferred fuel on a
function"); `lang.md` 2.8, 2.14 and 8 (LUS5001, LUS5002, LUS5005).

Look hardest at:

- the rewind: can anything made during the first elaboration (a meta,
  a hole, a level, a deferred cast, a measure search, a `run.closed`
  entry, a diagnostic) survive into the second, or be lost that should
  stay? `define_until_it_ends` and its loop: can it fail to end?
- the fuel: is the synthesized `Acc` sound (can a program that does not
  end be accepted: a measure that goes down on one path only, a call
  hidden in a lambda, a jump of S4 that owes the outer loop's decrease)?
  Is a function's fuel invisible to callers, and to the printer and the
  holes' goals?
- S4 in `recursion.rs`: which positions pass tail position into an inner
  loop; a call of the outer label from a non-tail position of the inner
  body.
- LUS5005: what it lists, and whether a definition with LUS5005 can
  still reach the backend or the kernel.
- that a cycle of forward declarations gets no fuel, as the report says,
  against `lang.md` 2.8 and `calls.md` C3.
