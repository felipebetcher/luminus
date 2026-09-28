# Review of K7: the kernel's `const`

The WP is `c2.md` K7, landed in commit `c73ee7d`. It was built apart
from E5 (`8fe90db`), from `lang.md` alone. Read the row K7 of `plan.md`
section 7 for what it says is owed, and do not report those items unless
they are worse than the row says.

Read `c2.md` sections E5 and K7; `plan.md` 3.2 (the bullets on `const`,
the step limit); `lang.md` 2.11, 2.15 and 0 (the trusted parts), and
`docs/scratchpad/compiler/m7.md` (what the kernel is for).

Look hardest at:

- K8's equations in the kernel's evaluator and conversion, and whether
  they agree with the core's (`lus_core/src/eval.rs`) at every edge: an
  equation the kernel grants and the core does not, or the other way.
- the kernel's strict evaluator: its limit, its answer on a term that is
  not closed, a crash on a deep term, agreement with `lus_core/src/strict.rs`.
- a key's closedness at a call and a `const` value form where the
  elaborator put it: can the kernel be made to accept a `const` whose
  value form is not the value of its term?
- `lus_kernel/tests/strict.rs`: tests that pass for the wrong reason.
