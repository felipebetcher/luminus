# Review of E5: `const` in the core and the elaborator

The WP is `c2.md` E5, landed in part in commit `8fe90db`. Read the row
E5 of `plan.md` section 7 for what it says is owed, and do not report
those items unless they are worse than the row says.

Read `c2.md` sections E5 and K7; `const.md` K1 to K9; `plan.md` 3.2 (the
bullets on `const`, keys, the step limit); `lang.md` 2.11 (the equations
of the machine externs on literals), 2.15 (constants and keys, entire)
and 0 (the trusted parts).

Look hardest at:

- K8's equations in `eval.rs` and conversion: does any reduce on
  something that is not a literal, or give a wrong result at the edges
  (`u64` overflow, `sub_u64` below zero, `half_u64` of an odd number,
  `add_u64_checked` at the boundary)? Is the opaque proof term of a
  `.Yes(p)`/`.No(p)` something a program could forge or misuse?
- `strict.rs`: the step limit, a `Fix` unrolled by iteration, a term that
  is not closed reaching it, a crash on a deep term.
- `closed.rs` and LUS2028: what counts as closed (a key, an erased
  binder, a transparent binding) and what never reduces; false positives
  on ordinary programs.
- LUS2029 naming the head; LUS2030 for a key's argument; LUS2018 for
  `const` inside `const`, on a value form, on a `Zero` term.
