# Open items: messages and the search

Items of `findings.md` as of 12e2a18. Each one was checked on the trunk
`classes-atkt1t` at 09e7d2c.

## Closed

- **L318e, L363.8b**, the LUS3001 of a division prints `Empty`. Closed by
  2b1cab1: a failed goal written as a function type shows the goal as
  written. `tests/elab/fail/a_division_by_a_variable.expected` shows
  `goal: NotZero(b)` with the counterexample `nat(b) = 0`.
- **L471c**, a constructor through a some-type that fixes no parameter
  says `?1`. Closed by 8a197f0: the message is "cannot infer `items`;
  write `Stack(...)`", with `binder` and `write` (test
  `a_constructor_that_fixes_no_parameter_left_out_is_refused` of
  `elab_some_types.rs`). The `unknown: ?n` that is left is right by
  `lang.md` 8: the LUS2002 row lists "the unknown that stayed open", and
  `?n` is how the `waiting` equations write it. An ordinary binder left
  out prints the same (`tests/elab/fail/implicit_that_nothing_fixes`).
- **L309a, L354a**, with 24 atoms hypotheses are dropped and a true goal
  is refused. Closed by abd0628: `MAX_ATOMS` is gone, and every atom is
  sorted into the classes of the closure. This matches `lang.md` 3.1,
  "A limit never answers that a goal does not hold". Fixtures
  `..._of_the_scope_is_compared_with_the_closure` and
  `..._term_of_the_scope_is_put_to_arithmetic` in `tests/holes`.
- **L1083**, rule 3 of the search. Its scope was decided by c9a875b:
  `lang.md` 4.6 compares an address, a `Nat`, an `Int` and a `Part` by
  3.2 and 3.1, and any other fixed argument by conversion only.
  `rationale.md` 4.6 rejects comparing every argument. The `Nat` and
  `Int` half of the rule was not built, because `same_argument` took
  anything that was not an address by conversion. Closed by 4bdfab8, with
  `elab_tokens_numbers.rs`: an equation, two bounds, an `Int`, a token
  not proved equal, no proof (LUS4018), and two proved (LUS4020).
- **L1123b-class**: none.

## Found, not mine

- `.Vec(..)` written in another module where `Vec(T = u64)` of `std.vec`
  is expected says "a tuple type has no constructors" (LUS2024, empty
  `constructors`). The constructor `Vec` is not `pub`, and the error
  should say so. Fixed by `lus_elab` in 899e3890: LUS1005, a constructor
  that its type's module does not export (`lang.md` 2.9).

## Speed of a statement outside the holes

Measured in release on c0c7e20. The own time of a statement (from its
start to the next one's, minus `Decide::run`) grows with its scope:
widths.main about 1 ms at 10 locals, 9 ms at 75, 24 ms at 175, 44 ms at
275; vec.grow 4 ms at 25, 15 ms at 75, 40 to 45 ms at 125. Zonking the
types of the locals once per statement changes less than 10%.

Closed:
- 12b3de6: `Ctx::closed_over` found each binder of a new unknown by a
  search of every local, the square of the scope per unknown.
- eb895ab: `hypotheses::fresh_env` made an environment of the whole depth
  for each hypothesis read; it is shared by depth.
Together, "types and holes": widths 2955 to 2620 ms, vec 7313 to 6912 ms.

Moved to the round of fast compilation (the language comes first). The
shares are of widths.lus under callgrind, inclusive:
- `Ctx::site_here` and `hypotheses::in_scope`, 9.5%: each hole site
  gathers every hypothesis of the scope again (`gather` 6.0%,
  `refinements` 2.1%). The plan, agreed with elab and layout: a per-local
  cache in `Reads` (`reads.rs`), under its rules, built on layout's
  change of it.
- `moves::step_of`, 4.9%: each call scans every local for an `Eq` of
  addresses. The plan: an index of address equations by forced side in
  the same per-local state. Backend, which owns `moves.rs`, agreed.
- Unknowns applied to the spine of the whole scope: `apply_spine` is 25%
  of the program, through forcing and quoting (`unify::mentioned_metas`
  4.0%, `Ctx::rename` 2.5%, `call::Binders::under` 2.8%). That is the
  design of unknowns over the whole scope, in `lus_core` eval.
