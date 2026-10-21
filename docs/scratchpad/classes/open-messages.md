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
