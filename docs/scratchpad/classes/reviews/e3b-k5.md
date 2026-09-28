# Review of E3b and K5 (`e21aabc`, with `811d4bd`, `3afcac4`)

No soundness hole found. The decisions the findings needed are the rows
"review of E3b" of `plan.md` 3.1.

1. **A stuck index equation followed by a dependent index builds a
   hypothesis that is not well typed (LUS7001).** `lus_elab/src/matching.rs:1137`
   (`index_answer`, the type of each later equation read at the
   scrutinee's indices, line 1171), the same in `same_constructor` (1209,
   1238), and the kernel's `hypotheses` (`lus_kernel/src/matching.rs:349`),
   which refuses it at `is_type`. Case:
   ```
   Tag = type (n: Nat) { T(k: Nat): Self(.Succ(k)), };
   Pair = type (n: Nat, t: Tag(n)) { Mk(m: Nat): Self(.T(k = m), n = .Succ(m)), };
   f = function (a: Nat, b: Nat, t: Tag(add(a, b)), x: Pair(t, n = add(a, b))) -> Nat {
       match x { .Mk(m = m) { m } }
   };
   ```
   The branch gets `_'1: 0 Eq(Tag(add(a, b)), t, T(m))` with `T(m): Tag(Succ(m))`.
   Decided: such a later equation is dropped with every one after it
   (lang.md 2.6); the elaborator and the kernel agree on the list.
2. **Regression: a hole inside a branch of a `match` on a recursive call
   is refused by the kernel's ending (LUS7001 "a recursive call or a loop
   call breaks the rules of recursion").** `e21aabc^` accepts it; the core
   accepts it. Look at how `lus_kernel/src/ending.rs` (`parts`, `Pieces`)
   treats hypothesis types and the `Decided` goal.
   ```
   g8 = function (n: Nat) -> Nat {
       match n {
           .Zero { 0 }
           .Succ(k) {
               match self(k) {
                   .Zero { 1 }
                   .Succ(j) { fact: Lt(j, add(j, 1)) = _; j }
               }
           }
       }
   };
   ```
   Without the hole it is accepted; any hole under the inner branch fails.
3. **Tests.** `OpenEquationKept` in `lus_kernel/tests/mutants.rs:131`
   and `:1310` reverses an `Eq`; `the_hypotheses_of_a_branch_are_mutated`
   discards the verdict (`let _ = judge(...)`). Add the mutant `c2.md` K5
   names (a solved branch given the index equations instead of `Eq(e,
   .C(fields))`, must refuse) and rename the other. No kernel test that
   a hypothesis counts at `Zero` (a body using it at runtime, refused).
   No case with two dependent indices and a stuck first equation; none
   with a hole under a `match` on `self(..)`.
4. **Printing.** `compiler/tests/holes/fail/an_equality_that_needs_a_lemma.expected`
   prints the core's dump syntax in an error (`=>`, `,`, constructors
   without the dot, hypotheses as `with (_: 0 Eq(..))`). Decided: in an
   error a `match` prints in the grammar of 2.1 with no hypothesis. The
   same in `lus_elab/tests/elab_holes.rs`'s expected hypothesis texts:
   `Eq(both(), (_'1, high))`, `Eq(decide_le(), Yes)` (a checker-made name,
   a call printed with no arguments).
5. **Minor.** `is_empty_type` (`lus_elab/src/holes.rs:2545`) and the
   kernel's `is_empty` (`arith.rs`) take any type with no constructor.
   Decided: the prelude's `Empty` only.

Found right: the kernel's owed hypotheses (one `Eq` for a solved branch,
the open ones in order for a stuck one, one for a tuple, none for a
catch-all), wrong count `Malformed`, wrong `Eq` `Mismatch`; the `Empty`
problem reads the hypotheses from the context; the `Eq(Nat, 0, 1)`
stand-in cannot make a refutation pass; every reader of a branch body
pushes the hypotheses and counts their levels.
