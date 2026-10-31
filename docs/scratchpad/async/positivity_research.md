# Strict positivity through a stuck `match`: Rocq, Agda, Lean 4

Question: a constructor argument type contains a `match` on a variable (parameter, index or earlier
field) that does not reduce. The inductive `T` occurs in a branch, or in the scrutinee. Is it accepted?

Method. I read the kernel sources on GitHub `master` (raw files, 2026-10-31): Rocq `kernel/indtypes.ml`,
Lean 4 `src/kernel/inductive.cpp`, Agda `src/full/Agda/TypeChecking/Positivity.hs` and
`Positivity/OccurrenceAnalysis.hs`, `Positivity/Occurrence.hs`. No prover is installed here, so nothing
was run. Verdicts come from the code, plus issue reports where cited.

## Summary table

| System | Positive example (`A => T`, `B => nat`) | Negative variant (`B => T -> nat`) | `T` in the scrutinee |
|---|---|---|---|
| Rocq | rejected | rejected | rejected |
| Lean 4 | rejected | rejected | rejected |
| Agda | accepted, only as a function in the same `mutual` block | rejected | rejected (argument occurs `Mixed`) |

Rocq and Lean 4 do not look inside a stuck match. Agda's rule is the one proposed for Luminus.
## Rocq (`kernel/indtypes.ml`)

Rejected. The kernel reports `Non strictly positive occurrence of "T" in ...`.

- `check_positivity_one` (l.220) defines `check_strict_positivity` (l.226). It starts with
  `decompose_app_list (whd_all env c)` and dispatches on the head `x`.
- Heads handled: `Prod` (l.229, domain must not mention the block, via `weaker_noccur_between`, l.42),
  `Rel` (an inductive of the block, l.243), `Ind` (nested, l.266), primitive containers (l.273).
- Any other head goes to the last arm (l.276-284): accepted only if neither the head nor its arguments
  mention the block (`noccur_between`), else `failwith_non_pos_list`. Its comment: "the positivity check
  gives up".
- `whd_all` reduces a `match` whose scrutinee is a constructor, so that branch is then checked. A `match`
  on a variable stays a `Case` head, falls into the last arm, and is rejected if `T` is anywhere inside
  it: branches, scrutinee or return clause. Branches are never inspected separately.
- So a stuck match is accepted only when `T` does not occur in it. That is the same for the positive and
  the negative variant.

Known and open as a wish, not as a soundness problem:
- rocq-prover/rocq#1433, "Positivity condition expected to go through case analysis". Open since
  2002 (BZ#215), labels `part: kernel`, `kind: enhancement`. Duplicates: #16998 (match and fix, 2022),
  #20974 (exactly this shape: `match l with [] => True | _::t => P (rev t) end`, 2025), #4701.
- Read through WebFetch summaries, not the raw comments (the GitHub API was refused in this sandbox):
  - Herbelin (2002): the check does not look through `match`/`let`; a stuck match is rejected.
  - Boutillier (2012) asked whether it is sound and implementable. No answer is in the thread.
  - Gross (2016): conservative over CIC, since a type-valued `match` can be re-encoded as an inductive family.
  - Herbelin (2019): the feature is wanted.
  - Pédrot (2019): abandoned an attempt. A new node for `match` is needed in the kernel's recursive-argument
    tree (`Rtree`, `wf_paths`), and "still nebulous".
  - SkySkimmer and Herbelin (2019) discussed what the elimination scheme (recursor) would be.
  - The blocker is the recursor and the guard condition, not consistency. No maintainer exhibits a
    counterexample.
- Manual, "Positivity Condition" (Inductive types chapter): "T converts to (X_j t_1 ... t_q)",
  "T converts to forall x:U, V" and nested `I a_1..a_r`. There is no clause for `match`.

## Lean 4 (`src/kernel/inductive.cpp`)

Rejected: "arg #n of 'C' contains a non valid occurrence of the datatypes being declared".

- `environment::add_inductive` (l.1223) runs `check_uniform_ind_occs` (l.122), then
  `elim_nested_inductive_fn` (l.973), then `add_inductive_fn`, whose `check_constructors` (l.444) calls
  `check_positivity` (l.424) on every field (l.475).
- `check_positivity(t)`:
  1. `t = whnf(t)`.
  2. No inductive of the block inside (syntactic `has_ind_occ`, l.408): fine.
  3. `is_pi`: the domain must not contain the block; recurse on the body.
  4. `is_valid_ind_app` (l.369): head is the inductive applied to the parameters, and no occurrence in the
     indices. The index check is the fix for lean4#2125.
  5. Otherwise throw (l.436).
- A `match` is a matcher definition. It unfolds through `casesOn` to `K.rec` applied to the fvar `k`,
  which is stuck. `whnf` does not remove `T` from the branches, so it is neither a `Pi` nor an inductive
  application, and it reaches step 5. Same for both variants and for `T` in the scrutinee.
- Nested occurrences are syntactic only. `is_nested_inductive_app` (l.1011) wants a constant inductive
  head with `T` in a parameter. It never calls `whnf`, and throws if the parameters contain loose bound
  variables (l.1040, "cannot contain local variables"). A stuck `casesOn` is not that shape either.
- The kernel comment at l.117-121 says `whnf` can erase an occurrence, e.g. `(fun _ => Unit) (T Nat)`.
  Hence the separate syntactic uniformity check on every occurrence.
- Zulip, "valid occurrence of the datatypes" thread: a `def` wrapper can be used only if unfolding reaches
  an inductive application (Mario Carneiro, in a summary of the thread). This is the same whnf-then-shape
  rule. I found no Lean issue about `match`/`casesOn` in a constructor field specifically.

## Agda (`Positivity.hs`, `Positivity/OccurrenceAnalysis.hs`, `Positivity/Occurrence.hs`)

Agda has no inline `match` in terms. The equivalent is a function with clauses, which must sit in the
same `mutual` block as `T`, since its body mentions `T`.
`mutual data T : Set where C : (k : K) -> F k -> T; F : K -> Set; F A = T; F B = Nat`.
By the source this is accepted. I did not run it.

- `checkStrictlyPositive` (Positivity.hs l.57) builds an occurrence graph (`buildOccurrenceGraph`). The
  data type is rejected if `transitiveOccurrence g (DefNode q) (DefNode q)` is `<= JustPos`
  (l.186-188), i.e. any non-strictly-positive loop.
- Lattice (Occurrence.hs): `Mixed <= JustNeg/JustPos <= StrictPos <= GuardPos <= Unused`.
  Constructor field types are normalised first (OccurrenceAnalysis.hs l.814). Then
  `occurrences` (the `Term` instance, l.469) walks them.
- `Def d es` for a function `d` of the block (l.496-531): adds the edge `DefNode d`, and each argument
  is analysed under the occurrence of `ArgNode d i`. For a non-mutual function it uses the stored
  `defArgOccurrences` (l.534-568).
- `computeDefOccurrences` (l.731) walks each clause body of `F`. `mutualDefOcc` (l.457) starts at
  `StrictPos` for functions. So `T` in a clause body is a strictly positive edge `F -> T`, giving the
  loop `T -> F -> T`.
- `Pi a b` (l.573) puts the domain under `JustNeg`. A branch `T -> Nat` gives a negative loop, so the
  type is rejected.
- Matched arguments: `addClauseArgMatches` (l.589) marks every properly matched argument of `F` as
  occurring `Mixed`. If the scrutinee mentioned `T`, `T` would flow into a `Mixed` slot and be rejected.
  A scrutinee that is a variable such as `k` is harmless. This matches the proposed side condition.
- Not traced: extended lambdas and `case_of_` (lifted to aux functions; unconfirmed whether they join the
  block), and the `--no-occurrence-analysis` branch (l.757-767, source comment "this looks dodgy?").
- Manual, "Positivity Checking": by default Agda analyses how functions use their arguments (`Vec`, an
  unused argument of `F`). Nothing about pattern-matching functions as such.
- Could not confirm: the 2012 agda mailing-list thread "Positivity check" (a mutual `mu'` and a decoding
  function that failed; list server returned 403, I only have a search summary). Unverified.

## Soundness notes

Published or reported:
- lean4#2125 (fixed by #2127): `T` in its own index is unsound. Proof of `False` from `C : Bool -> Type`,
  `c : C (f (C false))` with `f α := Nonempty α`. This is the hazard of the scrutinee or indices
  depending on `T`. Both Lean (`is_valid_ind_app`) and the proposed rule exclude it.
- Rocq#1433: the only soundness argument on record is the re-encoding as an inductive family (Gross,
  2016). Nobody has produced a counterexample for the "all branches positive, scrutinee `T`-free" rule.
- Blanqui, "Inductive types in the Calculus of Algebraic Constructions" (arXiv cs/0610073): general
  positivity conditions for types defined by rewriting. I confirmed only the abstract and scope, not that
  it covers type-level `match` on a variable.
- I found no paper proving exactly this rule for CIC with large elimination.

My argument (not sourced):
- Read `T = mu X. Sum_{k:K} F_k(X)`, where `F_k(X)` is the branch chosen by `k`. A strictly positive
  functor stays strictly positive under a sum over an already-defined type `K`. The branch is chosen
  before `X` is used, so the shape cannot depend on `T`. Substituting concrete values later reduces the
  match to one branch, and strict positivity of each branch survives substitution.
- It breaks if the scrutinee, the indices or the match return clause mention `T`, because then the shape
  depends on the thing being defined (the lean4#2125 pattern). Those must be rejected.
- A branch that is itself a stuck match is checked recursively, with the same side conditions.
- The real cost is outside consistency: Rocq's blocker is the recursor and `Rtree`. Any recursion
  principle or structural-recursion check must treat a field of type `match k with ...` as a subterm
  only where the type reduces to `T`, after `k` is refined. Or the inductive hypothesis must be the
  same `match`. Whether Luminus generates recursors is for the language design to decide.

## Recommendation

1. Sound, by the argument above, but not established practice in Rocq or Lean. Both reject any
   occurrence under a stuck match, through the "give up" arm. Agda's occurrence graph accepts the
   function-with-clauses equivalent. So the rule matches Agda's established behaviour and extends Rocq and
   Lean, where it is a long-standing request (#1433) blocked on recursors, not on soundness.
2. State the rule as: whnf the field type. If the head is a stuck `match` (or a function reduced to one),
   then (a) the scrutinee, the indices and the return clause do not mention the block, (b) every branch
   satisfies the strict-positivity rule for the block, applied recursively. Otherwise use the ordinary rule.
3. Keep the other restrictions unchanged (no `T` in indices of `T`, uniform parameters). Branches may bind
   variables freely. Decide separately how recursion over such a field is justified; that stalled Rocq.
4. Tests: positive branch accepted; `T -> nat` branch, `T` in scrutinee, `T` in return clause rejected;
   a nested stuck match; a constructor scrutinee (reduces, then ordinary check); `T` applied to indices.
