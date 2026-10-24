(** Ghost state over any algebra: [std/ghost.lus].

    | The library | The model |
    | [Name] | [gname] |
    | [Algebra(M)] | [algebra M]: the same fields, with the same laws |
    | [Own(algebra, name, value)] | [Own A γ a]: [own γ] of the piece [(A, a)] |
    | [make], [cut], [join], [valid], [update], [forget] | the same names |

    An [Algebra(M)] is a resource algebra whose equality is the equality
    of [M] and whose core is total: its laws are those of [RAMixin], one
    for one. [core_more] is the witness that the core grows with a value.
    [Own] is the [own] of Iris at the camera [piecesR M] of [pieces.v],
    which holds the pieces of every algebra over [M]: so an [Own] of any
    algebra has a code, and is a content of an invariant. Each move is the
    rule of Iris for that camera.

    [Own] is objective: it is ghost state, and does not depend on what a
    thread has seen. The lemmas are stated for a signature that has the
    camera [piecesUR M]. The model has it at the erased values, [mem_piecesG]
    of [machine.v], so every program has it. *)

From iris.algebra Require Import cmra updates.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.base_logic.lib Require Import own.
From luminus.gpfsl.base_logic Require Import vprop.
From luminus Require Export pieces.
From iris.prelude Require Import options.

Section ghost.
  Context {M : Type} (A : algebra M).
  Context `{!inG Σ (piecesUR M)}.
  Local Notation vProp := (vProp Σ).

  Definition Own (γ : gname) (a : M) : vProp :=
    ⎡own γ (Pieces [(A, a)] : piecesUR M)⎤%I.

  Global Instance Own_objective γ a : Objective (Own γ a).
  Proof. apply _. Qed.

  Global Instance Own_timeless γ a : Timeless (Own γ a).
  Proof. apply _. Qed.

  (** [make]: a new ghost state, from a value that is valid. *)
  Lemma make a : alg_valid A a → ⊢ |==> ∃ γ, Own γ a.
  Proof.
    intros Ha. rewrite /Own.
    iMod (own_alloc (Pieces [(A, a)] : piecesUR M)) as (γ) "H".
    { by apply piece_valid. }
    iModIntro. by iExists γ.
  Qed.

  Lemma cut_join γ a b : Own γ (alg_join A a b) ⊣⊢ Own γ a ∗ Own γ b.
  Proof.
    rewrite /Own -embed_sep -own_op. f_equiv. by rewrite piece_join.
  Qed.

  (** [cut] and [join]: an [Own] of a join is the two [Own]. *)
  Lemma cut γ a b : Own γ (alg_join A a b) ⊢ Own γ a ∗ Own γ b.
  Proof. by rewrite cut_join. Qed.

  Lemma join γ a b : Own γ a ∗ Own γ b ⊢ Own γ (alg_join A a b).
  Proof. by rewrite cut_join. Qed.

  (** [valid]: what is held is valid. The fact is pure, so it holds for
      every thread, and the premise [objective] of the library is not
      used. *)
  Lemma valid γ a : Own γ a ⊢ ⌜alg_valid A a⌝.
  Proof.
    rewrite /Own. iIntros "H". iDestruct (own_valid with "H") as %Ha.
    iPureIntro. by apply piece_valid.
  Qed.

  (** [update]: a value goes to another that every frame allows. *)
  Lemma update γ a b :
    (∀ f, alg_valid A (alg_join A a f) → alg_valid A (alg_join A b f)) →
    Own γ a ⊢ |==> Own γ b.
  Proof.
    intros Hf. rewrite /Own -embed_bupd. f_equiv.
    by apply own_update, piece_update.
  Qed.

  (** [forget]: an [Own] is given up. The logic is affine. *)
  Lemma forget γ a : Own γ a ⊢ True.
  Proof. by iIntros "_". Qed.

  (** Two holders hold the join, so the join is valid. *)
  Lemma valid_both γ a b : Own γ a -∗ Own γ b -∗ ⌜alg_valid A (alg_join A a b)⌝.
  Proof. iIntros "Ha Hb". iApply valid. iApply join. iFrame. Qed.
End ghost.
