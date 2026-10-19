(** Ghost state over any algebra: [std/ghost.lus].

    | The library | The model |
    | [Name] | [gname] |
    | [Algebra(M)] | [algebra M]: the same fields, with the same laws |
    | [Own(algebra, name, value)] | [Own A γ a]: [own γ a] at the camera of [A] |
    | [make], [cut], [join], [valid], [update], [forget] | the same names |

    An [Algebra(M)] is a resource algebra whose equality is the equality
    of [M] and whose core is total: its laws are those of [RAMixin], one
    for one. [core_more] is the witness that the core grows with a value.
    So [Own] is the [own] of Iris at that camera, and each move is the
    rule of Iris for it.

    [Own] is objective: it is ghost state, and does not depend on what a
    thread has seen. The lemmas are stated for a signature that has the
    camera of the algebra, [inG Σ (carrierR A)], which [algebraΣ] gives,
    and [soundness_threads_program] of [std/invariant.v] is the soundness
    of a program over such a signature. *)

From iris.algebra Require Import cmra updates.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.base_logic.lib Require Import own.
From luminus.gpfsl.base_logic Require Import vprop.
From iris.prelude Require Import options.

(** [Algebra(M)], field for field. *)
Record algebra (M : Type) := Algebra {
  alg_join : M → M → M;
  alg_valid : M → Prop;
  alg_core : M → M;
  alg_core_more : M → M → M;
  alg_assoc a b c : alg_join (alg_join a b) c = alg_join a (alg_join b c);
  alg_comm a b : alg_join a b = alg_join b a;
  alg_valid_part a b : alg_valid (alg_join a b) → alg_valid a;
  alg_core_left a : alg_join (alg_core a) a = a;
  alg_core_twice a : alg_core (alg_core a) = alg_core a;
  alg_core_grows a b :
    alg_core (alg_join a b) = alg_join (alg_core a) (alg_core_more a b);
}.
Global Arguments alg_join {_} _ _ _.
Global Arguments alg_valid {_} _ _.
Global Arguments alg_core {_} _ _.
Global Arguments alg_core_more {_} _ _ _.

(** The camera of an algebra. The carrier is [M] under a name of its own,
    so that the operations of two algebras over one [M] are not confused. *)
Section camera.
  Context {M : Type} (A : algebra M).

  Definition carrier : Type := M.
  Canonical Structure carrierO : ofe := leibnizO carrier.

  Local Instance carrier_valid : Valid carrier := alg_valid A.
  Local Instance carrier_pcore : PCore carrier := λ a, Some (alg_core A a).
  Local Instance carrier_op : Op carrier := alg_join A.

  Lemma carrier_ra_mixin : RAMixin carrier.
  Proof.
    apply ra_total_mixin.
    - by eauto.
    - intros x y1 y2 Hy. apply leibniz_equiv in Hy. by subst.
    - intros y1 y2 Hy. apply leibniz_equiv in Hy. by subst.
    - intros y1 y2 Hy. apply leibniz_equiv in Hy. by subst.
    - intros a b c. symmetry. apply (alg_assoc _ A).
    - intros a b. apply (alg_comm _ A).
    - intros a. apply (alg_core_left _ A).
    - intros a. apply (alg_core_twice _ A).
    - intros a b [c Hc]. apply leibniz_equiv in Hc. subst b.
      exists (alg_core_more A a c). apply (alg_core_grows _ A).
    - intros a b. apply (alg_valid_part _ A).
  Qed.

  Canonical Structure carrierR : cmra := discreteR carrier carrier_ra_mixin.

  Global Instance carrier_discrete : CmraDiscrete carrierR.
  Proof. apply discrete_cmra_discrete. Qed.

  Global Instance carrier_total : CmraTotal carrierR.
  Proof. intros a. by eexists. Qed.

  (** What [update] asks is a frame-preserving update. The library asks it
      of every frame that is a value. With no frame it follows: a value is
      itself joined with its core. *)
  Lemma carrier_update (a b : carrierR) :
    (∀ f, alg_valid A (alg_join A a f) → alg_valid A (alg_join A b f)) →
    a ~~> b.
  Proof.
    intros Hf. apply (proj2 (cmra_discrete_total_update _ _)).
    intros f. apply Hf.
  Qed.
End camera.

(** The camera of an algebra in a signature. A program that makes ghost
    state of the algebras [A1], ..., [An] is proved in every signature
    that has [algebraΣ] of each, beside the model: the [G] of
    [soundness_threads_program]. *)
Definition algebraΣ {M : Type} (A : algebra M) : gFunctors :=
  #[GFunctor (carrierR A)].

Global Instance subG_algebraΣ {M : Type} (A : algebra M) Σ :
  subG (algebraΣ A) Σ → inG Σ (carrierR A).
Proof. solve_inG. Qed.

Section ghost.
  Context {M : Type} (A : algebra M).
  Context `{!inG Σ (carrierR A)}.
  Local Notation vProp := (vProp Σ).

  Definition Own (γ : gname) (a : M) : vProp := ⎡own γ (a : carrierR A)⎤%I.

  Global Instance Own_objective γ a : Objective (Own γ a).
  Proof. apply _. Qed.

  (** [make]: a new ghost state, from a value that is valid. *)
  Lemma make a : alg_valid A a → ⊢ |==> ∃ γ, Own γ a.
  Proof.
    intros Ha. rewrite /Own.
    iMod (own_alloc (a : carrierR A)) as (γ) "H"; first done.
    iModIntro. by iExists γ.
  Qed.

  Lemma cut_join γ a b : Own γ (alg_join A a b) ⊣⊢ Own γ a ∗ Own γ b.
  Proof.
    rewrite /Own -embed_sep. f_equiv. exact: (own_op γ (a : carrierR A) b).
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
    rewrite /Own. iIntros "H". by iDestruct (own_valid with "H") as %Ha.
  Qed.

  (** [update]: a value goes to another that every frame allows. *)
  Lemma update γ a b :
    (∀ f, alg_valid A (alg_join A a f) → alg_valid A (alg_join A b f)) →
    Own γ a ⊢ |==> Own γ b.
  Proof.
    intros Hf. rewrite /Own -embed_bupd. f_equiv.
    by apply own_update, carrier_update.
  Qed.

  (** [forget]: an [Own] is given up. The logic is affine. *)
  Lemma forget γ a : Own γ a ⊢ True.
  Proof. by iIntros "_". Qed.

  (** Two holders hold the join, so the join is valid. *)
  Lemma valid_both γ a b : Own γ a -∗ Own γ b -∗ ⌜alg_valid A (alg_join A a b)⌝.
  Proof. iIntros "Ha Hb". iApply valid. iApply join. iFrame. Qed.
End ghost.
