(** The world over the propositions of Iris.

    [world.v] is built in any logic that the propositions of Iris embed
    into. Here that logic is Iris itself, and the embedding is the identity.
    This is the world of a machine whose propositions do not depend on the
    thread: every family keeps a content as it is, and only the family
    [Shared] is used. *)

From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import adequacy.
From luminus.invariants Require Export logic.
From iris.prelude Require Import options.

Section embed.
  Context {Σ : gFunctors}.

  Definition plain_embed : Embed (iProp Σ) (iProp Σ) := λ P, P.

  Lemma plain_embed_mixin : BiEmbedMixin (iPropI Σ) (iPropI Σ) plain_embed.
  Proof. split; rewrite /embed /plain_embed; try done; solve_proper. Qed.

  Global Instance plain_bi_embed : BiEmbed (iPropI Σ) (iPropI Σ) :=
    {| bi_embed_mixin := plain_embed_mixin |}.
  Global Instance plain_bi_embed_bupd : BiEmbedBUpd (iPropI Σ) (iPropI Σ).
  Proof. by intros P. Qed.

  Lemma plain_embed_eq (P : iProp Σ) : ⎡P⎤ ⊣⊢@{iPropI Σ} P.
  Proof. done. Qed.
End embed.

(** Every family keeps a content as it is. *)
Global Program Instance plain_keeps {Σ} : Keeps (iPropI Σ) :=
  {| keep _ P := P |}.

Section plain.
  Context `{!irisGS_gen hlc Λ Σ, !levGS Σ code, !Universe (iPropI Σ) code}.
  Implicit Types (s : stuckness) (E : coPset) (e : expr Λ) (b : nat).
  Implicit Types (Φ : val Λ → iProp Σ).

  (** Between two steps: every invariant, closed. *)
  Global Instance plain_at_rest : AtRest Σ := closed Shared.

  (** The atomic step with the [Mask] of the thread: the step hands the
      mask of any bound, and takes it back at that bound. *)
  Lemma lwp_atomic s E e Φ b `{!Atomic (stuckness_to_atomicity s) e} :
    to_val e = None →
    (mask Shared b ={E}=∗ WP e @ s; E {{ v, |={E}=> mask Shared b ∗ Φ v }}) ⊢
    lwp s E e Φ.
  Proof.
    iIntros (He) "H". iApply lwp_atomic_world; [done|]. iIntros "Hw".
    iDestruct (closed_mask Shared b with "Hw") as "[Hm Hw]".
    iMod ("H" with "Hm") as "H". iModIntro.
    iApply (wp_wand with "H"). iIntros (v) ">[Hm $]". by iApply "Hw".
  Qed.

  (** Tracked moves before an expression that is not yet a value. *)
  Lemma lwp_tracked s E e Φ b :
    to_val e = None →
    (mask Shared b ={E}=∗ mask Shared b ∗ lwp s E e Φ) ⊢ lwp s E e Φ.
  Proof.
    iIntros (He) "H". iApply lwp_tracked_world; [done|]. iIntros "Hw".
    iDestruct (closed_mask Shared b with "Hw") as "[Hm Hw]".
    iMod ("H" with "Hm") as "[Hm $]". by iApply "Hw".
  Qed.

  (** Tracked moves after the last step of an expression. *)
  Lemma lwp_tracked_post s E e Φ b :
    to_val e = None →
    lwp s E e (λ v, mask Shared b ={E}=∗ mask Shared b ∗ Φ v) ⊢ lwp s E e Φ.
  Proof.
    iIntros (He) "H". iApply lwp_tracked_post_world; [done|].
    iApply (lwp_wand with "H"). iIntros (v) "H Hw".
    iDestruct (closed_mask Shared b with "Hw") as "[Hm Hw]".
    iMod ("H" with "Hm") as "[Hm $]". by iApply "Hw".
  Qed.
End plain.

(** A program proved in this logic is safe on the machine. The proof starts
    from an empty world, and picks what the codes mean. *)
Theorem plain_adequacy Σ Λ code `{!invGpreS Σ, !levGpreS Σ code} e σ φ :
  (∀ `{Hinv : !invGS Σ} `{Hlev : !levGS Σ code} κs,
     ⊢ |={⊤}=> ∃
         (stateI : state Λ → list (observation Λ) → iProp Σ)
         (fork_post : val Λ → iProp Σ)
         (U : Universe (iPropI Σ) code),
       let base : irisGS Λ Σ :=
           IrisG Hinv (λ σ _ κs _, stateI σ κs) fork_post (λ _, 0)
                 (λ _ _ _ _, fupd_intro _ _)
       in
       stateI σ κs ∗ lwp NotStuck ⊤ e (λ v, ⌜φ v⌝)) →
  adequate NotStuck e σ (λ v _, φ v).
Proof.
  intros Hwp. apply (lwp_adequacy Σ Λ _ _ _ (λ _, 0)). intros Hinv κs.
  iMod (reg_init (code:=code)) as (γ) "[Hr _]".
  iMod (Hwp Hinv (LevGS Σ code _ γ) κs) as (stateI fork_post U) "[Hσ Hwp]".
  iModIntro.
  iExists (IrisG Hinv (λ σ _ κs _, stateI σ κs) fork_post (λ _, 0)
             (λ _ _ _ _, fupd_intro _ _)),
    (plain_at_rest (levGS0:=LevGS Σ code _ γ)).
  iFrame "Hσ Hwp". do 2 (iSplit; [done|]).
  by iApply (reg_rest_closed (PROP:=iPropI Σ)).
Qed.
