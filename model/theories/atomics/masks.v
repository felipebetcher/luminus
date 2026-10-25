(** [Mask(thread, bound)] of [std/invariant.lus], read over the two
    families of the model.

    In the library a thread holds one token, [Mask(thread, bound)], at
    [.Top] while every invariant of the thread is closed, and opens with it
    the invariants of both kinds. In
    the model the masks are of two families. The mask of the family of the
    thread is held by the thread. The mask of the family [Shared] is
    handed by a step of the thread, at any bound, and is owed back whole at
    that bound when the step ends ([vlwp_atomic], [vlwp_tracked]).

    The reading of the token: [Mask(thread, bound)] is [masks k bound bs],
    the mask of the thread at [bound] and, while a step lends it, the mask
    of [Shared] at some [bs] that is not below [bound]. Outside a step it
    is the mask of the thread alone, [local_mask k bound].

    With this reading the rules of the library are lemmas:

    - [open] of an [.Atomic] invariant lowers both masks to its level.
      Its [Opened] is not held beside the mask of [Shared] at the bound
      the step lent ([opened_not_whole]). So it is closed before the step
      ends: an [.Atomic] invariant is open across tracked moves and one
      atomic instruction, and no more.
    - [open] of a [.Local] invariant lowers the mask of the thread alone.
      Nothing of it is owed to a step, so it stays open across any number
      of instructions. *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.threads Require Export local.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

Section masks.
  Context {code : Type} `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (k b bs l : nat) (c : code) (n : name) (dq : dfrac).
  Implicit Types (tid : thread_id) (E : coPset) (e : expr).

  (** [Mask(thread, bound)], while a step lends the mask of [Shared]. *)
  Definition masks k b bs : vProp := local_mask k b ∗ mask Shared bs.

  (** [Opened(name, .Atomic, thread, bound)]: the two masks go back to
      where they were. *)
  Definition opened_atomic n c k b bs : vProp :=
    opened n c bs ∗ (local_mask k (level n) -∗ local_mask k b).

  (** ** The kind [.Atomic] *)

  Lemma create_atomic c k l b bs `{!Objective (interp mask c)} :
    below c l → l < bs →
    interp mask c -∗ masks k b bs ==∗
    ∃ n, ⌜fam n = Shared ∧ level n = l⌝ ∗ invariant n c ∗
         stake n (DfracOwn 1) ∗ masks k b bs.
  Proof.
    iIntros (??) "Hc [$ Hm]". by iApply (create_shared with "Hc Hm").
  Qed.

  Lemma open_atomic n c k b bs dq :
    fam n = Shared → level n < b → b ≤ bs →
    invariant n c -∗ stake n dq -∗ masks k b bs -∗
    interp mask c ∗ opened_atomic n c k b bs ∗ stake n dq ∗
    masks k (level n) (level n).
  Proof.
    iIntros (???) "Hi Hs [Hl Hm]".
    iDestruct (open_shared with "Hi Hs Hm") as "($ & $ & $ & $)"; [done|lia|].
    iDestruct (mask_lower _ (level n) with "Hl") as "[$ $]". lia.
  Qed.

  Lemma close_atomic n c k b bs `{!Objective (interp mask c)} :
    fam n = Shared →
    interp mask c -∗ opened_atomic n c k b bs -∗
    masks k (level n) (level n) -∗ masks k b bs.
  Proof.
    iIntros (?) "Hc [Ho Hw] [Hl Hm]".
    iDestruct (close_shared with "Hc Ho Hm") as "$"; [done|].
    by iApply "Hw".
  Qed.

  Lemma cancel_atomic n c k b bs :
    fam n = Shared → level n < bs →
    invariant n c -∗ stake n (DfracOwn 1) -∗ masks k b bs -∗
    interp mask c ∗ masks k b bs.
  Proof.
    iIntros (??) "Hi Hs [$ Hm]". by iApply (cancel_shared with "Hi Hs Hm").
  Qed.

  (** An [.Atomic] invariant that is open is not held beside the mask the
      step lent, whole. *)
  Lemma opened_atomic_not_whole n c k b bs b' :
    fam n = Shared → opened_atomic n c k b bs -∗ masks k b' bs -∗ False.
  Proof.
    iIntros (Hn) "[Ho _] [_ Hm]". rewrite -Hn.
    iApply (opened_not_whole with "Ho Hm").
  Qed.

  (** ** The kind [.Local(thread)] *)

  Lemma create_local_masks c k l b bs :
    below c l → l < b →
    interp mask c -∗ masks k b bs ==∗
    ∃ n, ⌜fam n = Thread k ∧ level n = l⌝ ∗ invariant n c ∗
         stake n (DfracOwn 1) ∗ masks k b bs.
  Proof.
    iIntros (??) "Hc [Hl $]". by iApply (create_local with "Hc Hl").
  Qed.

  Lemma open_local_masks n c k b bs dq :
    fam n = Thread k → level n < b →
    invariant n c -∗ stake n dq -∗ masks k b bs -∗
    interp mask c ∗ opened n c b ∗ stake n dq ∗ masks k (level n) bs.
  Proof.
    iIntros (??) "Hi Hs [Hl $]". by iApply (open_local with "Hi Hs Hl").
  Qed.

  Lemma close_local_masks n c k b bs :
    fam n = Thread k →
    interp mask c -∗ opened n c b -∗ masks k (level n) bs -∗ masks k b bs.
  Proof.
    iIntros (?) "Hc Ho [Hl $]". by iApply (close_local with "Hc Ho Hl").
  Qed.

  Lemma cancel_local_masks n c k b bs :
    fam n = Thread k → level n < b →
    invariant n c -∗ stake n (DfracOwn 1) -∗ masks k b bs -∗
    interp mask c ∗ masks k b bs.
  Proof.
    iIntros (??) "Hi Hs [Hl $]". by iApply (cancel_local with "Hi Hs Hl").
  Qed.

  (** ** The step that lends the mask *)

  (** One atomic instruction. The thread holds its mask at some bound, the
      step lends the mask of [Shared] at that bound, and takes it back
      whole. The mask of the thread may end at another bound: an
      invariant of the thread opened here stays open. *)
  Lemma masks_atomic tid E e k b (Φ : nat → val → vProp) `{!Atomic e} :
    ↑histN ⊆ E → to_val e = None →
    local_mask k b -∗
    (masks k b b ={E}=∗
      WP e @ tid; E {{ v, |={E}=> ∃ b', masks k b' b ∗ Φ b' v }}) -∗
    vlwp tid E e (λ v, ∃ b', local_mask k b' ∗ Φ b' v).
  Proof.
    iIntros (??) "Hl H". iApply (vlwp_atomic _ _ _ _ b); [done|done|].
    iIntros "Hm". iMod ("H" with "[$Hl $Hm]") as "H". iModIntro.
    iApply (wp_wand with "H"). iIntros (v) ">(%b' & [Hl $] & HΦ)".
    iModIntro. iExists b'. iFrame.
  Qed.

  (** Tracked moves with no instruction, before an expression that still
      has a step to take. *)
  Lemma masks_tracked tid E e k b (Φ : val → vProp) :
    to_val e = None →
    local_mask k b -∗
    (masks k b b ={E}=∗ ∃ b', masks k b' b ∗
      (local_mask k b' -∗ vlwp tid E e Φ)) -∗
    vlwp tid E e Φ.
  Proof.
    iIntros (?) "Hl H". iApply (vlwp_tracked _ _ _ _ b); [done|].
    iIntros "Hm". iMod ("H" with "[$Hl $Hm]") as (b') "[[Hl $] H]".
    iModIntro. by iApply "H".
  Qed.
End masks.
