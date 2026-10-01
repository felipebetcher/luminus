(** Why [create] asks that the depth of the content be below the level.

    This file takes the rules of [world.v] in the shape the library states
    them, with masks as tokens, and drops the one premise on depth: any
    content may be put in an invariant. It then proves [False].

    The content that does it is a function that takes the mask above the
    invariant and gives a contradiction. Its depth is the bound of that
    mask, which is above the level, so [create] of [world.v] refuses it.

    The proof is the second paradox of [iris.bi.lib.counterexamples], due
    to Yusuke Matsushita, which shows that an invariant of Iris has to open
    under a later. Here nothing is under a later, and the premise on depth
    is what stands in its place. *)

From iris.bi Require Import bi updates.
From iris.proofmode Require Import proofmode.
From iris.prelude Require Import options.

Section paradox.
  Context {SI : sidx} {PROP : bi} `{!BiBUpd PROP, !BiAffine PROP}.
  Implicit Types P : PROP.

  (** The mask at the level of the invariants, and the mask at a bound
      above it. *)
  Context (low high : PROP).

  Context (name : Type) (inv opened : name → PROP → PROP).
  Hypothesis inv_persistent : ∀ i P, Persistent (inv i P).

  (** [create] with no premise on the content. *)
  Hypothesis create : ∀ P, P ∗ high ⊢ |==> ∃ i, inv i P ∗ high.
  Hypothesis open : ∀ i P, inv i P ∗ high ⊢ P ∗ opened i P ∗ low.
  Hypothesis close : ∀ i P, P ∗ opened i P ∗ low ⊢ high.

  (** A ghost state of two states, that moves once from the first to the
      second. *)
  Context (gname : Type) (start finished : gname → PROP).
  Hypothesis start_alloc : ⊢ |==> ∃ γ, start γ.
  Hypothesis start_finish : ∀ γ, start γ ⊢ |==> finished γ.
  Hypothesis finished_not_start : ∀ γ, start γ ∗ finished γ ⊢ False.
  Hypothesis finished_persistent : ∀ γ, Persistent (finished γ).

  (** The logic is sound: holding the mask does not prove [False]. *)
  Hypothesis consistency : ¬ (high ⊢ |==> False).

  (** A kept function from the mask above to a contradiction. *)
  Definition bad : PROP := □ (high ==∗ False).

  (** The content: not yet started, or the bad function. *)
  Definition content (γ : gname) : PROP := start γ ∨ bad.

  Lemma finished_bad γ i : finished γ ∗ inv i (content γ) ⊢ bad.
  Proof using All.
    iIntros "[#Hf #Hi] !> Hh".
    iDestruct (open with "[$Hi $Hh]") as "([Hs|#Hb] & Ho & Hl)".
    { iDestruct (finished_not_start with "[$Hs $Hf]") as %[]. }
    iDestruct (close with "[$Ho $Hl]") as "Hh"; [by iRight|].
    by iApply "Hb".
  Qed.

  (** The invariant alone gives the bad function. While the invariant is
      open, the proof builds a function that will open it again later. *)
  Lemma inv_bad γ i : inv i (content γ) ⊢ bad.
  Proof using All.
    iIntros "#Hi !> Hh".
    iDestruct (open with "[$Hi $Hh]") as "([Hs|#Hb] & Ho & Hl)".
    - iMod (start_finish with "Hs") as "#Hf".
      iDestruct (finished_bad with "[$Hf $Hi]") as "#Hb".
      iDestruct (close with "[$Ho $Hl]") as "Hh"; [by iRight|].
      by iApply "Hb".
    - iDestruct (close with "[$Ho $Hl]") as "Hh"; [by iRight|].
      by iApply "Hb".
  Qed.

  Lemma contradiction : False.
  Proof using All.
    apply consistency. iIntros "Hh".
    iMod start_alloc as (γ) "Hs".
    iMod (create (content γ) with "[$Hh Hs]") as (i) "[#Hi Hh]"; [by iLeft|].
    by iApply (inv_bad with "Hi Hh").
  Qed.
End paradox.
