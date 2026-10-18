(** [Frozen]: the part of an access that nobody gets back.

    The points-to of the machine has no part that is given up for ever. So
    a frozen access is kept in an invariant, at the view of the thread that
    froze it, and a holder of the fact takes a part of it out. Nothing ever
    takes the whole. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode invariants.
From luminus Require Export access.
From iris.prelude Require Import options.

Section frozen.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (T : type Σ) (l : loc) (q : Qp).
  Local Typeclasses Transparent access owned.

  (** [Frozen(at, content)]. *)
  Definition frozen T l (c : content T) : vProp :=
    ∃ V, ⊒V ∗ inv memN (∃ q, @{V} access T l c q).

  (** It is a fact: it is copied and never used up. *)
  Global Instance frozen_persistent T l c : Persistent (frozen T l c).
  Proof. apply _. Qed.

  (** [freeze]: any part of an access, for the fact. *)
  Lemma freeze T E l (c : content T) q :
    access T l c q ⊢ |={E}=> frozen T l c.
  Proof.
    iIntros "H". iDestruct (view_at_intro with "H") as (V) "[#HV H]".
    iMod (inv_alloc memN E (∃ q, @{V} access T l c q) with "[H]") as "#Hinv".
    { iNext. by iExists q. }
    iModIntro. iExists V. by iFrame "#".
  Qed.

  (** [thaw]: the fact gives some part of the access. The access it gives
      is frozen again, or kept: either way the whole never comes back. It
      cuts the part that is kept, so it asks a content that is cut by
      part. *)
  Lemma thaw T E l (c : content T) :
    ↑memN ⊆ E → Splits T →
    frozen T l c ⊢ |={E}=> ∃ q, access T l c q.
  Proof.
    iIntros (??) "(%V & #HV & #Hinv)".
    iMod (inv_acc_timeless with "Hinv") as "[(%q & H) Hclose]"; [done|].
    rewrite -(Qp.div_2 q) split_join_part view_at_sep.
    iDestruct "H" as "[H1 H2]".
    iMod ("Hclose" with "[H1]") as "_"; [by iExists _|].
    iModIntro. iExists (q / 2)%Qp. iApply (view_at_elim with "HV H2").
  Qed.

  Lemma access_below T l (c c' : content T) q0 q :
    (0 < ty_size T)%nat →
    access T l c q0 -∗ access T l c' q -∗ ⌜(q < 1)%Qp⌝.
  Proof.
    iIntros (?) "[_ [(%ws0 & H0 & Hc0) _]] [_ [(%ws & H & Hc) _]]".
    iDestruct (content_rep_size with "Hc0") as %?.
    iDestruct (content_rep_size with "Hc") as %?.
    destruct ws0 as [|w0 ws0], ws as [|w ws]; simpl in *; try lia.
    rewrite !cells_cons. iDestruct "H0" as "[H0 _]". iDestruct "H" as "[H _]".
    iDestruct (cell_bounded_2 with "H0 H") as %Hle. iPureIntro.
    eapply Qp.lt_le_trans; [|exact Hle]. apply Qp.lt_add_r.
  Qed.

  (** Where a cell is frozen, every part held of it is below 1. So nobody
      writes it and nobody frees it. *)
  Lemma below_frozen_part T E l (c c' : content T) q :
    ↑memN ⊆ E → (0 < ty_size T)%nat →
    frozen T l c -∗ access T l c' q ={E}=∗ access T l c' q ∗ ⌜(q < 1)%Qp⌝.
  Proof.
    iIntros (??) "(%V & #HV & #Hinv) Hl".
    iMod (inv_acc_timeless with "Hinv") as "[(%q0 & H) Hclose]"; [done|].
    iAssert ⌜(q < 1)%Qp⌝%I as %?.
    { iDestruct (view_at_elim with "HV H") as "H".
      by iApply (access_below with "H Hl"). }
    iMod ("Hclose" with "[H]") as "_"; [by iExists _|].
    iModIntro. by iFrame.
  Qed.

  (** [below_frozen]: where a cell is frozen, every part held of it is
      below 1 and holds what was frozen. *)
  Lemma below_frozen T E l (x y : content T) q :
    ↑memN ⊆ E → (0 < ty_size T)%nat →
    frozen T l y -∗ access T l x q ={E}=∗
    access T l x q ∗ ⌜(q < 1)%Qp⌝ ∗ ⌜x = y⌝.
  Proof.
    iIntros (??) "(%V & #HV & #Hinv) Hl".
    iMod (inv_acc_timeless with "Hinv") as "[(%q0 & H) Hclose]"; [done|].
    iAssert ⌜(q < 1)%Qp ∧ x = y⌝%I as %[??].
    { iDestruct (view_at_elim with "HV H") as "H".
      iDestruct (access_below with "H Hl") as %?; [done|].
      by iDestruct (agree with "Hl H") as %->. }
    iMod ("Hclose" with "[H]") as "_"; [by iExists _|].
    iModIntro. by iFrame.
  Qed.

  (** A frozen array of no cell says nothing of a part: the whole access
      is still there beside the fact, at an address that has the facts of
      its type. So [below_frozen] asks a cell. *)
  Lemma frozen_empty T E l :
    placed_at (array T 0) l →
    ⊢ |={E}=> frozen (array T 0) l (Init []) ∗
              access (array T 0) l (Init []) 1.
  Proof.
    intros. iMod (freeze _ _ _ _ 1%Qp with "[]") as "$";
      [by iApply unbounded_empty|].
    iModIntro. by iApply unbounded_empty.
  Qed.
End frozen.

Global Typeclasses Opaque frozen.
