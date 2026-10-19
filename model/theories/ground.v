(** The ground the model stands on.

    The library of Luminus assumes facts about memory and about concurrency.
    The model proves them over three things: a heap with fractional points-to,
    invariants with ghost state, and a logic for weak memory orders. Each
    section below proves one small lemma against one of them, so a build of
    this file says that all three are present and agree on one version. *)

From iris.algebra Require Import frac dfrac.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import gen_heap invariants later_credits.
From luminus.gpfsl.logic Require Import lifting proofmode.
From iris.prelude Require Import options.

(** Iris keeps its notation for the points-to of [gen_heap] local, so that each
    language can give [↦] to its own heap. gpfsl gives it to the points-to of
    weak memory. The points-to of [gen_heap] is written with [#] here. *)
Local Notation "l ↦{# q } v" := (pointsto l (DfracOwn q) v)
  (at level 20, format "l  ↦{# q }  v") : bi_scope.
Local Notation "l ↦□ v" := (pointsto l DfracDiscarded v)
  (at level 20, format "l  ↦□  v") : bi_scope.

(** * A heap with fractional points-to *)

Section heap.
  Context `{Countable L} {V : Type} `{!gen_heapGS L V Σ}.

  (** A points-to splits in two parts that own the same value. *)
  Lemma pointsto_split (l : L) (q1 q2 : Qp) (v : V) :
    l ↦{#(q1 + q2)} v ⊢ l ↦{#q1} v ∗ l ↦{#q2} v.
  Proof. iIntros "[H1 H2]". iFrame. Qed.

  (** Two parts join, and they agree on the value even when the two owners
      did not know it. *)
  Lemma pointsto_join (l : L) (q1 q2 : Qp) (v1 v2 : V) :
    l ↦{#q1} v1 -∗ l ↦{#q2} v2 -∗ l ↦{#(q1 + q2)} v1 ∗ ⌜v1 = v2⌝.
  Proof.
    iIntros "H1 H2".
    iDestruct (pointsto_agree with "H1 H2") as %<-.
    iCombine "H1 H2" as "H". by iFrame.
  Qed.

  (** The whole fraction is the most there is. *)
  Lemma pointsto_whole_exclusive (l : L) (q : Qp) (v1 v2 : V) :
    l ↦{#1} v1 -∗ l ↦{#q} v2 -∗ False.
  Proof.
    iIntros "H1 H2".
    iDestruct (pointsto_valid_2 with "H1 H2") as %[Hq _].
    by apply Qp.not_add_le_l in Hq.
  Qed.

  (** A part can be given up for a read-only points-to that is never
      returned. *)
  Lemma pointsto_discard (l : L) (q : Qp) (v : V) :
    l ↦{#q} v ==∗ l ↦□ v.
  Proof. iApply pointsto_persist. Qed.
End heap.

(** * An invariant opened and closed around an update *)

Section invariant.
  Context `{Countable L} {V : Type} `{!invGS Σ, !gen_heapGS L V Σ}.

  (** The invariant holds the heap and one half of a cell. The other half is
      outside. *)
  Definition cell_inv (l : L) : iProp Σ :=
    ∃ (σ : gmap L V) (v : V), gen_heap_interp σ ∗ l ↦{#1/2} v.

  Global Instance cell_inv_timeless (l : L) : Timeless (cell_inv l).
  Proof. rewrite /cell_inv. apply _. Qed.

  (** A store. The invariant is opened, the halves are joined, the heap is
      updated, the halves are split, and the invariant is closed. The later
      goes away because the content is timeless. *)
  Lemma cell_store (N : namespace) (E : coPset) (l : L) (v w : V) :
    ↑N ⊆ E →
    inv N (cell_inv l) -∗ l ↦{#1/2} v ={E}=∗ l ↦{#1/2} w.
  Proof.
    iIntros (?) "#Hinv Hl".
    iInv "Hinv" as ">(%σ & %v' & Hσ & Hl')" "Hclose".
    iDestruct (pointsto_agree with "Hl Hl'") as %<-.
    iCombine "Hl Hl'" as "Hl".
    iMod (gen_heap_update _ _ _ w with "Hσ Hl") as "[Hσ [Hl Hl']]".
    iMod ("Hclose" with "[Hσ Hl']") as "_".
    { iNext. iExists _, _. iFrame. }
    by iFrame.
  Qed.

  (** The same access with a content that is not timeless. One later credit
      pays for the later. *)
  Lemma inv_swap_with_credit (N : namespace) (E : coPset) (P : iProp Σ) :
    ↑N ⊆ E →
    inv N P -∗ £ 1 -∗ (P ==∗ P) ={E}=∗ True.
  Proof.
    iIntros (?) "#Hinv Hc Hupd".
    iInv "Hinv" as "HP" "Hclose".
    iMod (lc_fupd_elim_later with "Hc HP") as "HP".
    iMod ("Hupd" with "HP") as "HP".
    by iMod ("Hclose" with "HP") as "_".
  Qed.
End invariant.

(** * Weak memory orders *)

Section weak_memory.
  Context `{!noprolG Σ}.

  (** A non-atomic read needs only a part of the points-to, and gives it
      back. *)
  Lemma na_read_half (l : loc) (v : val) tid (E : coPset) :
    ↑histN ⊆ E →
    {{{ l ↦ v }}} !#l @ tid; E {{{ RET v; l ↦{1/2} v ∗ l ↦{1/2} v }}}.
  Proof.
    iIntros (? Φ) "[H1 H2] Post".
    iApply (wp_read_non_atomic with "H1"); [done|].
    iIntros "!> H1". iApply "Post". iFrame.
  Qed.

  (** A non-atomic write needs the whole points-to. The read after it sees
      the value written. *)
  Lemma na_write_read (l : loc) (v w : val) tid (E : coPset) :
    ↑histN ⊆ E → is_byte_val w →
    {{{ l ↦{1/2} v ∗ l ↦{1/2} v }}}
      #l <- w ;; !#l @ tid; E
    {{{ RET w; l ↦ w }}}.
  Proof.
    iIntros (? ? Φ) "[H1 H2] Post".
    iCombine "H1 H2" as "Hl".
    wp_write. wp_read. by iApply "Post".
  Qed.
End weak_memory.
