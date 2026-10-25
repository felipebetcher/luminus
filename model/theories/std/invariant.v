(** The masks of [std/invariant.lus], with the thread that holds them.

    A [ThreadId] of the library is a [thread]: the name of the view of the
    thread, and the key of its family of invariants.

    | The library | The model |
    | [Bound] | [bound]: [BTop], [BAt b] |
    | [Below(level, bound)] | [Below l bd] |
    | [Mask(thread, .Top)] | [Mask th BTop]: every level of the family of the thread, closed, and its [running] |
    | [Mask(thread, .At(b))] | [Mask th (BAt b)]: the mask of that family at [b], and its [running] |

    A [Mask] holds the [running] of its thread ([invariants/thread.v]). A
    step of the machine needs it, so holding the [Mask] of a thread is
    running as that thread: an instruction takes it and gives it back
    ([instr_mask]), and what a thread released comes back with the [In] of
    its view for the holder of the [Mask] ([released_view]).

    The mask at [BTop] is the root of the masks of the thread, as the mask
    at ⊤ is in Iris: no move makes one or ends one. [open] lowers it to
    the level of the invariant, and [close] gives back the bound its
    [Opened] records ([std/moves.v]). So an invariant of the thread that is
    open is not beside the [Mask] at [BTop] ([opened_not_top]). *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.invariants Require Export thread.
From luminus.atomics Require Export masks.
From luminus.gpfsl.logic Require Import lifting proofmode relacq.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** [Bound]: the bound of a [Mask], above every level or at one. *)
Inductive bound :=
  | BTop
  | BAt (b : nat).

(** [Below(level, bound)]. *)
Definition Below (l : nat) (bd : bound) : Prop :=
  match bd with
  | BTop => True
  | BAt b => l < b
  end.

Section masks.
  Context {code : Type} `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (th : thread) (b l : nat) (bd : bound) (c : code) (n : name).
  Implicit Types (dq : dfrac) (E : coPset) (e : expr) (Φ : val → vProp) (P : vProp).

  (** The mask of the family of the thread [k] at a bound: the whole
      family, closed, at [BTop]. *)
  Definition mask_at k bd : vProp :=
    match bd with
    | BTop => root_mask k
    | BAt b => local_mask k b
    end.

  (** [Mask(thread, bound)]. *)
  Definition Mask th bd : vProp := running th ∗ mask_at (thread_key th) bd.

  (** An invariant that is open is not beside the [Mask] at [BTop] of its
      thread: the [Mask] at [BTop] is every invariant of the thread,
      closed. *)
  Lemma opened_not_top n c b th :
    fam n = Thread (thread_key th) → opened n c b -∗ Mask th BTop -∗ False.
  Proof.
    iIntros (Hn) "Ho [_ Hroot]".
    iDestruct (root_mask_mask _ b with "Hroot") as "[Hm _]".
    rewrite /local_mask -Hn. iApply (opened_not_whole with "Ho Hm").
  Qed.

  (** ** Holding the [Mask] is running as its thread *)

  (** An instruction of the machine, proved for the thread of a [Mask], is
      an instruction of that thread: it takes the [Mask] and gives it
      back. *)
  Lemma instr_mask th bd E e Φ :
    ↑histN ⊆ E →
    Mask th bd -∗ WP e @ thread_tid th; E {{ v, Mask th bd -∗ Φ v }} -∗
    instr th E e Φ.
  Proof.
    iIntros (?) "[Hrun Hm] H".
    iApply (instr_wand with "[Hrun H]"); [by iApply (instr_run with "Hrun H")|].
    iIntros (v) "[Hrun H]". iApply "H". iFrame.
  Qed.

  (** A program proved with the whole view of the thread of a [Mask] is a
      program of that thread. *)
  Lemma thread_wp_mask th bd E e Φ :
    Mask th bd -∗ vlwp (thread_tid th) E e (λ v, Mask th bd -∗ Φ v) -∗
    thread_wp th E e Φ.
  Proof.
    iIntros "[Hrun Hm] H".
    iApply (thread_wp_wand with "[Hrun H]"); [by iApply (thread_wp_run with "Hrun H")|].
    iIntros (v) "[Hrun H]". iApply "H". iFrame.
  Qed.

  (** [released_view]: what the thread of the [Mask] released is at a view
      that the holder has seen, and the thread has released that view. No
      step is taken. *)
  Lemma released_view th bd P :
    Mask th bd -∗ △{thread_tid th} P -∗
    ∃ V, ⊒V ∗ △{thread_tid th} (⊒V) ∗ @{V} P ∗ Mask th bd.
  Proof.
    iIntros "[Hrun $] HP".
    iDestruct (running_released_view with "Hrun HP") as (V) "(? & ? & ? & ?)".
    iExists V. iFrame.
  Qed.

  (** ** Threads *)

  (** [fork]: the new thread has a name and a [Mask] at [BTop] of its
      own. *)
  Lemma thread_wp_fork th bd E e Φ :
    ↑histN ⊆ E →
    Mask th bd -∗
    ▷ (∀ th', Mask th' BTop -∗ thread_wp th' ⊤ e (λ _, True)) -∗
    ▷ (Mask th bd -∗ Φ #☠) -∗
    thread_wp th E (Fork e) Φ.
  Proof.
    iIntros (?) "Hm Hchild HΦ". iApply (thread_wp_mask with "Hm").
    iApply (vlwp_fork with "[Hchild] HΦ"); [done|].
    iIntros "!>" (tid' k) "Hroot". iApply (thread_wp_vlwp k). iIntros (tid2) "Hrun".
    iApply ("Hchild" $! (ThreadId tid2 k)). iFrame.
  Qed.

  (** A program of a thread, from its [Mask] at [BTop], is a program with
      the whole view of the thread. *)
  Lemma thread_wp_root_vlwp k tid E e Φ :
    (∀ th, ⌜thread_key th = k⌝ -∗ Mask th BTop -∗ thread_wp th E e Φ) -∗
    closed (Thread k) -∗ vlwp tid E e Φ.
  Proof.
    iIntros "H Hroot". iApply (thread_wp_vlwp k). iIntros (tid') "Hrun".
    iApply ("H" $! (ThreadId tid' k) with "[//]"). iFrame.
  Qed.
End masks.

Global Typeclasses Opaque Mask.

(** * Soundness *)

(** [soundness_invariants] with the thread named: a program is proved
    when, for every signature with the model and every name of the first
    thread, it has a weakest precondition of that thread from the [Heap]
    and its [Mask] at [BTop]. Such a program is safe. *)
Theorem soundness_threads (A : Type) (e : expr) (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ) (Ha : atomicG Σ) (Hc : cellG Σ) (Hl : levGS Σ code),
    @mem_atom Σ Hm = A →
    ∀ first, thread_key first = 0 →
      heap -∗ Mask first BTop -∗ thread_wp first ⊤ e (λ v, ⌜φ v⌝)) →
  safe e φ.
Proof.
  intros Hwp. apply (soundness_invariants A).
  iIntros (Σ Hm Ha Hc Hl HA tid) "Hh Hroot".
  iApply (thread_wp_root_vlwp 0 with "[Hh] Hroot"). iIntros (th Hth) "Hroot".
  by iApply (Hwp Σ Hm Ha Hc Hl HA th Hth with "Hh Hroot").
Qed.

(** [soundness_threads] for a program with ghost state of its own, whose
    cameras are [G]: [soundness_program] with the thread named. *)
Theorem soundness_threads_program (A : Type) (G : gFunctors) (e : expr)
    (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ) (Ha : atomicG Σ) (Hc : cellG Σ) (Hl : levGS Σ code),
    subG G Σ → @mem_atom Σ Hm = A →
    ∀ first, thread_key first = 0 →
      heap -∗ Mask first BTop -∗ thread_wp first ⊤ e (λ v, ⌜φ v⌝)) →
  safe e φ.
Proof.
  intros Hwp. apply (soundness_program A G).
  iIntros (Σ Hm Ha Hc Hl HG HA tid) "Hh Hroot".
  iApply (thread_wp_root_vlwp 0 with "[Hh] Hroot"). iIntros (th Hth) "Hroot".
  by iApply (Hwp Σ Hm Ha Hc Hl HG HA th Hth with "Hh Hroot").
Qed.
