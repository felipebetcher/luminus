(** The masks of [std/invariant.lus], with the thread that holds them.

    A [ThreadId] of the library is a [thread]: the name of the view of the
    thread, and the key of its family of invariants.

    | The library | The model |
    | [RootMask(thread)] | [RootMask th]: every level of the family of the thread, closed, and its [running] |
    | [Mask(thread, bound)] | [Mask th b]: the mask of that family at [b], and its [running] |
    | [Above(thread, bound)] | [Above th b]: the levels of that family from [b] up, closed |

    A [Mask] holds the [running] of its thread ([invariants/thread.v]). A
    step of the machine needs it, so holding the [Mask] of a thread is
    running as that thread: an instruction takes it and gives it back
    ([instr_mask]), and what a thread released comes back with the [In] of
    its view for the holder of the [Mask] ([released_view]).

    [take_mask] cuts the [RootMask] in two at a bound, and [give_mask]
    takes the two pieces of one bound. The [Above] is what records the
    bound. With no record a [Mask] that [open] lowered would go back, and
    its invariant would be opened again: [give_mask_unrecorded_false]. *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.invariants Require Export thread.
From luminus.atomics Require Export masks.
From luminus.gpfsl.logic Require Import lifting proofmode relacq.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

Section masks.
  Context {code : Type} `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (th : thread) (b l : nat) (c : code) (n : name) (dq : dfrac).
  Implicit Types (E : coPset) (e : expr) (Φ : val → vProp) (P : vProp).

  (** [RootMask(thread)]. *)
  Definition RootMask th : vProp := running th ∗ root_mask (thread_key th).

  (** [Mask(thread, bound)]. *)
  Definition Mask th b : vProp := running th ∗ local_mask (thread_key th) b.

  (** [Above(thread, bound)]: what is left of the [RootMask] while the
      [Mask] of [b] is out. *)
  Definition Above th b : vProp :=
    ∃ j, levs (Thread (thread_key th)) b j ∗
         ⎡reg_rest (Thread (thread_key th)) (b + j)⎤.

  (** ** [take_mask] and [give_mask] *)

  Lemma take_mask th b : RootMask th ⊢ Mask th b ∗ Above th b.
  Proof.
    rewrite /RootMask /Mask /Above /root_mask /local_mask /closed.
    iIntros "[$ (%N & Hm & Hr)]".
    iDestruct (reg_rest_levs _ N b with "Hr") as "[Hl Hr]".
    iAssert (mask (Thread (thread_key th)) (N + b)) with "[Hm Hl]" as "Hm".
    { rewrite mask_add. iFrame. }
    rewrite (mask_split _ b (N + b)); [|lia]. iDestruct "Hm" as "[$ Hl]".
    iExists (N + b - b). iFrame "Hl".
    by replace (b + (N + b - b)) with (N + b) by lia.
  Qed.

  Lemma give_mask th b : Mask th b ∗ Above th b ⊢ RootMask th.
  Proof.
    rewrite /RootMask /Mask /Above /root_mask /local_mask /closed.
    iIntros "[[$ Hm] (%j & Hl & Hr)]". iExists (b + j). iFrame "Hr".
    rewrite mask_add. iFrame.
  Qed.

  (** ** Why [give_mask] asks the [Above] *)

  (** An invariant that is open is not beside the [RootMask] of its
      thread: the [RootMask] is every invariant of the thread, closed. *)
  Lemma opened_not_root n c b th :
    fam n = Thread (thread_key th) → opened n c b -∗ RootMask th -∗ False.
  Proof.
    iIntros (Hn) "Ho [_ Hroot]".
    iDestruct (root_mask_mask _ b with "Hroot") as "[Hm _]".
    rewrite /local_mask -Hn. iApply (opened_not_whole with "Ho Hm").
  Qed.

  (** A [give_mask] that takes a [Mask] of any bound, with no [Above], is
      false wherever a thread has an invariant of its own. The thread
      opens the invariant, which lowers its [Mask] to the level, and gives
      that [Mask] back: it then holds the [RootMask] beside an invariant
      that is open. With the [RootMask] it would take a [Mask] and open
      the invariant again. *)
  Lemma give_mask_unrecorded_false n c th b dq :
    (∀ b', Mask th b' ⊢ RootMask th) →
    fam n = Thread (thread_key th) → level n < b →
    invariant n c -∗ stake n dq -∗ Mask th b -∗ False.
  Proof.
    iIntros (Hgive Hn Hb) "Hi Hs [Hrun Hm]".
    iDestruct (open_local with "Hi Hs Hm") as "(_ & Ho & _ & Hm)"; [done..|].
    iDestruct (Hgive (level n) with "[$Hrun $Hm]") as "Hroot".
    by iApply (opened_not_root with "Ho Hroot").
  Qed.

  (** ** Holding the [Mask] is running as its thread *)

  (** An instruction of the machine, proved for the thread of a [Mask], is
      an instruction of that thread: it takes the [Mask] and gives it
      back. *)
  Lemma instr_mask th b E e Φ :
    ↑histN ⊆ E →
    Mask th b -∗ WP e @ thread_tid th; E {{ v, Mask th b -∗ Φ v }} -∗
    instr th E e Φ.
  Proof.
    iIntros (?) "[Hrun Hm] H".
    iApply (instr_wand with "[Hrun H]"); [by iApply (instr_run with "Hrun H")|].
    iIntros (v) "[Hrun H]". iApply "H". iFrame.
  Qed.

  (** A program proved with the whole view of the thread of a [Mask] is a
      program of that thread. *)
  Lemma thread_wp_mask th b E e Φ :
    Mask th b -∗ vlwp (thread_tid th) E e (λ v, Mask th b -∗ Φ v) -∗
    thread_wp th E e Φ.
  Proof.
    iIntros "[Hrun Hm] H".
    iApply (thread_wp_wand with "[Hrun H]"); [by iApply (thread_wp_run with "Hrun H")|].
    iIntros (v) "[Hrun H]". iApply "H". iFrame.
  Qed.

  (** [released_view]: what the thread of the [Mask] released is at a view
      that the holder has seen, and the thread has released that view. No
      step is taken. *)
  Lemma released_view th b P :
    Mask th b -∗ △{thread_tid th} P -∗
    ∃ V, ⊒V ∗ △{thread_tid th} (⊒V) ∗ @{V} P ∗ Mask th b.
  Proof.
    iIntros "[Hrun $] HP".
    iDestruct (running_released_view with "Hrun HP") as (V) "(? & ? & ? & ?)".
    iExists V. iFrame.
  Qed.

  (** ** Threads *)

  (** [fork]: the new thread has a name and a [RootMask] of its own. *)
  Lemma thread_wp_fork th b E e Φ :
    ↑histN ⊆ E →
    Mask th b -∗
    ▷ (∀ th', RootMask th' -∗ thread_wp th' ⊤ e (λ _, True)) -∗
    ▷ (Mask th b -∗ Φ #☠) -∗
    thread_wp th E (Fork e) Φ.
  Proof.
    iIntros (?) "Hm Hchild HΦ". iApply (thread_wp_mask with "Hm").
    iApply (vlwp_fork with "[Hchild] HΦ"); [done|].
    iIntros "!>" (tid' k) "Hroot". iApply (thread_wp_vlwp k). iIntros (tid2) "Hrun".
    iApply ("Hchild" $! (ThreadId tid2 k)). iFrame.
  Qed.

  (** A program of a thread, from its [RootMask], is a program with the
      whole view of the thread. *)
  Lemma thread_wp_root_vlwp k tid E e Φ :
    (∀ th, ⌜thread_key th = k⌝ -∗ RootMask th -∗ thread_wp th E e Φ) -∗
    closed (Thread k) -∗ vlwp tid E e Φ.
  Proof.
    iIntros "H Hroot". iApply (thread_wp_vlwp k). iIntros (tid') "Hrun".
    iApply ("H" $! (ThreadId tid' k) with "[//]"). iFrame.
  Qed.
End masks.

Global Typeclasses Opaque RootMask Mask Above.

(** * Soundness *)

(** [soundness_invariants] with the thread named: a program is proved
    when, for every signature with the model and every name of the first
    thread, it has a weakest precondition of that thread from the [Heap]
    and its [RootMask]. Such a program is safe. *)
Theorem soundness_threads (A : Type) (e : expr) (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ) (Ha : atomicG Σ) (Hc : cellG Σ) (Hl : levGS Σ code),
    @mem_atom Σ Hm = A →
    ∀ first, thread_key first = 0 →
      heap -∗ RootMask first -∗ thread_wp first ⊤ e (λ v, ⌜φ v⌝)) →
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
      heap -∗ RootMask first -∗ thread_wp first ⊤ e (λ v, ⌜φ v⌝)) →
  safe e φ.
Proof.
  intros Hwp. apply (soundness_program A G).
  iIntros (Σ Hm Ha Hc Hl HG HA tid) "Hh Hroot".
  iApply (thread_wp_root_vlwp 0 with "[Hh] Hroot"). iIntros (th Hth) "Hroot".
  by iApply (Hwp Σ Hm Ha Hc Hl HG HA th Hth with "Hh Hroot").
Qed.
