(** The instructions of [std/atomic.lus], with the thread that runs them.

    In the library every instruction takes [mask: Mask(thread, bound)] and
    gives it back, and [Pending(P, thread)], [Released(P, thread)],
    [Acquires(v, thread)] and [Releases(v, thread)] name that thread. Here
    each instruction is an [instr] of the thread of the [Mask]: the lemma
    of [atomics/cell.v] or of [atomics/views.v], for the holder of the
    [Mask] of that thread and for no other.

    | The library | The model |
    | [Pending(P, thread)] | [Pending P th]: [▽{tid} P], with [tid] the name of the view of [th]; the tuple of the library, by [pending_tuple_thread] |
    | [Released(P, thread)] | [Released P th]: [△{tid} P]; the tuple, by [released_tuple_thread] |
    | [Acquires(v, thread)] | [Acquires V th]: [▽{tid} ⊒V] |
    | [Releases(v, thread)] | [Releases V th]: [△{tid} ⊒V] | *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.std Require Export invariant.
From luminus.atomics Require Export views.
From luminus.atomics Require Import cell shared sequential.
From luminus.gpfsl.logic Require Import lifting proofmode relacq.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

Section views.
  Context {code : Type} `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (th : thread) (b : bound) (P Q : vProp) (V : view).
  Implicit Types (E : coPset) (Φ : val → vProp).

  Definition Pending P th : vProp := ▽{thread_tid th} P.
  Definition Released P th : vProp := △{thread_tid th} P.
  Definition Acquires V th : vProp := ▽{thread_tid th} (⊒V).
  Definition Releases V th : vProp := △{thread_tid th} (⊒V).

  (** ** [Pending] and [Released] *)

  (** [Pending(P, thread)] and [Released(P, thread)] are tuples of
      [atomic.lus]: a view, the fact of the thread about it, and [P] under
      its stamp. Each reads as the modality of the thread, both ways, so
      the moves that build, pair and take apart the tuple are proofs of
      the library, and the model owes no lemma for them. *)
  Lemma pending_tuple_thread P th : Pending P th ⊣⊢ ∃ V, Acquires V th ∗ @{V} P.
  Proof. apply pending_eq. Qed.

  Lemma released_tuple_thread P th : Released P th ⊣⊢ ∃ V, Releases V th ∗ @{V} P.
  Proof. apply released_eq. Qed.

  Lemma acquires_join_thread th V1 V2 :
    Acquires V1 th -∗ Acquires V2 th -∗ Acquires (V1 ⊔ V2) th.
  Proof. apply acquires_join. Qed.

  Lemma releases_join_thread th V1 V2 :
    Releases V1 th -∗ Releases V2 th -∗ Releases (V1 ⊔ V2) th.
  Proof. apply releases_join. Qed.

  Lemma acquires_none_thread th : ⊢ |==> Acquires ∅ th.
  Proof. apply acquires_none. Qed.

  Lemma released_none_thread th : ⊢ |==> Releases ∅ th.
  Proof. apply released_none. Qed.

  Lemma released_objective_thread P th `{!Objective P} : P ==∗ Released P th.
  Proof. by apply released_objective. Qed.

  (** [releases_in] takes the [Mask]: the [In] it gives is of the thread
      that runs. A view that the thread has released, it has seen. *)
  Lemma releases_in_thread V th b :
    Mask th b -∗ Releases V th -∗ ⊒V ∗ Mask th b.
  Proof.
    iIntros "Hm HV".
    iDestruct (released_view with "Hm HV") as (V') "(HV' & _ & HP & $)".
    iApply (at_elim with "HV' HP").
  Qed.

  (** ** The fences *)

  (** [fence(.Acquire)] makes what is pending for the thread of the [Mask]
      its own. *)
  Lemma fence_acquire_thread P th b Φ :
    Mask th b -∗ Pending P th -∗ (Mask th b -∗ P -∗ Φ #☠) -∗
    instr th ⊤ FenceAcq Φ.
  Proof.
    iIntros "Hm HP HΦ". iApply (instr_mask with "Hm"); [done|].
    iApply (wp_acq_fence with "HP"); [done|].
    iIntros "!> HP Hm". iApply ("HΦ" with "Hm HP").
  Qed.

  (** [fence(.Release)] releases what the thread of the [Mask] holds. *)
  Lemma fence_release_thread P th b Φ :
    Mask th b -∗ P -∗ (Mask th b -∗ Released P th -∗ Φ #☠) -∗
    instr th ⊤ FenceRel Φ.
  Proof.
    iIntros "Hm HP HΦ". iApply (instr_mask with "Hm"); [done|].
    iApply (wp_rel_fence with "HP"); [done|].
    iIntros "!> HP Hm". iApply ("HΦ" with "Hm HP").
  Qed.

  (** [fence(.Sequential)] does both. *)
  Lemma fence_sequential_thread P Q th b Φ :
    Mask th b -∗ Pending P th -∗ Q -∗
    (Mask th b -∗ P -∗ Released Q th -∗ Φ #☠) -∗
    instr th ⊤ FenceSC Φ.
  Proof.
    iIntros "Hm HP HQ HΦ". iApply (instr_mask with "Hm"); [done|].
    iApply (wp_sc_fence_rel_intro with "HQ"); [done|].
    iApply (wp_sc_acq_fence with "HP"); [done|].
    iIntros "!> HP HQ Hm". iApply ("HΦ" with "Hm HP HQ").
  Qed.

  (** [fence(.Relaxed)] takes the [Mask] alone and gives it back. It is no
      step: the program is the value it gives. *)
  Lemma fence_relaxed_thread th b Φ :
    Mask th b -∗ (Mask th b -∗ Φ #☠) -∗ thread_wp th ⊤ #☠ Φ.
  Proof.
    iIntros "Hm HΦ". iApply (thread_wp_value _ _ _ (LitV LitPoison)).
    by iApply "HΦ".
  Qed.

  (** [fence(.AcquireRelease)] is the two fences, one after the other: it
      takes and gives what [fence(.Sequential)] does. *)
  Lemma fence_acquire_release_thread P Q th b Φ :
    Mask th b -∗ Pending P th -∗ Q -∗
    (Mask th b -∗ P -∗ Released Q th -∗ Φ #☠) -∗
    thread_wp th ⊤ (FenceAcq;; FenceRel) Φ.
  Proof.
    iIntros "Hm HP HQ HΦ". thread_wp_bind FenceAcq. iApply thread_wp_instr.
    iApply (fence_acquire_thread with "Hm HP"). iIntros "Hm HP".
    thread_wp_seq. iApply thread_wp_instr.
    iApply (fence_release_thread with "Hm HQ"). iIntros "Hm HQ".
    iApply ("HΦ" with "Hm HP HQ").
  Qed.
End views.

Global Typeclasses Opaque Pending Released Acquires Releases.

(** * The orders of the library *)

(** [Order] of [atomic.lus]. *)
Inductive order : Type :=
  | ORelaxed | OAcquire | ORelease | OAcquireRelease | OSequential.

(** The orders of the machine that an instruction on a [Cell] reads and
    writes at. [.Sequential] gives what [.Acquire] gives of a read and what
    [.Release] gives of a write, and nothing more ([lang.md] 4.10), so it
    is [AcqRel]. The machine's [SeqCst] reads the last write at that order,
    which RC11 does not give and the target pays for with barriers; only
    the instructions of a sequential cell are at it. *)
Definition reads_at (o : order) : memOrder :=
  match o with ORelaxed | ORelease => Relaxed | _ => AcqRel end.
Definition writes_at (o : order) : memOrder :=
  match o with ORelaxed | OAcquire => Relaxed | _ => AcqRel end.

Lemma reads_at_atomic o : Relaxed ⊑ reads_at o.
Proof. by destruct o. Qed.
Lemma writes_at_atomic o : Relaxed ⊑ writes_at o.
Proof. by destruct o. Qed.

(** No instruction on a [Cell] is at [SeqCst]. *)
Lemma cell_orders_not_sequential o : reads_at o ≠ SeqCst ∧ writes_at o ≠ SeqCst.
Proof. by destruct o. Qed.

Section instructions.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (th : thread) (b : bound) (l : loc) (γ : cell_name).
  Implicit Types (rule : Z → phase) (z e d k : Z) (t : time) (V : view).
  Implicit Types (q : Qp) (E : coPset) (Φ : val → vProp).

  (** What a read at the order [o] of a write whose view is [V'] leaves
      the thread, whose view is then [V'']. *)
  Definition Acquired (o : memOrder) V' V'' th : vProp :=
    (if decide (AcqRel ⊑ o) then ⌜V' ⊑ V''⌝ else Acquires V' th)%I.

  (** What a write at the order [o] owes: what its thread released. *)
  Definition Did (o : memOrder) Vrel th : vProp :=
    (if decide (AcqRel ⊑ o) then True else Releases Vrel th)%I.

  (** [load]. *)
  Lemma load_thread th b l γ rule z t V q o V0 E Φ :
    Relaxed ⊑ o → ↑histN ⊆ E →
    Mask th b -∗ acell l γ rule z t V -∗ aseen l γ q -∗ ⊒V0 -∗
    (∀ (z' : Z) t' V' V'',
      Mask th b -∗ acell l γ rule z t V -∗ ⊒V'' -∗ @{V''} aseen l γ q -∗
      ⌜V0 ⊑ V''⌝ -∗ wrote l γ t' z' V' -∗ Acquired o V' V'' th -∗ Φ #z') -∗
    instr th E (LoadN 8 o #l) Φ.
  Proof.
    iIntros (??) "Hm Hcell Hsh HV0 HΦ". iApply (instr_mask with "Hm"); [done|].
    iApply (cell_load with "[$Hcell $Hsh $HV0]"); [done..|].
    iIntros "!>" (z' t' V' V'') "(Hcell & HV'' & Hsh & HV0 & Hw & Hacq) Hm".
    iApply ("HΦ" with "Hm Hcell HV'' Hsh HV0 Hw Hacq").
  Qed.

  (** [store] of a [u64], by the holder of the [Turn]. *)
  Lemma store_thread th b l γ rule z t V q o (z' : Z) V0 Vrel E Φ :
    Relaxed ⊑ o → ↑histN ⊆ E → (0 ≤ z' < 2 ^ 64)%Z →
    Mask th b -∗ acell l γ rule z t V -∗ aseen l γ q -∗ turn l γ t -∗ ⊒V0 -∗
    Did o Vrel th -∗
    (∀ t' V' V'',
      Mask th b -∗ acell l γ rule z' t' V' -∗ ⊒V'' -∗ @{V''} aseen l γ q -∗
      @{V''} (if decide (rule z' = Held) then turn l γ t' else True) -∗
      wrote l γ t' z' V' -∗ ⌜V0 ⊑ V''⌝ -∗ ⌜V' ⊑ V''⌝ -∗
      ⌜if decide (AcqRel ⊑ o) then V'' = V' else Vrel ⊑ V'⌝ -∗ Φ #☠) -∗
    instr th E (StoreN 8 o #l #z') Φ.
  Proof.
    iIntros (???) "Hm Hcell Hsh Ht HV0 Hrel HΦ".
    iApply (instr_mask with "Hm"); [done|].
    iApply (cell_store _ _ _ _ _ _ _ _ _ _ V0 Vrel
              with "[$Hcell $Hsh $Ht $HV0 $Hrel]"); [done..|].
    iIntros "!>" (t' V' V'')
      "(Hcell & HV'' & Hsh & Hturn & Hw & HV0 & HV' & Ho) Hm".
    iApply ("HΦ" with "Hm Hcell HV'' Hsh Hturn Hw HV0 HV' Ho").
  Qed.

  (** [compare_exchange], from a value that is [Open], to a [u64]. It gives
      the value it found, and it wrote where that is the value expected. *)
  Lemma compare_exchange_thread th b l γ rule z t V q orf or ow e d V0 Vrel
      E Φ :
    Relaxed ⊑ orf → Relaxed ⊑ or → Relaxed ⊑ ow → ↑histN ⊆ E →
    rule e = Open → (0 ≤ d < 2 ^ 64)%Z →
    Mask th b -∗ acell l γ rule z t V -∗ aseen l γ q -∗ ⊒V0 -∗
    Did ow Vrel th -∗
    (∀ (z' : Z) V'',
      Mask th b -∗ ⊒V'' -∗ @{V''} aseen l γ q -∗ ⌜V0 ⊑ V''⌝ -∗
      (if decide (z' = e) then
         ∃ Vw, ⌜e = z⌝ ∗ acell l γ rule d (t + 1)%positive Vw ∗ ⌜V ⊑ Vw⌝ ∗
           wrote l γ (t + 1)%positive d Vw ∗
           @{V''} (if decide (rule d = Held)
                   then turn l γ (t + 1)%positive else True) ∗
           ⌜if decide (AcqRel ⊑ ow) then V'' ⊑ Vw else Vrel ⊑ Vw⌝ ∗
           Acquired or Vw V'' th
       else
         ∃ t' V', acell l γ rule z t V ∗ wrote l γ t' z' V' ∗
           Acquired orf V' V'' th) -∗ Φ #z') -∗
    instr th E (CasN 8 #l #e #d orf or ow) Φ.
  Proof.
    iIntros (???? He Hd) "Hm Hcell Hsh HV0 Hrel HΦ".
    iApply (instr_mask with "Hm"); [done|].
    iApply (cell_cas _ _ _ _ _ _ _ orf or ow e d _ V0 Vrel
              with "[$Hcell $Hsh $HV0 $Hrel]"); [done..|].
    iIntros "!>" (z' V'') "(HV'' & Hsh & HV0 & Hcase) Hm".
    iApply ("HΦ" with "Hm HV'' Hsh HV0 Hcase").
  Qed.

  (** [rmw]: the update in place, an add or a subtract by its key [op],
      on a cell whose rule has no [Held] value and whose value is [Open].
      It gives the value of the cell. [fits] says that the result is a
      [u64], so the cell holds it whole: the machine writes it modulo
      [2 ^ 64]. *)
  Lemma rmw_thread th b l γ rule z t V q op or ow k V0 Vrel E Φ :
    Relaxed ⊑ or → Relaxed ⊑ ow → ↑histN ⊆ E →
    (∀ x, is_Some (rmw_eval op x k)) →
    (∀ x, rule x ≠ Held) → rule z = Open →
    (∀ zn, rmw_eval op z k = Some zn → (0 ≤ zn < 2 ^ 64)%Z) →
    Mask th b -∗ acell l γ rule z t V -∗ aseen l γ q -∗ ⊒V0 -∗
    Did ow Vrel th -∗
    (∀ (zn : Z) Vw V'',
      Mask th b -∗ ⌜rmw_eval op z k = Some zn⌝ -∗ ⊒V'' -∗
      @{V''} aseen l γ q -∗ ⌜V0 ⊑ V''⌝ -∗
      acell l γ rule zn (t + 1)%positive Vw -∗ ⌜V ⊑ Vw⌝ -∗
      wrote l γ (t + 1)%positive zn Vw -∗
      ⌜if decide (AcqRel ⊑ ow) then V'' ⊑ Vw else Vrel ⊑ Vw⌝ -∗
      Acquired or Vw V'' th -∗ Φ #z) -∗
    instr th E (RmwN 8 op #l #k or ow) Φ.
  Proof.
    iIntros (??? Hop Hrule Hz Hfit) "Hm Hcell Hsh HV0 Hrel HΦ".
    iApply (instr_mask with "Hm"); [done|].
    iApply (cell_rmw _ _ _ _ _ _ _ op or ow k _ V0 Vrel
              with "[$Hcell $Hsh $HV0 $Hrel]"); [done..|].
    iIntros "!>" (zn Vw V'')
      "(%Hzn & HV'' & Hsh & HV0 & Hcell & HV & Hw & Ho & Hacq) Hm".
    rewrite Z.mod_small; [|by apply Hfit].
    iApply ("HΦ" with "Hm [//] HV'' Hsh HV0 Hcell HV Hw Ho Hacq").
  Qed.

  (** ** A sequential cell *)

  (** The instructions of a [SeqCell]. None takes an order: each is the
      instruction of the machine at [SeqCst]. [seq_share] and
      [seq_unshare] are [seqcell_make] and [seqcell_unmake] of
      [atomics/sequential.v], and a [SeqCell] is objective
      ([seqcell_objective]). *)

  (** [seq_load] gives the state of the cell. *)
  Lemma seq_load_thread th b l γ z q V0 E Φ :
    ↑histN ⊆ E →
    Mask th b -∗ seqcell l γ z -∗ aseen l γ q -∗ ⊒V0 -∗
    (∀ V'',
      Mask th b -∗ seqcell l γ z -∗ ⊒V'' -∗ @{V''} aseen l γ q -∗
      ⌜V0 ⊑ V''⌝ -∗ Φ #z) -∗
    instr th E (LoadN 8 SeqCst #l) Φ.
  Proof.
    iIntros (?) "Hm Hcell Hsh HV0 HΦ". iApply (instr_mask with "Hm"); [done|].
    iApply (seqcell_load with "[$Hcell $Hsh $HV0]"); [done|].
    iIntros "!>" (V'') "(Hcell & HV'' & Hsh & HV0) Hm".
    iApply ("HΦ" with "Hm Hcell HV'' Hsh HV0").
  Qed.

  (** [seq_store] of a [u64], by any thread: the cell holds the value
      stored. *)
  Lemma seq_store_thread th b l γ z q (z' : Z) V0 E Φ :
    ↑histN ⊆ E → (0 ≤ z' < 2 ^ 64)%Z →
    Mask th b -∗ seqcell l γ z -∗ aseen l γ q -∗ ⊒V0 -∗
    (∀ V'',
      Mask th b -∗ seqcell l γ z' -∗ ⊒V'' -∗ @{V''} aseen l γ q -∗
      ⌜V0 ⊑ V''⌝ -∗ Φ #☠) -∗
    instr th E (StoreN 8 SeqCst #l #z') Φ.
  Proof.
    iIntros (??) "Hm Hcell Hsh HV0 HΦ". iApply (instr_mask with "Hm"); [done|].
    iApply (seqcell_store with "[$Hcell $Hsh $HV0]"); [done..|].
    iIntros "!>" (V'') "(Hcell & HV'' & Hsh & HV0) Hm".
    iApply ("HΦ" with "Hm Hcell HV'' Hsh HV0").
  Qed.

  (** [swapped]: the state that a compare-and-exchange leaves. *)
  Definition swapped z e d : Z := if decide (z = e) then d else z.

  (** [seq_compare_exchange] gives the state of the cell, and leaves the
      cell at [swapped]: the value desired where the state is the value
      expected, and the state it had where it is not. *)
  Lemma seq_compare_exchange_thread th b l γ z q e d V0 E Φ :
    ↑histN ⊆ E → (0 ≤ d < 2 ^ 64)%Z →
    Mask th b -∗ seqcell l γ z -∗ aseen l γ q -∗ ⊒V0 -∗
    (∀ V'',
      Mask th b -∗ seqcell l γ (swapped z e d) -∗ ⊒V'' -∗
      @{V''} aseen l γ q -∗ ⌜V0 ⊑ V''⌝ -∗ Φ #z) -∗
    instr th E (CasN 8 #l #e #d SeqCst SeqCst SeqCst) Φ.
  Proof.
    iIntros (??) "Hm Hcell Hsh HV0 HΦ". iApply (instr_mask with "Hm"); [done|].
    iApply (seqcell_cas with "[$Hcell $Hsh $HV0]"); [done..|].
    iIntros "!>" (V'') "(Hcell & HV'' & Hsh & HV0) Hm".
    iApply ("HΦ" with "Hm Hcell HV'' Hsh HV0").
  Qed.

  (** [seq_rmw] gives the state of the cell, and the cell holds [op] of
      the state and [k]: the sum, or the difference. [fits] says that the
      result is a [u64], so it is whole in the cell: the machine writes it
      modulo [2 ^ 64]. *)
  Lemma seq_rmw_thread th b l γ z q op (k : Z) V0 E Φ :
    ↑histN ⊆ E →
    (∀ x, is_Some (rmw_eval op x k)) →
    (∀ zn, rmw_eval op z k = Some zn → (0 ≤ zn < 2 ^ 64)%Z) →
    Mask th b -∗ seqcell l γ z -∗ aseen l γ q -∗ ⊒V0 -∗
    (∀ (zn : Z) V'',
      Mask th b -∗ ⌜rmw_eval op z k = Some zn⌝ -∗ seqcell l γ zn -∗ ⊒V'' -∗
      @{V''} aseen l γ q -∗ ⌜V0 ⊑ V''⌝ -∗ Φ #z) -∗
    instr th E (RmwN 8 op #l #k SeqCst SeqCst) Φ.
  Proof.
    iIntros (? Hop Hfit) "Hm Hcell Hsh HV0 HΦ". iApply (instr_mask with "Hm"); [done|].
    iApply (seqcell_rmw with "[$Hcell $Hsh $HV0]"); [done..|].
    iIntros "!>" (zn V'') "(%Hzn & Hcell & HV'' & Hsh & HV0) Hm".
    rewrite Z.mod_small; [|by apply Hfit].
    iApply ("HΦ" with "Hm [//] Hcell HV'' Hsh HV0").
  Qed.

  (** ** A rising cell *)

  (** The instructions of a [RiseCell]. [rise_share], [rise_unshare],
      [rise_whole_seen], [rise_turn_last], [rise_below] and [risen] are
      [rcell_make], [rcell_unmake], [rcell_whole_seen], [rcell_turn_last],
      [rcell_below] and [rcell_risen] of [atomics/cell.v], and a
      [RiseCell] is objective ([rcell_objective]). *)

  (** [rise_load]: the value of some write, at most the state. *)
  Lemma rise_load_thread th b l γ z t V q o V0 E Φ :
    Relaxed ⊑ o → ↑histN ⊆ E →
    Mask th b -∗ rcell l γ z t V -∗ aseen l γ q -∗ ⊒V0 -∗
    (∀ (z' : Z) t' V' V'',
      Mask th b -∗ rcell l γ z t V -∗ ⊒V'' -∗ @{V''} aseen l γ q -∗
      ⌜V0 ⊑ V''⌝ -∗ wrote l γ t' z' V' -∗ ⌜(z' ≤ z)%Z⌝ -∗
      Acquired o V' V'' th -∗ Φ #z') -∗
    instr th E (LoadN 8 o #l) Φ.
  Proof.
    iIntros (??) "Hm Hcell Hsh HV0 HΦ". iApply (instr_mask with "Hm"); [done|].
    iApply (rcell_load with "[$Hcell $Hsh $HV0]"); [done..|].
    iIntros "!>" (z' t' V' V'') "(Hcell & HV'' & Hsh & HV0 & Hw & Hle & Hacq) Hm".
    iApply ("HΦ" with "Hm Hcell HV'' Hsh HV0 Hw Hle Hacq").
  Qed.

  (** [rise_store]: at [.Release] or [.Sequential], whose write is [AcqRel]
      in the model, by the holder of the [Turn], who has seen the last
      write, of a [u64] above the state. *)
  Lemma rise_store_thread th b l γ z t V q (o : order) (z' : Z) V0 E Φ :
    writes_at o = AcqRel →
    ↑histN ⊆ E → (0 ≤ z' < 2 ^ 64)%Z → (z < z')%Z → V ⊑ V0 →
    Mask th b -∗ rcell l γ z t V -∗ aseen l γ q -∗ turn l γ t -∗ ⊒V0 -∗
    (∀ t' V'',
      Mask th b -∗ rcell l γ z' t' V'' -∗ ⊒V'' -∗ @{V''} aseen l γ q -∗
      @{V''} turn l γ t' -∗ wrote l γ t' z' V'' -∗ ⌜V0 ⊑ V''⌝ -∗ Φ #☠) -∗
    instr th E (StoreN 8 (writes_at o) #l #z') Φ.
  Proof.
    intros ->. iIntros (????) "Hm Hcell Hsh Ht HV0 HΦ".
    iApply (instr_mask with "Hm"); [done|].
    iApply (rcell_store with "[$Hcell $Hsh $Ht $HV0]"); [done..|].
    iIntros "!>" (t' V'') "(Hcell & HV'' & Hsh & Hturn & Hw & HV0) Hm".
    iApply ("HΦ" with "Hm Hcell HV'' Hsh Hturn Hw HV0").
  Qed.

  (** [rise_load] at the order of the library. *)
  Lemma rise_load_order th b l γ z t V q (o : order) V0 E Φ :
    ↑histN ⊆ E →
    Mask th b -∗ rcell l γ z t V -∗ aseen l γ q -∗ ⊒V0 -∗
    (∀ (z' : Z) t' V' V'',
      Mask th b -∗ rcell l γ z t V -∗ ⊒V'' -∗ @{V''} aseen l γ q -∗
      ⌜V0 ⊑ V''⌝ -∗ wrote l γ t' z' V' -∗ ⌜(z' ≤ z)%Z⌝ -∗
      Acquired (reads_at o) V' V'' th -∗ Φ #z') -∗
    instr th E (LoadN 8 (reads_at o) #l) Φ.
  Proof. intros. apply rise_load_thread; [apply reads_at_atomic|done]. Qed.

  (** ** An instruction where an invariant is open *)

  (** A load of a cell that an invariant of the kind [.Atomic] holds: the
      [open], the instruction and the [close], in one step of the thread
      of the [Mask]. The step lends the mask of the family [Shared], and
      the [Mask] of the thread is lowered to the level and put back. *)
  Lemma load_open_thread th (b : nat) n c l γ rule q dq o Φ :
    fam n = Shared → level n < b → Relaxed ⊑ o →
    (interp mask c ⊣⊢ ∃ z t V, acell l γ rule z t V) →
    Mask th (BAt b) -∗ invariant n c -∗ stake n dq -∗ aseen l γ q -∗
    (∀ (z' : Z) t' V',
      Mask th (BAt b) -∗ stake n dq -∗ aseen l γ q -∗ wrote l γ t' z' V' -∗
      Φ #z') -∗
    thread_wp th ⊤ (LoadN 8 o #l) Φ.
  Proof.
    iIntros (Hn Hb Ho Hc) "Hm #Hi Hs Hsh HΦ".
    assert (Objective (interp mask c)) as Hobj by (rewrite Hc; apply _).
    pose proof (read_atomic o l).
    iApply (thread_wp_atomic _ _ _ _ b); [done|]. iIntros "Hl".
    rewrite /Mask. iDestruct "Hm" as "[Hrun Hm]".
    iDestruct (open_atomic with "Hi Hs [$Hm $Hl]")
      as "(Hc & Ho & Hs & [Hm Hl])"; [done|done|lia|].
    iDestruct (Hc with "Hc") as (z t V) "Hcell". iModIntro.
    iApply (load_thread th (BAt (level n)) _ _ _ _ _ _ _ _ ∅
              with "[Hrun Hm] Hcell Hsh []"); [done|done| | |].
    { rewrite /Mask. iFrame. }
    { iApply in_none. }
    iIntros (z' t' V' V'') "Hm Hcell #HV'' Hsh _ #Hw _".
    rewrite /Mask. iDestruct "Hm" as "[Hrun Hm]".
    iDestruct (view_at_elim with "HV'' Hsh") as "Hsh".
    iDestruct (close_atomic with "[Hcell] Ho [$Hm $Hl]") as "[Hm Hl]"; [done| |].
    { iApply Hc. iExists _, _, _. iFrame. }
    iModIntro. iFrame "Hl". iApply ("HΦ" with "[$Hrun $Hm] Hs Hsh Hw").
  Qed.

  (** ** The instructions on a [Cell], at an order of the library *)

  (** Each is the lemma above at the orders of the machine that the order
      of the library is read as. *)
  Lemma load_order th b l γ rule z t V q (o : order) V0 E Φ :
    ↑histN ⊆ E →
    Mask th b -∗ acell l γ rule z t V -∗ aseen l γ q -∗ ⊒V0 -∗
    (∀ (z' : Z) t' V' V'',
      Mask th b -∗ acell l γ rule z t V -∗ ⊒V'' -∗ @{V''} aseen l γ q -∗
      ⌜V0 ⊑ V''⌝ -∗ wrote l γ t' z' V' -∗ Acquired (reads_at o) V' V'' th -∗
      Φ #z') -∗
    instr th E (LoadN 8 (reads_at o) #l) Φ.
  Proof. intros. apply load_thread; [apply reads_at_atomic|done]. Qed.

  Lemma store_order th b l γ rule z t V q (o : order) (z' : Z) V0 Vrel E Φ :
    ↑histN ⊆ E → (0 ≤ z' < 2 ^ 64)%Z →
    Mask th b -∗ acell l γ rule z t V -∗ aseen l γ q -∗ turn l γ t -∗ ⊒V0 -∗
    Did (writes_at o) Vrel th -∗
    (∀ t' V' V'',
      Mask th b -∗ acell l γ rule z' t' V' -∗ ⊒V'' -∗ @{V''} aseen l γ q -∗
      @{V''} (if decide (rule z' = Held) then turn l γ t' else True) -∗
      wrote l γ t' z' V' -∗ ⌜V0 ⊑ V''⌝ -∗ ⌜V' ⊑ V''⌝ -∗
      ⌜if decide (AcqRel ⊑ writes_at o) then V'' = V' else Vrel ⊑ V'⌝ -∗
      Φ #☠) -∗
    instr th E (StoreN 8 (writes_at o) #l #z') Φ.
  Proof. intros. apply store_thread; [apply writes_at_atomic|done..]. Qed.

  (** [compare_exchange]: the read of the failure at [reads_at failure],
      and the read and the write of the success at [success]. *)
  Lemma compare_exchange_order th b l γ rule z t V q (success failure : order)
      e d V0 Vrel E Φ :
    ↑histN ⊆ E → rule e = Open → (0 ≤ d < 2 ^ 64)%Z →
    Mask th b -∗ acell l γ rule z t V -∗ aseen l γ q -∗ ⊒V0 -∗
    Did (writes_at success) Vrel th -∗
    (∀ (z' : Z) V'',
      Mask th b -∗ ⊒V'' -∗ @{V''} aseen l γ q -∗ ⌜V0 ⊑ V''⌝ -∗
      (if decide (z' = e) then
         ∃ Vw, ⌜e = z⌝ ∗ acell l γ rule d (t + 1)%positive Vw ∗ ⌜V ⊑ Vw⌝ ∗
           wrote l γ (t + 1)%positive d Vw ∗
           @{V''} (if decide (rule d = Held)
                   then turn l γ (t + 1)%positive else True) ∗
           ⌜if decide (AcqRel ⊑ writes_at success) then V'' ⊑ Vw
            else Vrel ⊑ Vw⌝ ∗
           Acquired (reads_at success) Vw V'' th
       else
         ∃ t' V', acell l γ rule z t V ∗ wrote l γ t' z' V' ∗
           Acquired (reads_at failure) V' V'' th) -∗ Φ #z') -∗
    instr th E
      (CasN 8 #l #e #d (reads_at failure) (reads_at success) (writes_at success)) Φ.
  Proof.
    intros. apply compare_exchange_thread;
      [apply reads_at_atomic|apply reads_at_atomic|apply writes_at_atomic|done..].
  Qed.

  (** [rmw]. *)
  Lemma rmw_order th b l γ rule z t V q op (o : order) k V0 Vrel E Φ :
    ↑histN ⊆ E →
    (∀ x, is_Some (rmw_eval op x k)) →
    (∀ x, rule x ≠ Held) → rule z = Open →
    (∀ zn, rmw_eval op z k = Some zn → (0 ≤ zn < 2 ^ 64)%Z) →
    Mask th b -∗ acell l γ rule z t V -∗ aseen l γ q -∗ ⊒V0 -∗
    Did (writes_at o) Vrel th -∗
    (∀ (zn : Z) Vw V'',
      Mask th b -∗ ⌜rmw_eval op z k = Some zn⌝ -∗ ⊒V'' -∗
      @{V''} aseen l γ q -∗ ⌜V0 ⊑ V''⌝ -∗
      acell l γ rule zn (t + 1)%positive Vw -∗ ⌜V ⊑ Vw⌝ -∗
      wrote l γ (t + 1)%positive zn Vw -∗
      ⌜if decide (AcqRel ⊑ writes_at o) then V'' ⊑ Vw else Vrel ⊑ Vw⌝ -∗
      Acquired (reads_at o) Vw V'' th -∗ Φ #z) -∗
    instr th E (RmwN 8 op #l #k (reads_at o) (writes_at o)) Φ.
  Proof.
    intros. apply rmw_thread; [apply reads_at_atomic|apply writes_at_atomic|done..].
  Qed.
End instructions.
