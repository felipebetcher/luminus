(** An atomic cell that threads share, with what its state guards.

    The cell is in an invariant of the kind [.Atomic]. The content is the
    cell, with its value [z] and its last write, and [R z] published by
    that write:

      [(value: 0 u64, w: 0 Write, cell: Cell(at, id, rule, value, w),
        held: At(R(value), view(w)))]

    Each instruction opens the invariant across its one step. A write
    moves the content from [R old] to [R new] by a step of the proof,
    [R old ∗ Give ⊢ |==> R new ∗ Get], which is run at the view of the new
    write. So what an order moves is read off where [Give] and [Get] stand
    at that view:

    - a write with [.Release] takes [Give] as the thread holds it, and a
      write without takes it released: [△{tid} Give];
    - the stake that opens the invariant goes through the step, at every
      order, and so does the part of the [Seen] where the write has
      [.Release]: a thread may leave them in what the new state guards;
    - a read with [.Acquire] gives [Get] to the thread, and a read without
      gives it pending: [▽{tid} Get].

    The view of a write that a compare-and-exchange makes is above the
    view of the write it read, at every order. That is why the step may
    take [R old], which the thread may not have seen.

    The mutex, [join], [Arc] and a counter are instances. *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.atomics Require Export views.
From luminus.gpfsl.logic Require Import lifting proofmode relacq.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** [fetch_add] and [fetch_sub] are [rmw] of [atomic.lus] at [.Add] and at
    [.Sub]: one instruction of the machine, the update in place of the
    eight bytes of a [u64], which gives the value it read, and writes the
    low [64] bits of the result. [or] is the order of its read and [ow]
    the order of its write. *)
Notation fetch_add or ow l k := (RmwN 8 PlusOp l%E k%E or ow) (only parsing).
Notation fetch_sub or ow l k := (RmwN 8 MinusOp l%E k%E or ow) (only parsing).

(** A number below [256] is a [u64], and so is a number below [2 ^ 64],
    as the type states it. *)

(** A load, a store, a compare-and-exchange and an update in place on an
    atomic cell are each one step of the machine, at every order. *)
Lemma read_atomic o (l : loc) : Atomic (LoadN 8 o #l).
Proof. rewrite /Atomic /=. eauto. Qed.
Lemma write_atomic o (l : loc) (z : Z) : Atomic (StoreN 8 o #l #z).
Proof. rewrite /Atomic /=. eauto. Qed.
Lemma cas_atomic (l : loc) (e d : Z) orf or ow :
  Atomic (CasN 8 #l #e #d orf or ow).
Proof. rewrite /Atomic /=. eauto. Qed.
Lemma rmw_atomic op (l : loc) (k : Z) or ow : Atomic (RmwN 8 op #l #k or ow).
Proof. rewrite /Atomic /=. eauto. Qed.

Section shared.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (l : loc) (γ : cell_name) (rule : Z → phase) (z e d k : Z).
  Implicit Types (R : Z → code) (n : name) (t : time) (V : view) (q : Qp).
  Implicit Types (tid : thread_id) (Φ : val → vProp) (dq : dfrac).

  Global Instance stake_objective n dq : Objective (stake n dq : vProp).
  Proof. rewrite /stake. apply _. Qed.

  (** ** What the invariant holds *)

  Definition shared_inside l γ rule R : code :=
    PExist (λ z : Z, PExist (λ t : time, PExist (λ V : view,
      PSep (PAtom (TCell l γ rule z t V)) (PMod (At V) (R z))))).

  Lemma shared_inside_interp l γ rule R :
    interp mask (shared_inside l γ rule R) ⊣⊢
    ∃ z t V, acell l γ rule z t V ∗ @{V} interp mask (R z).
  Proof. done. Qed.

  (** The content is objective whatever the state guards. *)
  Global Instance shared_inside_objective l γ rule R :
    Objective (interp mask (shared_inside l γ rule R)).
  Proof. apply objective_sound. by intros z t V. Qed.

  Lemma shared_inside_below l γ rule R lv :
    (∀ z, below (R z) lv) → below (shared_inside l γ rule R) lv.
  Proof. intros HR z t V. split; [done|]. apply HR. Qed.

  (** ** The cell is made, and ended *)

  (** The whole access to a cell makes the cell and its invariant. What the
      first state guards is made from [P] and from the whole stake of the
      invariant, whose name the content may use: [R] is a family over the
      name of the invariant and the [id] of the cell. The one who makes it
      holds the whole [Seen], and the [Turn] where the value is [Held]. *)
  Lemma shared_create l rule (R : name → cell_name → Z → code)
      (P : vProp) (Q : name → cell_name → vProp) z lv b :
    (∀ n γ z, below (R n γ z) lv) → lv < b →
    (∀ n γ, P ∗ stake n (DfracOwn 1) ⊢ |==> interp mask (R n γ z) ∗ Q n γ) →
    access u64 l (Init z) 1 -∗ P -∗ mask Shared b ==∗
    ∃ n γ, ⌜fam n = Shared ∧ level n = lv⌝ ∗
      invariant n (shared_inside l γ rule (R n γ)) ∗ Q n γ ∗ aseen l γ 1 ∗
      (if decide (rule z = Held) then ∃ t, turn l γ t else True) ∗
      mask Shared b.
  Proof.
    iIntros (HR Hb Hfill) "Hl HP Hm".
    iMod (cell_make l rule z P with "HP Hl")
      as (γ t V) "(Hcell & Hsh & #HV & HP & _ & Hturn)".
    assert (∀ n, Objective (interp mask (shared_inside l γ rule (R n γ))))
      as Hobj by (intros; apply _).
    assert (∀ n, below (shared_inside l γ rule (R n γ)) lv) as Hbel.
    { intros n. by apply shared_inside_below. }
    iMod (create_shared_named (λ n, shared_inside l γ rule (R n γ))
            (λ n, @{V} Q n γ)%I lv b Hobj Hbel Hb with "Hm [Hcell HP]")
      as (n) "(%Hn & #Hi & HQ & Hm)".
    { iIntros (n Hn) "Hs".
      iMod (at_step _ _ V (Hfill n γ) with "[HP Hs]") as "[HR $]".
      { rewrite view_at_sep. iFrame "HP". by rewrite view_at_objective_iff. }
      iModIntro. iApply shared_inside_interp. iExists z, t, V. iFrame. }
    iModIntro. iExists n, γ. iFrame "Hi Hsh Hm". iSplit; [done|].
    iDestruct (view_at_elim with "HV HQ") as "$".
    destruct (decide (rule z = Held)); [by iExists t|done].
  Qed.

  (** [cancel] and [unshare]: the whole stake and the whole [Seen] give the
      cell back, as a cell that is not atomic, with what its state guards.
      The whole [Seen] has seen the last write, so the stamp comes off. *)
  Lemma shared_cancel n l γ rule R b E :
    fam n = Shared → level n < b → ↑histN ⊆ E →
    ⎡hist_inv⎤ -∗ invariant n (shared_inside l γ rule R) -∗
    stake n (DfracOwn 1) -∗ aseen l γ 1 -∗ mask Shared b ={E}=∗
    ∃ z, access u64 l (Init z) 1 ∗ interp mask (R z) ∗ mask Shared b.
  Proof.
    iIntros (Hn ??) "#Hinv #Hi Hs Hsh Hm".
    iDestruct (cancel_shared with "Hi Hs Hm") as "[Hc $]"; [done..|].
    iDestruct (shared_inside_interp with "Hc") as (z t V) "[Hcell HR]".
    iDestruct (cell_whole_seen with "Hcell Hsh") as "#HV".
    iDestruct (view_at_elim with "HV HR") as "HR".
    iMod (cell_unmake with "Hinv Hcell Hsh") as "Hl"; [done|].
    iModIntro. iExists z. iFrame.
  Qed.

  (** ** [load] *)

  (** A load gives the value of some write. Where that value is [Final]
      the write is the last, and the load takes what it guards against
      [Give]: a step of the proof on [R z], which a load does not change.
      [Give] does not depend on what the thread has seen, since no write
      publishes it. *)
  Lemma shared_load n l γ rule R dq q o tid (Give : vProp) (Get : Z → vProp)
      `{!Objective Give} Φ :
    fam n = Shared → Relaxed ⊑ o →
    (∀ z, rule z = Final →
      interp mask (R z) ∗ Give ⊢ |==> interp mask (R z) ∗ Get z) →
    invariant n (shared_inside l γ rule R) -∗ stake n dq -∗ aseen l γ q -∗
    Give -∗
    (∀ (z' : Z) t' V', stake n dq -∗ aseen l γ q -∗ wrote l γ t' z' V' -∗
      ⌜(0 ≤ z' < 2 ^ 64)%Z⌝ -∗
      (if decide (AcqRel ⊑ o) then ⊒V' else ▽{tid} (⊒V')) -∗
      (if decide (rule z' = Final)
       then (if decide (AcqRel ⊑ o) then Get z' else ▽{tid} (Get z'))
       else Give) -∗ Φ #z') -∗
    vlwp tid ⊤ (LoadN 8 o #l) Φ.
  Proof.
    iIntros (Hn Ho Hstep) "#Hi Hs Hsh Hg HΦ".
    iDestruct (monPred_in_intro True%I with "[//]") as (V0) "[#HV0 _]".
    pose proof (read_atomic o l).
    iApply (vlwp_atomic _ _ _ _ (S (level n))); [done|done|]. iIntros "Hm".
    iDestruct (open_shared with "Hi Hs Hm") as "(Hc & Ho & Hs & Hm)";
      [done|lia|].
    iDestruct (shared_inside_interp with "Hc") as (z t V) "[Hcell HR]".
    iModIntro.
    iApply (cell_load with "[$Hcell $Hsh $HV0]"); [done..|].
    iIntros "!>" (z' t' V' V'') "(Hcell & #HV'' & Hsh & _ & #Hw & Hacq)".
    iDestruct (view_at_elim with "HV'' Hsh") as "Hsh".
    iDestruct (cell_wrote with "Hcell Hw") as %(Hle & Heq & Hfin).
    iDestruct (cell_wrote_range with "Hcell Hw") as %Hz'.
    iAssert (if decide (AcqRel ⊑ o) then ⊒V' else ▽{tid} (⊒V'))%I
      with "[Hacq]" as "#Hsaw".
    { destruct (decide (AcqRel ⊑ o)); [|done]. iDestruct "Hacq" as %HV'.
      by iApply (monPred_in_mono with "HV''"). }
    destruct (decide (rule z' = Final)) as [Hf|Hf].
    - destruct (Heq (Hfin Hf)) as [-> ->].
      iMod (at_step _ _ V (Hstep z Hf) with "[HR Hg]") as "HRG".
      { rewrite view_at_sep. iFrame "HR". by rewrite view_at_objective_iff. }
      rewrite view_at_sep. iDestruct "HRG" as "[HR Hget]".
      iDestruct (close_shared _ (shared_inside l γ rule R)
                   with "[Hcell HR] Ho Hm") as "Hm"; [done| |].
      { iApply shared_inside_interp. iExists z, _, V. iFrame. }
      iModIntro. iFrame "Hm". iApply ("HΦ" with "Hs Hsh Hw [//] Hsaw").
      rewrite (decide_True _ _ Hf).
      destruct (decide (AcqRel ⊑ o)).
      + iApply (view_at_elim with "Hsaw Hget").
      + iApply (acq_at_intro with "Hsaw Hget").
    - iDestruct (close_shared _ (shared_inside l γ rule R)
                   with "[Hcell HR] Ho Hm") as "Hm"; [done| |].
      { iApply shared_inside_interp. iExists z, _, V. iFrame. }
      iModIntro. iFrame "Hm". iApply ("HΦ" with "Hs Hsh Hw [//] Hsaw").
      rewrite (decide_False _ _ Hf). iExact "Hg".
  Qed.

  (** ** [store] *)

  (** A store of a [u64] by the holder of the [Turn]. It puts [R z'] in the
      place of what the old value guarded, and gives that to the thread
      under the view of the old write: the value was [Held], as the [Turn]
      says. *)
  Lemma shared_store_held n l γ rule R dq q o (z' : Z) t tid (Give Get : vProp) Φ :
    fam n = Shared → Relaxed ⊑ o → (0 ≤ z' < 2 ^ 64)%Z →
    (Give ∗ stake n dq ∗
       (if decide (AcqRel ⊑ o) then aseen l γ q else True) ⊢ |==>
      interp mask (R z') ∗ Get) →
    invariant n (shared_inside l γ rule R) -∗ stake n dq -∗ aseen l γ q -∗
    turn l γ t -∗
    (if decide (AcqRel ⊑ o) then Give else △{tid} Give) -∗
    (Get -∗
      (if decide (AcqRel ⊑ o) then True else aseen l γ q) -∗
      (if decide (rule z' = Held) then ∃ t', turn l γ t' else True) -∗
      (∃ z V, ⌜rule z = Held⌝ ∗ @{V} interp mask (R z)) -∗
      Φ #☠) -∗
    vlwp tid ⊤ (StoreN 8 o #l #z') Φ.
  Proof.
    iIntros (Hn Ho Hz' Hstep) "#Hi Hs Hsh Ht Hg HΦ".
    iAssert (∀ Vg V0 Vrel,
      ⌜if decide (AcqRel ⊑ o) then Vg ⊑ V0 else Vg ⊑ Vrel⌝ -∗
      @{Vg} Give -∗ ⊒V0 -∗
      (if decide (AcqRel ⊑ o) then True else △{tid} (⊒Vrel)) -∗
      vlwp tid ⊤ (StoreN 8 o #l #z') Φ)%I with "[Hs Hsh Ht HΦ]" as "Hcore".
    { iIntros (Vg V0 Vrel HVg) "Hg #HV0 Hrel".
      pose proof (write_atomic o l z').
      iApply (vlwp_atomic _ _ _ _ (S (level n))); [done|done|]. iIntros "Hm".
      iDestruct (open_shared with "Hi Hs Hm") as "(Hc & Ho & Hs & Hm)";
        [done|lia|].
      iDestruct (shared_inside_interp with "Hc") as (z t0 V) "[Hcell Hold]".
      iDestruct (cell_turn_last with "Hcell Ht") as %[-> Hheld].
      iModIntro.
      iApply (cell_store _ _ _ _ _ _ _ _ _ _ V0 Vrel
                with "[$Hcell $Hsh $Ht $HV0 $Hrel]"); [done..|].
      iIntros "!>" (t' V' V'')
        "(Hcell & #HV'' & Hsh & Hturn & _ & %HV0 & %HV' & %HVo)".
      iAssert (⊒V')%I as "#HV'"; [by iApply (monPred_in_mono with "HV''")|].
      iAssert (@{V'} Give)%I with "[Hg]" as "Hg".
      { iApply (view_at_mono_2 with "Hg").
        destruct (decide (AcqRel ⊑ o)); [by subst; etrans|by etrans]. }
      iAssert (@{V'} (if decide (AcqRel ⊑ o) then aseen l γ q else True) ∗
               (if decide (AcqRel ⊑ o) then True else aseen l γ q))%I
        with "[Hsh]" as "[Hin Hout]".
      { destruct (decide (AcqRel ⊑ o)).
        - subst. by iFrame "Hsh".
        - iSplitR; [by rewrite view_at_pure|].
          iApply (view_at_elim with "HV'' Hsh"). }
      iMod (at_step _ _ V' Hstep with "[Hg Hs Hin]") as "HRG".
      { rewrite !view_at_sep (view_at_objective_iff (stake n dq)). iFrame. }
      rewrite view_at_sep. iDestruct "HRG" as "[HR Hget]".
      iDestruct (close_shared _ (shared_inside l γ rule R)
                   with "[Hcell HR] Ho Hm") as "Hm"; [done| |].
      { iApply shared_inside_interp. iExists z', _, V'. iFrame. }
      iModIntro. iFrame "Hm".
      iDestruct (view_at_elim with "HV' Hget") as "Hget".
      iApply ("HΦ" with "Hget Hout [Hturn] [Hold]").
      - destruct (decide (rule z' = Held)); [|done]. iExists t'.
        iApply (view_at_elim with "HV'' Hturn").
      - iExists z, V. by iFrame. }
    destruct (decide (AcqRel ⊑ o)) as [Ha|Ha].
    - iDestruct (view_at_intro with "Hg") as (Vg) "[#HVg Hg]".
      iApply ("Hcore" $! Vg Vg ∅ with "[//] Hg HVg [//]").
    - iApply (vlwp_rel_revert_view_at with "Hg").
      iIntros (Vrel) "#Hrel Hg #HVrel".
      iApply ("Hcore" $! Vrel Vrel Vrel with "[//] Hg HVrel Hrel").
  Qed.

  (** A store of a [u64] by the holder of the [Turn]. It puts [R z'] in the
      place of what the old value guarded, which is dropped. *)
  Lemma shared_store n l γ rule R dq q o (z' : Z) t tid (Give Get : vProp) Φ :
    fam n = Shared → Relaxed ⊑ o → (0 ≤ z' < 2 ^ 64)%Z →
    (Give ∗ stake n dq ∗
       (if decide (AcqRel ⊑ o) then aseen l γ q else True) ⊢ |==>
      interp mask (R z') ∗ Get) →
    invariant n (shared_inside l γ rule R) -∗ stake n dq -∗ aseen l γ q -∗
    turn l γ t -∗
    (if decide (AcqRel ⊑ o) then Give else △{tid} Give) -∗
    (Get -∗
      (if decide (AcqRel ⊑ o) then True else aseen l γ q) -∗
      (if decide (rule z' = Held) then ∃ t', turn l γ t' else True) -∗
      Φ #☠) -∗
    vlwp tid ⊤ (StoreN 8 o #l #z') Φ.
  Proof.
    iIntros (Hn Ho Hz' Hstep) "#Hi Hs Hsh Ht Hg HΦ".
    iApply (shared_store_held with "Hi Hs Hsh Ht Hg"); [done..|].
    iIntros "Hget Hout Hturn _". iApply ("HΦ" with "Hget Hout Hturn").
  Qed.

  (** ** [compare_exchange] *)

  (** A compare-and-exchange from a value that is [Open]. It gives the
      value it found, and it succeeded where that is the value expected.
      Where it succeeds the step of the proof is run, at the view of the
      new write. Where it fails nothing moves, and the thread knows a write
      of the value it was given. *)
  Lemma shared_cas n l γ rule R dq q orf or ow e d tid (Give Get : vProp) Φ :
    fam n = Shared → Relaxed ⊑ orf → Relaxed ⊑ or → Relaxed ⊑ ow →
    rule e = Open → (0 ≤ d < 2 ^ 64)%Z →
    (interp mask (R e) ∗ Give ∗ stake n dq ∗
       (if decide (AcqRel ⊑ ow) then aseen l γ q else True) ⊢ |==>
      interp mask (R d) ∗ Get) →
    invariant n (shared_inside l γ rule R) -∗ stake n dq -∗ aseen l γ q -∗
    (if decide (AcqRel ⊑ ow) then Give else △{tid} Give) -∗
    (∀ z' : Z,
      (if decide (z' = e) then
         (if decide (AcqRel ⊑ or) then Get else ▽{tid} Get) ∗
         (if decide (AcqRel ⊑ ow) then True else aseen l γ q) ∗
         (if decide (rule d = Held) then ∃ t, turn l γ t else True)
       else
         stake n dq ∗ aseen l γ q ∗
         (if decide (AcqRel ⊑ ow) then Give else △{tid} Give) ∗
         ∃ t' V', wrote l γ t' z' V' ∗
           (if decide (AcqRel ⊑ orf) then ⊒V' else ▽{tid} (⊒V'))) -∗
      Φ #z') -∗
    vlwp tid ⊤ (CasN 8 #l #e #d orf or ow) Φ.
  Proof.
    iIntros (Hn ??? He Hd Hstep) "#Hi Hs Hsh Hg HΦ".
    iAssert (∀ Vg V0 Vrel,
      ⌜if decide (AcqRel ⊑ ow) then Vg ⊑ V0 else Vg ⊑ Vrel⌝ -∗
      @{Vg} Give -∗ ⊒V0 -∗
      (if decide (AcqRel ⊑ ow) then True else △{tid} (⊒Vrel)) -∗
      (∀ z' : Z,
        (if decide (z' = e) then
           (if decide (AcqRel ⊑ or) then Get else ▽{tid} Get) ∗
           (if decide (AcqRel ⊑ ow) then True else aseen l γ q) ∗
           (if decide (rule d = Held) then ∃ t, turn l γ t else True)
         else
           stake n dq ∗ aseen l γ q ∗ @{Vg} Give ∗
           ∃ t' V', wrote l γ t' z' V' ∗
             (if decide (AcqRel ⊑ orf) then ⊒V' else ▽{tid} (⊒V'))) -∗
        Φ #z') -∗
      vlwp tid ⊤ (CasN 8 #l #e #d orf or ow) Φ)%I with "[Hs Hsh]" as "Hcore".
    { iIntros (Vg V0 Vrel HVg) "Hg #HV0 Hrel HΦ".
      pose proof (cas_atomic l e d orf or ow).
      iApply (vlwp_atomic _ _ _ _ (S (level n))); [done|done|]. iIntros "Hm".
      iDestruct (open_shared with "Hi Hs Hm") as "(Hc & Ho & Hs & Hm)";
        [done|lia|].
      iDestruct (shared_inside_interp with "Hc") as (z t V) "[Hcell HR]".
      iModIntro.
      iApply (cell_cas _ _ _ _ _ _ _ orf or ow e d tid V0 Vrel
                with "[$Hcell $Hsh $HV0 $Hrel]"); [done..|].
      iIntros "!>" (z' V'') "(#HV'' & Hsh & %HV0 & Hcase)".
      iSpecialize ("HΦ" $! z').
      destruct (decide (z' = e)) as [->|Hne].
      - iDestruct "Hcase"
          as (Vw) "(<- & Hcell & %HVw & _ & Hturn & %HVo & Hacq)".
        iAssert (@{Vw} Give)%I with "[Hg]" as "Hg".
        { iApply (view_at_mono_2 with "Hg").
          destruct (decide (AcqRel ⊑ ow)); [by etrans; [|etrans]|by etrans]. }
        iDestruct (view_at_mono_2 _ Vw with "HR") as "HR"; [done|].
        iAssert (@{Vw} (if decide (AcqRel ⊑ ow) then aseen l γ q else True) ∗
                 (if decide (AcqRel ⊑ ow) then True else aseen l γ q))%I
          with "[Hsh]" as "[Hin Hout]".
        { destruct (decide (AcqRel ⊑ ow)).
          - iSplitL; [|done]. by iApply (view_at_mono_2 with "Hsh").
          - iSplitR; [by rewrite view_at_pure|].
            iApply (view_at_elim with "HV'' Hsh"). }
        iMod (at_step _ _ Vw Hstep with "[HR Hg Hs Hin]") as "HRG".
        { rewrite !view_at_sep (view_at_objective_iff (stake n dq)). iFrame. }
        rewrite view_at_sep. iDestruct "HRG" as "[HR Hget]".
        iDestruct (close_shared _ (shared_inside l γ rule R)
                     with "[Hcell HR] Ho Hm") as "Hm"; [done| |].
        { iApply shared_inside_interp. iExists d, _, Vw. iFrame. }
        iModIntro. iFrame "Hm". iApply "HΦ".
        iFrame "Hout". iSplitL "Hget Hacq".
        { destruct (decide (AcqRel ⊑ or)).
          - iDestruct "Hacq" as %HVw'. iApply (view_at_elim with "[] Hget").
            by iApply (monPred_in_mono with "HV''").
          - iApply (acq_at_intro with "Hacq Hget"). }
        destruct (decide (rule d = Held)); [|done]. iExists _.
        iApply (view_at_elim with "HV'' Hturn").
      - iDestruct "Hcase" as (t' V') "(Hcell & #Hw & Hacq)".
        iDestruct (close_shared _ (shared_inside l γ rule R)
                     with "[Hcell HR] Ho Hm") as "Hm"; [done| |].
        { iApply shared_inside_interp. iExists z, _, V. iFrame. }
        iModIntro. iFrame "Hm". iApply "HΦ". iFrame "Hs".
        iDestruct (view_at_elim with "HV'' Hsh") as "$". iFrame "Hg".
        iExists t', V'. iFrame "Hw".
        destruct (decide (AcqRel ⊑ orf)); [|done]. iDestruct "Hacq" as %HV'.
        by iApply (monPred_in_mono with "HV''"). }
    destruct (decide (AcqRel ⊑ ow)) as [Ha|Ha].
    - iDestruct (view_at_intro with "Hg") as (Vg) "[#HVg Hg]".
      iApply ("Hcore" $! Vg Vg ∅ with "[//] Hg HVg [//]").
      iIntros (z') "H". iApply ("HΦ" $! z'). destruct (decide (z' = e)); [done|].
      iDestruct "H" as "($ & $ & Hg & $)". iApply (view_at_elim with "HVg Hg").
    - iApply (vlwp_rel_revert_view_at with "Hg").
      iIntros (Vrel) "#Hrel Hg #HVrel".
      iApply ("Hcore" $! Vrel Vrel Vrel with "[//] Hg HVrel Hrel").
      iIntros (z') "H". iApply ("HΦ" $! z'). destruct (decide (z' = e)); [done|].
      iDestruct "H" as "($ & $ & Hg & $)". iApply (rel_at_intro with "Hrel Hg").
  Qed.

  (** ** [fetch_add] and [fetch_sub] *)

  (** An update in place on a cell whose every value is [Open]: one
      instruction, with the invariant open across it. It read the last
      write, so the step of the proof is run on what the value of the cell
      guarded, at the view of the new write. The cell then holds the low
      [64] bits of the result. It gives the value that was there. *)
  Lemma shared_rmw n l γ rule R dq q op or ow k tid (Give : vProp)
      (Get : Z → vProp) Φ :
    fam n = Shared → Relaxed ⊑ or → Relaxed ⊑ ow → (∀ z, rule z = Open) →
    (∀ z, is_Some (rmw_eval op z k)) →
    (∀ z zn, rmw_eval op z k = Some zn →
      interp mask (R z) ∗ Give ∗ stake n dq ∗
        (if decide (AcqRel ⊑ ow) then aseen l γ q else True) ⊢ |==>
      interp mask (R (zn `mod` 2 ^ 64)%Z) ∗ Get z) →
    invariant n (shared_inside l γ rule R) -∗ stake n dq -∗ aseen l γ q -∗
    (if decide (AcqRel ⊑ ow) then Give else △{tid} Give) -∗
    (∀ z : Z,
      (if decide (AcqRel ⊑ or) then Get z else ▽{tid} (Get z)) -∗
      (if decide (AcqRel ⊑ ow) then True else aseen l γ q) -∗ Φ #z) -∗
    vlwp tid ⊤ (RmwN 8 op #l #k or ow) Φ.
  Proof.
    iIntros (Hn ?? Hrule Hop Hstep) "#Hi Hs Hsh Hg HΦ".
    iAssert (∀ Vg V0 Vrel,
      ⌜if decide (AcqRel ⊑ ow) then Vg ⊑ V0 else Vg ⊑ Vrel⌝ -∗
      @{Vg} Give -∗ ⊒V0 -∗
      (if decide (AcqRel ⊑ ow) then True else △{tid} (⊒Vrel)) -∗
      vlwp tid ⊤ (RmwN 8 op #l #k or ow) Φ)%I with "[Hs Hsh HΦ]" as "Hcore".
    { iIntros (Vg V0 Vrel HVg) "Hg #HV0 Hrel".
      pose proof (rmw_atomic op l k or ow).
      iApply (vlwp_atomic _ _ _ _ (S (level n))); [done|done|]. iIntros "Hm".
      iDestruct (open_shared with "Hi Hs Hm") as "(Hc & Ho & Hs & Hm)";
        [done|lia|].
      iDestruct (shared_inside_interp with "Hc") as (z t V) "[Hcell HR]".
      iModIntro.
      iApply (cell_rmw _ _ _ _ _ _ _ op or ow k tid V0 Vrel
                with "[$Hcell $Hsh $HV0 $Hrel]"); [done|done|done|done| | |].
      { intros x. by rewrite Hrule. }
      { apply Hrule. }
      iIntros "!>" (zn Vw V'')
        "(%Hzn & #HV'' & Hsh & %HV0 & Hcell & %HVw & _ & %HVo & Hacq)".
      iAssert (@{Vw} Give)%I with "[Hg]" as "Hg".
      { iApply (view_at_mono_2 with "Hg").
        destruct (decide (AcqRel ⊑ ow)); [by etrans; [|etrans]|by etrans]. }
      iDestruct (view_at_mono_2 _ Vw with "HR") as "HR"; [done|].
      iAssert (@{Vw} (if decide (AcqRel ⊑ ow) then aseen l γ q else True) ∗
               (if decide (AcqRel ⊑ ow) then True else aseen l γ q))%I
        with "[Hsh]" as "[Hin Hout]".
      { destruct (decide (AcqRel ⊑ ow)).
        - iSplitL; [|done]. by iApply (view_at_mono_2 with "Hsh").
        - iSplitR; [by rewrite view_at_pure|].
          iApply (view_at_elim with "HV'' Hsh"). }
      iMod (at_step _ _ Vw (Hstep z zn Hzn) with "[HR Hg Hs Hin]") as "HRG".
      { rewrite !view_at_sep (view_at_objective_iff (stake n dq)). iFrame. }
      rewrite view_at_sep. iDestruct "HRG" as "[HR Hget]".
      iDestruct (close_shared _ (shared_inside l γ rule R)
                   with "[Hcell HR] Ho Hm") as "Hm"; [done| |].
      { iApply shared_inside_interp. iExists (zn `mod` 2 ^ 64)%Z, _, Vw. iFrame. }
      iModIntro. iFrame "Hm". iApply ("HΦ" with "[Hget Hacq] Hout").
      destruct (decide (AcqRel ⊑ or)).
      - iDestruct "Hacq" as %HVw'. iApply (view_at_elim with "[] Hget").
        by iApply (monPred_in_mono with "HV''").
      - iApply (acq_at_intro with "Hacq Hget"). }
    destruct (decide (AcqRel ⊑ ow)) as [Ha|Ha].
    - iDestruct (view_at_intro with "Hg") as (Vg) "[#HVg Hg]".
      iApply ("Hcore" $! Vg Vg ∅ with "[//] Hg HVg [//]").
    - iApply (vlwp_rel_revert_view_at with "Hg").
      iIntros (Vrel) "#Hrel Hg #HVrel".
      iApply ("Hcore" $! Vrel Vrel Vrel with "[//] Hg HVrel Hrel").
  Qed.

  (** [fetch_add] is the update in place that adds. *)
  Lemma fetch_add_spec n l γ rule R dq q or ow k tid (Give : vProp)
      (Get : Z → vProp) Φ :
    fam n = Shared → Relaxed ⊑ or → Relaxed ⊑ ow → (∀ z, rule z = Open) →
    (∀ z, interp mask (R z) ∗ Give ∗ stake n dq ∗
        (if decide (AcqRel ⊑ ow) then aseen l γ q else True) ⊢ |==>
      interp mask (R ((z + k) `mod` 2 ^ 64)%Z) ∗ Get z) →
    invariant n (shared_inside l γ rule R) -∗ stake n dq -∗ aseen l γ q -∗
    (if decide (AcqRel ⊑ ow) then Give else △{tid} Give) -∗
    (∀ z : Z,
      (if decide (AcqRel ⊑ or) then Get z else ▽{tid} (Get z)) -∗
      (if decide (AcqRel ⊑ ow) then True else aseen l γ q) -∗ Φ #z) -∗
    vlwp tid ⊤ (fetch_add or ow #l #k) Φ.
  Proof.
    iIntros (Hn ?? Hrule Hstep) "#Hi Hs Hsh Hg HΦ".
    iApply (shared_rmw _ _ _ _ _ _ _ PlusOp or ow k tid Give Get
              with "Hi Hs Hsh Hg HΦ"); [done..| |].
    - intros z. by eexists.
    - intros z zn [= <-]. apply Hstep.
  Qed.

  (** [fetch_sub] is the update in place that subtracts. *)
  Lemma fetch_sub_spec n l γ rule R dq q or ow k tid (Give : vProp)
      (Get : Z → vProp) Φ :
    fam n = Shared → Relaxed ⊑ or → Relaxed ⊑ ow → (∀ z, rule z = Open) →
    (∀ z, interp mask (R z) ∗ Give ∗ stake n dq ∗
        (if decide (AcqRel ⊑ ow) then aseen l γ q else True) ⊢ |==>
      interp mask (R ((z - k) `mod` 2 ^ 64)%Z) ∗ Get z) →
    invariant n (shared_inside l γ rule R) -∗ stake n dq -∗ aseen l γ q -∗
    (if decide (AcqRel ⊑ ow) then Give else △{tid} Give) -∗
    (∀ z : Z,
      (if decide (AcqRel ⊑ or) then Get z else ▽{tid} (Get z)) -∗
      (if decide (AcqRel ⊑ ow) then True else aseen l γ q) -∗ Φ #z) -∗
    vlwp tid ⊤ (fetch_sub or ow #l #k) Φ.
  Proof.
    iIntros (Hn ?? Hrule Hstep) "#Hi Hs Hsh Hg HΦ".
    iApply (shared_rmw _ _ _ _ _ _ _ MinusOp or ow k tid Give Get
              with "Hi Hs Hsh Hg HΦ"); [done..| |].
    - intros z. by eexists.
    - intros z zn [= <-]. apply Hstep.
  Qed.
End shared.
