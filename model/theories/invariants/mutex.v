(** The mutex of the library, as a test of the rules.

    A flag cell and an invariant. The invariant holds the access of the flag
    and, while the flag is zero, what the mutex protects. [lock] is a loop
    on one compare-and-exchange, and [unlock] is one store. Each opens the
    invariant across that one instruction.

    The test ends with a program of three threads, proved safe on the
    machine from nothing but the lemmas of this folder. *)

From iris.algebra Require Import dfrac.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import adequacy.
From luminus.invariants Require Export machine props.
From iris.prelude Require Import options.

(** The tokens of the machine that a content may hold: the access of a
    cell, with its part and the number the cell holds. *)
Inductive atom := Access (l : nat) (dq : dfrac) (n : nat).

(** The codes of this machine. Its logic has no modality. *)
Definition code : Type := prop atom Empty_set.

Section mutex.
  Context `{!cellGS Σ, !levGS Σ code}.
  Implicit Types (flag data l b : nat) (R : code) (n : name).
  Implicit Types (Φ : nat → iProp Σ).

  Definition atom_interp (a : atom) : iProp Σ :=
    match a with Access l dq n => l ↦{dq} n end.

  Global Instance cell_universe : Universe (iPropI Σ) code :=
    prop_universe atom_interp no_modal.

  (** What the invariant of a mutex holds. *)
  Definition inside flag R : code :=
    PExist (λ state : nat,
      PSep (PAtom (Access flag (DfracOwn 1) state))
           (if decide (state = 0) then R else PPure True)).

  Definition lock flag : expr := Loop (Cas (Val flag) (Val 0) (Val 1)).
  Definition unlock flag : expr := Store (Val flag) (Val 0).

  Lemma inside_below flag R l : below R l → below (inside flag R) l.
  Proof. intros HR state. split; [done|]. by destruct (decide _). Qed.

  Lemma inside_interp flag R :
    interp mask (inside flag R) ⊣⊢
    ∃ state, flag ↦ state ∗ (if decide (state = 0) then interp mask R else True).
  Proof. simpl. f_equiv=> state. by destruct (decide _). Qed.

  (** A mutex is made from the flag at zero and what it protects. *)
  Lemma mutex_create flag R l b :
    below R l → l < b →
    flag ↦ 0 -∗ interp mask R -∗ mask Shared b ==∗
    ∃ n, ⌜fam n = Shared ∧ level n = l⌝ ∗ invariant n (inside flag R) ∗
         stake n (DfracOwn 1) ∗ mask Shared b.
  Proof.
    iIntros (??) "Hf HR Hm".
    iApply (create (inside flag R) with "[Hf HR] Hm");
      [by apply inside_below|done|].
    iApply inside_interp. iExists 0. iFrame.
  Qed.

  (** [lock] gives what the mutex protects. Any part of the stake will do,
      and so will [Permanent]. *)
  Lemma lock_spec n flag R dq Φ :
    fam n = Shared →
    invariant n (inside flag R) -∗ stake n dq -∗
    (interp mask R -∗ stake n dq -∗ Φ 0) -∗
    lwp NotStuck ⊤ (lock flag) Φ.
  Proof.
    iIntros (Hn) "#Hi Hs HΦ". iLöb as "IH".
    iApply (lwp_pure _ (lock flag)); [done|]. iNext.
    iApply (lwp_bind_item (IfCtx (lock flag) (Val 0))).
    iApply (lwp_atomic _ _ _ _ (S (level n))); [done|]. iIntros "Hm".
    rewrite -Hn.
    iDestruct (open with "Hi Hs Hm") as "(Hc & Ho & Hs & Hm)"; [lia|].
    iDestruct (inside_interp with "Hc") as (state) "[Hf Hheld]".
    iModIntro. iApply (wp_wand with "[Hf]"); [by iApply wp_cas|].
    iIntros (v) "[-> Hf]". destruct (decide (state = 0)) as [->|Hne].
    - (* The flag was zero: it is one now, and the content is taken. *)
      iDestruct (close with "[Hf] Ho Hm") as "Hm".
      { iApply inside_interp. iExists 1. by iFrame. }
      iModIntro. iFrame "Hm". iApply lwp_pure; [done|]. iNext. simpl.
      iApply lwp_value. iApply ("HΦ" with "Hheld Hs").
    - (* The flag was not zero: nothing changes, and the loop goes on. *)
      iDestruct (close with "[Hf Hheld] Ho Hm") as "Hm".
      { iApply inside_interp. iExists state. rewrite decide_False //. iFrame. }
      iModIntro. iFrame "Hm". iApply lwp_pure; [done|]. iNext.
      rewrite decide_False //. iApply ("IH" with "Hs HΦ").
  Qed.

  (** [unlock] gives it back. *)
  Lemma unlock_spec n flag R dq Φ :
    fam n = Shared →
    invariant n (inside flag R) -∗ stake n dq -∗ interp mask R -∗
    (∀ v, stake n dq -∗ Φ v) -∗
    lwp NotStuck ⊤ (unlock flag) Φ.
  Proof.
    iIntros (Hn) "#Hi Hs HR HΦ".
    iApply (lwp_atomic _ _ _ _ (S (level n))); [done|]. iIntros "Hm".
    rewrite -Hn.
    iDestruct (open with "Hi Hs Hm") as "(Hc & Ho & Hs & Hm)"; [lia|].
    iDestruct (inside_interp with "Hc") as (state) "[Hf _]".
    iModIntro. iApply (wp_wand with "[Hf]"); [by iApply (wp_store _ _ _ 0)|].
    iIntros (v) "Hf".
    iDestruct (close with "[Hf HR] Ho Hm") as "Hm".
    { iApply inside_interp. iExists 0. iFrame. }
    iModIntro. iFrame "Hm". by iApply "HΦ".
  Qed.

  (** * A program *)

  (** The mutex protects a cell that holds an even number. *)
  Definition data_ok data : code :=
    PExist (λ v : nat,
      PSep (PAtom (Access data (DfracOwn 1) v)) (PPure (Nat.even v = true))).

  Definition is_even (a _ : nat) : nat := if Nat.even a then 1 else 0.

  (** Adds two to the cell, one at a time: between the two writes the cell
      is odd. *)
  Definition add_two flag data : expr :=
    Seq (lock flag)
      (Seq (Store (Val data) (BinOp Nat.add (Load (Val data)) (Val 1)))
        (Seq (Store (Val data) (BinOp Nat.add (Load (Val data)) (Val 1)))
          (unlock flag))).

  (** Stuck if it ever reads an odd number. *)
  Definition check flag data : expr :=
    Seq (lock flag)
      (Seq (Assert (BinOp is_even (Load (Val data)) (Val 0)))
        (unlock flag)).

  Definition client flag data : expr :=
    Seq (Fork (add_two flag data))
      (Seq (Fork (add_two flag data))
        (check flag data)).

  Lemma data_ok_interp data :
    interp mask (data_ok data) ⊣⊢ ∃ v, data ↦ v ∗ ⌜Nat.even v = true⌝.
  Proof. done. Qed.

  Lemma add_two_spec n flag data :
    fam n = Shared →
    invariant n (inside flag (data_ok data)) -∗ stake n DfracDiscarded -∗
    lwp NotStuck ⊤ (add_two flag data) (λ _, True).
  Proof.
    iIntros (Hn) "#Hi #Hs". iApply lwp_seq.
    iApply (lock_spec with "Hi Hs"); [done|]. iIntros "HR _ !>".
    iDestruct (data_ok_interp with "HR") as (v) "[Hd %Hv]".
    iApply lwp_seq. iApply (lwp_add_one with "Hd"). iIntros (_) "Hd !>".
    iApply lwp_seq. iApply (lwp_add_one with "Hd"). iIntros (_) "Hd !>".
    iApply (unlock_spec with "Hi Hs [Hd]"); [done| |by iIntros (?) "_"].
    iApply data_ok_interp. iExists _. iFrame "Hd". iPureIntro.
    replace (v + 1 + 1) with (S (S v)) by lia. done.
  Qed.

  Lemma check_spec n flag data :
    fam n = Shared →
    invariant n (inside flag (data_ok data)) -∗ stake n DfracDiscarded -∗
    lwp NotStuck ⊤ (check flag data) (λ _, True).
  Proof.
    iIntros (Hn) "#Hi #Hs". iApply lwp_seq.
    iApply (lock_spec with "Hi Hs"); [done|]. iIntros "HR _ !>".
    iDestruct (data_ok_interp with "HR") as (v) "[Hd %Hv]".
    iApply lwp_seq. iApply (lwp_bind_item AssertCtx).
    iApply (lwp_bind_item (OpLCtx is_even (Val 0))).
    iApply (lwp_load with "Hd"). iIntros "Hd /=".
    iApply lwp_pure; [done|]. iNext. iApply lwp_value. simpl.
    rewrite /is_even Hv. iApply lwp_pure; [done|]. iNext.
    iApply lwp_value. iNext.
    iApply (unlock_spec with "Hi Hs [Hd]"); [done| |by iIntros (?) "_"].
    iApply data_ok_interp. iExists _. by iFrame "Hd".
  Qed.

  Lemma client_spec flag data :
    flag ↦ 0 -∗ data ↦ 0 -∗ lwp NotStuck ⊤ (client flag data) (λ _, True).
  Proof.
    iIntros "Hf Hd".
    (* The mutex is made before the first step, at level 0. *)
    iApply (lwp_tracked _ _ _ _ 1); [done|]. iIntros "Hm".
    iMod (mutex_create flag (data_ok data) 0 1 with "Hf [Hd] Hm")
      as (n) "([%Hn _] & #Hi & Hs & $)"; [done|lia| |].
    { iApply data_ok_interp. iExists 0. by iFrame. }
    iMod (make_permanent with "Hs") as "#Hs". iModIntro.
    iApply lwp_seq. iApply (lwp_fork with "[]").
    { iNext. by iApply (add_two_spec with "Hi Hs"). }
    iIntros "!> !>".
    iApply lwp_seq. iApply (lwp_fork with "[]").
    { iNext. by iApply (add_two_spec with "Hi Hs"). }
    iIntros "!> !>". by iApply (check_spec with "Hi Hs").
  Qed.
End mutex.

(** * The program is safe *)

Definition cellΣ : gFunctors :=
  #[invΣ; gen_heapΣ nat nat; levΣ code].

(** No thread of the program is ever stuck: no cell is read or written that
    is not there, and the check never reads an odd number. *)
Theorem client_adequate flag data :
  flag ≠ data →
  adequate NotStuck (client flag data) {[flag := 0; data := 0]} (λ _ _, True).
Proof.
  intros Hne. apply (plain_adequacy cellΣ cell_lang code).
  intros Hinv Hlev κs.
  iMod (gen_heap_init (L:=nat) (V:=nat) {[flag := 0; data := 0]})
    as (Hheap) "(Hσ & Hpts & _)".
  pose (HG := CellGS cellΣ Hinv Hheap).
  iModIntro.
  iExists (λ σ _, gen_heap_interp σ), (λ _, True%I), (cell_universe (cellGS0:=HG)).
  iFrame "Hσ".
  rewrite big_sepM_insert; [|by rewrite lookup_singleton_ne].
  rewrite big_sepM_singleton. iDestruct "Hpts" as "[Hf Hd]".
  iApply (lwp_wand with "[Hf Hd]").
  { iApply (client_spec (cellGS0:=HG) with "Hf Hd"). }
  by iIntros (v) "_".
Qed.

Corollary client_safe flag data t σ e :
  flag ≠ data →
  rtc erased_step ([client flag data], {[flag := 0; data := 0]}) (t, σ) →
  e ∈ t → not_stuck e σ.
Proof.
  intros Hne Hsteps He.
  by eapply (adequate_not_stuck _ _ _ _ (client_adequate flag data Hne)).
Qed.
