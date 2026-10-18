(** The mutex of [std/mutex.lus], with one state.

    The flag is a cell of [shared.v]. Its rule: 0 is [Open], and any other
    value is [Held]. So the flag has a state, the value of its last write,
    and the content of the invariant is that of the library:

      [(state: 0 u64, w: 0 Write, flag: Cell(flag, id, rule, state, w),
        held: At(match is_zero(state) { .Yes { the data } .No { nothing } },
                 view(w)))]

    The flag is a [u64]: eight bytes that every access to it takes at
    once. [lock] is a loop on one compare-and-exchange from 0 to 1, at
    [.Acquire]. Where it succeeds it read the last write, so it takes the
    data, and it gets the [Turn] of the flag: the guard of the mutex.
    [unlock] is one store of 0 at [.Release], by the holder of the [Turn],
    which gives the data and the [Turn] back.

    The mutex is ended by [cancel], with the whole stake and the whole
    [Seen] of the flag. The flag comes back as a cell that is not atomic,
    and the data with it where the flag holds 0.

    [threads/mutex.v] has the two programs on a flag of one cell, with no
    [Turn]: there any thread that holds the data may store 0, the last
    write is not the state, and the content speaks of each write of 0. *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.threads Require Export spawn.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete relacq.
From luminus Require Import builtin wide.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** Takes the mutex: tries until the flag goes from 0 to 1. *)
Definition lock : val :=
  rec: "lock" ["m"] :=
    if: CasN 8 "m" #0 #1 Relaxed AcqRel Relaxed = #0 then #☠ else "lock" ["m"].

(** Gives the mutex back. *)
Definition unlock : val :=
  λ: ["m"], StoreN 8 AcqRel "m" #0.

Local Abbreviation join := luminus.threads.spawn.join.

(** The rule of the flag. *)
Definition mutex_rule (z : Z) : phase :=
  match z with 0%Z => Open | _ => Held end.

Section mutex.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (flag data : loc) (γ : cell_name) (Rd : code) (n : name).
  Implicit Types (tid : thread_id) (b l : nat) (Φ : val → vProp) (q : Qp).

  (** What each value of the flag guards: 0 guards what the mutex
      protects. *)
  Definition mutex_res Rd (z : Z) : code :=
    match z with 0%Z => Rd | _ => PPure True end.

  Definition mutex_inside flag γ Rd : code :=
    shared_inside flag γ mutex_rule (mutex_res Rd).

  (** The guard of the mutex: the [Turn] of its flag. *)
  Definition guard flag γ : vProp := ∃ t, turn flag γ t.

  (** A mutex is made from the access to its flag, which holds 0, and what
      it protects. *)
  Lemma mutex_make flag Rd l b :
    below Rd l → l < b →
    access u64 flag (Init 0%Z) 1 -∗ interp mask Rd -∗ mask Shared b ==∗
    ∃ n γ, ⌜fam n = Shared ∧ level n = l⌝ ∗
      invariant n (mutex_inside flag γ Rd) ∗ stake n (DfracOwn 1) ∗
      aseen flag γ 1 ∗ mask Shared b.
  Proof.
    iIntros (HRd Hl) "Hf HR Hm".
    iMod (shared_create flag mutex_rule (λ _ _, mutex_res Rd)
            (interp mask Rd) (λ n _, stake n (DfracOwn 1)) 0%Z l b
            with "Hf HR Hm") as (n γ) "(% & Hi & Hs & Hsh & _ & Hm)".
    { intros _ _ z. by destruct z. }
    { done. }
    { iIntros (n γ) "[$ $]". done. }
    iModIntro. iExists n, γ. by iFrame.
  Qed.

  (** [lock] gives what the mutex protects, and the guard. Any part of the
      stake will do, and so will [Permanent]. *)
  Lemma mutex_lock n flag γ Rd dq q tid Φ :
    fam n = Shared →
    invariant n (mutex_inside flag γ Rd) -∗ stake n dq -∗ aseen flag γ q -∗
    (interp mask Rd -∗ guard flag γ -∗ stake n dq -∗ aseen flag γ q -∗
      Φ #☠) -∗
    vlwp tid ⊤ (lock [ #flag])%E Φ.
  Proof.
    iIntros (Hn) "#Hi Hs Hsh HΦ". iLöb as "IH".
    rewrite /lock. vlwp_rec. vlwp_bind (Wide _ _ _ _ _).
    iMod (rel_True_intro tid) as "Hrel".
    iApply (shared_cas _ _ _ _ _ _ _ Relaxed AcqRel Relaxed 0%Z 1%Z tid True%I
              (interp mask Rd ∗ stake n dq)%I with "Hi Hs Hsh Hrel");
      [done|done|done|done|done|apply u64_byte; lia| |].
    { simpl. iIntros "(HR & _ & Hs & _) !>". by iFrame. }
    iIntros (z') "H". vlwp_op. destruct (decide (z' = 0%Z)) as [->|Hne]; simpl.
    - iDestruct "H" as "([HR Hs] & Hsh & Ht)".
      vlwp_if.
      iApply vlwp_value_into. iApply ("HΦ" with "HR Ht Hs Hsh").
    - iDestruct "H" as "(Hs & Hsh & _)".
      rewrite bool_decide_false; [|done]. vlwp_if.
      iApply ("IH" with "Hs Hsh HΦ").
  Qed.

  (** [unlock] takes the guard and what the mutex protects. *)
  Lemma mutex_unlock n flag γ Rd dq q tid Φ :
    fam n = Shared →
    invariant n (mutex_inside flag γ Rd) -∗ stake n dq -∗ aseen flag γ q -∗
    guard flag γ -∗ interp mask Rd -∗
    (stake n dq -∗ aseen flag γ q -∗ Φ #☠) -∗
    vlwp tid ⊤ (unlock [ #flag])%E Φ.
  Proof.
    iIntros (Hn) "#Hi Hs Hsh [%t Ht] HR HΦ". rewrite /unlock.
    vlwp_rec.
    iApply (shared_store _ _ _ _ _ _ _ AcqRel 0%Z _ _ (interp mask Rd)
              (stake n dq ∗ aseen flag γ q)%I with "Hi Hs Hsh Ht [HR]");
      [done|done|apply u64_byte; lia| | |].
    { simpl. iIntros "($ & $ & $) !>". done. }
    { simpl. iExact "HR". }
    simpl. iIntros "[Hs Hsh] _ _". iApply ("HΦ" with "Hs Hsh").
  Qed.

  (** [cancel]: the whole stake and the whole [Seen] end the mutex. The
      flag is a cell that is not atomic again, and where it holds 0 what
      the mutex protected comes back. A thread that holds the guard holds
      what the mutex protects already. *)
  Lemma mutex_cancel n flag γ Rd b E :
    fam n = Shared → level n < b → ↑histN ⊆ E →
    ⎡hist_inv⎤ -∗ invariant n (mutex_inside flag γ Rd) -∗
    stake n (DfracOwn 1) -∗ aseen flag γ 1 -∗ mask Shared b ={E}=∗
    ∃ z, access u64 flag (Init z) 1 ∗
      (if decide (z = 0%Z) then interp mask Rd else True) ∗ mask Shared b.
  Proof.
    iIntros (???) "Hinv Hi Hs Hsh Hm".
    iMod (shared_cancel with "Hinv Hi Hs Hsh Hm") as (z) "(Hf & HR & Hm)";
      [done..|].
    iModIntro. iExists z. iFrame "Hf Hm".
    case_decide; [subst; iExact "HR"|done].
  Qed.

  (** * A program *)

  (** The mutex protects the whole access to a cell of a [u64]. *)
  Definition cell_ok data : code :=
    PExist (λ z : Z, PAtom (TAccess CU64 data (Some z) 1)).

  Lemma cell_ok_interp data :
    interp mask (cell_ok data) ⊣⊢ ∃ z : Z, access u64 data (Init z) 1.
  Proof. done. Qed.
End mutex.

(** Adds one, modulo [2 ^ 64], to the second [u64] of a block, under the
    mutex whose flag is the first. *)
Definition add_under : val :=
  λ: ["b"],
    lock ["b"];;
    let: "d" := "b" +ₗ #8 in
    store_word ["d"; #8; load_int ["d"; #8; #0] + #1];;
    unlock ["b"];;
    #0.

(** The function of the second thread: its state is the address of the
    block, and its result has no word. *)
Definition add_state : val :=
  λ: ["s"; "r"], let: "b" := !"s" in add_under ["b"];; #☠.

(** Two threads add under the mutex. The first joins the second, takes the
    mutex, ends it, loads the cell with a load that is not atomic, and
    frees the block of the flag and the cell. Where [spawn] refuses, the
    first thread adds twice. *)
Definition mutex_client : expr :=
  let: "b" := new_at 8 [ #16] in
  store_word ["b"; #8; #0];;
  store_word ["b" +ₗ #8; #8; #0];;
  let: "s" := new [ #1] in
  "s" <- "b";;
  let: "h" := spawn 1 0 [add_state; "s"] in
  add_under ["b"];;
  (if: "h" = #0 then add_under ["b"] else join 1 0 ["h"; "s"]);;
  lock ["b"];;
  let: "x" := load_int ["b" +ₗ #8; #8; #0] in
  delete [ #16; "b"];;
  "x".

Section client.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Implicit Types (blk : loc) (γ : cell_name) (n : name) (tid : thread_id).

  Lemma add_under_spec n blk γ q tid Φ :
    fam n = Shared →
    invariant n (mutex_inside blk γ (cell_ok (blk >> 8))) -∗
    stake n (DfracOwn q) -∗ aseen blk γ q -∗
    (stake n (DfracOwn q) -∗ aseen blk γ q -∗ Φ #0) -∗
    vlwp tid ⊤ (add_under [ #blk])%E Φ.
  Proof.
    iIntros (?) "#Hi Hs Hsh HΦ". rewrite /add_under. vlwp_rec.
    vlwp_bind (lock _).
    iApply (mutex_lock with "Hi Hs Hsh"); [done|]. iIntros "HR Hg Hs Hsh".
    iDestruct (cell_ok_interp with "HR") as (z) "Hd". vlwp_seq.
    vlwp_op. vlwp_let.
    vlwp_bind (load_int _). iApply vlwp_base; [done|].
    wp_apply (read_integer with "Hd"); [done|]. iIntros "Hd". vlwp_op.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer_mod with "Hd"); [done|].
    iIntros "Hd". vlwp_seq.
    vlwp_bind (unlock _).
    iApply (mutex_unlock with "Hi Hs Hsh Hg [Hd]"); [done| |].
    { iApply cell_ok_interp. by iExists _. }
    iIntros "Hs Hsh". vlwp_seq. iApply vlwp_value_into.
    iApply ("HΦ" with "Hs Hsh").
  Qed.

  (** What the thread gives back with its result: its half of the stake and
      of the [Seen] of the flag. *)
  Definition add_result n blk γ (rs : list val) : code :=
    PSep (PStake n (DfracOwn (1/2))) (PAtom (TShare blk γ (1/2))).

  Lemma add_state_spec n blk γ ls lr tid Φ :
    fam n = Shared →
    invariant n (mutex_inside blk γ (cell_ok (blk >> 8))) -∗
    stake n (DfracOwn (1/2)) -∗ aseen blk γ (1/2) -∗
    access (array any 1) ls (Init (words [ #blk])) 1 -∗
    (stake n (DfracOwn (1/2)) -∗ aseen blk γ (1/2) -∗
      access (array any 1) ls (Init (words [ #blk])) 1 -∗ Φ #☠) -∗
    vlwp tid ⊤ (add_state [ #ls; #lr])%E Φ.
  Proof.
    iIntros (?) "#Hi Hs Hsh Hl HΦ". rewrite /add_state. vlwp_rec.
    rewrite /words /=. iDestruct (as_cell with "Hl") as "Hl".
    rewrite at_cell_0.
    vlwp_bind (!_)%E. iApply vlwp_base; [done|].
    wp_apply (read_one any with "Hl"); [done..|].
    iIntros (w) "[%Hw Hl]". simpl in Hw. simplify_eq. vlwp_let.
    vlwp_bind (add_under _).
    iApply (add_under_spec with "Hi Hs Hsh"); [done|].
    iIntros "Hs Hsh". vlwp_seq. iApply vlwp_value_into.
    iApply ("HΦ" with "Hs Hsh"). iApply as_array. by rewrite at_cell_0.
  Qed.

  Lemma mutex_client_spec tid : ⊢ vlwp tid ⊤ mutex_client (λ _, True).
  Proof.
    rewrite /mutex_client.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin (record [u64; u64]) with "[//]"); [done|].
    iIntros (blk) "[Hb Hfr]".
    rewrite (record_uninit_cut_mend [u64; u64] [0; 8]%nat); [|done].
    iDestruct "Hb" as "(_ & Hf & Hd & _)". rewrite shift_lblock_0. vlwp_let.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer false 8 is_align_8 _ _ _ _ 0%Z with "Hf");
      [done|by apply in_width_u64|].
    iIntros "Hf". vlwp_seq. vlwp_op.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer false 8 is_align_8 _ _ _ _ 0%Z with "Hd");
      [done|by apply in_width_u64|].
    iIntros "Hd". vlwp_seq.
    (* The mutex is made before the next step, at level 0. *)
    iApply (vlwp_tracked _ _ _ _ 1); [done|]. iIntros "Hm".
    iMod (mutex_make blk (cell_ok (blk >> 8)) 0 1 with "Hf [Hd] Hm")
      as (n γ) "([%Hn %Hl] & #Hi & Hs & Hsh & $)"; [done|lia| |].
    { iApply cell_ok_interp. by iExists _. }
    iAssert (stake n (DfracOwn (1/2)) ∗ stake n (DfracOwn (1/2)))%I
      with "[Hs]" as "[Hs1 Hs2]".
    { rewrite -stake_split Qp.div_2. iFrame. }
    iDestruct (aseen_cut _ _ (1/2) (1/2) with "[Hsh]") as "[Hsh1 Hsh2]".
    { by rewrite Qp.div_2. }
    iModIntro.
    (* The state: one word, the address of the block. *)
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin any with "[//]"); [done|]. iIntros (s) "[Hl _]".
    vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one any _ _ _ _ #blk #blk with "[$Hl]"); [done..|].
    iIntros "Hl". vlwp_seq.
    iAssert (access (array any 1) s (Init (words [ #blk])) 1) with "[Hl]"
      as "Hl".
    { iApply as_array. by rewrite at_cell_0. }
    vlwp_bind (spawn _ _ _).
    iApply (spawn_spec True 1 0
              (stake n (DfracOwn (1/2)) ∗ aseen blk γ (1/2))%I
              (add_result n blk γ) add_state s [ #blk] 1 0
              with "Hl [$Hs2 $Hsh2]"); [by iPureIntro|done| |].
    { iIntros (tid' k ls lr) "[Hs Hsh] Hroot _ Hl Hr".
      iDestruct (access_placed with "Hr") as %Hpr.
      iApply (add_state_spec with "Hi Hs Hsh Hl"); [done|].
      iIntros "Hs Hsh Hl". iFrame "Hroot". iSplit; [done|].
      iSplitL "Hl"; [by iExists _|]. iExists []. iFrame.
      rewrite /words /= array_nil. by iPureIntro. }
    iIntros (w) "Hl Hw". iDestruct (access_placed with "Hl") as %Hps. vlwp_let.
    vlwp_bind (add_under _).
    iApply (add_under_spec with "Hi Hs1 Hsh1"); [done|].
    iIntros "Hs1 Hsh1". vlwp_seq.
    iAssert (vlwp tid ⊤
      (if: w = #0 then add_under [ #blk] else join 1 0 [of_val w; #s])%E
      (λ _, stake n (DfracOwn (1/2)) ∗ aseen blk γ (1/2))%I)
      with "[Hw]" as "Hw".
    { iDestruct "Hw" as "[[-> [Hs2 Hsh2]]|(%h & -> & Hh)]".
      - vlwp_op. vlwp_if.
        iApply (add_under_spec with "Hi Hs2 Hsh2"); [done|].
        iIntros "Hs2 Hsh2". iFrame.
      - vlwp_bind (BinOp _ _ _). iApply vlwp_base; [done|]. wp_op. vlwp_if.
        iApply (join_spec with "Hh []").
        { iApply access_empty; [done|]. by eapply placed_at_array_0. }
        iIntros (rs) "_ [Hs2 Hsh2]". iFrame. }
    vlwp_bind (If _ _ _). iApply (vlwp_wand with "Hw").
    iIntros (v) "[Hs2 Hsh2]". vlwp_seq.
    iAssert (stake n (DfracOwn 1)) with "[Hs1 Hs2]" as "Hs".
    { rewrite -(Qp.div_2 1) stake_split Qp.div_2. iFrame. }
    iDestruct (aseen_join _ _ (1/2) (1/2) with "[$Hsh1 $Hsh2]") as "Hsh".
    rewrite Qp.div_2.
    (* The first thread takes the mutex, and so the data, and ends it. *)
    vlwp_bind (lock _).
    iApply (mutex_lock with "Hi Hs Hsh"); [done|]. iIntros "HR _ Hs Hsh".
    iDestruct (cell_ok_interp with "HR") as (z) "Hd". vlwp_seq.
    iApply vlwp_hist_inv; [done|]. iIntros "#Hinv".
    iApply (vlwp_tracked _ _ _ _ 1); [done|]. iIntros "Hm".
    iMod (mutex_cancel with "Hinv Hi Hs Hsh Hm") as (z') "(Hf & _ & $)";
      [done|lia|done|].
    iModIntro. vlwp_op.
    vlwp_bind (load_int _). iApply vlwp_base; [done|].
    wp_apply (read_integer with "Hd"); [done|]. iIntros "Hd". vlwp_let.
    vlwp_bind (delete _). iApply vlwp_base; [done|].
    iDestruct (access_u64_split with "Hf") as "(_ & Hf & _)".
    iDestruct (access_u64_split with "Hd") as "(_ & Hd & _)".
    wp_apply (delete_spec _ _ blk ((LitV <$> mem_int z' 8) ++ (LitV <$> mem_int z 8))
                with "[Hf Hd Hfr]"); [done| |].
    { rewrite cells_app length_fmap mem_int_length. iFrame. }
    iIntros "_". vlwp_seq. by iApply vlwp_value_into.
  Qed.
End client.

(** No thread of the program is ever stuck: the two adds never race on the
    cell, the last load, which is not atomic, races with no write, and the
    block is freed once, after its last use. *)
Theorem mutex_client_safe : safe mutex_client (λ _, True).
Proof.
  apply (soundness_invariants Empty_set). iIntros (Σ Hm Ha Hc Hl _ tid) "_ _".
  iApply vlwp_wand; [iApply mutex_client_spec|]. by iIntros (v) "_".
Qed.
