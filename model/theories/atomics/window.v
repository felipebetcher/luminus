(** The two kinds of invariant under one [Mask], on a program.

    A thread keeps the access to a cell of its own in an invariant of the
    kind [.Local], and shares a counter in an invariant of the kind
    [.Atomic]. It opens the first, and while it is open it loads the
    counter and stores what it read in its cell: an atomic instruction and
    a store that is not atomic. The invariant of the counter is opened and
    closed around the one load, with the instructions of [cell.v] and the
    rules of [masks.v], and with nothing of [shared.v]. *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.atomics Require Export counter masks.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Import builtin wide.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

Local Abbreviation bump := luminus.atomics.counter.bump.

Definition window_client : expr :=
  let: "c" := new_at 8 [ #8] in
  store_word ["c"; #8; #0];;
  let: "d" := new_at 8 [ #8] in
  store_word ["d"; #8; #0];;
  Fork (bump ["c"]);;
  store_word ["d"; #8; LoadN 8 Relaxed "c"];;
  load_int ["d"; #8; #0].

Section window.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Implicit Types (tid : thread_id).

  Lemma window_client_spec tid :
    root_mask 0 -∗ vlwp tid ⊤ window_client (λ _, True).
  Proof.
    iIntros "Hroot". rewrite /window_client.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin u64 with "[//]"); [done|]. iIntros (c) "[Hc _]".
    vlwp_let.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer false 8 is_align_8 _ _ _ _ 0%Z with "Hc");
      [done|by apply in_width_u64|].
    iIntros "Hc". vlwp_seq.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin u64 with "[//]"); [done|]. iIntros (d) "[Hd _]".
    vlwp_let.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer false 8 is_align_8 _ _ _ _ 0%Z with "Hd");
      [done|by apply in_width_u64, u64_byte|].
    iIntros "Hd". vlwp_seq.
    (* The mask of the thread, at bound 2, from its mask at the top. The two
       invariants are made with it: the counter at level 0, the cell of
       the thread at level 1. *)
    iDestruct (root_mask_mask 0 2 with "Hroot") as "[Hl _]".
    iApply (masks_tracked _ _ _ 0 2 with "Hl"); [done|]. iIntros "Hm".
    iMod (cell_make c counter_rule 0%Z True%I with "[//] Hc")
      as (γ t V) "(Hcell & Hsh & _ & _ & _ & _)".
    iMod (create_atomic (counter_inside c γ) 0 0 2 2 with "[Hcell] Hm")
      as (n) "([%Hn %Hln] & #Hi & Hs & Hm)"; [done|lia| |].
    { iApply shared_inside_interp. iExists 0%Z, t, V. iFrame "Hcell".
      by rewrite view_at_pure. }
    iMod (make_permanent with "Hs") as "#Hs".
    iMod (create_local_masks (cell_of d) 0 1 2 2 with "[Hd] Hm")
      as (m) "([%Hm %Hlm] & #Hj & Ht & Hm)"; [done|lia| |].
    { iApply cell_of_interp. by iExists _. }
    iMod (make_permanent with "Ht") as "#Ht".
    iModIntro. iExists 2. iFrame "Hm". iIntros "Hl".
    iDestruct (aseen_cut _ _ (1/2) (1/2) with "[Hsh]") as "[Hsh1 Hsh2]".
    { by rewrite Qp.div_2. }
    vlwp_bind (Fork _). iApply (vlwp_fork with "[Hsh1]"); [done| |].
    { iIntros "!>" (tid' k) "_".
      iApply (counter.bump_spec with "Hi Hs Hsh1"); [done|].
      by iIntros (z) "_ _ _". }
    iIntros "!>". vlwp_seq.
    (* The invariant of the thread is opened. It stays open across the
       load of the counter and the store in the cell. *)
    iDestruct (open_local with "Hj Ht Hl") as "(Hc & Ho & _ & Hl)";
      [done|lia|].
    iDestruct (cell_of_interp with "Hc") as (z0) "Hd". rewrite Hlm.
    vlwp_bind (Wide _ _ _ _ _).
    iApply (vlwp_wand with "[Hl Hsh2]").
    { (* One step lends the mask of [Shared], at the bound of the mask of
         the thread. The invariant of the counter is opened below it, and
         closed before the step ends. *)
      iApply (masks_atomic _ _ _ 0 1
                (λ b' v, ⌜b' = 1⌝ ∗ ∃ z : Z, ⌜v = #z⌝ ∗ aseen c γ (1/2))%I
                with "Hl"); [done|done|].
      iIntros "Hm".
      iDestruct (open_atomic with "Hi Hs Hm") as "(Hc & Ho & _ & Hm)";
        [done|lia|lia|].
      iDestruct (shared_inside_interp with "Hc") as (z t1 V1) "[Hcell HR]".
      iDestruct (monPred_in_intro True%I with "[//]") as (V0) "[#HV0 _]".
      iModIntro.
      iApply (cell_load with "[$Hcell $Hsh2 $HV0]"); [done..|].
      iIntros "!>" (z' t' V' V'') "(Hcell & #HV'' & Hsh & _ & _ & _)".
      iDestruct (close_atomic _ (counter_inside c γ) with "[Hcell HR] Ho Hm")
        as "Hm"; [done| |].
      { iApply shared_inside_interp. iExists z, t1, V1. iFrame. }
      iModIntro. iExists 1. iFrame "Hm". iSplit; [done|]. iExists z'.
      iSplit; [done|]. iApply (view_at_elim with "HV'' Hsh"). }
    iIntros (v) "(%b' & Hl & -> & %z' & -> & _)".
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer_mod 8 is_align_8 with "Hd"); [done|].
    iIntros "Hd". vlwp_seq.
    iDestruct (close_local with "[Hd] Ho [Hl]") as "Hl"; [done| | |].
    { iApply cell_of_interp. by iExists _. }
    { by rewrite Hlm. }
    iDestruct (open_local with "Hj Ht Hl") as "(Hc & _ & _ & _)"; [done|lia|].
    iDestruct (cell_of_interp with "Hc") as (z1) "Hd".
    iApply vlwp_base; [done|].
    wp_apply (read_u64 with "Hd"); [done|]. by iIntros "_".
  Qed.
End window.

(** No thread of the program is ever stuck. *)
Theorem window_client_safe : safe window_client (λ _, True).
Proof.
  apply (soundness_invariants Empty_set).
  iIntros (Σ Hm Ha Hc Hl _ tid) "_ Hroot".
  iApply (vlwp_wand with "[Hroot]"); [by iApply window_client_spec|].
  by iIntros (v) "_".
Qed.
