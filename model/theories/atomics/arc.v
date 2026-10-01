(** [Arc] of [std/arc.lus]: a value that several handles share, freed by
    the last one.

    A block of two cells: the count of the handles, and the value. The
    count is a cell of [shared.v] whose every value is [Open]: it is
    written by [fetch_add] and [fetch_sub] only, so it has a state.

    A handle holds a part of everything it takes to end the [Arc]: of the
    access to the value, of the right to free the block, of the stake of
    the invariant, and of the [Seen] of the count. A count of handles in
    ghost state says how many there are.

    - [clone] adds one at [.Relaxed]. It moves ghost state only: the count
      of handles goes up by one, and the handle is cut in two outside the
      invariant.
    - [drop] subtracts one at [.Release]. The parts of the handle go into
      the invariant, published by its write. The handle that reads 1 is
      the last: its step takes every part that the others left. They are
      pending, since the subtract does not acquire. After
      [fence(.Acquire)] they are the thread's: it holds the whole stake
      and the whole [Seen], cancels the invariant, and frees the block.

    Without the fence the thread has not seen what the other handles did
    to the count, and the free would race with them. *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode monpred.
From luminus.atomics Require Export shared.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete relacq.
From luminus Require Import builtin.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** Makes an [Arc] of one handle around a value. *)
Definition arc_new : val :=
  λ: ["v"],
    let: "a" := new [ #2] in
    "a" <- #1;;
    ("a" +ₗ #1) <- "v";;
    "a".

(** One more handle: an add at [.Relaxed]. *)
Definition arc_clone : val :=
  λ: ["a"], fetch_add Relaxed Relaxed ["a"; #1];; #☠.

(** The value, through a handle. *)
Definition arc_get : val :=
  λ: ["a"], !("a" +ₗ #1).

(** One handle less: a subtract at [.Release]. The last handle acquires,
    and frees the block. *)
Definition arc_drop : val :=
  λ: ["a"],
    if: fetch_sub Relaxed AcqRel ["a"; #1] = #1 then
      FenceAcq;;
      delete [ #2; "a"]
    else #☠.

(** The rule of the count: every value is [Open]. *)
Definition arc_rule (z : Z) : phase := Open.

Section arc.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (a : loc) (γ : cell_name) (γc : gname) (n : name) (v : Z).
  Implicit Types (q : Qp) (tid : thread_id) (Φ : val → vProp).

  (** ** What a handle holds, and what the invariant holds *)

  (** The part [q] of what it takes to end the [Arc]. *)
  Definition arc_part a γ n v q : vProp :=
    stake n (DfracOwn q) ∗ aseen a γ q ∗
    access int (a >> 1) (Init v) q ∗ block a 2 q.

  Definition arc_part_code a γ n v q : code :=
    PSep (PStake n (DfracOwn q))
      (PSep (PAtom (TShare a γ q))
        (PSep (PAtom (TAccess CInt (a >> 1) (Some v) q))
              (PAtom (TAlloc (CArray CInt 2) a q)))).

  Lemma arc_part_interp a γ n v q :
    interp mask (arc_part_code a γ n v q) ⊣⊢ arc_part a γ n v q.
  Proof. done. Qed.

  Lemma arc_part_split a γ n v q1 q2 :
    arc_part a γ n v (q1 + q2) ⊣⊢ arc_part a γ n v q1 ∗ arc_part a γ n v q2.
  Proof.
    rewrite /arc_part stake_split aseen_split (split_join_part int).
    rewrite (fractional (Φ:=block a 2)). iSplit.
    - iIntros "([$ $] & [$ $] & [$ $] & [$ $])".
    - iIntros "[($ & $ & $ & $) ($ & $ & $ & $)]".
  Qed.

  (** What the count guards. Where it is above zero: the count of handles
      in ghost state, with the sum [qo] of their parts, and the parts that
      the handles dropped so far left. The two sum to 1. Where it is zero
      there is no handle. *)
  Definition arc_res a γ γc n v (k : Z) : code :=
    match k with
    | Zpos p =>
      PExist (λ qo : Qp, PSep (PAtom (TCount γc (Some (qo, p))))
        (POr (PPure (qo = 1%Qp))
             (PExist (λ q' : Qp, PSep (PPure ((qo + q')%Qp = 1%Qp))
                                      (arc_part_code a γ n v q')))))
    | _ => PAtom (TCount γc None)
    end.

  Definition arc_inside a γ γc n v : code :=
    shared_inside a γ arc_rule (arc_res a γ γc n v).

  Lemma arc_res_below a γ γc n v k l : below (arc_res a γ γc n v k) l.
  Proof. by destruct k. Qed.

  (** [Arc(T)]: one handle. *)
  Definition arc a v : vProp :=
    ∃ n γ γc q, ⌜fam n = Shared⌝ ∗ invariant n (arc_inside a γ γc n v) ∗
      count_frag γc q ∗ arc_part a γ n v q.

  (** ** The steps of the proof *)

  (** [clone]: one handle more in the count. *)
  Lemma arc_step_clone a γ γc n v q (k : Z) :
    interp mask (arc_res a γ γc n v k) ∗ count_frag γc q ⊢ |==>
    interp mask (arc_res a γ γc n v (k + 1)%Z) ∗
    count_frag γc (q / 2) ∗ count_frag γc (q / 2).
  Proof.
    destruct k as [|p|p]; simpl.
    - iIntros "[Ha Hf]". iDestruct (count_none with "Ha Hf") as %[].
    - iIntros "[(%qo & Ha & Hrest) Hf]".
      iMod (count_clone with "Ha Hf") as "(Ha & $ & $)". iModIntro.
      iExists qo. rewrite (Pos.add_comm p 1). iFrame.
    - iIntros "[Ha Hf]". iDestruct (count_none with "Ha Hf") as %[].
  Qed.

  (** [drop]: one handle less, and its parts are left. The handle that
      finds the count at 1 takes every part. *)
  Lemma arc_step_drop a γ γc n v q (k : Z) :
    interp mask (arc_res a γ γc n v k) ∗ count_frag γc q ∗
      arc_part a γ n v q ⊢ |==>
    interp mask (arc_res a γ γc n v (k - 1)%Z) ∗
    (if decide (k = 1%Z) then arc_part a γ n v 1 else True).
  Proof.
    destruct k as [|p|p].
    - iIntros "(Ha & Hf & _)". iDestruct (count_none with "Ha Hf") as %[].
    - iIntros "((%qo & Ha & Hrest) & Hf & Hp)".
      iMod (count_drop with "Ha Hf") as (o) "[Ha %Ho]". iModIntro.
      destruct o as [[qf kf]|].
      + (* Other handles are left: the parts of this one stay. *)
        destruct Ho as [-> ->].
        replace (Z.pos (1 + kf) - 1)%Z with (Z.pos kf) by lia.
        rewrite decide_False; [|lia]. iSplitL; [|done].
        iExists qf. iFrame "Ha". iRight.
        iDestruct "Hrest" as "[%Hq|(%q' & %Hq & Hp')]".
        * iExists q. iSplit; [iPureIntro; by rewrite (comm_L Qp.add)|].
          by iApply arc_part_interp.
        * iExists (q + q')%Qp. iSplit.
          { iPureIntro. by rewrite assoc_L (comm_L Qp.add qf). }
          iApply arc_part_interp. iApply arc_part_split. iFrame "Hp".
          by iApply arc_part_interp.
      + (* This is the last handle: every part comes out. *)
        destruct Ho as [-> ->]. simpl. iFrame "Ha".
        iDestruct "Hrest" as "[->|(%q' & %Hq & Hp')]"; [done|].
        rewrite -Hq. iApply arc_part_split. iFrame "Hp".
        by iApply arc_part_interp.
    - iIntros "(Ha & Hf & _)". iDestruct (count_none with "Ha Hf") as %[].
  Qed.

  (** ** The four functions *)

  Lemma arc_new_spec v tid Φ :
    (∀ a, arc a v -∗ Φ #a) -∗ vlwp tid ⊤ (arc_new [ #v])%E Φ.
  Proof.
    iIntros "HΦ". rewrite /arc_new. vlwp_rec.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin (record [int; int]) with "[//]"); [done|].
    iIntros (a) "[Ha Hb]".
    rewrite (record_uninit_cut_mend [int; int] [0; 1]%nat); [|done].
    iDestruct "Ha" as "(_ & Hc & Hd & _)". rewrite shift_lblock_0. vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 1%Z #1 with "[$Hc]"); [done..|].
    iIntros "Hc". vlwp_seq.
    (* The count becomes an atomic cell, with one handle. *)
    iApply (vlwp_tracked _ _ _ _ 1); [done|]. iIntros "Hm".
    iMod count_new as (γc) "[Hca Hcf]".
    iMod (shared_create a arc_rule (λ n γ, arc_res a γ γc n v)
            (count_auth γc (Some (1%Qp, 1%positive)))
            (λ n _, stake n (DfracOwn 1)) 1%Z 0 1 with "Hc Hca Hm")
      as (n γ) "([%Hn _] & #Hi & Hs & Hsh & _ & $)".
    { intros. apply arc_res_below. }
    { lia. }
    { iIntros (n γ) "[Ha $] !>". iExists 1%Qp. iFrame "Ha". by iLeft. }
    iModIntro. vlwp_op.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ v #v with "[$Hd]"); [done..|].
    iIntros "Hd". vlwp_seq. iApply vlwp_value_into. iApply "HΦ".
    iExists n, γ, γc, 1%Qp. iFrame "Hi Hcf Hs Hsh Hd". iSplit; [done|].
    by rewrite /frame.
  Qed.

  Lemma arc_clone_spec a v tid Φ :
    arc a v -∗ (arc a v -∗ arc a v -∗ Φ #☠) -∗
    vlwp tid ⊤ (arc_clone [ #a])%E Φ.
  Proof.
    iIntros "(%n & %γ & %γc & %q & %Hn & #Hi & Hcf & Hs & Hsh & Hd & Hb) HΦ".
    rewrite /arc_clone. vlwp_rec.
    iMod (released_objective _ tid with "Hcf") as "Hcf".
    vlwp_bind (fetch_add Relaxed Relaxed _)%E.
    iApply (fetch_add_spec _ _ _ _ _ _ _ Relaxed Relaxed 1%Z tid
              (count_frag γc q)
              (λ _, count_frag γc (q / 2) ∗ count_frag γc (q / 2) ∗
                    stake n (DfracOwn q))%I
              with "Hi Hs Hsh Hcf"); [done..| |].
    { intros z. simpl. iIntros "(HR & Hf & $ & _)".
      iApply (arc_step_clone with "[$HR $Hf]"). }
    simpl. iIntros (z) "Hget Hsh". vlwp_seq. iApply vlwp_value_into.
    iDestruct (pending_objective with "Hget") as "(Hf1 & Hf2 & Hs)".
    iAssert (arc_part a γ n v (q / 2 + q / 2)) with "[Hs Hsh Hd Hb]" as "Hp".
    { rewrite Qp.div_2. iFrame. }
    iDestruct (arc_part_split with "Hp") as "[Hp1 Hp2]".
    iApply ("HΦ" with "[Hf1 Hp1] [Hf2 Hp2]").
    - iExists n, γ, γc, (q / 2)%Qp. by iFrame "Hi Hf1 Hp1".
    - iExists n, γ, γc, (q / 2)%Qp. by iFrame "Hi Hf2 Hp2".
  Qed.

  Lemma arc_get_spec a v tid Φ :
    arc a v -∗ (arc a v -∗ Φ #v) -∗ vlwp tid ⊤ (arc_get [ #a])%E Φ.
  Proof.
    iIntros "(%n & %γ & %γc & %q & %Hn & #Hi & Hcf & Hs & Hsh & Hd & Hb) HΦ".
    rewrite /arc_get. vlwp_rec. vlwp_op. iApply vlwp_base; [done|].
    wp_apply (read_one int with "Hd"); [done..|].
    iIntros (w) "[%Hw Hd]". simpl in Hw. simplify_eq. iApply "HΦ".
    iExists n, γ, γc, q. by iFrame "Hi Hcf Hs Hsh Hd Hb".
  Qed.

  Lemma arc_drop_spec a v tid Φ :
    arc a v -∗ Φ #☠ -∗ vlwp tid ⊤ (arc_drop [ #a])%E Φ.
  Proof.
    iIntros "(%n & %γ & %γc & %q & %Hn & #Hi & Hcf & Hs & Hsh & Hd & Hb) HΦ".
    rewrite /arc_drop. vlwp_rec.
    vlwp_bind (fetch_sub Relaxed AcqRel _)%E.
    iApply (fetch_sub_spec _ _ _ _ _ _ _ Relaxed AcqRel 1%Z tid
              (count_frag γc q ∗ access int (a >> 1) (Init v) q ∗
               block a 2 q)%I
              (λ z, if decide (z = 1%Z) then arc_part a γ n v 1 else True)%I
              with "Hi Hs Hsh [Hcf Hd Hb]"); [done..| | |].
    { intros z. simpl. iIntros "(HR & (Hf & Hd & Hb) & Hs & Hsh)".
      iApply (arc_step_drop with "[$HR $Hf $Hs $Hsh $Hd $Hb]"). }
    { simpl. iFrame. }
    simpl. iIntros (z) "Hget _". vlwp_op.
    destruct (decide (z = 1%Z)) as [->|Hz].
    - (* The last handle. What the others left is pending. *)
      rewrite bool_decide_true; [|done]. vlwp_if.
      vlwp_bind FenceAcq.
      iApply (fence_acquire with "Hget"). iIntros "(Hs & Hsh & Hd & Hb)".
      vlwp_seq.
      (* The whole stake and the whole [Seen] end the invariant. *)
      iApply vlwp_hist_inv; [done|]. iIntros "#Hinv".
      iApply (vlwp_tracked _ _ _ _ (S (level n))); [done|]. iIntros "Hm".
      iMod (shared_cancel with "Hinv Hi Hs Hsh Hm") as (z) "(Hc & _ & $)";
        [done|lia|done|].
      iModIntro. iApply vlwp_base; [done|].
      iDestruct (access_word_cell with "Hc") as "Hc".
      iDestruct (access_word_cell with "Hd") as "Hd".
      wp_apply (delete_spec _ _ a [ #z; #v] with "[Hc Hd Hb]"); [done| |].
      { rewrite cells_cons cells_singleton. iFrame. }
      by iIntros "_".
    - rewrite bool_decide_false; [|by intros [= ?]]. vlwp_if.
      by iApply vlwp_value_into.
  Qed.
End arc.

(** * A program *)

(** Two threads share a value through two handles. Each reads it and
    drops its handle. Whichever drops last frees the block. *)
Definition arc_client : expr :=
  let: "a" := arc_new [ #7] in
  arc_clone ["a"];;
  Fork (arc_get ["a"];; arc_drop ["a"]);;
  let: "x" := arc_get ["a"] in
  arc_drop ["a"];;
  "x".

Section client.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.

  Lemma arc_client_spec tid : ⊢ vlwp tid ⊤ arc_client (λ v, ⌜v = #7⌝).
  Proof.
    rewrite /arc_client.
    vlwp_bind (arc_new _). iApply arc_new_spec. iIntros (a) "Ha". vlwp_let.
    vlwp_bind (arc_clone _). iApply (arc_clone_spec with "Ha").
    iIntros "Ha1 Ha2". vlwp_seq.
    vlwp_bind (Fork _). iApply (vlwp_fork with "[Ha2]"); [done| |].
    { iIntros "!>" (tid' k) "_".
      vlwp_bind (arc_get _). iApply (arc_get_spec with "Ha2").
      iIntros "Ha2". vlwp_seq. by iApply (arc_drop_spec with "Ha2"). }
    iIntros "!>". vlwp_seq.
    vlwp_bind (arc_get _). iApply (arc_get_spec with "Ha1").
    iIntros "Ha1". vlwp_let.
    vlwp_bind (arc_drop _). iApply (arc_drop_spec with "Ha1").
    vlwp_seq. by iApply vlwp_value_into.
  Qed.
End client.

(** No thread of the program is ever stuck: no load of the value races
    with the free, the block is freed once, and the result is the value. *)
Theorem arc_client_safe : safe arc_client (λ v, v = #7).
Proof.
  apply (soundness_invariants Empty_set). iIntros (Σ Hm Ha Hc Hl _ tid) "_ _".
  iApply arc_client_spec.
Qed.
