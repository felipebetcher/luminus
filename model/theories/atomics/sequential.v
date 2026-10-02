(** An atomic cell whose every access is at [.Sequential].

    The machine keeps one view for all the threads. A write at [SeqCst]
    puts its stamp there, a load at [SeqCst] reads no write below what
    that view holds of the cell, and a write at [SeqCst] goes above it.
    So where every access to a cell is at [SeqCst], a load reads the last
    write, a store is the last write, and a compare-and-exchange and an
    update in place read the last write and put their own right after it.

    [seqcell l γ z], of [cell.v], is the reading of such a cell: its last
    write wrote [z]. It has no rule and no [Turn]: any thread stores, and
    the last write is the state. This file proves its instructions, and
    ends with the mutual exclusion of Dekker, which stands on a load that
    reads the last write. *)

From iris.algebra Require Import auth lib.frac_auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From gpfsl.algebra Require Import lattice_cmra.
From luminus.atomics Require Export shared.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete relacq.
From luminus Require Import builtin.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** A load, a store, a compare-and-exchange and an update in place at
    [SeqCst]. *)
Notation load_sc l := (Read SeqCst l%E) (only parsing).
Notation store_sc l e := (Write SeqCst l%E e%E) (only parsing).
Notation cas_sc l e d := (CAS l%E e%E d%E SeqCst SeqCst SeqCst) (only parsing).

(** * What the stamps say *)

Section stamps.
  Implicit Types (l : loc) (ζ : absHist) (t : time) (z : Z) (V 𝓢 : view).

  (** A write that is not below what the view of all the threads holds of
      the cell is the last write. *)
  Lemma seq_read_last l ζ t z V 𝓢 t' vV :
    seq_write ζ t z V →
    ζ = {[t := (#z, V)]} ∨ Some t ⊑ 𝓢 !!w l →
    ζ !! t' = Some vV → 𝓢 !!w l ⊑ Some t' → t' = t.
  Proof.
    intros [Hlt Hall] [->|HS] Ht' HS0.
    - by apply lookup_singleton_Some in Ht' as [<- _].
    - destruct vV as [v1 V1]. destruct (Hall _ _ _ Ht') as [Hle _].
      apply (anti_symm Pos.le); [done|]. change (Some t ⊑ Some t'). by etrans.
  Qed.

  (** A write right after a write of the cell, and above what the view of
      all the threads holds of the cell, is right after the last write. *)
  Lemma seq_update_last l ζ t z V 𝓢 t' vV :
    seq_write ζ t z V →
    ζ = {[t := (#z, V)]} ∨ Some t ⊑ 𝓢 !!w l →
    ζ !! t' = Some vV → 𝓢 !!w l ⊏ Some (t' + 1)%positive → t' = t.
  Proof.
    intros [Hlt Hall] [->|HS] Ht' HS0.
    - by apply lookup_singleton_Some in Ht' as [<- _].
    - destruct vV as [v1 V1]. destruct (Hall _ _ _ Ht') as [Hle _].
      assert (Some t ⊏ Some (t' + 1)%positive) as [_ Hlt'].
      { by eapply strict_trans_r. }
      apply Pos.lt_nle in Hlt'. lia.
  Qed.

  (** A write above what the view of all the threads holds of the cell, by
      a thread that has seen some write of it, is after the last write. *)
  Lemma seq_write_after l ζ ζq t z V 𝓢 t' :
    ζq ≠ ∅ → ζq ⊆ ζ → fresh_max_time ζq t' →
    ζ = {[t := (#z, V)]} ∨ Some t ⊑ 𝓢 !!w l →
    𝓢 !!w l ⊏ Some t' → (t < t')%positive.
  Proof.
    intros Hne Hsub Hfresh [->|HS] HS0.
    - apply Hfresh. apply map_choose in Hne as (t1 & x & H1).
      pose proof (lookup_weaken _ _ _ _ H1 Hsub) as H2.
      apply lookup_singleton_Some in H2 as [<- _]. by eexists.
    - assert (Some t ⊏ Some t') as [_ Hlt'] by by eapply strict_trans_r.
      by apply Pos.lt_nle in Hlt'.
  Qed.

  (** A write after the last write is the last write. *)
  Lemma seq_write_insert ζ t z V t' z' V' :
    seq_write ζ t z V → (t < t')%positive →
    seq_write (<[t' := (#z', V')]> ζ) t' z' V'.
  Proof.
    intros [Hlt Hall] Hlt'. split; [by rewrite lookup_insert_eq|].
    intros t1 v1 V1 [[<- [= <- <-]]|[Hne H1]]%lookup_insert_Some.
    - split; [done|]. by exists z'.
    - destruct (Hall _ _ _ H1) as (Hle & z1 & ->). split; [lia|]. by exists z1.
  Qed.

  Lemma seq_write_ints ζ t z V :
    seq_write ζ t z V →
    ∀ t' v', fst <$> ζ !! t' = Some v' → ∃ z' : Z, v' = #z'.
  Proof.
    intros [_ Hall] t' v' Hv'.
    destruct (ζ !! t') as [[v0 V0]|] eqn:Ht'; simplify_eq/=.
    destruct (Hall _ _ _ Ht') as (_ & z' & ->). by exists z'.
  Qed.
End stamps.

(** * The cell *)

Section seqcell.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Local Typeclasses Transparent seqcell aseen.
  (* The views of the parts of a [Seen] are ghost state of [cell.v]. *)
  Local Existing Instance cell_seenG.
  Implicit Types (l : loc) (γ : cell_name) (z e d : Z).
  Implicit Types (t : time) (V : view) (q : Qp) (ζ : absHist).
  Implicit Types (tid : thread_id) (E : coPset).

  (** The part of the [Seen] that an instruction took, after it. *)
  Local Lemma seq_seen_step l γ q Vs Vq V'' ζ :
    Vq ⊑ V'' →
    ⎡own (cell_seen γ) (●F (to_latT Vs))⎤ -∗
    ⎡own (cell_seen γ) (◯F{q} (to_latT Vq))⎤ -∗
    @{V''} l sn⊒{cell_hist γ} ζ ==∗
    ⎡own (cell_seen γ) (●F (to_latT (Vs ⊔ V'')))⎤ ∗ @{V''} aseen l γ q.
  Proof.
    iIntros (HVq) "Ha Hs Hsn".
    iMod (own_update_2 with "Ha Hs") as "[$ Hs]".
    { apply (frac_auth_update _ _ _ (to_latT (Vs ⊔ V'')) (to_latT (Vq ⊔ V''))).
      apply latT_local_update. }
    iModIntro. rewrite /aseen. rewrite view_at_exist. iExists (Vq ⊔ V'').
    rewrite view_at_exist. iExists ζ. rewrite !view_at_sep view_at_embed.
    iFrame "Hs Hsn". iPureIntro. solve_lat.
  Qed.

  (** What the cell knows of the view of all the threads, as a thread takes
      it to an instruction. *)
  Local Lemma seq_known l ζ t z V :
    (⌜ζ = {[t := (#z, V)]}⌝ ∨
     ∃ 𝓢 : view, ⎡sc_view 𝓢⎤ ∗ ⌜Some t ⊑ 𝓢 !!w l⌝) ⊢@{vPropI Σ} |==>
    ∃ 𝓢 : view, ⎡sc_view 𝓢⎤ ∗ ⌜ζ = {[t := (#z, V)]} ∨ Some t ⊑ 𝓢 !!w l⌝.
  Proof.
    iIntros "[%Hone|(%𝓢 & HS & %HS)]".
    - iMod sc_view_bot as "HS". iModIntro. iExists ∅. iFrame "HS". by iLeft.
    - iModIntro. iExists 𝓢. iFrame "HS". by iRight.
  Qed.

  (** ** A cell is made, and unmade *)

  (** The whole access to a cell of an integer makes it a cell whose every
      access is at [SeqCst]. The one who makes it holds the whole [Seen]. *)
  Lemma seqcell_make l z :
    access int l (Init z) 1 ==∗ ∃ γ, seqcell l γ z ∗ aseen l γ 1.
  Proof.
    rewrite access_int_split. iIntros "(Hl & Hb & Hf)".
    iMod (AtomicPtsTo_CON_from_na_rel _ _ True%I with "[//] Hl")
      as (γa t V) "(#HV & _ & #Hsn & Hat)".
    iDestruct (view_at_intro with "Hat") as (Vb) "[#HVb Hat]".
    iMod (own_alloc (●F (to_latT Vb) ⋅ ◯F (to_latT Vb))) as (γs) "[Ha Hs]";
      [by apply frac_auth_valid|].
    iModIntro. iExists (CellName γa γs γs). iSplitR "Hs".
    - iExists _, Vb, Vb, t, V. iFrame "Hat Ha Hb Hf".
      iSplit; [|by iSplit; [iLeft|]].
      iPureIntro. split; [by rewrite lookup_singleton_eq|].
      intros t' v' V' [<- [= <- <-]]%lookup_singleton_Some.
      split; [done|]. by exists z.
    - iExists Vb, _. by iFrame "#∗".
  Qed.

  (** The cell and the whole [Seen] give the access back, with the value of
      the cell in it. *)
  Lemma seqcell_unmake l γ z E :
    ↑histN ⊆ E →
    ⎡hist_inv⎤ -∗ seqcell l γ z -∗ aseen l γ 1 ={E}=∗
    access int l (Init z) 1.
  Proof.
    iIntros (?) "#Hinv (%ζ & %Vb & %Vs & %t & %V & Hat & %Hl & _ & %HVb & Ha & Hb & Hf)
      (%V1 & %ζ1 & #HV1 & Hs & _)".
    iDestruct (own_valid_2 with "Ha Hs") as %Hv%frac_auth_agree.
    apply (inj to_latT) in Hv.
    iAssert (⊒Vb)%I as "#HVb".
    { iApply (monPred_in_mono with "HV1"). simpl. by rewrite HVb Hv. }
    iDestruct (view_at_elim with "HVb Hat") as "Hat".
    iMod (AtomicPtsTo_to_na with "Hinv Hat") as (t0 v) "[Hl %Ht0]"; [done|].
    destruct Ht0 as [Hv0 Hmax]. destruct Hl as [Ht Hall].
    destruct (ζ !! t0) as [[v0 V0]|] eqn:Hζ0; simplify_eq/=.
    destruct (Hall _ _ _ Hζ0) as [Hle _].
    assert (t0 = t) as ->.
    { apply (anti_symm Pos.le); [done|]. apply Hmax. by eexists. }
    simplify_eq. iModIntro. rewrite access_int_split. iFrame.
  Qed.

  (** ** The instructions *)

  (** [load] at [.Sequential] gives the value of the cell. *)
  Lemma seqcell_load l γ z q tid V0 E :
    ↑histN ⊆ E →
    {{{ seqcell l γ z ∗ aseen l γ q ∗ ⊒V0 }}}
      Read SeqCst #l @ tid; E
    {{{ V'', RET #z;
        seqcell l γ z ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ }}}.
  Proof.
    iIntros (? Φ) "((%ζ & %Vb & %Vs & %t & %V & Hat & %Hl & Hsc & %HVb & Ha & Hb & Hf) &
      (%Vq & %ζq & #HVq & Hs & #Hsn) & #HV0) Post".
    iMod (seq_known with "Hsc") as (𝓢0) "[#HS %Hlast]".
    iAssert (⊒(V0 ⊔ Vq))%I as "#HV"; [by iApply monPred_in_view_op; iFrame "#"|].
    iApply wp_fupd.
    iApply (AtomicSeen_read_sc 𝓢0 with "[$Hsn $Hat $HV $HS]"); [done|].
    iIntros "!>" (t' v' V' V'' ζ'') "(%F & #HV'' & _ & #Hsn'' & Hat)".
    destruct F as ([Hζq Hζ''] & Ht' & _ & _ & [HV0' HVq']%view_join_le & HS0).
    assert (ζ !! t' = Some (v', V')) as Hζt' by by eapply lookup_weaken.
    assert (t' = t) as -> by by eapply seq_read_last.
    pose proof Hl as [Hlt Hall]. rewrite Hlt in Hζt'. simplify_eq.
    iMod (seq_seen_step _ _ _ _ _ V'' with "Ha Hs Hsn''") as "[Ha Hs]"; [done|].
    iModIntro. iApply ("Post" $! V''). iFrame "HV'' Hs". iSplitL; [|done].
    iExists ζ, _, _, t, _. iFrame "Hat Ha Hb Hf". iSplit; [done|].
    iSplit; [|iPureIntro; by apply cell.view_join_mono].
    destruct Hlast as [->|HS]; [by iLeft|]. iRight. iExists 𝓢0. by iFrame "HS".
  Qed.

  (** [store] at [.Sequential], by any thread: the cell holds the value
      stored. *)
  Lemma seqcell_store l γ z q (z' : Z) tid V0 E :
    ↑histN ⊆ E →
    {{{ seqcell l γ z ∗ aseen l γ q ∗ ⊒V0 }}}
      Write SeqCst #l #z' @ tid; E
    {{{ V'', RET #☠;
        seqcell l γ z' ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ }}}.
  Proof.
    iIntros (? Φ) "((%ζ & %Vb & %Vs & %t & %V & Hat & %Hl & Hsc & %HVb & Ha & Hb & Hf) &
      (%Vq & %ζq & #HVq & Hs & #Hsn) & #HV0) Post".
    iMod (seq_known with "Hsc") as (𝓢0) "[#HS %Hlast]".
    iDestruct (AtomicSeen_non_empty with "Hsn") as %Hne.
    iDestruct (AtomicPtsTo_AtomicSeen_latest_1 with "Hat Hsn") as %Hsub.
    iAssert (⊒(V0 ⊔ Vq))%I as "#HV"; [by iApply monPred_in_view_op; iFrame "#"|].
    iApply wp_fupd.
    iApply (AtomicSeen_concurrent_write_sc 𝓢0 _ _ _ _ _ _ _ #z'
              with "[$Hsn $Hat $HV $HS]"); [done|].
    iIntros "!>" (t' V' V'' 𝓢') "(%F & #HV'' & #HS' & #Hsn'' & Hat)".
    destruct F as (Hfresh & Hnone & [HV0' HVq']%view_join_le & _ & _ & _ & HS0 & HS').
    assert (t < t')%positive as Hlt' by by eapply seq_write_after.
    iMod (seq_seen_step _ _ _ _ _ V'' with "Ha Hs Hsn''") as "[Ha Hs]"; [done|].
    iModIntro. iApply ("Post" $! V''). iFrame "HV'' Hs". iSplitL; [|done].
    iExists (<[t' := (#z', V')]> ζ), _, _, t', V'. iFrame "Hat Ha Hb Hf".
    iSplit; [iPureIntro; by eapply seq_write_insert|].
    iSplit; [|iPureIntro; by apply cell.view_join_mono].
    iRight. iExists 𝓢'. by iFrame "HS'".
  Qed.

  (** [compare_exchange] at [.Sequential] gives the value of the cell, and
      the cell holds the new value where that is the value expected. *)
  Lemma seqcell_cas l γ z q e d tid V0 E :
    ↑histN ⊆ E →
    {{{ seqcell l γ z ∗ aseen l γ q ∗ ⊒V0 }}}
      CAS #l #e #d SeqCst SeqCst SeqCst @ tid; E
    {{{ V'', RET #z;
        seqcell l γ (if decide (z = e) then d else z) ∗ ⊒V'' ∗
        @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ }}}.
  Proof.
    iIntros (? Φ) "((%ζ & %Vb & %Vs & %t & %V & Hat & %Hl & Hsc & %HVb & Ha & Hb & Hf) &
      (%Vq & %ζq & #HVq & Hs & #Hsn) & #HV0) Post".
    iMod (seq_known with "Hsc") as (𝓢0) "[#HS %Hlast]".
    iAssert (⊒(V0 ⊔ Vq))%I as "#HV"; [by iApply monPred_in_view_op; iFrame "#"|].
    iApply wp_fupd.
    iApply (AtomicSeen_CON_CAS_int_sc 𝓢0 _ _ _ _ e #d
              with "[$Hsn $Hat $HV $HS]"); [done| |].
    { intros t1 v1 _ Hv1.
      destruct (seq_write_ints _ _ _ _ Hl _ _ Hv1) as [z1 ->].
      exists z1. split; [done|]. constructor. }
    iIntros "!>" (b t' v' Vr V'' ζ'' ζn) "(%F & #HV'' & #Hsn'' & Hat & CASE)".
    destruct F as ([Hζq Hζ''] & Ht' & _ & [HV0' HVq']%view_join_le).
    iMod (seq_seen_step _ _ _ _ _ V'' with "Ha Hs Hsn''") as "[Ha Hs]"; [done|].
    pose proof Hl as [Hlt Hall].
    iDestruct "CASE" as "[%F|[[-> ->] (%Vw & %𝓢' & %F & _ & #HS')]]".
    - (* It failed: it read the last write, of another value. *)
      destruct F as (-> & Hneq & -> & _ & HS0).
      assert (ζ !! t' = Some (#v', Vr)) as Hζt' by by eapply lookup_weaken.
      assert (t' = t) as -> by by eapply seq_read_last.
      rewrite Hlt in Hζt'. simplify_eq.
      assert (z ≠ e) as Hne. { intros ->. by inversion Hneq. }
      iModIntro. iApply ("Post" $! V''). iFrame "HV'' Hs". iSplitL; [|done].
      rewrite decide_False; [|done].
      iExists ζ, _, _, t, _. iFrame "Hat Ha Hb Hf". iSplit; [done|].
      iSplit; [|iPureIntro; by apply cell.view_join_mono].
      destruct Hlast as [->|HS]; [by iLeft|]. iRight. iExists 𝓢0. by iFrame "HS".
    - (* It read the last write, of the value expected, and put its own
         right after it. *)
      destruct F as (Hfresh & -> & Htn & _ & _ & _ & _ & _ & HS0 & HS').
      assert (ζ !! t' = Some (#e, Vr)) as Hζt'.
      { eapply lookup_weaken in Ht'; [|exact Hζ''].
        rewrite lookup_insert_ne in Ht'; [done|lia]. }
      assert (t' = t) as -> by by eapply seq_update_last.
      rewrite Hlt in Hζt'. simplify_eq.
      iModIntro. iApply ("Post" $! V''). iFrame "HV'' Hs". iSplitL; [|done].
      rewrite decide_True; [|done].
      iExists _, _, _, (t + 1)%positive, Vw. iFrame "Hat Ha Hb Hf".
      iSplit; [iPureIntro; eapply seq_write_insert; [done|lia]|].
      iSplit; [|iPureIntro; by apply cell.view_join_mono].
      iRight. iExists 𝓢'. by iFrame "HS'".
  Qed.

  (** [fetch_add] and [fetch_sub] at [.Sequential] give the value of the
      cell, and the cell holds the sum or the difference. *)
  Lemma seqcell_rmw l γ z q op (k : Z) tid V0 E :
    ↑histN ⊆ E →
    (∀ x, is_Some (rmw_eval op x k)) →
    {{{ seqcell l γ z ∗ aseen l γ q ∗ ⊒V0 }}}
      Rmw op #l #k SeqCst SeqCst @ tid; E
    {{{ (zn : Z) V'', RET #z;
        ⌜rmw_eval op z k = Some zn⌝ ∗
        seqcell l γ zn ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ }}}.
  Proof.
    iIntros (? Hop Φ) "((%ζ & %Vb & %Vs & %t & %V & Hat & %Hl & Hsc & %HVb & Ha & Hb & Hf) &
      (%Vq & %ζq & #HVq & Hs & #Hsn) & #HV0) Post".
    iMod (seq_known with "Hsc") as (𝓢0) "[#HS %Hlast]".
    iAssert (⊒(V0 ⊔ Vq))%I as "#HV"; [by iApply monPred_in_view_op; iFrame "#"|].
    iApply wp_fupd.
    iApply (AtomicSeen_CON_RMW_sc 𝓢0 _ _ _ _ op k
              with "[$Hsn $Hat $HV $HS]"); [done|done| |].
    { intros t1 v1 _ Hv1. exact (seq_write_ints _ _ _ _ Hl _ _ Hv1). }
    iIntros "!>" (t' zo zn Vr Vw V'' ζ'' ζn 𝓢')
      "(%F & #HV'' & #Hsn'' & Hat & _ & #HS')".
    destruct F as ([Hζq Hζ''] & Ht' & _ & [HV0' HVq']%view_join_le & Hzn &
      Hfresh & -> & Htn & _ & _ & _ & _ & _ & HS0 & HS').
    iMod (seq_seen_step _ _ _ _ _ V'' with "Ha Hs Hsn''") as "[Ha Hs]"; [done|].
    pose proof Hl as [Hlt Hall].
    assert (ζ !! t' = Some (#zo, Vr)) as Hζt'.
    { eapply lookup_weaken in Ht'; [|exact Hζ''].
      rewrite lookup_insert_ne in Ht'; [done|lia]. }
    assert (t' = t) as -> by by eapply seq_update_last.
    rewrite Hlt in Hζt'. simplify_eq.
    iModIntro. iApply ("Post" $! zn V''). iFrame "HV'' Hs".
    iSplit; [done|]. iSplitL; [|done].
    iExists _, _, _, (t + 1)%positive, Vw. iFrame "Hat Ha Hb Hf".
    iSplit; [iPureIntro; eapply seq_write_insert; [done|lia]|].
    iSplit; [|iPureIntro; by apply cell.view_join_mono].
    iRight. iExists 𝓢'. by iFrame "HS'".
  Qed.
End seqcell.

(** * The mutual exclusion of Dekker *)

(** Two threads and two cells, [x] and [y], that hold 0. The first thread
    stores 1 in [x] and loads [y]; the second stores 1 in [y] and loads
    [x]. A thread that loads 0 enters: it stores in a third cell, [c], with
    a store that is not atomic. Two such stores that race are a stuck step
    of the machine, so the program is safe only if at most one thread
    enters. That holds because every access to [x] and to [y] is at
    [SeqCst]: a load that gives 0 has read the last write, so the other
    thread has not stored yet, and its own load, which comes after its
    store, will give 1. *)
Definition dekker : expr :=
  let: "x" := new [ #1] in
  let: "y" := new [ #1] in
  let: "c" := new [ #1] in
  "x" <- #0;;
  "y" <- #0;;
  "c" <- #0;;
  Fork (store_sc "x" #1;; if: load_sc "y" = #0 then "c" <- #1 else #☠);;
  store_sc "y" #1;; if: load_sc "x" = #0 then "c" <- #2 else #☠.

Section dekker.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (x y c m o : loc) (γ : cell_name) (n : name) (V : view).
  Implicit Types (a b : gname) (z : Z) (tid : thread_id).

  (** What the invariant holds of the cell of a thread. Each thread has two
      tokens, [a] and [b], each held once. While the cell holds 0 the
      invariant keeps [a] and the thread holds [b]. The store of the thread
      trades them. So the thread that holds [a] has stored, and a cell that
      holds 0 says that its thread has not. *)
  Definition side_code m γ a b z : code :=
    PSep (PAtom (TSeqCell m γ z))
      (POr (PSep (PPure (z = 0)%Z) (POnce a)) (PSep (PPure (z = 1)%Z) (POnce b))).

  (** The access to [c], or the token [a] of the thread that took it. *)
  Definition enter_code c V a a' : code :=
    POr (PMod (At V) (PAtom (TAccess CInt c (Some 0%Z) 1)))
      (POr (POnce a) (POnce a')).

  Definition dekker_inside x y c γx γy a1 b1 a2 b2 V : code :=
    PExist (λ zx : Z, PExist (λ zy : Z,
      PSep (side_code x γx a1 b1 zx)
        (PSep (side_code y γy a2 b2 zy) (enter_code c V a1 a2)))).

  Definition side_part m γ a b z : vProp :=
    seqcell m γ z ∗ ((⌜z = 0%Z⌝ ∗ once a) ∨ (⌜z = 1%Z⌝ ∗ once b)).
  Definition enter_part c V a a' : vProp :=
    @{V} access int c (Init 0%Z) 1 ∨ once a ∨ once a'.

  Lemma dekker_inside_interp x y c γx γy a1 b1 a2 b2 V :
    interp mask (dekker_inside x y c γx γy a1 b1 a2 b2 V) ⊣⊢
    ∃ zx zy, side_part x γx a1 b1 zx ∗ side_part y γy a2 b2 zy ∗
      enter_part c V a1 a2.
  Proof. done. Qed.

  (** The same content, read from the second thread. *)
  Lemma dekker_inside_swap x y c γx γy a1 b1 a2 b2 V :
    interp mask (dekker_inside x y c γx γy a1 b1 a2 b2 V) ⊣⊢
    ∃ zy zx, side_part y γy a2 b2 zy ∗ side_part x γx a1 b1 zx ∗
      enter_part c V a2 a1.
  Proof.
    rewrite dekker_inside_interp. iSplit.
    - iIntros "(%zx & %zy & Hx & Hy & [Hc|[Ha|Ha]])"; iExists zy, zx;
        iFrame "Hx Hy"; [by iLeft|by iRight; iRight|by iRight; iLeft].
    - iIntros "(%zy & %zx & Hy & Hx & [Hc|[Ha|Ha]])"; iExists zx, zy;
        iFrame "Hx Hy"; [by iLeft|by iRight; iRight|by iRight; iLeft].
  Qed.

  Global Instance dekker_inside_objective x y c γx γy a1 b1 a2 b2 V :
    Objective (interp mask (dekker_inside x y c γx γy a1 b1 a2 b2 V)).
  Proof. apply objective_sound. by intros zx zy. Qed.

  Lemma dekker_inside_below x y c γx γy a1 b1 a2 b2 V lv :
    below (dekker_inside x y c γx γy a1 b1 a2 b2 V) lv.
  Proof. by intros zx zy. Qed.

  (** One thread: [m] is its cell and [o] the cell of the other. It holds
      its token [b], so it has not stored. Where its load gives 0, the
      invariant keeps the token [a] of the other thread, which then has
      not entered, and this thread has not either, since it holds its own
      [a]: the access to [c] is in the invariant, and the thread takes it. *)
  Lemma dekker_side_spec n (C : code) m o c V γm γo am bm ao bo q qo (w : Z)
      tid `{!Objective (interp mask C)} :
    fam n = Shared →
    (interp mask C ⊣⊢
      ∃ zm zo, side_part m γm am bm zm ∗ side_part o γo ao bo zo ∗
        enter_part c V am ao) →
    invariant n C -∗ stake n DfracDiscarded -∗
    aseen m γm q -∗ aseen o γo qo -∗ once bm -∗ ⊒V -∗
    vlwp tid ⊤
      (store_sc #m #1;; if: load_sc #o = #0 then #c <- #w else #☠)%E
      (λ _, True).
  Proof.
    iIntros (Hn Hiso) "#Hi #Hs Hshm Hsho Hb #HV".
    (* The store. The invariant keeps [bm] and gives [am]. *)
    vlwp_bind (Write _ _ _).
    pose proof (write_atomic SeqCst m 1 ltac:(done)).
    iApply (vlwp_atomic _ _ _ _ (S (level n))); [done|done|]. iIntros "Hm".
    iDestruct (open_shared with "Hi Hs Hm") as "(Hc & Ho & _ & Hm)";
      [done|lia|].
    iDestruct (Hiso with "Hc") as (zm zo) "([Hcell Hst] & Hother & Hen)".
    iModIntro.
    iApply (seqcell_store with "[$Hcell $Hshm $HV]"); [done|].
    iIntros "!>" (V1) "(Hcell & #HV1 & Hshm & _)".
    iDestruct "Hst" as "[[_ Ha]|[_ Hb']]";
      [|by iDestruct (once_exclusive with "Hb Hb'") as %[]].
    iDestruct (close_shared _ C with "[Hcell Hb Hother Hen] Ho Hm") as "Hm";
      [done| |].
    { iApply Hiso. iExists 1%Z, zo. iFrame "Hcell Hother Hen". iRight.
      by iFrame "Hb". }
    iModIntro. iFrame "Hm". vlwp_seq.
    (* The load. It gives the value of the cell of the other thread. *)
    vlwp_bind (Read _ _).
    pose proof (read_atomic SeqCst o ltac:(done)).
    iApply (vlwp_atomic _ _ _ _ (S (level n))); [done|done|]. iIntros "Hm".
    iDestruct (open_shared with "Hi Hs Hm") as "(Hc & Ho & _ & Hm)";
      [done|lia|].
    iDestruct (Hiso with "Hc") as (zm' zo') "(Hmine & [Hcell Hst] & Hen)".
    iModIntro.
    iApply (seqcell_load with "[$Hcell $Hsho $HV]"); [done|].
    iIntros "!>" (V2) "(Hcell & #HV2 & Hsho & _)".
    destruct (decide (zo' = 0%Z)) as [->|Hne].
    - (* The other thread has not stored, so it has not entered. *)
      iDestruct "Hst" as "[[_ Hao]|[% _]]"; [|done].
      iDestruct "Hen" as "[Hc|[Ha'|Hao']]";
        [|by iDestruct (once_exclusive with "Ha Ha'") as %[]
         |by iDestruct (once_exclusive with "Hao Hao'") as %[]].
      iDestruct (close_shared _ C with "[Hcell Ha Hao Hmine] Ho Hm") as "Hm";
        [done| |].
      { iApply Hiso. iExists zm', 0%Z. iFrame "Hmine Hcell".
        iSplitL "Hao"; [iLeft; by iFrame "Hao"|]. iRight. by iLeft. }
      iModIntro. iFrame "Hm". vlwp_op. vlwp_if.
      iDestruct (view_at_elim with "HV Hc") as "Hc".
      iApply vlwp_base; [done|].
      wp_apply (store_one int _ _ _ _ w #w with "[$Hc]"); [done..|].
      by iIntros "_".
    - (* The other thread has stored: this one does not enter. *)
      iDestruct (close_shared _ C with "[Hcell Hst Hen Hmine] Ho Hm") as "Hm";
        [done| |].
      { iApply Hiso. iExists zm', zo'. iFrame. }
      iModIntro. iFrame "Hm". vlwp_op.
      rewrite bool_decide_false; [|done]. vlwp_if. by iApply vlwp_value_into.
  Qed.

  Lemma dekker_spec tid : ⊢ vlwp tid ⊤ dekker (λ _, True).
  Proof.
    rewrite /dekker.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (x) "[Hx _]".
    vlwp_let.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (y) "[Hy _]".
    vlwp_let.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (c) "[Hc _]".
    vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 0%Z #0 with "[$Hx]"); [done..|].
    iIntros "Hx". vlwp_seq.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 0%Z #0 with "[$Hy]"); [done..|].
    iIntros "Hy". vlwp_seq.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 0%Z #0 with "[$Hc]"); [done..|].
    iIntros "Hc". vlwp_seq.
    (* The two cells, the four tokens and the invariant are made before the
       next step. *)
    iApply (vlwp_tracked _ _ _ _ 1); [done|]. iIntros "Hm".
    iMod (seqcell_make with "Hx") as (γx) "[Hcx Hshx]".
    iMod (seqcell_make with "Hy") as (γy) "[Hcy Hshy]".
    iMod once_new as (a1) "Ha1". iMod once_new as (b1) "Hb1".
    iMod once_new as (a2) "Ha2". iMod once_new as (b2) "Hb2".
    iDestruct (view_at_intro with "Hc") as (V) "[#HV Hc]".
    iMod (create_shared (dekker_inside x y c γx γy a1 b1 a2 b2 V) 0 1
            with "[Hcx Hcy Ha1 Ha2 Hc] Hm") as (n) "([%Hn _] & #Hi & Hs & $)";
      [apply dekker_inside_below|lia| |].
    { iApply dekker_inside_interp. iExists 0%Z, 0%Z. iFrame "Hcx Hcy".
      iSplitL "Ha1"; [iLeft; by iFrame "Ha1"|].
      iSplitL "Ha2"; [iLeft; by iFrame "Ha2"|]. by iLeft. }
    iMod (make_permanent with "Hs") as "#Hs".
    iDestruct (aseen_cut _ _ (1/2) (1/2) with "[Hshx]") as "[Hshx1 Hshx2]".
    { by rewrite Qp.div_2. }
    iDestruct (aseen_cut _ _ (1/2) (1/2) with "[Hshy]") as "[Hshy1 Hshy2]".
    { by rewrite Qp.div_2. }
    iModIntro.
    vlwp_bind (Fork _).
    iApply (vlwp_fork with "[Hshx1 Hshy1 Hb1]"); [done| |].
    { iIntros "!>" (tid' k) "_".
      iApply (dekker_side_spec n _ x y c V γx γy a1 b1 a2 b2 _ _ 1
                with "Hi Hs Hshx1 Hshy1 Hb1 HV"); [done|].
      apply dekker_inside_interp. }
    iIntros "!>". vlwp_seq.
    iApply (dekker_side_spec n _ y x c V γy γx a2 b2 a1 b1 _ _ 2
              with "Hi Hs Hshy2 Hshx2 Hb2 HV"); [done|].
    apply dekker_inside_swap.
  Qed.
End dekker.

(** No thread of the program is ever stuck: the two stores in [c], which
    are not atomic, never race. At most one thread enters. *)
Theorem dekker_safe : safe dekker (λ _, True).
Proof.
  apply (soundness_invariants Empty_set). iIntros (Σ Hm Ha Hc Hl _ tid) "_ _".
  iApply vlwp_wand; [iApply dekker_spec|]. by iIntros (v) "_".
Qed.
