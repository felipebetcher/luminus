(** An atomic cell whose every access is at [.Sequential].

    The machine keeps one view for all the threads. A write at [SeqCst]
    puts its stamp there, a load at [SeqCst] reads no write below what
    that view holds of the cell, and a write at [SeqCst] goes above it.
    So where every access to a cell is at [SeqCst], a load reads the last
    write, a store is the last write, and a compare-and-exchange and an
    update in place read the last write and put their own right after it.
    The view of all the threads holds the stamps of the first of the eight
    cells of the machine, and the stamp of a write of the atomic cell is
    its stamp there.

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
From luminus Require Import builtin wide.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** A load, a store, a compare-and-exchange and an update in place at
    [SeqCst], each of the eight bytes of a [u64]. *)
Notation load_sc l := (LoadN 8 SeqCst l%E) (only parsing).
Notation store_sc l e := (StoreN 8 SeqCst l%E e%E) (only parsing).
Notation cas_sc l e d := (CasN 8 l%E e%E d%E SeqCst SeqCst SeqCst) (only parsing).

(** * What the stamps say *)

Section stamps.
  Implicit Types (l : loc) (H : whist) (t : time) (z : Z) (V 𝓢 : view).

  (** A write that is not below what the view of all the threads holds of
      the cell is the last write. *)
  Lemma seq_read_last l H t z V 𝓢 t' x :
    seq_write H t z V →
    H = {[t := (z, V)]} ∨ Some t ⊑ 𝓢 !!w l →
    H !! t' = Some x → 𝓢 !!w l ⊑ Some t' → t' = t.
  Proof.
    intros [Hlt Hall] [->|HS] Ht' HS0.
    - by apply lookup_singleton_Some in Ht' as [<- _].
    - have Hle := Hall _ _ Ht'.
      apply (anti_symm Pos.le); [done|]. change (Some t ⊑ Some t'). by etrans.
  Qed.

  (** A write right after a write of the cell, and above what the view of
      all the threads holds of the cell, is right after the last write. *)
  Lemma seq_update_last l H t z V 𝓢 t' x :
    seq_write H t z V →
    H = {[t := (z, V)]} ∨ Some t ⊑ 𝓢 !!w l →
    H !! t' = Some x → 𝓢 !!w l ⊏ Some (t' + 1)%positive → t' = t.
  Proof.
    intros [Hlt Hall] [->|HS] Ht' HS0.
    - by apply lookup_singleton_Some in Ht' as [<- _].
    - have Hle := Hall _ _ Ht'.
      assert (Some t ⊏ Some (t' + 1)%positive) as [_ Hlt'].
      { by eapply strict_trans_r. }
      apply Pos.lt_nle in Hlt'. lia.
  Qed.

  (** A write after the last write is the last write. *)
  Lemma seq_write_insert H t z V t' z' V' :
    seq_write H t z V → (t < t')%positive →
    seq_write (<[t' := (z', V')]> H) t' z' V'.
  Proof.
    intros [Hlt Hall] Hlt'. split; [by rewrite lookup_insert_eq|].
    intros t1 x [[<- _]|[Hne H1]]%lookup_insert_Some; [done|].
    have := Hall _ _ H1. lia.
  Qed.
End stamps.

(** * The cell *)

Section seqcell.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Local Typeclasses Transparent seqcell aseen.
  Implicit Types (l : loc) (γ : cell_name) (z e d : Z).
  Implicit Types (t : time) (V : view) (q : Qp) (H : whist).
  Implicit Types (tid : thread_id) (E : coPset).

  (** What the cell knows of the view of all the threads, as a thread takes
      it to an instruction. *)
  Local Lemma seq_known l H t z V :
    (⌜H = {[t := (z, V)]}⌝ ∨
     ∃ 𝓢 : view, ⎡sc_view 𝓢⎤ ∗ ⌜Some t ⊑ 𝓢 !!w l⌝) ⊢@{vPropI Σ} |==>
    ∃ 𝓢 : view, ⎡sc_view 𝓢⎤ ∗ ⌜H = {[t := (z, V)]} ∨ Some t ⊑ 𝓢 !!w l⌝.
  Proof.
    iIntros "[%Hone|(%𝓢 & HS & %HS)]".
    - iMod sc_view_bot as "HS". iModIntro. iExists ∅. iFrame "HS". by iLeft.
    - iModIntro. iExists 𝓢. iFrame "HS". by iRight.
  Qed.

  (** ** A cell is made, and unmade *)

  (** The whole access to a cell of a [u64] makes it a cell whose every
      access is at [SeqCst]. The one who makes it holds the whole [Seen]. *)
  Lemma seqcell_make l z :
    access u64 l (Init z) 1 ==∗ ∃ γ, seqcell l γ z ∗ aseen l γ 1.
  Proof.
    iIntros "Hl".
    iMod (wbody_make l z True%I with "[//] Hl")
      as (ds Vi H γs Vw) "(Hb & Hs & #HVw & _ & %LeVi & %t0 & _ & ->)".
    iModIntro. iExists (CellName γs γs γs ds Vi). iSplitR "Hs".
    - iExists _, Vw, Vw, t0, Vw. iFrame "Hb". iSplit; [|by iLeft].
      iPureIntro. split; [by rewrite lookup_singleton_eq|].
      by intros t' x [<- _]%lookup_singleton_Some.
    - iExists Vw. by iFrame "HVw Hs".
  Qed.

  (** The cell and the whole [Seen] give the access back, with the value of
      the cell in it. *)
  Lemma seqcell_unmake l γ z E :
    ↑histN ⊆ E →
    ⎡hist_inv⎤ -∗ seqcell l γ z -∗ aseen l γ 1 ={E}=∗
    access u64 l (Init z) 1.
  Proof.
    iIntros (SUB) "#Hinv (%H & %Vb & %Vs & %t & %V & Hb & %Hl & _)
      (%V1 & #HV1 & _ & Hs)".
    destruct Hl as [Ht Hall].
    by iApply (wbody_unmake with "Hinv Hb HV1 Hs").
  Qed.

  (** The value of the cell is a [u64]. *)
  Lemma seqcell_range l γ z : seqcell l γ z ⊢ ⌜(0 ≤ z < 2 ^ 64)%Z⌝.
  Proof.
    iIntros "(%H & %Vb & %Vs & %t & %V & Hb & %Hl & _)". destruct Hl as [Ht _].
    by iApply (wbody_range _ _ _ _ _ _ _ _ Ht with "Hb").
  Qed.

  (** ** The instructions *)

  (** [load] at [.Sequential] gives the value of the cell. *)
  Lemma seqcell_load l γ z q tid V0 E :
    ↑histN ⊆ E →
    {{{ seqcell l γ z ∗ aseen l γ q ∗ ⊒V0 }}}
      load_sc #l @ tid; E
    {{{ V'', RET #z;
        seqcell l γ z ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ }}}.
  Proof.
    iIntros (SUB Φ) "((%H & %Vb & %Vs & %t & %V & Hb & %Hl & Hsc) & Hsh & #HV0) Post".
    iMod (seq_known with "Hsc") as (𝓢0) "[#HS %Hlast]".
    pose proof Hl as [Ht Hall].
    iApply (wide_load true 𝓢0 _ _ _ _ _ _ _ _ _ SeqCst _ _ _ ltac:(done) ltac:(done) SUB
              Ht Hall with "[$Hb $Hsh $HV0 $HS]").
    iIntros "!>" (s zs Vr V'') "(Hb & #HV'' & Hsh & %F & _)".
    destruct F as (LeV0 & Hs & HS0).
    assert (s = t) as ->.
    { eapply seq_read_last; [exact Hl|exact Hlast|exact Hs|by apply HS0]. }
    rewrite Ht in Hs. injection Hs as <- <-.
    iApply ("Post" $! V''). iFrame "HV'' Hsh". iSplitL; [|done].
    iExists H, _, _, t, V. iFrame "Hb". iSplit; [done|].
    destruct Hlast as [->|HS']; [by iLeft|]. iRight. iExists 𝓢0. by iFrame "HS".
  Qed.

  (** [store] at [.Sequential], by any thread, of a [u64]: the cell holds the
      value stored. *)
  Lemma seqcell_store l γ z q (z' : Z) tid V0 E :
    ↑histN ⊆ E → (0 ≤ z' < 2 ^ 64)%Z →
    {{{ seqcell l γ z ∗ aseen l γ q ∗ ⊒V0 }}}
      store_sc #l #z' @ tid; E
    {{{ V'', RET #☠;
        seqcell l γ z' ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ }}}.
  Proof.
    iIntros (SUB Hz' Φ) "((%H & %Vb & %Vs & %t & %V & Hb & %Hl & Hsc) & Hsh & #HV0) Post".
    iMod (seq_known with "Hsc") as (𝓢0) "[#HS %Hlast]".
    pose proof Hl as [Ht Hall].
    iAssert ((seen_time l t ∨ ⌜true ∧ Some t ⊑ 𝓢0 !!w l⌝) ∗ wbody l γ H Vb Vs ∗
             aseen l γ q)%I with "[Hb Hsh]" as "(#Hseen & Hb & Hsh)".
    { destruct Hlast as [Hone|HS'].
      - iDestruct (wbody_single_seen with "Hb Hsh") as "($ & $ & $)"; exact Hone.
      - iFrame "Hb Hsh". by iRight. }
    iApply (wide_store true 𝓢0 _ _ _ _ _ t z V _ SeqCst z' _ V0 ∅ _ ltac:(done)
              ltac:(done) SUB Hz' Ht Hall with "[$Hb $Hsh $HV0 $Hseen $HS]").
    iIntros "!>" (s' Vw V'') "(Hb & #HV'' & Hsh & _ & %F & HS')".
    destruct F as (LeV0 & Hlt & Hnone & LeVw & _).
    iDestruct "HS'" as (𝓢') "[HS' %HS']".
    iApply ("Post" $! V''). iFrame "HV'' Hsh". iSplitL; [|done].
    iExists _, _, _, s', Vw. iFrame "Hb".
    iSplit; [iPureIntro; by eapply seq_write_insert|].
    iRight. iExists 𝓢'. by iFrame "HS'".
  Qed.

  (** [compare_exchange] at [.Sequential] gives the value of the cell, and
      the cell holds the new value, a [u64], where that is the value
      expected. *)
  Lemma seqcell_cas l γ z q e d tid V0 E :
    ↑histN ⊆ E → (0 ≤ d < 2 ^ 64)%Z →
    {{{ seqcell l γ z ∗ aseen l γ q ∗ ⊒V0 }}}
      cas_sc #l #e #d @ tid; E
    {{{ V'', RET #z;
        seqcell l γ (if decide (z = e) then d else z) ∗ ⊒V'' ∗
        @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ }}}.
  Proof.
    iIntros (SUB Hd Φ) "((%H & %Vb & %Vs & %t & %V & Hb & %Hl & Hsc) & Hsh & #HV0) Post".
    iMod (seq_known with "Hsc") as (𝓢0) "[#HS %Hlast]".
    pose proof Hl as [Ht Hall].
    iApply (wide_cas true 𝓢0 _ _ _ _ _ t z V _ SeqCst SeqCst SeqCst e d _ V0 ∅ _
              ltac:(done) ltac:(done) ltac:(done) ltac:(done) SUB Hd Ht Hall
              with "[$Hb $Hsh $HV0 $HS //]").
    iIntros "!>" (s zs Vr V'') "(#HV'' & Hsh & %F & Hcase)".
    destruct F as (LeV0 & Hs).
    destruct (decide (zs = e)) as [->|Hne].
    - (* It read the last write, of the value expected, and put its own
         right after it. *)
      iDestruct "Hcase" as (Vw) "(Hb & _ & %F & _ & HS')".
      destruct F as (Hnone & _ & _ & HS0).
      assert (s = t) as ->.
      { eapply seq_update_last; [exact Hl|exact Hlast|exact Hs|by apply HS0]. }
      rewrite Ht in Hs. injection Hs as <- <-.
      iDestruct "HS'" as (𝓢') "[HS' %HS']".
      iApply ("Post" $! V''). rewrite decide_True; [|done].
      iFrame "HV'' Hsh". iSplitL; [|done].
      iExists _, _, _, (t + 1)%positive, Vw. iFrame "Hb".
      iSplit; [iPureIntro; eapply seq_write_insert; [done|lia]|].
      iRight. iExists 𝓢'. by iFrame "HS'".
    - (* It failed: it read the last write, of another value. *)
      iDestruct "Hcase" as "(Hb & %HS0 & _)".
      assert (s = t) as ->.
      { eapply seq_read_last; [exact Hl|exact Hlast|exact Hs|by apply HS0]. }
      rewrite Ht in Hs. injection Hs as <- <-.
      iApply ("Post" $! V''). rewrite decide_False; [|done].
      iFrame "HV'' Hsh". iSplitL; [|done].
      iExists H, _, _, t, V. iFrame "Hb". iSplit; [done|].
      destruct Hlast as [->|HS']; [by iLeft|]. iRight. iExists 𝓢0. by iFrame "HS".
  Qed.

  (** [seq_rmw], the update in place at [.Sequential], gives the value of the
      cell, and the cell holds the sum or the difference, modulo
      [2 ^ 64]. *)
  Lemma seqcell_rmw l γ z q op (k : Z) tid V0 E :
    ↑histN ⊆ E →
    (∀ x, is_Some (rmw_eval op x k)) →
    {{{ seqcell l γ z ∗ aseen l γ q ∗ ⊒V0 }}}
      RmwN 8 op #l #k SeqCst SeqCst @ tid; E
    {{{ (zn : Z) V'', RET #z;
        ⌜rmw_eval op z k = Some zn⌝ ∗
        seqcell l γ (zn `mod` 2 ^ 64) ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ }}}.
  Proof.
    iIntros (SUB Hop Φ) "((%H & %Vb & %Vs & %t & %V & Hb & %Hl & Hsc) & Hsh & #HV0) Post".
    iMod (seq_known with "Hsc") as (𝓢0) "[#HS %Hlast]".
    pose proof Hl as [Ht Hall].
    iApply (wide_rmw true 𝓢0 _ _ _ _ _ t z V _ op SeqCst SeqCst k _ V0 ∅ _ ltac:(done)
              ltac:(done) ltac:(done) SUB Hop Ht Hall with "[$Hb $Hsh $HV0 $HS //]").
    iIntros "!>" (s zs zn Vr Vw V'') "(%Hzn & Hb & #HV'' & Hsh & _ & %F & _ & HS')".
    destruct F as (LeV0 & Hs & Hnone & _ & _ & HS0).
    assert (s = t) as ->.
    { eapply seq_update_last; [exact Hl|exact Hlast|exact Hs|by apply HS0]. }
    rewrite Ht in Hs. injection Hs as <- <-.
    iDestruct "HS'" as (𝓢') "[HS' %HS']".
    iApply ("Post" $! zn V''). iFrame "HV'' Hsh". iSplit; [done|]. iSplitL; [|done].
    iExists _, _, _, (t + 1)%positive, Vw. iFrame "Hb".
    iSplit; [iPureIntro; eapply seq_write_insert; [done|lia]|].
    iRight. iExists 𝓢'. by iFrame "HS'".
  Qed.
End seqcell.

(** * The mutual exclusion of Dekker *)

(** Two threads and two cells of a [u64], [x] and [y], that hold 0. The
    first thread stores 1 in [x] and loads [y]; the second stores 1 in [y]
    and loads [x]. A thread that loads 0 enters: it stores in a third cell,
    [c], with stores that are not atomic. Two such stores that race are a
    stuck step of the machine, so the program is safe only if at most one
    thread enters. That holds because every access to [x] and to [y] is at
    [SeqCst]: a load that gives 0 has read the last write, so the other
    thread has not stored yet, and its own load, which comes after its
    store, will give 1. *)
Definition dekker : expr :=
  let: "x" := new_at 8 [ #8] in
  let: "y" := new_at 8 [ #8] in
  let: "c" := new_at 8 [ #8] in
  store_word ["x"; #8; #0];;
  store_word ["y"; #8; #0];;
  store_word ["c"; #8; #0];;
  Fork (store_sc "x" #1;;
        if: load_sc "y" = #0 then store_word ["c"; #8; #1] else #☠);;
  store_sc "y" #1;; if: load_sc "x" = #0 then store_word ["c"; #8; #2] else #☠.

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
    POr (PMod (At V) (PAtom (TAccess CU64 c (Some 0%Z) 1)))
      (POr (POnce a) (POnce a')).

  Definition dekker_inside x y c γx γy a1 b1 a2 b2 V : code :=
    PExist (λ zx : Z, PExist (λ zy : Z,
      PSep (side_code x γx a1 b1 zx)
        (PSep (side_code y γy a2 b2 zy) (enter_code c V a1 a2)))).

  Definition side_part m γ a b z : vProp :=
    seqcell m γ z ∗ ((⌜z = 0%Z⌝ ∗ once a) ∨ (⌜z = 1%Z⌝ ∗ once b)).
  Definition enter_part c V a a' : vProp :=
    @{V} access u64 c (Init 0%Z) 1 ∨ once a ∨ once a'.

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
    fam n = Shared → (0 ≤ w < 2 ^ 64)%Z →
    (interp mask C ⊣⊢
      ∃ zm zo, side_part m γm am bm zm ∗ side_part o γo ao bo zo ∗
        enter_part c V am ao) →
    invariant n C -∗ stake n DfracDiscarded -∗
    aseen m γm q -∗ aseen o γo qo -∗ once bm -∗ ⊒V -∗
    vlwp tid ⊤
      (store_sc #m #1;; if: load_sc #o = #0 then store_word [ #c; #8; #w] else #☠)%E
      (λ _, True).
  Proof.
    iIntros (Hn Hw Hiso) "#Hi #Hs Hshm Hsho Hb #HV".
    (* The store. The invariant keeps [bm] and gives [am]. *)
    vlwp_bind (Wide _ _ _ _ _).
    pose proof (write_atomic SeqCst m 1).
    iApply (vlwp_atomic _ _ _ _ (S (level n))); [done|done|]. iIntros "Hm".
    iDestruct (open_shared with "Hi Hs Hm") as "(Hc & Ho & _ & Hm)";
      [done|lia|].
    iDestruct (Hiso with "Hc") as (zm zo) "([Hcell Hst] & Hother & Hen)".
    iModIntro.
    iApply (seqcell_store with "[$Hcell $Hshm $HV]"); [done|by split; [lia|]|].
    iIntros "!>" (V1) "(Hcell & #HV1 & Hshm & _)".
    iDestruct "Hst" as "[[_ Ha]|[_ Hb']]";
      [|by iDestruct (once_exclusive with "Hb Hb'") as %[]].
    iDestruct (close_shared _ C with "[Hcell Hb Hother Hen] Ho Hm") as "Hm";
      [done| |].
    { iApply Hiso. iExists 1%Z, zo. iFrame "Hcell Hother Hen". iRight.
      by iFrame "Hb". }
    iModIntro. iFrame "Hm". vlwp_seq.
    (* The load. It gives the value of the cell of the other thread. *)
    vlwp_bind (Wide _ _ _ _ _).
    pose proof (read_atomic SeqCst o).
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
      wp_apply (write_integer false 8 is_align_8 _ _ _ _ w with "Hc"); [done| |].
      { rewrite /in_width (_ : (256 ^ 8 = 2 ^ 64)%Z); [done|done]. }
      by iIntros "_".
    - (* The other thread has stored: this one does not enter. *)
      iDestruct (close_shared _ C with "[Hcell Hst Hen Hmine] Ho Hm") as "Hm";
        [done| |].
      { iApply Hiso. iExists zm', zo'. iFrame. }
      iModIntro. iFrame "Hm". vlwp_op.
      rewrite bool_decide_false; [|done]. vlwp_if. by iApply vlwp_value_into.
  Qed.

  (** A store of zero in a new cell of a [u64]. *)
  Local Lemma dekker_zero tid l :
    access u64 l Uninit 1 -∗
    vlwp tid ⊤ (store_word [ #l; #8; #0])%E (λ _, access u64 l (Init 0%Z) 1).
  Proof.
    iIntros "Hl". iApply vlwp_base; [done|].
    wp_apply (write_integer false 8 is_align_8 _ _ _ _ 0%Z with "Hl"); [done| |].
    { by rewrite /in_width. }
    by iIntros "$".
  Qed.

  Lemma dekker_spec tid : ⊢ vlwp tid ⊤ dekker (λ _, True).
  Proof.
    rewrite /dekker.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin u64 with "[//]"); [done|]. iIntros (x) "[Hx _]".
    vlwp_let.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin u64 with "[//]"); [done|]. iIntros (y) "[Hy _]".
    vlwp_let.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin u64 with "[//]"); [done|]. iIntros (c) "[Hc _]".
    vlwp_let.
    vlwp_bind (store_word _). iApply (vlwp_wand with "[Hx]"); [by iApply dekker_zero|].
    iIntros (?) "Hx". vlwp_seq.
    vlwp_bind (store_word _). iApply (vlwp_wand with "[Hy]"); [by iApply dekker_zero|].
    iIntros (?) "Hy". vlwp_seq.
    vlwp_bind (store_word _). iApply (vlwp_wand with "[Hc]"); [by iApply dekker_zero|].
    iIntros (?) "Hc". vlwp_seq.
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
                with "Hi Hs Hshx1 Hshy1 Hb1 HV"); [done|by split; [lia|]|].
      apply dekker_inside_interp. }
    iIntros "!>". vlwp_seq.
    iApply (dekker_side_spec n _ y x c V γy γx a2 b2 a1 b1 _ _ 2
              with "Hi Hs Hshy2 Hshx2 Hb2 HV"); [done|by split; [lia|]|].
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
