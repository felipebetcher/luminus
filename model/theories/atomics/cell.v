(** The atomic cell of [std/atomic.lus].

    On this machine an atomic cell is every write it ever had: a write has
    a stamp, a value and a view, and a thread reads any write it has not
    seen past. This file gives the reading of a cell that has one state,
    the value of its last write, and says when that reading is true.

    A cell has a rule: each value is [Open], [Held] or [Final].

    - From an [Open] value any thread writes by a compare-and-exchange. A
      compare-and-exchange that succeeds puts its write right after the
      write it read, so no second one succeeds on that write: it read the
      last write.
    - A [Held] value is written over by a store of the thread that holds
      the [Turn] of the cell, and by no other write. The [Turn] says that
      its holder has seen the last write, so its store comes after it.
    - No write follows a [Final] value. So a load that gives a [Final]
      value has read the last write.

    A store by a thread that has no [Turn] is not here: after it the last
    write is not the state. A compare-and-exchange may still succeed on an
    older write, between that write and the store.

    [Seen(at, id, part)] is [aseen]: its holder has seen the cell, and has
    seen every access made through that part. Every instruction takes a
    part and gives it back. The whole of it has seen every access, which
    is what turns the cell back into a cell that is not atomic. *)

From iris.algebra Require Import auth numbers lib.frac_auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.base_logic.lib Require Import ghost_var.
From gpfsl.algebra Require Import lattice_cmra.
From luminus.gpfsl.logic Require Export atomics.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Export instructions.
From iris.prelude Require Import options.

(** What the rule of a cell says of a value. *)
Inductive phase := Open | Held | Final.

Global Instance phase_eq_dec : EqDecision phase.
Proof. solve_decision. Defined.

(** The algebra of a count of handles: each handle is one unit with a
    part, and the count is the units and the sum of their parts. *)
Definition countUR : ucmra := optionUR (prodR fracR positiveR).

(** The ghost state of a cell: the views of the parts of its [Seen], the
    stamp of its last write, and a count of handles. *)
Class cellG Σ := CellG {
  #[local] cell_seenG :: inG Σ (frac_authR (latR view_Lat));
  #[local] cell_turnG :: ghost_varG Σ time;
  #[local] cell_countG :: inG Σ (authR countUR);
}.

Definition cellΣ : gFunctors :=
  #[GFunctor (frac_authR (latR view_Lat)); ghost_varΣ time;
    GFunctor (authR countUR)].

Global Instance subG_cellΣ {Σ} : subG cellΣ Σ → cellG Σ.
Proof. solve_inG. Qed.

(** The [id] of a cell: its three ghost names. *)
Record cell_name := CellName {
  cell_hist : gname; cell_seen : gname; cell_turn : gname
}.

(** The part of the stamp of the last write that the cell keeps: half of
    it when the value is [Held], and the [Turn] is the other half. *)
Definition turn_part (p : phase) : Qp :=
  match p with Held => (1/2)%Qp | _ => 1%Qp end.

(** [t] is the last write of [ζ], it wrote [z] at the view [V], and [ζ]
    follows the rule: every write is of an integer, a write that is not
    the last has a write right after it or a value that is not [Open], and
    it has no [Final] value. *)
Definition last_write (rule : Z → phase) (ζ : absHist) (t : time) (z : Z)
    (V : view) : Prop :=
  ζ !! t = Some (#z, V) ∧
  ∀ t' v' V', ζ !! t' = Some (v', V') →
    (t' ≤ t)%positive ∧ ∃ z' : Z, v' = #z' ∧
      (t' ≠ t →
        (is_Some (ζ !! (t' + 1)%positive) ∨ rule z' ≠ Open) ∧
        rule z' ≠ Final).

(** [t] is the last write of [ζ], it wrote [z] at the view [V], and every
    write of [ζ] is of an integer. What a cell whose every access is at
    [SeqCst] asks of its writes: it has no rule. *)
Definition seq_write (ζ : absHist) (t : time) (z : Z) (V : view) : Prop :=
  ζ !! t = Some (#z, V) ∧
  ∀ t' v' V', ζ !! t' = Some (v', V') →
    (t' ≤ t)%positive ∧ ∃ z' : Z, v' = #z'.

Lemma view_join_mono (A B C : view) : A ⊑ B → A ⊔ C ⊑ B ⊔ C.
Proof. solve_lat. Qed.
Lemma view_join_le (A B C : view) : A ⊔ B ⊑ C → A ⊑ C ∧ B ⊑ C.
Proof. split; solve_lat. Qed.

Section cell.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Local Typeclasses Transparent access owned cell fill in_block.
  Implicit Types (l : loc) (γ : cell_name) (rule : Z → phase) (z e d : Z).
  Implicit Types (t : time) (V : view) (q : Qp) (ζ : absHist).
  Implicit Types (tid : thread_id) (E : coPset).

  (** [Cell(at, id, rule, value, w)]: the atomic cell at [l] holds [z],
      which its last write, of stamp [t] and view [V], wrote. It does not
      depend on what a thread has seen. *)
  Definition acell l γ rule z t V : vProp :=
    ∃ ζ Vb Vs, @{Vb} l at↦{cell_hist γ} ζ ∗ ⌜last_write rule ζ t z V⌝ ∗
      ⌜Vb ⊑ Vs⌝ ∗ ⎡own (cell_seen γ) (●F (to_latT Vs))⎤ ∗
      ⎡ghost_var (cell_turn γ) (DfracOwn (turn_part (rule z))) t⎤ ∗
      in_block l ∗ fill l 1 0%nat.

  (** [Seen(at, id, part)]: the thread has seen the cell, and every access
      made through this part. *)
  Definition aseen l γ q : vProp :=
    ∃ V ζ, ⊒V ∗ ⎡own (cell_seen γ) (◯F{q} (to_latT V))⎤ ∗
      l sn⊒{cell_hist γ} ζ.

  (** [Turn(at, id, w)]: the value of the cell is [Held], [w] is its last
      write, and the thread has seen it. It is held once. *)
  Definition turn l γ t : vProp :=
    ⎡ghost_var (cell_turn γ) (DfracOwn (1/2)) t⎤ ∗
    ∃ v V, l sn⊒{cell_hist γ} {[t := (v, V)]}.

  (** [Wrote(id, w, value)]: the write [w] of the cell wrote [value]. A
      fact, which does not depend on what a thread has seen. *)
  Definition wrote l γ t z V : vProp :=
    ∃ V1, @{V1} l sn⊒{cell_hist γ} {[t := (#z, V)]}.

  (** The atomic cell at [l], every access to which is at [SeqCst], holds
      [z], which its last write wrote. That write is the only one the cell
      has, or the view of all the threads holds it: a load at [SeqCst] then
      reads it and no older write, and a write at [SeqCst] goes after it.
      So the last write is the state, with no rule and no [Turn]. It does
      not depend on what a thread has seen. *)
  Definition seqcell l γ z : vProp :=
    ∃ ζ Vb Vs t V, @{Vb} l at↦{cell_hist γ} ζ ∗ ⌜seq_write ζ t z V⌝ ∗
      (⌜ζ = {[t := (#z, V)]}⌝ ∨
       ∃ 𝓢 : view, ⎡sc_view 𝓢⎤ ∗ ⌜Some t ⊑ 𝓢 !!w l⌝) ∗
      ⌜Vb ⊑ Vs⌝ ∗ ⎡own (cell_seen γ) (●F (to_latT Vs))⎤ ∗
      in_block l ∗ fill l 1 0%nat.

  Global Instance seqcell_objective l γ z : Objective (seqcell l γ z).
  Proof. apply _. Qed.
  Global Instance cell_objective l γ rule z t V :
    Objective (acell l γ rule z t V).
  Proof. apply _. Qed.
  Global Instance wrote_objective l γ t z V : Objective (wrote l γ t z V).
  Proof. apply _. Qed.
  Global Instance wrote_persistent l γ t z V : Persistent (wrote l γ t z V).
  Proof. apply _. Qed.

  (** ** The access to a cell of an integer, taken apart *)

  Lemma access_int_split l z :
    access int l (Init z) 1 ⊣⊢ l ↦ #z ∗ in_block l ∗ fill l 1 0%nat.
  Proof.
    rewrite /access /owned /=. iSplit.
    - iIntros "[_ [(%ws & Hl & %Hw) [Hf _]]]". simplify_eq/=.
      rewrite cells_singleton /cell /fills /= shift_lblock_0.
      iDestruct "Hl" as "[$ $]". iDestruct "Hf" as "[$ _]".
    - iIntros "(Hl & #Hb & Hf)".
      iDestruct (in_block_number with "Hb") as %[? ?].
      iSplit.
      { iPureIntro. rewrite /placed_at /aligned /fits_at /=.
        split; [apply Z.mod_1_r|lia]. }
      iSplitL "Hl"; [|iSplitL].
      + iExists [ #z]. rewrite cells_singleton /cell. by iFrame "Hl Hb".
      + rewrite /fills /= shift_lblock_0. by iFrame.
      + by rewrite /towers /= /tower /=.
  Qed.

  (** The whole access to a cell of one word is that cell of the machine. *)
  Lemma access_word_cell A (f : A → val) `{!Inj (=) (=) f} l (a : A) :
    access (word A f) l (Init a) 1 ⊢ cell l 1 (f a).
  Proof.
    iIntros "[_ [(%ws & Hl & %Hw) _]]". simplify_eq/=. by rewrite cells_singleton.
  Qed.

  (** ** The parts of a [Seen] *)

  Lemma aseen_split l γ q1 q2 :
    aseen l γ (q1 + q2) ⊣⊢ aseen l γ q1 ∗ aseen l γ q2.
  Proof.
    iSplit.
    - iIntros "(%V & %ζ & #HV & Hs & #Hsn)".
      assert (to_latT V ≡ to_latT V ⋅ to_latT V) as Heq.
      { by rewrite lat_op_join' lat_join_idem_L. }
      rewrite Heq frac_auth_frag_op own_op embed_sep.
      iDestruct "Hs" as "[H1 H2]".
      iSplitL "H1"; iExists V, ζ; by iFrame "#∗".
    - iIntros "[(%V1 & %ζ1 & #HV1 & H1 & #Hsn1) (%V2 & %ζ2 & #HV2 & H2 & #Hsn2)]".
      iExists (V1 ⊔ V2), (ζ1 ∪ ζ2). iSplit; [|iSplitL].
      + iApply monPred_in_view_op. by iFrame "#".
      + rewrite -lat_op_join' frac_auth_frag_op own_op embed_sep. iFrame.
      + by iApply (AtomicSeen_join with "Hsn1 Hsn2").
  Qed.

  Lemma aseen_cut l γ q1 q2 :
    aseen l γ (q1 + q2) ⊢ aseen l γ q1 ∗ aseen l γ q2.
  Proof. by rewrite aseen_split. Qed.
  Lemma aseen_join l γ q1 q2 :
    aseen l γ q1 ∗ aseen l γ q2 ⊢ aseen l γ (q1 + q2).
  Proof. by rewrite aseen_split. Qed.

  (** A [Seen] is put at a view the thread has seen, and taken from it. *)
  Lemma aseen_at l γ q : aseen l γ q ⊢ ∃ V, ⊒V ∗ @{V} aseen l γ q.
  Proof. iIntros "H". iDestruct (view_at_intro with "H") as (V) "[$ $]". Qed.

  (** ** A cell is made, and unmade *)

  (** [aseen]: the whole access to a cell of an integer makes it atomic.
      The one who makes it holds the whole [Seen], and the [Turn] where
      the value is [Held]. *)
  Lemma cell_make l rule z (P : vProp) :
    P -∗ access int l (Init z) 1 ==∗
    ∃ γ t V, acell l γ rule z t V ∗ aseen l γ 1 ∗ ⊒V ∗ @{V} P ∗
      wrote l γ t z V ∗
      (if decide (rule z = Held) then turn l γ t else True).
  Proof.
    rewrite access_int_split. iIntros "HP (Hl & Hb & Hf)".
    iMod (AtomicPtsTo_CON_from_na_rel with "HP Hl")
      as (γa t V) "(#HV & HP & #Hsn & Hat)".
    iDestruct (view_at_intro with "Hat") as (Vb) "[#HVb Hat]".
    iMod (own_alloc (●F (to_latT Vb) ⋅ ◯F (to_latT Vb))) as (γs) "[Ha Hs]";
      [by apply frac_auth_valid|].
    iMod (ghost_var_alloc t) as (γt) "Ht".
    iDestruct (view_at_intro with "Hsn") as (V1) "[_ Hw]".
    iAssert (wrote l (CellName γa γs γt) t z V) as "#Hwr"; [by iExists V1|].
    iAssert (aseen l (CellName γa γs γt) 1) with "[Hs]" as "Hs".
    { iExists Vb, _. by iFrame "#∗". }
    assert (last_write rule {[t := (#z, V)]} t z V) as Hl.
    { split; [by rewrite lookup_singleton_eq|].
      intros t' v' V' [<- [= <- <-]]%lookup_singleton_Some.
      split; [done|]. by exists z. }
    iModIntro. iExists (CellName γa γs γt), t, V.
    destruct (decide (rule z = Held)) as [Hr|Hr].
    - iDestruct "Ht" as "[Ht1 Ht2]". iSplitR "Hs Ht2 HP"; [|iSplitL "Hs"].
      + iExists _, Vb, Vb. rewrite Hr /turn_part. by iFrame "Hat Ha Ht1 Hb Hf".
      + iExact "Hs".
      + iSplit; [iExact "HV"|]. iSplitL "HP"; [iExact "HP"|].
        iSplit; [iExact "Hwr"|]. iSplitL; [iExact "Ht2"|]. by iExists _, _.
    - iSplitR "Hs HP"; [|iSplitL "Hs"].
      + iExists _, Vb, Vb.
        assert (turn_part (rule z) = 1%Qp) as ->; [by destruct (rule z)|].
        by iFrame "Hat Ha Ht Hb Hf".
      + iExact "Hs".
      + iSplit; [iExact "HV"|]. iSplitL "HP"; [iExact "HP"|].
        by iSplit; [iExact "Hwr"|].
  Qed.

  (** The whole [Seen] has seen every access to the cell, and so its last
      write. *)
  Lemma cell_whole_seen l γ rule z t V :
    acell l γ rule z t V -∗ aseen l γ 1 -∗ ⊒V.
  Proof.
    iIntros "(%ζ & %Vb & %Vs & Hat & %Hl & %HVb & Ha & _) (%V1 & %ζ1 & #HV1 & Hs & _)".
    iDestruct (own_valid_2 with "Ha Hs") as %Hv%frac_auth_agree.
    apply (inj to_latT) in Hv.
    iAssert (⊒Vb)%I as "#HVb".
    { iApply (monPred_in_mono with "HV1"). simpl. by rewrite HVb Hv. }
    iDestruct (view_at_elim with "HVb Hat") as "Hat".
    iDestruct (AtomicPtsTo_AtomicSync with "Hat") as "Hsy".
    destruct Hl as [Ht _]. iApply (AtomicSync_lookup with "Hsy"). exact Ht.
  Qed.

  (** [unshare]: the cell and the whole [Seen] give the access back, with
      the value of the cell in it. *)
  Lemma cell_unmake l γ rule z t V E :
    ↑histN ⊆ E →
    ⎡hist_inv⎤ -∗ acell l γ rule z t V -∗ aseen l γ 1 ={E}=∗
    access int l (Init z) 1.
  Proof.
    iIntros (?) "#Hinv (%ζ & %Vb & %Vs & Hat & %Hl & %HVb & Ha & _ & Hb & Hf)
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

  (** ** What a write of the cell says of its last write *)

  Lemma cell_wrote l γ rule z t V t' z' V' :
    acell l γ rule z t V -∗ wrote l γ t' z' V' -∗
    ⌜(t' ≤ t)%positive ∧ (t' = t → z' = z ∧ V' = V) ∧
     (rule z' = Final → t' = t)⌝.
  Proof.
    iIntros "(%ζ & %Vb & %Vs & Hat & %Hl & _) [%V1 Hw]".
    iDestruct (AtomicPtsTo_AtomicSeen_latest with "Hat Hw") as %Hsub.
    iPureIntro. destruct Hl as [Ht Hall].
    assert (ζ !! t' = Some (#z', V')) as Ht'.
    { eapply lookup_weaken; [|exact Hsub]. by rewrite lookup_singleton_eq. }
    destruct (Hall _ _ _ Ht') as (Hle & z1 & [= <-] & Hrest).
    split; [done|]. split.
    - intros ->. rewrite Ht in Ht'. by simplify_eq.
    - intros Hf. destruct (decide (t' = t)) as [|Hne]; [done|].
      by destruct (Hrest Hne) as [_ []].
  Qed.

  (** A [Turn] is of the last write, and the value is then [Held]. *)
  Lemma cell_turn_last l γ rule z t V t' :
    acell l γ rule z t V -∗ turn l γ t' -∗ ⌜t' = t ∧ rule z = Held⌝.
  Proof.
    iIntros "(%ζ & %Vb & %Vs & _ & _ & _ & _ & Ht & _) [Ht' _]".
    iDestruct (ghost_var_valid_2 with "Ht Ht'") as %[Hq ->].
    iPureIntro. split; [done|]. destruct (rule z); simpl in Hq; try done.
  Qed.

  Lemma turn_exclusive l γ t1 t2 : turn l γ t1 -∗ turn l γ t2 -∗ ⌜t1 = t2⌝.
  Proof.
    iIntros "[H1 _] [H2 _]".
    by iDestruct (ghost_var_agree with "H1 H2") as %->.
  Qed.

  (** ** The instructions *)

  (** The part of the [Seen] that an instruction took, after it: the view
      [V''] the thread has then is one more access that part has seen. *)
  Local Lemma aseen_step l γ q Vs Vq V'' ζ :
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

  Local Lemma last_ints rule ζ t z V :
    last_write rule ζ t z V →
    ∀ t' v', fst <$> ζ !! t' = Some v' → ∃ z' : Z, v' = #z'.
  Proof.
    intros [_ Hall] t' v' Hv'.
    destruct (ζ !! t') as [[v0 V0]|] eqn:Ht'; simplify_eq/=.
    destruct (Hall _ _ _ Ht') as (_ & z' & -> & _). by exists z'.
  Qed.

  (** [load], at any order. It gives the value of some write of the cell,
      which the thread had not seen past. The thread has seen the view of
      that write when the order has [.Acquire], and else it is pending. *)
  Lemma cell_load l γ rule z t V q o tid V0 E :
    Relaxed ⊑ o → ↑histN ⊆ E →
    {{{ acell l γ rule z t V ∗ aseen l γ q ∗ ⊒V0 }}}
      Read o #l @ tid; E
    {{{ (z' : Z) t' V' V'', RET #z';
        acell l γ rule z t V ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ ∗
        wrote l γ t' z' V' ∗
        (if decide (AcqRel ⊑ o) then ⌜V' ⊑ V''⌝ else ▽{tid} (⊒V')) }}}.
  Proof.
    iIntros (?? Φ) "((%ζ & %Vb & %Vs & Hat & %Hl & %HVb & Ha & Ht & Hb & Hf) &
      (%Vq & %ζq & #HVq & Hs & #Hsn) & #HV0) Post".
    iAssert (⊒(V0 ⊔ Vq))%I as "#HV"; [by iApply monPred_in_view_op; iFrame "#"|].
    iApply wp_fupd.
    iApply (AtomicSeen_read with "[$Hsn $Hat $HV]"); [done..|].
    iIntros "!>" (t' v' V' V'' ζ'') "(%F & #HV'' & Hacq & #Hsn'' & Hat)".
    destruct F as ([Hζq Hζ''] & Ht' & _ & _ & [HV0' HVq']%view_join_le).
    assert (ζ !! t' = Some (v', V')) as Hζt' by by eapply lookup_weaken.
    destruct Hl as [Hlt Hall].
    destruct (Hall _ _ _ Hζt') as (_ & z' & -> & _).
    iMod (aseen_step _ _ _ _ _ V'' with "Ha Hs Hsn''") as "[Ha Hs]"; [done|].
    iModIntro. iApply ("Post" $! z' t' V' V''). iFrame "HV'' Hs Hacq".
    iSplitL.
    { iExists ζ, _, _. iFrame "Hat Ha Ht Hb Hf". iPureIntro.
      split; [done|]. by apply view_join_mono. }
    iSplit; [done|].
    iExists V''. iApply (view_at_mono with "Hsn''"); [done|].
    by apply AtomicSeen_mono_lookup_singleton.
  Qed.

  (** [store], at any order, by the holder of the [Turn]. The value was
      [Held]. The write is the last one. Its view is the view the thread
      has after it when the order has [.Release], and else it is above
      what the thread released. *)
  Lemma cell_store l γ rule z t V q o (z' : Z) tid V0 Vrel E :
    Relaxed ⊑ o → ↑histN ⊆ E →
    {{{ acell l γ rule z t V ∗ aseen l γ q ∗ turn l γ t ∗ ⊒V0 ∗
        (if decide (AcqRel ⊑ o) then True else △{tid} (⊒Vrel)) }}}
      Write o #l #z' @ tid; E
    {{{ t' V' V'', RET #☠;
        acell l γ rule z' t' V' ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗
        @{V''} (if decide (rule z' = Held) then turn l γ t' else True) ∗
        wrote l γ t' z' V' ∗ ⌜V0 ⊑ V''⌝ ∗ ⌜V' ⊑ V''⌝ ∗
        ⌜if decide (AcqRel ⊑ o) then V'' = V' else Vrel ⊑ V'⌝ }}}.
  Proof.
    iIntros (?? Φ) "((%ζ & %Vb & %Vs & Hat & %Hl & %HVb & Ha & Ht & Hb & Hf) &
      (%Vq & %ζq & #HVq & Hs & _) & [Ht' (%v0 & %V1 & #Hsn)] & #HV0 & Hrel) Post".
    iDestruct (ghost_var_valid_2 with "Ht Ht'") as %[Hq _].
    assert (rule z = Held) as Hheld.
    { destruct (rule z); simpl in Hq; done. }
    rewrite Hheld /turn_part.
    iAssert (⊒(V0 ⊔ Vq))%I as "#HV"; [by iApply monPred_in_view_op; iFrame "#"|].
    iApply wp_fupd.
    iApply (AtomicSeen_concurrent_write _ _ _ _ _ _ Vrel _ _ #z'
              with "[$Hsn $Hat $HV $Hrel]"); [done..|].
    iIntros "!>" (t' V' V'') "(%F & #HV'' & #Hsn'' & Hat)".
    destruct F as (Hfresh & Hnone & [HV0' HVq']%view_join_le & _ & _ & Ho).
    assert (t < t')%positive as Hlt.
    { apply Hfresh. rewrite lookup_singleton_eq. by eexists. }
    iMod (aseen_step _ _ _ _ _ V'' with "Ha Hs Hsn''") as "[Ha Hs]"; [done|].
    iMod (ghost_var_update_halves t' with "Ht Ht'") as "[Ht Ht']".
    iAssert (@{V''} l sn⊒{cell_hist γ} {[t' := (#z', V')]})%I as "#Hw".
    { iApply (view_at_mono with "Hsn''"); [done|].
      apply AtomicSeen_mono_lookup_singleton. by rewrite lookup_insert_eq. }
    iModIntro. iApply ("Post" $! t' V' V''). iFrame "HV'' Hs".
    assert (last_write rule (<[t' := (#z', V')]> ζ) t' z' V') as Hl'.
    { destruct Hl as [Hζt Hall]. split; [by rewrite lookup_insert_eq|].
      intros t1 v1 V1' [[<- [= <- <-]]|[Hne H1]]%lookup_insert_Some.
      - split; [done|]. by exists z'.
      - destruct (Hall _ _ _ H1) as (Hle & z1 & -> & Hrest).
        split; [lia|]. exists z1. split; [done|]. intros _.
        destruct (decide (t1 = t)) as [->|Hne'].
        + rewrite Hζt in H1. simplify_eq. rewrite Hheld. split; [by right|done].
        + destruct (Hrest Hne') as [[[x Hx]|Hr] Hf'].
          * split; [left|done]. exists x.
            rewrite lookup_insert_ne; [done|]. intros ->. congruence.
          * split; [by right|done]. }
    assert (V' ⊑ V'') as HV'.
    { destruct (decide (AcqRel ⊑ o)); [by subst|by destruct Ho]. }
    iAssert (wrote l γ t' z' V') as "$"; [by iExists V''|].
    destruct (decide (rule z' = Held)) as [Hr|Hr].
    - iSplitR "Ht'".
      + iExists _, _, _. rewrite Hr /turn_part. iFrame "Hat Ha Ht Hb Hf".
        iPureIntro. split; [done|]. by apply view_join_mono.
      + iSplitL.
        { rewrite /turn view_at_sep view_at_embed. iFrame "Ht'".
          rewrite view_at_exist. iExists #z'. rewrite view_at_exist.
          by iExists V'. }
        iPureIntro. split; [done|]. split; [done|].
        destruct (decide (AcqRel ⊑ o)); [done|by destruct Ho].
    - iCombine "Ht Ht'" as "Ht". iSplitL.
      + iExists _, _, _.
        assert (turn_part (rule z') = 1%Qp) as ->; [by destruct (rule z')|].
        iFrame "Hat Ha Hb Hf". rewrite ?dfrac_op_own ?Qp.half_half.
        iFrame "Ht". iPureIntro. split; [done|]. by apply view_join_mono.
      + iSplit; [by rewrite view_at_pure|].
        iPureIntro. split; [done|]. split; [done|].
        destruct (decide (AcqRel ⊑ o)); [done|by destruct Ho].
  Qed.

  (** [compare_exchange], at any three orders, from a value that is
      [Open]. It gives the value it found, and it succeeded where that is
      the value expected. Where it succeeds it read the last write: the
      value of the cell was the one expected, and its write is the last
      write, right after it. The view of that write is above the view of
      the write it read, at any order. *)
  Lemma cell_cas l γ rule z t V q orf or ow e d tid V0 Vrel E :
    Relaxed ⊑ orf → Relaxed ⊑ or → Relaxed ⊑ ow → ↑histN ⊆ E →
    rule e = Open →
    {{{ acell l γ rule z t V ∗ aseen l γ q ∗ ⊒V0 ∗
        (if decide (AcqRel ⊑ ow) then True else △{tid} (⊒Vrel)) }}}
      CAS #l #e #d orf or ow @ tid; E
    {{{ (z' : Z) V'', RET #z';
        ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ ∗
        if decide (z' = e) then
          ∃ Vw, ⌜e = z⌝ ∗ acell l γ rule d (t + 1)%positive Vw ∗ ⌜V ⊑ Vw⌝ ∗
            wrote l γ (t + 1)%positive d Vw ∗
            @{V''} (if decide (rule d = Held)
                    then turn l γ (t + 1)%positive else True) ∗
            ⌜if decide (AcqRel ⊑ ow) then V'' ⊑ Vw else Vrel ⊑ Vw⌝ ∗
            (if decide (AcqRel ⊑ or) then ⌜Vw ⊑ V''⌝ else ▽{tid} (⊒Vw))
        else
          ∃ t' V', acell l γ rule z t V ∗ wrote l γ t' z' V' ∗
            (if decide (AcqRel ⊑ orf) then ⌜V' ⊑ V''⌝ else ▽{tid} (⊒V')) }}}.
  Proof.
    iIntros (???? He Φ) "((%ζ & %Vb & %Vs & Hat & %Hl & %HVb & Ha & Ht & Hb & Hf) &
      (%Vq & %ζq & #HVq & Hs & #Hsn) & #HV0 & Hrel) Post".
    iAssert (⊒(V0 ⊔ Vq))%I as "#HV"; [by iApply monPred_in_view_op; iFrame "#"|].
    iApply wp_fupd.
    iApply (AtomicSeen_CON_CAS_int _ _ _ _ orf or ow e #d tid Vrel
              with "[$Hsn $Hat $HV $Hrel]"); [done..| |].
    { intros t1 v1 _ Hv1. destruct (last_ints _ _ _ _ _ Hl _ _ Hv1) as [z1 ->].
      exists z1. split; [done|]. constructor. }
    iIntros "!>" (b t' v' Vr V'' ζ'' ζn) "(%F & #HV'' & #Hsn'' & Hat & CASE)".
    destruct F as ([Hζq Hζ''] & Ht' & _ & [HV0' HVq']%view_join_le).
    iMod (aseen_step _ _ _ _ _ V'' with "Ha Hs Hsn''") as "[Ha Hs]"; [done|].
    iDestruct "CASE" as "[[(-> & %Hneq & ->) Hacq]|[[-> ->] (%Vw & %F & _ & Hacq)]]".
    - (* It failed: it read a write of another value. *)
      assert (ζ !! t' = Some (#v', Vr)) as Hζt' by by eapply lookup_weaken.
      destruct Hl as [Hlt Hall].
      destruct (Hall _ _ _ Hζt') as (_ & z' & [= ->] & _).
      assert (z' ≠ e) as Hne. { intros ->. by inversion Hneq. }
      iModIntro. iApply ("Post" $! z' V''). iFrame "HV'' Hs".
      iSplit; [done|]. destruct (decide (_ = _ :> Z)) as [?|_]; [done|].
      iExists t', Vr. iFrame "Hacq".
      iSplitL.
      { iExists ζ, _, _. iFrame "Hat Ha Ht Hb Hf". iPureIntro.
        split; [done|]. by apply view_join_mono. }
      iExists V''. iApply (view_at_mono with "Hsn''"); [done|].
      by apply AtomicSeen_mono_lookup_singleton.
    - (* It read a write of the value expected and put its own right after
         it. That value is [Open], so the write it read is the last. *)
      destruct F as (Hfresh & -> & Htn & HVr & _ & _ & _ & Ho).
      assert (ζ !! t' = Some (#e, Vr)) as Hζt'.
      { eapply lookup_weaken in Ht'; [|exact Hζ''].
        rewrite lookup_insert_ne in Ht'; [done|lia]. }
      destruct Hl as [Hlt Hall].
      destruct (Hall _ _ _ Hζt') as (_ & z1 & [= <-] & Hrest).
      assert (t' = t) as ->.
      { destruct (decide (t' = t)) as [|Hne]; [done|].
        destruct (Hrest Hne) as [[[x Hx]|Hr] _]; congruence. }
      rewrite Hlt in Hζt'. simplify_eq.
      rewrite He /turn_part.
      iMod (ghost_var_update (t + 1)%positive with "Ht") as "Ht".
      iAssert (@{V''} l sn⊒{cell_hist γ} {[(t + 1)%positive := (#d, Vw)]})%I
        as "#Hw".
      { iApply (view_at_mono with "Hsn''"); [done|].
        by apply AtomicSeen_mono_lookup_singleton. }
      assert (last_write rule (<[(t + 1)%positive := (#d, Vw)]> ζ)
                (t + 1)%positive d Vw) as Hl'.
      { split; [by rewrite lookup_insert_eq|].
        intros t1 v1 V1' [[<- [= <- <-]]|[Hne Hlk]]%lookup_insert_Some.
        - split; [done|]. by exists d.
        - destruct (Hall _ _ _ Hlk) as (Hle & z1 & -> & Hrest').
          split; [lia|]. exists z1. split; [done|]. intros _.
          destruct (decide (t1 = t)) as [->|Hne'].
          + rewrite Hlt in Hlk. simplify_eq. split; [|by rewrite He].
            left. rewrite lookup_insert_eq. by eexists.
          + destruct (Hrest' Hne') as [[[x Hx]|Hr] Hf'].
            * split; [left|done]. exists x.
              rewrite lookup_insert_ne; [done|]. intros Heq. congruence.
            * split; [by right|done]. }
      iModIntro. iApply ("Post" $! _ V''). iFrame "HV'' Hs".
      iSplit; [done|]. destruct (decide (_ = _ :> Z)) as [_|?]; [|done].
      iExists Vw. iSplit; [done|].
      iAssert (wrote l γ (t + 1)%positive d Vw) as "$"; [by iExists V''|].
      iFrame "Hacq".
      assert (if decide (AcqRel ⊑ ow) then V'' ⊑ Vw else Vrel ⊑ Vw) as Ho'.
      { destruct (decide (AcqRel ⊑ ow)); [|done].
        destruct (decide (AcqRel ⊑ or)); [by subst|done]. }
      destruct (decide (rule d = Held)) as [Hr|Hr].
      + iDestruct "Ht" as "[Ht Ht']". iSplitR "Ht'".
        * iExists _, _, _. rewrite Hr /turn_part. iFrame "Hat Ha Ht Hb Hf".
          iPureIntro. split; [done|]. by apply view_join_mono.
        * iSplit; [done|]. iSplitL; [|done].
          rewrite /turn view_at_sep view_at_embed. iFrame "Ht'".
          rewrite view_at_exist. iExists #d. rewrite view_at_exist.
          by iExists Vw.
      + iSplitL.
        * iExists _, _, _.
          assert (turn_part (rule d) = 1%Qp) as ->; [by destruct (rule d)|].
          iFrame "Hat Ha Ht Hb Hf". iPureIntro. split; [done|]. by apply view_join_mono.
        * iSplit; [done|]. iSplit; [by rewrite view_at_pure|done].
  Qed.

  (** [fetch_add] and [fetch_sub], at any two orders: one instruction, which
      reads a write, puts the sum or the difference right after it, and
      gives the value it read. The rule has no [Held] value, so a write
      that is not the last has a write right after it: the instruction
      read the last write. Its value is [Open]. So it gives the value of
      the cell, and its write is the last. *)
  Lemma cell_rmw l γ rule z t V q op or ow (k : Z) tid V0 Vrel E :
    Relaxed ⊑ or → Relaxed ⊑ ow → ↑histN ⊆ E →
    (∀ x, is_Some (rmw_eval op x k)) →
    (∀ x, rule x ≠ Held) → rule z = Open →
    {{{ acell l γ rule z t V ∗ aseen l γ q ∗ ⊒V0 ∗
        (if decide (AcqRel ⊑ ow) then True else △{tid} (⊒Vrel)) }}}
      Rmw op #l #k or ow @ tid; E
    {{{ (zn : Z) Vw V'', RET #z;
        ⌜rmw_eval op z k = Some zn⌝ ∗
        ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ ∗
        acell l γ rule zn (t + 1)%positive Vw ∗ ⌜V ⊑ Vw⌝ ∗
        wrote l γ (t + 1)%positive zn Vw ∗
        ⌜if decide (AcqRel ⊑ ow) then V'' ⊑ Vw else Vrel ⊑ Vw⌝ ∗
        (if decide (AcqRel ⊑ or) then ⌜Vw ⊑ V''⌝ else ▽{tid} (⊒Vw)) }}}.
  Proof.
    iIntros (??? Hop Hrule Hz Φ)
      "((%ζ & %Vb & %Vs & Hat & %Hl & %HVb & Ha & Ht & Hb & Hf) &
      (%Vq & %ζq & #HVq & Hs & #Hsn) & #HV0 & Hrel) Post".
    iAssert (⊒(V0 ⊔ Vq))%I as "#HV"; [by iApply monPred_in_view_op; iFrame "#"|].
    iApply wp_fupd.
    iApply (AtomicSeen_CON_RMW _ _ _ _ op k or ow tid Vrel
              with "[$Hsn $Hat $HV $Hrel]"); [done..| |].
    { intros t1 v1 _ Hv1. exact (last_ints _ _ _ _ _ Hl _ _ Hv1). }
    iIntros "!>" (t' zo zn Vr Vw V'' ζ'' ζn)
      "(%F & #HV'' & #Hsn'' & Hat & _ & Hacq)".
    destruct F as ([Hζq Hζ''] & Ht' & _ & [HV0' HVq']%view_join_le & Hzn &
      Hfresh & -> & Htn & HVr & _ & _ & _ & Ho).
    iMod (aseen_step _ _ _ _ _ V'' with "Ha Hs Hsn''") as "[Ha Hs]"; [done|].
    assert (ζ !! t' = Some (#zo, Vr)) as Hζt'.
    { eapply lookup_weaken in Ht'; [|exact Hζ''].
      rewrite lookup_insert_ne in Ht'; [done|lia]. }
    destruct Hl as [Hlt Hall].
    destruct (Hall _ _ _ Hζt') as (_ & z1 & [= <-] & Hrest).
    assert (t' = t) as ->.
    { destruct (decide (t' = t)) as [|Hne]; [done|].
      destruct (Hrest Hne) as [[[x Hx]|Hr] Hfin]; [congruence|].
      destruct (rule zo) eqn:Hzo; [done|by destruct (Hrule zo)|done]. }
    rewrite Hlt in Hζt'. simplify_eq.
    assert (rule zn ≠ Held) as Hzn' by apply Hrule.
    rewrite Hz /turn_part.
    iMod (ghost_var_update (t + 1)%positive with "Ht") as "Ht".
    iAssert (@{V''} l sn⊒{cell_hist γ} {[(t + 1)%positive := (#zn, Vw)]})%I
      as "#Hw".
    { iApply (view_at_mono with "Hsn''"); [done|].
      by apply AtomicSeen_mono_lookup_singleton. }
    assert (last_write rule (<[(t + 1)%positive := (#zn, Vw)]> ζ)
              (t + 1)%positive zn Vw) as Hl'.
    { split; [by rewrite lookup_insert_eq|].
      intros t1 v1 V1' [[<- [= <- <-]]|[Hne Hlk]]%lookup_insert_Some.
      - split; [done|]. by exists zn.
      - destruct (Hall _ _ _ Hlk) as (Hle & z1 & -> & Hrest').
        split; [lia|]. exists z1. split; [done|]. intros _.
        destruct (decide (t1 = t)) as [->|Hne'].
        + rewrite Hlt in Hlk. simplify_eq. split; [|by rewrite Hz].
          left. rewrite lookup_insert_eq. by eexists.
        + destruct (Hrest' Hne') as [[[x Hx]|Hr] Hf'].
          * split; [left|done]. exists x.
            rewrite lookup_insert_ne; [done|]. intros Heq. congruence.
          * split; [by right|done]. }
    iModIntro. iApply ("Post" $! zn Vw V''). iFrame "HV'' Hs".
    iSplit; [done|]. iSplit; [done|].
    iAssert (wrote l γ (t + 1)%positive zn Vw) as "$"; [by iExists V''|].
    iFrame "Hacq".
    assert (if decide (AcqRel ⊑ ow) then V'' ⊑ Vw else Vrel ⊑ Vw) as Ho'.
    { destruct (decide (AcqRel ⊑ ow)); [|done].
      destruct (decide (AcqRel ⊑ or)); [by subst|done]. }
    iSplitL; [|by iSplit].
    iExists _, _, _.
    assert (turn_part (rule zn) = 1%Qp) as ->; [by destruct (rule zn)|].
    iFrame "Hat Ha Ht Hb Hf". iPureIntro. split; [done|]. by apply view_join_mono.
  Qed.
End cell.

(** * A count of handles *)

(** The ghost state a library needs to count the handles of a thing that
    is shared, and to know which handle is the last. [count_auth γ o] is
    the count: [None] when no handle is left, and else the sum of the
    parts of the handles and their number. [count_frag γ q] is one handle,
    of part [q]. Neither depends on what a thread has seen. *)
Section count.
  Context `{!cellG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (γ : gname) (q : Qp) (k : positive).

  Definition count_auth γ (o : option (Qp * positive)) : vProp :=
    ⎡own γ (● (o : countUR))⎤.
  Definition count_frag γ q : vProp :=
    ⎡own γ (◯ (Some (q, 1%positive) : countUR))⎤.

  Global Instance count_auth_objective γ o : Objective (count_auth γ o).
  Proof. apply _. Qed.
  Global Instance count_frag_objective γ q : Objective (count_frag γ q).
  Proof. apply _. Qed.

  Lemma count_new : ⊢@{vPropI Σ} |==> ∃ γ,
    count_auth γ (Some (1%Qp, 1%positive)) ∗ count_frag γ 1.
  Proof.
    iMod (own_alloc (● (Some (1%Qp, 1%positive) : countUR) ⋅
                     ◯ (Some (1%Qp, 1%positive) : countUR))) as (γ) "[Ha Hf]".
    { by apply auth_both_valid_discrete. }
    iModIntro. iExists γ. iFrame.
  Qed.

  (** A handle is cut in two: one unit more. *)
  Lemma count_clone γ qo k q :
    count_auth γ (Some (qo, k)) -∗ count_frag γ q ==∗
    count_auth γ (Some (qo, (1 + k)%positive)) ∗
    count_frag γ (q / 2) ∗ count_frag γ (q / 2).
  Proof.
    iIntros "Ha Hf". rewrite /count_auth /count_frag -!embed_sep -!own_op.
    iMod (own_update_2 with "Ha Hf") as "$"; [|done].
    rewrite -auth_frag_op -Some_op -pair_op frac_op Qp.div_2.
    apply auth_update, option_local_update, prod_local_update_2.
    apply (op_local_update_discrete k 1%positive 1%positive). done.
  Qed.

  (** A handle is given up. What is left is the other handles, or none. *)
  Lemma count_drop γ qo k q :
    count_auth γ (Some (qo, k)) -∗ count_frag γ q ==∗
    ∃ o, count_auth γ o ∗
      ⌜match o with
       | None => qo = q ∧ k = 1%positive
       | Some (qf, kf) => qo = (q + qf)%Qp ∧ k = (1 + kf)%positive
       end⌝.
  Proof.
    iIntros "Ha Hf". rewrite /count_auth /count_frag.
    iDestruct (own_valid_2 with "Ha Hf") as %[[o Ho] _]%auth_both_valid_discrete.
    iMod (own_update_2 _ _ _ (● (o : countUR) ⋅ ◯ (ε : countUR)) with "Ha Hf")
      as "[Ha _]".
    { apply auth_update. rewrite Ho. apply: cancel_local_update_unit. }
    iModIntro. iExists o. iFrame "Ha". iPureIntro.
    destruct o as [[qf kf]|].
    - rewrite -Some_op -pair_op in Ho. apply (inj Some) in Ho.
      destruct Ho as [Hq Hk]. simpl in *.
      split; [by apply leibniz_equiv in Hq|by apply leibniz_equiv in Hk].
    - rewrite right_id in Ho. apply (inj Some) in Ho.
      destruct Ho as [Hq Hk]. simpl in *.
      split; [by apply leibniz_equiv in Hq|by apply leibniz_equiv in Hk].
  Qed.

  (** A handle says that the count is not none. *)
  Lemma count_none γ q : count_auth γ None -∗ count_frag γ q -∗ False.
  Proof.
    iIntros "Ha Hf". rewrite /count_auth /count_frag.
    iDestruct (own_valid_2 with "Ha Hf") as %[Hi _]%auth_both_valid_discrete.
    iPureIntro. apply option_included in Hi as [?|(a & b & ? & ? & _)]; done.
  Qed.
End count.

Global Typeclasses Opaque acell seqcell aseen turn wrote count_auth count_frag.
