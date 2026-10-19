(** The base rules of the atomic accesses of several cells.

    An access of [k] cells is one step of the language made of [k] steps of
    ORC11, one for each cell (the step [wide_step] of [lang.v]). Its rule is
    proved over the lemmas of [history.v] used once for each cell: the ghost
    state of the memory goes through the [k] states that the steps of ORC11
    go through. *)
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.

From luminus.gpfsl.base_logic Require Export base_lifting.

Require Import iris.prelude.options.

Local Open Scope Z_scope.

(** * What the steps of ORC11 keep *)

Lemma shift_succ (l : loc) (i : nat) : (l >> 1) >> i = l >> S i.
Proof. by rewrite shift_lblock_assoc. Qed.

Lemma shift_succ_ne (l : loc) (i : nat) : l >> S i ≠ l.
Proof.
  intros Eq. rewrite -{2}(shift_lblock_0 l) in Eq.
  by apply (inj (l >>)) in Eq.
Qed.

(* The last write of a cell is in every cut of it that has a write. *)
Lemma last_stamp_cut (C : cell) ta tm :
  cell_cut ta C ≠ ∅ → last_stamp C tm → last_stamp (cell_cut ta C) tm.
Proof.
  intros NE [[m Hm] MAX]. destruct (map_choose _ NE) as (t0 & m0 & H0).
  apply cell_cut_lookup_Some in H0 as [H0 Le0].
  have ? : (ta ≤ tm)%positive by etrans; [exact Le0|apply MAX; by eexists].
  split.
  - exists m. by apply cell_cut_lookup_Some.
  - intros t' [m' [Ht' _]%cell_cut_lookup_Some]. apply MAX. by eexists.
Qed.

Lemma last_stamp_uncut (C : cell) ta tm :
  last_stamp (cell_cut ta C) tm → last_stamp C tm.
Proof.
  intros [[m [Hm Le]%cell_cut_lookup_Some] MAX]. split; [by eexists|].
  intros t' [m' Ht']. destruct (decide (ta ≤ t')%positive).
  - apply MAX. exists m'. by apply cell_cut_lookup_Some.
  - lia.
Qed.

Lemma last_stamp_exists (C : cell) : C ≠ ∅ → ∃ tm, last_stamp C tm.
Proof.
  intros NE. destruct (gmap_top_nonempty (flip (⊑)) _ NE) as [tm [m Htop]].
  exists tm. split.
  - exists m. by eapply gmap_top_lookup.
  - intros t' [m' Ht']. apply (gmap_top_top _ _ _ _ Htop), elem_of_dom.
    by eexists.
Qed.

Lemma last_stamp_unique (C : cell) t1 t2 :
  last_stamp C t1 → last_stamp C t2 → t1 = t2.
Proof.
  intros [H1 M1] [H2 M2]. apply (anti_symm Pos.le); [by apply M2|by apply M1].
Qed.

Lemma mem_event_step_tview_sqsubseteq σ 𝓥 evt σ' 𝓥' :
  mem_event_step σ 𝓥 evt σ' 𝓥' → 𝓥 ⊑ 𝓥'.
Proof. destruct 1. by eapply machine_step_tview_sqsubseteq. Qed.

Lemma mem_steps_length l σ 𝓥 evts ts σ' 𝓥' :
  mem_steps l σ 𝓥 evts ts σ' 𝓥' → length ts = length evts.
Proof. induction 1; by f_equal/=. Qed.

Lemma read_events_length l o bs : length (read_events l o bs) = length bs.
Proof. revert l. induction bs; intros; by f_equal/=. Qed.
Lemma write_events_length l o bs : length (write_events l o bs) = length bs.
Proof. revert l. induction bs; intros; by f_equal/=. Qed.
Lemma update_events_length l or ow bs ds :
  length ds = length bs → length (update_events l or ow bs ds) = length bs.
Proof.
  revert l ds. induction bs as [|b bs IH]; intros ? [|d ds] ?; simplify_eq/=; [done|].
  f_equal. apply IH. lia.
Qed.

(** * Progress *)

Section progress.
  Implicit Types (σ : state) (𝓥 : threadView) (l : loc).

  (* A load of a cell may read its last write, and leaves the memory. *)
  Lemma read_event_progress σ 𝓥 l o b tm m :
    Relaxed ⊑ o → Wf σ → 𝓥 ∈ σ.(mem) → allocated l σ.(mem) →
    σ.(na) !!w l ⊑ 𝓥.(cur) !!w l →
    last_stamp (σ.(mem) !!c l) tm → σ.(mem) !! (l, tm) = Some m →
    m.(mval) = VVal (LitV b) →
    ∃ 𝓥' 𝓝', mem_event_step σ 𝓥 (event.Read l (VVal (LitV b)) o)
                (mkGB σ.(sc) 𝓝' σ.(mem)) 𝓥' ∧
      𝓥'.(cur) !!w l = Some tm ∧
      (∀ l', 𝓝' !!w l' = σ.(na) !!w l' ∧ 𝓝' !!nr l' = σ.(na) !!nr l').
  Proof.
    intros RLX WF CLOSED ALLOC NA LAST Hm Hv.
    have NE : σ.(mem) !!c l ≠ ∅.
    { intros EMP. rewrite memory_lookup_cell EMP lookup_empty in Hm. done. }
    destruct (read_step_progress l o σ.(mem) 𝓥 σ.(na) CLOSED (global_wf_mem _ WF)
                (global_wf_alloc _ WF) ALLOC NE NA)
      as [DRFR [𝑚 [tr [𝓝2 [EQL [_ [MAX [RS [DRFPS _]]]]]]]]];
      [by intros ->|].
    have IN : 𝑚 ∈ σ.(mem) by destruct RS.
    have Eqt : 𝑚.(mto) = tm.
    { apply (anti_symm Pos.le).
      - apply LAST. rewrite -memory_lookup_cell -EQL. by eexists.
      - apply MAX. by eexists. }
    have Eqm : 𝑚.(mbase) = m.
    { rewrite -EQL -Eqt in Hm. rewrite IN in Hm. by inversion Hm. }
    have ? : 𝓝2 = add_aread_id σ.(na) l tr.
    { inversion DRFPS as [? POST]. subst. rewrite decide_True in POST; [|done].
      by destruct POST. }
    subst 𝓝2. eexists _, _. split; [|split].
    - have EV : event.Read l (VVal (LitV b)) o = event.Read 𝑚.(mloc) 𝑚.(mbase).(mval) o.
      { by rewrite EQL Eqm Hv. }
      rewrite EV.
      have -> : σ.(sc) = sc_post σ.(sc) (event.Read 𝑚.(mloc) 𝑚.(mbase).(mval) o) []
        by rewrite /sc_post.
      econstructor.
      + eapply (PStepR _ _ _ 𝑚 _ _ ∅). exact RS.
      + rewrite /sc_pre. intros ->. destruct RS as [READ _ _].
        rewrite (read_helper_cur_write _ _ _ _ _ _ _ _ READ); [|done].
        rewrite EQL Eqt. apply (closed_view_max_write _ σ.(mem)); [apply WF|].
        intros t' Ht'. apply LAST. by rewrite memory_lookup_cell in Ht'.
      + constructor. by rewrite EQL.
      + constructor. by rewrite EQL.
    - destruct RS as [READ _ _].
      have := read_helper_cur_write _ _ _ _ _ _ _ RLX READ. by rewrite EQL Eqt.
    - intros l'. by rewrite add_aread_id_eqw add_aread_id_eqnr.
  Qed.

  (* A store to a cell may write right after its last write. It changes the
     memory at that cell only. *)
  Lemma write_event_progress σ 𝓥 l o b tm :
    Relaxed ⊑ o → Wf σ → 𝓥 ∈ σ.(mem) → allocated l σ.(mem) →
    σ.(na) !!nr l ⊑ 𝓥.(cur) !!nr l → σ.(na) !!w l ⊑ 𝓥.(cur) !!w l →
    last_stamp (σ.(mem) !!c l) tm →
    ∃ σ' 𝓥', mem_event_step σ 𝓥 (event.Write l (LitV b) o) σ' 𝓥' ∧
      𝓥'.(cur) !!w l = Some (tm + 1)%positive ∧
      (∀ l', l' ≠ l → σ'.(mem) !!c l' = σ.(mem) !!c l') ∧
      (∀ l', σ'.(na) !!w l' = σ.(na) !!w l' ∧ σ'.(na) !!nr l' = σ.(na) !!nr l').
  Proof.
    intros RLX WF CLOSED ALLOC NAR NA [[m Hm] MAX].
    rewrite -memory_lookup_cell in Hm.
    have MAX' : ∀ t' : time, is_Some (σ.(mem) !! (l, t')) → t' ⊑ tm.
    { intros t' Ht'. apply MAX. by rewrite memory_lookup_cell in Ht'. }
    destruct (write_step_addins_progress l o (LitV b) tm m ∅ σ.(mem) 𝓥 σ.(na)
                CLOSED (global_wf_alloc _ WF) ALLOC Hm MAX')
      as [DRFW [𝓥2 [M2 [WRITE [_ DRF]]]]]; [done|done|done|by intros ->|].
    set 𝑚 := mkMsg l (tm + 1) (mkBMes (VVal (LitV b))
                (write_new_mview o l (tm + 1) ∅ 𝓥)).
    eexists _, 𝓥2. split; [|split; [|split]].
    - econstructor.
      + by eapply (PStepW _ _ _ 𝑚).
      + rewrite /sc_pre. intros _ 𝑚' ->%list_elem_of_singleton. simpl.
        by apply (closed_view_max_write_lt _ σ.(mem)); [apply WF|].
      + by eapply (DRFPostW _ 𝑚).
      + by constructor.
    - destruct WRITE as [_ WH]. by rewrite (write_helper_cur_write _ _ _ _ _ _ _ WH).
    - intros l' NE. destruct WRITE as [[MEM _ _ _ _ _] _].
      symmetry. by eapply lookup_mem_addins_old_first_eq.
    - intros l'. simpl. rewrite /write_new_na decide_True; [|done].
      by rewrite add_awrite_id_eqw add_awrite_id_eqnr.
  Qed.

  (* An update of a cell may read its last write and write right after it. *)
  Lemma update_event_progress σ 𝓥 l or ow b d tm m :
    Relaxed ⊑ or → Relaxed ⊑ ow → Wf σ → 𝓥 ∈ σ.(mem) → allocated l σ.(mem) →
    σ.(na) !!nr l ⊑ 𝓥.(cur) !!nr l → σ.(na) !!w l ⊑ 𝓥.(cur) !!w l →
    last_stamp (σ.(mem) !!c l) tm → σ.(mem) !! (l, tm) = Some m →
    m.(mval) = VVal (LitV b) →
    ∃ σ' 𝓥', mem_event_step σ 𝓥 (event.Update l (LitV b) (LitV d) or ow) σ' 𝓥' ∧
      𝓥'.(cur) !!w l = Some (tm + 1)%positive ∧
      (∀ l', l' ≠ l → σ'.(mem) !!c l' = σ.(mem) !!c l') ∧
      (∀ l', σ'.(na) !!w l' = σ.(na) !!w l' ∧ σ'.(na) !!nr l' = σ.(na) !!nr l').
  Proof.
    intros RLXR RLXW WF CLOSED ALLOC NAR NA LAST Hm Hv.
    have NE : σ.(mem) !!c l ≠ ∅.
    { intros EMP. rewrite memory_lookup_cell EMP lookup_empty in Hm. done. }
    have DRFR : drf_pre_read l σ.(na) 𝓥 σ.(mem) or.
    { constructor; [done|by rewrite (decide_True _ _ RLXR)]. }
    have DRFW : drf_pre_write l σ.(na) 𝓥 σ.(mem) ow.
    { constructor; [done..|by rewrite (decide_True _ _ RLXW)]. }
    destruct (read_step_progress l or σ.(mem) 𝓥 σ.(na) CLOSED (global_wf_mem _ WF)
                (global_wf_alloc _ WF) ALLOC NE NA)
      as [_ [𝑚 [tr [𝓝2 [EQL [WFm [MAX [RS [DRFPS _]]]]]]]]];
      [by intros ->|].
    have IN : 𝑚 ∈ σ.(mem) by destruct RS.
    have Eqt : 𝑚.(mto) = tm.
    { apply (anti_symm Pos.le).
      - apply LAST. rewrite -memory_lookup_cell -EQL. by eexists.
      - apply MAX. by eexists. }
    have Eqm : 𝑚.(mbase) = m.
    { rewrite -EQL -Eqt in Hm. rewrite IN in Hm. by inversion Hm. }
    have LE' := read_step_tview_sqsubseteq _ _ _ _ _ _ RS.
    have ? : 𝓝2 = add_aread_id σ.(na) l tr.
    { inversion DRFPS as [? POST]. subst. rewrite decide_True in POST; [|done].
      by destruct POST. }
    subst 𝓝2 l.
    have MAX' : ∀ t' : time, is_Some (σ.(mem) !! (𝑚.(mloc), t')) → t' ⊑ 𝑚.(mto).
    { intros t' Ht'. by apply MAX. }
    destruct (write_step_addins_progress 𝑚.(mloc) ow (LitV d) 𝑚.(mto)
                 𝑚.(mbase) (default ∅ 𝑚.(mbase).(mrel)) σ.(mem)
                 (read_new_tview or 𝑚.(mloc) 𝑚.(mto) tr
                    (default ∅ 𝑚.(mbase).(mrel)) 𝓥)
                 (add_aread_id σ.(na) 𝑚.(mloc) tr)
                 (read_step_closed_tview _ _ _ _ _ _ RS CLOSED (global_wf_mem _ WF))
                 (global_wf_alloc _ WF) ALLOC IN MAX')
      as [DRFWP [𝓥3 [M2 [WRITE [_ DRFPW]]]]].
    - have ? := mem_wf_closed _ (global_wf_mem _ WF) _ _ _ IN.
      by destruct 𝑚.(mbase).(mrel).
    - rewrite add_aread_id_eqnr NAR. by apply view_sqsubseteq, LE'.
    - rewrite add_aread_id_eqw NA. by apply view_sqsubseteq, LE'.
    - by intros ->.
    - set 𝑚2 := mkMsg 𝑚.(mloc) (𝑚.(mto) + 1) (mkBMes (VVal (LitV d))
                  (write_new_mview ow 𝑚.(mloc) (𝑚.(mto) + 1)
                    (default ∅ 𝑚.(mbase).(mrel))
                    (read_new_tview or 𝑚.(mloc) 𝑚.(mto) tr
                      (default ∅ 𝑚.(mbase).(mrel)) 𝓥))).
      eexists _, 𝓥3. split; [|split; [|split]].
      + have EV : event.Update 𝑚.(mloc) (LitV b) (LitV d) or ow =
                  event.Update 𝑚.(mloc) (LitV b) (LitV d) or ow by done.
        econstructor.
        * eapply (PStepU _ _ _ 𝑚 𝑚2); eauto. by rewrite Eqm.
        * rewrite /sc_pre. intros _ 𝑚' ->%list_elem_of_singleton. simpl.
          by apply (closed_view_max_write_lt _ σ.(mem)); [apply WF|].
        * apply (DRFPostU _ 𝑚2).
          inversion DRFPW. subst. constructor. split; [done|].
          inversion DRFPS as [? POSTR]. subst.
          rewrite decide_True in POSTR; [apply POSTR|done].
        * by constructor.
      + destruct WRITE as [_ WH]. rewrite (write_helper_cur_write _ _ _ _ _ _ _ WH).
        by rewrite Eqt.
      + intros l' NE'. destruct WRITE as [[MEM _ _ _ _ _] _].
        symmetry. by eapply lookup_mem_addins_old_first_eq.
      + intros l'. simpl.
        by rewrite add_awrite_id_eqw add_awrite_id_eqnr add_aread_id_eqw add_aread_id_eqnr.
  Qed.

  (** What the cells of an access ask, for its steps to be there. *)
  Definition cell_ready σ 𝓥 l : Prop :=
    allocated l σ.(mem) ∧ σ.(na) !!w l ⊑ 𝓥.(cur) !!w l ∧
    σ.(na) !!nr l ⊑ 𝓥.(cur) !!nr l.

  (* The cell holds the byte [b] in its last write, at [tm]. *)
  Definition last_byte σ l b tm : Prop :=
    last_stamp (σ.(mem) !!c l) tm ∧
    ∃ m, σ.(mem) !! (l, tm) = Some m ∧ m.(mval) = VVal (LitV b).

  Lemma cell_ready_mono σ σ' 𝓥 𝓥' l :
    𝓥 ⊑ 𝓥' → σ'.(mem) !!c l = σ.(mem) !!c l →
    σ'.(na) !!w l = σ.(na) !!w l → σ'.(na) !!nr l = σ.(na) !!nr l →
    cell_ready σ 𝓥 l → cell_ready σ' 𝓥' l.
  Proof.
    intros LE EqM EqW EqR (ALLOC & NA & NAR). split; [|split].
    - intros t m. rewrite memory_lookup_cell EqM -memory_lookup_cell. apply ALLOC.
    - rewrite EqW NA. by apply view_sqsubseteq, LE.
    - rewrite EqR NAR. by apply view_sqsubseteq, LE.
  Qed.

  Lemma last_byte_mono σ σ' l b tm :
    σ'.(mem) !!c l = σ.(mem) !!c l → last_byte σ l b tm → last_byte σ' l b tm.
  Proof.
    intros EqM [LAST [m [Hm Hv]]]. rewrite /last_byte EqM. split; [done|].
    exists m. by rewrite memory_lookup_cell EqM -memory_lookup_cell.
  Qed.

  (* The loads of the bytes [bs] may read the last write of each cell. *)
  Lemma read_events_progress l o bs tms σ 𝓥 :
    Relaxed ⊑ o → Wf σ → 𝓥 ∈ σ.(mem) → length tms = length bs →
    (∀ i b tm, bs !! i = Some b → tms !! i = Some tm →
      cell_ready σ 𝓥 (l >> i) ∧ last_byte σ (l >> i) b tm) →
    ∃ σ' 𝓥', mem_steps l σ 𝓥 (read_events l o bs) tms σ' 𝓥'.
  Proof.
    revert l tms σ 𝓥. induction bs as [|b bs IH]; intros l [|tm tms] σ 𝓥 RLX WF IN LEN HC;
      simplify_eq/=; [by do 2 eexists; constructor|].
    destruct (HC 0%nat b tm) as [(ALLOC & NA & _) [LAST [m [Hm Hv]]]]; [done..|].
    rewrite shift_lblock_0 in ALLOC NA LAST Hm.
    destruct (read_event_progress σ 𝓥 l o b tm m) as (𝓥1 & 𝓝1 & STEP & Ht & EqNA);
      [done..|].
    destruct (mem_event_step_wf _ _ _ _ _ STEP WF IN) as [WF1 IN1].
    destruct (IH (l >> 1) tms (mkGB σ.(sc) 𝓝1 σ.(mem)) 𝓥1) as (σ' & 𝓥' & STEPS);
      [done..|lia| |].
    { intros i b' tm' Hb' Htm'. rewrite shift_succ.
      destruct (HC (S i) b' tm') as [READY LB]; [done..|]. split.
      - eapply cell_ready_mono; [..|exact READY]; [|done|apply EqNA..].
        by eapply mem_event_step_tview_sqsubseteq.
      - by eapply last_byte_mono. }
    eexists _, _. by econstructor.
  Qed.

  (* The stores of the bytes [bs] may write right after the last write of
     each cell. *)
  Lemma write_events_progress l o bs tms σ 𝓥 :
    Relaxed ⊑ o → Wf σ → 𝓥 ∈ σ.(mem) → length tms = length bs →
    (∀ i tm, tms !! i = Some tm →
      cell_ready σ 𝓥 (l >> i) ∧ last_stamp (σ.(mem) !!c (l >> i)) tm) →
    ∃ ts σ' 𝓥', mem_steps l σ 𝓥 (write_events l o bs) ts σ' 𝓥' ∧
      Forall2 (λ tm t, Z.pos t = Z.pos tm + 1) tms ts.
  Proof.
    revert l tms σ 𝓥. induction bs as [|b bs IH]; intros l [|tm tms] σ 𝓥 RLX WF IN LEN HC;
      simplify_eq/=; [by do 3 eexists; split; constructor|].
    destruct (HC 0%nat tm) as [(ALLOC & NA & NAR) LAST]; [done|].
    rewrite shift_lblock_0 in ALLOC NA NAR LAST.
    destruct (write_event_progress σ 𝓥 l o b tm)
      as (σ1 & 𝓥1 & STEP & Ht & EqM & EqNA); [done..|].
    destruct (mem_event_step_wf _ _ _ _ _ STEP WF IN) as [WF1 IN1].
    destruct (IH (l >> 1) tms σ1 𝓥1) as (ts & σ' & 𝓥' & STEPS & TS);
      [done..|lia| |].
    { intros i tm' Htm'. rewrite shift_succ.
      destruct (HC (S i) tm') as [READY LAST']; [done|].
      have EqM' := EqM _ (shift_succ_ne l i). split.
      - eapply cell_ready_mono; [..|exact READY]; [|done|apply EqNA..].
        by eapply mem_event_step_tview_sqsubseteq.
      - by rewrite EqM'. }
    eexists _, _, _. split; [by econstructor|]. constructor; [lia|done].
  Qed.

  (* The updates of the bytes [bs] to the bytes [ds] may read the last write
     of each cell and write right after it. *)
  Lemma update_events_progress l or ow bs ds tms σ 𝓥 :
    Relaxed ⊑ or → Relaxed ⊑ ow → Wf σ → 𝓥 ∈ σ.(mem) →
    length tms = length bs → length ds = length bs →
    (∀ i b tm, bs !! i = Some b → tms !! i = Some tm →
      cell_ready σ 𝓥 (l >> i) ∧ last_byte σ (l >> i) b tm) →
    ∃ ts σ' 𝓥', mem_steps l σ 𝓥 (update_events l or ow bs ds) ts σ' 𝓥' ∧
      Forall2 (λ tm t, Z.pos t = Z.pos tm + 1) tms ts.
  Proof.
    revert l tms ds σ 𝓥.
    induction bs as [|b bs IH]; intros l [|tm tms] [|d ds] σ 𝓥 RLXR RLXW WF IN LEN LEN' HC;
      simplify_eq/=; [by do 3 eexists; split; constructor|].
    destruct (HC 0%nat b tm) as [(ALLOC & NA & NAR) [LAST [m [Hm Hv]]]]; [done..|].
    rewrite shift_lblock_0 in ALLOC NA NAR LAST Hm.
    destruct (update_event_progress σ 𝓥 l or ow b d tm m)
      as (σ1 & 𝓥1 & STEP & Ht & EqM & EqNA); [done..|].
    destruct (mem_event_step_wf _ _ _ _ _ STEP WF IN) as [WF1 IN1].
    destruct (IH (l >> 1) tms ds σ1 𝓥1) as (ts & σ' & 𝓥' & STEPS & TS);
      [done..|lia|lia| |].
    { intros i b' tm' Hb' Htm'. rewrite shift_succ.
      destruct (HC (S i) b' tm') as [READY LB]; [done..|].
      have EqM' := EqM _ (shift_succ_ne l i). split.
      - eapply cell_ready_mono; [..|exact READY]; [|done|apply EqNA..].
        by eapply mem_event_step_tview_sqsubseteq.
      - by eapply last_byte_mono. }
    eexists _, _, _. split; [by econstructor|]. constructor; [lia|done].
  Qed.

  (* Where each cell is at its last write, the cells agree there. *)
  Lemma cells_agree_last M l tms :
    (∀ i tm, tms !! i = Some tm → last_stamp (M !!c (l >> i)) tm) →
    cells_agree M l tms 0.
  Proof.
    intros LAST i tm Htm. split; [by apply LAST|].
    intros tm0 d Htm0 Hd. have -> : d = 0 by lia.
    destruct (LAST _ _ Htm) as [[m Hm] _].
    destruct (LAST _ _ Htm0) as [[m0 Hm0] _]. rewrite shift_lblock_0 in Hm0.
    split; intros _; eexists; (split; [|by eexists]); lia.
  Qed.

  (* Right after the last write of each cell, the cells agree on nothing. *)
  Lemma cells_agree_above M l tms :
    (∀ i tm, tms !! i = Some tm → last_stamp (M !!c (l >> i)) tm) →
    cells_agree M l tms 1.
  Proof. intros LAST i tm Htm. split; [by apply LAST|]. intros ???. lia. Qed.

  Lemma word_bytes_length k w bs : word_bytes k w = Some bs → length bs = k.
  Proof.
    destruct w; simpl; intros H; simplify_eq; try case_decide; simplify_eq;
      by rewrite ?length_fmap ?length_seq.
  Qed.

  Lemma bytes_word_number bs z : bytes_number bs = Some z → bytes_word bs = Some (LitInt z).
  Proof. rewrite /bytes_word. by intros ->. Qed.

  Lemma wide_load_progress k o l bs tms z σ 𝓥 :
    (0 < k)%nat → Relaxed ⊑ o → Wf σ → 𝓥 ∈ σ.(mem) →
    length bs = k → length tms = k → bytes_number bs = Some z →
    (∀ i b tm, bs !! i = Some b → tms !! i = Some tm →
      cell_ready σ 𝓥 (l >> i) ∧ last_byte σ (l >> i) b tm) →
    nopro_lang.mem_reducible (LoadN k o #l at 𝓥)%E σ.
  Proof.
    intros Hk RLX WF IN LB LT Hz HC.
    destruct (read_events_progress l o bs tms σ 𝓥) as (σ' & 𝓥' & STEPS);
      [done..|lia|done|].
    eexists [], _, σ', []. econstructor.
    eapply (WideLoadS _ _ k o l bs (LitInt z) tms 0 tms); [done..| |done| |by apply bytes_word_number].
    - apply cells_agree_last. intros i tm Htm.
      destruct (lookup_lt_is_Some_2 bs i) as [b Hb]; [apply lookup_lt_Some in Htm; lia|].
      by destruct (HC _ _ _ Hb Htm) as [_ [? _]].
    - apply Forall2_same_length_lookup. split; [done|]. intros ?????; simplify_eq; lia.
  Qed.

  Lemma wide_store_progress k o l w bs tms σ 𝓥 :
    (0 < k)%nat → Relaxed ⊑ o → Wf σ → 𝓥 ∈ σ.(mem) →
    word_bytes k w = Some bs → length tms = k →
    (∀ i tm, tms !! i = Some tm →
      cell_ready σ 𝓥 (l >> i) ∧ last_stamp (σ.(mem) !!c (l >> i)) tm) →
    nopro_lang.mem_reducible (StoreN k o #l #w at 𝓥)%E σ.
  Proof.
    intros Hk RLX WF IN Hw LT HC.
    have LB : length bs = k by eapply word_bytes_length.
    destruct (write_events_progress l o bs tms σ 𝓥) as (ts & σ' & 𝓥' & STEPS & TS);
      [done..|lia|done|].
    eexists [], _, σ', []. econstructor.
    eapply (WideStoreS _ _ k o l w bs tms 1 ts); [done..| |done|done].
    apply cells_agree_above. intros i tm Htm. by destruct (HC _ _ Htm).
  Qed.

  Lemma wide_cas_progress k orf or ow l (e : Z) d bs ds tms z σ 𝓥 :
    (0 < k)%nat → Relaxed ⊑ orf → Relaxed ⊑ or → Relaxed ⊑ ow → Wf σ → 𝓥 ∈ σ.(mem) →
    length bs = k → length tms = k → bytes_number bs = Some z →
    word_bytes k d = Some ds →
    (∀ i b tm, bs !! i = Some b → tms !! i = Some tm →
      cell_ready σ 𝓥 (l >> i) ∧ last_byte σ (l >> i) b tm) →
    nopro_lang.mem_reducible (CasN k #l #e #d orf or ow at 𝓥)%E σ.
  Proof.
    intros Hk RLXF RLXR RLXW WF IN LB LT Hz Hd HC.
    have LD : length ds = k by eapply word_bytes_length.
    have LAST : ∀ i tm, tms !! i = Some tm → last_stamp (σ.(mem) !!c (l >> i)) tm.
    { intros i tm Htm.
      destruct (lookup_lt_is_Some_2 bs i) as [b Hb]; [apply lookup_lt_Some in Htm; lia|].
      by destruct (HC _ _ _ Hb Htm) as [_ [? _]]. }
    destruct (decide (e = z)) as [<-|NE].
    - destruct (update_events_progress l or ow bs ds tms σ 𝓥)
        as (ts & σ' & 𝓥' & STEPS & TS); [done..|lia|lia|done|].
      eexists [], _, σ', []. econstructor.
      eapply (WideCasSucS _ _ k orf or ow l _ d bs ds _ tms 0 ts); [done..| |done| | |].
      + by apply cells_agree_last.
      + eapply Forall2_impl; [exact TS|]. intros ?? ->. lia.
      + by apply bytes_word_number.
      + constructor.
    - destruct (read_events_progress l orf bs tms σ 𝓥) as (σ' & 𝓥' & STEPS);
        [done..|lia|done|].
      eexists [], _, σ', []. econstructor.
      eapply (WideCasFailS _ _ k orf or ow l _ d bs ds _ tms 0 tms); [done..| | | | | |].
      + intros i Hi. destruct (lookup_lt_is_Some_2 tms i) as [tm Htm]; [lia|].
        destruct (lookup_lt_is_Some_2 bs i) as [b Hb]; [lia|].
        destruct (HC _ _ _ Hb Htm) as [(_ & NA & NAR) _].
        constructor; [done|done|by rewrite decide_True].
      + by apply cells_agree_last.
      + done.
      + apply Forall2_same_length_lookup. split; [done|]. intros ?????; simplify_eq; lia.
      + by apply bytes_word_number.
      + by constructor.
  Qed.

  Lemma wide_rmw_progress k op or ow l (z2 : Z) bs tms z σ 𝓥 :
    (0 < k)%nat → Relaxed ⊑ or → Relaxed ⊑ ow → Wf σ → 𝓥 ∈ σ.(mem) →
    length bs = k → length tms = k → bytes_number bs = Some z →
    (∀ x, is_Some (rmw_eval op x z2)) →
    (∀ i b tm, bs !! i = Some b → tms !! i = Some tm →
      cell_ready σ 𝓥 (l >> i) ∧ last_byte σ (l >> i) b tm) →
    nopro_lang.mem_reducible (RmwN k op #l #z2 or ow at 𝓥)%E σ.
  Proof.
    intros Hk RLXR RLXW WF IN LB LT Hz OP HC.
    destruct (OP z) as [zn Hzn].
    set ds := (λ j, LitInt (byte_of zn j)) <$> seq 0 k.
    have LD : length ds = k by rewrite length_fmap length_seq.
    have LAST : ∀ i tm, tms !! i = Some tm → last_stamp (σ.(mem) !!c (l >> i)) tm.
    { intros i tm Htm.
      destruct (lookup_lt_is_Some_2 bs i) as [b Hb]; [apply lookup_lt_Some in Htm; lia|].
      by destruct (HC _ _ _ Hb Htm) as [_ [? _]]. }
    destruct (update_events_progress l or ow bs ds tms σ 𝓥)
      as (ts & σ' & 𝓥' & STEPS & TS); [done..|lia|lia|done|].
    eexists [], _, σ', []. econstructor.
    eapply (WideRmwS _ _ k op or ow l z2 bs ds z zn tms 0 ts); [done..| | |].
    - by apply cells_agree_last.
    - done.
    - eapply Forall2_impl; [exact TS|]. intros ?? ->. lia.
  Qed.
End progress.

(** A list of choices, one for each element of a list. *)
Lemma list_choice {A B} (xs : list A) (P : nat → A → B → Prop) :
  (∀ i x, xs !! i = Some x → ∃ y, P i x y) →
  ∃ ys, length ys = length xs ∧ ∀ i x y, xs !! i = Some x → ys !! i = Some y → P i x y.
Proof.
  revert P. induction xs as [|x xs IH]; intros P HP; [by exists []|].
  destruct (HP 0%nat x) as [y Hy]; [done|].
  destruct (IH (λ i, P (S i))) as (ys & LEN & Hys); [intros i x' Hx'; by apply (HP (S i))|].
  exists (y :: ys). split; [by rewrite /= LEN|].
  intros [|i] x' y'; simpl; [by intros [= <-] [= <-]|]. apply Hys.
Qed.

(** * The ghost state of the cells of an access *)

(* What the logic owns of one cell of an access: its history and the parts
   of the race detector. *)
Record wcell := WCell {
  wc_hist : cell; wc_ar : time_ids; wc_aw : time_ids; wc_nr : time_ids
}.

Definition wc_read (c : wcell) (tr : time_id) : wcell :=
  WCell c.(wc_hist) (c.(wc_ar) ∪ {[tr]}) c.(wc_aw) c.(wc_nr).
Definition wc_write (c : wcell) (t : time) (m : baseMessage) : wcell :=
  WCell (<[t := m]> c.(wc_hist)) c.(wc_ar) (c.(wc_aw) ∪ {[t]}) c.(wc_nr).
Definition wc_update (c : wcell) (tr : time_id) (t : time) (m : baseMessage) : wcell :=
  WCell (<[t := m]> c.(wc_hist)) (c.(wc_ar) ∪ {[tr]}) (c.(wc_aw) ∪ {[t]}) c.(wc_nr).

Section wide_lifting.
  Context `{!noprolG Σ}.
  Implicit Types (σ : state) (𝓥 : threadView) (l : loc) (cs : list wcell).

  Definition wcell_own l (c : wcell) : iProp Σ :=
    hist l 1 c.(wc_hist) ∗ atread l 1 c.(wc_ar) ∗ atwrite l 1 c.(wc_aw) ∗
    naread l 1 c.(wc_nr).

  Lemma wcells_shift (P : loc → wcell → iProp Σ) l cs :
    ([∗ list] i ↦ c ∈ cs, P (l >> S i) c) ⊣⊢
    ([∗ list] i ↦ c ∈ cs, P ((l >> 1) >> i) c).
  Proof. apply big_sepL_proper. intros i c _. by rewrite shift_succ. Qed.

  (* What the ghost state of the cells says of the state of the machine. *)
  Lemma hist_ctx_wcells σ 𝓥 l cs :
    hist_ctx σ -∗ ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) c) -∗
    ⌜∀ i c, cs !! i = Some c →
      (alloc_local (l >> i) c.(wc_hist) 𝓥.(cur) →
       na_local (l >> i) c.(wc_nr) 𝓥.(cur) → cell_ready σ 𝓥 (l >> i)) ∧
      good_hist c.(wc_hist) ∧
      ∃ ta, c.(wc_hist) = cell_cut ta (σ.(mem) !!c (l >> i)) ∧ c.(wc_hist) ≠ ∅⌝.
  Proof.
    iIntros "Hσ Hcs".
    iAssert (∀ i c, ⌜cs !! i = Some c⌝ → ⌜(alloc_local (l >> i) c.(wc_hist) 𝓥.(cur) →
       na_local (l >> i) c.(wc_nr) 𝓥.(cur) → cell_ready σ 𝓥 (l >> i)) ∧
      good_hist c.(wc_hist) ∧
      ∃ ta, c.(wc_hist) = cell_cut ta (σ.(mem) !!c (l >> i)) ∧ c.(wc_hist) ≠ ∅⌝)%I
      with "[-]" as %H; [|done].
    iIntros (i c Hi).
    iDestruct (big_sepL_lookup_acc with "Hcs") as "[(Hh & _ & _ & Hn) _]"; [done|].
    iDestruct (hist_ctx_hist_allocated with "Hσ Hh") as %ALLOC.
    iDestruct (hist_ctx_hist_good with "Hσ Hh") as %GOOD.
    iDestruct (hist_ctx_hist_cut with "Hσ Hh") as %(Vc & _ & ta & _ & CUT & _ & _ & _ & NE).
    iDestruct (hist_ctx_naread_eq with "Hσ Hn") as %EqNR.
    iAssert (⌜alloc_local (l >> i) c.(wc_hist) 𝓥.(cur) →
              σ.(na) !!w (l >> i) ⊑ 𝓥.(cur) !!w (l >> i)⌝)%I as %NA.
    { iIntros (AL). by iApply (hist_ctx_alloc_local_drf with "Hσ Hh"). }
    iPureIntro. split; [|split; [done|by exists ta]].
    intros AL NL. split; [done|]. split; [by apply NA|]. by rewrite EqNR.
  Qed.

  (** The ghost state through the loads of the cells, one after the other. *)
  Lemma hist_ctx_read_events l o bs ts cs σ 𝓥 σ' 𝓥' :
    Relaxed ⊑ o → length cs = length bs → Wf σ → 𝓥 ∈ σ.(mem) →
    mem_steps l σ 𝓥 (read_events l o bs) ts σ' 𝓥' →
    (∀ i c, cs !! i = Some c → alloc_local (l >> i) c.(wc_hist) 𝓥.(cur)) →
    hist_ctx σ -∗ seen 𝓥 -∗ ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) c) ==∗
    ∃ trs : list time_id, hist_ctx σ' ∗ seen 𝓥' ∗
      ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) (wc_read c (trs !!! i))) ∗
      ⌜σ'.(mem) = σ.(mem) ∧ σ'.(sc) = σ.(sc) ∧ 𝓥 ⊑ 𝓥' ∧
       ∀ i c b t, cs !! i = Some c → bs !! i = Some b → ts !! i = Some t →
         ∃ m 𝓥i 𝓥i', c.(wc_hist) !! t = Some m ∧ m.(mval) = VVal (LitV b) ∧
           𝓥 ⊑ 𝓥i ∧ 𝓥i' ⊑ 𝓥' ∧
           read_helper 𝓥i o (l >> i) t (trs !!! i) (default ∅ m.(mrel)) 𝓥i' ∧
           (o = SeqCst → σ.(sc) !!w (l >> i) ⊑ Some t)⌝.
  Proof.
    revert l cs ts σ 𝓥.
    induction bs as [|b bs IH]; intros l cs ts σ 𝓥 RLX LEN WF IN STEPS AL;
      iIntros "Hσ Hs Hcs".
    { destruct cs; [|done]. inversion STEPS; subst. iModIntro. iExists [].
      iFrame. iPureIntro. split_and!; [done..|]. by intros []. }
    destruct cs as [|c cs]; [done|]. simpl in LEN.
    inversion STEPS as [|l0 σ0 𝓥0 evt evts t ts' σ1 𝓥1 σ2 𝓥2 STEP Ht STEPS'];
      subst.
    have [WF1 IN1] := mem_event_step_wf _ _ _ _ _ STEP WF IN.
    have LE1 := mem_event_step_tview_sqsubseteq _ _ _ _ _ STEP.
    have LE' := mem_steps_tview_sqsubseteq _ _ _ _ _ _ _ STEPS'.
    rewrite big_sepL_cons shift_lblock_0.
    iDestruct "Hcs" as "[(Hh & Har & Haw & Hnr) Hcs]".
    inversion STEP as [ot 𝑚s 𝓥1' M1 𝓢1 𝓝1 PStep SCPre DRFPost DRFPre]; subst.
    assert (∃ tr, ot = Some tr ∧ 𝑚s = []) as (tr & -> & ->)
      by (inversion DRFPost; eauto).
    have ? : 𝓢1 = σ.(sc) by inversion PStep.
    have ? : M1 = σ.(mem) by inversion PStep.
    subst 𝓢1 M1.
    iDestruct (hist_ctx_read with "Hσ Hh") as "#VS".
    iDestruct ("VS" $! (mkGB σ.(sc) 𝓝1 σ.(mem)) 𝓥 𝓥1 _ o 1%Qp tr c.(wc_ar)
      with "[%] [Har]") as "[%FACTS VS']".
    { split; [done|]. split; [done|]. split; [|done].
      have := AL 0%nat c eq_refl. by rewrite shift_lblock_0. }
    { by rewrite decide_True. }
    destruct FACTS as (_ & GOOD & t0 & m & Hm & Hv & RH & _).
    have ? : t0 = t.
    { have := read_helper_cur_write _ _ _ _ _ _ _ RLX RH. rewrite Ht. by intros [=]. }
    subst t0.
    iMod ("VS'" with "Hσ") as "(Hσ & Hs1 & Har)". rewrite decide_True; [|done].
    have AL' : ∀ i c', cs !! i = Some c' →
      alloc_local ((l >> 1) >> i) c'.(wc_hist) 𝓥1.(cur).
    { intros i c' Hc'. eapply alloc_local_mono; [done|apply LE1|].
      rewrite shift_succ. by apply (AL (S i)). }
    iMod (IH (l >> 1) cs ts' _ 𝓥1 RLX ltac:(lia) WF1 IN1 STEPS' AL'
      with "Hσ Hs1 [Hcs]") as (trs) "(Hσ' & Hs' & Hcs & %F)".
    { by rewrite -wcells_shift. }
    destruct F as (EqM & EqSC & LE'' & F).
    iModIntro. iExists (tr :: trs). iFrame "Hσ' Hs'".
    iSplitL.
    { rewrite big_sepL_cons shift_lblock_0. iSplitR "Hcs".
      { rewrite /wcell_own /=. iFrame. }
      iApply (big_sepL_mono with "Hcs"). intros k y _. by rewrite /= shift_succ. }
    iPureIntro. split; [done|]. split; [done|]. split; [by etrans|].
    intros [|i] c' b' t'; simpl.
    - intros [= <-] [= <-] [= <-]. exists m, 𝓥, 𝓥1. rewrite shift_lblock_0.
      split_and!; [done..|]. intros ->. have := SCPre eq_refl. by rewrite Ht.
    - intros Hc Hb Ht'.
      destruct (F i c' b' t' Hc Hb Ht') as (m' & 𝓥i & 𝓥i' & Hm' & Hv' & LEi & LEi' & RH' & SC').
      exists m', 𝓥i, 𝓥i'. rewrite -shift_succ.
      split_and!; [done|done|by etrans|done|done|]. exact SC'.
  Qed.

  (** The ghost state through the stores to the cells, one after the other. *)
  Lemma hist_ctx_write_events l o bs ts cs σ 𝓥 σ' 𝓥' :
    Relaxed ⊑ o → length cs = length bs → Wf σ → 𝓥 ∈ σ.(mem) →
    mem_steps l σ 𝓥 (write_events l o bs) ts σ' 𝓥' →
    (∀ i c, cs !! i = Some c → alloc_local (l >> i) c.(wc_hist) 𝓥.(cur)) →
    hist_ctx σ -∗ seen 𝓥 -∗ ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) c) ==∗
    ∃ ms : list baseMessage, hist_ctx σ' ∗ seen 𝓥' ∗
      ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) (wc_write c (ts !!! i) (ms !!! i))) ∗
      ⌜length ms = length cs ∧ σ.(sc) ⊑ σ'.(sc) ∧ 𝓥 ⊑ 𝓥' ∧
       ∀ i c b t m, cs !! i = Some c → bs !! i = Some b → ts !! i = Some t →
         ms !! i = Some m →
         ∃ 𝓥i 𝓥i', c.(wc_hist) !! t = None ∧ m.(mval) = VVal (LitV b) ∧
           cell_addins t m c.(wc_hist) (<[t := m]> c.(wc_hist)) ∧
           𝓥 ⊑ 𝓥i ∧ 𝓥i' ⊑ 𝓥' ∧ (S i = length cs → 𝓥i' = 𝓥') ∧
           write_helper 𝓥i o (l >> i) t ∅ m.(mrel) 𝓥i' ∧
           (o = SeqCst →
            σ.(sc) !!w (l >> i) ⊏ Some t ∧ Some t ⊑ σ'.(sc) !!w (l >> i))⌝.
  Proof.
    revert l cs ts σ 𝓥.
    induction bs as [|b bs IH]; intros l cs ts σ 𝓥 RLX LEN WF IN STEPS AL;
      iIntros "Hσ Hs Hcs".
    { destruct cs; [|done]. inversion STEPS; subst. iModIntro. iExists [].
      iFrame. iPureIntro. split_and!; [done..|]. by intros []. }
    destruct cs as [|c cs]; [done|]. simpl in LEN.
    inversion STEPS as [|l0 σ0 𝓥0 evt evts t ts' σ1 𝓥1 σ2 𝓥2 STEP Ht STEPS'];
      subst.
    have [WF1 IN1] := mem_event_step_wf _ _ _ _ _ STEP WF IN.
    have LE1 := mem_event_step_tview_sqsubseteq _ _ _ _ _ STEP.
    have LE' := mem_steps_tview_sqsubseteq _ _ _ _ _ _ _ STEPS'.
    rewrite big_sepL_cons shift_lblock_0.
    iDestruct "Hcs" as "[(Hh & Har & Haw & Hnr) Hcs]".
    inversion STEP as [ot 𝑚s 𝓥1' M1 𝓢1 𝓝1 PStep SCPre DRFPost DRFPre]; subst.
    assert (∃ 𝑚, ot = None ∧ 𝑚s = [𝑚]) as (𝑚 & -> & ->)
      by (inversion DRFPost; eauto).
    have ? : 𝓢1 = σ.(sc) by inversion PStep.
    subst 𝓢1.
    have EqL : 𝑚.(mloc) = l by inversion PStep.
    have DRFW : drf_pre_write l σ.(na) 𝓥 σ.(mem) o by inversion DRFPre.
    have DRFP : drf_post_write l 𝑚.(mto) o σ.(na) 𝓝1.
    { inversion DRFPost; subst; done. }
    have SC1 : σ.(sc) ⊑ sc_post σ.(sc) (event.Write l (LitV b) o) [𝑚]
      by apply sc_post_sqsubseteq.
    iDestruct (hist_ctx_write with "Hσ Hh") as "#VS".
    iDestruct ("VS" $! (mkGB σ.(sc) 𝓝1 M1) 𝓥 𝓥1 𝑚 (LitV b) o c.(wc_aw)
      with "[%] Haw") as (C' t0) "[%FACTS VS']".
    { split_and!; [done..| |done|done].
      have := AL 0%nat c eq_refl. by rewrite shift_lblock_0. }
    destruct FACTS as (_ & m & EqC' & Hfresh & Hv & ADD & _ & WH).
    rewrite decide_True in EqC'; [|done]. rewrite decide_True in ADD; [|done].
    have Eqt0 : t0 = t.
    { have := write_helper_cur_write _ _ _ _ _ _ _ WH. rewrite Ht. by intros [=]. }
    have Eqt : 𝑚.(mto) = t.
    { inversion PStep; subst.
      rename select (write_step _ _ _ _ _ _ _) into WRITE. destruct WRITE as [_ WH']. have := write_helper_cur_write _ _ _ _ _ _ _ WH'.
      rewrite Ht. by intros [=]. }
    subst t0 C'.
    iMod ("VS'" with "Hσ Hh") as "(Hσ & Hh & Haw & Hs1)". rewrite decide_True; [|done].
    iMod (hist_ctx_sc_post σ.(sc) 𝓝1 M1 (event.Write l (LitV b) o) [𝑚] with "Hσ")
      as "[Hσ _]"; [by destruct WF1|].
    have AL' : ∀ i c', cs !! i = Some c' →
      alloc_local ((l >> 1) >> i) c'.(wc_hist) 𝓥1.(cur).
    { intros i c' Hc'. eapply alloc_local_mono; [done|apply LE1|].
      rewrite shift_succ. by apply (AL (S i)). }
    iMod (IH (l >> 1) cs ts' _ 𝓥1 RLX ltac:(lia) WF1 IN1 STEPS' AL'
      with "Hσ Hs1 [Hcs]") as (ms) "(Hσ' & Hs' & Hcs & %F)".
    { by rewrite -wcells_shift. }
    destruct F as (LENm & SC' & LE'' & F).
    iModIntro. iExists (m :: ms). iFrame "Hσ' Hs'".
    iSplitL.
    { rewrite big_sepL_cons shift_lblock_0. iSplitR "Hcs".
      { rewrite /wcell_own /=. iFrame. }
      iApply (big_sepL_mono with "Hcs"). intros k y _. by rewrite /= shift_succ. }
    iPureIntro. split; [by rewrite /= LENm|]. split; [by etrans|].
    split; [by etrans|].
    intros [|i] c' b' t' m'; simpl.
    - intros [= <-] [= <-] [= <-] [= <-]. exists 𝓥, 𝓥1. rewrite shift_lblock_0.
      split_and!; [done|done|done|done|done| |done|].
      { intros [= Hl]. destruct cs; [|done]. destruct bs; [|done].
        by inversion STEPS'. }
      intros ->. split.
      + rewrite -Eqt. apply SCPre; [done|]. by apply list_elem_of_singleton.
      + etrans; [|by apply view_sqsubseteq_write, SC'].
        assert (sc_post σ.(sc) (event.Write l (LitV b) SeqCst) [𝑚] =
                σ.(sc) ⊔ {[l := [{ 𝑚.(mto), ∅, ∅, ∅ }] ]}) as ->.
        { rewrite /sc_post /sc_write_view /=. by rewrite ?decide_True. }
        rewrite Eqt. apply sc_write_view_lookup.
    - intros Hc Hb Ht' Hm'.
      destruct (F i c' b' t' m' Hc Hb Ht' Hm')
        as (𝓥i & 𝓥i' & Hfr & Hv' & ADD' & LEi & LEi' & LST & WH' & SC2).
      exists 𝓥i, 𝓥i'. rewrite -shift_succ.
      split_and!; [done|done|done|by etrans|done| |done|].
      { intros [= ?]. by apply LST. }
      intros Ho. destruct (SC2 Ho) as [SCa SCb]. split; [|done].
      eapply strict_trans_r; [|exact SCa]. by apply view_sqsubseteq_write.
  Qed.

  (** The ghost state through the updates of the cells, one after the other. *)
  Lemma hist_ctx_update_events l or ow bs ds ts cs σ 𝓥 σ' 𝓥' :
    Relaxed ⊑ or → Relaxed ⊑ ow → length cs = length bs → length ds = length bs →
    Wf σ → 𝓥 ∈ σ.(mem) →
    mem_steps l σ 𝓥 (update_events l or ow bs ds) ts σ' 𝓥' →
    (∀ i c, cs !! i = Some c → alloc_local (l >> i) c.(wc_hist) 𝓥.(cur)) →
    hist_ctx σ -∗ seen 𝓥 -∗ ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) c) ==∗
    ∃ (trs : list time_id) (ms : list baseMessage), hist_ctx σ' ∗ seen 𝓥' ∗
      ([∗ list] i ↦ c ∈ cs,
        wcell_own (l >> i) (wc_update c (trs !!! i) (ts !!! i) (ms !!! i))) ∗
      ⌜length ms = length cs ∧ σ.(sc) ⊑ σ'.(sc) ∧ 𝓥 ⊑ 𝓥' ∧
       ∀ i c b d t m, cs !! i = Some c → bs !! i = Some b → ds !! i = Some d →
         ts !! i = Some t → ms !! i = Some m →
         ∃ t' m' 𝓥i 𝓥x 𝓥i', t = (t' + 1)%positive ∧
           c.(wc_hist) !! t' = Some m' ∧ m'.(mval) = VVal (LitV b) ∧
           c.(wc_hist) !! t = None ∧ m.(mval) = VVal (LitV d) ∧
           cell_addins t m c.(wc_hist) (<[t := m]> c.(wc_hist)) ∧
           𝓥 ⊑ 𝓥i ∧ 𝓥i' ⊑ 𝓥' ∧ (S i = length cs → 𝓥i' = 𝓥') ∧
           read_helper 𝓥i or (l >> i) t' (trs !!! i) (default ∅ m'.(mrel)) 𝓥x ∧
           write_helper 𝓥x ow (l >> i) t (default ∅ m'.(mrel)) m.(mrel) 𝓥i' ∧
           ((or = SeqCst ∨ ow = SeqCst) → σ.(sc) !!w (l >> i) ⊏ Some t) ∧
           (ow = SeqCst → Some t ⊑ σ'.(sc) !!w (l >> i))⌝.
  Proof.
    revert l cs ds ts σ 𝓥.
    induction bs as [|b bs IH]; intros l cs ds ts σ 𝓥 RLXR RLXW LEN LEN' WF IN STEPS AL;
      iIntros "Hσ Hs Hcs".
    { destruct cs; [|done]. inversion STEPS; subst. iModIntro. iExists [], [].
      iFrame. iPureIntro. split_and!; [done..|]. by intros []. }
    destruct cs as [|c cs]; [done|]. destruct ds as [|d ds]; [done|].
    simpl in LEN, LEN'.
    inversion STEPS as [|l0 σ0 𝓥0 evt evts t ts' σ1 𝓥1 σ2 𝓥2 STEP Ht STEPS'];
      subst.
    have [WF1 IN1] := mem_event_step_wf _ _ _ _ _ STEP WF IN.
    have LE1 := mem_event_step_tview_sqsubseteq _ _ _ _ _ STEP.
    have LE' := mem_steps_tview_sqsubseteq _ _ _ _ _ _ _ STEPS'.
    rewrite big_sepL_cons shift_lblock_0.
    iDestruct "Hcs" as "[(Hh & Har & Haw & Hnr) Hcs]".
    inversion STEP as [ot 𝑚s 𝓥1' M1 𝓢1 𝓝1 PStep SCPre DRFPost DRFPre]; subst.
    assert (∃ tr 𝑚, ot = Some tr ∧ 𝑚s = [𝑚]) as (tr & 𝑚 & -> & ->)
      by (inversion DRFPost; eauto).
    have ? : 𝓢1 = σ.(sc) by inversion PStep.
    subst 𝓢1.
    have EqL : 𝑚.(mloc) = l by inversion PStep.
    have SC1 : σ.(sc) ⊑ sc_post σ.(sc) (event.Update l (LitV b) (LitV d) or ow) [𝑚]
      by apply sc_post_sqsubseteq.
    iDestruct (hist_ctx_cas with "Hσ Hh") as "#VS".
    iDestruct ("VS" $! (mkGB σ.(sc) 𝓝1 M1) 𝓥 𝓥1 b (LitV d) or ow 1%Qp tr 𝑚
      c.(wc_ar) c.(wc_aw) with "[%] Har Haw") as (C') "[%FACTS VS']".
    { split_and!; [done..| |done|done|done|done].
      have := AL 0%nat c eq_refl. by rewrite shift_lblock_0. }
    destruct FACTS as (_ & t' & m' & 𝓥x & Hm' & Hv' & LEx & LEx' & RH & m & EqC'
      & Eqt & Hfresh & Hv & _ & _ & _ & _ & _ & ADD & _ & _ & WH).
    have Eqt' : 𝑚.(mto) = t.
    { have := write_helper_cur_write _ _ _ _ _ _ _ WH. rewrite Ht. by intros [=]. }
    subst C'.
    iMod ("VS'" with "Hσ Hh") as "(Hσ & Hh & Har & Haw & Hs1)".
    iMod (hist_ctx_sc_post σ.(sc) 𝓝1 M1 (event.Update l (LitV b) (LitV d) or ow) [𝑚]
      with "Hσ") as "[Hσ _]"; [by destruct WF1|].
    have AL' : ∀ i c', cs !! i = Some c' →
      alloc_local ((l >> 1) >> i) c'.(wc_hist) 𝓥1.(cur).
    { intros i c' Hc'. eapply alloc_local_mono; [done|apply LE1|].
      rewrite shift_succ. by apply (AL (S i)). }
    iMod (IH (l >> 1) cs ds ts' _ 𝓥1 RLXR RLXW ltac:(lia) ltac:(lia) WF1 IN1 STEPS' AL'
      with "Hσ Hs1 [Hcs]") as (trs ms) "(Hσ' & Hs' & Hcs & %F)".
    { by rewrite -wcells_shift. }
    destruct F as (LENm & SC' & LE'' & F).
    iModIntro. iExists (tr :: trs), (m :: ms). iFrame "Hσ' Hs'".
    iSplitL.
    { rewrite big_sepL_cons shift_lblock_0. iSplitR "Hcs".
      { rewrite /wcell_own /= Eqt'. iFrame. }
      iApply (big_sepL_mono with "Hcs"). intros k y _. by rewrite /= shift_succ. }
    iPureIntro. split; [by rewrite /= LENm|]. split; [by etrans|].
    split; [etrans; [exact LE1|exact LE']|].
    intros [|i] c' b' d' t'' m''; simpl.
    - intros [= <-] [= <-] [= <-] [= <-] [= <-].
      exists t', m', 𝓥, 𝓥x, 𝓥1. rewrite shift_lblock_0 -Eqt' -Eqt.
      split_and!; [done|done|done|done|done|done|done|done| |done|done| |].
      + intros [= Hl]. destruct cs; [|done]. destruct bs; [|done].
        by inversion STEPS'.
      + intros Ho. apply SCPre; [done|]. by apply list_elem_of_singleton.
      + intros ->. etrans; [|by apply view_sqsubseteq_write, SC'].
        assert (sc_post σ.(sc) (event.Update l (LitV b) (LitV d) or SeqCst) [𝑚] =
                σ.(sc) ⊔ {[l := [{ 𝑚.(mto), ∅, ∅, ∅ }] ]}) as ->.
        { rewrite /sc_post /sc_write_view /=. by rewrite ?decide_True. }
        apply sc_write_view_lookup.
    - intros Hc Hb Hd Ht' Hm3.
      destruct (F i c' b' d' t'' m'' Hc Hb Hd Ht' Hm3)
        as (t2 & m2 & 𝓥i & 𝓥x2 & 𝓥i' & Eqt2 & Hm2 & Hv2 & Hfr & Hv'' & ADD' & LEi & LEi'
            & LST & RH' & WH' & SC2 & SC3).
      exists t2, m2, 𝓥i, 𝓥x2, 𝓥i'. rewrite -shift_succ.
      split_and!; [done..|etrans; [exact LE1|exact LEi]|done| |done|done| |done].
      { intros [= ?]. by apply LST. }
      intros Ho. eapply strict_trans_r; [|exact (SC2 Ho)].
      by apply view_sqsubseteq_write.
  Qed.

  (* What the logic gives of the cells, for the steps to be there. *)
  Definition wcells_ready 𝓥 l cs : Prop :=
    ∀ i c, cs !! i = Some c →
      alloc_local (l >> i) c.(wc_hist) 𝓥.(cur) ∧ na_local (l >> i) c.(wc_nr) 𝓥.(cur).

  (* The bytes [bs] are in the last writes of the cells. *)
  Definition wcells_last cs (bs : list lit) : Prop :=
    ∀ i c b, cs !! i = Some c → bs !! i = Some b →
      ∃ tm m, last_stamp c.(wc_hist) tm ∧ c.(wc_hist) !! tm = Some m ∧
        m.(mval) = VVal (LitV b).

  (* The last writes of the cells in the memory, from the ghost state. *)
  Lemma wcells_last_bytes σ 𝓥 l cs bs :
    length bs = length cs →
    (∀ i c, cs !! i = Some c →
      (alloc_local (l >> i) c.(wc_hist) 𝓥.(cur) →
       na_local (l >> i) c.(wc_nr) 𝓥.(cur) → cell_ready σ 𝓥 (l >> i)) ∧
      good_hist c.(wc_hist) ∧
      ∃ ta, c.(wc_hist) = cell_cut ta (σ.(mem) !!c (l >> i)) ∧ c.(wc_hist) ≠ ∅) →
    wcells_ready 𝓥 l cs → wcells_last cs bs →
    ∃ tms, length tms = length cs ∧
      ∀ i b tm, bs !! i = Some b → tms !! i = Some tm →
        cell_ready σ 𝓥 (l >> i) ∧ last_byte σ (l >> i) b tm.
  Proof.
    intros LEN READY LOC LAST.
    destruct (list_choice cs (λ i c tm, ∀ b, bs !! i = Some b →
      ∃ m, last_stamp c.(wc_hist) tm ∧ c.(wc_hist) !! tm = Some m ∧
        m.(mval) = VVal (LitV b))) as (tms & LT & TMS).
    { intros i c Hc. destruct (lookup_lt_is_Some_2 bs i) as [b Hb].
      { apply lookup_lt_Some in Hc. lia. }
      destruct (LAST i c b Hc Hb) as (tm & m & ? & ? & ?). exists tm.
      intros b' Hb'. rewrite Hb in Hb'. simplify_eq. by exists m. }
    exists tms. split; [done|]. intros i b tm Hb Htm.
    destruct (lookup_lt_is_Some_2 cs i) as [c Hc].
    { apply lookup_lt_Some in Htm. lia. }
    destruct (TMS i c tm Hc Htm b Hb) as (m & LASTc & Hm & Hv).
    destruct (READY i c Hc) as (RDY & _ & ta & CUT & NE). destruct (LOC i c Hc).
    split; [by apply RDY|]. split.
    - rewrite CUT in LASTc. by eapply last_stamp_uncut.
    - exists m. rewrite CUT in Hm. apply cell_cut_lookup_Some in Hm as [Hm _].
      by rewrite memory_lookup_cell.
  Qed.

  (* The last stamp of a cell of the memory is the last stamp of its
     history in the ghost state. *)
  Lemma wcells_agree σ l cs tms r :
    (∀ i c, cs !! i = Some c →
      ∃ ta, c.(wc_hist) = cell_cut ta (σ.(mem) !!c (l >> i)) ∧ c.(wc_hist) ≠ ∅) →
    cells_agree σ.(mem) l tms r →
    ∀ i c tm, cs !! i = Some c → tms !! i = Some tm → last_stamp c.(wc_hist) tm.
  Proof.
    intros CUT AG i c tm Hc Htm. destruct (CUT i c Hc) as (ta & EqC & NE).
    destruct (AG i tm Htm) as [LAST _]. rewrite EqC. apply last_stamp_cut; [|done].
    by rewrite -EqC.
  Qed.

  (** * The base rules *)

  (** A load of [k] cells. It reads the writes at [r] stamps from the last
      write of each cell, and gives the word their bytes are. *)
  Lemma iwp_wide_load (sco : bool) 𝓢0 k l o cs bs z E 𝓥 :
    (0 < k)%nat → Relaxed ⊑ o → (sco → o = SeqCst) → ↑histN ⊆ E →
    length cs = k → length bs = k → bytes_number bs = Some z →
    wcells_ready 𝓥 l cs → wcells_last cs bs →
    {{{ ▷ seen 𝓥 ∗ ▷ ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) c) ∗
        (if sco then sc_view 𝓢0 else True) }}}
      LoadN k o #l at 𝓥 @ E
    {{{ 𝓥' w (trs : list time_id), RET #w at 𝓥'; seen 𝓥' ∗
        ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) (wc_read c (trs !!! i))) ∗
        ⌜𝓥 ⊑ 𝓥' ∧ ∃ (r : Z) (bs' : list lit), bytes_word bs' = Some w ∧ length bs' = k ∧
          ∀ i c, cs !! i = Some c → ∃ tm t (m : baseMessage) (b : lit) 𝓥i 𝓥i',
            last_stamp c.(wc_hist) tm ∧ (Z.pos t = Z.pos tm + r)%Z ∧
            bs' !! i = Some b ∧ c.(wc_hist) !! t = Some m ∧
            m.(mval) = VVal (LitV b) ∧ 𝓥 ⊑ 𝓥i ∧ 𝓥i' ⊑ 𝓥' ∧
            read_helper 𝓥i o (l >> i) t (trs !!! i) (default ∅ m.(mrel)) 𝓥i' ∧
            (sco → 𝓢0 !!w (l >> i) ⊑ Some t)⌝ }}}.
  Proof.
    iIntros (Hk RLX SCO SUB LC LB Hz LOC LAST Φ) "(>Hs & >Hcs & SC) HΦ".
    iApply wp_lift_atomic_mem_step_no_fork; first done.
    iIntros (σ1 ? κ κs ?) "[Hσ Htime]".
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    iDestruct (hist_ctx_seen_wf with "Hσ Hs") as %(WF & HC).
    iDestruct (hist_ctx_sc_view_below with "Hσ SC") as %SCI.
    iDestruct (hist_ctx_wcells _ 𝓥 with "Hσ Hcs") as %READY.
    iMod ("HClose" with "Hσ") as "Hσ".
    destruct (wcells_last_bytes σ1 𝓥 l cs bs) as (tms & LT & TMS); [lia|done..|].
    iModIntro. iSplit.
    { iPureIntro.
      eapply (wide_load_progress k o l bs tms z); [done|done|done|done|done|lia|done|].
      exact TMS. }
    iNext. iIntros (e2 σ2 efs Hstep) "_". inv_base_step.
    rename select (wide_step _ _ _ _ _ _ _ _ _ _) into WSTEP.
    inversion WSTEP as [?? l' bs' w tms' r ts ?? _ _ LB' AG STEPS TS Hw| | | |];
      subst.
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    have AL : ∀ i c, cs !! i = Some c → alloc_local (l >> i) c.(wc_hist) 𝓥.(cur).
    { intros i c Hc. by destruct (LOC i c Hc). }
    iMod (hist_ctx_read_events l o bs' ts cs σ1 𝓥 with "Hσ Hs Hcs")
      as (trs) "(Hσ & Hs & Hcs & %F)"; [done|lia|done|done|exact AL|].
    iMod ("HClose" with "Hσ") as "Hσ".
    iMod (time_interp_step with "Htime") as "Htime".
    iModIntro. iSplit; [done|]. iFrame "Hσ Htime".
    iApply ("HΦ" $! _ v trs). iFrame. iPureIntro.
    destruct F as (_ & _ & LE & F). split; [done|]. exists r, bs'.
    split; [done|]. split; [done|]. intros i c Hc.
    have LTS : length ts = length bs'.
    { by rewrite (mem_steps_length _ _ _ _ _ _ _ STEPS) read_events_length. }
    have LTM : length tms' = length bs' by rewrite (Forall2_length _ _ _ TS).
    destruct (lookup_lt_is_Some_2 tms' i) as [tm Htm].
    { apply lookup_lt_Some in Hc. lia. }
    destruct (Forall2_lookup_l _ _ _ _ _ TS Htm) as (t & Ht & Eqt).
    destruct (lookup_lt_is_Some_2 bs' i) as [b Hb].
    { apply lookup_lt_Some in Hc. lia. }
    destruct (F i c b t Hc Hb Ht) as (m & 𝓥i & 𝓥i' & Hm & Hv & LEi & LEi' & RH & SC).
    exists tm, t, m, b, 𝓥i, 𝓥i'. split_and!; [|done..|].
    - eapply wcells_agree; [|done..]. intros ?? Hc'. by destruct (READY _ _ Hc') as (_ & _ & ?).
    - intros Hs. etrans; [by apply view_sqsubseteq_write, SCI|]. by apply SC, SCO.
  Qed.

  (** A store of [k] cells. It writes at [r] stamps from the last write of
      each cell, the bytes of the word. *)
  Lemma iwp_wide_store (sco : bool) 𝓢0 k l o (w : lit) bs cs E 𝓥 :
    (0 < k)%nat → Relaxed ⊑ o → (sco → o = SeqCst) → ↑histN ⊆ E →
    length cs = k → word_bytes k w = Some bs → wcells_ready 𝓥 l cs →
    {{{ ▷ seen 𝓥 ∗ ▷ ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) c) ∗
        (if sco then sc_view 𝓢0 else True) }}}
      StoreN k o #l #w at 𝓥 @ E
    {{{ 𝓥' (ts : list time) (ms : list baseMessage), RET #☠ at 𝓥'; seen 𝓥' ∗
        ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) (wc_write c (ts !!! i) (ms !!! i))) ∗
        (if sco then ∃ 𝓢', sc_view 𝓢' ∗
            ⌜∀ i t, ts !! i = Some t → Some t ⊑ 𝓢' !!w (l >> i)⌝ else True) ∗
        ⌜𝓥 ⊑ 𝓥' ∧ length ts = k ∧ length ms = k ∧ ∃ r : Z,
          ∀ i c, cs !! i = Some c → ∃ tm t (m : baseMessage) (b : lit) 𝓥i 𝓥i',
            last_stamp c.(wc_hist) tm ∧ (Z.pos t = Z.pos tm + r)%Z ∧
            ts !! i = Some t ∧ ms !! i = Some m ∧ bs !! i = Some b ∧
            c.(wc_hist) !! t = None ∧ m.(mval) = VVal (LitV b) ∧
            cell_addins t m c.(wc_hist) (<[t := m]> c.(wc_hist)) ∧
            𝓥 ⊑ 𝓥i ∧ 𝓥i' ⊑ 𝓥' ∧ (S i = k → 𝓥i' = 𝓥') ∧
            write_helper 𝓥i o (l >> i) t ∅ m.(mrel) 𝓥i' ∧
            (sco → 𝓢0 !!w (l >> i) ⊏ Some t)⌝ }}}.
  Proof.
    iIntros (Hk RLX SCO SUB LC Hw LOC Φ) "(>Hs & >Hcs & SC) HΦ".
    have LB := word_bytes_length _ _ _ Hw.
    iApply wp_lift_atomic_mem_step_no_fork; first done.
    iIntros (σ1 ? κ κs ?) "[Hσ Htime]".
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    iDestruct (hist_ctx_seen_wf with "Hσ Hs") as %(WF & HC).
    iDestruct (hist_ctx_sc_view_below with "Hσ SC") as %SCI.
    iDestruct (hist_ctx_wcells _ 𝓥 with "Hσ Hcs") as %READY.
    iMod ("HClose" with "Hσ") as "Hσ".
    destruct (list_choice cs (λ i c tm, last_stamp c.(wc_hist) tm)) as (tms & LT & TMS).
    { intros i c Hc. destruct (READY i c Hc) as (_ & _ & ta & _ & NE).
      by apply last_stamp_exists. }
    iModIntro. iSplit.
    { iPureIntro. eapply (wide_store_progress k o l w bs tms); [done..|lia|].
      intros i tm Htm. destruct (lookup_lt_is_Some_2 cs i) as [c Hc].
      { apply lookup_lt_Some in Htm. lia. }
      have LASTc := TMS i c tm Hc Htm.
      destruct (READY i c Hc) as (RDY & _ & ta & CUT & NE). destruct (LOC i c Hc).
      split; [by apply RDY|]. rewrite CUT in LASTc. by eapply last_stamp_uncut. }
    iNext. iIntros (e2 σ2 efs Hstep) "_". inv_base_step.
    rename select (wide_step _ _ _ _ _ _ _ _ _ _) into WSTEP.
    inversion WSTEP as [|?? l' w' bs' tms' r ts ?? _ _ Hw' AG STEPS TS| | |];
      subst.
    rewrite Hw in Hw'. injection Hw' as <-.
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    have AL : ∀ i c, cs !! i = Some c → alloc_local (l >> i) c.(wc_hist) 𝓥.(cur).
    { intros i c Hc. by destruct (LOC i c Hc). }
    iMod (hist_ctx_write_events l o bs ts cs σ1 𝓥 with "Hσ Hs Hcs")
      as (ms) "(Hσ & Hs & Hcs & %F)"; [done|lia|done|done|exact AL|].
    iAssert (|==> hist_ctx σ2 ∗ (if sco then ∃ 𝓢', sc_view 𝓢' ∗
      ⌜∀ i t, ts !! i = Some t → Some t ⊑ 𝓢' !!w (l >> i)⌝ else True))%I
      with "[Hσ]" as ">[Hσ SC']".
    { destruct sco; [|by iFrame].
      iMod (hist_ctx_sc_view with "Hσ") as "[$ SC]". iModIntro. iExists _.
      iFrame "SC". iPureIntro. intros i t Ht.
      destruct F as (LENm & _ & _ & F).
      have LTS : length ts = length bs.
      { by rewrite (mem_steps_length _ _ _ _ _ _ _ STEPS) write_events_length. }
      destruct (lookup_lt_is_Some_2 cs i) as [c Hc].
      { apply lookup_lt_Some in Ht. lia. }
      destruct (lookup_lt_is_Some_2 bs i) as [b Hb].
      { apply lookup_lt_Some in Ht. lia. }
      destruct (lookup_lt_is_Some_2 ms i) as [m Hm].
      { apply lookup_lt_Some in Ht. lia. }
      destruct (F i c b t m Hc Hb Ht Hm) as (? & ? & _ & _ & _ & _ & _ & _ & _ & SC).
      by apply SC, SCO. }
    iMod ("HClose" with "Hσ") as "Hσ".
    iMod (time_interp_step with "Htime") as "Htime".
    iModIntro. iSplit; [done|]. iFrame "Hσ Htime".
    iApply ("HΦ" $! 𝓥' ts ms). iFrame. iPureIntro.
    destruct F as (LENm & _ & LE & F).
    have LTS : length ts = length bs.
    { by rewrite (mem_steps_length _ _ _ _ _ _ _ STEPS) write_events_length. }
    have LTM : length tms' = length ts by rewrite (Forall2_length _ _ _ TS).
    split; [done|]. split; [lia|]. split; [lia|]. exists r. intros i c Hc.
    destruct (lookup_lt_is_Some_2 tms' i) as [tm Htm].
    { apply lookup_lt_Some in Hc. lia. }
    destruct (Forall2_lookup_l _ _ _ _ _ TS Htm) as (t & Ht & Eqt).
    destruct (lookup_lt_is_Some_2 bs i) as [b Hb].
    { apply lookup_lt_Some in Hc. lia. }
    destruct (lookup_lt_is_Some_2 ms i) as [m Hm].
    { apply lookup_lt_Some in Hc. lia. }
    destruct (F i c b t m Hc Hb Ht Hm)
      as (𝓥i & 𝓥i' & Hfr & Hv & ADD & LEi & LEi' & LST & WH & SC).
    exists tm, t, m, b, 𝓥i, 𝓥i'. split_and!; [|done..| |done|].
    - eapply wcells_agree; [|done..]. intros ?? Hc'. by destruct (READY _ _ Hc') as (_ & _ & ?).
    - intros ?. apply LST. lia.
    - intros Hs. eapply strict_trans_r; [by apply view_sqsubseteq_write, SCI|].
      by apply SC, SCO.
  Qed.

  (** A compare-and-exchange of [k] cells, with a number expected. It reads
      the writes at [r] stamps from the last write of each cell and joins
      their bytes. Where that word is the number expected, it writes the
      bytes of [d] right after each; else it writes nothing. *)
  Lemma iwp_wide_cas (sco : bool) 𝓢0 k l orf or ow (e : Z) (d : lit) ds cs bs z E 𝓥 :
    (0 < k)%nat → Relaxed ⊑ orf → Relaxed ⊑ or → Relaxed ⊑ ow →
    (sco → orf = SeqCst ∧ or = SeqCst ∧ ow = SeqCst) → ↑histN ⊆ E →
    length cs = k → length bs = k → bytes_number bs = Some z →
    word_bytes k d = Some ds → wcells_ready 𝓥 l cs → wcells_last cs bs →
    {{{ ▷ seen 𝓥 ∗ ▷ ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) c) ∗
        (if sco then sc_view 𝓢0 else True) }}}
      CasN k #l #e #d orf or ow at 𝓥 @ E
    {{{ 𝓥' w (b : bool) (trs : list time_id) (ts : list time) (ms : list baseMessage),
        RET #w at 𝓥'; seen 𝓥' ∗
        ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i)
          (if b then wc_update c (trs !!! i) (ts !!! i) (ms !!! i)
           else wc_read c (trs !!! i))) ∗
        (if sco && b then ∃ 𝓢', sc_view 𝓢' ∗
            ⌜∀ i t, ts !! i = Some t → Some t ⊑ 𝓢' !!w (l >> i)⌝ else True) ∗
        ⌜𝓥 ⊑ 𝓥' ∧ length ts = k ∧ (b → length ms = k) ∧
         ∃ (r : Z) (bs' : list lit), bytes_word bs' = Some w ∧ length bs' = k ∧
          (if b then w = LitInt e else lit_neq (LitInt e) w) ∧
          ∀ i c, cs !! i = Some c →
            ∃ tm t' (m' : baseMessage) (b' : lit) 𝓥i 𝓥x 𝓥i',
            last_stamp c.(wc_hist) tm ∧ (Z.pos t' = Z.pos tm + r)%Z ∧
            bs' !! i = Some b' ∧ c.(wc_hist) !! t' = Some m' ∧
            m'.(mval) = VVal (LitV b') ∧ 𝓥 ⊑ 𝓥i ∧ 𝓥i' ⊑ 𝓥' ∧
            if b then
              ∃ (m : baseMessage) (d' : lit), ts !! i = Some (t' + 1)%positive ∧
                ms !! i = Some m ∧ ds !! i = Some d' ∧ (S i = k → 𝓥i' = 𝓥') ∧
                c.(wc_hist) !! (t' + 1)%positive = None ∧ m.(mval) = VVal (LitV d') ∧
                cell_addins (t' + 1)%positive m c.(wc_hist)
                  (<[(t' + 1)%positive := m]> c.(wc_hist)) ∧
                read_helper 𝓥i or (l >> i) t' (trs !!! i) (default ∅ m'.(mrel)) 𝓥x ∧
                write_helper 𝓥x ow (l >> i) (t' + 1)%positive
                  (default ∅ m'.(mrel)) m.(mrel) 𝓥i' ∧
                (sco → 𝓢0 !!w (l >> i) ⊏ Some (t' + 1)%positive)
            else
              ts !! i = Some t' ∧ 𝓥x = 𝓥i' ∧
              read_helper 𝓥i orf (l >> i) t' (trs !!! i) (default ∅ m'.(mrel)) 𝓥i' ∧
              (sco → 𝓢0 !!w (l >> i) ⊑ Some t')⌝ }}}.
  Proof.
    iIntros (Hk RLXF RLXR RLXW SCO SUB LC LB Hz Hd LOC LAST Φ) "(>Hs & >Hcs & SC) HΦ".
    have LD := word_bytes_length _ _ _ Hd.
    iApply wp_lift_atomic_mem_step_no_fork; first done.
    iIntros (σ1 ? κ κs ?) "[Hσ Htime]".
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    iDestruct (hist_ctx_seen_wf with "Hσ Hs") as %(WF & HC).
    iDestruct (hist_ctx_sc_view_below with "Hσ SC") as %SCI.
    iDestruct (hist_ctx_wcells _ 𝓥 with "Hσ Hcs") as %READY.
    iMod ("HClose" with "Hσ") as "Hσ".
    destruct (wcells_last_bytes σ1 𝓥 l cs bs) as (tms & LT & TMS); [lia|done..|].
    iModIntro. iSplit.
    { iPureIntro.
      eapply (wide_cas_progress k orf or ow l e d bs ds tms z);
        [done|done|done|done|done|done|done|lia|done|done|]. exact TMS. }
    iNext. iIntros (e2 σ2 efs Hstep) "_". inv_base_step.
    rename select (wide_step _ _ _ _ _ _ _ _ _ _) into WSTEP.
    have AL : ∀ i c, cs !! i = Some c → alloc_local (l >> i) c.(wc_hist) 𝓥.(cur).
    { intros i c Hc. by destruct (LOC i c Hc). }
    have AGc := wcells_agree σ1 l cs.
    inversion WSTEP as [| |????? e' d' bs' ds' w tms' r ts ?? ????? Hd' ? AG STEPS TS Hw Hne
                        |????? e' d' bs' ds' w tms' r ts ?? ????? Hd' AG STEPS TS Hw Heq|];
      subst; rewrite Hd in Hd'; injection Hd' as <-.
    - (* It failed. *)
      iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
      iMod (hist_ctx_read_events l orf bs' ts cs σ1 𝓥 with "Hσ Hs Hcs")
        as (trs) "(Hσ & Hs & Hcs & %F)"; [done|lia|done|done|exact AL|].
      iMod ("HClose" with "Hσ") as "Hσ".
      iMod (time_interp_step with "Htime") as "Htime".
      iModIntro. iSplit; [done|]. iFrame "Hσ Htime".
      iApply ("HΦ" $! _ v false trs ts []). iFrame. iSplit; [by rewrite andb_false_r|].
      iPureIntro.
      destruct F as (_ & _ & LE & F).
      have LTS : length ts = length bs'.
      { by rewrite (mem_steps_length _ _ _ _ _ _ _ STEPS) read_events_length. }
      have LTM : length tms' = length bs' by rewrite (Forall2_length _ _ _ TS).
      split; [done|]. split; [lia|]. split; [done|]. exists r, bs'.
      split; [done|]. split; [done|]. split; [done|]. intros i c Hc.
      destruct (lookup_lt_is_Some_2 tms' i) as [tm Htm].
      { apply lookup_lt_Some in Hc. lia. }
      destruct (Forall2_lookup_l _ _ _ _ _ TS Htm) as (t & Ht & Eqt).
      destruct (lookup_lt_is_Some_2 bs' i) as [b Hb].
      { apply lookup_lt_Some in Hc. lia. }
      destruct (F i c b t Hc Hb Ht) as (m & 𝓥i & 𝓥i' & Hm & Hv & LEi & LEi' & RH & SC).
      exists tm, t, m, b, 𝓥i, 𝓥i', 𝓥i'. split_and!; [|done..|].
      + eapply AGc; [|done..]. intros ?? Hc'. by destruct (READY _ _ Hc') as (_ & _ & ?).
      + intros Hs. etrans; [by apply view_sqsubseteq_write, SCI|].
        apply SC. by destruct (SCO Hs).
    - (* It succeeded. *)
      iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
      iMod (hist_ctx_update_events l or ow bs' ds ts cs σ1 𝓥 with "Hσ Hs Hcs")
        as (trs ms) "(Hσ & Hs & Hcs & %F)"; [done|done|lia|lia|done|done|exact AL|].
      have LTS : length ts = length bs'.
      { by rewrite (mem_steps_length _ _ _ _ _ _ _ STEPS) update_events_length; [|lia]. }
      iAssert (|==> hist_ctx σ2 ∗ (if sco then ∃ 𝓢', sc_view 𝓢' ∗
        ⌜∀ i t, ts !! i = Some t → Some t ⊑ 𝓢' !!w (l >> i)⌝ else True))%I
        with "[Hσ]" as ">[Hσ SC']".
      { destruct sco; [|by iFrame].
        iMod (hist_ctx_sc_view with "Hσ") as "[$ SC]". iModIntro. iExists _.
        iFrame "SC". iPureIntro. intros i t Ht.
        destruct F as (LENm & _ & _ & F).
        destruct (lookup_lt_is_Some_2 cs i) as [c Hc].
        { apply lookup_lt_Some in Ht. lia. }
        destruct (lookup_lt_is_Some_2 bs' i) as [b Hb].
        { apply lookup_lt_Some in Ht. lia. }
        destruct (lookup_lt_is_Some_2 ds i) as [d'' Hd''].
        { apply lookup_lt_Some in Ht. lia. }
        destruct (lookup_lt_is_Some_2 ms i) as [m Hm].
        { apply lookup_lt_Some in Ht. lia. }
        destruct (F i c b d'' t m Hc Hb Hd'' Ht Hm) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ?
          & ? & ? & ? & ? & ? & ? & ? & SC).
        apply SC. by destruct (SCO I) as (_ & _ & ?). }
      iMod ("HClose" with "Hσ") as "Hσ".
      iMod (time_interp_step with "Htime") as "Htime".
      iModIntro. iSplit; [done|]. iFrame "Hσ Htime".
      iApply ("HΦ" $! _ v true trs ts ms). iFrame. iSplit; [by rewrite andb_true_r|].
      iPureIntro.
      destruct F as (LENm & _ & LE & F).
      have LTM : length tms' = length bs' by rewrite (Forall2_length _ _ _ TS).
      split; [done|]. split; [lia|]. split; [intros _; lia|]. exists r, bs'.
      split; [done|]. split; [done|]. split; [by inversion Heq|]. intros i c Hc.
      destruct (lookup_lt_is_Some_2 tms' i) as [tm Htm].
      { apply lookup_lt_Some in Hc. lia. }
      destruct (Forall2_lookup_l _ _ _ _ _ TS Htm) as (t & Ht & Eqt).
      destruct (lookup_lt_is_Some_2 bs' i) as [b Hb].
      { apply lookup_lt_Some in Hc. lia. }
      destruct (lookup_lt_is_Some_2 ds i) as [d'' Hd''].
      { apply lookup_lt_Some in Hc. lia. }
      destruct (lookup_lt_is_Some_2 ms i) as [m Hm].
      { apply lookup_lt_Some in Hc. lia. }
      destruct (F i c b d'' t m Hc Hb Hd'' Ht Hm) as (t' & m' & 𝓥i & 𝓥x & 𝓥i' & -> & Hm' & Hv'
        & Hfr & Hv & ADD & LEi & LEi' & LST & RH & WH & SC & _).
      exists tm, t', m', b, 𝓥i, 𝓥x, 𝓥i'. split_and!; [| |done..|].
      + eapply AGc; [|done..]. intros ?? Hc'. by destruct (READY _ _ Hc') as (_ & _ & ?).
      + lia.
      + exists m, d''. split_and!; [done|done|done| |done..|].
        { intros ?. apply LST. lia. }
        intros Hs.
        eapply strict_trans_r; [by apply view_sqsubseteq_write, SCI|].
        apply SC. left. by destruct (SCO Hs) as (_ & ? & _).
  Qed.

  (** An update in place of [k] cells. It reads the writes at [r] stamps
      from the last write of each cell, where each is a number, and writes
      the low bytes of the result right after each. *)
  Lemma iwp_wide_rmw (sco : bool) 𝓢0 k l op or ow (z2 : Z) cs bs z E 𝓥 :
    (0 < k)%nat → Relaxed ⊑ or → Relaxed ⊑ ow → (sco → or = SeqCst ∧ ow = SeqCst) →
    ↑histN ⊆ E → length cs = k → length bs = k → bytes_number bs = Some z →
    (∀ x, is_Some (rmw_eval op x z2)) → wcells_ready 𝓥 l cs → wcells_last cs bs →
    {{{ ▷ seen 𝓥 ∗ ▷ ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) c) ∗
        (if sco then sc_view 𝓢0 else True) }}}
      RmwN k op #l #z2 or ow at 𝓥 @ E
    {{{ 𝓥' (zo zn : Z) (trs : list time_id) (ts : list time) (ms : list baseMessage),
        RET #zo at 𝓥'; seen 𝓥' ∗
        ([∗ list] i ↦ c ∈ cs, wcell_own (l >> i) (wc_update c (trs !!! i) (ts !!! i) (ms !!! i))) ∗
        (if sco then ∃ 𝓢', sc_view 𝓢' ∗
            ⌜∀ i t, ts !! i = Some t → Some t ⊑ 𝓢' !!w (l >> i)⌝ else True) ∗
        ⌜𝓥 ⊑ 𝓥' ∧ length ts = k ∧ length ms = k ∧ rmw_eval op zo z2 = Some zn ∧
         ∃ (r : Z) (bs' : list lit), bytes_number bs' = Some zo ∧ length bs' = k ∧
          ∀ i c, cs !! i = Some c →
            ∃ tm t' (m' m : baseMessage) (b' : lit) 𝓥i 𝓥x 𝓥i',
            last_stamp c.(wc_hist) tm ∧ (Z.pos t' = Z.pos tm + r)%Z ∧
            bs' !! i = Some b' ∧ c.(wc_hist) !! t' = Some m' ∧
            m'.(mval) = VVal (LitV b') ∧ ts !! i = Some (t' + 1)%positive ∧
            ms !! i = Some m ∧ c.(wc_hist) !! (t' + 1)%positive = None ∧
            m.(mval) = VVal (LitV (LitInt (byte_of zn i))) ∧
            cell_addins (t' + 1)%positive m c.(wc_hist)
              (<[(t' + 1)%positive := m]> c.(wc_hist)) ∧
            𝓥 ⊑ 𝓥i ∧ 𝓥i' ⊑ 𝓥' ∧ (S i = k → 𝓥i' = 𝓥') ∧
            read_helper 𝓥i or (l >> i) t' (trs !!! i) (default ∅ m'.(mrel)) 𝓥x ∧
            write_helper 𝓥x ow (l >> i) (t' + 1)%positive
              (default ∅ m'.(mrel)) m.(mrel) 𝓥i' ∧
            (sco → 𝓢0 !!w (l >> i) ⊏ Some (t' + 1)%positive)⌝ }}}.
  Proof.
    iIntros (Hk RLXR RLXW SCO SUB LC LB Hz OP LOC LAST Φ) "(>Hs & >Hcs & SC) HΦ".
    iApply wp_lift_atomic_mem_step_no_fork; first done.
    iIntros (σ1 ? κ κs ?) "[Hσ Htime]".
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    iDestruct (hist_ctx_seen_wf with "Hσ Hs") as %(WF & HC).
    iDestruct (hist_ctx_sc_view_below with "Hσ SC") as %SCI.
    iDestruct (hist_ctx_wcells _ 𝓥 with "Hσ Hcs") as %READY.
    iMod ("HClose" with "Hσ") as "Hσ".
    destruct (wcells_last_bytes σ1 𝓥 l cs bs) as (tms & LT & TMS); [lia|done..|].
    iModIntro. iSplit.
    { iPureIntro.
      eapply (wide_rmw_progress k op or ow l z2 bs tms z);
        [done|done|done|done|done|done|lia|done|done|]. exact TMS. }
    iNext. iIntros (e2 σ2 efs Hstep) "_". inv_base_step.
    rename select (wide_step _ _ _ _ _ _ _ _ _ _) into WSTEP.
    have AL : ∀ i c, cs !! i = Some c → alloc_local (l >> i) c.(wc_hist) 𝓥.(cur).
    { intros i c Hc. by destruct (LOC i c Hc). }
    have AGc := wcells_agree σ1 l cs.
    inversion WSTEP as [| | | |???? l' z2' bs' ds zo zn tms' r ts ?? ??? LB' Hzo Hzn Hds
                         AG STEPS TS]; subst.
    have LD := word_bytes_length _ _ _ Hds.
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    iMod (hist_ctx_update_events l or ow bs' ds ts cs σ1 𝓥 with "Hσ Hs Hcs")
      as (trs ms) "(Hσ & Hs & Hcs & %F)"; [done|done|lia|lia|done|done|exact AL|].
    have LTS : length ts = length bs'.
    { by rewrite (mem_steps_length _ _ _ _ _ _ _ STEPS) update_events_length; [|lia]. }
    iAssert (|==> hist_ctx σ2 ∗ (if sco then ∃ 𝓢', sc_view 𝓢' ∗
      ⌜∀ i t, ts !! i = Some t → Some t ⊑ 𝓢' !!w (l >> i)⌝ else True))%I
      with "[Hσ]" as ">[Hσ SC']".
    { destruct sco; [|by iFrame].
      iMod (hist_ctx_sc_view with "Hσ") as "[$ SC]". iModIntro. iExists _.
      iFrame "SC". iPureIntro. intros i t Ht.
      destruct F as (LENm & _ & _ & F).
      destruct (lookup_lt_is_Some_2 cs i) as [c Hc].
      { apply lookup_lt_Some in Ht. lia. }
      destruct (lookup_lt_is_Some_2 bs' i) as [b Hb].
      { apply lookup_lt_Some in Ht. lia. }
      destruct (lookup_lt_is_Some_2 ds i) as [d'' Hd''].
      { apply lookup_lt_Some in Ht. lia. }
      destruct (lookup_lt_is_Some_2 ms i) as [m Hm].
      { apply lookup_lt_Some in Ht. lia. }
      destruct (F i c b d'' t m Hc Hb Hd'' Ht Hm) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ?
        & ? & ? & ? & ? & ? & ? & ? & SC).
      apply SC. by destruct (SCO I) as (_ & ?). }
    iMod ("HClose" with "Hσ") as "Hσ".
    iMod (time_interp_step with "Htime") as "Htime".
    iModIntro. iSplit; [done|]. iFrame "Hσ Htime".
    iApply ("HΦ" $! _ zo zn trs ts ms). iFrame.
    iPureIntro.
    destruct F as (LENm & _ & LE & F).
    have LTM : length tms' = length bs' by rewrite (Forall2_length _ _ _ TS).
    split; [done|]. split; [lia|]. split; [lia|]. split; [done|]. exists r, bs'.
    split; [done|]. split; [done|]. intros i c Hc.
    destruct (lookup_lt_is_Some_2 tms' i) as [tm Htm].
    { apply lookup_lt_Some in Hc. lia. }
    destruct (Forall2_lookup_l _ _ _ _ _ TS Htm) as (t & Ht & Eqt).
    destruct (lookup_lt_is_Some_2 bs' i) as [b Hb].
    { apply lookup_lt_Some in Hc. lia. }
    have Hd'' : ds !! i = Some (LitInt (byte_of zn i)).
    { simpl in Hds. injection Hds as <-. rewrite list_lookup_fmap lookup_seq_lt; [done|].
      apply lookup_lt_Some in Hc. lia. }
    destruct (lookup_lt_is_Some_2 ms i) as [m Hm].
    { apply lookup_lt_Some in Hc. lia. }
    destruct (F i c b _ t m Hc Hb Hd'' Ht Hm) as (t' & m' & 𝓥i & 𝓥x & 𝓥i' & -> & Hm' & Hv'
      & Hfr & Hv & ADD & LEi & LEi' & LST & RH & WH & SC & _).
    exists tm, t', m', m, b, 𝓥i, 𝓥x, 𝓥i'. split_and!; [| |done..| |done|done|].
    - eapply AGc; [|done..]. intros ?? Hc'. by destruct (READY _ _ Hc') as (_ & _ & ?).
    - lia.
    - intros ?. apply LST. lia.
    - intros Hs. eapply strict_trans_r; [by apply view_sqsubseteq_write, SCI|].
      apply SC. left. by destruct (SCO Hs) as (? & _).
  Qed.
End wide_lifting.

(** What the rules stand on: nothing is assumed, and no proof is left open. *)
Print Assumptions wide_load_progress.
Print Assumptions wide_store_progress.
Print Assumptions wide_cas_progress.
Print Assumptions wide_rmw_progress.
Print Assumptions iwp_wide_load.
Print Assumptions iwp_wide_store.
Print Assumptions iwp_wide_cas.
Print Assumptions iwp_wide_rmw.
