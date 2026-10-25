(** Invariants by level over the machine of weak memory.

    The machine is the language of gpfsl, and a proposition is a [vProp]:
    it may depend on what the thread has seen. [world.v] is built in that
    logic. The family [Shared] keeps a content that does not depend on the
    thread: [<obj> P], which is [P] at every view. The family of a thread
    keeps a content as it is, and the thread holds its masks.

    [vlwp] is the weakest precondition of a program that uses these
    invariants. It is the weakest precondition of gpfsl with the family
    [Shared], closed, and the pool of the keys of threads beside the state
    of the machine. Every rule of the logic of the machine holds under it
    ([vlwp_base]), and an invariant of the family [Shared] opens across one
    atomic instruction ([vlwp_atomic]). *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import rocq_tactics reduction.
From iris.proofmode Require Import proofmode monpred.
From iris.program_logic Require Import lifting ectx_lifting.
From luminus.invariants Require Export logic.
From luminus.gpfsl.base_logic Require Import history iwp vprop weakestpre base_lifting.
From luminus.gpfsl.lang Require Export notation tactics.
From luminus.gpfsl.logic Require Import lifting relacq.
(* Last, so that [mask] is the mask of an invariant. *)
From luminus.invariants Require Import world.
#[local] Open Scope nat_scope.
From iris.prelude Require Import options.

Local Existing Instances
  histGpreS_hist histGpreS_freeable histGpreS_read histGpreS_na_view
  histGpreS_at_write histGpreS_tview hist_inG.

(** How a family keeps a content. *)
Global Program Instance weak_keeps {Σ} : Keeps (vPropI Σ) :=
  {| keep f P := match f with Shared => <obj> P | Thread _ => P end%I |}.
Next Obligation. intros Σ f P Q HPQ. destruct f; simpl; by rewrite HPQ. Qed.

Global Instance objective_proper {Σ} :
  Proper ((⊣⊢) ==> iff) (@Objective view_bi_index (iPropI Σ)).
Proof.
  intros P Q HPQ. split; intros H i j; [rewrite -HPQ|rewrite HPQ]; apply H.
Qed.

Section weak.
  Context `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (tid : thread_id) (E : coPset) (e : expr) (v : val).
  Implicit Types (Φ Ψ : val → vProp) (P Q : vProp) (c : code) (n : name).
  Implicit Types (b l : nat) (𝓥 : threadView) (V : view).

  (** * What a content has to be *)

  (** The family [Shared] gives a content that holds at every view, and so
      at the view of the thread that opens. *)
  Lemma keep_shared P : keep Shared P ⊣⊢ <obj> P.
  Proof. done. Qed.
  Lemma keep_shared_elim P : keep Shared P ⊢ P.
  Proof. by rewrite keep_shared monPred_objectively_elim. Qed.
  (** It takes a content that is objective: one that does not depend on
      what a thread has seen. *)
  Lemma keep_shared_intro P `{!Objective P} : P ⊢ keep Shared P.
  Proof. by rewrite keep_shared -objective_objectively. Qed.
  (** The family of a thread takes any content. *)
  Lemma keep_thread k P : keep (Thread k) P ⊣⊢ P.
  Proof. done. Qed.

  (** A content that depends on the view enters the family [Shared] stamped
      with a view: [@{V} P] is objective, whatever [P] is. *)
  Lemma keep_shared_at P V : @{V} P ⊢ keep Shared (@{V} P).
  Proof. apply: keep_shared_intro. Qed.

  (** The masks of the family [Shared] do not depend on the thread. *)
  Global Instance lev_shared_objective l : Objective (lev Shared l).
  Proof. rewrite /lev /lev_pre /kept /=. apply _. Qed.
  Global Instance mask_shared_objective b : Objective (mask Shared b).
  Proof. apply (mask_levels Objective Shared); apply _. Qed.
  Global Instance closed_shared_objective : Objective (closed Shared).
  Proof. rewrite /closed. apply _. Qed.

  (** * The rules of the library, for the family every thread opens *)

  (** [create] of the kind [.Atomic]: the content is objective. *)
  Lemma create_shared c l b `{!Objective (interp mask c)} :
    below c l → l < b →
    interp mask c -∗ mask Shared b ==∗
    ∃ n, ⌜fam n = Shared ∧ level n = l⌝ ∗ invariant n c ∗
         stake n (DfracOwn 1) ∗ mask Shared b.
  Proof.
    iIntros (??) "Hc Hm". iApply (create with "[Hc] Hm"); [done..|].
    by iApply keep_shared_intro.
  Qed.

  (** [create] of the kind [.Atomic], where the content names its
      invariant. *)
  Lemma create_shared_named (c : name → code) (Q : name → vProp) l b :
    (∀ n, Objective (interp mask (c n))) → (∀ n, below (c n) l) → l < b →
    mask Shared b -∗
    (∀ n, ⌜fam n = Shared ∧ level n = l⌝ -∗ stake n (DfracOwn 1) ==∗
      interp mask (c n) ∗ Q n) ==∗
    ∃ n, ⌜fam n = Shared ∧ level n = l⌝ ∗ invariant n (c n) ∗ Q n ∗
         mask Shared b.
  Proof.
    iIntros (Hobj ??) "Hm Hfill".
    iApply (create_named c Q with "Hm"); [done..|].
    iIntros (n Hn) "Hs". iMod ("Hfill" $! n Hn with "Hs") as "[Hc $]".
    iModIntro. by iApply keep_shared_intro.
  Qed.

  (** [open] of the kind [.Atomic]: the content, at the view of the
      thread. *)
  Lemma open_shared n c b dq :
    fam n = Shared → level n < b →
    invariant n c -∗ stake n dq -∗ mask Shared b -∗
    interp mask c ∗ opened n c b ∗ stake n dq ∗ mask Shared (level n).
  Proof.
    iIntros (Hn ?) "Hi Hs Hm". rewrite -Hn.
    iDestruct (open with "Hi Hs Hm") as "(Hc & $ & $ & $)"; [done|].
    rewrite Hn. by iApply keep_shared_elim.
  Qed.

  (** [close] of the kind [.Atomic]: the content is objective. *)
  Lemma close_shared n c b `{!Objective (interp mask c)} :
    fam n = Shared →
    interp mask c -∗ opened n c b -∗ mask Shared (level n) -∗ mask Shared b.
  Proof.
    iIntros (Hn) "Hc Ho Hm". rewrite -Hn.
    iApply (close with "[Hc] Ho Hm"). rewrite Hn. by iApply keep_shared_intro.
  Qed.

  (** [cancel] of the kind [.Atomic]. *)
  Lemma cancel_shared n c b :
    fam n = Shared → level n < b →
    invariant n c -∗ stake n (DfracOwn 1) -∗ mask Shared b -∗
    interp mask c ∗ mask Shared b.
  Proof.
    iIntros (Hn ?) "Hi Hs Hm". rewrite -Hn.
    iDestruct (cancel with "Hi Hs Hm") as "[Hc $]"; [done|].
    rewrite Hn. by iApply keep_shared_elim.
  Qed.

  (** * The weakest precondition *)

  (** Between two steps: every invariant of the family [Shared], closed,
      and the keys that no thread has yet. *)
  Global Instance weak_at_rest : AtRest Σ :=
    ((∃ V, monPred_at (closed Shared) V) ∗ ∃ k, pool k)%I.

  (** The weakest precondition of gpfsl, with [at_rest] beside the state.
      As there, the thread [tid] owns its view, and the result holds at the
      view the thread ends with. *)
  Program Definition vlwp tid E e Φ : vProp :=
    MonPred (λ V,
      ∀ 𝓥, ⌜V ⊑ 𝓥.(cur)⌝ -∗ own tid (● to_latT 𝓥) -∗ seen 𝓥 -∗
        lwp NotStuck E (e at 𝓥)%E
          (λ v𝓥', let '(v at 𝓥') := v𝓥' return _ in
            ⌜𝓥 ⊑ 𝓥'⌝ ∗ seen 𝓥' ∗ own tid (● to_latT 𝓥') ∗
            (Φ v) 𝓥'.(cur))%V)%I _.
  Next Obligation. solve_proper. Qed.

  (** ** The structural rules *)

  Lemma vlwp_value tid E Φ v : Φ v ⊢ vlwp tid E (of_val v) Φ.
  Proof.
    iStartProof (iProp _). iIntros (V) "HΦ". iIntros (𝓥 Ext) "H𝓥 #s".
    iApply (lwp_value _ _ _ (v at 𝓥)%V). iFrame "s H𝓥". iSplit; [done|].
    by iApply (monPred_mono with "HΦ").
  Qed.

  Lemma vlwp_value_into tid E Φ e v : IntoVal e v → Φ v ⊢ vlwp tid E e Φ.
  Proof. intros <-. apply vlwp_value. Qed.

  Lemma vlwp_strong_mono tid E e Φ Ψ :
    vlwp tid E e Φ -∗ (∀ v, Φ v ={E}=∗ Ψ v) -∗ vlwp tid E e Ψ.
  Proof.
    iStartProof (iProp _). iIntros (V) "H". iIntros (V1 Ext1) "HΦ".
    iIntros (𝓥 Ext) "H𝓥 #s".
    iSpecialize ("H" $! 𝓥 with "[%] H𝓥 s"); [by etrans|].
    iApply (lwp_strong_mono with "H"). iIntros ([v 𝓥']) "(%Le & $ & $ & H)".
    iSpecialize ("HΦ" $! v).
    assert (V1 ⊑ 𝓥'.(cur)) as Hle.
    { etrans; [exact Ext|]. by apply cur_mono. }
    iDestruct (monPred_mono _ _ _ Hle with "HΦ") as "HΦ".
    iMod ("HΦ" with "H") as "$". done.
  Qed.

  Lemma vlwp_wand tid E e Φ Ψ :
    vlwp tid E e Φ -∗ (∀ v, Φ v -∗ Ψ v) -∗ vlwp tid E e Ψ.
  Proof.
    iIntros "H HΦ". iApply (vlwp_strong_mono with "H").
    iIntros (v) "H !>". by iApply "HΦ".
  Qed.

  Lemma fupd_vlwp tid E e Φ : (|={E}=> vlwp tid E e Φ) ⊢ vlwp tid E e Φ.
  Proof.
    iStartProof (iProp _). iIntros (V) "H". iIntros (𝓥 Ext) "H𝓥 #s".
    iApply lwp_fupd. iMod "H". iModIntro. by iApply ("H" with "[//] H𝓥").
  Qed.

  Lemma vlwp_fupd tid E e Φ : vlwp tid E e (λ v, |={E}=> Φ v) ⊢ vlwp tid E e Φ.
  Proof.
    iIntros "H". iApply (vlwp_strong_mono with "H"). by iIntros (v) "H".
  Qed.

  Global Instance elim_modal_bupd_vlwp p tid E e P Φ :
    ElimModal True p false (|==> P) P (vlwp tid E e Φ) (vlwp tid E e Φ).
  Proof.
    by rewrite /ElimModal bi.intuitionistically_if_elim
      (bupd_fupd E) fupd_frame_r bi.wand_elim_r fupd_vlwp.
  Qed.

  Global Instance elim_modal_fupd_vlwp p tid E e P Φ :
    ElimModal True p false (|={E}=> P) P (vlwp tid E e Φ) (vlwp tid E e Φ).
  Proof.
    by rewrite /ElimModal bi.intuitionistically_if_elim
      fupd_frame_r bi.wand_elim_r fupd_vlwp.
  Qed.

  Lemma vlwp_bind K tid E e Φ :
    vlwp tid E e (λ v, vlwp tid E (fill K (of_val v)) Φ) ⊢
    vlwp tid E (fill K e) Φ.
  Proof.
    iStartProof (iProp _). iIntros (V) "H". iIntros (𝓥 Ext) "H𝓥 #s".
    iSpecialize ("H" $! 𝓥 Ext with "H𝓥 s").
    rewrite fill_base_nopro. iApply lwp_bind. iApply (lwp_wand with "H").
    iIntros ([v 𝓥']) "(%Le & #s' & H𝓥' & H)". rewrite -fill_base_nopro.
    iSpecialize ("H" $! 𝓥' with "[//] H𝓥' s'"). iApply (lwp_wand with "H").
    iIntros ([w 𝓥'']) "(%Le' & $ & $ & $)". iPureIntro. by etrans.
  Qed.

  Lemma vlwp_pure_step K tid E e1 e2 φ k Φ :
    (∀ 𝓥, PureExec φ k (e1 at 𝓥) (e2 at 𝓥)) → φ →
    ▷^k vlwp tid E (fill K e2) Φ ⊢ vlwp tid E (fill K e1) Φ.
  Proof.
    intros Hexec ?. iStartProof (iProp _). iIntros (V) "H".
    iIntros (𝓥 Ext) "H𝓥 #s". rewrite ?monPred_at_laterN.
    iApply (lwp_pure_step _ _ (mkExpr (fill K e1) _) (mkExpr (fill K e2) _) φ k);
      [|done|].
    { rewrite !fill_base_nopro. intros ?.
      by apply (pure_step_nsteps_ctx (@ectxi_language.fill nopro_ectxi_lang K)),
               Hexec. }
    iNext. by iApply ("H" with "[//] H𝓥").
  Qed.

  (** ** A proof of the machine is a proof here *)

  Lemma vlwp_base tid E e Φ :
    ↑histN ⊆ E → WP e @ tid; E {{ Φ }} ⊢ vlwp tid E e Φ.
  Proof.
    intros ?. iStartProof (iProp _). iIntros (V) "H". rewrite wp_eq /wp_def /=.
    iIntros (𝓥 Ext) "H𝓥 #s". iApply lwp_base.
    iDestruct ("H" $! 𝓥 Ext with "H𝓥 s") as "H".
    iDestruct (wp_larger_view_post with "H") as "H".
    iDestruct (wp_seen_post with "s H") as "H"; [done|].
    iApply (iwp_wand with "H"). iIntros ([v 𝓥']) "(? & % & ? & ?)". by iFrame.
  Qed.

  (** The invariant of the machine's memory is at hand before any step. It
      is what turns an atomic cell back into a cell that is not atomic. *)
  Lemma vlwp_hist_inv tid E e Φ :
    to_val e = None → (⎡hist_inv⎤ -∗ vlwp tid E e Φ) ⊢ vlwp tid E e Φ.
  Proof.
    intros He. iStartProof (iProp _). iIntros (V) "H".
    iIntros (𝓥 Ext) "H𝓥 #s". rewrite monPred_at_wand.
    rewrite /lwp (wp_unfold (irisGS_gen0:=lev_irisGS)) /wp_pre /=.
    rewrite /nopro_lang.to_val /= He /=.
    iIntros (σ1 ns κ κs nt) "[[[oA #Inv] Htime] Hw]".
    iSpecialize ("H" $! V with "[//] [Inv]"); [by rewrite monPred_at_embed|].
    iSpecialize ("H" $! 𝓥 Ext with "H𝓥 s").
    rewrite /lwp (wp_unfold (irisGS_gen0:=lev_irisGS)) /wp_pre /=.
    rewrite /nopro_lang.to_val /= He /=.
    iApply ("H" $! σ1 ns κ κs nt with "[$oA $Inv $Htime $Hw]").
  Qed.

  (** What a thread released is at a view it has seen, and it has released
      that view. No step is taken. *)
  Lemma vlwp_rel_revert_view_at P e tid E Φ :
    △{tid} P ⊢
    (∀ V, △{tid} (⊒V) -∗ @{V} P -∗ ⊒V -∗ vlwp tid E e Φ) -∗ vlwp tid E e Φ.
  Proof.
    iStartProof (iProp _). iIntros (V0) "RP". iIntros (V1 Ext1) "WP".
    iIntros (𝓥' Ext) "H𝓥 #s". rewrite rel_mod_eq /rel_mod_def /=.
    iDestruct "RP" as (𝓥) "[HH𝓥 RP]". rewrite view_at_unfold_2.
    iDestruct (own_lat_auth_max with "H𝓥 HH𝓥") as %Sub.
    iSpecialize ("WP" $! 𝓥.(rel)).
    iApply (monPred_mono _ _ _ Ext with "WP [HH𝓥] [RP] [] [//] H𝓥 s").
    - iExists 𝓥. iFrame "HH𝓥". by iPureIntro.
    - rewrite view_at_unfold_2. iFrame "RP".
    - iPureIntro. etrans; by [apply rel_cur|apply cur_mono].
  Qed.

  (** ** One atomic instruction while open *)

  (** The step hands the mask of the family [Shared] at any bound, runs one
      atomic instruction by the rules of the machine, and takes the mask
      back at that bound. Between the two the proof may open invariants,
      and it has to close them all. *)
  Lemma vlwp_atomic tid E e Φ b `{!Atomic e} :
    ↑histN ⊆ E → to_val e = None →
    (mask Shared b ={E}=∗
      WP e @ tid; E {{ v, |={E}=> mask Shared b ∗ Φ v }}) ⊢
    vlwp tid E e Φ.
  Proof.
    intros ? He. iStartProof (iProp _). iIntros (V) "H".
    iIntros (𝓥 Ext) "H𝓥 #s".
    iApply lwp_atomic_world; [by rewrite /= /nopro_lang.to_val /= He|].
    iIntros "[[%V0 Hw] Hp]".
    iDestruct (objective_at _ _ 𝓥.(cur) with "Hw") as "Hw".
    iDestruct (monPred_in_entails _ _ (closed_mask Shared b) with "Hw") as "Hw".
    rewrite monPred_at_sep monPred_at_wand. iDestruct "Hw" as "[Hm Hw]".
    rewrite monPred_at_wand. iSpecialize ("H" $! 𝓥.(cur) with "[//] Hm").
    rewrite monPred_at_fupd. iMod "H". iModIntro.
    rewrite wp_eq /wp_def /=. iSpecialize ("H" $! 𝓥 with "[//] H𝓥 s").
    iDestruct (wp_larger_view_post with "H") as "H".
    iDestruct (wp_seen_post with "s H") as "H"; [done|].
    iApply (iwp_wand with "H"). iIntros ([v 𝓥']) "(#s' & %Le & H𝓥' & H)".
    rewrite monPred_at_fupd monPred_at_sep. iMod "H" as "[Hm HΦ]". iModIntro.
    iFrame "s' H𝓥' HΦ Hp". iSplitL; [|done]. iExists 𝓥'.(cur).
    iApply ("Hw" with "[%] Hm"). by apply cur_mono.
  Qed.

  (** ** Tracked moves with no instruction *)

  (** Before an expression that is not yet a value. *)
  Lemma vlwp_tracked tid E e Φ b :
    to_val e = None →
    (mask Shared b ={E}=∗ mask Shared b ∗ vlwp tid E e Φ) ⊢ vlwp tid E e Φ.
  Proof.
    intros He. iStartProof (iProp _). iIntros (V) "H".
    iIntros (𝓥 Ext) "H𝓥 #s".
    iApply lwp_tracked_world; [by rewrite /= /nopro_lang.to_val /= He|].
    iIntros "[[%V0 Hw] Hp]".
    iDestruct (objective_at _ _ 𝓥.(cur) with "Hw") as "Hw".
    iDestruct (monPred_in_entails _ _ (closed_mask Shared b) with "Hw") as "Hw".
    rewrite monPred_at_sep monPred_at_wand. iDestruct "Hw" as "[Hm Hw]".
    rewrite monPred_at_wand. iSpecialize ("H" $! 𝓥.(cur) with "[//] Hm").
    rewrite monPred_at_fupd monPred_at_sep. iMod "H" as "[Hm H]". iModIntro.
    iFrame "Hp". iSplitL "Hw Hm".
    { iExists 𝓥.(cur). by iApply ("Hw" with "[//] Hm"). }
    by iApply ("H" with "[//] H𝓥").
  Qed.

  (** After the last step of an expression. *)
  Lemma vlwp_tracked_post tid E e Φ b :
    to_val e = None →
    vlwp tid E e (λ v, mask Shared b ={E}=∗ mask Shared b ∗ Φ v) ⊢
    vlwp tid E e Φ.
  Proof.
    intros He. iStartProof (iProp _). iIntros (V) "H".
    iIntros (𝓥 Ext) "H𝓥 #s".
    iApply lwp_tracked_post_world; [by rewrite /= /nopro_lang.to_val /= He|].
    iSpecialize ("H" $! 𝓥 Ext with "H𝓥 s"). iApply (lwp_wand with "H").
    iIntros ([v 𝓥']) "(%Le & $ & $ & H) [[%V0 Hw] Hp]".
    iDestruct (objective_at _ _ 𝓥'.(cur) with "Hw") as "Hw".
    iDestruct (monPred_in_entails _ _ (closed_mask Shared b) with "Hw") as "Hw".
    rewrite monPred_at_sep monPred_at_wand. iDestruct "Hw" as "[Hm Hw]".
    rewrite monPred_at_wand. iSpecialize ("H" $! 𝓥'.(cur) with "[//] Hm").
    rewrite monPred_at_fupd monPred_at_sep. iMod "H" as "[Hm $]". iModIntro.
    iFrame "Hp". iSplit; [|done]. iExists 𝓥'.(cur).
    by iApply ("Hw" with "[//] Hm").
  Qed.

  (** ** Threads *)

  (** The whole family of a thread, from its key. *)
  Lemma thread_root k V : reg_rest (Thread k) 0 ⊢ monPred_at (closed (Thread k)) V.
  Proof. by rewrite -reg_rest_closed monPred_at_embed. Qed.

  (** A forked thread is in this logic too. It takes a key out of the pool:
      the whole family [Thread k], which no other thread holds. That is its
      [Mask(thread, .Top)], where its masks come from. *)
  Lemma vlwp_fork tid E e Φ :
    ↑histN ⊆ E →
    ▷ (∀ tid' k, closed (Thread k) -∗ vlwp tid' ⊤ e (λ _, True)) -∗
    ▷ Φ #☠ -∗
    vlwp tid E (Fork e) Φ.
  Proof.
    intros ?. iStartProof (iProp _). iIntros (V) "WP". iIntros (V1 Ext1) "HΦ".
    iIntros (𝓥 Ext) "H𝓥 #s". rewrite /lwp.
    iApply (wp_lift_atomic_base_step (irisGS_gen0:=lev_irisGS)); [done|].
    iIntros ([σ1 ps xs] ????) "[(Hσ & Htime & Hpr & Hx & %NUM) [Hw [%k Hp]]] !>".
    iSplit.
    - iPureIntro. destruct (fork_base_step e σ1 𝓥) as [σ2 [𝓥2 STEP]].
      apply nopro_lang.mem_reducible_reducible.
      econstructor. do 3 eexists. exact STEP.
    - rewrite ?monPred_at_later. iNext.
      iMod (hist_interp_seen_wf with "Hσ s") as "[Hσ [%WF %HC]]"; [done|].
      iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
      iMod (time_interp_step with "Htime") as "Htime".
      iDestruct (seen_mono _ _ (nopro_lang.forkView_subseteq _) with "s") as "s'".
      iMod (own_alloc (● to_latT (nopro_lang.forkView 𝓥))) as (tid') "H𝓥'";
        [by apply auth_auth_valid|].
      iDestruct (pool_take with "Hp") as "[Hk Hp]".
      iSpecialize ("WP" $! tid' k). rewrite monPred_at_wand.
      iSpecialize ("WP" $! (nopro_lang.forkView 𝓥).(cur) with "[%] [Hk]");
        [by etrans|by iApply thread_root|].
      iSpecialize ("WP" with "[//] H𝓥' s'").
      iModIntro. iFrame (NUM) "Hσ Htime Hpr Hx Hw H𝓥 s".
      iSplitL "Hp"; [by iExists _|].
      iSplitL "HΦ".
      { iSplit; [done|]. iApply (monPred_mono with "HΦ"). by etrans. }
      iSplitL; [|done]. iApply (lwp_wand with "WP"). by iIntros (?) "_".
  Qed.
End weak.

Global Typeclasses Opaque vlwp.
Global Arguments vlwp {_ _ _ _ _} _ _ _%_E _.

(** * Tactics *)

(** A step of the program that touches no memory. *)
Lemma tac_vlwp_pure `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}
    K Δ Δ' tid E e1 e2 φ n Φ :
  (∀ 𝓥, PureExec φ n (e1 at 𝓥) (e2 at 𝓥)) →
  φ →
  MaybeIntoLaterNEnvs n Δ Δ' →
  envs_entails Δ' (vlwp tid E (fill K e2) Φ) →
  envs_entails Δ (vlwp tid E (fill K e1) Φ).
Proof.
  rewrite envs_entails_unseal=> Hexec ?? HΔ'. rewrite into_laterN_env_sound /=.
  rewrite HΔ'. by eapply vlwp_pure_step.
Qed.

Lemma tac_vlwp_bind `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}
    K Δ tid E Φ e :
  envs_entails Δ (vlwp tid E e (λ v, vlwp tid E (fill K (of_val v)) Φ)) →
  envs_entails Δ (vlwp tid E (fill K e) Φ).
Proof. rewrite envs_entails_unseal=> ->. apply vlwp_bind. Qed.

Tactic Notation "vlwp_pure" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (vlwp ?tid ?E ?e ?Q) => reshape_expr e ltac:(fun K e' =>
    unify e' efoc;
    eapply (tac_vlwp_pure K);
    [tc_solve                       (* PureExec *)
    |try done                       (* The pure condition for PureExec *)
    |tc_solve                       (* IntoLaters *)
    |simpl_subst                    (* new goal *)])
   || fail "vlwp_pure: cannot find" efoc "in" e "or" efoc "is not a reduct"
  | _ => fail "vlwp_pure: not a 'vlwp'"
  end.

Tactic Notation "vlwp_bind" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (vlwp ?tid ?E ?e ?Q) => reshape_expr e ltac:(fun K e' =>
    match e' with
    | efoc => unify e' efoc; apply (tac_vlwp_bind K); simpl
    end) || fail "vlwp_bind: cannot find" efoc "in" e
  | _ => fail "vlwp_bind: not a 'vlwp'"
  end.

Tactic Notation "vlwp_rec" := vlwp_pure (App _ _).
Tactic Notation "vlwp_let" := vlwp_rec.
Tactic Notation "vlwp_seq" := vlwp_rec.
Tactic Notation "vlwp_op" := vlwp_pure (BinOp _ _ _).
Tactic Notation "vlwp_if" := vlwp_pure (If _ _ _).
