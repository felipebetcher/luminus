(** The thread that runs.

    The library names a thread by a [ThreadId], and ties the thread that
    runs to a token: every instruction takes [Mask(thread, bound)] and gives
    it back, so the [thread] in the type of a [Pending] or of a [Released]
    is the thread that runs the instruction.

    On the machine a thread has a view, what it has seen, and the logic
    keeps that view in ghost state under the name of the thread. [vlwp]
    holds the whole of it. Here it is cut in two halves. [thread_wp], the weakest
    precondition of a thread, holds one. [running th] is the other: it says
    that the view of the thread is below what its holder has seen. A step
    of the machine needs both halves, so no instruction of a thread runs
    without the [running] of that thread, and the [running] of another
    thread is of no use to it. A [Mask] holds the [running] of its thread
    ([std/invariant.v]): holding it is running as that thread.

    [instr] is one instruction, as [thread_wp] is a program: the weakest
    precondition of the machine, with one half of the view. An instruction
    of the machine is an [instr] for the holder of [running]
    ([instr_run]). *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import rocq_tactics reduction.
From iris.proofmode Require Import proofmode monpred.
From iris.program_logic Require Import lifting ectx_lifting.
From gpfsl.algebra Require Import lattice_cmra.
From luminus.invariants Require Export weak.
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

(** [ThreadId]: the name of the view of the thread, and the key of its
    family of invariants. *)
Record thread := ThreadId { thread_tid : thread_id; thread_key : nat }.

Section thread.
  Context `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (th : thread) (tid : thread_id) (E : coPset) (e : expr).
  Implicit Types (v : val) (Φ Ψ : val → vProp) (P Q : vProp) (b : nat).
  Implicit Types (𝓥 : threadView) (V : view).

  (** * The two halves of the view of a thread *)

  Lemma thread_auth_halves tid 𝓥 :
    own tid (● to_latT 𝓥) ⊣⊢
    own tid (●{#1/2} to_latT 𝓥) ∗ own tid (●{#1/2} to_latT 𝓥).
  Proof. by rewrite -own_op -auth_auth_dfrac_op dfrac_op_own Qp.half_half. Qed.

  Lemma thread_auth_join tid 𝓥1 𝓥2 :
    own tid (●{#1/2} to_latT 𝓥1) -∗ own tid (●{#1/2} to_latT 𝓥2) -∗
    ⌜𝓥1 ⊑ 𝓥2⌝ ∗ own tid (● to_latT 𝓥2).
  Proof.
    iIntros "H1 H2".
    iDestruct (own_valid_2 with "H1 H2") as %Hv%auth_auth_dfrac_op_inv.
    apply (inj to_latT) in Hv. iSplit; [iPureIntro; by rewrite Hv|].
    iApply thread_auth_halves. iFrame "H2". by rewrite Hv.
  Qed.

  (** [running th]: the thread [th] is the one that runs, and its view is
      below what the holder has seen. *)
  Program Definition running th : vProp :=
    MonPred (λ V, ∃ 𝓥, ⌜𝓥.(cur) ⊑ V⌝ ∗
      own (thread_tid th) (●{#1/2} to_latT 𝓥))%I _.
  Next Obligation.
    intros th V1 V2 HV. iIntros "(%𝓥 & %H𝓥 & H)". iExists 𝓥. iFrame "H".
    iPureIntro. by etrans.
  Qed.

  (** The weakest precondition of a thread: that of [vlwp], with one half
      of the view of the thread. *)
  Program Definition thread_wp th E e Φ : vProp :=
    MonPred (λ V,
      ∀ 𝓥, ⌜V ⊑ 𝓥.(cur)⌝ -∗ own (thread_tid th) (●{#1/2} to_latT 𝓥) -∗
        seen 𝓥 -∗
        lwp NotStuck E (e at 𝓥)%E
          (λ v𝓥', let '(v at 𝓥') := v𝓥' return _ in
            ⌜𝓥 ⊑ 𝓥'⌝ ∗ seen 𝓥' ∗
            own (thread_tid th) (●{#1/2} to_latT 𝓥') ∗
            (Φ v) 𝓥'.(cur))%V)%I _.
  Next Obligation. solve_proper. Qed.

  (** One instruction of a thread: the weakest precondition of the
      machine, with one half of the view of the thread. *)
  Program Definition instr th E e Φ : vProp :=
    MonPred (λ V,
      ∀ 𝓥, ⌜V ⊑ 𝓥.(cur)⌝ -∗ own (thread_tid th) (●{#1/2} to_latT 𝓥) -∗
        seen 𝓥 -∗
        WP e at 𝓥 @ E {{ λ v𝓥', let '(v at 𝓥') := v𝓥' return _ in
            ⌜𝓥 ⊑ 𝓥'⌝ ∗ seen 𝓥' ∗
            own (thread_tid th) (●{#1/2} to_latT 𝓥') ∗
            (Φ v) 𝓥'.(cur) }})%I%V _.
  Next Obligation. solve_proper. Qed.

  (** * An instruction needs the thread that runs *)

  (** An instruction of the machine, proved for the thread [th], is an
      instruction of [th] for the holder of its [running], which comes
      back after it. *)
  Lemma instr_run th E e Φ :
    ↑histN ⊆ E →
    running th -∗ WP e @ thread_tid th; E {{ Φ }} -∗
    instr th E e (λ v, running th ∗ Φ v).
  Proof.
    intros ?. iStartProof (iProp _). iIntros (V) "(%𝓥m & %Hm & Hm)".
    iIntros (V1 Ext1) "H". rewrite wp_eq /wp_def /=.
    iIntros (𝓥 Ext) "H𝓥 #s".
    iDestruct (thread_auth_join with "Hm H𝓥") as "[_ H𝓥]".
    iDestruct ("H" $! 𝓥 Ext with "H𝓥 s") as "H".
    iDestruct (wp_larger_view_post with "H") as "H".
    iDestruct (wp_seen_post with "s H") as "H"; [done|].
    iApply (iwp_wand with "H"). iIntros ([v 𝓥']) "(#s' & %Le & H𝓥' & HΦ)".
    iDestruct (thread_auth_halves with "H𝓥'") as "[H1 H2]".
    iFrame "s' H1 HΦ". iSplit; [done|]. iExists 𝓥'. by iFrame "H2".
  Qed.

  Lemma instr_wand th E e Φ Ψ :
    instr th E e Φ -∗ (∀ v, Φ v -∗ Ψ v) -∗ instr th E e Ψ.
  Proof.
    iStartProof (iProp _). iIntros (V) "H". iIntros (V1 Ext1) "HΦ".
    iIntros (𝓥 Ext) "H𝓥 #s".
    iSpecialize ("H" $! 𝓥 with "[%] H𝓥 s"); [by etrans|].
    iApply (iwp_wand with "H"). iIntros ([v 𝓥']) "(%Le & $ & $ & H)".
    iSplit; [done|]. iSpecialize ("HΦ" $! v).
    assert (V1 ⊑ 𝓥'.(cur)) as Hle.
    { etrans; [exact Ext|]. by apply cur_mono. }
    iDestruct (monPred_mono _ _ _ Hle with "HΦ") as "HΦ".
    by iApply "HΦ".
  Qed.

  (** * The structural rules *)

  Lemma thread_wp_value th E Φ v : Φ v ⊢ thread_wp th E (of_val v) Φ.
  Proof.
    iStartProof (iProp _). iIntros (V) "HΦ". iIntros (𝓥 Ext) "H𝓥 #s".
    iApply (lwp_value _ _ _ (v at 𝓥)%V). iFrame "s H𝓥". iSplit; [done|].
    by iApply (monPred_mono with "HΦ").
  Qed.

  Lemma thread_wp_value_into th E Φ e v : IntoVal e v → Φ v ⊢ thread_wp th E e Φ.
  Proof. intros <-. apply thread_wp_value. Qed.

  Lemma thread_wp_strong_mono th E e Φ Ψ :
    thread_wp th E e Φ -∗ (∀ v, Φ v ={E}=∗ Ψ v) -∗ thread_wp th E e Ψ.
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

  Lemma thread_wp_wand th E e Φ Ψ :
    thread_wp th E e Φ -∗ (∀ v, Φ v -∗ Ψ v) -∗ thread_wp th E e Ψ.
  Proof.
    iIntros "H HΦ". iApply (thread_wp_strong_mono with "H").
    iIntros (v) "H !>". by iApply "HΦ".
  Qed.

  Lemma fupd_thread_wp th E e Φ : (|={E}=> thread_wp th E e Φ) ⊢ thread_wp th E e Φ.
  Proof.
    iStartProof (iProp _). iIntros (V) "H". iIntros (𝓥 Ext) "H𝓥 #s".
    iApply lwp_fupd. iMod "H". iModIntro. by iApply ("H" with "[//] H𝓥").
  Qed.

  Global Instance elim_modal_bupd_thread_wp p th E e P Φ :
    ElimModal True p false (|==> P) P (thread_wp th E e Φ) (thread_wp th E e Φ).
  Proof.
    by rewrite /ElimModal bi.intuitionistically_if_elim
      (bupd_fupd E) fupd_frame_r bi.wand_elim_r fupd_thread_wp.
  Qed.

  Global Instance elim_modal_fupd_thread_wp p th E e P Φ :
    ElimModal True p false (|={E}=> P) P (thread_wp th E e Φ) (thread_wp th E e Φ).
  Proof.
    by rewrite /ElimModal bi.intuitionistically_if_elim
      fupd_frame_r bi.wand_elim_r fupd_thread_wp.
  Qed.

  Lemma thread_wp_bind K th E e Φ :
    thread_wp th E e (λ v, thread_wp th E (fill K (of_val v)) Φ) ⊢ thread_wp th E (fill K e) Φ.
  Proof.
    iStartProof (iProp _). iIntros (V) "H". iIntros (𝓥 Ext) "H𝓥 #s".
    iSpecialize ("H" $! 𝓥 Ext with "H𝓥 s").
    rewrite fill_base_nopro. iApply lwp_bind. iApply (lwp_wand with "H").
    iIntros ([v 𝓥']) "(%Le & #s' & H𝓥' & H)". rewrite -fill_base_nopro.
    iSpecialize ("H" $! 𝓥' with "[//] H𝓥' s'"). iApply (lwp_wand with "H").
    iIntros ([w 𝓥'']) "(%Le' & $ & $ & $)". iPureIntro. by etrans.
  Qed.

  Lemma thread_wp_pure_step K th E e1 e2 φ k Φ :
    (∀ 𝓥, PureExec φ k (e1 at 𝓥) (e2 at 𝓥)) → φ →
    ▷^k thread_wp th E (fill K e2) Φ ⊢ thread_wp th E (fill K e1) Φ.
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

  (** * Instructions *)

  (** An instruction of a thread is a step of its program. *)
  Lemma thread_wp_instr th E e Φ : instr th E e Φ ⊢ thread_wp th E e Φ.
  Proof.
    iStartProof (iProp _). iIntros (V) "H". iIntros (𝓥 Ext) "H𝓥 #s".
    iApply lwp_base. iApply ("H" $! 𝓥 Ext with "H𝓥 s").
  Qed.

  (** One atomic instruction, with the mask of the family [Shared] lent
      across it at any bound. Between the two the proof may open
      invariants, and it has to close them all. *)
  Lemma thread_wp_atomic th E e Φ b `{!Atomic e} :
    to_val e = None →
    (mask Shared b ={E}=∗ instr th E e (λ v, |={E}=> mask Shared b ∗ Φ v)) ⊢
    thread_wp th E e Φ.
  Proof.
    intros He. iStartProof (iProp _). iIntros (V) "H".
    iIntros (𝓥 Ext) "H𝓥 #s".
    iApply lwp_atomic_world; [by rewrite /= /nopro_lang.to_val /= He|].
    iIntros "[[%V0 Hw] Hp]".
    iDestruct (objective_at _ _ 𝓥.(cur) with "Hw") as "Hw".
    iDestruct (monPred_in_entails _ _ (closed_mask Shared b) with "Hw") as "Hw".
    rewrite monPred_at_sep monPred_at_wand. iDestruct "Hw" as "[Hm Hw]".
    rewrite monPred_at_wand. iSpecialize ("H" $! 𝓥.(cur) with "[//] Hm").
    rewrite monPred_at_fupd. iMod "H". iModIntro.
    iSpecialize ("H" $! 𝓥 with "[//] H𝓥 s").
    iApply (iwp_wand with "H"). iIntros ([v 𝓥']) "(%Le & #s' & H𝓥' & H)".
    rewrite monPred_at_fupd monPred_at_sep. iMod "H" as "[Hm HΦ]". iModIntro.
    iFrame "s' H𝓥' HΦ Hp". iSplitL; [|done]. iExists 𝓥'.(cur).
    iApply ("Hw" with "[%] Hm"). by apply cur_mono.
  Qed.

  (** The same, with the whole family [Shared] lent across the step: the
      mask at the top, every level of the family closed. *)
  Lemma thread_wp_atomic_closed th E e Φ `{!Atomic e} :
    to_val e = None →
    (closed Shared ={E}=∗ instr th E e (λ v, |={E}=> closed Shared ∗ Φ v)) ⊢
    thread_wp th E e Φ.
  Proof.
    intros He. iStartProof (iProp _). iIntros (V) "H".
    iIntros (𝓥 Ext) "H𝓥 #s".
    iApply lwp_atomic_world; [by rewrite /= /nopro_lang.to_val /= He|].
    iIntros "[[%V0 Hw] Hp]".
    iDestruct (objective_at _ _ 𝓥.(cur) with "Hw") as "Hw".
    rewrite monPred_at_wand. iSpecialize ("H" $! 𝓥.(cur) with "[//] Hw").
    rewrite monPred_at_fupd. iMod "H". iModIntro.
    iSpecialize ("H" $! 𝓥 with "[//] H𝓥 s").
    iApply (iwp_wand with "H"). iIntros ([v 𝓥']) "(%Le & #s' & H𝓥' & H)".
    rewrite monPred_at_fupd monPred_at_sep. iMod "H" as "[Hw HΦ]". iModIntro.
    iFrame "s' H𝓥' HΦ Hp". iSplitL; [|done]. by iExists 𝓥'.(cur).
  Qed.

  Lemma thread_wp_tracked_closed th E e Φ :
    to_val e = None →
    (closed Shared ={E}=∗ closed Shared ∗ thread_wp th E e Φ) ⊢
    thread_wp th E e Φ.
  Proof.
    intros He. iStartProof (iProp _). iIntros (V) "H".
    iIntros (𝓥 Ext) "H𝓥 #s".
    iApply lwp_tracked_world; [by rewrite /= /nopro_lang.to_val /= He|].
    iIntros "[[%V0 Hw] Hp]".
    iDestruct (objective_at _ _ 𝓥.(cur) with "Hw") as "Hw".
    rewrite monPred_at_wand. iSpecialize ("H" $! 𝓥.(cur) with "[//] Hw").
    rewrite monPred_at_fupd monPred_at_sep. iMod "H" as "[Hw H]". iModIntro.
    iFrame "Hp". iSplitL "Hw"; [by iExists 𝓥.(cur)|].
    by iApply ("H" with "[//] H𝓥").
  Qed.

  (** Tracked moves with no instruction, before an expression that is not
      yet a value, and after its last step. *)
  Lemma thread_wp_tracked th E e Φ b :
    to_val e = None →
    (mask Shared b ={E}=∗ mask Shared b ∗ thread_wp th E e Φ) ⊢ thread_wp th E e Φ.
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

  Lemma thread_wp_tracked_post th E e Φ b :
    to_val e = None →
    thread_wp th E e (λ v, mask Shared b ={E}=∗ mask Shared b ∗ Φ v) ⊢
    thread_wp th E e Φ.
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

  (** The invariant of the machine's memory is at hand before any step. *)
  Lemma thread_wp_hist_inv th E e Φ :
    to_val e = None → (⎡hist_inv⎤ -∗ thread_wp th E e Φ) ⊢ thread_wp th E e Φ.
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

  (** * The two weakest preconditions *)

  (** A proof with the whole view, for the thread [th], is a proof of the
      thread for the holder of its [running]. *)
  Lemma thread_wp_run th E e Φ :
    running th -∗ vlwp (thread_tid th) E e Φ -∗
    thread_wp th E e (λ v, running th ∗ Φ v).
  Proof.
    iStartProof (iProp _). iIntros (V) "(%𝓥m & %Hm & Hm)".
    iIntros (V1 Ext1) "H". rewrite /vlwp /=. iIntros (𝓥 Ext) "H𝓥 #s".
    iDestruct (thread_auth_join with "Hm H𝓥") as "[_ H𝓥]".
    iSpecialize ("H" $! 𝓥 Ext with "H𝓥 s"). iApply (lwp_wand with "H").
    iIntros ([v 𝓥']) "(%Le & $ & H𝓥' & HΦ)".
    iDestruct (thread_auth_halves with "H𝓥'") as "[H1 H2]".
    iFrame "H1 HΦ". iSplit; [done|]. iExists 𝓥'. by iFrame "H2".
  Qed.

  (** A proof of a thread from its [running], whatever the name of its
      view, is a proof with the whole view. The view of the thread is kept
      under a new name, cut in two. *)
  Lemma thread_wp_vlwp k tid E e Φ :
    (∀ tid', running (ThreadId tid' k) -∗ thread_wp (ThreadId tid' k) E e Φ) ⊢
    vlwp tid E e Φ.
  Proof.
    iStartProof (iProp _). iIntros (V) "H". rewrite /vlwp /=.
    iIntros (𝓥 Ext) "H𝓥 #s". iApply lwp_fupd.
    iMod (own_alloc (● to_latT 𝓥)) as (tid') "H2"; [by apply auth_auth_valid|].
    iDestruct (thread_auth_halves with "H2") as "[Ha Hb]".
    iSpecialize ("H" $! tid').
    rewrite monPred_at_wand.
    iSpecialize ("H" $! 𝓥.(cur) with "[//] [Ha]").
    { iExists 𝓥. by iFrame "Ha". }
    iSpecialize ("H" $! 𝓥 with "[//] Hb s"). iModIntro.
    iApply (lwp_strong_mono with "H").
    iIntros ([v 𝓥']) "(%Le & $ & _ & $)".
    iMod (own_lat_auth_update _ _ _ Le with "H𝓥") as "[$ _]". done.
  Qed.

  (** * What a thread released *)

  (** What the thread that runs released is at a view that it has seen,
      and it has released that view. It is a tracked move: the [running]
      of the thread is what says that its holder has seen the view. *)
  Lemma running_released_view th P :
    running th -∗ △{thread_tid th} P -∗
    ∃ V, ⊒V ∗ △{thread_tid th} (⊒V) ∗ @{V} P ∗ running th.
  Proof.
    iStartProof (iProp _). iIntros (V0) "(%𝓥m & %Hm & Hm)".
    iIntros (V1 Ext1) "RP". rewrite rel_mod_eq /rel_mod_def /=.
    iDestruct "RP" as (𝓥) "[#HH𝓥 RP]". rewrite view_at_unfold_2.
    iDestruct (own_valid_2 with "Hm HH𝓥")
      as %[_ [Sub%latT_included _]]%auth_both_dfrac_valid_discrete.
    simpl in Sub. iExists 𝓥.(rel). iSplit; [|iSplit; [|iSplitL "RP"]].
    - iPureIntro. etrans; [apply rel_cur|]. etrans; [by apply cur_mono|].
      by etrans.
    - iExists 𝓥. iFrame "HH𝓥". by iPureIntro.
    - rewrite view_at_unfold_2. iFrame "RP".
    - iExists 𝓥m. iFrame "Hm". iPureIntro. by etrans.
  Qed.
End thread.

Global Typeclasses Opaque running thread_wp instr.
Global Arguments thread_wp {_ _ _ _ _} _ _ _%_E _.
Global Arguments instr {_ _} _ _ _%_E _.
Global Arguments running {_ _} _.

(** * Tactics *)

Lemma tac_thread_wp_pure `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}
    K Δ Δ' th E e1 e2 φ n Φ :
  (∀ 𝓥, PureExec φ n (e1 at 𝓥) (e2 at 𝓥)) →
  φ →
  MaybeIntoLaterNEnvs n Δ Δ' →
  envs_entails Δ' (thread_wp th E (fill K e2) Φ) →
  envs_entails Δ (thread_wp th E (fill K e1) Φ).
Proof.
  rewrite envs_entails_unseal=> Hexec ?? HΔ'. rewrite into_laterN_env_sound /=.
  rewrite HΔ'. by eapply thread_wp_pure_step.
Qed.

Lemma tac_thread_wp_bind `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}
    K Δ th E Φ e :
  envs_entails Δ (thread_wp th E e (λ v, thread_wp th E (fill K (of_val v)) Φ)) →
  envs_entails Δ (thread_wp th E (fill K e) Φ).
Proof. rewrite envs_entails_unseal=> ->. apply thread_wp_bind. Qed.

Tactic Notation "thread_wp_pure" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (thread_wp ?th ?E ?e ?Q) => reshape_expr e ltac:(fun K e' =>
    unify e' efoc;
    eapply (tac_thread_wp_pure K);
    [tc_solve                       (* PureExec *)
    |try done                       (* The pure condition for PureExec *)
    |tc_solve                       (* IntoLaters *)
    |simpl_subst                    (* new goal *)])
   || fail "thread_wp_pure: cannot find" efoc "in" e "or" efoc "is not a reduct"
  | _ => fail "thread_wp_pure: not a 'thread_wp'"
  end.

Tactic Notation "thread_wp_bind" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (thread_wp ?th ?E ?e ?Q) => reshape_expr e ltac:(fun K e' =>
    match e' with
    | efoc => unify e' efoc; apply (tac_thread_wp_bind K); simpl
    end) || fail "thread_wp_bind: cannot find" efoc "in" e
  | _ => fail "thread_wp_bind: not a 'thread_wp'"
  end.

Tactic Notation "thread_wp_rec" := thread_wp_pure (App _ _).
Tactic Notation "thread_wp_let" := thread_wp_rec.
Tactic Notation "thread_wp_seq" := thread_wp_rec.
Tactic Notation "thread_wp_op" := thread_wp_pure (BinOp _ _ _).
Tactic Notation "thread_wp_if" := thread_wp_pure (If _ _ _).
