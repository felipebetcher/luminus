(** The program logic of invariants by level, and its soundness.

    The world of [world.v] is put beside the state of the machine: it holds
    between any two steps, whole, with every invariant closed. A step takes
    it, and gives it back before the next step. So an invariant is open
    across one atomic step, and across no more.

    The logic of the machine is not touched. It is any weakest precondition
    of Iris over any language, with its own state and its own rules. [lwp]
    is the same weakest precondition with the world added to the state, so
    every rule of the machine holds for it, and the soundness of Iris gives
    the soundness of [lwp]. *)

From iris.proofmode Require Import proofmode.
From iris.program_logic Require Export weakestpre.
From iris.program_logic Require Export language.
From iris.program_logic Require Import lifting adequacy.
From luminus.invariants Require Export world.
From iris.prelude Require Import options.

Section logic.
  Context `{!irisGS_gen hlc Λ Σ, !levGS Σ code, !Universe Σ code}.
  Implicit Types (s : stuckness) (E : coPset) (e : expr Λ) (b : nat).
  Implicit Types (Φ : val Λ → iProp Σ).

  Lemma lev_state_interp_mono σ ns κs nt :
    state_interp σ ns κs nt ∗ world ⊢ |={∅}=> state_interp σ (S ns) κs nt ∗ world.
  Proof. iIntros "[H $]". by iApply state_interp_mono. Qed.

  (** The logic of the machine, with the world beside its state. *)
  Definition lev_irisGS : irisGS_gen hlc Λ Σ :=
    IrisG iris_invGS (λ σ ns κs nt, state_interp σ ns κs nt ∗ world)%I
      fork_post num_laters_per_step lev_state_interp_mono.

  (** The weakest precondition of a program that uses invariants by level. *)
  Definition lwp s E e Φ : iProp Σ :=
    wp (Wp:=@wp' hlc Λ Σ lev_irisGS) s E e Φ.

  (** A proof in the logic of the machine is a proof here: the world is
      carried along and never looked at. *)
  Lemma lwp_base s E e Φ : WP e @ s; E {{ Φ }} ⊢ lwp s E e Φ.
  Proof.
    iIntros "H". iLöb as "IH" forall (E e Φ).
    rewrite /lwp (wp_unfold s E e) (wp_unfold (irisGS_gen0:=lev_irisGS) s E e).
    rewrite /wp_pre /=. destruct (to_val e) as [v|] eqn:He; [done|].
    iIntros (σ1 ns κ κs nt) "[Hσ Hw]". iMod ("H" with "Hσ") as "[$ H]".
    iModIntro. iIntros (e2 σ2 efs Hstep) "Hcred".
    iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>". iMod "H". iModIntro.
    iApply (step_fupdN_wand with "H"). iIntros ">($ & H & Hefs)".
    iFrame "Hw". iModIntro. iSplitL "H"; [by iApply "IH"|].
    iApply (big_sepL_impl with "Hefs"). iIntros "!>" (k ef _) "H".
    by iApply "IH".
  Qed.

  (** The atomic step. The step takes the world, runs one atomic instruction
      by the rules of the machine, and gives the world back. Between the two
      the proof may open invariants, and it has to close them all: the world
      it gives back is whole. *)
  Lemma lwp_atomic_world s E e Φ `{!Atomic (stuckness_to_atomicity s) e} :
    to_val e = None →
    (world ={E}=∗ WP e @ s; E {{ v, |={E}=> world ∗ Φ v }}) ⊢ lwp s E e Φ.
  Proof.
    iIntros (He) "H".
    rewrite /lwp (wp_unfold (irisGS_gen0:=lev_irisGS) s E e) /wp_pre He /=.
    iIntros (σ1 ns κ κs nt) "[Hσ Hw]". iMod ("H" with "Hw") as "H".
    rewrite (wp_unfold s E e) /wp_pre He.
    iMod ("H" $! σ1 with "Hσ") as "[$ H]".
    iModIntro. iIntros (e2 σ2 efs Hstep) "Hcred".
    iApply (step_fupdN_wand with "(H [//] Hcred)").
    iIntros ">(Hσ & H & Hefs)".
    iAssert ([∗ list] ef ∈ efs, lwp s ⊤ ef fork_post)%I with "[Hefs]" as "Hefs".
    { iApply (big_sepL_impl with "Hefs"). iIntros "!>" (k ef _) "H".
      by iApply lwp_base. }
    destruct s.
    - rewrite (wp_unfold NotStuck E e2) /wp_pre.
      destruct (to_val e2) as [v2|] eqn:He2.
      + iMod "H" as ">[Hw HΦ]". iModIntro. iFrame "Hσ Hw Hefs".
        rewrite (wp_unfold (irisGS_gen0:=lev_irisGS) NotStuck E e2) /wp_pre He2.
        by iFrame.
      + iMod ("H" $! _ _ [] with "[$]") as "[H _]".
        iDestruct "H" as %(? & ? & ? & ? & ?).
        by edestruct (atomic _ _ _ _ _ Hstep).
    - destruct (atomic _ _ _ _ _ Hstep) as [v <-%of_to_val].
      rewrite wp_value_fupd'. iMod "H" as ">[Hw HΦ]".
      iModIntro. iFrame "Hσ Hw Hefs".
      by iApply (wp_value' (irisGS_gen0:=lev_irisGS)).
  Qed.

  (** The same rule with the [Mask] of the thread: the step hands the mask
      of any bound, and takes it back at that bound. *)
  Lemma lwp_atomic s E e Φ b `{!Atomic (stuckness_to_atomicity s) e} :
    to_val e = None →
    (mask b ={E}=∗ WP e @ s; E {{ v, |={E}=> mask b ∗ Φ v }}) ⊢ lwp s E e Φ.
  Proof.
    iIntros (He) "H". iApply lwp_atomic_world; [done|]. iIntros "Hw".
    iDestruct (world_mask b with "Hw") as "[Hm Hw]".
    iMod ("H" with "Hm") as "H". iModIntro.
    iApply (wp_wand with "H"). iIntros (v) ">[Hm $]". by iApply "Hw".
  Qed.

  (** Tracked moves before an expression that is not yet a value: they need
      no instruction of their own. *)
  Lemma lwp_tracked_world s E e Φ :
    to_val e = None →
    (world ={E}=∗ world ∗ lwp s E e Φ) ⊢ lwp s E e Φ.
  Proof.
    iIntros (He) "H".
    rewrite /lwp (wp_unfold (irisGS_gen0:=lev_irisGS) s E e) /wp_pre He /=.
    iIntros (σ1 ns κ κs nt) "[Hσ Hw]". iMod ("H" with "Hw") as "[Hw H]".
    iApply ("H" with "[$Hσ $Hw]").
  Qed.

  Lemma lwp_tracked s E e Φ b :
    to_val e = None →
    (mask b ={E}=∗ mask b ∗ lwp s E e Φ) ⊢ lwp s E e Φ.
  Proof.
    iIntros (He) "H". iApply lwp_tracked_world; [done|]. iIntros "Hw".
    iDestruct (world_mask b with "Hw") as "[Hm Hw]".
    iMod ("H" with "Hm") as "[Hm $]". by iApply "Hw".
  Qed.

  (** Tracked moves after the last step of an expression. *)
  Lemma lwp_tracked_post_world s E e Φ :
    to_val e = None →
    lwp s E e (λ v, world ={E}=∗ world ∗ Φ v) ⊢ lwp s E e Φ.
  Proof.
    iIntros (He) "H". iLöb as "IH" forall (e He).
    rewrite /lwp !(wp_unfold (irisGS_gen0:=lev_irisGS) s E e) /wp_pre He /=.
    iIntros (σ1 ns κ κs nt) "Hσ". iMod ("H" with "Hσ") as "[$ H]".
    iModIntro. iIntros (e2 σ2 efs Hstep) "Hcred".
    iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>". iMod "H". iModIntro.
    iApply (step_fupdN_wand with "H"). iIntros ">([Hσ Hw] & H & $)".
    destruct (to_val e2) as [v2|] eqn:He2.
    - apply of_to_val in He2 as <-.
      rewrite (wp_value_fupd' (irisGS_gen0:=lev_irisGS)).
      iMod "H" as "H". iMod ("H" with "Hw") as "[$ HΦ]". iFrame "Hσ".
      by iApply (wp_value' (irisGS_gen0:=lev_irisGS)).
    - iFrame "Hσ Hw". iModIntro. by iApply "IH".
  Qed.

  Lemma lwp_tracked_post s E e Φ b :
    to_val e = None →
    lwp s E e (λ v, mask b ={E}=∗ mask b ∗ Φ v) ⊢ lwp s E e Φ.
  Proof.
    iIntros (He) "H". iApply lwp_tracked_post_world; [done|].
    iApply (wp_wand (irisGS_gen0:=lev_irisGS) with "H"). iIntros (v) "H Hw".
    iDestruct (world_mask b with "Hw") as "[Hm Hw]".
    iMod ("H" with "Hm") as "[Hm $]". by iApply "Hw".
  Qed.

  (** The structural rules are those of Iris. *)
  Lemma lwp_value s E Φ v : Φ v ⊢ lwp s E (of_val v) Φ.
  Proof. apply (wp_value' (irisGS_gen0:=lev_irisGS)). Qed.

  Lemma lwp_wand s E e Φ Ψ :
    lwp s E e Φ -∗ (∀ v, Φ v -∗ Ψ v) -∗ lwp s E e Ψ.
  Proof. apply (wp_wand (irisGS_gen0:=lev_irisGS)). Qed.

  Lemma lwp_fupd s E e Φ : (|={E}=> lwp s E e Φ) ⊢ lwp s E e Φ.
  Proof. apply (fupd_wp (irisGS_gen0:=lev_irisGS)). Qed.

  Lemma lwp_bind K `{!LanguageCtx K} s E e Φ :
    lwp s E e (λ v, lwp s E (K (of_val v)) Φ) ⊢ lwp s E (K e) Φ.
  Proof. apply (wp_bind (irisGS_gen0:=lev_irisGS) K). Qed.

  Lemma lwp_pure_step `{!Inhabited (state Λ)} s E e1 e2 φ n Φ :
    PureExec φ n e1 e2 → φ → ▷^n lwp s E e2 Φ ⊢ lwp s E e1 Φ.
  Proof.
    iIntros (??) "H".
    iApply (wp_pure_step_later (irisGS_gen0:=lev_irisGS)); [done|].
    iIntros "!> _". iExact "H".
  Qed.
End logic.

(** * Soundness *)

(** A program proved in this logic is safe on the machine: no thread is ever
    stuck, and a result of the main thread satisfies what was proved of it.
    The proof starts from an empty world, and picks what the codes mean. *)
Theorem lwp_adequacy Σ Λ code `{!invGpreS Σ, !levGpreS Σ code} e σ φ :
  (∀ `{Hinv : !invGS Σ} `{Hlev : !levGS Σ code} κs,
     ⊢ |={⊤}=> ∃
         (stateI : state Λ → list (observation Λ) → iProp Σ)
         (fork_post : val Λ → iProp Σ)
         (U : Universe Σ code),
       let base : irisGS Λ Σ :=
           IrisG Hinv (λ σ _ κs _, stateI σ κs) fork_post (λ _, 0)
                 (λ _ _ _ _, fupd_intro _ _)
       in
       stateI σ κs ∗ lwp NotStuck ⊤ e (λ v, ⌜φ v⌝)) →
  adequate NotStuck e σ (λ v _, φ v).
Proof.
  intros Hwp. apply adequate_alt; intros t2 σ2 [n [κs ?]]%erased_steps_nsteps.
  eapply (wp_strong_adequacy Σ _); [|done]. intros Hinv.
  iMod (reg_init (code:=code)) as (γ) "Hr".
  iMod (Hwp Hinv (LevGS Σ code _ γ) κs) as (stateI fork_post U) "[Hσ Hwp]".
  iDestruct (reg_rest_world with "Hr") as "Hw".
  pose (base := IrisG Hinv (λ σ _ κs _, stateI σ κs) fork_post (λ _, 0)
                  (λ _ _ _ _, fupd_intro _ _) : irisGS Λ Σ).
  iExists (λ σ _ κs _, stateI σ κs ∗ world)%I, [(λ v, ⌜φ v⌝%I)], fork_post,
    (lev_state_interp_mono (irisGS_gen0:=base)) => /=.
  iFrame "Hσ Hw". iSplitL "Hwp"; [by iFrame|].
  iIntros "!>" (e2 t2' -> ? ?) "_ H _".
  iApply fupd_mask_intro_discard; [done|]. iSplit; [|done].
  iDestruct (big_sepL2_cons_inv_r with "H") as (e' ? ->) "[Hwp H]".
  iDestruct (big_sepL2_nil_inv_r with "H") as %->.
  iIntros (v2 t2'' [= -> <-]). by rewrite to_of_val.
Qed.
