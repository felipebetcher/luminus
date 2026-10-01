(** The program logic of invariants by level, and its soundness.

    The family [Shared] of [world.v] is put beside the state of the machine:
    it holds between any two steps, whole, with every invariant closed. A
    step takes it, and gives it back before the next step. So an invariant
    of that family is open across one atomic step, and across no more.

    What is put beside the state is [at_rest]. This file asks nothing of it,
    so it serves every logic the world is built in: [plain.v] puts there the
    world over the propositions of Iris, and [weak.v] the world over the
    propositions of weak memory.

    The logic of the machine is not touched. It is any weakest precondition
    of Iris over any language, with its own state and its own rules. [lwp]
    is the same weakest precondition with the world added to the state, so
    every rule of the machine holds for it, and the soundness of Iris gives
    the soundness of [lwp]. *)

From iris.bi Require Export embedding.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Export own.
From iris.program_logic Require Export weakestpre.
From iris.program_logic Require Export language.
From iris.program_logic Require Import lifting adequacy.
From luminus.invariants Require Export world.
From iris.prelude Require Import options.

(** What holds between two steps of the machine, beside its state. *)
Class AtRest (Σ : gFunctors) := at_rest : iProp Σ.

Section logic.
  Context `{!irisGS_gen hlc Λ Σ, !AtRest Σ}.
  Implicit Types (s : stuckness) (E : coPset) (e : expr Λ) (b : nat).
  Implicit Types (Φ : val Λ → iProp Σ).
  Local Abbreviation world := at_rest.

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

  (** The structural rules are those of Iris. *)
  Lemma lwp_value s E Φ v : Φ v ⊢ lwp s E (of_val v) Φ.
  Proof. apply (wp_value' (irisGS_gen0:=lev_irisGS)). Qed.

  Lemma lwp_wand s E e Φ Ψ :
    lwp s E e Φ -∗ (∀ v, Φ v -∗ Ψ v) -∗ lwp s E e Ψ.
  Proof. apply (wp_wand (irisGS_gen0:=lev_irisGS)). Qed.

  Lemma lwp_strong_mono s E e Φ Ψ :
    lwp s E e Φ -∗ (∀ v, Φ v ={E}=∗ Ψ v) -∗ lwp s E e Ψ.
  Proof. by apply (wp_strong_mono (irisGS_gen0:=lev_irisGS)). Qed.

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
    The proof gives the logic of the machine, the state of the machine and
    what is beside it. *)
Theorem lwp_adequacy Σ Λ `{!invGpreS Σ} e σ φ (laters : nat → nat) :
  (∀ `{Hinv : !invGS Σ} κs,
     ⊢ |={⊤}=> ∃ (base : irisGS Λ Σ) (R : AtRest Σ),
       ⌜iris_invGS = Hinv⌝ ∗ ⌜num_laters_per_step = laters⌝ ∗
       state_interp σ 0 κs 0 ∗ at_rest ∗ lwp NotStuck ⊤ e (λ v, ⌜φ v⌝)) →
  adequate NotStuck e σ (λ v _, φ v).
Proof.
  intros Hwp. apply adequate_alt; intros t2 σ2 [n [κs ?]]%erased_steps_nsteps.
  eapply (wp_strong_adequacy_gen HasLc Σ _ _ _ _ _ _ _ _ _ laters); [|done].
  intros Hinv.
  iMod (Hwp Hinv κs) as (base R) "(%Hi & %Hl & Hσ & Hw & Hwp)".
  destruct base as [inv' stateI fork_post laters' mono].
  cbv [iris_invGS num_laters_per_step] in Hi, Hl. simpl.
  subst inv' laters'.
  pose (base := IrisG Hinv stateI fork_post laters mono : irisGS Λ Σ).
  iExists (λ σ ns κs nt, stateI σ ns κs nt ∗ at_rest)%I, [(λ v, ⌜φ v⌝%I)],
    fork_post, (lev_state_interp_mono (irisGS_gen0:=base)) => /=.
  iFrame "Hσ Hw". iSplitL "Hwp"; [by iFrame|].
  iIntros "!>" (e2 t2' -> ? ?) "_ H _".
  iApply fupd_mask_intro_discard; [done|]. iSplit; [|done].
  iDestruct (big_sepL2_cons_inv_r with "H") as (e' ? ->) "[Hwp H]".
  iDestruct (big_sepL2_nil_inv_r with "H") as %->.
  iIntros (v2 t2'' [= -> <-]). by rewrite to_of_val.
Qed.
