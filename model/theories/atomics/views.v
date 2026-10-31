(** What a thread has seen: the tokens and the moves of [std/atomic.lus]
    that speak of views, and the fences.

    A view is what a thread has seen of the writes of the machine. A write
    carries a view, and a thread that reads the write with [.Acquire] has
    then seen that view.

    | The library | The logic |
    | [In(v)] | [⊒V]: the thread has seen [V]. A fact, of this thread. |
    | [At(P, v)] | [@{V} P]: [P] as a thread that has seen [V] holds it. |
    | [Pending(P, thread)] | [▽{tid} P]: [P], once the thread acquires. The
                             tuple of the library reads as it by
                             [pending_eq]. |
    | [Released(P, thread)] | [△{tid} P]: [P], at what the thread released,
                              by [released_eq]. |

    [At(P, v)] does not depend on what a thread has seen, whatever [P] is.
    So it is what the content of an invariant of the kind [.Atomic] holds
    of a token that does. *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.threads Require Export soundness.
From luminus.gpfsl.logic Require Import lifting proofmode relacq.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.

Section views.
  Context {code : Type} `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (P Q : vProp) (V : view) (tid : thread_id).
  Implicit Types (Φ : val → vProp).

  (** ** [At] and [In] *)

  (** What a thread holds, it holds at a view it has seen. *)
  Lemma at_intro P : P ⊢ ∃ V, ⊒V ∗ @{V} P.
  Proof. iIntros "H". iDestruct (view_at_intro with "H") as (V) "[$ $]". Qed.

  (** A thread that has seen the view takes the content. *)
  Lemma at_elim P V : ⊒V -∗ @{V} P -∗ P.
  Proof. apply view_at_elim. Qed.

  (** A stamp moves to a later view, and a thread that has seen a view has
      seen every earlier one. *)
  Lemma at_mono P V1 V2 : V1 ⊑ V2 → @{V1} P ⊢ @{V2} P.
  Proof. apply view_at_mono_2. Qed.
  Lemma in_mono V1 V2 : V1 ⊑ V2 → ⊒V2 ⊢@{vPropI Σ} ⊒V1.
  Proof. intros. by apply monPred_in_mono. Qed.

  (** The order of views. *)
  Lemma view_le_refl V : V ⊑ V.
  Proof. done. Qed.
  Lemma view_le_trans V1 V2 V3 : V1 ⊑ V2 → V2 ⊑ V3 → V1 ⊑ V3.
  Proof. intros. by etrans. Qed.

  (** Every thread has seen the empty view, and has seen the join of two
      views it has seen. *)
  Lemma in_none : ⊢@{vPropI Σ} ⊒(∅ : view).
  Proof. iApply monPred_in_bot. Qed.
  Lemma in_join V1 V2 : ⊒V1 -∗ ⊒V2 -∗ ⊒(V1 ⊔ V2) : vProp.
  Proof. iIntros "H1 H2". iApply monPred_in_view_op. iFrame. Qed.

  (** [Sees(v)] is [⊒V] held as a token: it is made of the fact, gives the
      fact and keeps itself, and goes. It is not objective
      ([token_objective] of [TIn]), so it crosses to another thread only
      under a stamp, as any token that is not. *)
  Lemma sees_intro V : ⊒V ⊢@{vPropI Σ} ⊒V.
  Proof. done. Qed.
  Lemma sees_elim V : ⊒V ⊢@{vPropI Σ} ⊒V ∗ ⊒V.
  Proof. iIntros "#H". iFrame "H". Qed.
  Lemma sees_forget V : ⊒V ⊢@{vPropI Σ} emp.
  Proof. iIntros "_". done. Qed.

  (** A stamp is cut and joined as its content is. *)
  Lemma at_sep P Q V : @{V} (P ∗ Q) ⊣⊢ @{V} P ∗ @{V} Q.
  Proof. apply view_at_sep. Qed.

  (** A content that does not depend on what a thread has seen needs no
      stamp: a fact of an invariant, a [Stake], a token of ghost state, a
      [Cell]. *)
  Lemma at_objective P V `{!Objective P} : @{V} P ⊣⊢ P.
  Proof. by apply view_at_objective_iff. Qed.

  (** A function value is proved from what its lambda captures, [H]. Where
      [H] is objective, so is what is proved of the function, at every view:
      any thread may call it. So a function type is objective ([lang.md]
      3.8) when no lambda captures a fact that is not ([lang.md] 2.5). *)
  Lemma objective_capture (H S : vProp) `{!Objective H} : (H ⊢ S) → H ⊢ <obj> S.
  Proof.
    intros HS. rewrite {1}(objective_objectively H).
    by apply monPred_objectively_mono.
  Qed.

  (** What a thread has seen is objective only where it has seen nothing:
      a lambda that captured an [In] would carry the view of its thread to
      any thread that calls it. *)
  Lemma in_capture_not_objective V :
    (⊒V ⊢@{vPropI Σ} <obj> ⊒V) → ⊢@{vPropI Σ} ⊒V.
  Proof.
    intros [HS]. constructor=> V0. iIntros "_".
    iPoseProof (HS V with "[]") as "H"; [by rewrite monPred_at_in|].
    rewrite monPred_at_objectively. iApply "H".
  Qed.

  (** A tracked function that captures nothing is run under a stamp. *)
  Lemma at_step P Q V : (P ⊢ |==> Q) → @{V} P ⊢ |==> @{V} Q.
  Proof.
    intros HPQ. iIntros "H". iApply view_at_bupd.
    by iApply (view_at_mono with "H").
  Qed.

  (** A tracked function that captures [C] is run under a stamp where [C]
      is objective, as every capture is ([lang.md] 2.5): [C] holds at the
      view of the stamp as it holds at the view of the caller. *)
  Lemma at_step_capture C P Q V `{!Objective C} :
    (C ∗ P ⊢ |==> Q) → C ∗ @{V} P ⊢ |==> @{V} Q.
  Proof.
    intros HPQ. iIntros "[HC HP]".
    iAssert (@{V} C)%I with "[HC]" as "HC"; [by rewrite at_objective|].
    iApply (at_step (C ∗ P) Q V HPQ). rewrite at_sep. iFrame.
  Qed.

  (** ** A function value *)

  (** The value of a tracked function type from [P] to [Q]: a closure. A
      lambda captures erased variables only, each a fact that is
      objective ([lang.md] 2.5, 3.8), so what it captures is a [C] that is
      persistent and objective, and its body is an update from [C] and
      [P]. A lambda that captures nothing has [C] true. *)
  Definition tracked_fn P Q : vProp :=
    ∃ C : vProp, ⌜Objective C ∧ Persistent C ∧ (C ∗ P ⊢ |==> Q)⌝ ∗ C.

  Global Instance tracked_fn_persistent P Q : Persistent (tracked_fn P Q).
  Proof.
    rewrite /Persistent /tracked_fn. iIntros "(%C & %HC & HC)".
    destruct HC as (? & ? & ?). iDestruct "HC" as "#HC". iModIntro.
    iExists C. iFrame "HC". by iPureIntro.
  Qed.

  (** A lambda, from what it captures. *)
  Lemma tracked_fn_capture C P Q `{!Objective C, !Persistent C} :
    (C ∗ P ⊢ |==> Q) → C ⊢ tracked_fn P Q.
  Proof. iIntros (HPQ) "HC". iExists C. by iFrame. Qed.

  Lemma tracked_fn_intro P Q : (P ⊢ |==> Q) → ⊢ tracked_fn P Q.
  Proof.
    intros HPQ. iExists True%I. iSplit; [|done]. iPureIntro.
    split_and!; [apply _|apply _|]. by rewrite left_id.
  Qed.

  (** A function value is objective: it goes to another thread as it is
      ([lang.md] 3.8). *)
  Global Instance tracked_fn_objective P Q : Objective (tracked_fn P Q).
  Proof.
    intros i j. rewrite /tracked_fn !monPred_at_exist.
    iIntros "[%C H]". iExists C. rewrite !monPred_at_sep !monPred_at_pure.
    iDestruct "H" as "[%HC H]". iSplit; [done|]. destruct HC as [? _].
    by iApply (objective_at with "H").
  Qed.

  (** [at_step], with [step] a function value. *)
  Lemma at_step_fn P Q V : tracked_fn P Q ∗ @{V} P ⊢ |==> @{V} Q.
  Proof.
    iIntros "[(%C & %HC & HC) HP]". destruct HC as (? & _ & HPQ).
    iApply (at_step_capture C P Q V HPQ with "[$HC $HP]").
  Qed.

  (** ** [Pending] *)

  (** What was published at a view that the thread will have seen once it
      acquires is pending. *)
  Lemma pending_at P tid V : ▽{tid} (⊒V) -∗ @{V} P -∗ ▽{tid} P.
  Proof. apply acq_at_intro. Qed.

  (** A content that does not depend on what a thread has seen is not
      pending: this is what [.Relaxed] moves. *)
  Lemma pending_objective P tid `{!Objective P} : ▽{tid} P ⊢ P.
  Proof.
    iIntros "H". iApply (monPred_objectively_elim P).
    iApply acq_objectively_elim. iApply (acq_mono with "H").
    by apply objective_objectively.
  Qed.

  Lemma pending_sep P Q tid : ▽{tid} (P ∗ Q) ⊣⊢ ▽{tid} P ∗ ▽{tid} Q.
  Proof. by rewrite acq_sep. Qed.

  (** [Pending(P, thread)] is the tuple of a view, the fact that the thread
      will have seen it once it acquires, and [P] under its stamp. It reads
      as [acq_mod], both ways: the view of the tuple is the view at which
      [acq_mod] holds [P]. *)
  Lemma pending_eq P tid : ▽{tid} P ⊣⊢ ∃ V, ▽{tid} (⊒V) ∗ @{V} P.
  Proof.
    iSplit.
    - rewrite acq_mod_eq /acq_mod_def. iDestruct 1 as (𝓥) "[#Hown HP]".
      iExists 𝓥.(acq). iFrame "HP". iExists 𝓥. iFrame "Hown".
      rewrite view_at_unfold. iPureIntro. done.
    - iDestruct 1 as (V) "[HV HP]". iApply (acq_at_intro with "HV HP").
  Qed.

  (** What a thread will have seen once it acquires grows by joins: the
      views of a thread form a lattice, [latT], and two of its views join
      into one ([acq_sep_intro]). *)
  Lemma acquires_join tid V1 V2 :
    ▽{tid} (⊒V1) -∗ ▽{tid} (⊒V2) -∗ ▽{tid} (⊒(V1 ⊔ V2) : vProp).
  Proof.
    iIntros "H1 H2". iDestruct (acq_sep_intro with "[$H1 $H2]") as "H".
    iApply (acq_mono with "H"). iIntros "[H1 H2]". iApply (in_join with "H1 H2").
  Qed.

  (** ** [Released] *)

  Lemma released_at P tid V : △{tid} (⊒V) -∗ @{V} P -∗ △{tid} P.
  Proof. apply rel_at_intro. Qed.

  (** A content that does not depend on what a thread has seen is released
      with no fence. *)
  Lemma released_objective P tid `{!Objective P} : P ==∗ △{tid} P.
  Proof.
    iIntros "H". iApply rel_objectively_intro.
    by iApply objective_objectively.
  Qed.

  (** Every thread has released the empty view: what a [.Relaxed] write
      takes when it publishes nothing. *)
  (** Every thread will have seen the empty view once it acquires, as it
      has released it: the fragment of its view at [∅] is the unit. *)
  Lemma acquires_none tid : ⊢ |==> ▽{tid} (⊒(∅ : view) : vProp).
  Proof.
    rewrite acq_mod_eq /acq_mod_def.
    iAssert (<obj> (⊒(∅ : view) : vProp))%I as "#H".
    { iIntros "!>". iApply monPred_in_bot. }
    iExists ∅. rewrite -view_at_objectively. iFrame "H".
    rewrite -embed_bupd. by iApply own_unit.
  Qed.

  Lemma released_none tid : ⊢ |==> △{tid} (⊒(∅ : view) : vProp).
  Proof.
    iMod (rel_True_intro tid) as "H". iModIntro. iApply (rel_mono with "H").
    iIntros "_". iApply monPred_in_bot.
  Qed.

  Lemma released_sep P Q tid : △{tid} (P ∗ Q) ⊣⊢ △{tid} P ∗ △{tid} Q.
  Proof. by rewrite rel_sep. Qed.

  (** [Released(P, thread)] is the same tuple over what the thread
      released. It reads as [rel_mod], both ways. *)
  Lemma released_eq P tid : △{tid} P ⊣⊢ ∃ V, △{tid} (⊒V) ∗ @{V} P.
  Proof.
    iSplit.
    - rewrite rel_mod_eq /rel_mod_def. iDestruct 1 as (𝓥) "[#Hown HP]".
      iExists 𝓥.(rel). iFrame "HP". iExists 𝓥. iFrame "Hown".
      rewrite view_at_unfold. iPureIntro. done.
    - iDestruct 1 as (V) "[HV HP]". iApply (rel_at_intro with "HV HP").
  Qed.

  (** What a thread has released grows by joins, as what it will have seen
      does ([rel_sep_intro]). *)
  Lemma releases_join tid V1 V2 :
    △{tid} (⊒V1) -∗ △{tid} (⊒V2) -∗ △{tid} (⊒(V1 ⊔ V2) : vProp).
  Proof.
    iIntros "H1 H2". iDestruct (rel_sep_intro with "[$H1 $H2]") as "H".
    iApply (rel_mono with "H"). iIntros "[H1 H2]". iApply (in_join with "H1 H2").
  Qed.

  (** ** The fences *)

  (** [fence(.Acquire)] makes what is pending the thread's. *)
  Lemma fence_acquire P tid Φ :
    ▽{tid} P -∗ (P -∗ Φ #☠) -∗ vlwp tid ⊤ FenceAcq Φ.
  Proof.
    iIntros "HP HΦ". iApply vlwp_base; [done|].
    iApply (wp_acq_fence with "HP"); [done|]. by iIntros "!> HP"; iApply "HΦ".
  Qed.

  (** [fence(.Release)] releases what the thread holds: a [.Relaxed] write
      after it publishes it. *)
  Lemma fence_release P tid Φ :
    P -∗ (△{tid} P -∗ Φ #☠) -∗ vlwp tid ⊤ FenceRel Φ.
  Proof.
    iIntros "HP HΦ". iApply vlwp_base; [done|].
    iApply (wp_rel_fence with "HP"); [done|]. by iIntros "!> HP"; iApply "HΦ".
  Qed.

  (** [fence(.Sequential)] does both. *)
  Lemma fence_sequential P Q tid Φ :
    ▽{tid} P -∗ Q -∗ (P -∗ △{tid} Q -∗ Φ #☠) -∗ vlwp tid ⊤ FenceSC Φ.
  Proof.
    iIntros "HP HQ HΦ". iApply vlwp_base; [done|].
    iApply (wp_sc_fence_rel_intro with "HQ"); [done|].
    iApply (wp_sc_acq_fence with "HP"); [done|].
    iIntros "!> HP HQ". iApply ("HΦ" with "HP HQ").
  Qed.
End views.
