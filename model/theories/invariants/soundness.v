(** Soundness over the machine of weak memory.

    A program proved with [vlwp] never reaches a stuck state. On this
    machine a stuck state is undefined behaviour: a load or a store out of
    an allocation, a load of a cell that was never stored, a load that is
    not atomic and races with a store.

    The proof is the soundness of [lwp] with the state of the logic of
    gpfsl, set up as gpfsl sets it up for its own soundness, and the empty
    world beside it. The first thread has the key [0]. *)

From iris.algebra Require Import auth excl gset lib.excl_auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.base_logic.lib Require Import gen_heap.
From iris.program_logic Require Import adequacy ownp.
From luminus.invariants Require Export weak.
From luminus.gpfsl.base_logic Require Import iwp history weakestpre time.
From luminus.gpfsl.base_logic Require Export adequacy.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.

Local Existing Instances
  histGpreS_hist histGpreS_freeable histGpreS_read histGpreS_na_view
  histGpreS_at_write histGpreS_tview
  time_mono_nat_inG time_nat_inG
  hist_inG
  ownP_inG ownP_invG ownPPre_invG ownPPre_state_inG
  noprolG_ownpG
  noprolGpreS_ownPG noprolGpreS_histG noprolGpreS_freeable noprolGpreS_read
  noprolGpreS_na_view noprolGpreS_at_write noprolGpreS_tview noprolGpreS_time
  noprolGpreS_proph noprolGpreS_exposed noprolGpreS_state_inG noprolG_state_inG.

Local Transparent iris_invGS.
Local Typeclasses Transparent vlwp.

(** What the codes mean is chosen once the ghost state of the machine and
    of the registry is there. *)
Theorem vlwp_adequacy Σ code `{!noprolGpreS Σ, !levGpreS Σ code}
    (U : ∀ `{!noprolG Σ, !levGS Σ code}, Universe (vPropI Σ) code)
    e (σ : state) ps xs 𝓥 (φ : val → Prop) :
  Wf σ →
  𝓥 ∈ σ.(mem) →
  numbers_inv σ.(mem) →
  (∀ `{!noprolG Σ, !levGS Σ code} tid,
     ⎡time_ctx⎤ -∗ closed (Thread 0) -∗
     vlwp (Universe0:=U) tid ⊤ e (λ v, ⌜φ v⌝)) →
  adequate NotStuck (e at 𝓥) (mkPState σ ps xs) (λ v _, φ v).
Proof.
  intros WFσ H𝓥 NUM Hwp. apply (lwp_adequacy Σ nopro_lang _ _ _ (λ n, n)).
  intros Hinv κs.
  set (M := mem_cut σ.(mem) σ.(na)).
  iMod (gen_heap_init (to_hist M)) as (HEAPG) "(Hist & hists & metas)".
  iMod (own_alloc (● (∅ : hist_freeableUR))) as (hist_freeable_name) "hf".
  { by apply auth_auth_valid. }
  iMod (own_alloc (● to_atr σ.(na))) as (hist_atread_name) "har".
  { by apply auth_auth_valid, to_atr_valid. }
  iMod (own_alloc (● to_atw σ.(na))) as (hist_atwrite_name) "haw".
  { by apply auth_auth_valid, to_atw_valid. }
  iMod (own_alloc (● to_nar σ.(na))) as (hist_naread_name) "hn".
  { by apply auth_auth_valid, to_nar_valid. }
  iMod (own_alloc (● to_latT σ.(sc))) as (hist_sc_name) "sc".
  { by apply auth_auth_valid. }
  iMod (own_alloc (● to_latT 𝓥.(acq) ⋅ ◯ to_latT 𝓥.(acq)))
    as (hist_gtime_name) "[hV1 hV2]".
  { by apply auth_both_valid_discrete. }
  iMod (own_alloc (●E σ ⋅ ◯E σ)) as (hist_phys_name) "[HAσ HNσ]".
  { by apply excl_auth_valid. }
  iMod (time_init ⊤) as (TIMEG) "[#TIME Htime]"; [done|].
  iMod (proph_map_init κs ps) as (PROPHG) "[Hproph _]".
  iMod (own_alloc (● xs)) as (exposed_name) "Hexp".
  { by apply auth_auth_valid. }
  set HISTPREG := {| histGpreS_hist := HEAPG |}.
  set HISTG := HistGS Σ _ hist_freeable_name
                      hist_atwrite_name hist_atread_name hist_naread_name
                      hist_sc_name hist_gtime_name.
  set OWNPG := OwnPGS nopro_mem_lang _ _ _ hist_phys_name.
  set NOPROLG := NoProLG _ _ _ _ PROPHG (ExposedGS _ _ exposed_name).
  iAssert (hist_ctx σ) with "[- hV2 HAσ HNσ TIME Htime Hproph Hexp]" as "CTX".
  { iExists _, _,_. iFrame. iPureIntro.
    split; [done|split; [done|split;[apply H𝓥|done]]]. }
  iMod (own_alloc (● to_latT 𝓥)) as (tid) "tid".
  { by apply auth_auth_valid. }
  iMod (invariants.inv_alloc histN _ hist_inv_content with "[HNσ CTX]") as "#HInv";
    first by (iNext; iExists _; rewrite /ownP; iFrame).
  iMod (reg_init (code:=code)) as (γ) "[Hr Hp]".
  set LEVG := LevGS Σ code _ γ.
  iDestruct (pool_take with "Hp") as "[H0 Hp]".
  iModIntro.
  iExists (@noprolG_irisG Σ NOPROLG), (weak_at_rest (Universe0:=U NOPROLG LEVG)).
  do 2 (iSplit; [done|]).
  iSplitL "HAσ Htime Hproph Hexp".
  { rewrite /= /hist_interp /=. by iFrame "HAσ Htime HInv Hproph Hexp". }
  iSplitL "Hr Hp".
  { iSplitL "Hr"; [|by iExists _]. iExists 𝓥.(cur).
    iApply (monPred_in_entails with "[Hr]"); [apply reg_rest_closed|].
    by rewrite monPred_at_embed. }
  iPoseProof (Hwp NOPROLG LEVG tid) as "H".
  iSpecialize ("H" $! 𝓥.(cur) with "TIME").
  iSpecialize ("H" with "[H0]"); [by iApply thread_root|].
  rewrite /vlwp /=. iApply (lwp_wand with "[-]").
  - iApply ("H" $! 𝓥 with "[//] tid [hV2]").
    rewrite seen_eq /seen_def. by iFrame.
  - by iIntros ([v 𝓥']) "/= (_ & _ & _ & %)".
Qed.

(** No thread of a program proved in this logic is ever stuck. *)
Corollary vlwp_safe Σ code `{!noprolGpreS Σ, !levGpreS Σ code}
    (U : ∀ `{!noprolG Σ, !levGS Σ code}, Universe (vPropI Σ) code)
    e (σ : state) ps xs 𝓥 t2 σ2 e2 :
  Wf σ →
  𝓥 ∈ σ.(mem) →
  numbers_inv σ.(mem) →
  (∀ `{!noprolG Σ, !levGS Σ code} tid,
     ⎡time_ctx⎤ -∗ closed (Thread 0) -∗
     vlwp (Universe0:=U) tid ⊤ e (λ _, True)) →
  rtc erased_step ([(e at 𝓥)%E], mkPState σ ps xs) (t2, σ2) →
  e2 ∈ t2 → not_stuck e2 σ2.
Proof.
  intros ??? Hwp Hsteps He2.
  eapply (adequate_not_stuck NotStuck (e at 𝓥)%E (mkPState σ ps xs) (λ _ _, True));
    [|done..].
  apply (vlwp_adequacy Σ code U e σ ps xs 𝓥 (λ _, True)); [done..|].
  iIntros (??? ) "T R". iApply (vlwp_wand with "[T R]"); [by iApply (Hwp with "T R")|].
  by iIntros (?) "_".
Qed.

(** The same from the empty memory: a program that allocates what it uses. *)
Lemma start_wf :
  Wf (mkGB ∅ ∅ ∅ : state) ∧ init_tview ∈ (mkGB ∅ ∅ ∅ : state).(mem).
Proof.
  split; [|done]. split=>//. split=> l /=.
  - destruct (memory_loc_not_elem_of_dom (VAL := val) l ∅) as [EQ _].
    rewrite EQ //. intros t m. naive_solver.
  - destruct (memory_loc_not_elem_of_dom (VAL := val) l ∅) as [EQ _].
    rewrite EQ //.
Qed.

Corollary vlwp_adequacy_start Σ code `{!noprolGpreS Σ, !levGpreS Σ code}
    (U : ∀ `{!noprolG Σ, !levGS Σ code}, Universe (vPropI Σ) code)
    e (φ : val → Prop) :
  (∀ `{!noprolG Σ, !levGS Σ code} tid,
     ⎡time_ctx⎤ -∗ closed (Thread 0) -∗
     vlwp (Universe0:=U) tid ⊤ e (λ v, ⌜φ v⌝)) →
  adequate NotStuck (e at init_tview) (mkPState (mkGB ∅ ∅ ∅) ∅ ∅) (λ v _, φ v).
Proof.
  intros Hwp. destruct start_wf.
  by apply (vlwp_adequacy Σ code U e _ _ _ _ φ); [..|apply numbers_inv_empty|].
Qed.

Corollary vlwp_safe_start Σ code `{!noprolGpreS Σ, !levGpreS Σ code}
    (U : ∀ `{!noprolG Σ, !levGS Σ code}, Universe (vPropI Σ) code)
    e t2 σ2 e2 :
  (∀ `{!noprolG Σ, !levGS Σ code} tid,
     ⎡time_ctx⎤ -∗ closed (Thread 0) -∗
     vlwp (Universe0:=U) tid ⊤ e (λ _, True)) →
  rtc erased_step ([(e at init_tview)%E], mkPState (mkGB ∅ ∅ ∅) ∅ ∅) (t2, σ2) →
  e2 ∈ t2 → not_stuck e2 σ2.
Proof.
  intros Hwp. destruct start_wf.
  pose proof numbers_inv_empty. by eapply (vlwp_safe Σ code U).
Qed.
