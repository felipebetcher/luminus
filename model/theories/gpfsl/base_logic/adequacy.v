(* This file is part of the copy of gpfsl that the model keeps. It was taken
   from gpfsl at the commit 48b7183f, and it is distributed under the BSD
   licence of gpfsl, in theories/gpfsl/LICENSE. The section "The machine" of
   model/README.md says what the model changed. *)
From iris.algebra Require Import auth excl gset lib.excl_auth.
From iris.base_logic.lib Require Import gen_heap.
From iris.program_logic Require Import adequacy ownp.
From luminus.gpfsl.base_logic Require Import iwp.
From luminus.gpfsl.base_logic Require Import weakestpre.
From luminus.gpfsl.base_logic Require Import time.

Require Import iris.prelude.options.

Local Existing Instances
  histGpreS_hist histGpreS_freeable histGpreS_read histGpreS_na_view
  histGpreS_at_write histGpreS_tview
  time_mono_nat_inG time_nat_inG
  hist_inG
  ownP_inG ownP_invG ownPPre_invG ownPPre_state_inG
  noprolG_ownpG
  .

Class noprolGpreS (Σ : gFunctors) : Set := NoprolG {
  noprolGpreS_ownPG : ownPGpreS nopro_mem_lang Σ;
  noprolGpreS_histG : gen_heapGpreS loc (option cell) Σ;
  (* for ownership of block deallocations *)
  noprolGpreS_freeable : inG Σ (authR hist_freeableUR);
  (* for tracking read events *)
  noprolGpreS_read : inG Σ (authR hist_readUR);
  (* for tracking simple views *)
  noprolGpreS_na_view : inG Σ viewR;
  (* for tracking atomic write events *)
  noprolGpreS_at_write : inG Σ (authR hist_writesUR);
  (* for thread views *)
  noprolGpreS_tview : inG Σ (authR (latUR tview_Lat));
  (* for time receipts *)
  noprolGpreS_time : timePreG Σ;
  (* for the prophecies *)
  noprolGpreS_proph : proph_mapGpreS proph_id (val * val) Σ;
  (* for the addresses exposed *)
  noprolGpreS_exposed : inG Σ (authR (gsetUR loc));
}.
Local Existing Instances
  noprolGpreS_ownPG noprolGpreS_histG noprolGpreS_freeable noprolGpreS_read
  noprolGpreS_na_view noprolGpreS_at_write noprolGpreS_tview noprolGpreS_time
  noprolGpreS_proph noprolGpreS_exposed.
(* As in [history.v]: the state of the memory is owned as the state of the
   language of memory, and the instance is not found from the type alone. *)
Local Instance noprolGpreS_state_inG `{!noprolGpreS Σ} :
  inG Σ (excl_authR stateO) := @ownPPre_state_inG nopro_mem_lang Σ _.

Definition noprolΣ : gFunctors := #[
    ownPΣ nopro_mem_lang ;
    proph_mapΣ proph_id (val * val);
    timeΣ;
    gen_heapΣ loc (option cell);
    GFunctor (authR hist_freeableUR);
    GFunctor (authR hist_readUR);
    GFunctor viewR;
    GFunctor (authR hist_writesUR);
    GFunctor (authR (latUR tview_Lat));
    GFunctor (authR (gsetUR loc))
  ].

Global Instance subG_noprolGpreS {Σ} : subG noprolΣ Σ → noprolGpreS Σ.
Proof. solve_inG. Qed.

Implicit Type (φ : val → Prop) (tid : thread_id).
(* The memory the machine starts from has two numbers for two live cells. *)
Lemma noprol_adequacy Σ `{!noprolGpreS Σ} e (σ : state) ps xs 𝓥 φ :
  Wf σ →
  𝓥 ∈ σ.(mem) →
  numbers_inv σ.(mem) →
  (∀ `{noprolG Σ} tid, ⎡ time_ctx ⎤ -∗ WP e @ tid; ⊤ {{ v, ⌜φ v⌝ }}) →
  adequate NotStuck (e at 𝓥) (mkPState σ ps xs) (λ v _, φ v).
Proof.
  intros WFσ H𝓥 NUM Hwp. apply adequate_alt.
  intros t2 σ2 [n [κs Hsteps]]%erased_steps_nsteps.
  eapply (wp_strong_adequacy Σ _); [|done]=> Hinv.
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
  set (NoprolIrisG := @noprolG_irisG Σ NOPROLG).
  iModIntro.
  iExists (@state_interp _ nopro_lang Σ NoprolIrisG),
          [λ v : nopro_lang.val, ⌜φ v⌝%I],
          (@fork_post _ nopro_lang Σ NoprolIrisG),
          (@state_interp_mono _ nopro_lang Σ NoprolIrisG).
  simpl.
  iSplitL "HAσ Htime Hproph Hexp".
  - rewrite /hist_interp /=. by iFrame "HAσ Htime HInv Hproph Hexp".
  - iSplitL "hV2 TIME tid".
    + iSplitL "hV2 tid"; last done.
      iDestruct (Hwp _ tid with "TIME") as "H".
      iSpecialize ("H" $! 𝓥.(cur)). rewrite wp_eq /wp_def /=.
      iApply (iwp_wand with "[-]").
      * iSpecialize ("H" with "[//]").
        iApply ("H" $! 𝓥 with "[//] tid [hV2]").
        rewrite seen_eq /seen_def. by iFrame.
      * by iIntros ([v 𝓥']) "/= [_ %]".
    + iIntros ([|e' [|]] ? -> ??) "//".
      iIntros "[??] [?_] _". iApply fupd_mask_weaken; [|iIntros "_ !>"]; [done|].
      iSplit; [|done]. iIntros (v2 t2'' [= -> <-]). by rewrite nopro_lang.to_of_val.
Qed.

Lemma noprol_adequacy_no_time Σ `{!noprolGpreS Σ} e (σ : state) ps xs 𝓥 φ :
  Wf σ →
  𝓥 ∈ σ.(mem) →
  numbers_inv σ.(mem) →
  (∀ `{noprolG Σ} tid, ⊢ WP e @ tid; ⊤ {{ v, ⌜φ v⌝ }}) →
  adequate NotStuck (e at 𝓥) (mkPState σ ps xs) (λ v _, φ v).
Proof.
  intros ??? Hwp. eapply noprol_adequacy; [done..|].
  intros HG tid. iIntros "_". by iApply Hwp.
Qed.

Lemma noprol_adequacy' Σ `{!noprolGpreS Σ} e φ:
  (∀ `{noprolG Σ} tid, ⎡ time_ctx ⎤ -∗ WP e @ tid; ⊤ {{ v, ⌜φ v⌝ }}) →
  adequate NotStuck (e at init_tview) (mkPState (mkGB ∅ ∅ ∅) ∅ ∅) (λ v _, φ v).
Proof.
  intros. eapply noprol_adequacy=>//; [|apply numbers_inv_empty].
  split=>//. split=> l /=.
  - destruct (memory_loc_not_elem_of_dom (VAL := val) l ∅) as [EQ _].
    rewrite EQ //. intros t m. naive_solver.
  - destruct (memory_loc_not_elem_of_dom (VAL := val) l ∅) as [EQ _].
    rewrite EQ //.
Qed.

Lemma noprol_adequacy_no_time' Σ `{!noprolGpreS Σ} e φ:
  (∀ `{noprolG Σ} tid, ⊢ WP e @ tid; ⊤ {{ v, ⌜φ v⌝ }}) →
  adequate NotStuck (e at init_tview) (mkPState (mkGB ∅ ∅ ∅) ∅ ∅) (λ v _, φ v).
Proof.
  intros. eapply noprol_adequacy_no_time=>//; [|apply numbers_inv_empty].
  split=>//. split=> l /=.
  - destruct (memory_loc_not_elem_of_dom (VAL := val) l ∅) as [EQ _].
    rewrite EQ //. intros t m. naive_solver.
  - destruct (memory_loc_not_elem_of_dom (VAL := val) l ∅) as [EQ _].
    rewrite EQ //.
Qed.
