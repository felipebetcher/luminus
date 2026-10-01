(** [spawn] and [join] of [std/threads.lus].

    The library assumes them. Here they are two programs over [Fork], an
    atomic flag and an invariant of the kind [.Atomic], and their two
    signatures are two lemmas.

    [spawn] makes a block of two cells, a flag and a place for the result,
    and forks a thread that runs the function on the state, stores the
    result, and then stores 1 in the flag at [.Release]. That write
    publishes what the function gave: the access to the result and the
    tokens that come with it. [join] loads the flag at [.Acquire] until it
    reads 1. It has then seen what that write published, takes it out of
    the invariant, and loads the result.

    The handle, [Thread(R)], holds a token that is held once. [join] puts
    it in the invariant in the place of what it takes. So the handle is
    used once, and what was published is taken once. *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From luminus.invariants Require Export soundness.
From luminus.invariants Require Export tokens.
From gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Import builtin.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

Definition spawn : val :=
  λ: ["run"; "state"],
    let: "h" := new [ #2] in
    "h" <- #0;;
    Fork (("h" +ₗ #1) <- "run" ["state"];; "h" <-ʳᵉˡ #1);;
    "h".

Definition join : val :=
  rec: "join" ["h"] :=
    if: !ᵃᶜ"h" then !("h" +ₗ #1) else "join" ["h"].

(** A result is one word, of any kind. *)
Definition CAny : tcode := CWord val (λ v, v).

Section spawn.
  Context `{!memG Σ, !atomicG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (h : loc) (γ γj : gname) (Q : val → code) (n : name).
  Implicit Types (ζ : absHist) (tid : thread_id) (l : nat) (Φ : val → vProp).
  Implicit Types (P : vProp) (run s w : val).

  Definition any : type Σ := word val (λ v, v).

  (** ** What the invariant holds *)

  (** What a write of 1 published: the access to the result, and what the
      family [Q] says comes with the result. *)
  Definition result h Q : code :=
    PExist (λ w : val, PSep (PAtom (TAccess CAny (h >> 1) (Some w) 1)) (Q w)).

  (** What one write of the flag keeps. A write of 1 keeps what it
      published, or the token of the handle that took it. *)
  Definition jslot h γj Q (e : time * (val * view)) : code :=
    POr (PPure (e.2.1 = #0))
        (PSep (PPure (e.2.1 = #1))
              (POr (POnce γj) (PMod (At e.2.2) (result h Q)))).

  Definition join_inside h γ γj Q : code :=
    PExist (λ ζ : absHist, PExist (λ Vb : view,
      PSep (PMod (At Vb) (PAtom (TAtomic h γ ζ ConcurrentWriter)))
           (PAll (jslot h γj Q <$> map_to_list ζ)))).

  Definition published h γj Q (vV : val * view) : vProp :=
    ⌜vV.1 = #0⌝ ∨
    ⌜vV.1 = #1⌝ ∗ (once γj ∨
      @{vV.2} ∃ w, access any (h >> 1) (Init w) 1 ∗ interp mask (Q w)).

  Lemma join_inside_interp h γ γj Q :
    interp mask (join_inside h γ γj Q) ⊣⊢
    ∃ ζ Vb, @{Vb} h at↦{γ} ζ ∗ [∗ map] vV ∈ ζ, published h γj Q vV.
  Proof.
    rewrite /join_inside. cbn -[PAll]. f_equiv=> ζ. f_equiv=> Vb. f_equiv.
    rewrite (all_interp token_interp stamp_interp) big_sepL_fmap.
    rewrite big_opM_map_to_list. apply big_sepL_proper=> k [t [v V]] _. done.
  Qed.

  Global Instance join_inside_objective h γ γj Q :
    Objective (interp mask (join_inside h γ γj Q)).
  Proof.
    apply objective_sound. intros ζ Vb. split; [done|].
    apply all_objective, Forall_fmap, Forall_true=> e. done.
  Qed.

  Lemma join_inside_below h γ γj Q l :
    (∀ w, below (Q w) l) → below (join_inside h γ γj Q) l.
  Proof.
    intros HQ ζ Vb. split; [done|].
    apply all_below, Forall_fmap, Forall_true=> e.
    split; [done|]. split; [done|]. split; [done|]. intros w. split; [done|].
    apply HQ.
  Qed.

  (** [Thread(R)]: the handle of a thread that gives a result with [Q]. It
      is no fact: it holds a token that is held once. *)
  Definition thread h Q : vProp :=
    ∃ n γ γj, ⌜fam n = Shared⌝ ∗ invariant n (join_inside h γ γj Q) ∗
      stake n DfracDiscarded ∗ (∃ ζ, h sn⊒{γ} ζ) ∗ once γj.

  (** ** [spawn] *)

  (** The state goes in by move: [P] is every token of it. The function
      runs in a new thread, with a [RootMask] of its own that it gives
      back, and what it gives is [Q] of its result. [spawn] gives the
      handle. The level is any level above the depth of [Q]. *)
  Lemma spawn_spec P Q run s l tid Φ :
    (∀ w, below (Q w) l) →
    P -∗
    (∀ tid' k, P -∗ closed (Thread k) -∗
      vlwp tid' ⊤ (run [of_val s])%E
        (λ w, interp mask (Q w) ∗ closed (Thread k))) -∗
    (∀ h, thread h Q -∗ Φ #h) -∗
    vlwp tid ⊤ (spawn [of_val run; of_val s])%E Φ.
  Proof.
    iIntros (HQ) "HP Hrun HΦ". vlwp_rec.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin (record [int; any]) with "[//]"); [done|].
    iIntros (h) "[Hh _]".
    rewrite (record_uninit_cut_mend [int; any] [0; 1]%nat); [|done].
    iDestruct "Hh" as "(Hf & Hr & _)". rewrite shift_lblock_0. vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 0%Z #0 with "[$Hf]"); [done..|].
    iIntros "Hf". vlwp_seq.
    (* The flag becomes an atomic cell, and the invariant is made. *)
    iApply (vlwp_tracked _ _ _ _ (S l)); [done|]. iIntros "Hm".
    iMod (once_new (PROP:=vPropI Σ)) as (γj) "Hj".
    iDestruct (access_int_own with "Hf") as "Hf".
    iMod (AtomicPtsTo_CON_from_na with "Hf") as (γ t V) "(#HV & #Hsn & Hat)".
    iDestruct (view_at_intro with "Hat") as (Vb) "[_ Hat]".
    iMod (create_shared (join_inside h γ γj Q) l (S l) with "[Hat] Hm")
      as (n) "([%Hn _] & #Hi & Hs & $)"; [by apply join_inside_below|lia| |].
    { iApply join_inside_interp. iExists {[t := (#0, V)]}, Vb. iFrame "Hat".
      rewrite big_sepM_singleton. by iLeft. }
    iMod (make_permanent with "Hs") as "#Hs". iModIntro.
    vlwp_bind (Fork _). iApply (vlwp_fork with "[HP Hrun Hr]"); [done| |].
    { iIntros "!>" (tid' k) "Hroot". vlwp_op.
      vlwp_bind (App (of_val run) _).
      iApply (vlwp_wand with "[HP Hrun Hroot]");
        [iApply ("Hrun" with "HP Hroot")|].
      iIntros (w) "[HQ _]".
      vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
      wp_apply (store_one any _ _ _ _ w w with "[$Hr]"); [done..|].
      iIntros "Hr". vlwp_seq.
      (* The write of 1 publishes the result at the view of the thread. *)
      iAssert (∃ w, access any (h >> 1) (Init w) 1 ∗ interp mask (Q w))%I
        with "[Hr HQ]" as "HR"; [by iExists w; iFrame|].
      iDestruct (view_at_intro with "HR") as (V1) "[#HV1 HR]".
      iApply (vlwp_atomic _ _ _ _ (S (level n))); [done|done|]. iIntros "Hm".
      iDestruct (open_shared with "Hi Hs Hm") as "(Hc & Ho & _ & Hm)";
        [done|lia|].
      iDestruct (join_inside_interp with "Hc") as (ζ Vb') "[Hat Hslots]".
      iModIntro.
      iApply (AtomicSeen_concurrent_write h γ {[t := (#0, V)]} ζ AcqRel tid' ∅
                V1 Vb' #1 ⊤ with "[$Hsn $Hat $HV1]"); [done..|].
      iIntros "!>" (t' V' V'') "(%F & _ & _ & Hat)".
      destruct F as (_ & Ht' & HV' & _ & _ & HV''). simpl in HV''. subst V''.
      iDestruct (close_shared _ (join_inside h γ γj Q)
                   with "[Hat Hslots HR] Ho Hm") as "Hm"; [done| |].
      { iApply join_inside_interp. iExists _, _. iFrame "Hat".
        iApply big_sepM_insert; [done|]. iFrame "Hslots".
        iRight. iSplit; [done|]. iRight.
        by iApply (view_at_mono_2 with "HR"). }
      iModIntro. by iFrame "Hm". }
    iIntros "!>". vlwp_seq. iApply vlwp_value_into. iApply "HΦ".
    iExists n, γ, γj. iFrame "Hi Hs Hj". iSplit; [done|]. by iExists _.
  Qed.

  (** ** [join] *)

  (** [join] takes the handle and gives the result with [Q] of it: what
      the function gave in its thread. The handle is not given back. *)
  Lemma join_spec h Q tid Φ :
    thread h Q -∗ (∀ w, interp mask (Q w) -∗ Φ w) -∗
    vlwp tid ⊤ (join [ #h])%E Φ.
  Proof.
    iIntros "(%n & %γ & %γj & %Hn & #Hi & #Hs & #[%ζ0 Hsn] & Hj) HΦ".
    iLöb as "IH". vlwp_rec. vlwp_bind (!ᵃᶜ _)%E.
    iApply (vlwp_atomic _ _ _ _ (S (level n))); [done|done|]. iIntros "Hm".
    iDestruct (open_shared with "Hi Hs Hm") as "(Hc & Ho & _ & Hm)";
      [done|lia|].
    iDestruct (join_inside_interp with "Hc") as (ζ Vb) "[Hat Hslots]".
    iDestruct (monPred_in_intro True%I with "[//]") as (V) "[#HV _]".
    iModIntro.
    iApply (AtomicSeen_acquire_read h γ ζ ζ0 ConcurrentWriter tid V Vb ⊤
              with "[$Hsn $Hat $HV]"); [done|].
    iIntros "!>" (t' v' V' V'' ζ'') "(%F & #HV'' & _ & Hat)".
    destruct F as ([_ Hζ''] & Ht' & _ & _ & HV').
    assert (ζ !! t' = Some (v', V')) as Hζt' by by eapply lookup_weaken.
    iDestruct (big_sepM_delete with "Hslots") as "[Hslot Hslots]"; [done|].
    iDestruct "Hslot" as "[%Hv|[%Hv [Hj'|HR]]]"; simpl in Hv; subst v'.
    - (* The thread has not ended: the loop goes on. *)
      iDestruct (close_shared _ (join_inside h γ γj Q)
                   with "[Hat Hslots] Ho Hm") as "Hm"; [done| |].
      { iApply join_inside_interp. iExists _, _. iFrame "Hat".
        iApply big_sepM_delete; [done|]. iFrame "Hslots". by iLeft. }
      iModIntro. iFrame "Hm". vlwp_pure (Case _ _).
      iApply ("IH" with "Hj HΦ").
    - iDestruct (once_exclusive with "Hj Hj'") as %[].
    - (* It read the write of 1 at [.Acquire]: it has seen the view that
         write published at, and takes the result for its token. *)
      iAssert (⊒V')%I as "#HV'".
      { iApply (monPred_in_mono with "HV''"). simpl. solve_lat. }
      iDestruct (view_at_elim with "HV' HR") as (w) "[Hr HQ]".
      iDestruct (close_shared _ (join_inside h γ γj Q)
                   with "[Hat Hslots Hj] Ho Hm") as "Hm"; [done| |].
      { iApply join_inside_interp. iExists _, _. iFrame "Hat".
        iApply big_sepM_delete; [done|]. iFrame "Hslots".
        iRight. iSplit; [done|]. by iLeft. }
      iModIntro. iFrame "Hm". vlwp_pure (Case _ _). vlwp_op.
      iApply vlwp_base; [done|].
      wp_apply (read_one any with "Hr"); [done..|].
      iIntros (w') "[%Hw _]". simpl in Hw. simplify_eq.
      by iApply "HΦ".
  Qed.
End spawn.

(** * A program *)

(** Adds one to the cell it is given, and gives what the cell holds. *)
Definition incr : val :=
  λ: ["d"], "d" <- !"d" + #1;; !"d".

(** The access to the cell goes to the thread with the state, and comes
    back with the result. The last load is not atomic: it is safe because
    [join] gave the access back. *)
Definition par_client : expr :=
  let: "d" := new [ #1] in
  "d" <- #0;;
  let: "h" := spawn [incr; "d"] in
  let: "r" := join ["h"] in
  !"d" + "r".

Section client.
  Context `{!memG Σ, !atomicG Σ, !levGS Σ code}.
  Implicit Types (data : loc) (tid : thread_id).

  (** The family of the result over the state [data]: the result is 1, and
      the access to the cell comes back, with 1 in it. *)
  Definition incr_result data (w : val) : code :=
    PSep (PPure (w = #1)) (PAtom (TAccess CInt data (Some 1%Z) 1)).

  Lemma incr_spec data tid Φ :
    access int data (Init 0%Z) 1 -∗
    (access int data (Init 1%Z) 1 -∗ Φ #1) -∗
    vlwp tid ⊤ (incr [ #data])%E Φ.
  Proof.
    iIntros "Hd HΦ". iApply vlwp_base; [done|]. wp_rec.
    wp_bind (!_)%E. wp_apply (read_one int with "Hd"); [done..|].
    iIntros (w) "[%Hw Hd]". simpl in Hw. simplify_eq. wp_op.
    wp_apply (store_one int _ _ _ _ 1%Z #1 with "[$Hd]"); [done..|].
    iIntros "Hd". wp_seq.
    wp_apply (read_one int with "Hd"); [done..|].
    iIntros (w) "[%Hw Hd]". simpl in Hw. simplify_eq. by iApply "HΦ".
  Qed.

  Lemma par_client_spec tid : ⊢ vlwp tid ⊤ par_client (λ v, ⌜v = #2⌝).
  Proof.
    rewrite /par_client.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (data) "[Hd _]".
    vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 0%Z #0 with "[$Hd]"); [done..|].
    iIntros "Hd". vlwp_seq.
    vlwp_bind (spawn _).
    iApply (spawn_spec (access int data (Init 0%Z) 1) (incr_result data)
              incr #data 0 with "Hd"); [done| |].
    { iIntros (tid' k) "Hd Hroot". iApply (incr_spec with "Hd").
      iIntros "Hd". iFrame "Hroot". iSplit; [done|]. iExact "Hd". }
    iIntros (h) "Hh". vlwp_let.
    vlwp_bind (join _). iApply (join_spec with "Hh").
    iIntros (w) "[-> Hd]". vlwp_let.
    iApply vlwp_base; [done|].
    wp_apply (read_one int with "Hd"); [done..|].
    iIntros (w) "[%Hw _]". simpl in Hw. simplify_eq. wp_op. done.
  Qed.
End client.

Definition spawnΣ : gFunctors :=
  #[noprolΣ; atomicΣ; GFunctor (authR shareUR); ghost_varΣ bool; levΣ code].

Local Instance spawn_shareG : inG spawnΣ (authR shareUR).
Proof. apply (subG_inG _ (GFunctor (authR shareUR))). apply _. Qed.

Definition spawn_universe `{!noprolG spawnΣ, !levGS spawnΣ code} :
    Universe (vPropI spawnΣ) code :=
  weak_universe (memG0:=MemG spawnΣ _ _ _).

(** No thread of the program is ever stuck, and its result is 2. *)
Theorem par_client_adequate :
  adequate NotStuck (par_client at init_tview) (mkGB ∅ ∅ ∅)
    (λ v _, v.(nopro_lang.val_val) = #2).
Proof.
  apply (vlwp_adequacy_start spawnΣ code (@spawn_universe) par_client
           (λ v, v = #2)).
  iIntros (HN HL tid) "_ _".
  iApply (par_client_spec (memG0:=MemG spawnΣ _ _ _)).
Qed.
