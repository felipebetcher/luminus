(** The mutex of [std/mutex.lus] on the machine of weak memory.

    A flag cell and an invariant of the kind [.Atomic]. [lock] is a loop on
    one compare-and-exchange at [.Acquire], and [unlock] is one store at
    [.Release]. Each opens the invariant across that one instruction.

    The flag is an atomic cell. On this machine such a cell is every write
    it ever had, and a thread reads any write it has not yet seen past. So
    the invariant does not say "the flag holds 0, and here is the data". It
    says, of each write of 0, "here is the data, published by this write":
    the data stamped with the view of that write. A compare-and-exchange
    that succeeds on a write is the only one that ever does, since it puts
    its own write right after it. So it takes what that write published.
    It reads at [.Acquire], so the thread has then seen the view of the
    write, and the stamp comes off. [unlock] stores at [.Release]: its
    write carries the view of the thread, and so the data the thread holds.

    The data is the access to a cell, as [access.v] states it, and the
    programs read and write it with the lemmas of [instructions.v]. The
    file ends with a program of three threads, proved safe on the machine:
    no load and no store of the cell ever races. *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.base_logic.lib Require Import ghost_var.
From luminus.invariants Require Export soundness.
From luminus.invariants Require Export tokens.
From gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Import builtin.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** Takes the mutex: tries until the flag goes from 0 to 1. *)
Definition lock : val :=
  rec: "lock" ["m"] :=
    if: casᵃᶜ("m", #0, #1) then #☠ else "lock" ["m"].

(** Gives the mutex back. *)
Definition unlock : val :=
  λ: ["m"], "m" <-ʳᵉˡ #0.

Section mutex.
  Context `{!memG Σ, !atomicG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (flag data : loc) (γ : gname) (R : code) (n : name).
  Implicit Types (ζ : absHist) (tid : thread_id) (b l : nat) (Φ : val → vProp).
  Local Typeclasses Transparent access owned cell.

  (** ** What the invariant holds *)

  (** Every write of the flag is a 0 or a 1. *)
  Definition bits ζ : Prop :=
    ∀ t v V, ζ !! t = Some (v, V) → v = #0 ∨ v = #1.

  (** What one write keeps. A write of 0 that no write follows right after
      keeps what the mutex protects, at its view. *)
  Definition slot R ζ (e : time * (val * view)) : code :=
    POr (PPure (e.2.1 = #1 ∨ is_Some (ζ !! (e.1 + 1)%positive)))
        (PMod (At e.2.2) R).

  Definition inside flag γ R : code :=
    PExist (λ ζ : absHist, PExist (λ Vb : view,
      PSep (PMod (At Vb) (PAtom (TAtomic flag γ ζ ConcurrentWriter)))
        (PSep (PPure (bits ζ)) (PAll (slot R ζ <$> map_to_list ζ))))).

  Definition writes R ζ (t : time) (vV : val * view) : vProp :=
    ⌜vV.1 = #1 ∨ is_Some (ζ !! (t + 1)%positive)⌝ ∨ @{vV.2} interp mask R.

  Lemma inside_interp flag γ R :
    interp mask (inside flag γ R) ⊣⊢
    ∃ ζ Vb, @{Vb} flag at↦{γ} ζ ∗ ⌜bits ζ⌝ ∗ [∗ map] t ↦ vV ∈ ζ, writes R ζ t vV.
  Proof.
    rewrite /inside. cbn -[PAll]. f_equiv=> ζ. f_equiv=> Vb. do 2 f_equiv.
    rewrite (all_interp token_interp stamp_interp) big_sepL_fmap.
    rewrite big_opM_map_to_list. apply big_sepL_proper=> k [t [v V]] _. done.
  Qed.

  (** The content is objective whatever the mutex protects: the flag and
      the data are under a stamp. *)
  Global Instance inside_objective flag γ R :
    Objective (interp mask (inside flag γ R)).
  Proof.
    apply objective_sound. intros ζ Vb. do 2 (split; [done|]).
    apply all_objective, Forall_fmap, Forall_true=> e. done.
  Qed.

  Lemma inside_below flag γ R l : below R l → below (inside flag γ R) l.
  Proof.
    intros HR ζ Vb. do 2 (split; [done|]).
    apply all_below, Forall_fmap, Forall_true=> e. by split.
  Qed.

  (** What a thread needs beside the fact of the invariant: it has seen a
      write of the flag. On this machine a thread reads a cell only when it
      has seen the cell allocated. The fact is copied, and it goes to a new
      thread through [fork], which hands over what the thread has seen. *)
  Definition mutex_seen flag γ : vProp := ∃ ζ, flag sn⊒{γ} ζ.

  Global Instance mutex_seen_persistent flag γ : Persistent (mutex_seen flag γ).
  Proof. apply _. Qed.

  Lemma access_int_own flag (z : Z) : access int flag (Init z) 1 ⊢ flag ↦ #z.
  Proof.
    iIntros "[(%ws & Hl & %Hw) _]". simplify_eq/=. rewrite cells_singleton.
    iDestruct "Hl" as "[$ _]".
  Qed.

  Lemma rel_start tid : ⊢ |==> △{tid} (⊒(∅ : view) : vProp).
  Proof.
    iMod (rel_True_intro tid) as "H". iModIntro. iApply (rel_mono with "H").
    iIntros "_". iApply monPred_in_bot.
  Qed.

  (** A mutex is made from the access to its flag, which holds 0, and what
      it protects. The flag is an atomic cell from then on. *)
  Lemma mutex_create flag R l b :
    below R l → l < b →
    access int flag (Init 0%Z) 1 -∗ interp mask R -∗ mask Shared b ==∗
    ∃ n γ, ⌜fam n = Shared ∧ level n = l⌝ ∗ invariant n (inside flag γ R) ∗
           stake n (DfracOwn 1) ∗ mutex_seen flag γ ∗ mask Shared b.
  Proof.
    iIntros (??) "Hf HR Hm". iDestruct (access_int_own with "Hf") as "Hf".
    iMod (AtomicPtsTo_CON_from_na_rel with "HR Hf")
      as (γ t V) "(#HV & HR & #Hsn & Hat)".
    iDestruct (view_at_intro with "Hat") as (Vb) "[_ Hat]".
    iMod (create_shared (inside flag γ R) with "[HR Hat] Hm")
      as (n) "(% & #Hi & Hs & Hm)"; [by apply inside_below|done| |].
    { iApply inside_interp. iExists {[t := (#0, V)]}, Vb. iFrame "Hat". iSplit.
      - iPureIntro. intros t' v V' [<- [= <- <-]]%lookup_singleton_Some.
        by left.
      - rewrite big_sepM_singleton. by iRight. }
    iModIntro. iExists n, γ. iFrame "Hi Hs Hm". iSplit; [done|]. by iExists _.
  Qed.

  (** A write is added: every write keeps what it kept. *)
  Lemma writes_mono R (m ζ ζ' : absHist) :
    ζ ⊆ ζ' →
    ([∗ map] t ↦ vV ∈ m, writes R ζ t vV) -∗ [∗ map] t ↦ vV ∈ m, writes R ζ' t vV.
  Proof.
    iIntros (Hζ) "H". iApply (big_sepM_impl with "H").
    iIntros "!>" (t [v V] Ht) "[%H|HR]"; [|by iRight].
    iLeft. iPureIntro. destruct H as [?|[x Hx]]; [by left|right].
    exists x. by eapply lookup_weaken.
  Qed.

  (** ** [lock] and [unlock] *)

  (** [lock] gives what the mutex protects. Any part of the stake will do,
      and so will [Permanent]. *)
  Lemma lock_spec n flag γ R dq tid Φ :
    fam n = Shared →
    invariant n (inside flag γ R) -∗ stake n dq -∗ mutex_seen flag γ -∗
    (interp mask R -∗ stake n dq -∗ Φ #☠) -∗
    vlwp tid ⊤ (lock [ #flag])%E Φ.
  Proof.
    iIntros (Hn) "#Hi Hs #[%ζ0 Hsn] HΦ". iLöb as "IH".
    vlwp_rec. vlwp_bind (CAS _ _ _ _ _ _).
    iApply (vlwp_atomic _ _ _ _ (S (level n))); [done|done|]. iIntros "Hm".
    iDestruct (open_shared with "Hi Hs Hm") as "(Hc & Ho & Hs & Hm)";
      [done|lia|].
    iDestruct (inside_interp with "Hc") as (ζ Vb) "(Hat & %Hbits & Hslots)".
    iMod (rel_start tid) as "Hrel".
    iDestruct (monPred_in_intro True%I with "[//]") as (V) "[#HV _]".
    iModIntro.
    iApply (AtomicSeen_CON_CAS_int flag γ ζ0 ζ Relaxed AcqRel Relaxed 0 #1
              tid ∅ V Vb ⊤ with "[$Hsn $Hat $HV $Hrel]"); [done..| |].
    { intros t v _ Hv. destruct (ζ !! t) as [[v' V']|] eqn:Ht; simplify_eq/=.
      destruct (Hbits _ _ _ Ht) as [->| ->]; eexists; split; try done;
        constructor. }
    iIntros "!>" (b' t' v' Vr V'' ζ'' ζn) "(%F & #HV'' & _ & Hat & CASE)".
    destruct F as ([Hζ0 Hζ''] & Ht' & _ & _).
    iDestruct "CASE" as "[[(-> & _ & ->) _]|[[-> ->] (%Vw & %F & _ & %HVw)]]".
    - (* The compare-and-exchange failed: nothing changes, and the loop
         goes on. *)
      iDestruct (close_shared _ (inside flag γ R) with "[Hat Hslots] Ho Hm")
        as "Hm"; [done| |].
      { iApply inside_interp. iExists ζ, _. by iFrame. }
      iModIntro. iFrame "Hm". vlwp_if. iApply ("IH" with "Hs HΦ").
    - (* It read a write of 0 and put a 1 right after it. What that write
         published is taken, and the thread has seen its view. *)
      destruct F as (Hfresh & -> & _ & HVr & _).
      assert (ζ !! t' = Some (#0, Vr)) as Hζt'.
      { eapply lookup_weaken in Ht'; [|exact Hζ''].
        rewrite lookup_insert_ne in Ht'; [done|lia]. }
      iDestruct (big_sepM_delete with "Hslots") as "[Hslot Hslots]"; [done|].
      iDestruct "Hslot" as "[%Hbad|HR]".
      { exfalso. destruct Hbad as [[=]|[x Hx]]. simpl in Hx. congruence. }
      iAssert (⊒Vr)%I as "#HVr".
      { iApply (monPred_in_mono with "HV''"). simpl. etrans; [exact HVr|done]. }
      iDestruct (view_at_elim with "HVr HR") as "HR".
      iDestruct (close_shared _ (inside flag γ R) with "[Hat Hslots] Ho Hm")
        as "Hm"; [done| |].
      { iApply inside_interp. iExists _, _. iFrame "Hat". iSplit.
        - iPureIntro. intros t v V0 [[<- [= <- <-]]|[_ ?]]%lookup_insert_Some;
            [by right|by eapply Hbits].
        - iApply big_sepM_insert; [done|]. iSplitR; [by iLeft; iLeft|].
          iApply big_sepM_delete; [done|]. iSplitR.
          { iLeft. iPureIntro. right. rewrite lookup_insert_eq. by eexists. }
          iApply (writes_mono with "Hslots"). by apply insert_subseteq. }
      iModIntro. iFrame "Hm". vlwp_if. iApply vlwp_value_into.
      iApply ("HΦ" with "HR Hs").
  Qed.

  (** [unlock] gives it back. *)
  Lemma unlock_spec n flag γ R dq tid Φ :
    fam n = Shared →
    invariant n (inside flag γ R) -∗ stake n dq -∗ mutex_seen flag γ -∗
    interp mask R -∗ (stake n dq -∗ Φ #☠) -∗
    vlwp tid ⊤ (unlock [ #flag])%E Φ.
  Proof.
    iIntros (Hn) "#Hi Hs #[%ζ0 Hsn] HR HΦ". vlwp_rec.
    iDestruct (view_at_intro with "HR") as (V) "[#HV HR]".
    iApply (vlwp_atomic _ _ _ _ (S (level n))); [done|done|]. iIntros "Hm".
    iDestruct (open_shared with "Hi Hs Hm") as "(Hc & Ho & Hs & Hm)";
      [done|lia|].
    iDestruct (inside_interp with "Hc") as (ζ Vb) "(Hat & %Hbits & Hslots)".
    iModIntro.
    iApply (AtomicSeen_concurrent_write flag γ ζ0 ζ AcqRel tid ∅ V Vb #0 ⊤
              with "[$Hsn $Hat $HV]"); [done..|].
    iIntros "!>" (t' V' V'') "(%F & _ & _ & Hat)".
    destruct F as (_ & Ht' & HV' & _ & _ & HV''). simpl in HV''. subst V''.
    iDestruct (close_shared _ (inside flag γ R) with "[Hat Hslots HR] Ho Hm")
      as "Hm"; [done| |].
    { iApply inside_interp. iExists _, _. iFrame "Hat". iSplit.
      - iPureIntro. intros t v V0 [[<- [= <- <-]]|[_ ?]]%lookup_insert_Some;
          [by left|by eapply Hbits].
      - iApply big_sepM_insert; [done|]. iSplitL "HR".
        { iRight. by iApply (view_at_mono_2 with "HR"). }
        iApply (writes_mono with "Hslots"). by apply insert_subseteq. }
    iModIntro. iFrame "Hm". by iApply "HΦ".
  Qed.

  (** * A program *)

  (** The mutex protects the whole access to a cell of an integer. *)
  Definition data_ok data : code :=
    PExist (λ z : Z, PAtom (TAccess CInt data (Some z) 1)).

  Lemma data_ok_interp data :
    interp mask (data_ok data) ⊣⊢ ∃ z : Z, access int data (Init z) 1.
  Proof. done. Qed.
End mutex.

(** Adds one to the cell, by a load and a store that are not atomic. With
    no mutex two of these race, and a race is stuck. *)
Definition add : val :=
  λ: ["m"; "d"], lock ["m"];; "d" <- !"d" + #1;; unlock ["m"].

Definition peek : val :=
  λ: ["m"; "d"], lock ["m"];; let: "x" := !"d" in unlock ["m"];; "x".

Definition client : expr :=
  let: "m" := new [ #1] in
  let: "d" := new [ #1] in
  "m" <- #0;;
  "d" <- #0;;
  Fork (add ["m"; "d"]);;
  Fork (add ["m"; "d"]);;
  peek ["m"; "d"].

Section client.
  Context `{!memG Σ, !atomicG Σ, !levGS Σ code}.
  Implicit Types (flag data : loc) (γ : gname) (n : name) (tid : thread_id).

  Lemma add_spec n flag γ data tid :
    fam n = Shared →
    invariant n (inside flag γ (data_ok data)) -∗ stake n DfracDiscarded -∗
    mutex_seen flag γ -∗
    vlwp tid ⊤ (add [ #flag; #data])%E (λ _, True).
  Proof.
    iIntros (?) "#Hi #Hs #Hsn". vlwp_rec. vlwp_bind (lock _).
    iApply (lock_spec with "Hi Hs Hsn"); [done|]. iIntros "HR _".
    iDestruct (data_ok_interp with "HR") as (z) "Hd". vlwp_seq.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_bind (!_)%E. wp_apply (read_one int with "Hd"); [done..|].
    iIntros (w) "[%Hw Hd]". simplify_eq/=. wp_op.
    wp_apply (store_one int _ _ _ _ (z + 1)%Z #(z + 1) with "[$Hd]"); [done..|].
    iIntros "Hd". vlwp_seq.
    iApply (unlock_spec with "Hi Hs Hsn [Hd]"); [done| |by iIntros "_"].
    iApply data_ok_interp. by iExists _.
  Qed.

  Lemma peek_spec n flag γ data tid :
    fam n = Shared →
    invariant n (inside flag γ (data_ok data)) -∗ stake n DfracDiscarded -∗
    mutex_seen flag γ -∗
    vlwp tid ⊤ (peek [ #flag; #data])%E (λ _, True).
  Proof.
    iIntros (?) "#Hi #Hs #Hsn". vlwp_rec. vlwp_bind (lock _).
    iApply (lock_spec with "Hi Hs Hsn"); [done|]. iIntros "HR _".
    iDestruct (data_ok_interp with "HR") as (z) "Hd". vlwp_seq.
    vlwp_bind (!_)%E. iApply vlwp_base; [done|].
    wp_apply (read_one int with "Hd"); [done..|].
    iIntros (w) "[%Hw Hd]". simplify_eq/=. vlwp_let. vlwp_bind (unlock _).
    iApply (unlock_spec with "Hi Hs Hsn [Hd]"); [done| |].
    { iApply data_ok_interp. by iExists _. }
    iIntros "_". vlwp_seq. by iApply vlwp_value_into.
  Qed.

  Lemma client_spec tid : ⊢ vlwp tid ⊤ client (λ _, True).
  Proof.
    rewrite /client.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (flag) "[Hf _]".
    vlwp_let.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (data) "[Hd _]".
    vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 0%Z #0 with "[$Hf]"); [done..|].
    iIntros "Hf". vlwp_seq.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 0%Z #0 with "[$Hd]"); [done..|].
    iIntros "Hd". vlwp_seq.
    (* The mutex is made before the next step, at level 0. *)
    iApply (vlwp_tracked _ _ _ _ 1); [done|]. iIntros "Hm".
    iMod (mutex_create flag (data_ok data) 0 1 with "Hf [Hd] Hm")
      as (n γ) "([%Hn _] & #Hi & Hs & #Hsn & $)"; [done|lia| |].
    { iApply data_ok_interp. by iExists _. }
    iMod (make_permanent with "Hs") as "#Hs". iModIntro.
    vlwp_bind (Fork _). iApply (vlwp_fork with "[]"); [done| |].
    { iIntros "!>" (tid' k) "_". by iApply (add_spec with "Hi Hs Hsn"). }
    iIntros "!>". vlwp_seq.
    vlwp_bind (Fork _). iApply (vlwp_fork with "[]"); [done| |].
    { iIntros "!>" (tid' k) "_". by iApply (add_spec with "Hi Hs Hsn"). }
    iIntros "!>". vlwp_seq.
    by iApply (peek_spec with "Hi Hs Hsn").
  Qed.
End client.

(** * The program is safe *)

Definition mutexΣ : gFunctors :=
  #[noprolΣ; atomicΣ; GFunctor (authR shareUR); ghost_varΣ bool; levΣ code].

Local Instance mutex_shareG : inG mutexΣ (authR shareUR).
Proof. apply (subG_inG _ (GFunctor (authR shareUR))). apply _. Qed.

(** What the codes mean, once the ghost state of the machine is there. *)
Definition mutex_universe `{!noprolG mutexΣ, !levGS mutexΣ code} :
    Universe (vPropI mutexΣ) code :=
  weak_universe (memG0:=MemG mutexΣ _ _ _).

(** No thread of the program is ever stuck: the two threads that add and
    the thread that reads never race on the cell, and no cell is read or
    written out of its allocation. *)
Theorem client_safe t2 σ2 e2 :
  rtc erased_step ([(client at init_tview)%E], mkGB ∅ ∅ ∅) (t2, σ2) →
  e2 ∈ t2 → not_stuck e2 σ2.
Proof.
  apply (vlwp_safe_start mutexΣ code (@mutex_universe)).
  iIntros (HN HL tid) "_ _".
  iApply (client_spec (memG0:=MemG mutexΣ _ _ _)).
Qed.
