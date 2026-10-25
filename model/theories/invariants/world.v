(** Invariants by level, opened with no later.

    The library of the language, [std/invariant.lus], gives an invariant a
    level, and opens it to its content itself. Iris opens an invariant to its
    content under a later, because an invariant of Iris holds any proposition
    of the logic, and so the type of propositions has to be stored inside
    itself. This file builds invariants that hold no later, in two moves.

    An invariant holds a code. A code is a value of a type that is fixed
    before the logic is, so ghost state stores it as plain data, and two
    owners of one name agree on the code itself, now. A [Universe] says what
    a code means.

    The meaning of a code is found by recursion on levels. The content of an
    invariant of level [l] may speak of the masks below [l] only. The mask of
    bound [b] owns the contents of the invariants of the levels below [b]. So
    the masks are defined one level at a time, and nothing is circular.

    The invariants are in families. The family [Shared] holds the invariants
    of kind [.Atomic], which every thread opens. The family [Thread k] holds
    the invariants of kind [.Local(thread)] of the thread whose key is [k].
    Each family has its masks, and one recursion defines the masks of all the
    families: a content of level [l] may speak of the masks of every family
    below [l].

    The propositions are those of any logic [PROP] that the propositions of
    Iris embed into. Over the machine of weak memory they depend on what a
    thread has seen. *)

From iris.algebra Require Import auth gmap agree dfrac functions.
From iris.bi Require Import embedding.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import own.
From iris.prelude Require Import options.

(** * Families and names *)

Inductive family := Shared | Thread (k : nat).

Global Instance family_eq_dec : EqDecision family.
Proof. solve_decision. Defined.

(** A name says where the invariant is kept, and which ghost name counts the
    parts of its stake. *)
Record name := Name {
  fam : family; level : nat; slot : positive; stake_name : gname
}.

(** * Ghost state *)

(** What the registry keeps for one invariant: its code, and the ghost name
    of its stake. Equality on it is the equality of Rocq. *)
Definition entryO (code : Type) : ofe := leibnizO (code * gname).

(** One registry for each level of each family, all under one ghost name.
    The authority of a level is owned by the mask that covers that level. *)
Definition regUR (code : Type) : ucmra :=
  discrete_funUR (λ _ : family * nat,
    authUR (gmapUR positive (agreeR (entryO code)))).

Class levGpreS (Σ : gFunctors) (code : Type) := LevGpreS {
  #[local] levGpreS_reg :: inG Σ (regUR code);
  #[local] levGpreS_stake :: inG Σ dfracR;
}.

Class levGS (Σ : gFunctors) (code : Type) := LevGS {
  #[local] levGS_pre :: levGpreS Σ code;
  reg_name : gname;
}.

Definition levΣ (code : Type) : gFunctors :=
  #[GFunctor (regUR code); GFunctor dfracR].

Global Instance subG_levΣ {Σ code} : subG (levΣ code) Σ → levGpreS Σ code.
Proof. solve_inG. Qed.

(** * What a code means *)

(** [interp M c] is the meaning of the code [c] when [M f b] is the mask of
    the family [f] and of bound [b]. [below c l] says that the depth of [c]
    is below [l]: [c] reaches no mask of bound [l] or more. The law
    [interp_local] is that the meaning of a code depends on the masks it
    reaches, and on no other. *)
Class Universe (PROP : bi) (code : Type) := {
  below : code → nat → Prop;
  interp : (family → nat → PROP) → code → PROP;
  interp_local c l M1 M2 :
    below c l → (∀ f b, b < l → M1 f b ⊣⊢ M2 f b) → interp M1 c ⊣⊢ interp M2 c;
}.

(** [keep f P] is how a family keeps a content [P]. It is a choice of the
    logic, and not of the codes. A family of one thread keeps a content as
    it is. The family that every thread opens keeps what does not depend on
    the thread. *)
Class Keeps (PROP : bi) := {
  keep : family → PROP → PROP;
  #[global] keep_proper f :: Proper ((⊣⊢) ==> (⊣⊢)) (keep f);
}.

(** * The registry, in the logic of Iris *)

Section registry.
  Context `{!levGS Σ code}.
  Implicit Types (f : family) (l : nat) (I : gmap positive (code * gname)).

  Local Abbreviation levUR := (authUR (gmapUR positive (agreeR (entryO code)))).

  Definition to_reg I : gmapUR positive (agreeR (entryO code)) :=
    fmap (M:=gmap positive) (to_agree (A:=entryO code)) I.

  Definition reg_auth f l I : iProp Σ :=
    own reg_name (discrete_fun_singleton (B:=λ _, levUR) (f, l) (● to_reg I)).

  Definition reg_frag f l (i : positive) (e : code * gname) : iProp Σ :=
    own reg_name (discrete_fun_singleton (B:=λ _, levUR) (f, l)
      (◯ {[ i := to_agree (A:=entryO code) e ]})).

  (** The levels of the family [f] from [N] up, with nothing registered. *)
  Definition reg_rest f (N : nat) : iProp Σ :=
    own reg_name ((λ fl, if decide (fl.1 = f ∧ N ≤ fl.2) then ● to_reg ∅ else ε)
      : regUR code).

  (** Every level of the family of every thread from the key [k] up, with
      nothing registered: the keys no thread has yet. *)
  Definition pool (k : nat) : iProp Σ :=
    own reg_name ((λ fl,
      match fl.1 with
      | Shared => ε
      | Thread k' => if decide (k ≤ k') then ● to_reg ∅ else ε
      end) : regUR code).

  Lemma reg_lookup f l I i e :
    reg_auth f l I ∗ reg_frag f l i e ⊢ ⌜I !! i = Some e⌝.
  Proof.
    iIntros "[Ha Hf]". iDestruct (own_valid_2 with "Ha Hf") as "Hv".
    rewrite discrete_fun_singleton_op discrete_fun_validI.
    iSpecialize ("Hv" $! (f, l)). rewrite discrete_fun_lookup_singleton.
    iDestruct "Hv" as %[Hi _]%auth_both_valid_discrete. iPureIntro.
    apply singleton_included_l in Hi as (y & Hy & Hincl).
    rewrite /to_reg lookup_fmap in Hy.
    apply Some_equiv_eq in Hy as (a & Ha & Hy).
    apply fmap_Some in Ha as (e' & HIi & ->). rewrite -Hy in Hincl.
    apply Some_included_total, to_agree_included in Hincl.
    by rewrite (leibniz_equiv e e' Hincl).
  Qed.

  Lemma reg_alloc f l I i e :
    I !! i = None →
    reg_auth f l I ⊢ |==> reg_auth f l (<[i:=e]> I) ∗ reg_frag f l i e.
  Proof.
    iIntros (Hi) "Ha". rewrite /reg_auth /reg_frag -own_op.
    iApply (own_update with "Ha"). rewrite discrete_fun_singleton_op.
    apply discrete_fun_singleton_update, auth_update_alloc.
    rewrite /to_reg fmap_insert. apply alloc_singleton_local_update; [|done].
    by rewrite lookup_fmap Hi.
  Qed.

  Lemma reg_rest_S f N : reg_rest f N ⊣⊢ reg_auth f N ∅ ∗ reg_rest f (S N).
  Proof.
    rewrite /reg_rest /reg_auth -own_op. f_equiv. intros [f' l].
    rewrite discrete_fun_lookup_op /=.
    destruct (decide ((f', l) = (f, N))) as [[= -> ->]|Hne].
    - rewrite discrete_fun_lookup_singleton.
      rewrite decide_True; [|done]. rewrite decide_False; [|lia].
      by rewrite right_id.
    - rewrite discrete_fun_lookup_singleton_ne; [|done]. rewrite left_id.
      destruct (decide (f' = f ∧ N ≤ l)) as [[Hf ?]|Hn1],
        (decide (f' = f ∧ S N ≤ l)) as [[? ?]|Hn2]; try done.
      + destruct Hn2. split; [done|]. destruct (decide (l = N)); [|lia].
        by subst.
      + destruct Hn1. split; [done|lia].
  Qed.

  (** A key is taken out of the pool: it is the whole family of a thread,
      with nothing registered. *)
  Lemma pool_take k : pool k ⊣⊢ reg_rest (Thread k) 0 ∗ pool (S k).
  Proof.
    rewrite /pool /reg_rest -own_op. f_equiv. intros [f' l].
    rewrite discrete_fun_lookup_op. cbn [fst snd]. destruct f' as [|k'].
    { destruct (decide (Shared = Thread k ∧ 0 ≤ l)) as [[? _]|]; [done|].
      by rewrite left_id. }
    destruct (decide (k' = k)) as [->|].
    - destruct (decide (k ≤ k)); [|lia].
      destruct (decide (Thread k = Thread k ∧ 0 ≤ l)) as [|[]]; [|split; [done|lia]].
      destruct (decide (S k ≤ k)); [lia|]. by rewrite right_id.
    - destruct (decide (Thread k' = Thread k ∧ 0 ≤ l)) as [[[= ?] _]|]; [done|].
      rewrite left_id.
      destruct (decide (k ≤ k')), (decide (S k ≤ k')); try done; lia.
  Qed.

  (** Two holders of one level of one family: there is one authority. *)
  Lemma reg_rest_exclusive f N : reg_rest f N ∗ reg_rest f N ⊢ False.
  Proof.
    iIntros "[H1 H2]". iDestruct (own_valid_2 with "H1 H2") as "Hv".
    rewrite discrete_fun_validI. iSpecialize ("Hv" $! (f, N)).
    rewrite discrete_fun_lookup_op. cbn [fst snd]. rewrite decide_True; [|done].
    iDestruct "Hv" as %Hv. by apply auth_auth_op_valid in Hv.
  Qed.
End registry.

(** The registry is made once, with nothing in it: the levels of the family
    every thread opens, and the pool of the keys of threads. *)
Lemma reg_init `{!levGpreS Σ code} :
  ⊢ |==> ∃ γ, reg_rest (levGS0:=LevGS Σ code _ γ) Shared 0 ∗
              pool (levGS0:=LevGS Σ code _ γ) 0.
Proof.
  set (a := (λ fl : family * nat,
    if decide (fl.1 = Shared ∧ 0 ≤ fl.2) then ● to_reg ∅ else ε) : regUR code).
  set (p := (λ fl : family * nat,
    match fl.1 with
    | Shared => ε
    | Thread k' => if decide (0 ≤ k') then ● to_reg ∅ else ε
    end) : regUR code).
  assert (((λ _, ● to_reg ∅) : regUR code) ≡ a ⋅ p) as Heq.
  { intros [f' l]. rewrite discrete_fun_lookup_op /a /p. cbn [fst snd].
    destruct f' as [|k'].
    - destruct (decide (Shared = Shared ∧ 0 ≤ l)) as [|[]]; [|split; [done|lia]].
      by rewrite right_id.
    - destruct (decide (Thread k' = Shared ∧ 0 ≤ l)) as [[? _]|]; [done|].
      destruct (decide (0 ≤ k')); [|lia]. by rewrite left_id. }
  iMod (own_alloc (a ⋅ p)) as (γ) "[Ha Hp]".
  { rewrite -Heq. intros l. by apply auth_auth_valid. }
  iModIntro. iExists γ. iFrame.
Qed.

Section world.
  Local Set Default Proof Using "All".
  Context {Σ : gFunctors} {PROP : bi}.
  Context `{!BiEmbed (iPropI Σ) PROP, !BiBUpd PROP, !BiAffine PROP}.
  Context `{!BiEmbedBUpd (iPropI Σ) PROP}.
  Context `{!levGS Σ code, !Universe PROP code, !Keeps PROP}.
  Implicit Types (c : code) (n : name) (l b : nat) (dq : dfrac) (q : Qp).
  Implicit Types (f : family) (I : gmap positive (code * gname)).
  Implicit Types (M : family → nat → PROP).

  (** A fact of the ghost state of Iris is a fact here. *)
  Lemma embed_fact (P Q : iProp Σ) (φ : Prop) :
    (P ∗ Q ⊢ ⌜φ⌝) → ⊢@{PROP} ⎡P⎤ -∗ ⎡Q⎤ -∗ ⌜φ⌝.
  Proof.
    intros HPQ. apply bi.entails_wand, bi.wand_intro_r.
    by rewrite -embed_sep HPQ embed_pure.
  Qed.

  (** ** The facts and the tokens of the library *)

  (** [Invariant(name, P, kind, level)]. The level and the family are in the
      name: the family [Shared] is the kind [.Atomic], and the family
      [Thread k] the kind [.Local(thread)]. It is a fact: it owns nothing
      but the knowledge of what the registry holds. *)
  Definition invariant n c : PROP :=
    ⎡reg_frag (fam n) (level n) (slot n) (c, stake_name n)⎤.

  (** [Stake(name, part)] is [stake n (DfracOwn part)], and [Permanent(name)]
      is [stake n DfracDiscarded]. Either one says that the invariant was not
      cancelled, which is what [open] asks. *)
  Definition stake n dq : PROP := ⎡own (stake_name n) dq⎤.

  Global Instance invariant_persistent n c : Persistent (invariant n c).
  Proof. apply _. Qed.
  Global Instance permanent_persistent n : Persistent (stake n DfracDiscarded).
  Proof. apply _. Qed.

  (** ** The masks *)

  (** What a family keeps for one invariant of level [l]: its content, or
      the whole stake once it is cancelled. *)
  Definition kept M f l (e : code * gname) : PROP :=
    ⌜below e.1 l⌝ ∗ (keep f (interp M e.1) ∨ ⎡own e.2 (DfracOwn 1)⎤).

  (** One level of one family, over masks [M] for the levels below it. *)
  Definition lev_pre M f l : PROP :=
    ∃ I, ⎡reg_auth f l I⎤ ∗ [∗ map] e ∈ I, kept M f l e.

  (** [mask_upto k f b] is the mask of the family [f] and of bound [b] when
      [b ≤ k]. Each step of the recursion adds one level to every family,
      whose contents speak of the masks before it. *)
  Fixpoint mask_upto (k : nat) : family → nat → PROP :=
    match k with
    | 0 => λ _ _, True
    | S k => λ f b,
        if decide (b ≤ k) then mask_upto k f b
        else mask_upto k f k ∗ lev_pre (mask_upto k) f k
    end%I.

  (** [Mask(thread, bound)]: the contents of every invariant of the family
      of a level below [b], with none of them open. A thread holds the mask
      of its own family. A step hands it the mask of the family [Shared]. *)
  Definition mask f b : PROP := mask_upto b f b.

  (** The level [l] of a family. *)
  Definition lev f l : PROP := lev_pre mask f l.

  (** The levels from [l], [k] of them. *)
  Definition levs f l k : PROP := [∗ list] l' ∈ seq l k, lev f l'.

  Lemma kept_local M1 M2 f l e :
    (∀ f' b, b < l → M1 f' b ⊣⊢ M2 f' b) → kept M1 f l e ⊣⊢ kept M2 f l e.
  Proof.
    intros HM. rewrite /kept. apply bi.equiv_entails.
    split; iIntros "[%Hb H]"; (iSplit; [done|]);
      (iDestruct "H" as "[H|H]"; [iLeft|by iRight]);
      by rewrite (interp_local _ _ M1 M2 Hb HM).
  Qed.

  Lemma lev_pre_local M1 M2 f l :
    (∀ f' b, b < l → M1 f' b ⊣⊢ M2 f' b) → lev_pre M1 f l ⊣⊢ lev_pre M2 f l.
  Proof.
    intros HM. rewrite /lev_pre. do 3 f_equiv.
    apply big_sepM_proper=> ???. by apply kept_local.
  Qed.

  Lemma mask_upto_le k f b : b ≤ k → mask_upto k f b ⊣⊢ mask f b.
  Proof.
    induction k as [|k IH]; intros Hb.
    - by replace b with 0 by lia.
    - simpl. destruct (decide (b ≤ k)); [by apply IH|].
      replace b with (S k) by lia. rewrite /mask /=.
      by rewrite decide_False; [|lia].
  Qed.

  Lemma mask_0 f : mask f 0 ⊣⊢ True.
  Proof. done. Qed.

  (** The mask of the next bound is the mask of this one and one level. *)
  Lemma mask_S f b : mask f (S b) ⊣⊢ mask f b ∗ lev f b.
  Proof.
    rewrite /mask /=. rewrite decide_False; [|lia]. f_equiv.
    apply lev_pre_local=> f' b' ?. apply mask_upto_le. lia.
  Qed.

  Lemma levs_S f l k : levs f l (S k) ⊣⊢ levs f l k ∗ lev f (l + k).
  Proof. by rewrite /levs seq_S big_sepL_app /= right_id. Qed.

  Lemma mask_add f l k : mask f (l + k) ⊣⊢ mask f l ∗ levs f l k.
  Proof.
    induction k as [|k IH].
    - by rewrite Nat.add_0_r /levs /= right_id.
    - by rewrite Nat.add_succ_r mask_S IH levs_S assoc.
  Qed.

  (** The [Mask] goes down and up: a mask is the mask of any lower bound and
      the levels between the two. *)
  Lemma mask_split f l b : l ≤ b → mask f b ⊣⊢ mask f l ∗ levs f l (b - l).
  Proof. intros. rewrite -mask_add. by replace (l + (b - l)) with b by lia. Qed.

  Lemma mask_lower f l b : l ≤ b → mask f b ⊢ mask f l ∗ (mask f l -∗ mask f b).
  Proof.
    intros. rewrite (mask_split f l b) //. iIntros "[$ Hl] $". done.
  Qed.

  (** What holds of every level of a family, and of two things side by
      side, holds of its masks. *)
  Lemma mask_levels (Q : PROP → Prop) f :
    Proper ((⊣⊢) ==> iff) Q →
    Q True%I → (∀ P1 P2, Q P1 → Q P2 → Q (P1 ∗ P2)%I) → (∀ l, Q (lev f l)) →
    ∀ b, Q (mask f b).
  Proof.
    intros HQ Ht Hs Hl b. induction b as [|b IH]; [done|].
    rewrite mask_S. by apply Hs.
  Qed.

  (** ** One invariant taken out of its level *)

  (** The level of [n] with the entry of [n] taken out. *)
  Definition hole n c : PROP :=
    ∃ I, ⌜I !! slot n = Some (c, stake_name n)⌝ ∗ ⌜below c (level n)⌝ ∗
      ⎡reg_auth (fam n) (level n) I⎤ ∗
      [∗ map] e ∈ delete (slot n) I, kept mask (fam n) (level n) e.

  Lemma lev_hole n c :
    invariant n c -∗ lev (fam n) (level n) -∗
    (keep (fam n) (interp mask c) ∨ stake n (DfracOwn 1)) ∗ hole n c.
  Proof.
    iIntros "Hi (%I & Ha & HI)".
    iDestruct (embed_fact _ _ _ (reg_lookup _ _ _ _ _) with "Ha Hi") as %Hl.
    iDestruct (big_sepM_delete with "HI") as "[[%Hb Hk] HI]"; [done|].
    iSplitL "Hk"; [iExact "Hk"|]. iExists I. by iFrame.
  Qed.

  Lemma hole_lev n c :
    (keep (fam n) (interp mask c) ∨ stake n (DfracOwn 1)) -∗ hole n c -∗
    lev (fam n) (level n).
  Proof.
    iIntros "Hc (%I & %Hl & %Hb & Ha & HI)". iExists I. iFrame "Ha".
    iApply big_sepM_delete; [done|]. iFrame "HI". iSplit; [done|]. iExact "Hc".
  Qed.

  (** [Opened(name, kind)]: what is left of the mask of bound [b] when the
      invariant [n] is open and the mask is at the level of [n]. *)
  Definition opened n c b : PROP :=
    ⌜level n < b⌝ ∗ hole n c ∗ levs (fam n) (S (level n)) (b - S (level n)).

  (** ** The stake *)

  (** A [Stake] is cut and joined by part. *)
  Lemma stake_split n q1 q2 :
    stake n (DfracOwn (q1 + q2)) ⊣⊢ stake n (DfracOwn q1) ∗ stake n (DfracOwn q2).
  Proof. by rewrite /stake -embed_sep -own_op dfrac_op_own. Qed.

  (** The whole [Stake] is the most there is: no other part of it, and no
      [Permanent], is beside it. *)
  Lemma stake_whole_exclusive n dq : stake n (DfracOwn 1) -∗ stake n dq -∗ False.
  Proof.
    iIntros "H1 H2". iApply (embed_fact with "H1 H2").
    iIntros "[H1 H2]". iDestruct (own_valid_2 with "H1 H2") as %Hv.
    by apply dfrac_valid_own_l in Hv.
  Qed.

  (** [make_permanent]: the whole stake is given up, and the invariant can
      never be cancelled. *)
  Lemma make_permanent n : stake n (DfracOwn 1) ⊢ |==> stake n DfracDiscarded.
  Proof.
    rewrite /stake -embed_bupd. apply embed_mono.
    iIntros "H". iApply (own_update with "H"). apply dfrac_discard_update.
  Qed.

  Lemma stake_new : ⊢@{PROP} |==> ∃ γ, ⎡own γ (DfracOwn 1)⎤.
  Proof.
    rewrite -embed_exist -embed_bupd. apply embed_emp_valid.
    by apply own_alloc.
  Qed.

  (** ** A token held once *)

  (** The least ghost state a library needs to say that a thing is done
      once: a token with one holder. The handle of a thread is one. *)
  Definition once (γ : gname) : PROP := ⎡own γ (DfracOwn 1)⎤.

  Lemma once_new : ⊢@{PROP} |==> ∃ γ, once γ.
  Proof. apply stake_new. Qed.

  Lemma once_exclusive γ : once γ -∗ once γ -∗ False.
  Proof.
    iIntros "H1 H2". iApply (embed_fact with "H1 H2").
    iIntros "[H1 H2]". iDestruct (own_valid_2 with "H1 H2") as %Hv.
    by apply dfrac_valid_own_l in Hv.
  Qed.

  (** ** The rules of the library *)

  (** [open]. The mask has a bound above the level. It goes down to the
      level, and the content comes out as its family keeps it, with no
      later. Any part of the stake will do, and so will [Permanent]. *)
  Lemma open n c b dq :
    level n < b →
    invariant n c -∗ stake n dq -∗ mask (fam n) b -∗
    keep (fam n) (interp mask c) ∗ opened n c b ∗ stake n dq ∗
    mask (fam n) (level n).
  Proof.
    iIntros (Hb) "Hi Hs Hm".
    rewrite (mask_split _ (S (level n)) b); [|lia]. rewrite mask_S.
    iDestruct "Hm" as "[[$ Hl] Hr]".
    iDestruct (lev_hole with "Hi Hl") as "[[Hc|Hd] Hh]".
    - by iFrame.
    - iDestruct (stake_whole_exclusive with "Hd Hs") as %[].
  Qed.

  (** [close]. The content goes back, and the mask goes up to its bound. *)
  Lemma close n c b :
    keep (fam n) (interp mask c) -∗ opened n c b -∗ mask (fam n) (level n) -∗
    mask (fam n) b.
  Proof.
    iIntros "Hc (%Hb & Hh & Hr) Hm".
    rewrite (mask_split _ (S (level n)) b); [|lia]. rewrite mask_S.
    iFrame "Hm Hr". iApply (hole_lev with "[Hc] Hh"). by iLeft.
  Qed.

  (** [cancel]. The whole stake takes the place of the content, for good. *)
  Lemma cancel n c b :
    level n < b →
    invariant n c -∗ stake n (DfracOwn 1) -∗ mask (fam n) b -∗
    keep (fam n) (interp mask c) ∗ mask (fam n) b.
  Proof.
    iIntros (Hb) "Hi Hs Hm".
    rewrite (mask_split _ (S (level n)) b); [|lia]. rewrite mask_S.
    iDestruct "Hm" as "[[$ Hl] $]".
    iDestruct (lev_hole with "Hi Hl") as "[[Hc|Hd] Hh]".
    - iFrame "Hc". iApply (hole_lev with "[Hs] Hh"). by iRight.
    - iDestruct (stake_whole_exclusive with "Hd Hs") as %[].
  Qed.

  (** [create]. The depth of the content is below the level, which is what
      lets a level of the family hold it. *)
  Lemma create c f l b :
    below c l → l < b →
    keep f (interp mask c) -∗ mask f b -∗ |==>
    ∃ n, ⌜fam n = f ∧ level n = l⌝ ∗ invariant n c ∗ stake n (DfracOwn 1) ∗
         mask f b.
  Proof.
    iIntros (Hc Hb) "Hc Hm".
    iDestruct (mask_split _ (S l) b with "Hm") as "[Hm Hr]"; [lia|].
    iDestruct (mask_S with "Hm") as "[Hm (%I & Ha & HI)]".
    iMod stake_new as (γ) "Hs".
    destruct (exist_fresh (dom I)) as [i Hi%not_elem_of_dom].
    iAssert (|==> ⎡reg_auth f l (<[i:=(c, γ)]> I)⎤ ∗ ⎡reg_frag f l i (c, γ)⎤)%I
      with "[Ha]" as ">[Ha Hf]".
    { rewrite -embed_sep -embed_bupd. iApply (embed_mono with "Ha").
      by apply reg_alloc. }
    iModIntro. iExists (Name f l i γ). iFrame "Hf Hs". iSplit; [done|].
    iApply (mask_split _ (S l) b); [lia|]. iFrame "Hr".
    iApply mask_S. iFrame "Hm". iExists _. iFrame "Ha".
    iApply big_sepM_insert; [done|]. by iFrame.
  Qed.

  (** An invariant that is open is not behind a whole mask: the mask of a
      bound above its level is not held beside its [Opened]. So a holder
      that owes the mask back at that bound has to close the invariant
      first. *)
  Lemma opened_not_whole n c b : opened n c b -∗ mask (fam n) b -∗ False.
  Proof.
    iIntros "(%Hb & (%I & _ & _ & Ha & _) & _) Hm".
    rewrite (mask_split _ (S (level n)) b); [|lia]. rewrite mask_S.
    iDestruct "Hm" as "[[_ (%I' & Ha' & _)] _]".
    iApply (embed_fact with "Ha Ha'"). iIntros "[H1 H2]".
    iDestruct (own_valid_2 with "H1 H2") as "Hv".
    rewrite discrete_fun_singleton_op discrete_fun_validI.
    iSpecialize ("Hv" $! (fam n, level n)).
    rewrite discrete_fun_lookup_singleton.
    iDestruct "Hv" as %Hv. by apply auth_auth_op_valid in Hv.
  Qed.

  (** [create], where the content names its invariant. The name is chosen
      first, and the content is made with the whole stake of that name in
      hand. So a content may keep parts of the stake of its own invariant,
      and give them back to the one that cancels. *)
  Lemma create_named (c : name → code) (Q : name → PROP) f l b :
    (∀ n, below (c n) l) → l < b →
    mask f b -∗
    (∀ n, ⌜fam n = f ∧ level n = l⌝ -∗ stake n (DfracOwn 1) ==∗
      keep f (interp mask (c n)) ∗ Q n) ==∗
    ∃ n, ⌜fam n = f ∧ level n = l⌝ ∗ invariant n (c n) ∗ Q n ∗ mask f b.
  Proof.
    iIntros (Hc Hb) "Hm Hfill".
    iDestruct (mask_split _ (S l) b with "Hm") as "[Hm Hr]"; [lia|].
    iDestruct (mask_S with "Hm") as "[Hm (%I & Ha & HI)]".
    iMod stake_new as (γ) "Hs".
    destruct (exist_fresh (dom I)) as [i Hi%not_elem_of_dom].
    iMod ("Hfill" $! (Name f l i γ) with "[//] Hs") as "[Hc HQ]".
    iAssert (|==> ⎡reg_auth f l (<[i:=(c (Name f l i γ), γ)]> I)⎤ ∗
                  ⎡reg_frag f l i (c (Name f l i γ), γ)⎤)%I
      with "[Ha]" as ">[Ha Hf]".
    { rewrite -embed_sep -embed_bupd. iApply (embed_mono with "Ha").
      by apply reg_alloc. }
    iModIntro. iExists (Name f l i γ). iFrame "Hf HQ". iSplit; [done|].
    iApply (mask_split _ (S l) b); [lia|]. iFrame "Hr".
    iApply mask_S. iFrame "Hm". iExists _. iFrame "Ha".
    iApply big_sepM_insert; [done|]. iFrame "HI".
    iSplit; [iPureIntro; apply Hc|]. by iLeft.
  Qed.

  (** ** A whole family *)

  (** Every level of a family, with every invariant closed. Of the family
      [Shared] this is what holds between two steps of the machine. Of the
      family of a thread it is [Mask(thread, .Top)], which the thread
      holds. *)
  Definition closed f : PROP := ∃ N, mask f N ∗ ⎡reg_rest f N⎤.

  Lemma reg_rest_levs f N k : ⎡reg_rest f N⎤ ⊢ levs f N k ∗ ⎡reg_rest f (N + k)⎤.
  Proof.
    induction k as [|k IH].
    - by rewrite Nat.add_0_r /levs /= left_id.
    - rewrite IH levs_S Nat.add_succ_r (reg_rest_S f (N + k)) embed_sep.
      iIntros "($ & Ha & $)". iExists ∅. iFrame "Ha".
      by rewrite big_sepM_empty.
  Qed.

  (** The mask of any bound is taken from the whole family, and is owed
      back. This is where a [Mask] comes from. *)
  Lemma closed_mask f b : closed f ⊢ mask f b ∗ (mask f b -∗ closed f).
  Proof.
    iIntros "(%N & Hm & Hr)".
    iDestruct (reg_rest_levs f N b with "Hr") as "[Hl Hr]".
    iAssert (mask f (N + b)) with "[Hm Hl]" as "Hm".
    { rewrite mask_add. iFrame. }
    iDestruct (mask_lower f b with "Hm") as "[$ Hm]"; [lia|].
    iIntros "Hb". iExists (N + b). iFrame "Hr". by iApply "Hm".
  Qed.

  Lemma reg_rest_closed f : ⎡reg_rest f 0⎤ ⊢ closed f.
  Proof. iIntros "H". iExists 0. by iFrame. Qed.

  (** A family is held once. *)
  Lemma closed_exclusive f : closed f -∗ closed f -∗ False.
  Proof.
    iIntros "(%N1 & _ & H1) (%N2 & _ & H2)".
    iDestruct (reg_rest_levs f N1 N2 with "H1") as "[_ H1]".
    iDestruct (reg_rest_levs f N2 N1 with "H2") as "[_ H2]".
    rewrite (Nat.add_comm N2 N1).
    iApply (embed_fact _ _ _ (reg_rest_exclusive _ _) with "H1 H2").
  Qed.
End world.

Global Typeclasses Opaque invariant stake once mask lev levs hole opened closed.
Global Opaque mask.
Global Arguments invariant : simpl never.
Global Arguments stake : simpl never.
Global Arguments once : simpl never.
Global Arguments lev : simpl never.
Global Arguments levs : simpl never.
Global Arguments hole : simpl never.
Global Arguments opened : simpl never.
Global Arguments closed : simpl never.
