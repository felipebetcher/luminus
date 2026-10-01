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
    the masks are defined one level at a time, and nothing is circular. *)

From iris.algebra Require Import auth gmap agree dfrac functions.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Export own.
From iris.prelude Require Import options.

(** * Names *)

(** A name says where the invariant is kept, and which ghost name counts the
    parts of its stake. *)
Record name := Name { level : nat; slot : positive; stake_name : gname }.

(** * Ghost state *)

(** What the registry keeps for one invariant: its code, and the ghost name
    of its stake. Equality on it is the equality of Rocq. *)
Definition entryO (code : Type) : ofe := leibnizO (code * gname).

(** One registry for each level, all under one ghost name. The authority of a
    level is owned by the mask that covers that level. *)
Definition regUR (code : Type) : ucmra :=
  discrete_funUR (λ _ : nat, authUR (gmapUR positive (agreeR (entryO code)))).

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

(** [interp M c] is the meaning of the code [c] when [M b] is the mask of
    bound [b]. [below c l] says that the depth of [c] is below [l]: [c]
    reaches no mask of bound [l] or more. The one law is that the meaning of
    a code depends on the masks it reaches, and on no other. *)
Class Universe (Σ : gFunctors) (code : Type) := {
  below : code → nat → Prop;
  interp : (nat → iProp Σ) → code → iProp Σ;
  interp_local c l M1 M2 :
    below c l → (∀ b, b < l → M1 b ⊣⊢ M2 b) → interp M1 c ⊣⊢ interp M2 c;
}.

Section world.
  Context `{!levGS Σ code, !Universe Σ code}.
  Implicit Types (c : code) (n : name) (l b : nat) (dq : dfrac) (q : Qp).
  Implicit Types (I : gmap positive (code * gname)) (M : nat → iProp Σ).

  (** ** The registry *)

  Local Abbreviation levUR := (authUR (gmapUR positive (agreeR (entryO code)))).

  Definition to_reg I : gmapUR positive (agreeR (entryO code)) :=
    fmap (M:=gmap positive) (to_agree (A:=entryO code)) I.

  Definition reg_auth l I : iProp Σ :=
    own reg_name (discrete_fun_singleton (B:=λ _, levUR) l (● to_reg I)).

  Definition reg_frag l (i : positive) (e : code * gname) : iProp Σ :=
    own reg_name (discrete_fun_singleton (B:=λ _, levUR) l
      (◯ {[ i := to_agree (A:=entryO code) e ]})).

  (** The levels from [N] up, with nothing registered yet. *)
  Definition reg_rest (N : nat) : iProp Σ :=
    own reg_name ((λ l, if decide (N ≤ l) then ● to_reg ∅ else ε) : regUR code).

  Lemma reg_lookup l I i e : reg_auth l I -∗ reg_frag l i e -∗ ⌜I !! i = Some e⌝.
  Proof.
    iIntros "Ha Hf". iDestruct (own_valid_2 with "Ha Hf") as "Hv".
    rewrite discrete_fun_singleton_op discrete_fun_validI.
    iSpecialize ("Hv" $! l). rewrite discrete_fun_lookup_singleton.
    iDestruct "Hv" as %[Hi _]%auth_both_valid_discrete. iPureIntro.
    apply singleton_included_l in Hi as (y & Hy & Hincl).
    rewrite /to_reg lookup_fmap in Hy.
    apply Some_equiv_eq in Hy as (a & Ha & Hy).
    apply fmap_Some in Ha as (e' & HIi & ->). rewrite -Hy in Hincl.
    apply Some_included_total, to_agree_included in Hincl.
    by rewrite (leibniz_equiv e e' Hincl).
  Qed.

  Lemma reg_alloc l I i e :
    I !! i = None → reg_auth l I ==∗ reg_auth l (<[i:=e]> I) ∗ reg_frag l i e.
  Proof.
    iIntros (Hi) "Ha". rewrite /reg_auth /reg_frag -own_op.
    iApply (own_update with "Ha"). rewrite discrete_fun_singleton_op.
    apply discrete_fun_singleton_update, auth_update_alloc.
    rewrite /to_reg fmap_insert. apply alloc_singleton_local_update; [|done].
    by rewrite lookup_fmap Hi.
  Qed.

  Lemma reg_rest_S N : reg_rest N ⊣⊢ reg_auth N ∅ ∗ reg_rest (S N).
  Proof.
    rewrite /reg_rest /reg_auth -own_op. f_equiv. intros l.
    rewrite discrete_fun_lookup_op. destruct (decide (l = N)) as [->|].
    - rewrite discrete_fun_lookup_singleton.
      rewrite decide_True; [|lia]. rewrite decide_False; [|lia].
      by rewrite right_id.
    - rewrite discrete_fun_lookup_singleton_ne; [|done]. rewrite left_id.
      destruct (decide (N ≤ l)), (decide (S N ≤ l)); try done; lia.
  Qed.

  (** ** The facts and the tokens of the library *)

  (** [Invariant(name, P, .Atomic, level)]. The level is in the name. It is a
      fact: it owns nothing but the knowledge of what the registry holds. *)
  Definition invariant n c : iProp Σ :=
    reg_frag (level n) (slot n) (c, stake_name n).

  (** [Stake(name, part)] is [stake n (DfracOwn part)], and [Permanent(name)]
      is [stake n DfracDiscarded]. Either one says that the invariant was not
      cancelled, which is what [open] asks. *)
  Definition stake n dq : iProp Σ := own (stake_name n) dq.

  Global Instance invariant_persistent n c : Persistent (invariant n c).
  Proof. apply _. Qed.
  Global Instance invariant_timeless n c : Timeless (invariant n c).
  Proof. apply _. Qed.
  Global Instance stake_timeless n dq : Timeless (stake n dq).
  Proof. apply _. Qed.
  Global Instance permanent_persistent n : Persistent (stake n DfracDiscarded).
  Proof. apply _. Qed.

  (** ** The masks *)

  (** What the world keeps for one invariant of level [l]: its content, or
      the whole stake once it is cancelled. *)
  Definition kept M l (e : code * gname) : iProp Σ :=
    ⌜below e.1 l⌝ ∗ (interp M e.1 ∨ own e.2 (DfracOwn 1)).

  (** One level of the world, over masks [M] for the levels below it. *)
  Definition lev_pre M l : iProp Σ :=
    ∃ I, reg_auth l I ∗ [∗ map] e ∈ I, kept M l e.

  (** [mask_upto k b] is the mask of bound [b] when [b ≤ k]. Each step of the
      recursion adds one level, whose contents speak of the masks before
      it. *)
  Fixpoint mask_upto (k : nat) : nat → iProp Σ :=
    match k with
    | 0 => λ _, True
    | S k => λ b,
        if decide (b ≤ k) then mask_upto k b
        else mask_upto k k ∗ lev_pre (mask_upto k) k
    end%I.

  (** [Mask(thread, bound)], inside one atomic step: the contents of every
      invariant of a level below [b], with none of them open. *)
  Definition mask b : iProp Σ := mask_upto b b.

  (** The level [l] of the world. *)
  Definition lev l : iProp Σ := lev_pre mask l.

  (** The levels from [l], [k] of them. *)
  Definition levs l k : iProp Σ := [∗ list] l' ∈ seq l k, lev l'.

  Lemma kept_local M1 M2 l e :
    (∀ b, b < l → M1 b ⊣⊢ M2 b) → kept M1 l e ⊣⊢ kept M2 l e.
  Proof.
    intros HM. rewrite /kept.
    iSplit; iIntros "[%Hb H]"; (iSplit; [done|]);
      (iDestruct "H" as "[H|H]"; [iLeft|by iRight]);
      by iApply (interp_local _ _ M1 M2 Hb HM).
  Qed.

  Lemma lev_pre_local M1 M2 l :
    (∀ b, b < l → M1 b ⊣⊢ M2 b) → lev_pre M1 l ⊣⊢ lev_pre M2 l.
  Proof.
    intros HM. rewrite /lev_pre. do 3 f_equiv.
    apply big_sepM_proper=> ???. by apply kept_local.
  Qed.

  Lemma mask_upto_le k b : b ≤ k → mask_upto k b ⊣⊢ mask b.
  Proof.
    induction k as [|k IH]; intros Hb.
    - by replace b with 0 by lia.
    - simpl. destruct (decide (b ≤ k)); [by apply IH|].
      replace b with (S k) by lia. rewrite /mask /=.
      by rewrite decide_False; [|lia].
  Qed.

  Lemma mask_0 : mask 0 ⊣⊢ True.
  Proof. done. Qed.

  (** The mask of the next bound is the mask of this one and one level. *)
  Lemma mask_S b : mask (S b) ⊣⊢ mask b ∗ lev b.
  Proof.
    rewrite /mask /=. rewrite decide_False; [|lia]. f_equiv.
    apply lev_pre_local=> b' ?. apply mask_upto_le. lia.
  Qed.

  Lemma levs_S l k : levs l (S k) ⊣⊢ levs l k ∗ lev (l + k).
  Proof. by rewrite /levs seq_S big_sepL_app /= right_id. Qed.

  Lemma mask_add l k : mask (l + k) ⊣⊢ mask l ∗ levs l k.
  Proof.
    induction k as [|k IH].
    - by rewrite Nat.add_0_r /levs /= right_id.
    - by rewrite Nat.add_succ_r mask_S IH levs_S assoc.
  Qed.

  (** The [Mask] goes down and up: a mask is the mask of any lower bound and
      the levels between the two. *)
  Lemma mask_split l b : l ≤ b → mask b ⊣⊢ mask l ∗ levs l (b - l).
  Proof. intros. rewrite -mask_add. by replace (l + (b - l)) with b by lia. Qed.

  Lemma mask_lower l b : l ≤ b → mask b ⊢ mask l ∗ (mask l -∗ mask b).
  Proof.
    intros. rewrite (mask_split l b) //. iIntros "[$ Hl] $". done.
  Qed.

  (** ** One invariant taken out of its level *)

  (** The level of [n] with the entry of [n] taken out. *)
  Definition hole n c : iProp Σ :=
    ∃ I, ⌜I !! slot n = Some (c, stake_name n)⌝ ∗ ⌜below c (level n)⌝ ∗
      reg_auth (level n) I ∗
      [∗ map] e ∈ delete (slot n) I, kept mask (level n) e.

  Lemma lev_hole n c :
    invariant n c -∗ lev (level n) -∗
    (interp mask c ∨ stake n (DfracOwn 1)) ∗ hole n c.
  Proof.
    iIntros "Hi (%I & Ha & HI)".
    iDestruct (reg_lookup with "Ha Hi") as %Hl.
    iDestruct (big_sepM_delete with "HI") as "[[%Hb Hk] HI]"; [done|].
    iSplitL "Hk"; [iExact "Hk"|]. iExists I. by iFrame.
  Qed.

  Lemma hole_lev n c :
    (interp mask c ∨ stake n (DfracOwn 1)) -∗ hole n c -∗ lev (level n).
  Proof.
    iIntros "Hc (%I & %Hl & %Hb & Ha & HI)". iExists I. iFrame "Ha".
    iApply big_sepM_delete; [done|]. iFrame "HI". iSplit; [done|]. iExact "Hc".
  Qed.

  (** [Opened(name, .Atomic)]: what is left of the mask of bound [b] when
      the invariant [n] is open and the mask is at the level of [n]. *)
  Definition opened n c b : iProp Σ :=
    ⌜level n < b⌝ ∗ hole n c ∗ levs (S (level n)) (b - S (level n)).

  (** ** The stake *)

  (** A [Stake] is cut and joined by part. *)
  Lemma stake_split n q1 q2 :
    stake n (DfracOwn (q1 + q2)) ⊣⊢ stake n (DfracOwn q1) ∗ stake n (DfracOwn q2).
  Proof. by rewrite /stake -own_op dfrac_op_own. Qed.

  (** The whole [Stake] is the most there is: no other part of it, and no
      [Permanent], is beside it. *)
  Lemma stake_whole_exclusive n dq : stake n (DfracOwn 1) -∗ stake n dq -∗ False.
  Proof.
    iIntros "H1 H2". iDestruct (own_valid_2 with "H1 H2") as %Hv.
    by apply dfrac_valid_own_l in Hv.
  Qed.

  (** [make_permanent]: the whole stake is given up, and the invariant can
      never be cancelled. *)
  Lemma make_permanent n : stake n (DfracOwn 1) ==∗ stake n DfracDiscarded.
  Proof.
    iIntros "H". iApply (own_update with "H"). apply dfrac_discard_update.
  Qed.

  (** ** The rules of the library *)

  (** [open]. The mask has a bound above the level. It goes down to the
      level, and the content comes out as it is, with no later. Any part of
      the stake will do, and so will [Permanent]. *)
  Lemma open n c b dq :
    level n < b →
    invariant n c -∗ stake n dq -∗ mask b -∗
    interp mask c ∗ opened n c b ∗ stake n dq ∗ mask (level n).
  Proof.
    iIntros (Hb) "Hi Hs Hm".
    rewrite (mask_split (S (level n)) b); [|lia]. rewrite mask_S.
    iDestruct "Hm" as "[[$ Hl] Hr]".
    iDestruct (lev_hole with "Hi Hl") as "[[Hc|Hd] Hh]".
    - by iFrame.
    - iDestruct (stake_whole_exclusive with "Hd Hs") as %[].
  Qed.

  (** [close]. The content goes back, and the mask goes up to its bound. *)
  Lemma close n c b :
    interp mask c -∗ opened n c b -∗ mask (level n) -∗ mask b.
  Proof.
    iIntros "Hc (%Hb & Hh & Hr) Hm".
    rewrite (mask_split (S (level n)) b); [|lia]. rewrite mask_S.
    iFrame "Hm Hr". iApply (hole_lev with "[Hc] Hh"). by iLeft.
  Qed.

  (** [cancel]. The whole stake takes the place of the content, for good. *)
  Lemma cancel n c b :
    level n < b →
    invariant n c -∗ stake n (DfracOwn 1) -∗ mask b -∗ interp mask c ∗ mask b.
  Proof.
    iIntros (Hb) "Hi Hs Hm".
    rewrite (mask_split (S (level n)) b); [|lia]. rewrite mask_S.
    iDestruct "Hm" as "[[$ Hl] $]".
    iDestruct (lev_hole with "Hi Hl") as "[[Hc|Hd] Hh]".
    - iFrame "Hc". iApply (hole_lev with "[Hs] Hh"). by iRight.
    - iDestruct (stake_whole_exclusive with "Hd Hs") as %[].
  Qed.

  (** [create]. The depth of the content is below the level, which is what
      lets a level of the world hold it. *)
  Lemma create c l b :
    below c l → l < b →
    interp mask c -∗ mask b ==∗
    ∃ n, ⌜level n = l⌝ ∗ invariant n c ∗ stake n (DfracOwn 1) ∗ mask b.
  Proof.
    iIntros (Hc Hb) "Hc Hm".
    iDestruct (mask_split (S l) b with "Hm") as "[Hm Hr]"; [lia|].
    iDestruct (mask_S with "Hm") as "[Hm (%I & Ha & HI)]".
    iMod (own_alloc (DfracOwn 1)) as (γ) "Hs"; [done|].
    destruct (exist_fresh (dom I)) as [i Hi%not_elem_of_dom].
    iMod (reg_alloc _ _ i (c, γ) with "Ha") as "[Ha Hf]"; [done|].
    iModIntro. iExists (Name l i γ). iFrame "Hf Hs". iSplit; [done|].
    iApply (mask_split (S l) b); [lia|]. iFrame "Hr".
    iApply mask_S. iFrame "Hm". iExists _. iFrame "Ha".
    iApply big_sepM_insert; [done|]. by iFrame.
  Qed.

  (** ** The whole world *)

  (** Every level, with every invariant closed. This is what holds between
      two steps of the machine. *)
  Definition world : iProp Σ := ∃ N, mask N ∗ reg_rest N.

  Lemma reg_rest_levs N k : reg_rest N ⊢ levs N k ∗ reg_rest (N + k).
  Proof.
    induction k as [|k IH].
    - by rewrite Nat.add_0_r /levs /= left_id.
    - rewrite IH levs_S Nat.add_succ_r (reg_rest_S (N + k)).
      iIntros "($ & Ha & $)". iExists ∅. iFrame "Ha".
      by rewrite big_sepM_empty.
  Qed.

  (** A step takes from the world the mask of any bound, and owes it back.
      This is where the [Mask] of a thread comes from. *)
  Lemma world_mask b : world ⊢ mask b ∗ (mask b -∗ world).
  Proof.
    iIntros "(%N & Hm & Hr)".
    iDestruct (reg_rest_levs N b with "Hr") as "[Hl Hr]".
    iAssert (mask (N + b)) with "[Hm Hl]" as "Hm".
    { rewrite mask_add. iFrame. }
    iDestruct (mask_lower b with "Hm") as "[$ Hm]"; [lia|].
    iIntros "Hb". iExists (N + b). iFrame "Hr". by iApply "Hm".
  Qed.

  Lemma reg_rest_world : reg_rest 0 ⊢ world.
  Proof. iIntros "H". iExists 0. by iFrame. Qed.
End world.

(** The registry is made once, with nothing in it. What the codes mean can be
    chosen after, since the empty world does not depend on it. *)
Lemma reg_init `{!levGpreS Σ code} :
  ⊢ |==> ∃ γ, reg_rest (levGS0:=LevGS Σ code _ γ) 0.
Proof.
  iMod (own_alloc ((λ _, ● to_reg ∅) : regUR code)) as (γ) "H".
  { intros l. by apply auth_auth_valid. }
  iModIntro. iExists γ. iStopProof. rewrite /reg_rest. by f_equiv.
Qed.

Global Typeclasses Opaque invariant stake mask lev levs hole opened world.
Global Opaque mask.
