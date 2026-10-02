(** The moves of [std/invariant.lus], one lemma for each, over every kind.

    | The library | The model |
    | [Kind] | [kind]: [KAtomic], [KLocal owner], [KSequential cells] |
    | [Invariant(name, P, kind, level)] | [Invariant n c kd l]: the fact of [world.v], the level, and the family of the kind |
    | [Stake(name, part)], [Permanent(name)] | [Stake n q], [Permanent n] |
    | [Opened(name, kind, thread, bound)] | [Opened n kd th b bs] |
    | [Owed(kind, Q)], [Runs(kind, thread)] | [Owed kd Q], [Runs kd th] |
    | [P], a content | a code [c], read by [interp mask c] |
    | [Lt(depth(P), level)], [Objective(P)] | [below c l], [Objective (interp mask c)] |

    An invariant of the kind [.Local(owner)] is in the family of the
    thread [owner]. One of the kind [.Atomic] or [.Sequential] is in the
    family [Shared].

    Where the model differs from the library is the family [Shared]. Its
    mask is not held by a thread: it is beside the state of the machine,
    and a step lends it at a bound and takes it back whole at that bound
    ([thread_wp_atomic], [thread_wp_tracked]). So a move on an invariant
    that any thread opens takes one more token, [Lent kd bs], the mask of
    [Shared] at the bound [bs], and one more premise, [Under kd l bs]: the
    level is below [bs]. At the kind [.Local] both are nothing. The
    [Opened] of such an invariant records [bs] beside the bound of the
    [Mask], so [close] gives the lent mask back at [bs].

    [one_mask_twice] says why one token is not enough: a [Mask] that opens
    an invariant of the family [Shared] with no other token, and that gives
    the lent mask back at whatever bound it is when the step ends, gives a
    content twice. *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.std Require Export invariant.
From luminus.atomics Require Import masks.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** [Kind]: who opens an invariant, and for how long. *)
Inductive kind :=
  | KAtomic
  | KLocal (owner : thread)
  | KSequential (cells : list loc).

(** The family that keeps an invariant of a kind. *)
Definition kind_fam (kd : kind) : family :=
  match kd with
  | KLocal owner => Thread (thread_key owner)
  | _ => Shared
  end.

(** [Runs(kind, thread)]. *)
Definition Runs (kd : kind) (th : thread) : Prop :=
  match kd with
  | KLocal owner => owner = th
  | _ => True
  end.

(** [Owed(kind, Q)]. *)
Definition Owed (kd : kind) (Q : Prop) : Prop :=
  match kd with
  | KLocal _ => True
  | _ => Q
  end.

(** What a move on a kind that any thread opens asks of the bound of the
    lent mask: the level is below it. *)
Definition Under (kd : kind) (l bs : nat) : Prop :=
  match kd with
  | KLocal _ => True
  | _ => l < bs
  end.

Section moves.
  Local Set Default Proof Using "All".
  Context `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (th : thread) (b bs l : nat) (c : code) (n : name).
  Implicit Types (kd : kind) (dq : dfrac) (q : Qp).

  (** ** The types *)

  (** [Invariant(name, P, kind, level)]. *)
  Definition Invariant n c kd l : vProp :=
    ⌜fam n = kind_fam kd ∧ level n = l⌝ ∗ invariant n c.

  (** [Stake(name, part)] and [Permanent(name)]. *)
  Definition Stake n q : vProp := stake n (DfracOwn q).
  Definition Permanent n : vProp := stake n DfracDiscarded.

  (** The mask of the family [Shared] that a step lends, at the bound
      [bs]. A kind that one thread opens takes none of it. *)
  Definition Lent kd bs : vProp :=
    match kd with
    | KLocal _ => True
    | _ => mask Shared bs
    end.

  (** [Opened(name, kind, thread, bound)]. It records the thread and the
      bound of the [Mask] that [open] took. Of a kind that any thread opens
      it records the bound [bs] of the lent mask too. The content is not in
      its type: the fact [Invariant] says what it is. *)
  Definition Opened n kd th b bs : vProp :=
    ⌜Runs kd th⌝ ∗ ∃ c,
      match kd with
      | KLocal _ => opened n c b
      | _ => opened n c bs ∗
             (local_mask (thread_key th) (level n) -∗
              local_mask (thread_key th) b)
      end.

  Global Instance Invariant_persistent n c kd l : Persistent (Invariant n c kd l).
  Proof. apply _. Qed.
  Global Instance Permanent_persistent n : Persistent (Permanent n).
  Proof. apply _. Qed.

  (** The fact of an invariant and what is left of its level while it is
      open name one content. *)
  Lemma opened_agree n c c' b : invariant n c -∗ opened n c' b -∗ ⌜c' = c⌝.
  Proof.
    rewrite /opened /hole /invariant.
    iIntros "Hi (_ & (%I & %Hl & _ & Ha & _) & _)".
    iDestruct (embed_fact _ _ _ (reg_lookup _ _ _ _ _) with "Ha Hi") as %Hl'.
    iPureIntro. congruence.
  Qed.

  (** ** Stakes *)

  Lemma split_stake n p q : Stake n (p + q) ⊢ Stake n p ∗ Stake n q.
  Proof. by rewrite /Stake stake_split. Qed.

  Lemma join_stake n p q : Stake n p ∗ Stake n q ⊢ Stake n (p + q).
  Proof. by rewrite /Stake stake_split. Qed.

  (** ** The five moves *)

  (** [create]. [fill] is a tracked function: an entailment, with the
      updates of ghost state it may make. *)
  Lemma create (c : name → code) (L : name → vProp) (Kept : vProp)
      kd l th b bs :
    (∀ n, below (c n) l) → l < b → Under kd l bs → Runs kd th →
    Owed kd (∀ n, Objective (interp mask (c n))) →
    (∀ n, Stake n 1 ∗ Kept ⊢ |==> interp mask (c n) ∗ L n) →
    Kept -∗ Mask th b -∗ Lent kd bs ==∗
    ∃ n, Invariant n (c n) kd l ∗ L n ∗ Mask th b ∗ Lent kd bs.
  Proof.
    iIntros (Hdeep Hb Hbs Hruns Hobj Hfill) "Hk Hm Hl".
    rewrite /Mask /Invariant. iDestruct "Hm" as "[Hrun Hm]".
    destruct kd as [|owner|cells]; simpl in *.
    2: { subst owner.
      iMod (create_named c L (Thread (thread_key th)) l b Hdeep Hb
              with "Hm [Hk]") as (n Hn) "(Hi & HL & Hm)".
      { iIntros (n _) "Hs". iApply Hfill. iFrame. }
      iModIntro. iExists n. by iFrame. }
    all: iMod (create_shared_named c L l bs Hobj Hdeep Hbs with "Hl [Hk]")
        as (n Hn) "(Hi & HL & Hl)";
      [iIntros (n _) "Hs"; iApply Hfill; iFrame|];
      iModIntro; iExists n; by iFrame.
  Qed.

  (** [open], with any part of the [Stake] or with [Permanent]. *)
  Lemma open_any n c kd l th b bs dq :
    l < b → Under kd l bs → Runs kd th →
    Invariant n c kd l -∗ stake n dq -∗ Mask th b -∗ Lent kd bs -∗
    interp mask c ∗ Opened n kd th b bs ∗ stake n dq ∗ Mask th l ∗ Lent kd l.
  Proof.
    iIntros (Hb Hbs Hruns) "[[%Hf %Hlev] #Hi] Hs Hm Hl". subst l.
    rewrite /Mask /Opened. iDestruct "Hm" as "[Hrun Hm]".
    destruct kd as [|owner|cells]; simpl in *.
    2: { subst owner.
      iDestruct (open_local with "Hi Hs Hm") as "(Hc & Ho & Hs & Hm)"; [done..|].
      by iFrame. }
    all: iDestruct (open_shared with "Hi Hs Hl") as "(Hc & Ho & Hs & Hl)";
        [done..|];
      iDestruct (mask_lower _ (level n) with "Hm") as "[Hm Hw]"; [lia|];
      by iFrame.
  Qed.

  (** [open]. *)
  Lemma open n c kd l th b bs q :
    l < b → Under kd l bs → Runs kd th →
    Invariant n c kd l -∗ Stake n q -∗ Mask th b -∗ Lent kd bs -∗
    interp mask c ∗ Opened n kd th b bs ∗ Stake n q ∗ Mask th l ∗ Lent kd l.
  Proof. apply open_any. Qed.

  (** [open_permanent]. [Permanent] is a fact, so it is not given back. *)
  Lemma open_permanent n c kd l th b bs :
    l < b → Under kd l bs → Runs kd th →
    Invariant n c kd l -∗ Permanent n -∗ Mask th b -∗ Lent kd bs -∗
    interp mask c ∗ Opened n kd th b bs ∗ Mask th l ∗ Lent kd l.
  Proof.
    iIntros (???) "Hi Hp Hm Hl".
    iDestruct (open_any with "Hi Hp Hm Hl") as "($ & $ & _ & $ & $)"; done.
  Qed.

  (** [close]. *)
  Lemma close n c kd l th b bs :
    Owed kd (Objective (interp mask c)) →
    Invariant n c kd l -∗ Opened n kd th b bs -∗ interp mask c -∗
    Mask th l -∗ Lent kd l -∗
    Mask th b ∗ Lent kd bs.
  Proof.
    iIntros (Hobj) "[[%Hf %Hlev] #Hi] [%Hruns (%c' & Ho)] Hc Hm Hl". subst l.
    rewrite /Mask. iDestruct "Hm" as "[$ Hm]".
    destruct kd as [|owner|cells]; simpl in *.
    2: { subst owner. iDestruct (opened_agree with "Hi Ho") as %->.
      iSplit; [|done]. by iApply (close_local with "Hc Ho Hm"). }
    all: iDestruct "Ho" as "[Ho Hw]";
      iDestruct (opened_agree with "Hi Ho") as %->;
      iDestruct (close_shared with "Hc Ho Hl") as "$"; [done|];
      by iApply "Hw".
  Qed.

  (** [cancel]. *)
  Lemma cancel n c kd l th b bs :
    l < b → Under kd l bs → Runs kd th →
    Invariant n c kd l -∗ Stake n 1 -∗ Mask th b -∗ Lent kd bs -∗
    interp mask c ∗ Mask th b ∗ Lent kd bs.
  Proof.
    iIntros (Hb Hbs Hruns) "[[%Hf %Hlev] #Hi] Hs Hm Hl". subst l.
    rewrite /Mask. iDestruct "Hm" as "[$ Hm]".
    destruct kd as [|owner|cells]; simpl in *.
    2: { subst owner.
      iDestruct (cancel_local with "Hi Hs Hm") as "[$ $]"; done. }
    all: iDestruct (cancel_shared with "Hi Hs Hl") as "[$ $]"; done.
  Qed.

  (** [make_permanent]. *)
  Lemma make_permanent n : Stake n 1 ⊢ |==> Permanent n.
  Proof. apply world.make_permanent. Qed.

  (** ** What keeps an invariant from staying open *)

  (** An invariant that any thread opens is not open beside the lent mask
      at the bound the step lent. The step takes that mask back, so the
      invariant is closed before the step ends. *)
  Lemma opened_not_lent n c kd l th b bs :
    kind_fam kd = Shared →
    Invariant n c kd l -∗ Opened n kd th b bs -∗ Lent kd bs -∗ False.
  Proof.
    iIntros (Hkd) "[[%Hf _] _] [_ (%c' & Ho)] Hl". rewrite Hkd in Hf.
    destruct kd as [|owner|cells]; [|done|]; simpl.
    all: iDestruct "Ho" as "[Ho _]"; rewrite -Hf;
      iApply (opened_not_whole with "Ho Hl").
  Qed.

  (** ** Why one token is not enough *)

  (** Let [M] be a token with one bound, for the thread and for the lent
      mask together, and [O] its [Opened]. Say that [open] of an invariant
      of the family [Shared] takes [M] and no other token, and that [M], at
      whatever bound it is when the step ends, gives the lent mask back.
      Then a thread opens the invariant, ends the step with the [M] that
      [open] lowered, and the lent mask is whole beside the content: the
      next [open] gives the content a second time.

      So the token that is given back when a step ends says in its type
      the bound of the lent mask, and the token that [open] gives is at
      another one. *)
  Lemma one_mask_twice (M : nat → vProp) (O : vProp) n c b bs dq :
    fam n = Shared → level n < bs →
    (invariant n c -∗ stake n dq -∗ M b -∗
      interp mask c ∗ O ∗ stake n dq ∗ M (level n)) →
    (∀ b', M b' ⊢ mask Shared bs) →
    invariant n c -∗ stake n dq -∗ M b -∗ interp mask c ∗ interp mask c.
  Proof.
    iIntros (Hn Hbs Hopen Hend) "#Hi Hs Hm".
    iDestruct (Hopen with "Hi Hs Hm") as "($ & _ & Hs & Hm)".
    iDestruct (Hend with "Hm") as "Hl".
    by iDestruct (open_shared with "Hi Hs Hl") as "($ & _)".
  Qed.
End moves.

Global Typeclasses Opaque Invariant Stake Permanent Lent Opened.
