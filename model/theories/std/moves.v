(** The moves of [std/invariant.lus], one lemma for each, over every kind.

    | The library | The model |
    | [Kind] | [kind]: [KAtomic], [KLocal owner], [KSequential cells] |
    | [Invariant(name, P, kind, level)] | [Invariant n c kd l]: the fact of [world.v], the level, and the family of the kind |
    | [Stake(name, part)], [Permanent(name)] | [Stake n q], [Permanent n] |
    | [Opened(name, kind, thread, bound)] | [Opened n kd th b] |
    | [Owed(kind, Q)], [Runs(kind, thread)] | [Owed kd Q], [Runs kd th] |
    | [P], a content | a code [c], read by [interp mask c] |
    | [Lt(depth(P), level)], [Objective(P)] | [below c l], [Objective (interp mask c)] |

    An invariant of the kind [.Local(owner)] is in the family of the
    thread [owner]. One of the kind [.Atomic] or [.Sequential] is in the
    family [Shared].

    The family [Shared] is where the reading of a move is more than an
    entailment. Its mask is not held by a thread: it is beside the state
    of the machine, and a step lends it at a bound and takes it back whole
    at that bound ([thread_wp_atomic], [thread_wp_tracked]). A tracked move
    is an update, and the update of a move on an invariant is [lend kd b
    b']: it holds the lent mask at the bound [b] and gives it back at [b'],
    as the update [|={E1,E2}=>] of Iris holds the invariants of Iris at the
    mask [E1] and gives them back at [E2]. The two bounds are those of the
    [Mask] the move takes and gives: [open] lowers the lent mask with the
    [Mask], to the level of the invariant, and [close] raises both back to
    the bound its [Opened] records. So each move takes the tokens and the
    premises of the library, and no other. At the kind [.Local] the update
    is one of ghost state.

    [one_mask_twice] says why the lent mask is in the update and not in
    the [Mask]: a [Mask] that opens an invariant of the family [Shared]
    with no other token, and that gives the lent mask back at whatever
    bound it is when the step ends, gives a content twice. The rule of
    [thread_wp_atomic] is what the rule of the checker for an [Opened] of
    such an invariant says: the update is around one atomic instruction at
    most. *)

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

Section moves.
  Local Set Default Proof Using "All".
  Context {code : Type} `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}.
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
      [b]. A kind that one thread opens takes none of it. *)
  Definition Lent kd b : vProp :=
    match kd with
    | KLocal _ => True
    | _ => mask Shared b
    end.

  (** The update of a tracked move on an invariant. It holds the mask of
      [Shared] that the step lends at the bound [b], and gives it back at
      [b']: the update [|={E1,E2}=>] of Iris holds the invariants of Iris
      in the same way, at the mask [E1], and gives them back at [E2]. The
      two bounds are those of the [Mask] that the move takes and gives, so
      a move names no bound the library does not. At the kind [.Local] it
      is an update of ghost state. *)
  Definition lend kd b b' (P : vProp) : vProp := Lent kd b ==∗ Lent kd b' ∗ P.

  (** [Opened(name, kind, thread, bound)]. It records the thread and the
      bound of the [Mask] that [open] took, which is the bound the lent
      mask is given back at. The content is not in its type: the fact
      [Invariant] says what it is. *)
  Definition Opened n kd th b : vProp :=
    ⌜Runs kd th⌝ ∗ ∃ c,
      match kd with
      | KLocal _ => opened n c b
      | _ => opened n c b ∗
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
  Lemma create (c : name → code) (L : name → vProp) (Kept : vProp) kd l th b :
    (∀ n, below (c n) l) → l < b → Runs kd th →
    Owed kd (∀ n, Objective (interp mask (c n))) →
    (∀ n, Stake n 1 ∗ Kept ⊢ |==> interp mask (c n) ∗ L n) →
    Kept -∗ Mask th b -∗
    lend kd b b (∃ n, Invariant n (c n) kd l ∗ L n ∗ Mask th b).
  Proof.
    rewrite /lend. iIntros (Hdeep Hb Hruns Hobj Hfill) "Hk Hm Hl".
    rewrite /Mask /Invariant. iDestruct "Hm" as "[Hrun Hm]".
    destruct kd as [|owner|cells]; simpl in *.
    2: { subst owner.
      iMod (create_named c L (Thread (thread_key th)) l b Hdeep Hb
              with "Hm [Hk]") as (n Hn) "(Hi & HL & Hm)".
      { iIntros (n _) "Hs". iApply Hfill. iFrame. }
      iModIntro. iFrame "Hl". iExists n. by iFrame. }
    all: iMod (create_shared_named c L l b Hobj Hdeep Hb with "Hl [Hk]")
        as (n Hn) "(Hi & HL & Hl)";
      [iIntros (n _) "Hs"; iApply Hfill; iFrame|];
      iModIntro; iFrame "Hl"; iExists n; by iFrame.
  Qed.

  (** [open], with any part of the [Stake] or with [Permanent]. *)
  Lemma open_any n c kd l th b dq :
    l < b → Runs kd th →
    Invariant n c kd l -∗ stake n dq -∗ Mask th b -∗
    lend kd b l (interp mask c ∗ Opened n kd th b ∗ stake n dq ∗ Mask th l).
  Proof.
    rewrite /lend. iIntros (Hb Hruns) "[[%Hf %Hlev] #Hi] Hs Hm Hl". subst l.
    rewrite /Mask /Opened. iDestruct "Hm" as "[Hrun Hm]". iModIntro.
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
  Lemma open n c kd l th b q :
    l < b → Runs kd th →
    Invariant n c kd l -∗ Stake n q -∗ Mask th b -∗
    lend kd b l (interp mask c ∗ Opened n kd th b ∗ Stake n q ∗ Mask th l).
  Proof. apply open_any. Qed.

  (** [open_permanent]. [Permanent] is a fact, so it is not given back. *)
  Lemma open_permanent n c kd l th b :
    l < b → Runs kd th →
    Invariant n c kd l -∗ Permanent n -∗ Mask th b -∗
    lend kd b l (interp mask c ∗ Opened n kd th b ∗ Mask th l).
  Proof.
    iIntros (??) "Hi Hp Hm".
    iDestruct (open_any with "Hi Hp Hm") as "H"; [done..|].
    rewrite /lend. iIntros "Hl".
    iMod ("H" with "Hl") as "($ & $ & $ & _ & $)". done.
  Qed.

  (** [close]. *)
  Lemma close n c kd l th b :
    Owed kd (Objective (interp mask c)) →
    Invariant n c kd l -∗ Opened n kd th b -∗ interp mask c -∗
    Mask th l -∗ lend kd l b (Mask th b).
  Proof.
    rewrite /lend.
    iIntros (Hobj) "[[%Hf %Hlev] #Hi] [%Hruns (%c' & Ho)] Hc Hm Hl". subst l.
    rewrite /Mask. iDestruct "Hm" as "[Hrun Hm]". iModIntro. iFrame "Hrun".
    destruct kd as [|owner|cells]; simpl in *.
    2: { subst owner. iDestruct (opened_agree with "Hi Ho") as %->.
      iFrame "Hl". by iApply (close_local with "Hc Ho Hm"). }
    all: iDestruct "Ho" as "[Ho Hw]";
      iDestruct (opened_agree with "Hi Ho") as %->;
      iDestruct (close_shared with "Hc Ho Hl") as "$"; [done|];
      by iApply "Hw".
  Qed.

  (** [cancel]. *)
  Lemma cancel n c kd l th b :
    l < b → Runs kd th →
    Invariant n c kd l -∗ Stake n 1 -∗ Mask th b -∗
    lend kd b b (interp mask c ∗ Mask th b).
  Proof.
    rewrite /lend. iIntros (Hb Hruns) "[[%Hf %Hlev] #Hi] Hs Hm Hl". subst l.
    rewrite /Mask. iDestruct "Hm" as "[Hrun Hm]". iModIntro. iFrame "Hrun".
    destruct kd as [|owner|cells]; simpl in *.
    2: { subst owner. iFrame "Hl".
      iDestruct (cancel_local with "Hi Hs Hm") as "[$ $]"; done. }
    all: iDestruct (cancel_shared with "Hi Hs Hl") as "[Hc Hl]"; [done..|];
      by iFrame.
  Qed.

  (** [make_permanent]. *)
  Lemma make_permanent n : Stake n 1 ⊢ |==> Permanent n.
  Proof. apply world.make_permanent. Qed.

  (** ** What keeps an invariant from staying open *)

  (** An invariant that any thread opens is not open beside the lent mask
      at the bound of its [Opened]. The step takes the mask back at the
      bound it lent it at, so the invariant is closed before the step
      ends. *)
  Lemma opened_not_lent n c kd l th b :
    kind_fam kd = Shared →
    Invariant n c kd l -∗ Opened n kd th b -∗ Lent kd b -∗ False.
  Proof.
    iIntros (Hkd) "[[%Hf _] _] [_ (%c' & Ho)] Hl". rewrite Hkd in Hf.
    destruct kd as [|owner|cells]; [|done|]; simpl.
    all: iDestruct "Ho" as "[Ho _]"; rewrite -Hf;
      iApply (opened_not_whole with "Ho Hl").
  Qed.

  (** ** The rule of the checker for an [Opened] *)

  (** Moves in a row: the bound at which one gives the lent mask back is
      the bound at which the next takes it. *)
  Lemma lend_bind kd b b1 b2 P Q :
    lend kd b b1 P -∗ (P -∗ lend kd b1 b2 Q) -∗ lend kd b b2 Q.
  Proof.
    rewrite /lend. iIntros "H1 H2 Hl".
    iMod ("H1" with "Hl") as "[Hl HP]". iApply ("H2" with "HP Hl").
  Qed.

  (** While an invariant that any thread opens is open, its thread runs
      tracked moves and one atomic instruction at most, and the step ends
      with the lent mask back at the bound it was lent at ([lang.md] 4.8,
      LUS4024). So moves that open such an invariant before the
      instruction, and moves that close it after, make one step of the
      thread. *)
  Lemma lend_instr kd b b' th E e Φ P `{!Atomic e} :
    kind_fam kd = Shared → to_val e = None →
    lend kd b b' P -∗ (P -∗ instr th E e (λ v, lend kd b' b (Φ v))) -∗
    thread_wp th E e Φ.
  Proof.
    iIntros (Hkd He) "H1 H2". iApply (thread_wp_atomic _ _ _ _ b); [done|].
    iIntros "Hl". destruct kd as [|owner|cells]; simpl in Hkd; [|done|].
    all: rewrite /lend /Lent /=; iMod ("H1" with "Hl") as "[Hl HP]"; iModIntro;
      iApply (instr_wand with "(H2 HP) [Hl]");
      iIntros (v) "H"; by iMod ("H" with "Hl") as "[$ $]".
  Qed.

  (** The same with no instruction: the moves open and close the
      invariant within the step. *)
  Lemma lend_tracked kd b th E e Φ :
    kind_fam kd = Shared → to_val e = None →
    lend kd b b (thread_wp th E e Φ) ⊢ thread_wp th E e Φ.
  Proof.
    iIntros (Hkd He) "H". iApply (thread_wp_tracked _ _ _ _ b); [done|].
    iIntros "Hl". destruct kd as [|owner|cells]; simpl in Hkd; [|done|].
    all: rewrite /lend /Lent /=; by iMod ("H" with "Hl") as "[$ $]".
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
