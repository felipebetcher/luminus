(** A universe of codes: the propositions an invariant may hold, as syntax.

    The content of an invariant of the language is a type whose values are
    tokens and facts. A type is syntax, so its model is a code. This file
    gives one such syntax, over the tokens of any machine, and says what
    each code means. It is one [Universe]; [world.v] works over any.

    Three things are worth reading here.

    [PInv] means the fact [invariant], which holds a code and not its
    meaning. So an invariant may hold the fact of any invariant, of any
    level, its own level and above included: the fact reaches no mask.

    [PMask] means a mask. A function kept in an invariant takes a mask and
    gives it back, and that is the only way a content reaches a mask. Its
    bound is what the depth counts.

    [PExist] binds a value of a type of Rocq, and that type is smaller than
    the type of codes. No code binds a code. *)

From iris.algebra Require Import dfrac.
From iris.proofmode Require Import proofmode.
From luminus.invariants Require Export world.
From iris.prelude Require Import options.

Inductive prop (atom : Type) : Type :=
  | PPure (φ : Prop)
  | PAtom (a : atom)
  | PSep (p q : prop atom)
  | POr (p q : prop atom)
  | PExist {A : Type} (f : A → prop atom)
  | PForall {A : Type} (f : A → prop atom)
  | PWand (p q : prop atom)
  | PPers (p : prop atom)
  | PUpd (p : prop atom)
  | PMask (b : nat)
  | PInv (n : name) (p : prop atom)
  | PStake (n : name) (dq : dfrac).

Global Arguments PPure {_} _.
Global Arguments PAtom {_} _.
Global Arguments PSep {_} _ _.
Global Arguments POr {_} _ _.
Global Arguments PExist {_ _} _.
Global Arguments PForall {_ _} _.
Global Arguments PWand {_} _ _.
Global Arguments PPers {_} _.
Global Arguments PUpd {_} _.
Global Arguments PMask {_} _.
Global Arguments PInv {_} _ _.
Global Arguments PStake {_} _ _.

(** A tracked function kept as a value: it takes [p] and the mask of bound
    [b], and gives [q] and the mask back. It may be called any number of
    times. *)
Definition PFun {atom} (b : nat) (p q : prop atom) : prop atom :=
  PPers (PWand (PSep p (PMask b)) (PUpd (PSep q (PMask b)))).

(** [Trade(Give, Get)]: used once, it takes [give] and the mask of bound
    [b], and gives [get] and the mask back. What it keeps is not named: a
    wand owns it. *)
Definition PTrade {atom} (b : nat) (give get : prop atom) : prop atom :=
  PWand (PSep give (PMask b)) (PUpd (PSep get (PMask b))).

(** The depth of [p] is below [l]: every mask that [p] reaches has a bound
    below [l]. *)
Fixpoint prop_below {atom} (p : prop atom) (l : nat) : Prop :=
  match p with
  | PPure _ | PAtom _ | PInv _ _ | PStake _ _ => True
  | PSep p q | POr p q | PWand p q => prop_below p l ∧ prop_below q l
  | PExist f | PForall f => ∀ a, prop_below (f a) l
  | PPers p | PUpd p => prop_below p l
  | PMask b => b < l
  end.

Section interp.
  Context {atom : Type} `{!levGS Σ (prop atom)}.
  Context (atom_interp : atom → iProp Σ).
  Implicit Types (p q : prop atom) (M : nat → iProp Σ).

  Fixpoint prop_interp M p : iProp Σ :=
    match p with
    | PPure φ => ⌜φ⌝
    | PAtom a => atom_interp a
    | PSep p q => prop_interp M p ∗ prop_interp M q
    | POr p q => prop_interp M p ∨ prop_interp M q
    | PExist f => ∃ a, prop_interp M (f a)
    | PForall f => ∀ a, prop_interp M (f a)
    | PWand p q => prop_interp M p -∗ prop_interp M q
    | PPers p => □ prop_interp M p
    | PUpd p => |==> prop_interp M p
    | PMask b => M b
    | PInv n p => invariant n p
    | PStake n dq => stake n dq
    end.

  Lemma prop_interp_local p l M1 M2 :
    prop_below p l → (∀ b, b < l → M1 b ⊣⊢ M2 b) →
    prop_interp M1 p ⊣⊢ prop_interp M2 p.
  Proof.
    intros Hp HM.
    induction p as [| |p IHp q IHq|p IHp q IHq|A f IH|A f IH|p IHp q IHq
                    |p IH|p IH|b|n p IH|n dq]; simpl in *.
    - done.
    - done.
    - destruct Hp. by rewrite IHp ?IHq.
    - destruct Hp. by rewrite IHp ?IHq.
    - f_equiv=> a. by apply IH.
    - f_equiv=> a. by apply IH.
    - destruct Hp. by rewrite IHp ?IHq.
    - by rewrite IH.
    - by rewrite IH.
    - by apply HM.
    - done.
    - done.
  Qed.

  (** The universe of these codes. *)
  Definition prop_universe : Universe Σ (prop atom) :=
    {| below := prop_below; interp := prop_interp;
       interp_local := prop_interp_local |}.
End interp.

(** * What the codes can say, and what they cannot *)

Section tests.
  Context {atom : Type} `{!levGS Σ (prop atom)}.
  Context (atom_interp : atom → iProp Σ).
  Local Instance tests_universe : Universe Σ (prop atom) :=
    prop_universe atom_interp.
  Implicit Types (p q : prop atom) (n : name).

  (** An invariant may hold the fact of an invariant of any level: the fact
      has a depth below every level. *)
  Lemma create_holds_invariant n p l b :
    l < b →
    invariant n p -∗ mask b ==∗
    ∃ m, ⌜level m = l⌝ ∗ invariant m (PInv n p) ∗ stake m (DfracOwn 1) ∗ mask b.
  Proof.
    iIntros (?) "#Hn Hm". iApply (create (PInv n p) with "[] Hm"); done.
  Qed.

  (** An invariant may hold a function that opens the invariants below a
      bound, when that bound is below its own level. Here the function is
      taken out of the invariant, the invariant is closed, the mask is
      lowered to the bound of the function, and the function is called. *)
  Lemma call_kept_function n p b top dq :
    b ≤ level n → level n < top →
    invariant n (PFun b (PPure True) p) -∗ stake n dq -∗ mask top ==∗
    interp mask p ∗ stake n dq ∗ mask top.
  Proof.
    iIntros (??) "#Hn Hs Hm".
    iDestruct (open with "Hn Hs Hm") as "(Hf & Ho & $ & Hm)"; [done|].
    iAssert (□ (⌜True⌝ ∗ mask b -∗ |==> interp mask p ∗ mask b))%I
      with "[Hf]" as "#Hf'"; [iExact "Hf"|].
    iDestruct (close n (PFun b (PPure True) p) with "[] Ho Hm") as "Hm";
      [iExact "Hf'"|].
    iDestruct (mask_lower b with "Hm") as "[Hb Hm]"; [lia|].
    iMod ("Hf'" with "[$Hb]") as "[$ Hb]". by iApply "Hm".
  Qed.

  (** The depth of a kept function is its bound. So an invariant cannot
      hold a function that opens the invariant itself: such a function
      takes a mask of a bound above the level. *)
  Lemma fun_below b p q l :
    prop_below (PFun b p q) l ↔ prop_below p l ∧ prop_below q l ∧ b < l.
  Proof. simpl. naive_solver. Qed.

  (** The content of [paradox.v], with the mask of bound [b], has no place
      in an invariant of a level that [b] is above. *)
  Lemma bad_not_below b l p :
    l ≤ b → ¬ prop_below (POr p (PFun b (PPure True) (PPure False))) l.
  Proof. simpl. lia. Qed.

  (** A trade is made from a kept part and a step, and is used once. *)
  Lemma trade_make kept give get b :
    interp mask kept -∗
    (interp mask kept -∗ interp mask give -∗ mask b ==∗
     interp mask get ∗ mask b) -∗
    interp mask (PTrade b give get).
  Proof. iIntros "Hk Hstep [Hg Hm]". iApply ("Hstep" with "Hk Hg Hm"). Qed.

  Lemma trade_use give get b :
    interp mask (PTrade b give get) -∗ interp mask give -∗ mask b ==∗
    interp mask get ∗ mask b.
  Proof. iIntros "Ht Hg Hm". iApply ("Ht" with "[$Hg $Hm]"). Qed.
End tests.

(** No code binds a code: the type bound by [PExist] is smaller than the
    type of codes. This is what the type of the content of an invariant
    being at one fixed universe says in the language. *)
Fail Definition binds_a_code (atom : Type) : prop atom :=
  PExist (λ p : prop atom, p).
