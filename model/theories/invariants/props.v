(** A universe of codes: the propositions an invariant may hold, as syntax.

    The content of an invariant of the language is a type whose values are
    tokens and facts. A type is syntax, so its model is a code. This file
    gives one such syntax, over the tokens of any machine, and says what
    each code means. It is one [Universe]; [world.v] works over any.

    Four things are worth reading here.

    [PInv] means the fact [invariant], which holds a code and not its
    meaning. So an invariant may hold the fact of any invariant, of any
    level, its own level and above included: the fact reaches no mask.

    [PMask] means a mask. A function kept in an invariant takes a mask and
    gives it back, and that is the only way a content reaches a mask. Its
    bound is what the depth counts.

    [PExist] binds a value of a type of Rocq, and that type is smaller than
    the type of codes. No code binds a code.

    [PMod] is a modality of the logic the codes are read in. Over the
    machine of weak memory it is [At]: the content at what a write
    published. Over the propositions of Iris there is none. *)

From iris.algebra Require Import dfrac.
From iris.bi Require Export embedding.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Export own.
From luminus.invariants Require Export world.
From iris.prelude Require Import options.

Inductive prop (atom modal : Type) : Type :=
  | PPure (φ : Prop)
  | PAtom (a : atom)
  | PSep (p q : prop atom modal)
  | POr (p q : prop atom modal)
  | PExist {A : Type} (f : A → prop atom modal)
  | PForall {A : Type} (f : A → prop atom modal)
  | PWand (p q : prop atom modal)
  | PPers (p : prop atom modal)
  | PUpd (p : prop atom modal)
  | PMod (m : modal) (p : prop atom modal)
  | PMask (f : family) (b : nat)
  | PInv (n : name) (p : prop atom modal)
  | PStake (n : name) (dq : dfrac)
  | POnce (γ : gname).

Global Arguments PPure {_ _} _.
Global Arguments PAtom {_ _} _.
Global Arguments PSep {_ _} _ _.
Global Arguments POr {_ _} _ _.
Global Arguments PExist {_ _ _} _.
Global Arguments PForall {_ _ _} _.
Global Arguments PWand {_ _} _ _.
Global Arguments PPers {_ _} _.
Global Arguments PUpd {_ _} _.
Global Arguments PMod {_ _} _ _.
Global Arguments PMask {_ _} _ _.
Global Arguments PInv {_ _} _ _.
Global Arguments PStake {_ _} _ _.
Global Arguments POnce {_ _} _.

Section codes.
  Context {atom modal : Type}.
  Implicit Types (p q : prop atom modal).

  (** A tracked function kept as a value: it takes [p] and the mask of the
      family [f] and of bound [b], and gives [q] and the mask back. It may
      be called any number of times. *)
  Definition PFun (f : family) (b : nat) p q : prop atom modal :=
    PPers (PWand (PSep p (PMask f b)) (PUpd (PSep q (PMask f b)))).

  (** [Trade(Give, Get)]: used once, it takes [give] and the mask of bound
      [b], and gives [get] and the mask back. What it keeps is not named: a
      wand owns it. *)
  Definition PTrade (f : family) (b : nat) give get : prop atom modal :=
    PWand (PSep give (PMask f b)) (PUpd (PSep get (PMask f b))).

  (** One code for each entry of a list, side by side. *)
  Definition PAll (ps : list (prop atom modal)) : prop atom modal :=
    foldr PSep (PPure True) ps.

  (** The depth of [p] is below [l]: every mask that [p] reaches has a bound
      below [l]. *)
  Fixpoint prop_below p (l : nat) : Prop :=
    match p with
    | PPure _ | PAtom _ | PInv _ _ | PStake _ _ | POnce _ => True
    | PSep p q | POr p q | PWand p q => prop_below p l ∧ prop_below q l
    | PExist f | PForall f => ∀ a, prop_below (f a) l
    | PPers p | PUpd p | PMod _ p => prop_below p l
    | PMask _ b => b < l
    end.

  Lemma all_below ps l : Forall (λ p, prop_below p l) ps → prop_below (PAll ps) l.
  Proof. induction 1; simpl; auto. Qed.
End codes.

Section interp.
  Context {atom modal : Type} {Σ : gFunctors} {PROP : bi}.
  Context `{!BiEmbed (iPropI Σ) PROP, !BiBUpd PROP}.
  Context `{!levGS Σ (prop atom modal)}.
  Context (atom_interp : atom → PROP).
  Context (modal_interp : modal → PROP → PROP).
  Context `{!∀ m, Proper ((⊣⊢) ==> (⊣⊢)) (modal_interp m)}.
  Implicit Types (p q : prop atom modal) (M : family → nat → PROP).

  Fixpoint prop_interp M p : PROP :=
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
    | PMod m p => modal_interp m (prop_interp M p)
    | PMask f b => M f b
    | PInv n p => invariant n p
    | PStake n dq => stake n dq
    | POnce γ => once γ
    end.

  Lemma prop_interp_local p l M1 M2 :
    prop_below p l → (∀ f b, b < l → M1 f b ⊣⊢ M2 f b) →
    prop_interp M1 p ⊣⊢ prop_interp M2 p.
  Proof using Type*.
    intros Hp HM.
    induction p as [| |p IHp q IHq|p IHp q IHq|A f IH|A f IH|p IHp q IHq
                    |p IH|p IH|m p IH|f b|n p IH|n dq|γ]; simpl in *.
    - done.
    - done.
    - destruct Hp. by rewrite IHp ?IHq.
    - destruct Hp. by rewrite IHp ?IHq.
    - f_equiv=> a. by apply IH.
    - f_equiv=> a. by apply IH.
    - destruct Hp. by rewrite IHp ?IHq.
    - by rewrite IH.
    - by rewrite IH.
    - by rewrite IH.
    - by apply HM.
    - done.
    - done.
    - done.
  Qed.

  Lemma all_interp `{!BiAffine PROP} M ps :
    prop_interp M (PAll ps) ⊣⊢ [∗ list] p ∈ ps, prop_interp M p.
  Proof.
    induction ps as [|p ps IH]; simpl; [by rewrite bi.True_emp|].
    by rewrite IH.
  Qed.

  (** The universe of these codes. *)
  Definition prop_universe : Universe PROP (prop atom modal) :=
    {| below := prop_below; interp := prop_interp;
       interp_local := prop_interp_local |}.
End interp.

(** A logic with no modality for its codes. *)
Definition no_modal {PROP : bi} (m : Empty_set) (P : PROP) : PROP :=
  match m with end.
Global Instance no_modal_proper {PROP : bi} (m : Empty_set) :
  Proper ((⊣⊢) ==> (⊣⊢)) (no_modal (PROP:=PROP) m).
Proof. destruct m. Qed.

(** * What the codes can say, and what they cannot *)

Section tests.
  Local Set Default Proof Using "All".
  Context {atom modal : Type} {Σ : gFunctors} {PROP : bi}.
  Context `{!BiEmbed (iPropI Σ) PROP, !BiBUpd PROP, !BiAffine PROP}.
  Context `{!BiEmbedBUpd (iPropI Σ) PROP}.
  Context `{!levGS Σ (prop atom modal)}.
  Context (atom_interp : atom → PROP).
  Context (modal_interp : modal → PROP → PROP).
  Context `{!∀ m, Proper ((⊣⊢) ==> (⊣⊢)) (modal_interp m)}.
  Context `{!Keeps PROP}.
  Local Instance tests_universe : Universe PROP (prop atom modal) :=
    prop_universe atom_interp modal_interp.
  Implicit Types (p q : prop atom modal) (n : name).

  (** The family of the tests keeps a content as it is. *)
  Context (f : family) (keeps_id : ∀ P, keep f P ⊣⊢ P).

  Local Lemma keeps_out P : keep f P ⊢ P.
  Proof. by rewrite keeps_id. Qed.
  Local Lemma keeps_in P : P ⊢ keep f P.
  Proof. by rewrite keeps_id. Qed.

  (** An invariant may hold the fact of an invariant of any level: the fact
      has a depth below every level. *)
  Lemma create_holds_invariant n p l b :
    l < b →
    invariant n p -∗ mask f b -∗ |==>
    ∃ m, ⌜fam m = f ∧ level m = l⌝ ∗ invariant m (PInv n p) ∗
         stake m (DfracOwn 1) ∗ mask f b.
  Proof.
    iIntros (?) "#Hn Hm". iApply (create (PInv n p) with "[] Hm"); [done..|].
    by iApply keeps_in.
  Qed.

  (** An invariant may hold a function that opens the invariants below a
      bound, when that bound is below its own level. Here the function is
      taken out of the invariant, the invariant is closed, the mask is
      lowered to the bound of the function, and the function is called. *)
  Lemma call_kept_function n p b top dq :
    fam n = f → b ≤ level n → level n < top →
    invariant n (PFun f b (PPure True) p) -∗ stake n dq -∗ mask f top -∗ |==>
    interp mask p ∗ stake n dq ∗ mask f top.
  Proof.
    intros Hf ??. pose proof keeps_out as Hout. pose proof keeps_in as Hin.
    destruct Hf. iIntros "#Hn Hs Hm".
    iDestruct (open with "Hn Hs Hm") as "(Hf & Ho & $ & Hm)"; [done|].
    iDestruct (Hout with "Hf") as "Hf".
    iAssert (□ (⌜True⌝ ∗ mask (fam n) b -∗ |==> interp mask p ∗ mask (fam n) b))%I
      with "[Hf]" as "#Hf'"; [iExact "Hf"|].
    iDestruct (close n (PFun (fam n) b (PPure True) p) with "[] Ho Hm") as "Hm".
    { iApply Hin. iExact "Hf'". }
    iDestruct (mask_lower _ b with "Hm") as "[Hb Hm]"; [lia|].
    iMod ("Hf'" with "[$Hb]") as "[$ Hb]". by iApply "Hm".
  Qed.

  (** The depth of a kept function is its bound. So an invariant cannot
      hold a function that opens the invariant itself: such a function
      takes a mask of a bound above the level. *)
  Lemma fun_below f' b p q l :
    prop_below (PFun f' b p q) l ↔ prop_below p l ∧ prop_below q l ∧ b < l.
  Proof. simpl. naive_solver. Qed.

  (** The content of [paradox.v], with the mask of bound [b], has no place
      in an invariant of a level that [b] is above. *)
  Lemma bad_not_below f' b l p :
    l ≤ b → ¬ prop_below (POr p (PFun f' b (PPure True) (PPure False))) l.
  Proof. simpl. lia. Qed.

  (** A trade is made from a kept part and a step, and is used once. *)
  Lemma trade_make kept give get b :
    interp mask kept -∗
    (interp mask kept -∗ interp mask give -∗ mask f b -∗ |==>
     interp mask get ∗ mask f b) -∗
    interp mask (PTrade f b give get).
  Proof. iIntros "Hk Hstep [Hg Hm]". iApply ("Hstep" with "Hk Hg Hm"). Qed.

  Lemma trade_use give get b :
    interp mask (PTrade f b give get) -∗ interp mask give -∗ mask f b -∗ |==>
    interp mask get ∗ mask f b.
  Proof. iIntros "Ht Hg Hm". iApply ("Ht" with "[$Hg $Hm]"). Qed.
End tests.

(** No code binds a code: the type bound by [PExist] is smaller than the
    type of codes. This is what the type of the content of an invariant
    being at one fixed universe says in the language. *)
Fail Definition binds_a_code (atom modal : Type) : prop atom modal :=
  PExist (λ p : prop atom modal, p).
