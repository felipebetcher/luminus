(** The reading of a type that mentions itself through a token.

    [lang.md] 2.4 lets a type mention itself in the arguments of a declared
    former, and does not read the parameters of a constructor in an argument
    that is not a [Type]: they repeat the type the value has there. So
    [Node(at: Ref(Option(Self)), a: Access(at, .Uninit))] is a type, and so
    is a request whose field is an invariant over the cell of a request.
    Two facts give such a type a reading, and this file proves both.

    [access_uninit_shape]: the access to an empty cell reads only the size,
    the alignment and the marks of the type of the cell, not its values. So
    the field [a] of [Node] reads the same at every reading of [Node] with
    the same layout, and the layout is computed before any reading is.

    [chain_fix_unfold]: a reading made from itself by a map that keeps
    entailment and goes through the union of a rising chain is a fixpoint
    of that map: the union of the approximations [approx n], each the map
    applied [n] times to [False]. The access at [.Init(v)] holds the
    reading of [v] beside its cell, under [∗] and [∃] only, so it is such
    a map. [chain_fix_timeless] says that the union is timeless where the
    map keeps timeless readings, as [ty_rep_timeless] of [types.v] asks: no
    later guards the recursion, and none is needed. A use of the reading of
    [Self] to the left of a wand is no such map, which is why [lang.md] 2.4
    still refuses [Self] to the left of an arrow inside a token.

    What this file does not give is a code of [invariants/tokens.v] for a
    recursive type. The fact of an invariant holds the code of its content
    and not its meaning ([PInv] of [invariants/props.v]), so a content that
    names a type which carries that fact reads no meaning twice. But a
    code of a type is a finite tree, and the code of an access to a cell of
    such a type holds the code of the type inside itself. *)

From iris.bi Require Import bi.
From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Import types.
From iris.prelude Require Import options.

(** * A reading as the union of its approximations *)

Section chain.
  Context {PROP : bi} {A : Type}.
  Implicit Types (Φ Ψ : A → PROP).

  (** The map from a reading of the type to the reading of its fields. It
      keeps entailment, and it goes through the union of a rising chain:
      what it gives of the union it gives of one approximation. *)
  Context (F : (A → PROP) → A → PROP).
  Hypothesis F_mono : ∀ Φ Ψ, (∀ x, Φ x ⊢ Ψ x) → ∀ x, F Φ x ⊢ F Ψ x.
  Hypothesis F_chain : ∀ G : nat → A → PROP,
    (∀ n x, G n x ⊢ G (S n) x) →
    ∀ x, F (λ y, ∃ n, G n y)%I x ⊢ ∃ n, F (G n) x.

  Fixpoint approx (n : nat) : A → PROP :=
    match n with
    | O => λ _, False%I
    | S n => F (approx n)
    end.

  Definition chain_fix (x : A) : PROP := (∃ n, approx n x)%I.

  Lemma approx_rises n x : approx n x ⊢ approx (S n) x.
  Proof using F_mono.
    revert x. induction n as [|n IH]; intros x; simpl.
    - iIntros "[]".
    - apply F_mono. intros y. apply IH.
  Qed.

  Lemma approx_below n x : approx n x ⊢ chain_fix x.
  Proof. rewrite /chain_fix. iIntros "H". by iExists n. Qed.

  Lemma chain_fix_unfold x : chain_fix x ⊣⊢ F chain_fix x.
  Proof using F_mono F_chain.
    iSplit.
    - iIntros "H". rewrite /chain_fix. iDestruct "H" as (n) "H". destruct n as [|n].
      + iSimpl in "H". iDestruct "H" as "[]".
      + iSimpl in "H".
        iApply (F_mono (approx n) chain_fix (approx_below n) with "H").
    - iIntros "H".
      iDestruct (F_chain approx approx_rises x with "H") as (n) "H".
      rewrite /chain_fix. iExists (S n). iSimpl. iExact "H".
  Qed.

  Lemma chain_fix_timeless :
    (∀ Φ, (∀ y, Timeless (Φ y)) → ∀ y, Timeless (F Φ y)) →
    ∀ x, Timeless (chain_fix x).
  Proof.
    intros HF x. rewrite /chain_fix. apply bi.exist_timeless. intros n.
    revert x. induction n as [|n IH]; intros x; simpl; [apply _|].
    apply HF. apply IH.
  Qed.
End chain.

(** * The access to an empty cell *)

Section access.
  Context `{!memG Σ}.
  Implicit Types (T U : type Σ) (l : loc) (q : Qp).

  (** [Access(at, .Uninit, part)] reads of the type of the cell its size,
      its alignment, the marks of an empty cell and the heights of its
      erased part: what its layout fixes. *)
  Lemma access_uninit_shape T U l q :
    ty_size T = ty_size U → ty_align T = ty_align U →
    ty_empty T = ty_empty U → ty_heights T = ty_heights U →
    access T l Uninit q ⊣⊢ access U l Uninit q.
  Proof.
    intros Hs Ha He Hh.
    rewrite /access /placed_at /aligned /content_rep /content_fill /content_ghost /=.
    by rewrite Hs Ha He Hh.
  Qed.
End access.
