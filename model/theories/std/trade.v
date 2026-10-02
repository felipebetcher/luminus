(** A trade: [std/trade.lus].

    | The library | The model |
    | [Give], [Get], [Kept] | codes, read by [interp M] |
    | [Trade(Give, Get, bound)] | the code [CTrade give get], and [Trade M give get], what it means |
    | [make], [use] | the same names |
    | [Lt(depth(Kept), .Succ(bound))] | [below kept (S bound)] |

    A trade is a code, so it may be the content of an invariant. Its code
    is a wand: from [give], after an update, [get]. A wand owns what it
    needs and does not name it, so the kept part is in no code, as it is
    in no type of the library.

    The step of the library is a tracked function that captures nothing:
    here it is an entailment with an update, [kept ∗ give ⊢ |==> get], as
    the step of [at_step] is. A trade is used once: it holds its kept
    part, which [use] takes.

    The depth of the code is that of [give] and of [get] ([trade_below]).
    The library adds [bound] to it, and asks [shallow] of the kept part.
    The model needs neither: the meaning of the wand reads the masks that
    [give] and [get] reach, and no other, whatever the kept part holds.
    So a level that the library allows for a trade is one the model allows
    ([trade_depth]), and [make] does not use [shallow].

    The lemmas hold for the codes of [props.v] over any tokens, and for
    any masks [M]: for the masks of the logic too. *)

From iris.proofmode Require Import proofmode.
From luminus.invariants Require Import world props.
From iris.prelude Require Import options.

Section trade.
  Context {atom modal : Type} {Σ : gFunctors} {PROP : bi}.
  Context `{!BiEmbed (iPropI Σ) PROP, !BiBUpd PROP}.
  Context `{!levGS Σ (prop atom modal)}.
  Context (atom_interp : atom → PROP).
  Context (modal_interp : modal → PROP → PROP).
  Context `{!∀ m, Proper ((⊣⊢) ==> (⊣⊢)) (modal_interp m)}.
  Local Instance trade_universe : Universe PROP (prop atom modal) :=
    prop_universe atom_interp modal_interp.
  Implicit Types (give get kept : prop atom modal) (M : family → nat → PROP).

  (** The code of [Trade(Give, Get, bound)]. *)
  Definition CTrade give get : prop atom modal := PWand give (PUpd get).

  Definition Trade M give get : PROP := interp M (CTrade give get).

  (** [make]: the kept part goes into the trade, with its step. *)
  Lemma make M give get (bound : nat) kept :
    below kept (S bound) →
    (interp M kept ∗ interp M give ⊢ |==> interp M get) →
    interp M kept ⊢ Trade M give get.
  Proof. iIntros (_ Hstep) "K G". iApply Hstep. iFrame. Qed.

  (** [use]: the trade and a [Give] are a call of the step. *)
  Lemma use M give get : Trade M give get ∗ interp M give ⊢ |==> interp M get.
  Proof. iIntros "[T G]". by iApply "T". Qed.

  (** The depth of a trade is that of what it takes and of what it gives. *)
  Lemma trade_below give get l :
    below (CTrade give get) l ↔ below give l ∧ below get l.
  Proof. done. Qed.

  (** So a trade is below every level the library puts it below. *)
  Lemma trade_depth give get (bound l : nat) :
    below give l → below get l → bound < l → below (CTrade give get) l.
  Proof. intros ?? _. by apply trade_below. Qed.

  (** A trade is the content of an invariant: its meaning reads the masks
      below its depth only. *)
  Lemma trade_local give get l M1 M2 :
    below give l → below get l → (∀ f b, b < l → M1 f b ⊣⊢ M2 f b) →
    Trade M1 give get ⊣⊢ Trade M2 give get.
  Proof. intros ???. by apply (interp_local _ l); [apply trade_below|]. Qed.
End trade.
