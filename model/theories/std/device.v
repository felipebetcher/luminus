(** The parts of a [Device]: [std/device.lus].

    A [Device] is the right to use a register of the hardware. The machine
    of the model has no register: no cell of it changes with no step of
    the program. So [Device] has no reading of its own here, and [read]
    and [write] have no lemma.

    What the library says of a [Device] beside those two is that it has a
    part and no content. The two moves below hold of every reading that is
    fractional in its part: [dev T l q], for a type, an address and a
    part. *)

From iris.bi Require Import fractional.
From iris.base_logic.lib Require Import own.
From iris.proofmode Require Import proofmode.
From luminus.gpfsl.base_logic Require Import vprop.
From iris.prelude Require Import options.

Section device.
  Context {Σ : gFunctors} {type address : Type}.
  Context (dev : type → address → Qp → vProp Σ).
  Context (dev_fractional : ∀ T l, Fractional (dev T l)).
  Implicit Types (T : type) (l : address) (p q : Qp).

  (** [split_device]. *)
  Lemma split_device T l p q : dev T l (p + q) ⊢ dev T l p ∗ dev T l q.
  Proof using dev_fractional. by rewrite fractional. Qed.

  (** [join_device]. *)
  Lemma join_device T l p q : dev T l p ∗ dev T l q ⊢ dev T l (p + q).
  Proof using dev_fractional. by rewrite fractional. Qed.
End device.
