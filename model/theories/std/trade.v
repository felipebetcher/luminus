(** A trade: [std/trade.lus].

    | The library | The model |
    | [Trade(Give, Get, bound)] | [Trade Give Get]: some kept part, and the step that makes [Get] from it and [Give] |
    | [make], [use] | the same names |

    The step of the library is a tracked function that captures nothing:
    here it is an entailment with an update, [Kept ∗ Give ⊢ |==> Get], as
    the step of [at_step] is. A trade is used once: it holds its kept
    part, which [use] takes.

    [bound] and the premise [shallow] of [make] say how deep the kept part
    is, which is what lets a trade be the content of an invariant. That is
    a fact of the codes of a content, and it is not stated here: [Trade]
    is a proposition, and no code. *)

From iris.bi Require Import monpred.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode monpred.
From luminus.gpfsl.base_logic Require Import vprop.
From iris.prelude Require Import options.

Section trade.
  Context {Σ : gFunctors}.
  Local Notation vProp := (vProp Σ).
  Implicit Types Give Get Kept : vProp.

  Definition Trade Give Get : vProp :=
    (∃ Kept, Kept ∗ ⌜Kept ∗ Give ⊢ |==> Get⌝)%I.

  (** [make]: the kept part goes into the trade, with its step. *)
  Lemma make Give Get Kept :
    (Kept ∗ Give ⊢ |==> Get) → Kept ⊢ Trade Give Get.
  Proof. iIntros (Hstep) "K". iExists Kept. by iFrame. Qed.

  (** [use]: the trade and a [Give] are a call of the step. *)
  Lemma use Give Get : Trade Give Get ∗ Give ⊢ |==> Get.
  Proof.
    iIntros "[T G]". iDestruct "T" as (Kept) "[K %Hstep]".
    iApply Hstep. iFrame.
  Qed.
End trade.
