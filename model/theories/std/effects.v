(** The effects of [std/effects.lus]: [puts] and [exit].

    [Host] has no reading. The model keeps no state of the host, so it is
    any proposition, and each lemma holds whatever it is. [open_heap] and
    [close_heap] are in [heap.v].

    The machine has no output. What [puts] does to memory is to read the
    bytes of its string up to the zero byte, so it is that loop, and its
    lemma says that no read of it is stuck.

    [exit] ends the process. The machine has no step that ends every
    thread, so [exit] is a loop that takes no step of memory and never
    ends. A run of the program in which the process ends at [exit] is the
    beginning of a run of this machine in which the thread loops there,
    and safety is a fact of every beginning of a run: no thread of it is
    stuck. So what the model proves safe with this [exit] is safe with
    the one of the system. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Import machine.
From iris.prelude Require Import options.

(** [Str]: the bytes of a string, with no zero among them. The zero that
    ends it is not in the value: it is where the string ends. *)
Definition str : Type := list Z.

Definition str_bytes (s : str) : Prop := Forall (λ z, 0 < z < 256)%Z s.

(** [puts]: the loads of the bytes from [text], up to the zero byte. *)
Definition puts : val :=
  rec: "puts" ["text"] :=
    if: !"text" = #0 then #☠ else "puts" ["text" +ₗ #1].

(** [exit]: the end of the process, read as a loop that never ends. *)
Definition exit : val :=
  rec: "exit" ["status"] := "exit" ["status"].

Section effects.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (Host : vProp) (l : loc) (q : Qp) (s : str).

  (** [Access(text, bytes, part)] at [Str]: the cells of the bytes of the
      string and of the zero after it, at the part [part]. [Str] has no
      size, so it is no [type] of [types.v], and this is its access. *)
  Definition str_access l (s : str) q : vProp :=
    ⌜str_bytes s⌝ ∗ cells l q ((λ z : Z, #z) <$> s ++ [0%Z]).

  (** [puts]: the [Host] and an access to the string at any part, both
      given back. *)
  Lemma puts_spec Host tid E l s q :
    ↑histN ⊆ E →
    {{{ Host ∗ str_access l s q }}} puts [ #l ] @ tid; E
    {{{ RET #☠; Host ∗ str_access l s q }}}.
  Proof.
    iIntros (? Φ) "[Hh [%Hs Hc]] Post".
    iInduction s as [|z s IH] forall (l Hs); simpl.
    - rewrite cells_singleton. wp_rec. wp_bind (!_)%E.
      iApply (load_spec with "Hc"); [done|]. iIntros "!> Hc". wp_op.
      wp_if. iApply "Post".
      iFrame "Hh". iSplit; [done|]. by rewrite cells_singleton.
    - apply Forall_cons in Hs as [Hz Hs].
      rewrite cells_cons. iDestruct "Hc" as "[Hz Hc]".
      wp_rec. wp_bind (!_)%E.
      iApply (load_spec with "Hz"); [done|]. iIntros "!> Hz". wp_op.
      rewrite bool_decide_false; [|lia]. wp_if. wp_op.
      iApply ("IH" with "[//] Hh Hc"). iIntros "!> [Hh [_ Hc]]".
      iApply "Post". iFrame "Hh". iSplit; [iPureIntro; by constructor|].
      rewrite cells_cons. iFrame.
  Qed.

  (** [exit]: the [Host] and a status, and the [Host] back. *)
  Lemma exit_spec Host tid E (status : Z) :
    {{{ Host }}} exit [ #status ] @ tid; E {{{ RET #☠; Host }}}.
  Proof.
    iIntros (Φ) "Hh Post". iLöb as "IH". wp_rec. iApply ("IH" with "Hh Post").
  Qed.
End effects.
