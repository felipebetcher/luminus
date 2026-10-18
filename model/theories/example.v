(** Two small programs proved with the lemmas of the model and nothing
    else, and then run: by the soundness of the model, neither has
    undefined behaviour. They show that the lemmas fit each other: what one
    gives is what the next one takes. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Import instructions heap builtin frozen adequacy.
From iris.prelude Require Import options.

(** A cell of an integer: allocated, written, read and freed. *)
Definition one_cell : expr :=
  let: "p" := alloc_cells 1 [ #1 ] in
  if: "p" = #0 then #0
  else "p" <- #7;;
       let: "x" := !"p" in
       delete [ #1; "p" ];;
       "x".

(** A record of two integers, built in its cell field by field, the second
    field first, and freed. *)
Definition two_fields : expr :=
  let: "p" := alloc_cells 1 [ #2 ] in
  if: "p" = #0 then #0
  else ("p" +ₗ #1) <- #3;;
       "p" <- #1;;
       let: "x" := !("p" +ₗ #1) in
       delete [ #2; "p" ];;
       "x".

Section example.
  Context `{!memG Σ}.

  (** [alloc], [write], [read], [forget], [free]. *)
  Lemma one_cell_spec tid E :
    ↑histN ⊆ E →
    {{{ heap }}} one_cell @ tid; E {{{ w, RET w; heap ∗ ⌜w = #0 ∨ w = #7⌝ }}}.
  Proof.
    iIntros (? Φ) "Hh Post". rewrite /one_cell.
    wp_bind (alloc_cells _ _). iApply (alloc_spec int with "Hh"); [done|].
    iIntros "!>" (w) "[Hh [->|(%l & -> & Hl & Ha)]]"; wp_let; wp_op; wp_if.
    { iApply "Post". iFrame. by iLeft. }
    wp_apply (store_one int _ _ _ _ 7 #7 with "[$Hl]"); [done..|].
    iIntros "Hl". wp_seq.
    wp_apply (read_one int with "Hl"); [done..|].
    iIntros (w) "[%Hw Hl]". simplify_eq/=. wp_let.
    iMod (forget with "Hl") as "Hl".
    wp_apply (free int with "[$Hh $Hl $Ha]"); [done|].
    iIntros "Hh". wp_seq. iApply "Post". iFrame. by iRight.
  Qed.

  (** [alloc], the cut of an empty record, [write] on each field, [read],
      the mend at part 1, [forget], [free]. *)
  Lemma two_fields_spec tid E :
    ↑histN ⊆ E →
    {{{ heap }}} two_fields @ tid; E {{{ w, RET w; heap ∗ ⌜w = #0 ∨ w = #3⌝ }}}.
  Proof.
    iIntros (? Φ) "Hh Post". rewrite /two_fields.
    wp_bind (alloc_cells _ _).
    iApply (alloc_spec (record [int; int]) with "Hh"); [done|].
    iIntros "!>" (w) "[Hh [->|(%l & -> & Hl & Ha)]]"; wp_let; wp_op; wp_if.
    { iApply "Post". iFrame. by iLeft. }
    (* The layout: the first field at 0, the second at 1. *)
    rewrite (record_uninit_cut_mend [int; int] [0; 1]%nat); [|done].
    iDestruct "Hl" as "(Hs & Hx & Hy & _)". wp_op.
    wp_apply (store_one int _ _ _ _ 3 #3 with "[$Hy]"); [done..|].
    iIntros "Hy". wp_seq.
    rewrite shift_lblock_0.
    wp_apply (store_one int _ _ _ _ 1 #1 with "[$Hx]"); [done..|].
    iIntros "Hx". wp_seq. wp_op.
    wp_apply (read_one int with "Hy"); [done..|].
    iIntros (w) "[%Hw Hy]". simplify_eq/=. wp_let.
    iMod (record_mend_whole [int; int] [0; 1]%nat _ _ (1, (3, ()))
      with "[$Hs Hx Hy]") as "Hl"; [done| |].
    { rewrite /= shift_lblock_0. iFrame. }
    iMod (forget with "Hl") as "Hl".
    wp_apply (free (record [int; int]) with "[$Hh $Hl $Ha]"); [done|].
    iIntros "Hh". wp_seq. iApply "Post". iFrame. by iRight.
  Qed.
End example.

(** The two programs have no undefined behaviour, and where each ends it
    gives the zero of a refusal or the word it read. They name no erased
    value, so their erased atoms are the empty type. *)
Theorem one_cell_safe : safe one_cell (λ w, w = #0 ∨ w = #7).
Proof.
  apply (soundness Empty_set). iIntros (Σ Hm _ tid) "Hh".
  iApply (one_cell_spec with "Hh"); [done|]. by iIntros "!>" (w) "[_ %]".
Qed.

Theorem two_fields_safe : safe two_fields (λ w, w = #0 ∨ w = #3).
Proof.
  apply (soundness Empty_set). iIntros (Σ Hm _ tid) "Hh".
  iApply (two_fields_spec with "Hh"); [done|]. by iIntros "!>" (w) "[_ %]".
Qed.
