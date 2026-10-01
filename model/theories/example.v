(** Two small programs proved with the lemmas of the model and nothing
    else. They show that the lemmas fit each other: what one gives is what
    the next one takes. *)

From iris.proofmode Require Import proofmode.
From gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Import instructions heap builtin frozen.
From iris.prelude Require Import options.

(** A cell of an integer: allocated, written, read and freed. *)
Definition one_cell : expr :=
  let: "p" := alloc_cells [ #1 ] in
  if: "p" = #0 then #0
  else "p" <- #7;;
       let: "x" := !"p" in
       delete [ #1; "p" ];;
       "x".

(** A record of two integers, built in its cell field by field, the second
    field first, and freed. *)
Definition two_fields : expr :=
  let: "p" := alloc_cells [ #2 ] in
  if: "p" = #0 then #0
  else ("p" +ₗ #1) <- #3;;
       "p" <- #1;;
       let: "x" := !("p" +ₗ #1) in
       delete [ #2; "p" ];;
       "x".

Section example.
  Context `{!memG Σ}.

  Lemma one_cell_spec tid E :
    ↑histN ⊆ E →
    {{{ heap }}} one_cell @ tid; E {{{ w, RET w; heap ∗ ⌜w = #0 ∨ w = #7⌝ }}}.
  Proof.
    iIntros (? Φ) "Hh Post". rewrite /one_cell.
    wp_bind (alloc_cells _). iApply (alloc_spec int with "Hh"); [done|].
    iIntros "!>" (w) "[Hh [->|(%l & -> & Hl & Ha)]]"; wp_let; wp_op; wp_if.
    { iApply "Post". iFrame. by iLeft. }
    wp_apply (store_one int _ _ _ _ 7 #7 with "[$Hl]"); [done..|].
    iIntros "Hl". wp_seq.
    wp_apply (read_one int with "Hl"); [done..|].
    iIntros (w) "[%Hw Hl]". simplify_eq/=. wp_let.
    wp_apply (free_any int with "[$Hh $Hl $Ha]"); [done|].
    iIntros "Hh". wp_seq. iApply "Post". iFrame. by iRight.
  Qed.

  Lemma two_fields_spec tid E :
    ↑histN ⊆ E →
    {{{ heap }}} two_fields @ tid; E {{{ w, RET w; heap ∗ ⌜w = #0 ∨ w = #3⌝ }}}.
  Proof.
    iIntros (? Φ) "Hh Post". rewrite /two_fields.
    wp_bind (alloc_cells _).
    iApply (alloc_spec (record [int; int]) with "Hh"); [done|].
    iIntros "!>" (w) "[Hh [->|(%l & -> & Hl & Ha)]]"; wp_let; wp_op; wp_if.
    { iApply "Post". iFrame. by iLeft. }
    (* The layout: the first field at 0, the second at 1. *)
    rewrite (record_uninit_cut_mend [int; int] [0; 1]%nat); [|done].
    iDestruct "Hl" as "(Hx & Hy & _)". wp_op.
    wp_apply (store_one int _ _ _ _ 3 #3 with "[$Hy]"); [done..|].
    iIntros "Hy". wp_seq.
    rewrite shift_lblock_0.
    wp_apply (store_one int _ _ _ _ 1 #1 with "[$Hx]"); [done..|].
    iIntros "Hx". wp_seq. wp_op.
    wp_apply (read_one int with "Hy"); [done..|].
    iIntros (w) "[%Hw Hy]". simplify_eq/=. wp_let.
    iAssert (access (record [int; int]) l (Init (1, (3, ()))) 1)
      with "[Hx Hy]" as "Hl".
    { rewrite (record_cut_mend [int; int] [0; 1]%nat); [|done].
      rewrite /= shift_lblock_0. iFrame. }
    wp_apply (free_any (record [int; int]) with "[$Hh $Hl $Ha]"); [done|].
    iIntros "Hh". wp_seq. iApply "Post". iFrame. by iRight.
  Qed.
End example.
