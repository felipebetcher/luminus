(* This file is part of the copy of gpfsl that the model keeps. It was taken
   from gpfsl at the commit 48b7183f, and it is distributed under the BSD
   licence of gpfsl, in theories/gpfsl/LICENSE. The section "The machine" of
   model/README.md says what the model changed. *)
From luminus.gpfsl.base_logic Require Import na meta_data.
From luminus.gpfsl.logic Require Import proofmode.

Require Import iris.prelude.options.

(* An allocation of the machine may give no block. [new] asks again until it
   has one, so it gives a block or does not return. A block of no cell is
   not asked of the machine. *)
Definition new : val :=
  rec: "new" ["n"] :=
    if: "n" ≤ #0 then #((42%positive, 1337):loc)
    else let: "r" := Alloc "n" in
         if: "r" = #0 then "new" ["n"] else "r".

Definition delete : val :=
  λ: ["n"; "loc"],
    if: "n" ≤ #0 then #☠
    else Free "n" "loc".

Section specs.
Context `{!noprolG Σ}.

(* The block that [new] gives starts at offset 0, where it has a cell, and
   ends below [2^64]. The number of the address it gives is above zero. *)
Lemma wp_new_offset E tid (n : Z):
  ↑histN ⊆ E → (0 ≤ n)%Z →
  {{{ True }}} new [ #n ] @ tid; E
  {{{ l, RET LitV $ LitLoc l;
      ⌜(0 < addr l ∧ addr l + n < 2 ^ 64)%Z⌝ ∗
      (⎡†l…(Z.to_nat n)⎤ ∗ ⌜l.2 = 0%Z⌝ ∨ ⌜n = 0⌝) ∗
      l ↦∗ repeat #☠ (Z.to_nat n) ∗
      [∗ list] i ∈ seq 0 (Z.to_nat n), meta_token (l >> i) ⊤ }}}.
Proof.
  iIntros (?? Φ) "_ HΦ". iLöb as "IH". wp_rec. wp_op; case_bool_decide.
  - wp_if. assert (n = 0) as -> by lia. iApply "HΦ".
    rewrite own_loc_na_vec_nil. iSplit; [done|]. auto.
  - wp_if. wp_bind (Alloc _). iApply wp_alloc; [done|lia|done|].
    iIntros "!>" (v) "[->|(%l & (-> & %Hl & %Hend) & H† & H↦ & Hm)]".
    + wp_let. wp_op. wp_if. by iApply "IH".
    + wp_let. wp_op. wp_if. iApply "HΦ". iFrame. iSplit.
      * iPureIntro. pose proof (place_pos l.1). rewrite /addr in Hend |- *. lia.
      * iLeft. by iFrame.
Qed.

Lemma wp_new E tid (n : Z):
  ↑histN ⊆ E → (0 ≤ n)%Z →
  {{{ True }}} new [ #n ] @ tid; E
  {{{ l, RET LitV $ LitLoc l;
      (⎡†l…(Z.to_nat n)⎤ ∨ ⌜n = 0⌝) ∗
      l ↦∗ repeat #☠ (Z.to_nat n) ∗
      [∗ list] i ∈ seq 0 (Z.to_nat n), meta_token (l >> i) ⊤ }}}.
Proof.
  iIntros (?? Φ) "_ HΦ". iApply wp_new_offset; [done..|].
  iIntros "!>" (l) "(_ & [[H† _]|%] & H↦ & Hm)"; iApply "HΦ"; iFrame; auto.
Qed.

Lemma wp_delete E tid (n:Z) l vl :
  ↑histN ⊆ E → n = length vl →
  {{{ l ↦∗ vl ∗ (⎡†l…(length vl)⎤ ∨ ⌜n = 0⌝) }}}
    delete [ #n; #l] @ tid; E
  {{{ RET #☠; True }}}.
Proof.
  iIntros (?? Φ) "[H↦ [H†|%]] HΦ";
    wp_lam; wp_op; case_bool_decide; try lia;
    wp_if; try wp_free; by iApply "HΦ".
Qed.
End specs.
