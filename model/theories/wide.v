(** A load of an integer of several bytes that is not atomic.

    The bytes of an integer are in memory lowest first. A load of [k] bytes
    is [k] loads of one byte and the join of what they give, highest first.
    A byte that is a piece of an address is read as that byte of the number
    of the address. A byte that is poison has no join: the load is stuck. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Import machine.
From iris.prelude Require Import options.

(** The number that bytes are, lowest first. *)
Fixpoint le_num (ns : list Z) : Z :=
  match ns with
  | [] => 0
  | n :: ns => n + 256 * le_num ns
  end.

Lemma le_num_app ns n :
  le_num (ns ++ [n]) = (le_num ns + 256 ^ length ns * n)%Z.
Proof.
  induction ns as [|m ns IH]; simpl; [lia|].
  rewrite IH Nat2Z.inj_succ Z.pow_succ_r; lia.
Qed.

(** The number of [k] bytes from [l], under the number [acc]. *)
Definition load_int : val :=
  rec: "load" ["l"; "k"; "acc"] :=
    if: "k" ≤ #0 then "acc"
    else let: "j" := "k" - #1 in
         let: "b" := !("l" +ₗ "j") in
         let: "a" := BinOp JoinIntOp "acc" "b" in
         "load" ["l"; "j"; "a"].

Section wide.
  Context `{!noprolG Σ}.

  (** The load reads any part of the bytes, and gives the number they are. *)
  Lemma load_int_spec tid E l q (bs : list lit) (ns : list Z) (acc : Z) :
    ↑histN ⊆ E → Forall2 (λ b n, byte_num b = Some n) bs ns →
    {{{ l ↦∗{q} (LitV <$> bs) }}}
      load_int [ #l; #(length bs); #acc] @ tid; E
    {{{ RET #(acc * 256 ^ length bs + le_num ns);
        l ↦∗{q} (LitV <$> bs) }}}.
  Proof.
    intros ? Hbs. revert ns Hbs acc.
    induction bs as [|b bs IH] using rev_ind; intros ns Hbs acc Φ.
    - destruct ns as [|??]; [|by apply Forall2_length in Hbs].
      have -> : (acc * 256 ^ length (@nil lit) + le_num [] = acc)%Z
        by (simpl; lia).
      iIntros "H Post". wp_rec. wp_op.
      rewrite bool_decide_true; [|done]. wp_if. by iApply "Post".
    - apply Forall2_app_inv_l in Hbs as (ns' & ms & Hns & Hb & ->).
      destruct ms as [|n [|??]]; try by apply Forall2_length in Hb.
      apply Forall2_cons in Hb as [Hn _].
      iIntros "H Post". rewrite fmap_app own_loc_na_vec_app /=.
      rewrite own_loc_na_vec_singleton length_fmap length_app /=.
      iDestruct "H" as "[H Hb]".
      wp_rec. wp_op. rewrite bool_decide_false; [|lia]. wp_if.
      wp_op. wp_let. wp_op.
      have -> : (Z.of_nat (length bs + 1) - 1 = length bs)%Z by lia.
      rewrite Nat2Z.id. wp_read. wp_let.
      wp_bind (BinOp _ _ _).
      iAssert (WP BinOp JoinIntOp #acc #b @ tid; E
        {{ v, ⌜v = #(acc * 256 + n)⌝ }})%I as "W".
      { destruct b as [| |m|l' k|]; simplify_eq/=.
        - case_decide; simplify_eq. wp_op. done.
        - case_decide; simplify_eq. wp_op. done. }
      iApply (wp_wand with "W"). iIntros (v) "->". wp_let.
      iApply (IH _ Hns with "H"). iIntros "!> H".
      iSpecialize ("Post" with "[$H $Hb]").
      rewrite le_num_app (Forall2_length _ _ _ Hns).
      have -> : (acc * 256 ^ (length ns' + 1)%nat +
          (le_num ns' + 256 ^ length ns' * n) =
          (acc * 256 + n) * 256 ^ length ns' + le_num ns')%Z; [|done].
      rewrite Nat2Z.inj_add Z.pow_add_r; lia.
  Qed.
End wide.

Print Assumptions load_int_spec.
