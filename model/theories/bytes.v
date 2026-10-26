(** The laws of the bytes of a word. A number is made of its bytes and an
    address of its pieces, and an address is made of nothing else. *)

From stdpp Require Import list.
From luminus.gpfsl.lang Require Import lang.

Import base.

Open Scope Z_scope.

(** The bytes of a word, highest first. *)
Definition int_bytes (z : Z) (n : nat) : list lit :=
  (λ k, LitInt (byte_of z k)) <$> reverse (seq 0 n).
Definition loc_pieces (l : loc) : list lit :=
  LitPiece l <$> reverse (seq 0 8).

(** The run of an operator over a list of bytes, from a first operand. *)
Fixpoint joins M (op : bin_op) (a : lit) (bs : list lit) (r : lit) : Prop :=
  match bs with
  | [] => r = a
  | b :: bs => ∃ a', bin_op_eval M op a b a' ∧ joins M op a' bs r
  end.

Lemma int_bytes_S z n :
  int_bytes z (S n) = LitInt (byte_of z n) :: int_bytes z n.
Proof. by rewrite /int_bytes seq_S reverse_app. Qed.

Lemma int_bytes_length z n : length (int_bytes z n) = n.
Proof. by rewrite /int_bytes length_fmap length_reverse length_seq. Qed.

(** What [ByteOp] gives is a byte. *)
Lemma byte_op_is_byte M w k b : bin_op_eval M ByteOp w k b → is_byte b.
Proof.
  inversion 1; subst; simpl; [apply byte_of_range|lia].
Qed.

Lemma int_bytes_is_byte z n : Forall is_byte (int_bytes z n).
Proof.
  apply Forall_fmap, Forall_forall. intros ??. apply byte_of_range.
Qed.

Lemma loc_pieces_is_byte l : Forall is_byte (loc_pieces l).
Proof. repeat constructor. Qed.

(** A byte is poison, the name of a prophecy, which is read as poison, or
    has a number, and only a byte has one. *)
Lemma is_byte_num b :
  is_byte b ↔ b = LitPoison ∨ (∃ p, b = LitProph p) ∨ is_Some (byte_num b).
Proof.
  split.
  - destruct b; simpl; [by left|done|..|done|by eauto]; intros; right; right;
      by rewrite decide_True.
  - intros [->|[[p ->]|[n ?]]]; [done|done|]. by eapply byte_num_is_byte.
Qed.

(** The bytes of a number. Joined from a number [a], the [n] low bytes of
    [z] give [a] shifted with the low part of [z] under it. *)
Lemma byte_of_low z n :
  z `mod` 256 ^ S n = byte_of z n * 256 ^ n + z `mod` 256 ^ n.
Proof.
  rewrite /byte_of.
  have ? : 0 < 256 ^ n by apply Z.pow_pos_nonneg; lia.
  replace (256 ^ S n) with (256 ^ n * 256) by (rewrite Nat2Z.inj_succ Z.pow_succ_r; lia).
  rewrite Z.rem_mul_r; lia.
Qed.

(* [f k] is a byte whose number is byte [k] of [z], for [k] below [n]. *)
Lemma joins_bytes_of M (f : nat → lit) z n a :
  (∀ k, (k < n)%nat → byte_num (f k) = Some (byte_of z k)) →
  joins M JoinIntOp (LitInt a) (f <$> reverse (seq 0 n))
        (LitInt (a * 256 ^ n + z `mod` 256 ^ n)).
Proof.
  revert a. induction n as [|n IH]; intros a Hf.
  - simpl. f_equal. rewrite Z.mod_1_r. lia.
  - rewrite seq_S reverse_app /=. eexists. split.
    { constructor. apply Hf. lia. }
    replace (LitInt (a * 256 ^ S n + z `mod` 256 ^ S n))
      with (LitInt ((a * 256 + byte_of z n) * 256 ^ n + z `mod` 256 ^ n));
      [apply IH; intros; apply Hf; lia|].
    f_equal. rewrite byte_of_low Nat2Z.inj_succ Z.pow_succ_r; lia.
Qed.

Lemma pow_256 (n : nat) : 2 ^ (8 * n) = 256 ^ n.
Proof. rewrite Z.pow_mul_r; [done|lia..]. Qed.

(** The bytes of a number below [2^(8n)], joined, give the number. *)
Lemma join_int_bytes M z (n : nat) :
  0 ≤ z < 2 ^ (8 * n) →
  joins M JoinIntOp (LitInt 0) (int_bytes z n) (LitInt z).
Proof.
  rewrite pow_256. intros Hz.
  have := joins_bytes_of M (λ k, LitInt (byte_of z k)) z n 0.
  rewrite Z.mod_small; [|done]. intros H. apply H.
  intros. apply byte_num_int, byte_of_range.
Qed.

(** The number of the join of the pieces of an address is the number of the
    address. *)
Lemma join_num_loc_pieces M l :
  0 ≤ addr l < 2 ^ 64 →
  joins M JoinIntOp (LitInt 0) (loc_pieces l) (LitInt (addr l)).
Proof.
  intros Hl. have := joins_bytes_of M (LitPiece l) (addr l) 8 0.
  rewrite Z.mod_small; [|done]. intros H. apply H.
  intros. by apply byte_num_piece.
Qed.

(** The pieces of an address, joined, give the address. *)
Lemma join_loc_pieces M l :
  ∃ h, un_op_eval HighOp (LitPiece l 7) h ∧
    joins M JoinRefOp h (tail (loc_pieces l)) (LitLoc l).
Proof.
  eexists. split; [constructor|].
  do 6 (eexists; split; [apply BinOpJoinPiece|]).
  eexists; split; [apply BinOpJoinLast|done].
Qed.

(** Eight zero bytes, joined, give the zero. *)
Lemma join_zero_pieces M :
  ∃ h, un_op_eval HighOp (LitInt 0) h ∧
    joins M JoinRefOp h (replicate 7 (LitInt 0)) (LitInt 0).
Proof.
  eexists. split; [constructor|].
  do 7 (eexists; split; [apply BinOpJoinZero|]). done.
Qed.

(* From the zero, the join gives the zero only. *)
Lemma joins_ref_zero M bs r :
  joins M JoinRefOp (LitInt 0) bs r → r = LitInt 0.
Proof.
  induction bs as [|b bs IH]; simpl; [done|].
  intros (a & Hb & Hj). inversion Hb; subst. by apply IH.
Qed.

(* From the part from 7 down to [S k] of [l0], the join gives an address
   only of the pieces from [k] down to 0 of [l0], and that address is [l0]. *)
Lemma joins_ref_part M l0 k bs l :
  joins M JoinRefOp (LitPart l0 (S k)) bs (LitLoc l) →
  l = l0 ∧ bs = LitPiece l0 <$> reverse (seq 0 (S k)).
Proof.
  revert bs. induction k as [|k IH]; intros [|b bs] Hj; try done.
  - destruct Hj as (a & Hb & Hj). inversion Hb; subst.
    destruct bs as [|b' bs]; simpl in Hj; [by simplify_eq|].
    destruct Hj as (? & Hb' & _). inversion Hb'.
  - destruct Hj as (a & Hb & Hj). inversion Hb; subst.
    destruct (IH _ Hj) as [-> ->]. split; [done|].
    by rewrite (seq_S (S k)) reverse_app.
Qed.

(** An address comes of its own eight pieces, in their order, and of no
    other bytes: no list of numbers makes an address. *)
Lemma join_ref_loc_inv M b h bs l :
  un_op_eval HighOp b h →
  joins M JoinRefOp h bs (LitLoc l) →
  b :: bs = loc_pieces l.
Proof.
  intros Hh Hj. inversion Hh; subst; clear Hh.
  - by destruct (joins_ref_part _ _ 6 _ _ Hj) as [-> ->].
  - by apply joins_ref_zero in Hj.
Qed.

(** A part is not a byte: no cell of bytes holds an address half made. *)
Lemma part_not_byte l k : ¬ is_byte (LitPart l k).
Proof. intros []. Qed.

(** The comparison of two bytes. Where it has a step, the two are two numbers
    or one piece twice, and it gives what the comparison of their numbers
    gives. *)
Lemma lit_comparable_bytes a b :
  is_byte a → is_byte b → lit_comparable a b →
  (∃ z1 z2, a = LitInt z1 ∧ b = LitInt z2) ∨ (∃ l k, a = LitPiece l k ∧ b = a).
Proof. intros Ha Hb. inversion 1; subst; naive_solver. Qed.

Lemma eq_op_bytes M a b r :
  is_byte a → is_byte b → bin_op_eval M EqOp a b r →
  ∃ n1 n2, byte_num a = Some n1 ∧ byte_num b = Some n2 ∧
    r = lit_of_bool (bool_decide (n1 = n2)).
Proof.
  intros Ha Hb He. inversion He as [| | | | | |?? Heq|?? Hne| | | | | | | | | | | | | | | | | | |];
    subst; [inversion Heq|inversion Hne]; subst; try done; simpl in Ha, Hb.
  - eexists _, _. rewrite !byte_num_int; [|done..].
    by rewrite bool_decide_true.
  - eexists _, _. rewrite !byte_num_piece; [|done..].
    by rewrite bool_decide_true.
  - eexists _, _. rewrite !byte_num_int; [|done..].
    by rewrite bool_decide_false.
Qed.

(* A piece has no comparison with a number, with another piece or with
   poison. *)
Lemma piece_comparable l k b : lit_comparable (LitPiece l k) b → b = LitPiece l k.
Proof. by inversion 1. Qed.

Lemma poison_not_comparable b :
  ¬ lit_comparable LitPoison b ∧ ¬ lit_comparable b LitPoison.
Proof. split; inversion 1. Qed.

(** What an update in place of a byte writes is a byte: the result of the
    operator modulo 256. *)
Lemma rmw_byte_is_byte op z1 z2 zn :
  rmw_at_eval RmwByte op z1 z2 = Some zn → is_byte (LitInt zn).
Proof.
  intros (z & _ & ->)%rmw_at_eval_byte. simpl. by apply Z.mod_pos_bound.
Qed.

(** What the laws stand on: nothing is assumed, and no proof is left open. *)
Print Assumptions byte_op_is_byte.
Print Assumptions is_byte_num.
Print Assumptions join_int_bytes.
Print Assumptions join_num_loc_pieces.
Print Assumptions join_loc_pieces.
Print Assumptions join_zero_pieces.
Print Assumptions join_ref_loc_inv.
Print Assumptions lit_comparable_bytes.
Print Assumptions eq_op_bytes.
Print Assumptions piece_comparable.
Print Assumptions poison_not_comparable.
Print Assumptions rmw_byte_is_byte.
