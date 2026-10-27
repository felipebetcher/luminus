(** The rationals of [std/rationals.lus], and their reading as [Qc].

    A [Rat] is data of the library: zero, or a [Part] with a sign ([lang.md]
    2.10). The model reads it as the canonical rational [rat_top x /
    rat_bottom x] of std++, a [Qc]. Here the data and the functions of the
    library are transcribed line against line, [Nat] as [nat] and [Int] as
    [Z], and the reading is shown to agree with them: it is a bijection onto
    [Qc], and it takes [rat_add], [rat_neg], [rat_sub], [rat_mul],
    [rat_inverse], [rat_div], [RatLe] and [RatLt] to [+], [-], [-], [*],
    [/], [/], [≤] and [<]. A positive [Rat] is a [Part], whose reading as a
    [Qp] is [std/parts.v]; the two readings agree. *)

From Stdlib Require Import QArith Qcanon Lia.
From stdpp Require Import numbers.
From luminus.std Require Import parts.
From iris.prelude Require Import options.

(** * The data and the functions, as the library writes them *)

Inductive Rat :=
  | RZero
  | RPos (p : Part)
  | RNeg (p : Part).

(** The numerator and the denominator, in lowest terms: the sign is on the
    numerator, and zero is [0] over [1]. *)
Definition rat_top (x : Rat) : Z :=
  match x with
  | RZero => 0
  | RPos p => Z.of_nat (part_top p)
  | RNeg p => 0 - Z.of_nat (part_top p)
  end.

Definition rat_bottom (x : Rat) : nat :=
  match x with
  | RZero => 1
  | RPos p => part_bottom p
  | RNeg p => part_bottom p
  end.

(** [top / bottom] in its one spelling. [Int.Neg(p)] is [-(p + 1)], so its
    magnitude is the positive number of a [Zneg]. *)
Definition rat_fraction (top : Z) (bottom : nat) : Rat :=
  match top with
  | Z0 => RZero
  | Zpos n => RPos (part_fraction (Pos.to_nat n) bottom)
  | Zneg n => RNeg (part_fraction (Pos.to_nat n) bottom)
  end.

Definition int_rat (n : Z) : Rat := rat_fraction n 1.

Definition rat_neg (x : Rat) : Rat :=
  match x with
  | RZero => RZero
  | RPos p => RNeg p
  | RNeg p => RPos p
  end.

Definition rat_abs (x : Rat) : Rat :=
  match x with
  | RZero => RZero
  | RPos p => RPos p
  | RNeg p => RPos p
  end.

Definition rat_add (x y : Rat) : Rat :=
  rat_fraction
    (rat_top x * Z.of_nat (rat_bottom y) + rat_top y * Z.of_nat (rat_bottom x))
    (rat_bottom x * rat_bottom y).

Definition rat_sub (x y : Rat) : Rat := rat_add x (rat_neg y).

Definition rat_mul (x y : Rat) : Rat :=
  rat_fraction (rat_top x * rat_top y) (rat_bottom x * rat_bottom y).

Definition rat_inverse (x : Rat) : Rat :=
  match x with
  | RZero => RZero
  | RPos p => RPos (part_fraction (part_bottom p) (part_top p))
  | RNeg p => RNeg (part_fraction (part_bottom p) (part_top p))
  end.

Definition rat_div (x y : Rat) : Rat := rat_mul x (rat_inverse y).

Definition RatLe (x y : Rat) : Prop :=
  (rat_top x * Z.of_nat (rat_bottom y) ≤ rat_top y * Z.of_nat (rat_bottom x))%Z.

Definition RatLt (x y : Rat) : Prop :=
  (rat_top x * Z.of_nat (rat_bottom y) < rat_top y * Z.of_nat (rat_bottom x))%Z.

(** * The reading *)

Definition rat_q (x : Rat) : Qc := Q2Qc (rat_top x # Pos.of_nat (rat_bottom x)).

Lemma rat_bottom_pos x : (0 < rat_bottom x)%nat.
Proof. destruct x; simpl; auto using part_bottom_pos. Qed.

(** A denominator above zero is the positive number it reads as. *)
Lemma pos_of_nat_Z (d : nat) : (0 < d)%nat → Zpos (Pos.of_nat d) = Z.of_nat d.
Proof. intros. rewrite <-positive_nat_Z, Nat2Pos.id; lia. Qed.

(** The core: [rat_fraction n d] reads as [n / d]. *)
Lemma rat_fraction_cross n d :
  (0 < d)%nat →
  (rat_top (rat_fraction n d) * Z.of_nat d = n * Z.of_nat (rat_bottom (rat_fraction n d)))%Z.
Proof.
  intros Hd. destruct n as [|n|n]; simpl; [lia| |].
  - pose proof (part_fraction_cross (Pos.to_nat n) d ltac:(lia) Hd). nia.
  - pose proof (part_fraction_cross (Pos.to_nat n) d ltac:(lia) Hd). nia.
Qed.

Lemma rat_q_fraction n d :
  (0 < d)%nat → rat_q (rat_fraction n d) = Q2Qc (n # Pos.of_nat d).
Proof.
  intros Hd. unfold rat_q. apply Q2Qc_eq_iff. unfold Qeq; simpl.
  pose proof (rat_bottom_pos (rat_fraction n d)).
  rewrite (pos_of_nat_Z d), (pos_of_nat_Z (rat_bottom _)) by done.
  by apply rat_fraction_cross.
Qed.

(** The fraction of a numerator above zero, and of one below it. *)
Lemma fraction_pos t b : (0 < t)%nat → rat_fraction (Z.of_nat t) b = RPos (part_fraction t b).
Proof. intros. destruct t as [|t]; [lia|]. simpl. by rewrite SuccNat2Pos.id_succ. Qed.

Lemma fraction_neg t b : (0 < t)%nat → rat_fraction (0 - Z.of_nat t) b = RNeg (part_fraction t b).
Proof. intros. destruct t as [|t]; [lia|]. simpl. by rewrite SuccNat2Pos.id_succ. Qed.

(** The numerator and the denominator of a rational give it back. *)
Lemma rat_fraction_top_bottom x : rat_fraction (rat_top x) (rat_bottom x) = x.
Proof.
  destruct x as [|p|p]; simpl; [done| |].
  - rewrite fraction_pos; [|apply part_top_pos]. by rewrite part_fraction_top_bottom.
  - rewrite fraction_neg; [|apply part_top_pos]. by rewrite part_fraction_top_bottom.
Qed.

(** ** One spelling for each rational *)

Lemma part_fraction_same t1 b1 t2 b2 :
  (0 < b1)%nat → (0 < b2)%nat → (t1 * b2 = t2 * b1)%nat →
  part_fraction t1 b1 = part_fraction t2 b2.
Proof.
  intros. rewrite <-(part_fraction_scale b2 t1 b1), <-(part_fraction_scale b1 t2 b2) by lia.
  f_equal; lia.
Qed.

(** Two fractions with equal cross products are one rational. *)
Lemma rat_fraction_eq n1 d1 n2 d2 :
  (0 < d1)%nat → (0 < d2)%nat → (n1 * Z.of_nat d2 = n2 * Z.of_nat d1)%Z →
  rat_fraction n1 d1 = rat_fraction n2 d2.
Proof.
  intros H1 H2 H. destruct n1 as [|a|a], n2 as [|b|b]; simpl; try done;
    try (exfalso; nia); f_equal; apply part_fraction_same; try done;
    pose proof (positive_nat_Z a); pose proof (positive_nat_Z b); nia.
Qed.

Lemma rat_q_inj x y : rat_q x = rat_q y → x = y.
Proof.
  intros H. unfold rat_q in H. apply Q2Qc_eq_iff in H. unfold Qeq in H. simpl in H.
  pose proof (rat_bottom_pos x). pose proof (rat_bottom_pos y).
  rewrite (pos_of_nat_Z (rat_bottom x)), (pos_of_nat_Z (rat_bottom y)) in H by done.
  rewrite <-(rat_fraction_top_bottom x), <-(rat_fraction_top_bottom y).
  by apply rat_fraction_eq.
Qed.

Lemma rat_q_surj (q : Qc) : ∃ x, rat_q x = q.
Proof.
  exists (rat_fraction (Qnum q) (Pos.to_nat (Qden q))).
  rewrite rat_q_fraction by lia. rewrite Pos2Nat.id.
  apply Qc_is_canon. destruct q as [[n d] c]. simpl. apply Qred_correct.
Qed.

(** ** The functions *)

Local Lemma this_Q2Qc q : this (Q2Qc q) == q.
Proof. apply Qred_correct. Qed.

(** [rat_q x] is the fraction of its numerator and its denominator, read as a
    [Q] with an integer below. *)
Local Lemma rat_q_this x : this (rat_q x) == inject_Z (rat_top x) / inject_Z (Z.of_nat (rat_bottom x)).
Proof.
  unfold rat_q. rewrite this_Q2Qc. pose proof (rat_bottom_pos x).
  rewrite <-(pos_of_nat_Z (rat_bottom x)) by done.
  unfold Qeq, Qdiv, Qmult, Qinv; simpl. lia.
Qed.

Local Lemma fraction_this n d :
  (0 < d)%nat → this (rat_q (rat_fraction n d)) == inject_Z n / inject_Z (Z.of_nat d).
Proof.
  intros Hd. rewrite rat_q_fraction by done. rewrite this_Q2Qc.
  rewrite <-(pos_of_nat_Z d) by done. unfold Qeq, Qdiv, Qmult, Qinv; simpl. lia.
Qed.

Local Lemma nat_Q_pos (d : nat) : (0 < d)%nat → ~ inject_Z (Z.of_nat d) == 0.
Proof. intros Hd H. unfold Qeq in H. simpl in H. lia. Qed.

Lemma rat_q_add x y : rat_q (rat_add x y) = (rat_q x + rat_q y)%Qc.
Proof.
  apply Qc_is_canon. unfold Qcplus.
  pose proof (rat_bottom_pos x). pose proof (rat_bottom_pos y).
  unfold rat_add. rewrite fraction_this by lia.
  rewrite this_Q2Qc, (rat_q_this x), (rat_q_this y).
  rewrite Nat2Z.inj_mul, inject_Z_plus, !inject_Z_mult.
  field. split; by apply nat_Q_pos.
Qed.

Lemma rat_q_neg x : rat_q (rat_neg x) = (- rat_q x)%Qc.
Proof.
  apply Qc_is_canon. unfold Qcopp. rewrite this_Q2Qc, !rat_q_this.
  destruct x as [|p|p]; simpl; unfold Qeq, Qdiv, Qmult, Qinv, Qopp; simpl; lia.
Qed.

Lemma rat_q_sub x y : rat_q (rat_sub x y) = (rat_q x - rat_q y)%Qc.
Proof. unfold rat_sub, Qcminus. by rewrite rat_q_add, rat_q_neg. Qed.

Lemma rat_q_mul x y : rat_q (rat_mul x y) = (rat_q x * rat_q y)%Qc.
Proof.
  apply Qc_is_canon. unfold Qcmult.
  pose proof (rat_bottom_pos x). pose proof (rat_bottom_pos y).
  unfold rat_mul. rewrite fraction_this by lia.
  rewrite this_Q2Qc, (rat_q_this x), (rat_q_this y).
  rewrite Nat2Z.inj_mul, !inject_Z_mult.
  field. split; by apply nat_Q_pos.
Qed.

Lemma rat_q_inverse x : rat_q (rat_inverse x) = (/ rat_q x)%Qc.
Proof.
  destruct x as [|p|p]; [by apply Qc_is_canon| |];
    pose proof (part_top_pos p); pose proof (part_bottom_pos p); simpl rat_inverse.
  - rewrite <-(fraction_pos (part_bottom p) (part_top p)) by done.
    apply Qc_is_canon. unfold Qcinv. rewrite fraction_this by done.
    rewrite this_Q2Qc, rat_q_this. simpl. field. split; by apply nat_Q_pos.
  - rewrite <-(fraction_neg (part_bottom p) (part_top p)) by done.
    apply Qc_is_canon. unfold Qcinv. rewrite fraction_this by done.
    rewrite this_Q2Qc, rat_q_this. simpl.
    rewrite !(Z.sub_0_l (Z.of_nat _)), !inject_Z_opp.
    field. split; by apply nat_Q_pos.
Qed.

Lemma rat_q_div x y : rat_q (rat_div x y) = (rat_q x / rat_q y)%Qc.
Proof. unfold rat_div, Qcdiv. by rewrite rat_q_mul, rat_q_inverse. Qed.

Lemma rat_q_int n : rat_q (int_rat n) = Q2Qc (inject_Z n).
Proof. unfold int_rat. by rewrite rat_q_fraction by lia. Qed.

(** ** The orders *)

Lemma rat_le x y : RatLe x y ↔ (rat_q x ≤ rat_q y)%Qc.
Proof.
  unfold RatLe, Qcle. rewrite !rat_q_this.
  pose proof (rat_bottom_pos x). pose proof (rat_bottom_pos y).
  rewrite <-(pos_of_nat_Z (rat_bottom x)), <-(pos_of_nat_Z (rat_bottom y)) by done.
  unfold Qle, Qdiv, Qmult, Qinv; simpl. lia.
Qed.

Lemma rat_lt x y : RatLt x y ↔ (rat_q x < rat_q y)%Qc.
Proof.
  unfold RatLt, Qclt. rewrite !rat_q_this.
  pose proof (rat_bottom_pos x). pose proof (rat_bottom_pos y).
  rewrite <-(pos_of_nat_Z (rat_bottom x)), <-(pos_of_nat_Z (rat_bottom y)) by done.
  unfold Qlt, Qdiv, Qmult, Qinv; simpl. lia.
Qed.

(** ** A part is a positive rational *)

Local Lemma Qp_to_Qc_inv q : Qp_to_Qc (Qp.inv q) = (/ Qp_to_Qc q)%Qc.
Proof. by destruct q. Qed.

(** The reading of a part as a [Qp] and of a positive rational as a [Qc]
    are one rational. *)
Lemma rat_q_part p : rat_q (RPos p) = Qp_to_Qc (part_q p).
Proof.
  unfold part_q, Qp.div. rewrite Qp.to_Qc_inj_mul, Qp_to_Qc_inv.
  pose proof (part_top_pos p). pose proof (part_bottom_pos p).
  apply Qc_is_canon. unfold Qcmult, Qcinv. rewrite this_Q2Qc, rat_q_this.
  rewrite this_Q2Qc. unfold nat_q, pos_to_Qp, Qc_of_Z. simpl.
  rewrite (pos_of_nat_Z (part_top p)), (pos_of_nat_Z (part_bottom p)) by done.
  reflexivity.
Qed.
