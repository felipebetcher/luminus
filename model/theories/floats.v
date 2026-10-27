(** The floats of both precisions: [Float(precision)] of [floats.lus], and
    its operations, as programs over the pure operators of the machine.

    The machine has no float. A float is its bits: the word of the unsigned
    integer of its width ([float]), and [bits_of] is that word as a natural
    number, as [nat_of] is. A load, a store and a [bitcast] keep every bit of
    a float, so [to_bits] and [from_bits] are the word itself.

    LLVM states each instruction on floats on the bits, and each is here the
    program over the word that gives those bits. [fneg], [llvm.fabs] and
    [llvm.copysign] change the sign bit alone. [llvm.is.fpclass] and [fcmp]
    read the fields: the exponent below the sign, and the fraction below it.
    [llvm.fptosi.sat] and [llvm.fptoui.sat] round towards zero, saturate,
    and give zero for a NaN. [sitofp] and [uitofp] round to the nearest, a
    tie to the even one, in the default environment of LLVM. None of them
    needs a theory of the reals: each lemma is arithmetic on words.

    The functions of [floats.lus] are written again over [nat], line against
    line, and each is read in [Z] where the programs compute. *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus.atomics Require Export shared.
From luminus Require Import access instructions builtin wide layout.
From luminus.threads Require Import soundness.
From luminus.invariants Require Import world.
From luminus Require Import widths.
From iris.prelude Require Import options.

#[local] Open Scope Z_scope.

(** ** The types *)

Inductive precision := Single | Double.

Definition width_of (p : precision) : width :=
  match p with Single => W32 | Double => W64 end.

(** A float of a precision is the word of its bits. *)
Definition float (p : precision) := integer Unsigned (width_of p).

(** [bits_of(x)]: the number its bits spell. *)
Definition bits_of {p} (x : float p) : nat := nat_of x.

Lemma bits_of_Z {p} (x : float p) : Z.of_nat (bits_of x) = int_of x.
Proof. by rewrite /bits_of -int_nat. Qed.

Lemma bits_of_bound {p} (x : float p) : 0 ≤ int_of x < pow2_bits (width_of p).
Proof. apply (int_range x). Qed.

(** The two fields below the sign, in bits. *)
Definition exponent_bits (p : precision) : nat :=
  match p with Single => 8 | Double => 11 end.
Definition fraction_bits (p : precision) : nat :=
  match p with Single => 23 | Double => 52 end.

(** ** The fields, as [floats.lus] writes them *)

Definition sign_place (p : precision) : nat :=
  pow2 (Z.to_nat (bits (width_of p)) - 1).
Definition sign_bit (p : precision) (b : nat) : nat := (b / sign_place p)%nat.
Definition unsigned_bits (p : precision) (b : nat) : nat :=
  (b `mod` sign_place p)%nat.
Definition exponent_field (p : precision) (b : nat) : nat :=
  (unsigned_bits p b / pow2 (fraction_bits p))%nat.
Definition fraction_field (p : precision) (b : nat) : nat :=
  (b `mod` pow2 (fraction_bits p))%nat.
Definition exponent_top (p : precision) : nat :=
  (pow2 (exponent_bits p) - 1)%nat.

Inductive class := Nan | Infinite | Zero | Subnormal | Normal.

Global Instance class_eq_dec : EqDecision class.
Proof. solve_decision. Defined.

Definition class_of (p : precision) (b : nat) : class :=
  match exponent_field p b with
  | O => match fraction_field p b with O => Zero | S _ => Subnormal end
  | S _ =>
      match (exponent_top p - exponent_field p b)%nat with
      | O => match fraction_field p b with O => Infinite | S _ => Nan end
      | S _ => Normal
      end
  end.

Definition order_key (p : precision) (b : nat) : nat :=
  match sign_bit p b with
  | O => (sign_place p + b)%nat
  | S _ => (sign_place p - unsigned_bits p b)%nat
  end.

(** [Ordered], [Before], [NotAfter] and [Same] of [floats.lus]. *)
Definition Ordered {p} (a b : float p) : Prop :=
  class_of p (bits_of a) ≠ Nan ∧ class_of p (bits_of b) ≠ Nan.
Definition Before {p} (a b : float p) : Prop :=
  Ordered a b ∧ (order_key p (bits_of a) < order_key p (bits_of b))%nat.
Definition NotAfter {p} (a b : float p) : Prop :=
  Ordered a b ∧ (order_key p (bits_of a) ≤ order_key p (bits_of b))%nat.
Definition Same {p} (a b : float p) : Prop :=
  Ordered a b ∧ order_key p (bits_of a) = order_key p (bits_of b).

(** ** The conversions, as [floats.lus] writes them *)

Definition bias (p : precision) : nat := (pow2 (exponent_bits p - 1) - 1)%nat.

Definition significand (p : precision) (b : nat) : nat :=
  match exponent_field p b with
  | O => fraction_field p b
  | S _ => (fraction_field p b + pow2 (fraction_bits p))%nat
  end.

Definition scale (p : precision) (b : nat) : nat :=
  match exponent_field p b with O => 1%nat | S _ => exponent_field p b end.

Definition truncated (p : precision) (b : nat) : nat :=
  (significand p b / pow2 (bias p + fraction_bits p - scale p b) *
   pow2 (scale p b - (bias p + fraction_bits p)))%nat.

(** [Int] of the prelude is read as [Z]: [int_greater] and [int_lesser] are
    [Z.max] and [Z.min], and [int_neg] is the opposite. *)
Definition saturated (s : sign) (w : width) (p : precision) (b : nat) : Z :=
  match class_of p b with
  | Nan => 0
  | Infinite =>
      match sign_bit p b with
      | O => range_high s w - 1
      | S _ => range_low s w
      end
  | _ =>
      Z.max (range_low s w)
        (Z.min (range_high s w - 1)
           (match sign_bit p b with
            | O => Z.of_nat (truncated p b)
            | S _ => - Z.of_nat (truncated p b)
            end))
  end.

Definition round_up (q r drop : nat) : nat :=
  match drop with
  | O => 0
  | S d =>
      match (r - pow2 d)%nat with
      | O => match (pow2 d - r)%nat with O => q `mod` 2 | S _ => 0 end
      | S _ => 1
      end
  end.

Definition rounded (p : precision) (n : Z) : nat :=
  let m := Z.to_nat (Z.abs n) in
  let length := (64 - leading_zeros 64 m)%nat in
  let digits := (fraction_bits p + 1)%nat in
  let drop := (length - digits)%nat in
  let q := (m / pow2 drop)%nat in
  let kept := ((q + round_up q (m `mod` pow2 drop) drop) * pow2 (digits - length))%nat in
  let sign := if bool_decide (n < 0) then sign_place p else 0%nat in
  match m with
  | O => O
  | S _ =>
      (sign + ((bias p + length) * pow2 (fraction_bits p) + kept -
               2 * pow2 (fraction_bits p)))%nat
  end.

(** ** The fields in [Z] *)

(** The weight of the sign bit, of the lowest bit of the exponent, and the
    exponent of all ones, as words. *)
Definition place (p : precision) : Z := 2 ^ (bits (width_of p) - 1).
Definition unit_exp (p : precision) : Z := 2 ^ Z.of_nat (fraction_bits p).
Definition top (p : precision) : Z := 2 ^ Z.of_nat (exponent_bits p) - 1.

Lemma place_twice p : pow2_bits (width_of p) = 2 * place p.
Proof. rewrite pow2_bits_unfold. by destruct p. Qed.

Lemma place_fields p : place p = (top p + 1) * unit_exp p.
Proof. by destruct p. Qed.

Lemma unit_exp_pos p : 0 < unit_exp p.
Proof. by destruct p. Qed.

Lemma top_pos p : 0 < top p.
Proof. by destruct p. Qed.

Lemma sign_place_Z p : Z.of_nat (sign_place p) = place p.
Proof. rewrite /sign_place pow2_Z. by destruct p. Qed.

Lemma pow2_fraction_Z p : Z.of_nat (pow2 (fraction_bits p)) = unit_exp p.
Proof. by rewrite pow2_Z. Qed.

Lemma exponent_top_Z p : Z.of_nat (exponent_top p) = top p.
Proof.
  rewrite /exponent_top Nat2Z.inj_sub.
  - rewrite pow2_Z. by destruct p.
  - assert (Z.of_nat 1 ≤ Z.of_nat (pow2 (exponent_bits p))); [|lia].
    rewrite pow2_Z. destruct p; simpl; lia.
Qed.

Section fields.
  Context (p : precision) (b : nat).

  Lemma sign_bit_Z : Z.of_nat (sign_bit p b) = Z.of_nat b `div` place p.
  Proof. by rewrite /sign_bit Nat2Z.inj_div sign_place_Z. Qed.

  Lemma unsigned_bits_Z : Z.of_nat (unsigned_bits p b) = Z.of_nat b `mod` place p.
  Proof. by rewrite /unsigned_bits Nat2Z.inj_mod sign_place_Z. Qed.

  Lemma exponent_field_Z :
    Z.of_nat (exponent_field p b) = (Z.of_nat b `mod` place p) `div` unit_exp p.
  Proof. by rewrite /exponent_field Nat2Z.inj_div unsigned_bits_Z pow2_fraction_Z. Qed.

  Lemma fraction_field_Z : Z.of_nat (fraction_field p b) = Z.of_nat b `mod` unit_exp p.
  Proof. by rewrite /fraction_field Nat2Z.inj_mod pow2_fraction_Z. Qed.
End fields.

(** The bits below the sign split into the exponent and the fraction: the
    fraction is the low bits of the whole word too, since the weight of the
    sign is a multiple of the weight of the exponent. *)
Lemma fields_split p (z : Z) :
  0 ≤ z →
  z `mod` place p = (z `mod` place p) `div` unit_exp p * unit_exp p + z `mod` unit_exp p ∧
  0 ≤ (z `mod` place p) `div` unit_exp p ≤ top p ∧
  0 ≤ z `mod` unit_exp p < unit_exp p.
Proof.
  intros Hz. pose proof (unit_exp_pos p). pose proof (top_pos p).
  pose proof (place_fields p) as Hp.
  assert (0 < place p) by nia.
  pose proof (Z.mod_pos_bound z (place p) ltac:(lia)).
  assert ((z `mod` place p) `mod` unit_exp p = z `mod` unit_exp p) as Hm.
  { apply Z.mod_mod_divide. exists (top p + 1). lia. }
  pose proof (Z.div_mod (z `mod` place p) (unit_exp p) ltac:(lia)) as Hd.
  rewrite Hm in Hd.
  split; [lia|]. split; [|apply Z.mod_pos_bound; lia].
  split; [apply Z.div_pos; lia|].
  assert ((z `mod` place p) `div` unit_exp p < top p + 1); [|lia].
  apply Z.div_lt_upper_bound; lia.
Qed.

(** [class_of] read off the bits below the sign, [m]: a NaN is above the
    exponent of all ones with no fraction, an infinity is that, a zero is
    zero, and a subnormal number is above zero and below the lowest
    exponent. *)
Lemma class_of_Z p (b : nat) :
  let m := Z.of_nat b `mod` place p in
  (class_of p b = Nan ↔ top p * unit_exp p < m) ∧
  (class_of p b = Infinite ↔ m = top p * unit_exp p) ∧
  (class_of p b = Zero ↔ m = 0) ∧
  (class_of p b = Subnormal ↔ 0 < m < unit_exp p).
Proof.
  intros m. pose proof (fields_split p (Z.of_nat b) ltac:(lia)) as (Hm & He & Hf).
  pose proof (unit_exp_pos p). pose proof (top_pos p).
  pose proof (exponent_field_Z p b) as HE. pose proof (fraction_field_Z p b) as HF.
  pose proof (exponent_top_Z p) as HT.
  fold m in HE, Hm, He. rewrite /class_of.
  destruct (exponent_field p b) as [|e] eqn:Ee;
    destruct (fraction_field p b) as [|f] eqn:Ef; simpl in HE, HF.
  - repeat split; try done; nia.
  - repeat split; try done; nia.
  - destruct (exponent_top p - S e)%nat as [|k] eqn:Ek.
    + assert (Z.of_nat (S e) = top p) by lia.
      repeat split; try done; nia.
    + assert (Z.of_nat (S e) < top p) by lia.
      repeat split; try done; nia.
  - destruct (exponent_top p - S e)%nat as [|k] eqn:Ek.
    + assert (Z.of_nat (S e) = top p) by lia.
      repeat split; try done; nia.
    + assert (Z.of_nat (S e) < top p) by lia.
      repeat split; try done; nia.
Qed.

(** [order_key] in [Z]: above the weight of the sign by the bits below it,
    or below it by them. *)
Lemma order_key_Z p (b : nat) :
  Z.of_nat b < 2 * place p →
  Z.of_nat (order_key p b) =
    if bool_decide (Z.of_nat b < place p) then place p + Z.of_nat b
    else 2 * place p - Z.of_nat b.
Proof.
  intros Hb. pose proof (place_fields p). pose proof (unit_exp_pos p).
  pose proof (top_pos p). assert (0 < place p) by nia.
  pose proof (sign_bit_Z p b) as Hs. pose proof (unsigned_bits_Z p b) as Hu.
  pose proof (sign_place_Z p). rewrite /order_key.
  destruct (sign_bit p b) as [|s] eqn:E; simpl in Hs.
  - assert (Z.of_nat b < place p).
    { symmetry in Hs. apply Z.div_small_iff in Hs; lia. }
    rewrite bool_decide_true; [|done]. lia.
  - assert (place p ≤ Z.of_nat b).
    { destruct (decide (Z.of_nat b < place p)); [|lia].
      rewrite Z.div_small in Hs; lia. }
    assert (Z.of_nat b `mod` place p = Z.of_nat b - place p) as Hm.
    { symmetry. apply (Z.mod_unique _ _ 1); [left|]; lia. }
    rewrite bool_decide_false; [|lia]. rewrite Nat2Z.inj_sub; [lia|].
    apply Nat2Z.inj_le. lia.
Qed.

(** ** The programs *)

(** [to_bits] and [from_bits] are the word. *)
Definition to_bits (a : expr) : expr := a.
Definition from_bits (a : expr) : expr := a.

(** The sign bit flipped, cleared, and taken from [b]: on the word, it is
    the weight of the sign added and the whole taken modulo the width, the
    word modulo that weight, and that and the sign bit of [b]. *)
Definition negate p (a : expr) : expr :=
  (a + #(place p)) `mod` #(pow2_bits (width_of p)).
Definition abs p (a : expr) : expr := a `mod` #(place p).
Definition copysign p (a b : expr) : expr :=
  a `mod` #(place p) + (b - b `mod` #(place p)).
Definition is_negative p (a : expr) : expr := #(place p) ≤ a.

(** The tests of the class read the bits below the sign. *)
Definition is_nan p (a : expr) : expr := #(top p * unit_exp p) < a `mod` #(place p).
Definition is_infinite p (a : expr) : expr :=
  a `mod` #(place p) = #(top p * unit_exp p).
Definition is_zero p (a : expr) : expr := a `mod` #(place p) = #0.
Definition is_subnormal p (a : expr) : expr :=
  let: "m" := a `mod` #(place p) in
  if: "m" = #0 then #false else "m" < #(unit_exp p).

(** The comparisons: false where either is a NaN, and the order of the keys
    where neither is. *)
Definition key p (a : expr) : expr :=
  if: a < #(place p) then #(place p) + a else #(2 * place p) - a.
Definition ordered p (op : bin_op) (a b : expr) : expr :=
  if: is_nan p a then #false else
  if: is_nan p b then #false else
  BinOp op (key p a) (key p b).
Definition less p (a b : expr) : expr := ordered p LtOp a b.
Definition less_equal p (a b : expr) : expr := ordered p LeOp a b.
Definition equal p (a b : expr) : expr := ordered p EqOp a b.

(** The conversions. A float to an integer: zero for a NaN, an end of the
    range for an infinity, and otherwise the significand shifted by the
    exponent less the place of its point, its sign put back, brought into
    the range. An integer to a float: its digits, its top digits kept and
    rounded to the nearest, a tie to the even one, and the exponent of its
    count of digits, which a carry of the rounding moves up by the sum. *)
Definition point (p : precision) : Z :=
  2 ^ (Z.of_nat (exponent_bits p) - 1) - 1 + Z.of_nat (fraction_bits p).

(** Every [if:] chooses between two words already computed, so that each
    program is a line of steps. A shift by a count below zero is no step:
    each count is taken at zero where it would be. *)
Definition to_integer s w p (a : expr) : expr :=
  let: "m" := a `mod` #(place p) in
  let: "e" := BinOp ShrOp "m" #(Z.of_nat (fraction_bits p)) in
  let: "f" := a `mod` #(unit_exp p) in
  let: "zero" := "e" = #0 in
  let: "g" := "f" + #(unit_exp p) in
  let: "sig" := if: "zero" then "f" else "g" in
  let: "sc" := if: "zero" then #1 else "e" in
  let: "d" := #(point p) - "sc" in
  let: "dn" := if: "d" < #0 then #0 else "d" in
  let: "u" := "sc" - #(point p) in
  let: "un" := if: "u" < #0 then #0 else "u" in
  let: "t" := BinOp ShlOp (BinOp ShrOp "sig" "dn") "un" in
  let: "nt" := #0 - "t" in
  let: "positive" := a < #(place p) in
  let: "v" := if: "positive" then "t" else "nt" in
  let: "high" := if: #(range_high s w - 1) < "v" then #(range_high s w - 1) else "v" in
  let: "clamped" := if: "v" < #(range_low s w) then #(range_low s w) else "high" in
  let: "infinite" := if: "positive" then #(range_high s w - 1) else #(range_low s w) in
  let: "finite" := if: "m" = #(top p * unit_exp p) then "infinite" else "clamped" in
  if: #(top p * unit_exp p) < "m" then #0 else "finite".

Definition digits (p : precision) : Z := Z.of_nat (fraction_bits p) + 1.

Definition from_integer p (a : expr) : expr :=
  let: "neg" := a < #0 in
  let: "na" := #0 - a in
  let: "m" := if: "neg" then "na" else a in
  let: "len" := #64 - BinOp CtlzOp "m" #64 in
  let: "d1" := "len" - #(digits p) in
  let: "drop" := if: #(digits p) < "len" then "d1" else #0 in
  let: "q" := BinOp ShrOp "m" "drop" in
  let: "r" := "m" - BinOp ShlOp "q" "drop" in
  let: "dm" := "drop" - #1 in
  let: "dmc" := if: "dm" < #0 then #0 else "dm" in
  let: "half" := BinOp ShlOp #1 "dmc" in
  let: "odd" := "q" `mod` #2 in
  let: "tie" := if: "r" = "half" then "odd" else #0 in
  let: "above" := if: "half" < "r" then #1 else "tie" in
  let: "up" := if: "drop" = #0 then #0 else "above" in
  let: "l1" := #(digits p) - "len" in
  let: "lift" := if: "len" < #(digits p) then "l1" else #0 in
  let: "kept" := BinOp ShlOp ("q" + "up") "lift" in
  let: "sign" := if: "neg" then #(place p) else #0 in
  let: "bits" := "sign" + (#(Z.of_nat (bias p)) + "len") * #(unit_exp p) + "kept"
                 - #(2 * unit_exp p) in
  if: "m" = #0 then #0 else "bits".

(** The words the two programs give, step by step. *)
Definition to_integer_z s w p (z : Z) : Z :=
  let m := z `mod` place p in
  let e := Z.shiftr m (Z.of_nat (fraction_bits p)) in
  let f := z `mod` unit_exp p in
  let zero := bool_decide (e = 0) in
  let g := f + unit_exp p in
  let sig := if zero then f else g in
  let sc := if zero then 1 else e in
  let d := point p - sc in
  let dn := if bool_decide (d < 0) then 0 else d in
  let u := sc - point p in
  let un := if bool_decide (u < 0) then 0 else u in
  let t := Z.shiftl (Z.shiftr sig dn) un in
  let nt := 0 - t in
  let positive := bool_decide (z < place p) in
  let v := if positive then t else nt in
  let high := if bool_decide (range_high s w - 1 < v) then range_high s w - 1 else v in
  let clamped := if bool_decide (v < range_low s w) then range_low s w else high in
  let infinite := if positive then range_high s w - 1 else range_low s w in
  let finite := if bool_decide (m = top p * unit_exp p) then infinite else clamped in
  if bool_decide (top p * unit_exp p < m) then 0 else finite.

Definition from_integer_z p (n : Z) : Z :=
  let neg := bool_decide (n < 0) in
  let na := 0 - n in
  let m := if neg then na else n in
  let len := 64 - ctlz_z (Z.to_nat 64) m in
  let d1 := len - digits p in
  let drop := if bool_decide (digits p < len) then d1 else 0 in
  let q := Z.shiftr m drop in
  let r := m - Z.shiftl q drop in
  let dm := drop - 1 in
  let dmc := if bool_decide (dm < 0) then 0 else dm in
  let half := Z.shiftl 1 dmc in
  let odd := q `mod` 2 in
  let tie := if bool_decide (r = half) then odd else 0 in
  let above := if bool_decide (half < r) then 1 else tie in
  let up := if bool_decide (drop = 0) then 0 else above in
  let l1 := digits p - len in
  let lift := if bool_decide (len < digits p) then l1 else 0 in
  let kept := Z.shiftl (q + up) lift in
  let sign := if neg then place p else 0 in
  let bits := sign + (Z.of_nat (bias p) + len) * unit_exp p + kept - 2 * unit_exp p in
  if bool_decide (m = 0) then 0 else bits.

(** A choice between two words is the word chosen. *)
Lemma if_lit (b : bool) (z1 z2 : Z) :
  (if b then (#z1)%E else (#z2)%E) = (#(LitInt (if b then z1 else z2)))%E.
Proof. by destruct b. Qed.

(** ** What the conversions give *)

Lemma bias_Z p : Z.of_nat (bias p) = 2 ^ (Z.of_nat (exponent_bits p) - 1) - 1.
Proof.
  rewrite /bias Nat2Z.inj_sub.
  - rewrite pow2_Z. by destruct p.
  - apply Nat2Z.inj_le. rewrite pow2_Z. destruct p; simpl; lia.
Qed.

Lemma point_Z p : Z.of_nat (bias p + fraction_bits p) = point p.
Proof. rewrite Nat2Z.inj_add bias_Z. by destruct p. Qed.

(** A float to an integer: the word of the program is [saturated]. *)
Lemma to_integer_z_saturated s w p (b : nat) :
  Z.of_nat b < 2 * place p →
  to_integer_z s w p (Z.of_nat b) = saturated s w p b.
Proof.
  intros Hb. pose proof (unit_exp_pos p). pose proof (top_pos p).
  pose proof (place_fields p) as Hp. assert (0 < place p) by nia.
  pose proof (fields_split p (Z.of_nat b) ltac:(lia)) as (Hm & He & Hf).
  destruct (class_of_Z p b) as (Hnan & Hinf & _).
  pose proof (sign_bit_Z p b) as Hs.
  assert (sign_bit p b = 0%nat ↔ Z.of_nat b < place p) as Hsign.
  { split.
    - intros E. rewrite E in Hs. simpl in Hs. symmetry in Hs.
      apply Z.div_small_iff in Hs; lia.
    - intros Hlt. apply Nat2Z.inj. rewrite Hs Z.div_small; lia. }
  rewrite /to_integer_z /saturated.
  set (m := Z.of_nat b `mod` place p) in *.
  case_bool_decide as Hn.
  { by rewrite (proj2 Hnan Hn). }
  case_bool_decide as Hi.
  { rewrite (proj2 Hinf Hi).
    destruct (sign_bit p b) eqn:Es.
    - rewrite bool_decide_true; [done|]. by apply Hsign.
    - rewrite bool_decide_false; [done|]. intros Hlt. apply Hsign in Hlt. lia. }
  assert (class_of p b ≠ Nan) as Cn by (intros C; apply Hn, Hnan, C).
  assert (class_of p b ≠ Infinite) as Ci by (intros C; apply Hi, Hinf, C).
  (* The word [t] is [truncated]. *)
  assert (Z.shiftr m (Z.of_nat (fraction_bits p)) = Z.of_nat (exponent_field p b)) as HE.
  { rewrite Z.shiftr_div_pow2; [|lia]. by rewrite exponent_field_Z. }
  set (t := Z.shiftl _ _).
  assert (t = Z.of_nat (truncated p b)) as Ht.
  { rewrite /t /truncated HE. rewrite Nat2Z.inj_mul Nat2Z.inj_div !pow2_Z.
    rewrite !Nat2Z.inj_sub_max point_Z.
    assert (Z.of_nat (significand p b) =
              if bool_decide (Z.of_nat (exponent_field p b) = 0)
              then Z.of_nat b `mod` unit_exp p
              else Z.of_nat b `mod` unit_exp p + unit_exp p) as ->.
    { rewrite /significand. destruct (exponent_field p b) eqn:E.
      - rewrite bool_decide_true; [|done]. by rewrite fraction_field_Z.
      - rewrite bool_decide_false; [|lia].
        by rewrite Nat2Z.inj_add fraction_field_Z pow2_fraction_Z. }
    assert (Z.of_nat (scale p b) =
              if bool_decide (Z.of_nat (exponent_field p b) = 0)
              then 1 else Z.of_nat (exponent_field p b)) as ->.
    { rewrite /scale. destruct (exponent_field p b) eqn:E.
      - by rewrite bool_decide_true.
      - by rewrite bool_decide_false; [|lia]. }
    set (sig := if bool_decide _ then _ else _).
    set (sc := if bool_decide _ then 1 else _).
    assert (0 ≤ sig).
    { rewrite /sig. case_bool_decide; pose proof (Z.mod_pos_bound (Z.of_nat b) (unit_exp p)); lia. }
    rewrite Z.shiftl_mul_pow2; [|case_bool_decide; lia].
    rewrite Z.shiftr_div_pow2; [|case_bool_decide; lia].
    f_equal; f_equal; [|f_equal]; [|case_bool_decide; lia..].
    f_equal. f_equal. case_bool_decide; lia. }
  rewrite Ht. pose proof (range_bounds s w).
  assert (bool_decide (Z.of_nat b < place p) = bool_decide (sign_bit p b = 0%nat)) as ->.
  { apply bool_decide_ext. by rewrite Hsign. }
  destruct (class_of p b); try done;
    destruct (sign_bit p b); repeat case_bool_decide; lia.
Qed.

Lemma to_integer_z_range s w p (b : nat) :
  Z.of_nat b < 2 * place p → in_range s w (to_integer_z s w p (Z.of_nat b)).
Proof.
  intros Hb. pose proof (range_bounds s w) as [[? ?] _]. rewrite /in_range /to_integer_z.
  repeat case_bool_decide; lia.
Qed.

(** The count of digits of a word below [2 ^ n] is [n] less its leading
    zeros: the word is below [2] to that power. *)
Lemma ctlz_lt (n : nat) (z : Z) :
  0 ≤ z < 2 ^ Z.of_nat n → z < 2 ^ (Z.of_nat n - ctlz_z n z).
Proof.
  revert z. induction n as [|n IH]; intros z Hz.
  - simpl in *. lia.
  - pose proof (Z.pow_pos_nonneg 2 (Z.of_nat n)) as Hp.
    rewrite Nat2Z.inj_succ Z.pow_succ_r in Hz; [|lia].
    cbn [ctlz_z]. destruct (Z.testbit z (Z.of_nat n)) eqn:Eb.
    + rewrite Z.sub_0_r Nat2Z.inj_succ Z.pow_succ_r; lia.
    + assert (z < 2 ^ Z.of_nat n) as Hlt.
      { pose proof (Z.testbit_spec' z (Z.of_nat n) ltac:(lia)) as Hs.
        rewrite Eb in Hs. simpl in Hs.
        assert (0 ≤ z `div` 2 ^ Z.of_nat n < 2).
        { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
        assert (z `div` 2 ^ Z.of_nat n = 0) as Hd.
        { rewrite Z.mod_small in Hs; lia. }
        apply Z.div_small_iff in Hd; lia. }
      pose proof (IH z ltac:(lia)). rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat n) - (1 + ctlz_z n z)) with (Z.of_nat n - ctlz_z n z)
        by lia. done.
Qed.

(** An integer to a float: the word of the program is [rounded], and it is
    below [2] to the width. *)
Lemma from_integer_z_rounded p (n : Z) :
  - 2 ^ 63 ≤ n < 2 ^ 64 →
  from_integer_z p n = Z.of_nat (rounded p n) ∧
  0 ≤ from_integer_z p n < pow2_bits (width_of p).
Proof.
  intros Hn. pose proof (unit_exp_pos p). pose proof (top_pos p).
  pose proof (place_fields p) as Hp. pose proof (place_twice p) as Hw.
  rewrite /from_integer_z /rounded.
  set (mn := Z.to_nat (Z.abs n)).
  assert (Z.of_nat mn = Z.abs n) as Hmn by (rewrite /mn; lia).
  set (m := if bool_decide (n < 0) then 0 - n else n).
  assert (m = Z.of_nat mn) as Hm by (rewrite /m Hmn; case_bool_decide; lia).
  assert (0 ≤ m < 2 ^ 64) as Hmr by lia.
  pose proof (ctlz_bound (Z.to_nat 64) m) as Hcb. rewrite Z2Nat.id in Hcb; [|lia].
  assert (Z.of_nat (leading_zeros 64 mn) = ctlz_z (Z.to_nat 64) m) as Hlz.
  { rewrite Hm. apply leading_zeros_ctlz. rewrite Z2Nat.id; lia. }
  set (len := 64 - ctlz_z (Z.to_nat 64) m).
  assert (Z.of_nat (64 - leading_zeros 64 mn) = len) as Hlen.
  { rewrite Nat2Z.inj_sub.
    - rewrite Hlz. done.
    - apply Nat2Z.inj_le. rewrite Hlz. change (Z.of_nat 64) with 64. lia. }
  assert (0 ≤ len ≤ 64) as Hlenr by (rewrite /len; lia).
  assert (Z.of_nat (fraction_bits p + 1) = digits p) as Hdig.
  { rewrite /digits. lia. }
  set (drop := if bool_decide (digits p < len) then len - digits p else 0).
  assert (Z.of_nat (64 - leading_zeros 64 mn - (fraction_bits p + 1)) = drop) as Hdrop.
  { rewrite Nat2Z.inj_sub_max Hlen Hdig /drop. case_bool_decide; lia. }
  assert (0 ≤ drop) by (rewrite /drop; case_bool_decide; lia).
  set (q := Z.shiftr m drop).
  assert (q = Z.of_nat (mn / pow2 (64 - leading_zeros 64 mn - (fraction_bits p + 1)))) as Hq.
  { rewrite Nat2Z.inj_div pow2_Z Hdrop -Hm /q Z.shiftr_div_pow2; lia. }
  set (r := m - Z.shiftl q drop).
  assert (r = Z.of_nat (mn `mod` pow2 (64 - leading_zeros 64 mn - (fraction_bits p + 1))))
    as Hr.
  { rewrite Nat2Z.inj_mod pow2_Z Hdrop -Hm /r Z.shiftl_mul_pow2; [|lia].
    rewrite /q Z.shiftr_div_pow2; [|lia].
    pose proof (Z.div_mod m (2 ^ drop)). pose proof (Z.pow_pos_nonneg 2 drop). lia. }
  assert (0 ≤ q) by (rewrite /q Z.shiftr_div_pow2; [apply Z.div_pos|]; lia).
  set (up := if bool_decide (drop = 0) then 0 else
               if bool_decide (Z.shiftl 1 (if bool_decide (drop - 1 < 0) then 0 else drop - 1) < r)
               then 1 else
               if bool_decide (r = Z.shiftl 1 (if bool_decide (drop - 1 < 0) then 0 else drop - 1))
               then q `mod` 2 else 0).
  set (dropn := (64 - leading_zeros 64 mn - (fraction_bits p + 1))%nat) in *.
  set (qn := (mn / pow2 dropn)%nat) in *.
  set (rn := (mn `mod` pow2 dropn)%nat) in *.
  assert (up = Z.of_nat (round_up qn rn dropn)) as Hup.
  { rewrite /up /round_up. destruct dropn as [|d] eqn:Ed.
    - rewrite bool_decide_true; [done|]. rewrite -Hdrop. done.
    - rewrite bool_decide_false; [|rewrite -Hdrop; lia].
      assert (drop - 1 = Z.of_nat d) as Hd by (rewrite -Hdrop; lia).
      rewrite (bool_decide_false (drop - 1 < 0)); [|lia]. rewrite Hd Z.shiftl_1_l.
      assert (Z.of_nat (pow2 d) = 2 ^ Z.of_nat d) as Hpd by apply pow2_Z.
      destruct (rn - pow2 d)%nat eqn:E1.
      + rewrite bool_decide_false; [|lia].
        destruct (pow2 d - rn)%nat eqn:E2.
        * rewrite bool_decide_true; [|lia]. rewrite Hq Nat2Z.inj_mod. done.
        * rewrite bool_decide_false; [done|lia].
      + rewrite bool_decide_true; [done|lia]. }
  assert (0 ≤ up ≤ 1) as Hupr.
  { rewrite /up. pose proof (Z.mod_pos_bound q 2). repeat case_bool_decide; lia. }
  set (lift := if bool_decide (len < digits p) then digits p - len else 0).
  assert (Z.of_nat (fraction_bits p + 1 - (64 - leading_zeros 64 mn)) = lift) as Hlift.
  { rewrite Nat2Z.inj_sub_max Hlen Hdig /lift. case_bool_decide; lia. }
  assert (0 ≤ lift) by (rewrite /lift; case_bool_decide; lia).
  set (kept := Z.shiftl (q + up) lift).
  assert (kept = Z.of_nat ((qn + round_up qn rn dropn) *
                           pow2 (fraction_bits p + 1 - (64 - leading_zeros 64 mn)))) as Hkept.
  { rewrite Nat2Z.inj_mul Nat2Z.inj_add pow2_Z Hlift -Hq -Hup /kept.
    by rewrite Z.shiftl_mul_pow2. }
  (* The digits kept are at most [2 ^ digits], since a word that is not
     zero is below [2 ^ len]. *)
  assert (m ≠ 0 → 0 ≤ kept ≤ 2 ^ digits p) as Hkr.
  { intros Hz.
    assert (m < 2 ^ len) as Hlt.
    { pose proof (ctlz_lt (Z.to_nat 64) m) as X. rewrite Z2Nat.id in X; [|lia].
      apply X. lia. }
    assert (0 < digits p) by (rewrite /digits; lia).
    rewrite /kept Z.shiftl_mul_pow2; [|lia].
    pose proof (Z.pow_pos_nonneg 2 lift ltac:(lia)).
    split; [nia|].
    destruct (decide (digits p < len)) as [Hc|Hc].
    - assert (drop = len - digits p) as Ed by (rewrite /drop bool_decide_true //).
      assert (lift = 0) as El by (rewrite /lift bool_decide_false; [done|lia]).
      rewrite El Z.pow_0_r Z.mul_1_r.
      assert (q < 2 ^ digits p).
      { rewrite /q Z.shiftr_div_pow2; [|lia].
        apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia|].
        rewrite -Z.pow_add_r; [|lia|lia]. rewrite Ed.
        replace (len - digits p + digits p) with len by lia. done. }
      lia.
    - assert (drop = 0) as Ed by (rewrite /drop bool_decide_false //).
      assert (up = 0) as Eu by (rewrite /up bool_decide_true //).
      assert (q = m) as Eq by (rewrite /q Ed Z.shiftr_0_r //).
      assert (lift = digits p - len) as El by (rewrite /lift; case_bool_decide; lia).
      rewrite Eu Eq Z.add_0_r El.
      assert (2 ^ digits p = 2 ^ len * 2 ^ (digits p - len)) as ->.
      { rewrite -Z.pow_add_r; [f_equal; lia|lia|lia]. }
      apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia|lia]. }
  assert (2 ^ digits p = 2 * unit_exp p) as Hdu.
  { rewrite /digits /unit_exp Z.pow_add_r; lia. }
  assert (Z.of_nat (bias p) + 64 < top p + 1) as Hbias.
  { rewrite bias_Z /top. destruct p; simpl; lia. }
  assert (2 ≤ Z.of_nat (bias p)) by (rewrite bias_Z; destruct p; simpl; lia).
  assert (0 < place p) by nia.
  case_bool_decide as Hz.
  { rewrite Hm in Hz. destruct mn; [|lia]. split; [done|lia]. }
  pose proof (Hkr Hz) as Hk.
  assert (mn ≠ 0%nat) as Hnz by lia.
  lazymatch goal with
  | |- context [match mn with O => O | S _ => ?X end] =>
      replace (match mn with O => O | S _ => X end) with X
        by (clear -Hnz; destruct mn; [done|reflexivity])
  end.
  split.
  - rewrite Nat2Z.inj_add Nat2Z.inj_sub.
    + rewrite Nat2Z.inj_add -Hkept !Nat2Z.inj_mul Nat2Z.inj_add pow2_Z Hlen.
      assert (Z.of_nat (if bool_decide (n < 0) then sign_place p else 0%nat) =
                if bool_decide (n < 0) then place p else 0) as ->.
      { case_bool_decide; [apply sign_place_Z|done]. }
      change (2 ^ Z.of_nat (fraction_bits p)) with (unit_exp p). lia.
    + apply Nat2Z.inj_le. rewrite Nat2Z.inj_add -Hkept !Nat2Z.inj_mul Nat2Z.inj_add pow2_Z.
      rewrite Hlen. change (2 ^ Z.of_nat (fraction_bits p)) with (unit_exp p). nia.
  - case_bool_decide; nia.
Qed.

Section floats.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (tid : thread_id) (E : coPset) (Φ : val → vProp).

  (** *** The bits *)

  Lemma to_bits_spec {p} (x : float p) tid E Φ :
    (∀ r : integer Unsigned (width_of p), ⌜nat_of r = bits_of x⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (to_bits #(int_of x)) Φ.
  Proof.
    iIntros "H". rewrite /to_bits. iApply (vlwp_value _ _ _ (LitV _)).
    by iApply ("H" $! x).
  Qed.

  Lemma from_bits_spec {p} (b : integer Unsigned (width_of p)) tid E Φ :
    (∀ r : float p, ⌜bits_of r = nat_of b⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (from_bits #(int_of b)) Φ.
  Proof.
    iIntros "H". rewrite /from_bits. iApply (vlwp_value _ _ _ (LitV _)).
    by iApply ("H" $! b).
  Qed.

  (** *** The sign *)

  (** A word below [2 ^ bits] that a program gives is a float. *)
  Local Lemma float_of_word {p} (z : Z) :
    0 ≤ z < pow2_bits (width_of p) → in_range Unsigned (width_of p) z.
  Proof. done. Qed.

  Lemma negate_spec {p} (x : float p) tid E Φ :
    ▷ (∀ r : float p,
        ⌜bits_of r =
          ((bits_of x + sign_place p) `mod` pow2 (Z.to_nat (bits (width_of p))))%nat⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (negate p #(int_of x)) Φ.
  Proof.
    iIntros "H". rewrite /negate. vlwp_op. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)).
    pose proof (place_twice p). pose proof (bits_of_bound x).
    assert (0 ≤ (int_of x + place p) `mod` pow2_bits (width_of p) <
              pow2_bits (width_of p)) as Hr.
    { apply Z.mod_pos_bound. lia. }
    iApply ("H" $! (integer_of _ (float_of_word _ Hr))). iPureIntro.
    apply Nat2Z.inj. rewrite bits_of_Z /= Nat2Z.inj_mod Nat2Z.inj_add pow2_Z.
    rewrite bits_of_Z sign_place_Z bits_of_width -pow2_bits_unfold. done.
  Qed.

  Lemma abs_spec {p} (x : float p) tid E Φ :
    ▷ (∀ r : float p, ⌜bits_of r = unsigned_bits p (bits_of x)⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (abs p #(int_of x)) Φ.
  Proof.
    iIntros "H". rewrite /abs. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    pose proof (place_twice p). pose proof (bits_of_bound x).
    pose proof (place_fields p). pose proof (unit_exp_pos p). pose proof (top_pos p).
    assert (0 ≤ int_of x `mod` place p < pow2_bits (width_of p)) as Hr.
    { pose proof (Z.mod_pos_bound (int_of x) (place p) ltac:(nia)). lia. }
    iApply ("H" $! (integer_of _ (float_of_word _ Hr))). iPureIntro.
    apply Nat2Z.inj. by rewrite bits_of_Z unsigned_bits_Z bits_of_Z.
  Qed.

  Lemma copysign_spec {p} (x y : float p) tid E Φ :
    ▷ (∀ r : float p,
        ⌜bits_of r =
          (unsigned_bits p (bits_of x) + sign_bit p (bits_of y) * sign_place p)%nat⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (copysign p #(int_of x) #(int_of y)) Φ.
  Proof.
    iIntros "H". rewrite /copysign. vlwp_op. vlwp_op. vlwp_op. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)).
    pose proof (place_twice p). pose proof (bits_of_bound x). pose proof (bits_of_bound y).
    pose proof (place_fields p). pose proof (unit_exp_pos p). pose proof (top_pos p).
    assert (0 < place p) by nia.
    pose proof (Z.mod_pos_bound (int_of x) (place p) ltac:(lia)).
    pose proof (Z.mod_pos_bound (int_of y) (place p) ltac:(lia)).
    pose proof (Z.div_mod (int_of y) (place p) ltac:(lia)).
    assert (0 ≤ int_of y `div` place p < 2).
    { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
    assert (0 ≤ int_of x `mod` place p + (int_of y - int_of y `mod` place p) <
              pow2_bits (width_of p)) as Hr by nia.
    iApply ("H" $! (integer_of _ (float_of_word _ Hr))). iPureIntro.
    apply Nat2Z.inj. rewrite bits_of_Z /= Nat2Z.inj_add Nat2Z.inj_mul.
    rewrite unsigned_bits_Z sign_bit_Z sign_place_Z !bits_of_Z. nia.
  Qed.

  Lemma is_negative_spec {p} (x : float p) tid E Φ :
    ▷ (∀ d : bool, ⌜d ↔ sign_bit p (bits_of x) = 1%nat⌝ -∗ Φ #d) ⊢
    vlwp tid E (is_negative p #(int_of x)) Φ.
  Proof.
    iIntros "H". rewrite /is_negative. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply "H". iPureIntro. rewrite bool_decide_spec.
    pose proof (place_twice p). pose proof (bits_of_bound x).
    pose proof (place_fields p). pose proof (unit_exp_pos p). pose proof (top_pos p).
    pose proof (sign_bit_Z p (bits_of x)) as Hs. rewrite bits_of_Z in Hs.
    split.
    - intros Hle. apply Nat2Z.inj. rewrite Hs. symmetry.
      apply (Z.div_unique _ _ _ (int_of x - place p)); [left|]; lia.
    - intros Hb. rewrite Hb in Hs. simpl in Hs.
      destruct (decide (place p ≤ int_of x)); [done|].
      rewrite Z.div_small in Hs; lia.
  Qed.

  (** *** The classes *)

  Lemma is_nan_spec {p} (x : float p) tid E Φ :
    ▷ (∀ d : bool, ⌜d ↔ class_of p (bits_of x) = Nan⌝ -∗ Φ #d) ⊢
    vlwp tid E (is_nan p #(int_of x)) Φ.
  Proof.
    iIntros "H". rewrite /is_nan. vlwp_op. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
    rewrite bool_decide_spec. destruct (class_of_Z p (bits_of x)) as (? & _).
    by rewrite bits_of_Z in H.
  Qed.

  Lemma is_infinite_spec {p} (x : float p) tid E Φ :
    ▷ (∀ d : bool, ⌜d ↔ class_of p (bits_of x) = Infinite⌝ -∗ Φ #d) ⊢
    vlwp tid E (is_infinite p #(int_of x)) Φ.
  Proof.
    iIntros "H". rewrite /is_infinite. vlwp_op. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
    rewrite bool_decide_spec. destruct (class_of_Z p (bits_of x)) as (_ & ? & _).
    by rewrite bits_of_Z in H.
  Qed.

  Lemma is_zero_spec {p} (x : float p) tid E Φ :
    ▷ (∀ d : bool, ⌜d ↔ class_of p (bits_of x) = Zero⌝ -∗ Φ #d) ⊢
    vlwp tid E (is_zero p #(int_of x)) Φ.
  Proof.
    iIntros "H". rewrite /is_zero. vlwp_op. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
    rewrite bool_decide_spec. destruct (class_of_Z p (bits_of x)) as (_ & _ & ? & _).
    by rewrite bits_of_Z in H.
  Qed.

  Lemma is_subnormal_spec {p} (x : float p) tid E Φ :
    ▷ (∀ d : bool, ⌜d ↔ class_of p (bits_of x) = Subnormal⌝ -∗ Φ #d) ⊢
    vlwp tid E (is_subnormal p #(int_of x)) Φ.
  Proof.
    iIntros "H". rewrite /is_subnormal. vlwp_op. vlwp_let. vlwp_op.
    destruct (class_of_Z p (bits_of x)) as (_ & _ & _ & Hs). rewrite bits_of_Z in Hs.
    pose proof (Z.mod_pos_bound (int_of x) (place p)) as Hb.
    pose proof (place_fields p). pose proof (unit_exp_pos p). pose proof (top_pos p).
    assert (0 ≤ int_of x `mod` place p) by (apply Hb; nia).
    case_bool_decide as Hz; vlwp_if.
    - iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
      rewrite Hs. split; [intros []|lia].
    - vlwp_op. iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
      rewrite bool_decide_spec Hs. lia.
  Qed.

  (** *** The order *)

  (** The word [key] gives, as [order_key] reads it. *)
  Local Lemma key_spec {p} (x : float p) tid E Φ :
    Φ #(Z.of_nat (order_key p (bits_of x))) ⊢ vlwp tid E (key p #(int_of x)) Φ.
  Proof.
    iIntros "H". rewrite /key. pose proof (place_twice p). pose proof (bits_of_bound x).
    pose proof (bits_of_Z x) as Hx. rewrite order_key_Z; [|lia]. rewrite Hx.
    vlwp_op. case_bool_decide; vlwp_if; vlwp_op; by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  Local Lemma is_nan_word {p} (x : float p) :
    bool_decide (top p * unit_exp p < int_of x `mod` place p) =
      bool_decide (class_of p (bits_of x) = Nan).
  Proof.
    apply bool_decide_ext. destruct (class_of_Z p (bits_of x)) as (H & _).
    rewrite bits_of_Z in H. by rewrite H.
  Qed.

  (** A comparison is false where either float is a NaN, and is [cmp] of
      the keys where neither is. *)
  Local Lemma ordered_spec {p} (x y : float p) (op : bin_op)
      (holds : Z → Z → Prop) `{!∀ a b, Decision (holds a b)} tid E Φ :
    (∀ (a b : Z) Ψ, Ψ #(bool_decide (holds a b)) ⊢ vlwp tid E (BinOp op #a #b) Ψ) →
    ▷ (∀ d : bool,
        ⌜d ↔ Ordered x y ∧
              holds (Z.of_nat (order_key p (bits_of x)))
                    (Z.of_nat (order_key p (bits_of y)))⌝ -∗ Φ #d) ⊢
    vlwp tid E (ordered p op #(int_of x) #(int_of y)) Φ.
  Proof.
    iIntros (Hcmp) "H". rewrite /ordered.
    rewrite /is_nan. vlwp_op. vlwp_op. rewrite is_nan_word.
    case_bool_decide as Hx; vlwp_if.
    { iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
      split; [done|]. by intros [[? ?] ?]. }
    vlwp_op. vlwp_op. rewrite is_nan_word.
    case_bool_decide as Hy; vlwp_if.
    { iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
      split; [done|]. by intros [[? ?] ?]. }
    vlwp_bind (key p _). iApply key_spec.
    vlwp_bind (key p _). iApply key_spec. iApply Hcmp. iApply "H". iPureIntro.
    rewrite bool_decide_spec /Ordered. naive_solver.
  Qed.

  Lemma less_spec {p} (x y : float p) tid E Φ :
    ▷ (∀ d : bool, ⌜d ↔ Before x y⌝ -∗ Φ #d) ⊢
    vlwp tid E (less p #(int_of x) #(int_of y)) Φ.
  Proof.
    iIntros "H". iApply (ordered_spec x y LtOp (λ a b, a < b)).
    { iIntros (a b Ψ) "H". vlwp_op. by iApply (vlwp_value _ _ _ (LitV _)). }
    iNext. iIntros (d Hd). iApply "H". iPureIntro. rewrite Hd /Before.
    split; intros [? ?]; split; done || lia.
  Qed.

  Lemma less_equal_spec {p} (x y : float p) tid E Φ :
    ▷ (∀ d : bool, ⌜d ↔ NotAfter x y⌝ -∗ Φ #d) ⊢
    vlwp tid E (less_equal p #(int_of x) #(int_of y)) Φ.
  Proof.
    iIntros "H". iApply (ordered_spec x y LeOp (λ a b, a ≤ b)).
    { iIntros (a b Ψ) "H". vlwp_op. by iApply (vlwp_value _ _ _ (LitV _)). }
    iNext. iIntros (d Hd). iApply "H". iPureIntro. rewrite Hd /NotAfter.
    split; intros [? ?]; split; done || lia.
  Qed.

  Lemma equal_spec {p} (x y : float p) tid E Φ :
    ▷ (∀ d : bool, ⌜d ↔ Same x y⌝ -∗ Φ #d) ⊢
    vlwp tid E (equal p #(int_of x) #(int_of y)) Φ.
  Proof.
    iIntros "H". iApply (ordered_spec x y EqOp (λ a b, a = b)).
    { iIntros (a b Ψ) "H". vlwp_op. by iApply (vlwp_value _ _ _ (LitV _)). }
    iNext. iIntros (d Hd). iApply "H". iPureIntro. rewrite Hd /Same.
    split; intros [? ?]; split; done || lia.
  Qed.
  (** *** The conversions *)

  (** The word a [let:] is about to bind, named, so that it stands as a
      name in what follows and the program does not grow. *)
  Local Tactic Notation "name" ident(x) :=
    lazymatch goal with
    | |- context [vlwp _ _ (App (Rec _ _ _) [?arg]) _] =>
        lazymatch arg with
        | context [LitInt ?v] => set (x := v)
        | context [lit_of_bool ?v] => set (x := v)
        end
    end.

  (** One [let:] of an operator, of a choice, and of a test then a choice. *)
  Local Tactic Notation "op" ident(x) := vlwp_op; name x; vlwp_let.
  Local Tactic Notation "choice" ident(x) := vlwp_if; rewrite if_lit; name x; vlwp_let.
  Local Tactic Notation "test_choice" ident(x) := vlwp_op; choice x.

  Local Lemma to_integer_steps s w p (z : Z) tid E Φ :
    ▷ Φ #(to_integer_z s w p z) ⊢ vlwp tid E (to_integer s w p #z) Φ.
  Proof.
    iIntros "H". rewrite /to_integer.
    op m. vlwp_op; [lia|]. name e. vlwp_let. op f. op zero. op g.
    choice sig. choice sc. op d. test_choice dn. op u. test_choice un.
    vlwp_op; [rewrite /dn; case_bool_decide; lia|].
    vlwp_op; [rewrite /un; case_bool_decide; lia|]. name t. vlwp_let.
    op nt. op positive. choice v. test_choice high. test_choice clamped.
    choice infinite. test_choice finite.
    vlwp_op. vlwp_if. rewrite if_lit.
    iApply (vlwp_value _ _ _ (LitV _)). iExact "H".
  Qed.

  Local Lemma from_integer_steps p (n : Z) tid E Φ :
    ▷ Φ #(from_integer_z p n) ⊢ vlwp tid E (from_integer p #n) Φ.
  Proof.
    iIntros "H". rewrite /from_integer.
    op neg. op na. choice m. vlwp_op. op len. op d1. test_choice drop.
    vlwp_op; [rewrite /drop; case_bool_decide; rewrite /d1; lia|]. name q. vlwp_let.
    vlwp_op; [rewrite /drop; case_bool_decide; rewrite /d1; lia|].
    op r. op dm. test_choice dmc.
    vlwp_op; [rewrite /dmc; case_bool_decide; lia|]. name half. vlwp_let.
    op odd. test_choice tie. test_choice above. test_choice up. op l1.
    test_choice lift. vlwp_op.
    vlwp_op; [rewrite /lift; case_bool_decide; rewrite /l1; lia|]. name kept. vlwp_let.
    choice sign. do 5 vlwp_op. name bits. vlwp_let.
    vlwp_op. vlwp_if. rewrite if_lit.
    iApply (vlwp_value _ _ _ (LitV _)). iExact "H".
  Qed.
  Lemma to_integer_spec {p} s w (x : float p) tid E Φ :
    ▷ (∀ r : integer s w, ⌜int_of r = saturated s w p (bits_of x)⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (to_integer s w p #(int_of x)) Φ.
  Proof.
    iIntros "H". pose proof (bits_of_bound x). pose proof (place_twice p).
    pose proof (bits_of_Z x). rewrite -(bits_of_Z x). iApply to_integer_steps. iNext.
    iApply ("H" $! (integer_of _ (to_integer_z_range s w p (bits_of x) ltac:(lia)))).
    iPureIntro. simpl. apply to_integer_z_saturated. lia.
  Qed.

  Lemma from_integer_spec {s w} p (n : integer s w) tid E Φ :
    ▷ (∀ x : float p, ⌜bits_of x = rounded p (int_of n)⌝ -∗ Φ #(int_of x)) ⊢
    vlwp tid E (from_integer p #(int_of n)) Φ.
  Proof.
    iIntros "H". iApply from_integer_steps. iNext.
    assert (- 2 ^ 63 ≤ int_of n < 2 ^ 64) as Hn.
    { pose proof (int_range n) as Hr. rewrite /in_range in Hr.
      destruct s; rewrite /range_low /range_high /int_low ?int_high_unfold
        ?pow2_bits_unfold in Hr; destruct w; simpl in Hr; lia. }
    destruct (from_integer_z_rounded p (int_of n) Hn) as [Heq Hr].
    iApply ("H" $! (integer_of _ (float_of_word _ Hr))). iPureIntro.
    apply Nat2Z.inj. by rewrite bits_of_Z /= Heq.
  Qed.
End floats.

(** [bits_inj]: two floats of the same bits are one float. *)
Lemma bits_inj p (a b : float p) : bits_of a = bits_of b → a = b.
Proof. apply nat_inj. Qed.
