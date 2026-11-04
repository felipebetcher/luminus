(** The value of a float and its rounding, as [floats.lus] writes them, held
    against Flocq.

    [floats.lus] reads a finite float as the rational of its numerator
    [value_top] over its denominator [value_bottom], and rounds a fraction
    [n / d] to the bits of a float by [round_fraction]: the floor of the
    scaled significand and a choice of the last digit. The outcome of each
    operation of arithmetic is that rounding of the exact result, or an
    infinity, a zero or a NaN by the rules of IEEE-754.

    Here those functions are written again over [Z], a [Nat] of the library
    read as a number at or above zero and its truncated [sub] as [Z.max 0],
    each line against its line, for a format of [mw] bits of fraction and
    [ew] bits of exponent, as Flocq's [Bits] takes it. Each is shown to be
    what Flocq says: [value] is [B2R] of the float the bits decode to. *)

From Stdlib Require Import ZArith Reals Lia Psatz.
From Flocq Require Import Core.Core IEEE754.Binary IEEE754.Bits.

Open Scope Z_scope.

Section Format.

Variable mw ew : Z.
Hypothesis Hmw : 0 < mw.
Hypothesis Hew : 0 < ew.
Let prec := mw + 1.
Let emax := 2 ^ (ew - 1).
Hypothesis Hmax : prec < emax.

Let Hprec : 0 < prec.
Proof. unfold prec. lia. Qed.

Let Hprec_emax : prec < emax.
Proof. exact Hmax. Qed.

Notation float := (binary_float prec emax).
Notation of_bits := (binary_float_of_bits mw ew Hmw Hew Hmax).
Notation B2R := (B2R prec emax).

(** * The fields, as [floats.lus] writes them *)

Definition fraction_bits := mw.
Definition exponent_bits := ew.
Definition sign_place := 2 ^ (ew + mw).
Definition sign_bit (b : Z) := b / sign_place.
Definition unsigned_bits (b : Z) := b mod sign_place.
Definition exponent_field (b : Z) := unsigned_bits b / 2 ^ mw.
Definition fraction_field (b : Z) := b mod 2 ^ mw.
Definition exponent_top := 2 ^ ew - 1.
Definition bias := 2 ^ (ew - 1) - 1.

Definition significand (b : Z) :=
  if Z.eqb (exponent_field b) 0 then fraction_field b else fraction_field b + 2 ^ mw.

Definition scale (b : Z) := if Z.eqb (exponent_field b) 0 then 1 else exponent_field b.

(** [Finite]: an exponent below all ones. *)
Definition Finite (b : Z) := exponent_field b < exponent_top.

(** ** The value *)

Definition point := bias + fraction_bits.

Definition value_top (b : Z) :=
  let digits := significand b * 2 ^ (Z.max 0 (scale b - point)) in
  if Z.eqb (sign_bit b) 0 then digits else - digits.

Definition value_bottom (b : Z) := 2 ^ (Z.max 0 (point - scale b)).

(** * The value is Flocq's [B2R] *)

Let Hmw2 : 0 < 2 ^ mw.
Proof. apply Z.pow_pos_nonneg; lia. Qed.

Let Hew2 : 0 < 2 ^ ew.
Proof. apply Z.pow_pos_nonneg; lia. Qed.

(** The exponent field is the [ew] bits above the fraction, as [split_bits]
    reads it. *)
Lemma exponent_field_split b :
  0 <= b -> exponent_field b = b / 2 ^ mw mod 2 ^ ew.
Proof.
  intros Hb. unfold exponent_field, unsigned_bits, sign_place.
  replace (2 ^ (ew + mw)) with (2 ^ mw * 2 ^ ew) by (rewrite Z.pow_add_r by lia; lia).
  rewrite Z.rem_mul_r by lia.
  set (X := b / 2 ^ mw mod 2 ^ ew).
  replace (b mod 2 ^ mw + 2 ^ mw * X) with (X * 2 ^ mw + b mod 2 ^ mw) by lia.
  rewrite Z.div_add_l by lia.
  rewrite (Z.div_small (b mod 2 ^ mw)) by (apply Z.mod_pos_bound; lia). lia.
Qed.

(** The sign bit is the top bit, as [split_bits] reads it. *)
Lemma sign_bit_split b :
  0 <= b < 2 ^ (mw + ew + 1) ->
  Z.leb (2 ^ mw * 2 ^ ew) b = negb (Z.eqb (sign_bit b) 0).
Proof.
  intros Hb. unfold sign_bit, sign_place.
  rewrite Z.pow_add_r in * by lia.
  rewrite Z.pow_add_r in Hb by lia.
  replace (2 ^ ew * 2 ^ mw) with (2 ^ mw * 2 ^ ew) by lia.
  destruct (Z.leb_spec (2 ^ mw * 2 ^ ew) b).
  - assert (1 <= b / (2 ^ mw * 2 ^ ew)).
    { apply Z.div_le_lower_bound; nia. }
    symmetry. apply Bool.negb_true_iff, Z.eqb_neq. lia.
  - rewrite Z.div_small by nia. reflexivity.
Qed.

Lemma emin_point : SpecFloat.emin (mw + 1) (2 ^ (ew - 1)) = 1 - point.
Proof.
  unfold SpecFloat.emin, point, bias, fraction_bits, prec, emax. lia.
Qed.

Lemma point_pos : 1 <= point.
Proof.
  unfold point, bias, fraction_bits.
  assert (2 ^ 0 <= 2 ^ (ew - 1)) by (apply Z.pow_le_mono_r; lia). simpl in *. lia.
Qed.

Lemma bpow_nonneg e : 0 <= e -> bpow radix2 e = IZR (2 ^ e).
Proof. intros. destruct e; [reflexivity|reflexivity|lia]. Qed.

Lemma bpow_split e :
  bpow radix2 e = (IZR (2 ^ Z.max 0 e) / IZR (2 ^ Z.max 0 (- e)))%R.
Proof.
  destruct (Z_le_gt_dec 0 e).
  - rewrite Z.max_r, Z.max_l by lia. rewrite bpow_nonneg by lia. simpl. unfold Rdiv.
    rewrite Rinv_1, Rmult_1_r. reflexivity.
  - rewrite Z.max_l, Z.max_r by lia. simpl. unfold Rdiv. rewrite Rmult_1_l.
    rewrite <- bpow_nonneg by lia. rewrite <- bpow_opp. f_equal. lia.
Qed.

(** The value of a finite float is [B2R] of the float its bits decode to. *)
Theorem value_B2R b :
  0 <= b < 2 ^ (mw + ew + 1) -> Finite b ->
  B2R (of_bits b) = (IZR (value_top b) / IZR (value_bottom b))%R.
Proof.
  intros Hb Hfin.
  unfold binary_float_of_bits. rewrite B2R_FF2B.
  unfold binary_float_of_bits_aux, split_bits.
  rewrite sign_bit_split by exact Hb.
  rewrite <- exponent_field_split by lia.
  fold (fraction_field b).
  unfold Finite, exponent_top in Hfin.
  pose proof (Z.mod_pos_bound b (2 ^ mw) Hmw2) as Hf. fold (fraction_field b) in Hf.
  assert (He : 0 <= exponent_field b).
  { unfold exponent_field, unsigned_bits.
    apply Z.div_pos; [apply Z.mod_pos_bound; unfold sign_place; apply Z.pow_pos_nonneg|]; lia. }
  pose proof point_pos as Hp.
  unfold value_top, value_bottom, significand, scale.
  destruct (Z.eqb_spec (exponent_field b) 0) as [E|E].
  - destruct (fraction_field b) as [|m|m] eqn:Hm; [| |lia].
    + simpl. destruct (Z.eqb (sign_bit b) 0); simpl; unfold Rdiv; ring.
    + unfold FF2R, F2R; simpl Fnum; simpl Fexp. rewrite emin_point, bpow_split.
      replace (Z.max 0 (1 - point)) with 0 by lia.
      replace (Z.max 0 (- (1 - point))) with (point - 1) by lia.
      replace (Z.max 0 (point - 1)) with (point - 1) by lia.
      destruct (Z.eqb (sign_bit b) 0); simpl; rewrite ?Pos.mul_1_r; field;
        apply not_0_IZR, Z.pow_nonzero; lia.
  - assert (Ztop : (exponent_field b =? 2 ^ ew - 1) = false) by (apply Z.eqb_neq; lia).
    rewrite Ztop.
    replace (fraction_field b + 2 ^ mw) with (Z.pos (Z.to_pos (fraction_field b + 2 ^ mw)))
      by (rewrite Z2Pos.id; lia).
    unfold FF2R, F2R; simpl Fnum; simpl Fexp.
    rewrite Z2Pos.id by lia.
    replace (exponent_field b + SpecFloat.emin (mw + 1) (2 ^ (ew - 1)) - 1)
      with (exponent_field b - point) by (rewrite emin_point; lia).
    rewrite bpow_split.
    replace (- (exponent_field b - point)) with (point - exponent_field b) by lia.
    destruct (Z.eqb (sign_bit b) 0); simpl; rewrite ?opp_IZR, ?mult_IZR; field;
      apply not_0_IZR, Z.pow_nonzero; lia.
Qed.

(** * The rounding, as [floats.lus] writes it *)

Inductive Mode := Nearest | Down | Up | TowardZero.

(** [length_below k n] for [n] below [2 ^ 2 ^ k], and [length_of]: past
    [2 ^ 2 ^ 16] the count goes [2 ^ 16] digits at a time. Its recursion on
    [n] is by a fuel of [n], which never runs out. *)
Fixpoint length_below (k : nat) (n : Z) : Z :=
  match k with
  | O => n
  | S k1 =>
      let high := n / 2 ^ (2 ^ Z.of_nat k1) in
      if Z.eqb high 0 then length_below k1 n else 2 ^ Z.of_nat k1 + length_below k1 high
  end.

Fixpoint length_fuel (k : nat) (fuel : nat) (n : Z) : Z :=
  match fuel with
  | O => length_below k n
  | S fuel =>
      if Z.eqb (n / 2 ^ (2 ^ Z.of_nat k)) 0 then length_below k n
      else 2 ^ Z.of_nat k + length_fuel k fuel (n / 2 ^ (2 ^ Z.of_nat k))
  end.

Definition length_of (n : Z) : Z := length_fuel 16 (Z.to_nat n) n.

(** [below a b] is 1 where [a] is below [b], and 0 where it is not. *)
Definition below (a b : Z) : Z := if Z.ltb a b then 1 else 0.

Definition floor_log2 (n d : Z) : Z :=
  let long := length_of n in
  let short := length_of d in
  long - (short + below (n * 2 ^ Z.max 0 (short - long)) (d * 2 ^ Z.max 0 (long - short))).

Definition round_increment (mode : Mode) (negative q r D : Z) : Z :=
  match mode with
  | Nearest =>
      if Z.ltb 0 (2 * r - D) then 1 else if Z.ltb 0 (D - 2 * r) then 0 else q mod 2
  | TowardZero => 0
  | Up => if Z.eqb negative 0 then below 0 r else 0
  | Down => if Z.eqb negative 0 then 0 else below 0 r
  end.

Definition overflow (mode : Mode) (negative : Z) : Z :=
  let infinity := exponent_top * 2 ^ mw in
  let largest := infinity - 1 in
  match mode with
  | Nearest => infinity
  | TowardZero => largest
  | Up => if Z.eqb negative 0 then infinity else largest
  | Down => if Z.eqb negative 0 then largest else infinity
  end.

Definition field_of (n d : Z) : Z := Z.max (floor_log2 n d + bias) 1.

Definition round_magnitude (mode : Mode) (negative n d : Z) : Z :=
  let field := field_of n d in
  let top := n * 2 ^ Z.max 0 (point - field) in
  let bottom := d * 2 ^ Z.max 0 (field - point) in
  let q := top / bottom in
  let r := top mod bottom in
  let kept := q + round_increment mode negative q r bottom in
  let bits := (field - 1) * 2 ^ mw + kept in
  if Z.eqb (below bits (exponent_top * 2 ^ mw)) 0 then overflow mode negative else bits.

Definition round_fraction (mode : Mode) (n d : Z) : Z :=
  match n with
  | Z0 => 0
  | Zpos a => round_magnitude mode 0 (Zpos a) d
  | Zneg a => sign_place + round_magnitude mode 1 (Zpos a) d
  end.

(** ** The count of digits *)

(** How many binary digits a number has. *)
Definition size (n : Z) : Z := if Z.ltb 0 n then Z.log2 n + 1 else 0.

Lemma size_div_pow2 n h :
  0 <= h -> 0 < n / 2 ^ h -> size n = size (n / 2 ^ h) + h.
Proof.
  intros Hh Hq.
  assert (0 < n).
  { destruct (Z_lt_le_dec 0 n) as [|Hn]; [lia|].
    assert (n / 2 ^ h <= 0); [|lia].
    apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|lia]. }
  unfold size. rewrite (proj2 (Z.ltb_lt 0 n)), (proj2 (Z.ltb_lt 0 (n / 2 ^ h))) by lia.
  rewrite <- Z.shiftr_div_pow2 by lia. rewrite Z.log2_shiftr by lia.
  assert (h <= Z.log2 n).
  { destruct (Z_le_gt_dec h (Z.log2 n)); [lia|].
    rewrite Z.div_small in Hq; [lia|]. split; [lia|].
    apply Z.lt_le_trans with (2 ^ Z.succ (Z.log2 n)); [apply Z.log2_spec; lia|].
    apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma length_below_size k n :
  0 <= n < 2 ^ (2 ^ Z.of_nat k) -> length_below k n = size n.
Proof.
  revert n. induction k as [|k IH]; intros n Hn.
  - simpl in *. assert (n = 0 \/ n = 1) as [-> | ->] by lia; reflexivity.
  - simpl. set (h := 2 ^ Z.of_nat k).
    assert (Hh : 0 <= h) by (apply Z.pow_nonneg; lia).
    assert (Hk : 2 ^ (2 ^ Z.of_nat (S k)) = 2 ^ h * 2 ^ h).
    { rewrite <- Z.pow_add_r by lia. f_equal. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. unfold h. lia. }
    rewrite Hk in Hn.
    assert (Hp : 0 < 2 ^ h) by (apply Z.pow_pos_nonneg; lia).
    destruct (Z.eqb_spec (n / 2 ^ h) 0) as [E|E].
    + apply IH. split; [lia|]. change (n < 2 ^ h).
      pose proof (Z.div_mod n (2 ^ h) ltac:(lia)) as D. rewrite E, Z.mul_0_r, Z.add_0_l in D.
      pose proof (Z.mod_pos_bound n (2 ^ h) Hp). lia.
    + assert (0 < n / 2 ^ h) by (pose proof (Z.div_pos n (2 ^ h)); lia).
      rewrite (size_div_pow2 n h Hh) by lia.
      rewrite IH; [lia|]. split; [apply Z.div_pos; lia|]. change (n / 2 ^ h < 2 ^ h).
      apply Z.div_lt_upper_bound; lia.
Qed.

Lemma length_fuel_size k fuel n :
  0 <= n -> (Z.to_nat n <= fuel)%nat \/ n < 2 ^ (2 ^ Z.of_nat k) ->
  length_fuel k fuel n = size n.
Proof.
  assert (Hw : 1 < 2 ^ (2 ^ Z.of_nat k)).
  { apply Z.pow_gt_1; [lia|]. apply Z.pow_pos_nonneg; lia. }
  revert n. induction fuel as [|fuel IH]; intros n Hn Hf.
  - cbn [length_fuel]. apply length_below_size. split; [lia|].
    destruct Hf as [Hf|Hf]; [|exact Hf]. assert (n = 0) by lia. subst. lia.
  - cbn [length_fuel].
    destruct (Z.eqb_spec (n / 2 ^ (2 ^ Z.of_nat k)) 0) as [E|E].
    + apply length_below_size. split; [lia|].
      pose proof (Z.div_mod n (2 ^ (2 ^ Z.of_nat k)) ltac:(lia)) as D.
      rewrite E, Z.mul_0_r, Z.add_0_l in D.
      pose proof (Z.mod_pos_bound n (2 ^ (2 ^ Z.of_nat k)) ltac:(lia)). lia.
    + assert (0 < n / 2 ^ (2 ^ Z.of_nat k)).
      { pose proof (Z.div_pos n (2 ^ (2 ^ Z.of_nat k))). lia. }
      rewrite (size_div_pow2 n (2 ^ Z.of_nat k)) by (try apply Z.pow_nonneg; lia).
      rewrite IH; [lia|apply Z.div_pos; lia|left].
      destruct Hf as [Hf|Hf]; [|rewrite Z.div_small in E; lia].
      assert (0 < n).
      { destruct (Z_lt_le_dec 0 n) as [|Hn0]; [lia|].
        assert (n / 2 ^ (2 ^ Z.of_nat k) <= 0) by (apply Z.div_le_upper_bound; lia). lia. }
      assert (n / 2 ^ (2 ^ Z.of_nat k) < n) by (apply Z.div_lt; lia).
      assert (Z.to_nat (n / 2 ^ (2 ^ Z.of_nat k)) < Z.to_nat n)%nat.
      { apply Z2Nat.inj_lt; [apply Z.div_pos| |]; lia. }
      lia.
Qed.

Lemma length_of_size n : 0 <= n -> length_of n = size n.
Proof. intros. apply length_fuel_size; [lia|left; lia]. Qed.

Lemma size_bounds n : 0 < n -> 2 ^ (size n - 1) <= n < 2 ^ size n.
Proof.
  intros Hn. unfold size. rewrite (proj2 (Z.ltb_lt 0 n)) by lia.
  replace (Z.log2 n + 1 - 1) with (Z.log2 n) by lia.
  pose proof (Z.log2_spec n Hn) as [A B]. rewrite Z.add_1_r. lia.
Qed.

Lemma size_pos n : 0 < n -> 1 <= size n.
Proof. intros Hn. unfold size. rewrite (proj2 (Z.ltb_lt 0 n)) by lia. pose proof (Z.log2_nonneg n). lia. Qed.

(** n / d against a power of two, as [below] compares it: the two shifts,
    one of them by zero. *)
Lemma below_pow2 n d g :
  0 < n -> 0 < d ->
  (n * 2 ^ Z.max 0 (- g) < d * 2 ^ Z.max 0 g <-> (IZR n / IZR d < bpow radix2 g)%R).
Proof.
  intros Hn Hd. rewrite bpow_split.
  assert (A : (0 < IZR (2 ^ Z.max 0 g))%R) by (apply IZR_lt, Z.pow_pos_nonneg; lia).
  assert (B : (0 < IZR (2 ^ Z.max 0 (- g)))%R) by (apply IZR_lt, Z.pow_pos_nonneg; lia).
  assert (C : (0 < IZR d)%R) by (apply IZR_lt; lia).
  split; intros H.
  - apply Rmult_lt_reg_r with (IZR d * IZR (2 ^ Z.max 0 (- g)))%R; [nra|].
    field_simplify; [|lra|lra]. rewrite <- !mult_IZR. apply IZR_lt. lia.
  - assert (IZR n * IZR (2 ^ Z.max 0 (- g)) < IZR d * IZR (2 ^ Z.max 0 g))%R.
    { apply Rmult_lt_compat_r with (r := (IZR d * IZR (2 ^ Z.max 0 (- g)))%R) in H; [|nra].
      field_simplify in H; [|lra|lra]. lra. }
    rewrite <- !mult_IZR in H0. apply lt_IZR in H0. lia.
Qed.

(** [floor_log2 n d] is the exponent of the highest digit of [n / d]: Flocq's
    [mag] less one. *)
Lemma floor_log2_mag n d :
  0 < n -> 0 < d -> mag radix2 (IZR n / IZR d) = floor_log2 n d + 1 :> Z.
Proof.
  intros Hn Hd.
  pose proof (size_bounds n Hn) as [Nl Nh]. pose proof (size_bounds d Hd) as [Dl Dh].
  pose proof (size_pos n Hn) as Sn. pose proof (size_pos d Hd) as Sd.
  unfold floor_log2. rewrite !length_of_size by lia.
  set (g := size n - size d).
  assert (Hx : (0 < IZR n / IZR d)%R).
  { apply Rdiv_lt_0_compat; apply IZR_lt; lia. }
  (* 2^(g - 1) < n / d < 2^(g + 1) *)
  assert (Lo : (bpow radix2 (g - 1) <= IZR n / IZR d)%R).
  { apply Rnot_lt_le. intros H.
    apply (below_pow2 n d (g - 1) Hn Hd) in H.
    destruct (Z_le_gt_dec 0 (g - 1)).
    - rewrite Z.max_l in H by lia. rewrite Z.max_r in H by lia. rewrite Z.mul_1_r in H.
      assert (W : d * 2 ^ (g - 1) < 2 ^ size d * 2 ^ (g - 1)) by (apply Z.mul_lt_mono_pos_r; [apply Z.pow_pos_nonneg|]; lia).
      rewrite <- Z.pow_add_r in W by lia. replace (size d + (g - 1)) with (size n - 1) in W by lia. lia.
    - rewrite Z.max_r in H by lia. rewrite Z.max_l in H by lia. rewrite Z.mul_1_r in H.
      assert (W : 2 ^ (size n - 1) * 2 ^ (- (g - 1)) <= n * 2 ^ (- (g - 1))) by (apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg|]; lia).
      rewrite <- Z.pow_add_r in W by lia. replace (size n - 1 + - (g - 1)) with (size d) in W by lia. lia. }
  assert (Hi : (IZR n / IZR d < bpow radix2 (g + 1))%R).
  { apply (below_pow2 n d (g + 1) Hn Hd).
    destruct (Z_le_gt_dec 0 (g + 1)).
    - rewrite Z.max_l by lia. rewrite Z.max_r by lia. rewrite Z.mul_1_r.
      assert (W : 2 ^ (size d - 1) * 2 ^ (g + 1) <= d * 2 ^ (g + 1)) by (apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg|]; lia).
      rewrite <- Z.pow_add_r in W by lia. replace (size d - 1 + (g + 1)) with (size n) in W by lia. lia.
    - rewrite Z.max_r by lia. rewrite Z.max_l by lia. rewrite Z.mul_1_r.
      assert (W : n * 2 ^ (- (g + 1)) < 2 ^ size n * 2 ^ (- (g + 1))) by (apply Z.mul_lt_mono_pos_r; [apply Z.pow_pos_nonneg|]; lia).
      rewrite <- Z.pow_add_r in W by lia. replace (size n + - (g + 1)) with (size d - 1) in W by lia. lia. }
  unfold below. replace (size d - size n) with (- g) by (unfold g; lia).
  destruct (Z.ltb_spec (n * 2 ^ Z.max 0 (- g)) (d * 2 ^ Z.max 0 g)) as [L|L].
  - apply (below_pow2 n d g Hn Hd) in L.
    assert (M : mag radix2 (IZR n / IZR d) = g :> Z).
    { apply mag_unique_pos. split; [exact Lo|exact L]. }
    rewrite M. unfold g. lia.
  - assert (G : (bpow radix2 g <= IZR n / IZR d)%R).
    { apply Rnot_lt_le. intros H. apply (below_pow2 n d g Hn Hd) in H. lia. }
    assert (M : mag radix2 (IZR n / IZR d) = g + 1 :> Z).
    { apply mag_unique_pos. replace (g + 1 - 1) with g by lia. split; [exact G|exact Hi]. }
    rewrite M. unfold g. lia.
Qed.

(** ** The rounding of a magnitude is Flocq's, to the nearest *)

Notation fexp := (FLT_exp (SpecFloat.emin prec emax) prec).

(** The weight of the last digit kept is the canonical exponent of Flocq. *)
Lemma field_cexp n d :
  0 < n -> 0 < d ->
  field_of n d - point = cexp radix2 fexp (IZR n / IZR d).
Proof.
  intros Hn Hd. unfold cexp, FLT_exp, field_of.
  rewrite (floor_log2_mag n d Hn Hd).
  unfold prec, emax. rewrite emin_point. unfold point, fraction_bits. lia.
Qed.

Lemma bpow_pos e : (0 < bpow radix2 e)%R.
Proof. apply bpow_gt_0. Qed.

(** The significand scaled to the last digit kept is the fraction of [top]
    over [bottom]. *)
Lemma scaled_fraction n d :
  0 < n -> 0 < d ->
  let field := field_of n d in
  scaled_mantissa radix2 fexp (IZR n / IZR d) =
    (IZR (n * 2 ^ Z.max 0 (point - field)) / IZR (d * 2 ^ Z.max 0 (field - point)))%R.
Proof.
  intros Hn Hd field. unfold scaled_mantissa.
  rewrite <- (field_cexp n d Hn Hd). fold field.
  replace (- (field - point)) with (point - field) by lia.
  rewrite bpow_split. replace (- (point - field)) with (field - point) by lia.
  rewrite !mult_IZR.
  assert ((0 < IZR d)%R) by (apply IZR_lt; lia).
  assert ((0 < IZR (2 ^ Z.max 0 (field - point)))%R) by (apply IZR_lt, Z.pow_pos_nonneg; lia).
  field. lra.
Qed.

(** To the nearest, a tie to the even one, is [round_increment] of
    [Nearest]: up where the rest is past half, and on a half where the
    digits kept are odd. *)
Lemma nearest_increment top bottom negative :
  0 <= top -> 0 < bottom ->
  ZnearestE (IZR top / IZR bottom) =
    top / bottom + round_increment Nearest negative (top / bottom) (top mod bottom) bottom.
Proof.
  intros Ht Hb. unfold Znearest.
  rewrite Zfloor_div by lia.
  set (q := top / bottom). set (r := top mod bottom).
  pose proof (Z.div_mod top bottom ltac:(lia)) as D. fold q r in D.
  pose proof (Z.mod_pos_bound top bottom Hb) as R. fold r in R.
  assert (Frac : (IZR top / IZR bottom - IZR q = IZR r / IZR bottom)%R).
  { rewrite D, plus_IZR, mult_IZR. field. apply not_0_IZR. lia. }
  rewrite Frac.
  assert (Cmp : Rcompare (IZR r / IZR bottom) (/ 2) = Z.compare (2 * r) bottom).
  { rewrite <- (Rcompare_mult_r (IZR (2 * bottom))) by (apply IZR_lt; lia).
    replace (IZR r / IZR bottom * IZR (2 * bottom))%R with (IZR (2 * r))
      by (rewrite !mult_IZR; field; apply not_0_IZR; lia).
    replace (/ 2 * IZR (2 * bottom))%R with (IZR bottom) by (rewrite mult_IZR; field).
    apply Rcompare_IZR. }
  rewrite Cmp. unfold round_increment.
  assert (Ceil : r <> 0 -> Zceil (IZR top / IZR bottom) = q + 1).
  { intros Hr. rewrite Zceil_floor_neq; [rewrite Zfloor_div by lia; reflexivity|].
    rewrite Zfloor_div by lia. fold q. intros E.
    assert (IZR r / IZR bottom = 0)%R by (rewrite <- Frac, <- E; ring).
    apply Rmult_integral in H as [H|H]; [apply eq_IZR in H; lia|].
    apply Rinv_neq_0_compat in H; [lra|]. apply not_0_IZR. lia. }
  destruct (Z.compare_spec (2 * r) bottom) as [E|L|G].
  - rewrite (proj2 (Z.ltb_ge 0 (2 * r - bottom))) by lia.
    rewrite (proj2 (Z.ltb_ge 0 (bottom - 2 * r))) by lia.
    rewrite Ceil by lia.
    destruct (Z.even q) eqn:Ev; simpl.
    + rewrite (Zeven_mod q) in *. apply Zeq_bool_eq in Ev. rewrite Ev. lia.
    + assert (q mod 2 = 1).
      { pose proof (Z.mod_pos_bound q 2 ltac:(lia)).
        destruct (Z.eq_dec (q mod 2) 0) as [Z0|]; [|lia].
        exfalso. rewrite Zeven_mod, Z0 in Ev. discriminate. }
      lia.
  - rewrite (proj2 (Z.ltb_ge 0 (2 * r - bottom))) by lia.
    rewrite (proj2 (Z.ltb_lt 0 (bottom - 2 * r))) by lia. lia.
  - rewrite (proj2 (Z.ltb_lt 0 (2 * r - bottom))) by lia.
    rewrite Ceil by lia. reflexivity.
Qed.

(** ** The bits of a rounded number *)

Lemma sign_place_split : sign_place = 2 ^ ew * 2 ^ mw.
Proof. unfold sign_place. rewrite Z.pow_add_r by lia. lia. Qed.

Lemma top_below : exponent_top * 2 ^ mw < sign_place.
Proof. rewrite sign_place_split. unfold exponent_top. nia. Qed.

(** The fields of the bits [s * sign_place + u], with [u] below the sign. *)
Lemma fields_of s u :
  (s = 0 \/ s = 1) -> 0 <= u < sign_place ->
  sign_bit (s * sign_place + u) = s /\
  exponent_field (s * sign_place + u) = u / 2 ^ mw /\
  fraction_field (s * sign_place + u) = u mod 2 ^ mw.
Proof.
  intros Hs Hu. assert (Hp : 0 < sign_place) by lia.
  assert (U : unsigned_bits (s * sign_place + u) = u).
  { unfold unsigned_bits. rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small; lia. }
  split; [|split].
  - unfold sign_bit. rewrite Z.add_comm, Z.div_add by lia. rewrite Z.div_small by lia. lia.
  - unfold exponent_field. now rewrite U.
  - unfold fraction_field. rewrite sign_place_split.
    replace (s * (2 ^ ew * 2 ^ mw) + u) with (u + (s * 2 ^ ew) * 2 ^ mw) by lia.
    now rewrite Z.mod_add by lia.
Qed.

(** The value of the bits of the exponent field [G], at least 1, and the
    digits [k], at most 2 ^ (mw + 1), where the sum carries: [k] times the
    weight of the last digit at [G]. *)
Lemma encode G k s :
  1 <= G -> 0 <= k <= 2 ^ (mw + 1) -> (G = 1 \/ 2 ^ mw <= k) ->
  (G - 1) * 2 ^ mw + k < exponent_top * 2 ^ mw -> (s = 0 \/ s = 1) ->
  let b := s * sign_place + ((G - 1) * 2 ^ mw + k) in
  0 <= b < 2 ^ (mw + ew + 1) /\ Finite b /\ sign_bit b = s /\
  (IZR (value_top b) / IZR (value_bottom b) =
    (if Z.eqb s 0 then 1 else -1) * IZR k * bpow radix2 (G - point))%R.
Proof.
  intros HG Hk Hn Hu Hs b.
  pose proof top_below as T. pose proof sign_place_split as SP.
  assert (P2 : 2 ^ (mw + 1) = 2 * 2 ^ mw) by (rewrite Z.pow_add_r by lia; lia).
  assert (Hu0 : 0 <= (G - 1) * 2 ^ mw + k) by nia.
  destruct (fields_of s ((G - 1) * 2 ^ mw + k) Hs ltac:(lia)) as [Sg [Ex Fr]].
  fold b in Sg, Ex, Fr.
  assert (Range : 0 <= b < 2 ^ (mw + ew + 1)).
  { unfold b. rewrite Z.pow_add_r, Z.pow_add_r by lia. rewrite SP in T. nia. }
  assert (Fin : Finite b).
  { unfold Finite. rewrite Ex. apply Z.div_lt_upper_bound; lia. }
  split; [exact Range|]. split; [exact Fin|]. split; [exact Sg|].
  unfold value_top, value_bottom, significand, scale. rewrite Sg, Ex, Fr.
  assert (Shape : forall sig sc,
    (IZR (if Z.eqb s 0 then sig * 2 ^ Z.max 0 (sc - point) else - (sig * 2 ^ Z.max 0 (sc - point)))
      / IZR (2 ^ Z.max 0 (point - sc)) =
     (if Z.eqb s 0 then 1 else -1) * IZR sig * bpow radix2 (sc - point))%R).
  { intros sig sc. rewrite bpow_split. replace (- (sc - point)) with (point - sc) by lia.
    destruct (Z.eqb s 0); rewrite ?opp_IZR, mult_IZR; field; apply not_0_IZR, Z.pow_nonzero; lia. }
  set (u := (G - 1) * 2 ^ mw + k).
  assert (DM : forall q r, 0 <= r < 2 ^ mw -> u = q * 2 ^ mw + r -> u / 2 ^ mw = q /\ u mod 2 ^ mw = r).
  { intros q r Hr E. split; [symmetry; apply Z.div_unique with r | symmetry; apply Z.mod_unique with q]; lia. }
  destruct (Z_lt_le_dec k (2 ^ mw)) as [Small|Big].
  - assert (G = 1) by lia. subst G.
    destruct (DM 0 k ltac:(lia) ltac:(unfold u; lia)) as [Q R]. rewrite Q, R, Z.eqb_refl.
    apply (Shape k 1).
  - destruct (Z.eq_dec k (2 ^ (mw + 1))) as [Top|Mid].
    + destruct (DM (G + 1) 0 ltac:(lia) ltac:(unfold u; lia)) as [Q R]. rewrite Q, R.
      rewrite (proj2 (Z.eqb_neq (G + 1) 0)) by lia. rewrite Shape.
      replace (G + 1 - point) with ((G - point) + 1) by lia. rewrite bpow_plus.
      rewrite Top, P2, Z.add_0_l, mult_IZR.
      replace (bpow radix2 1) with (IZR 2) by reflexivity. ring.
    + destruct (DM G (k - 2 ^ mw) ltac:(lia) ltac:(unfold u; lia)) as [Q R]. rewrite Q, R.
      rewrite (proj2 (Z.eqb_neq G 0)) by lia. rewrite Shape.
      replace (k - 2 ^ mw + 2 ^ mw) with k by lia. reflexivity.
Qed.

Lemma emax_point : emax = exponent_top - bias.
Proof. unfold emax, exponent_top, bias. assert (2 ^ ew = 2 * 2 ^ (ew - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia). lia. Qed.

(** The rounding of [n / d], above zero, to the nearest: where it is below
    the largest power the format reaches, its bits, with the sign [s], are
    finite and spell it; and where it is not, the bits below the sign are
    those of an infinity. *)
Theorem round_magnitude_nearest n d s :
  0 < n -> 0 < d -> (s = 0 \/ s = 1) ->
  let x := (IZR n / IZR d)%R in
  let r := round radix2 fexp ZnearestE x in
  let u := round_magnitude Nearest s n d in
  ((r < bpow radix2 emax)%R /\ 0 <= s * sign_place + u < 2 ^ (mw + ew + 1) /\
    Finite (s * sign_place + u) /\ sign_bit (s * sign_place + u) = s /\
    (IZR (value_top (s * sign_place + u)) / IZR (value_bottom (s * sign_place + u)) =
      (if Z.eqb s 0 then 1 else -1) * r)%R)
  \/ ((bpow radix2 emax <= r)%R /\ u = exponent_top * 2 ^ mw).
Proof.
  intros Hn Hd Hs x r u.
  assert (Hx : (0 < x)%R) by (apply Rdiv_lt_0_compat; apply IZR_lt; lia).
  set (F := field_of n d).
  assert (HF : 1 <= F) by (unfold F, field_of; lia).
  set (e := F - point).
  assert (He : e = cexp radix2 fexp x) by (apply field_cexp; lia).
  set (top := n * 2 ^ Z.max 0 (point - F)).
  set (bottom := d * 2 ^ Z.max 0 (F - point)).
  assert (Hb : 0 < bottom) by (unfold bottom; apply Z.mul_pos_pos; [lia|apply Z.pow_pos_nonneg; lia]).
  assert (Ht : 0 <= top) by (unfold top; apply Z.mul_nonneg_nonneg; [lia|apply Z.pow_nonneg; lia]).
  assert (Hs_m : scaled_mantissa radix2 fexp x = (IZR top / IZR bottom)%R) by (apply scaled_fraction; lia).
  set (q := top / bottom).
  set (kept := q + round_increment Nearest s q (top mod bottom) bottom).
  assert (Hr : r = (IZR kept * bpow radix2 e)%R).
  { unfold r, round, F2R. simpl. rewrite <- He, Hs_m.
    rewrite (nearest_increment top bottom s Ht Hb). reflexivity. }
  (* The digits kept are at most 2 ^ (mw + 1), and at least 2 ^ mw past the
     lowest exponent. *)
  pose proof (floor_log2_mag n d Hn Hd) as M. fold x in M.
  set (L := floor_log2 n d) in M.
  assert (XL : (bpow radix2 L <= x < bpow radix2 (L + 1))%R).
  { split.
    - replace L with (mag radix2 x - 1) by lia.
      pose proof (bpow_mag_le radix2 x ltac:(lra)) as Hm. rewrite Rabs_pos_eq in Hm by lra. exact Hm.
    - rewrite <- M. pose proof (bpow_mag_gt radix2 x) as Hm. rewrite Rabs_pos_eq in Hm by lra. exact Hm. }
  assert (Se : (IZR top / IZR bottom = x * bpow radix2 (- e))%R).
  { rewrite <- Hs_m. unfold scaled_mantissa. now rewrite <- He. }
  assert (Fq : (IZR q <= IZR top / IZR bottom < IZR q + 1)%R).
  { unfold q. rewrite <- Zfloor_div by lia. split; [apply Zfloor_lb|apply Zfloor_ub]. }
  assert (FL : F = Z.max (L + bias) 1) by reflexivity.
  assert (Pt : point = bias + mw) by reflexivity.
  assert (eL : L - mw <= e) by (unfold e; lia).
  assert (Up : q < 2 ^ (mw + 1)).
  { apply lt_IZR. rewrite <- bpow_nonneg by lia.
    apply Rle_lt_trans with (IZR top / IZR bottom)%R; [lra|]. rewrite Se.
    apply Rlt_le_trans with (bpow radix2 (L + 1) * bpow radix2 (- e))%R.
    - apply Rmult_lt_compat_r; [apply bpow_pos|lra].
    - rewrite <- bpow_plus. apply bpow_le. lia. }
  assert (Low : 1 < F -> 2 ^ mw <= q).
  { intros G. assert (E : e = L - mw) by (unfold e; lia).
    unfold q. rewrite <- Zfloor_div by lia. apply Zfloor_lub.
    rewrite <- bpow_nonneg by lia. rewrite Se.
    replace mw with (L + - e) by lia. rewrite bpow_plus.
    apply Rmult_le_compat_r; [apply Rlt_le, bpow_pos|lra]. }
  assert (Inc : 0 <= round_increment Nearest s q (top mod bottom) bottom <= 1).
  { unfold round_increment.
    destruct (Z.ltb 0 _); [lia|]. destruct (Z.ltb 0 _); [lia|].
    pose proof (Z.mod_pos_bound q 2 ltac:(lia)). lia. }
  assert (Kq : 0 <= q) by (apply Z.div_pos; lia).
  unfold u, round_magnitude. fold F top bottom q kept.
  unfold below. destruct (Z.ltb_spec ((F - 1) * 2 ^ mw + kept) (exponent_top * 2 ^ mw)) as [Fits|Over].
  - left. simpl.
    assert (Hk : 0 <= kept <= 2 ^ (mw + 1)) by (unfold kept; lia).
    assert (Hn1 : F = 1 \/ 2 ^ mw <= kept) by (destruct (Z.eq_dec F 1); [left|right; unfold kept; specialize (Low ltac:(lia))]; lia).
    destruct (encode F kept s HF Hk Hn1 Fits Hs) as [R [Fin [Sg V]]].
    assert (Val : (IZR (value_top (s * sign_place + ((F - 1) * 2 ^ mw + kept))) /
                   IZR (value_bottom (s * sign_place + ((F - 1) * 2 ^ mw + kept))) =
                   (if Z.eqb s 0 then 1 else -1) * r)%R).
    { rewrite V, Hr. fold e. ring. }
    split; [|split; [exact R|split; [exact Fin|split; [exact Sg|exact Val]]]].
    (* A finite float is below the largest power. *)
    pose proof (value_B2R _ R Fin) as B. rewrite Val in B.
    pose proof (abs_B2R_lt_emax prec emax (of_bits (s * sign_place + ((F - 1) * 2 ^ mw + kept)))) as A.
    rewrite B in A.
    assert ((0 <= r)%R) by (rewrite Hr; apply Rmult_le_pos; [apply IZR_le; lia|apply Rlt_le, bpow_pos]).
    destruct (Z.eqb s 0).
    + rewrite Rmult_1_l, Rabs_pos_eq in A by lra. exact A.
    + replace (-1 * r)%R with (- r)%R in A by ring. rewrite Rabs_Ropp, Rabs_pos_eq in A by lra. exact A.
  - right. split; [|reflexivity].
    (* Past the largest finite float, the rounded value is past the largest
       power. *)
    rewrite Hr. pose proof emax_point as EP.
    assert (Ge : kept >= 2 ^ mw).
    { destruct (Z.eq_dec F 1) as [F1|F1].
      - subst F. unfold exponent_top in Over. rewrite F1 in Over.
        assert (2 <= 2 ^ ew) by (apply (Z.pow_le_mono_r 2 1 ew); lia). nia.
      - specialize (Low ltac:(lia)). unfold kept. lia. }
    destruct (Z_le_gt_dec F exponent_top) as [Below|Past].
    + assert (Two : exponent_top - F <= 1).
      { assert (W : (exponent_top - F + 1) * 2 ^ mw <= kept) by lia.
        assert (2 ^ (mw + 1) = 2 * 2 ^ mw) by (rewrite Z.pow_add_r by lia; lia). nia. }
      replace emax with ((emax - e) + e) by lia. rewrite bpow_plus.
      apply Rmult_le_compat_r; [apply Rlt_le, bpow_pos|].
      rewrite bpow_nonneg by (unfold e; lia). apply IZR_le.
      assert (Ex : emax - e = mw + (exponent_top - F)) by (unfold e; lia).
      rewrite Ex, Z.pow_add_r by lia.
      assert (exponent_top - F = 0 \/ exponent_top - F = 1) as [Z0|Z1] by lia.
      * rewrite Z0. lia.
      * rewrite Z1. assert (W : (exponent_top - F + 1) * 2 ^ mw <= kept) by lia. rewrite Z1 in W. lia.
    + replace emax with ((emax - e) + e) by lia. rewrite bpow_plus.
      apply Rmult_le_compat_r; [apply Rlt_le, bpow_pos|].
      apply Rle_trans with (bpow radix2 mw).
      * apply bpow_le. unfold e. lia.
      * rewrite bpow_nonneg by lia. apply IZR_le. lia.
Qed.

(** ** The rounding of a fraction of either sign *)

(** The float that finite bits decode to is finite, and has their sign. *)
Lemma of_bits_finite b :
  0 <= b < 2 ^ (mw + ew + 1) -> Finite b ->
  is_finite prec emax (of_bits b) = true /\ Bsign prec emax (of_bits b) = negb (Z.eqb (sign_bit b) 0).
Proof.
  intros Hb Hfin.
  unfold binary_float_of_bits. rewrite is_finite_FF2B, Bsign_FF2B.
  unfold binary_float_of_bits_aux, split_bits.
  rewrite sign_bit_split by exact Hb. rewrite <- exponent_field_split by lia.
  fold (fraction_field b).
  unfold Finite, exponent_top in Hfin.
  pose proof (Z.mod_pos_bound b (2 ^ mw) Hmw2) as Hf. fold (fraction_field b) in Hf.
  destruct (Z.eqb_spec (exponent_field b) 0) as [E|E].
  - destruct (fraction_field b); [split; reflexivity|split; reflexivity|lia].
  - assert (Ztop : (exponent_field b =? 2 ^ ew - 1) = false) by (apply Z.eqb_neq; lia).
    rewrite Ztop.
    destruct (fraction_field b + 2 ^ mw) eqn:P; [lia| |lia]. split; reflexivity.
Qed.

Theorem round_fraction_nearest n d :
  0 < d -> n <> 0 ->
  let r := round radix2 fexp ZnearestE (IZR n / IZR d) in
  let b := round_fraction Nearest n d in
  if Rlt_bool (Rabs r) (bpow radix2 emax) then
    0 <= b < 2 ^ (mw + ew + 1) /\ Finite b /\ B2R (of_bits b) = r /\
    Bsign prec emax (of_bits b) = Z.ltb n 0
  else b = (if Z.ltb n 0 then sign_place else 0) + exponent_top * 2 ^ mw.
Proof.
  intros Hd Hn r b.
  destruct n as [|a|a]; [lia| |].
  - destruct (round_magnitude_nearest (Z.pos a) d 0 ltac:(lia) Hd ltac:(lia))
      as [[Lt [R [Fin [Sg V]]]]|[Ge U]].
    + fold r in Lt, V. simpl in R, Fin, Sg, V.
      assert (Rpos : (0 <= r)%R).
      { unfold r. apply round_ge_generic; [now apply FLT_exp_valid|apply valid_rnd_N|apply generic_format_0|].
        apply Rlt_le, Rdiv_lt_0_compat; apply IZR_lt; lia. }
      rewrite Rlt_bool_true by (rewrite Rabs_pos_eq by lra; exact Lt).
      unfold b, round_fraction. split; [exact R|]. split; [exact Fin|]. split.
      * rewrite value_B2R by assumption. rewrite V. ring.
      * destruct (of_bits_finite _ R Fin) as [_ S]. rewrite S, Sg. reflexivity.
    + fold r in Ge. rewrite Rlt_bool_false.
      * unfold b, round_fraction. rewrite U. reflexivity.
      * apply Rle_trans with r; [exact Ge|apply RRle_abs].
  - destruct (round_magnitude_nearest (Z.pos a) d 1 ltac:(lia) Hd ltac:(lia))
      as [[Lt [R [Fin [Sg V]]]]|[Ge U]].
    + set (r' := round radix2 fexp ZnearestE (IZR (Z.pos a) / IZR d)) in *.
      assert (Opp : r = (- r')%R).
      { unfold r, r'. rewrite <- round_NE_opp. f_equal.
        replace (Z.neg a) with (- Z.pos a) by reflexivity. rewrite opp_IZR. field.
        apply not_0_IZR. lia. }
      assert (Rpos : (0 <= r')%R).
      { unfold r'. apply round_ge_generic; [now apply FLT_exp_valid|apply valid_rnd_N|apply generic_format_0|].
        apply Rlt_le, Rdiv_lt_0_compat; apply IZR_lt; lia. }
      rewrite Rlt_bool_true by (rewrite Opp, Rabs_Ropp, Rabs_pos_eq by lra; exact Lt).
      replace (1 * sign_place) with sign_place in * by lia.
      unfold b, round_fraction. split; [exact R|]. split; [exact Fin|]. split.
      * rewrite value_B2R by assumption. rewrite V, Opp. simpl. ring.
      * destruct (of_bits_finite _ R Fin) as [_ S]. rewrite S, Sg. reflexivity.
    + set (r' := round radix2 fexp ZnearestE (IZR (Z.pos a) / IZR d)) in *.
      assert (Opp : r = (- r')%R).
      { unfold r, r'. rewrite <- round_NE_opp. f_equal.
        replace (Z.neg a) with (- Z.pos a) by reflexivity. rewrite opp_IZR. field.
        apply not_0_IZR. lia. }
      rewrite Rlt_bool_false.
      * unfold b, round_fraction. rewrite U. reflexivity.
      * rewrite Opp, Rabs_Ropp. apply Rle_trans with r'; [exact Ge|apply RRle_abs].
Qed.

(** So the bits of a finite float of Flocq that is the rounding of [n / d]
    are [round_fraction], and so are those of the infinity of its sign. *)
Corollary round_fraction_bits n d f :
  0 < d -> n <> 0 ->
  is_finite prec emax f = true ->
  B2R f = round radix2 fexp ZnearestE (IZR n / IZR d) ->
  Bsign prec emax f = Z.ltb n 0 ->
  bits_of_binary_float mw ew f = round_fraction Nearest n d.
Proof.
  intros Hd Hn Ff Rf Sf.
  pose proof (round_fraction_nearest n d Hd Hn) as T. simpl in T.
  assert (Lt : (Rabs (round radix2 fexp ZnearestE (IZR n / IZR d)) < bpow radix2 emax)%R).
  { rewrite <- Rf. apply abs_B2R_lt_emax. }
  rewrite (Rlt_bool_true _ _ Lt) in T. destruct T as [R [Fin [B S]]].
  destruct (of_bits_finite _ R Fin) as [F _].
  assert (E : f = of_bits (round_fraction Nearest n d)).
  { apply B2R_Bsign_inj; [exact Ff|exact F|rewrite B; exact Rf|rewrite S; exact Sf]. }
  rewrite E. apply bits_of_binary_float_of_bits. exact R.
Qed.

(** * The outcomes of the arithmetic, as [floats.lus] writes them *)

Inductive Class := CNan | CInfinite | CZero | CSubnormal | CNormal.

Definition class_of (b : Z) : Class :=
  if Z.eqb (exponent_field b) 0 then
    (if Z.eqb (fraction_field b) 0 then CZero else CSubnormal)
  else if Z.leb exponent_top (exponent_field b) then
    (if Z.eqb (fraction_field b) 0 then CInfinite else CNan)
  else CNormal.

Inductive Outcome := Bits (n : Z) | Nan.

(** [Gives]: the bits an outcome says, or any NaN. *)
Definition Gives (o : Outcome) (b : Z) : Prop :=
  match o with
  | Bits n => b = n
  | Nan => class_of b = CNan
  end.

Definition sign_xor (a b : Z) : Z := (sign_bit a + sign_bit b) mod 2.
Definition zero_of (sign : Z) : Z := sign * sign_place.
Definition infinity_of (sign : Z) : Z := sign * sign_place + exponent_top * 2 ^ mw.

Definition nearest (sign n d : Z) : Outcome :=
  if Z.eqb n 0 then Bits (zero_of sign) else Bits (round_fraction Nearest n d).

Definition finite_class (c : Class) : bool :=
  match c with CNan | CInfinite => false | _ => true end.

Definition sum_outcome (a b : Z) : Outcome :=
  match class_of a with
  | CNan => Nan
  | CInfinite =>
      match class_of b with
      | CNan => Nan
      | CInfinite => if Z.eqb (sign_xor a b) 0 then Bits a else Nan
      | _ => Bits a
      end
  | _ =>
      match class_of b with
      | CNan => Nan
      | CInfinite => Bits b
      | _ =>
          nearest (sign_bit a * sign_bit b)
            (value_top a * value_bottom b + value_top b * value_bottom a)
            (value_bottom a * value_bottom b)
      end
  end.

Definition difference_outcome (a b : Z) : Outcome :=
  sum_outcome a ((b + sign_place) mod 2 ^ (mw + ew + 1)).

(** ** The classes of the bits are the shapes of Flocq's float *)

Lemma range_split b :
  0 <= b < 2 ^ (mw + ew + 1) -> sign_bit b = 0 \/ sign_bit b = 1.
Proof.
  intros Hb. unfold sign_bit. rewrite sign_place_split.
  replace (2 ^ (mw + ew + 1)) with (2 * (2 ^ ew * 2 ^ mw)) in Hb
    by (rewrite !Z.pow_add_r by lia; lia).
  assert (b / (2 ^ ew * 2 ^ mw) < 2) by (apply Z.div_lt_upper_bound; lia).
  pose proof (Z.div_pos b (2 ^ ew * 2 ^ mw) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma fields_bound b :
  0 <= b -> exponent_field b < 2 ^ ew /\ 0 <= fraction_field b < 2 ^ mw.
Proof.
  intros Hb. rewrite exponent_field_split by lia. split.
  - apply Z.mod_pos_bound; lia.
  - apply Z.mod_pos_bound; lia.
Qed.

Lemma class_finite b :
  0 <= b -> finite_class (class_of b) = true -> Finite b.
Proof.
  intros Hb. unfold class_of, Finite.
  destruct (fields_bound b Hb) as [E _].
  assert (2 <= 2 ^ ew) by (apply (Z.pow_le_mono_r 2 1 ew); lia).
  destruct (Z.eqb_spec (exponent_field b) 0); [intros _; unfold exponent_top; lia|].
  destruct (Z.leb_spec exponent_top (exponent_field b));
    [intros C; destruct (Z.eqb (fraction_field b) 0); discriminate|intros _; lia].
Qed.

Lemma of_bits_nan b :
  0 <= b < 2 ^ (mw + ew + 1) -> class_of b = CNan ->
  is_nan prec emax (of_bits b) = true.
Proof.
  intros Hb C. unfold class_of in C.
  destruct (fields_bound b ltac:(lia)) as [E Fr].
  destruct (Z.eqb_spec (exponent_field b) 0) as [E0|E0]; [destruct (Z.eqb _ 0); discriminate|].
  destruct (Z.leb_spec exponent_top (exponent_field b)) as [T|T]; [|discriminate].
  destruct (Z.eqb_spec (fraction_field b) 0) as [F0|F0]; [discriminate|].
  unfold binary_float_of_bits. rewrite is_nan_FF2B.
  unfold binary_float_of_bits_aux, split_bits.
  rewrite <- (exponent_field_split b) by lia. fold (fraction_field b).
  assert (Etop : exponent_field b = 2 ^ ew - 1) by (unfold exponent_top in T; lia).
  rewrite (proj2 (Z.eqb_neq (exponent_field b) 0)) by lia.
  rewrite Etop, Z.eqb_refl.
  destruct (fraction_field b) as [|pl|pl] eqn:P; [lia|reflexivity|lia].
Qed.

Lemma of_bits_infinity b :
  0 <= b < 2 ^ (mw + ew + 1) -> class_of b = CInfinite ->
  of_bits b = @B754_infinity prec emax (negb (Z.eqb (sign_bit b) 0)).
Proof.
  intros Hb C. unfold class_of in C.
  destruct (fields_bound b ltac:(lia)) as [E Fr].
  destruct (Z.eqb_spec (exponent_field b) 0) as [E0|E0]; [destruct (Z.eqb _ 0); discriminate|].
  destruct (Z.leb_spec exponent_top (exponent_field b)) as [T|T]; [|discriminate].
  destruct (Z.eqb_spec (fraction_field b) 0) as [F0|F0]; [|discriminate].
  apply B2FF_inj. unfold binary_float_of_bits. rewrite B2FF_FF2B.
  unfold binary_float_of_bits_aux, split_bits.
  rewrite sign_bit_split by exact Hb. rewrite <- (exponent_field_split b) by lia.
  fold (fraction_field b).
  assert (Etop : exponent_field b = 2 ^ ew - 1) by (unfold exponent_top in T; lia).
  rewrite (proj2 (Z.eqb_neq (exponent_field b) 0)) by lia.
  rewrite Etop, Z.eqb_refl, F0. reflexivity.
Qed.

(** The bits of a NaN of Flocq are of the class of a NaN. *)
Lemma nan_class f :
  is_nan prec emax f = true -> class_of (bits_of_binary_float mw ew f) = CNan.
Proof.
  destruct f as [s|s|s pl Hpl|s m e H]; try discriminate. intros _.
  pose proof (bits_of_binary_float_range mw ew Hmw Hew (@B754_nan prec emax s pl Hpl)) as R.
  assert (Pl : 0 < Z.pos pl < 2 ^ mw).
  { split; [lia|]. pose proof Hpl as Hq. unfold nan_pl in Hq.
    rewrite Zpos_digits2_pos in Hq. rewrite Z.ltb_lt in Hq.
    apply Z.lt_le_trans with (2 ^ Zdigits radix2 (Z.pos pl)).
    - apply (Zdigits_correct radix2 (Z.pos pl)).
    - apply Z.pow_le_mono_r; unfold prec in Hq; lia. }
  simpl bits_of_binary_float. unfold join_bits.
  rewrite Z.shiftl_mul_pow2 by lia.
  set (sg := if s then 2 ^ ew else 0).
  assert (Sg : sg = (if s then 1 else 0) * 2 ^ ew) by (unfold sg; destruct s; lia).
  replace ((sg + (2 ^ ew - 1)) * 2 ^ mw + Z.pos pl)
    with ((if s then 1 else 0) * sign_place + ((2 ^ ew - 1) * 2 ^ mw + Z.pos pl))
    by (rewrite Sg, sign_place_split; lia).
  destruct (fields_of (if s then 1 else 0) ((2 ^ ew - 1) * 2 ^ mw + Z.pos pl)
    ltac:(destruct s; lia) ltac:(rewrite sign_place_split; split; nia)) as [_ [Ex Fr]].
  unfold class_of. rewrite Ex, Fr.
  assert (Q : ((2 ^ ew - 1) * 2 ^ mw + Z.pos pl) / 2 ^ mw = 2 ^ ew - 1).
  { symmetry. apply Z.div_unique with (Z.pos pl); lia. }
  assert (M : ((2 ^ ew - 1) * 2 ^ mw + Z.pos pl) mod 2 ^ mw = Z.pos pl).
  { symmetry. apply Z.mod_unique with (2 ^ ew - 1); lia. }
  rewrite Q, M. unfold exponent_top.
  assert (2 <= 2 ^ ew) by (apply (Z.pow_le_mono_r 2 1 ew); lia).
  rewrite (proj2 (Z.eqb_neq (2 ^ ew - 1) 0)) by lia.
  rewrite Z.leb_refl. rewrite (proj2 (Z.eqb_neq (Z.pos pl) 0)) by lia. reflexivity.
Qed.

(** ** The sum *)

Lemma B2BSN_nan f : is_nan prec emax f = true -> B2BSN prec emax f = BinarySingleNaN.B754_nan.
Proof. destruct f; easy. Qed.

Lemma bits_of_of_bits b : 0 <= b < 2 ^ (mw + ew + 1) -> bits_of_binary_float mw ew (of_bits b) = b.
Proof. apply bits_of_binary_float_of_bits. Qed.

Lemma sign_of_bool b :
  0 <= b < 2 ^ (mw + ew + 1) -> sign_bit b = if negb (Z.eqb (sign_bit b) 0) then 1 else 0.
Proof. intros Hb. destruct (range_split b Hb) as [E|E]; rewrite E; reflexivity. Qed.

(** A finite float of Flocq of the sign [true] is at or below zero, and one
    of the sign [false] at or above. *)
Lemma sign_B2R f :
  is_finite prec emax f = true ->
  if Bsign prec emax f then (B2R f <= 0)%R else (0 <= B2R f)%R.
Proof.
  destruct f as [s|s|s pl H|s m e H]; try discriminate; intros _; simpl.
  - destruct s; lra.
  - destruct s; unfold F2R; simpl.
    + rewrite <- (Rmult_0_l (bpow radix2 e)). apply Rmult_le_compat_r; [apply Rlt_le, bpow_pos|].
      apply IZR_le. lia.
    + apply Rmult_le_pos; [apply IZR_le; lia|apply Rlt_le, bpow_pos].
Qed.

(** A finite float of Flocq of value zero is a zero. *)
Lemma zero_bits f :
  is_finite prec emax f = true -> B2R f = 0%R ->
  bits_of_binary_float mw ew f = (if Bsign prec emax f then 1 else 0) * sign_place.
Proof.
  destruct f as [s|s|s pl H|s m e H]; try discriminate; intros _ Z0.
  - simpl. unfold join_bits. rewrite Z.shiftl_mul_pow2 by lia. rewrite sign_place_split.
    destruct s; lia.
  - exfalso. simpl in Z0. unfold F2R in Z0. simpl in Z0.
    apply Rmult_integral in Z0 as [Z0|Z0].
    + apply eq_IZR in Z0. destruct s; simpl in Z0; lia.
    + pose proof (bpow_pos e). lra.
Qed.

Lemma infinity_bits s :
  bits_of_binary_float mw ew (@B754_infinity prec emax s) = infinity_of (if s then 1 else 0).
Proof.
  simpl. unfold join_bits, infinity_of, exponent_top. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite sign_place_split. destruct s; lia.
Qed.

(** The sum of the values of two finite floats is the fraction
    [sum_outcome] rounds. *)
Lemma sum_fraction a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) -> Finite a -> Finite b ->
  (B2R (of_bits a) + B2R (of_bits b) =
    IZR (value_top a * value_bottom b + value_top b * value_bottom a) / IZR (value_bottom a * value_bottom b))%R.
Proof.
  intros Ha Hb Fa Fb. rewrite !value_B2R by assumption.
  assert (0 < value_bottom a) by (apply Z.pow_pos_nonneg; lia).
  assert (0 < value_bottom b) by (apply Z.pow_pos_nonneg; lia).
  rewrite plus_IZR, !mult_IZR. field. split; apply not_0_IZR; lia.
Qed.

(** Of two finite operands, the bits of Flocq's sum are [nearest] of the
    exact sum. *)
Lemma sum_finite_spec nan a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) -> Finite a -> Finite b ->
  Gives (nearest (sign_bit a * sign_bit b)
           (value_top a * value_bottom b + value_top b * value_bottom a)
           (value_bottom a * value_bottom b))
    (bits_of_binary_float mw ew (Bplus prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b))).
Proof.
  intros Ha Hb Fa Fb.
  destruct (of_bits_finite a Ha Fa) as [Ia Sa]. destruct (of_bits_finite b Hb Fb) as [Ib Sb].
  set (N := value_top a * value_bottom b + value_top b * value_bottom a).
  set (D := value_bottom a * value_bottom b).
  assert (HD : 0 < D) by (unfold D; apply Z.mul_pos_pos; apply Z.pow_pos_nonneg; lia).
  pose proof (sum_fraction a b Ha Hb Fa Fb) as Sum. fold N D in Sum.
  pose proof (Bplus_correct prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b) Ia Ib) as C.
  set (z := Bplus prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b)) in *.
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE in C.
  rewrite Sum in C.
  assert (Pd : (0 < IZR D)%R) by (apply IZR_lt; lia).
  assert (SgN : Rcompare (IZR N / IZR D) 0 = Z.compare N 0).
  { rewrite <- (Rcompare_mult_r (IZR D)) by exact Pd.
    replace (IZR N / IZR D * IZR D)%R with (IZR N) by (field; lra). rewrite Rmult_0_l.
    apply Rcompare_IZR. }
  unfold nearest. simpl.
  destruct (Z.eqb_spec N 0) as [N0|N0].
  - (* An exact zero: of the sign of two -0.0, else +0.0. *)
    rewrite N0 in C, SgN. replace (IZR 0 / IZR D)%R with 0%R in C by (simpl; field; lra).
    rewrite round_0 in C by apply valid_rnd_N. rewrite Rabs_R0, Rlt_bool_true in C by apply bpow_pos.
    destruct C as [Bz [Fz Sz]].
    rewrite Rcompare_Eq in Sz by reflexivity.
    rewrite (zero_bits z Fz Bz), Sz, Sa, Sb. unfold zero_of.
    destruct (range_split a Ha) as [A|A], (range_split b Hb) as [B|B]; rewrite A, B; reflexivity.
  - destruct (Rlt_bool_spec (Rabs (round radix2 fexp ZnearestE (IZR N / IZR D))) (bpow radix2 emax)) as [Lt|Ge].
    + rewrite Rlt_bool_true in C by exact Lt. destruct C as [Bz [Fz Sz]]. rewrite SgN in Sz.
      apply round_fraction_bits; [exact HD|exact N0|exact Fz|exact Bz|].
      rewrite Sz. destruct (Z.compare_spec N 0); [lia| |]; symmetry; [apply Z.ltb_lt|apply Z.ltb_ge]; lia.
    + rewrite Rlt_bool_false in C by exact Ge. destruct C as [Bz Seq].
      pose proof (round_fraction_nearest N D HD N0) as T. simpl in T.
      rewrite Rlt_bool_false in T by exact Ge. rewrite T.
      (* An overflow is an infinity of the sign of both operands. *)
      assert (Zinf : z = @B754_infinity prec emax (Bsign prec emax (of_bits a))).
      { apply B2FF_inj. rewrite Bz. simpl. reflexivity. }
      rewrite Zinf, infinity_bits. unfold infinity_of.
      assert (Neg : Bsign prec emax (of_bits a) = Z.ltb N 0).
      { pose proof (sign_B2R _ Ia) as Ra. pose proof (sign_B2R _ Ib) as Rb. rewrite <- Seq in Rb.
        destruct (Bsign prec emax (of_bits a)).
        - assert ((IZR N / IZR D <= 0)%R) by (rewrite <- Sum; lra).
          symmetry. apply Z.ltb_lt.
          destruct (Z.compare_spec N 0) as [E|E|E]; [lia|lia|].
          exfalso. assert ((0 < IZR N / IZR D)%R) by (apply Rdiv_lt_0_compat; [apply IZR_lt; lia|exact Pd]). lra.
        - assert ((0 <= IZR N / IZR D)%R) by (rewrite <- Sum; lra).
          symmetry. apply Z.ltb_ge.
          destruct (Z.compare_spec N 0) as [E|E|E]; [lia| |lia].
          exfalso. assert ((IZR N / IZR D < 0)%R).
          { apply Rmult_lt_reg_r with (IZR D); [lra|]. replace (IZR N / IZR D * IZR D)%R with (IZR N) by (field; lra).
            rewrite Rmult_0_l. apply IZR_lt. lia. }
          lra. }
      rewrite Neg. destruct (Z.ltb N 0); unfold Gives; lia.
Qed.

Ltac inf_finite :=
  match goal with
  | [ FinOf : forall c, _ -> _ -> is_finite _ _ (of_bits c) = true, Cb : class_of ?b = _,
      Hb : 0 <= ?b < _, Ha : 0 <= ?a < _, Ia : of_bits ?a = _ |- _ ] =>
      let Fb := fresh "Fb" in
      assert (Fb := FinOf b Hb ltac:(rewrite Cb; reflexivity));
      transitivity (bits_of_binary_float mw ew (of_bits a)); [|apply bits_of_of_bits; exact Ha];
      f_equal; unfold Bplus; rewrite Ia; destruct (of_bits b); try discriminate; reflexivity
  end.

Ltac finite_left :=
  match goal with
  | [ FinOf : forall c, _ -> _ -> is_finite _ _ (of_bits c) = true, Ca : class_of ?a = _,
      Ha : 0 <= ?a < _, Hb : 0 <= ?b < _,
      NaN : is_nan _ _ _ = true -> _ |- Gives (match class_of ?b with _ => _ end) _ ] =>
      let Fa := fresh "Fa" in
      let Cb := fresh "Cb" in
      assert (Fa := FinOf a Ha ltac:(rewrite Ca; reflexivity));
      destruct (class_of b) eqn:Cb;
      [ apply NaN; unfold Bplus; rewrite (B2BSN_nan _ (of_bits_nan b Hb Cb));
        destruct (of_bits a); try discriminate; reflexivity
      | let Ib := fresh "Ib" in
        assert (Ib := of_bits_infinity b Hb Cb);
        transitivity (bits_of_binary_float mw ew (of_bits b)); [|apply bits_of_of_bits; exact Hb];
        f_equal; unfold Bplus; rewrite Ib; destruct (of_bits a); try discriminate; reflexivity
      | .. ];
      apply sum_finite_spec; try assumption; apply class_finite; try lia; rewrite ?Ca, ?Cb; reflexivity
  end.

Theorem sum_outcome_spec nan a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) ->
  Gives (sum_outcome a b)
    (bits_of_binary_float mw ew (Bplus prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b))).
Proof.
  intros Ha Hb.
  assert (NaN : is_nan prec emax (Bplus prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b)) = true ->
                class_of (bits_of_binary_float mw ew (Bplus prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b))) = CNan)
    by apply nan_class.
  assert (FinOf : forall c, 0 <= c < 2 ^ (mw + ew + 1) -> finite_class (class_of c) = true ->
                  is_finite prec emax (of_bits c) = true)
    by (intros c Hc Cc; exact (proj1 (of_bits_finite c Hc (class_finite c ltac:(lia) Cc)))).
  unfold sum_outcome.
  destruct (class_of a) eqn:Ca.
  - apply NaN. unfold Bplus. rewrite (B2BSN_nan _ (of_bits_nan a Ha Ca)). reflexivity.
  - assert (Ia := of_bits_infinity a Ha Ca).
    destruct (class_of b) eqn:Cb.
    + apply NaN. unfold Bplus. rewrite (B2BSN_nan _ (of_bits_nan b Hb Cb)), Ia. reflexivity.
    + assert (Ib := of_bits_infinity b Hb Cb).
      unfold sign_xor.
      destruct (range_split a Ha) as [Sa|Sa], (range_split b Hb) as [Sb|Sb];
        rewrite Sa, Sb; rewrite Sa in Ia; rewrite Sb in Ib.
      * transitivity (bits_of_binary_float mw ew (of_bits a)); [|apply bits_of_of_bits; exact Ha].
        f_equal. unfold Bplus. rewrite Ia, Ib. reflexivity.
      * apply NaN. unfold Bplus. rewrite Ia, Ib. reflexivity.
      * apply NaN. unfold Bplus. rewrite Ia, Ib. reflexivity.
      * transitivity (bits_of_binary_float mw ew (of_bits a)); [|apply bits_of_of_bits; exact Ha].
        f_equal. unfold Bplus. rewrite Ia, Ib. reflexivity.
    + inf_finite.
    + inf_finite.
    + inf_finite.
  - finite_left.
  - finite_left.
  - finite_left.
Qed.

(** ** The product *)

Definition product_outcome (a b : Z) : Outcome :=
  let sign := sign_xor a b in
  match class_of a with
  | CNan => Nan
  | CInfinite =>
      match class_of b with
      | CNan => Nan
      | CZero => Nan
      | _ => Bits (infinity_of sign)
      end
  | CZero =>
      match class_of b with
      | CNan => Nan
      | CInfinite => Nan
      | _ => Bits (zero_of sign)
      end
  | _ =>
      match class_of b with
      | CNan => Nan
      | CInfinite => Bits (infinity_of sign)
      | _ => nearest sign (value_top a * value_top b) (value_bottom a * value_bottom b)
      end
  end.

(** The sign bit of the bits a float decodes from is its sign, as 0 or 1. *)
Lemma sign_of a :
  0 <= a < 2 ^ (mw + ew + 1) -> sign_bit a = if negb (Z.eqb (sign_bit a) 0) then 1 else 0.
Proof. exact (sign_of_bool a). Qed.

Lemma xor_bits a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) ->
  sign_xor a b = if xorb (negb (Z.eqb (sign_bit a) 0)) (negb (Z.eqb (sign_bit b) 0)) then 1 else 0.
Proof.
  intros Ha Hb. unfold sign_xor.
  destruct (range_split a Ha) as [A|A], (range_split b Hb) as [B|B]; rewrite A, B; reflexivity.
Qed.

(** Bits of the class of a zero decode to a zero, and those of a number
    that is no zero to a number whose value is no zero. *)
Lemma of_bits_zero b :
  0 <= b < 2 ^ (mw + ew + 1) -> class_of b = CZero ->
  of_bits b = @B754_zero prec emax (negb (Z.eqb (sign_bit b) 0)).
Proof.
  intros Hb C. unfold class_of in C.
  destruct (Z.eqb_spec (exponent_field b) 0) as [E0|E0];
    [|destruct (Z.leb exponent_top (exponent_field b)); [destruct (Z.eqb _ 0)|]; discriminate].
  destruct (Z.eqb_spec (fraction_field b) 0) as [F0|F0]; [|discriminate].
  apply B2FF_inj. unfold binary_float_of_bits. rewrite B2FF_FF2B.
  unfold binary_float_of_bits_aux, split_bits.
  rewrite sign_bit_split by exact Hb. rewrite <- (exponent_field_split b) by lia.
  fold (fraction_field b). rewrite E0, F0. reflexivity.
Qed.

Lemma value_nonzero b :
  0 <= b < 2 ^ (mw + ew + 1) -> (class_of b = CSubnormal \/ class_of b = CNormal) ->
  value_top b <> 0 /\ (value_top b < 0 <-> sign_bit b = 1).
Proof.
  intros Hb C.
  assert (Sig : 0 < significand b).
  { unfold class_of in C. unfold significand.
    destruct (fields_bound b ltac:(lia)) as [_ Fr].
    destruct (Z.eqb_spec (exponent_field b) 0).
    - destruct (Z.eqb_spec (fraction_field b) 0); [destruct C; discriminate|lia].
    - lia. }
  assert (P : 0 < 2 ^ Z.max 0 (scale b - point)) by (apply Z.pow_pos_nonneg; lia).
  unfold value_top. destruct (range_split b Hb) as [S|S]; rewrite S; simpl; split; nia.
Qed.

Lemma of_bits_number b :
  0 <= b < 2 ^ (mw + ew + 1) -> (class_of b = CSubnormal \/ class_of b = CNormal) ->
  exists s m e H, B2BSN prec emax (of_bits b) = BinarySingleNaN.B754_finite s m e H.
Proof.
  intros Hb C.
  assert (Fin : Finite b) by (apply class_finite; [lia|destruct C as [C|C]; rewrite C; reflexivity]).
  destruct (of_bits_finite b Hb Fin) as [F _].
  pose proof (value_B2R b Hb Fin) as V.
  destruct (value_nonzero b Hb C) as [NZ _].
  destruct (of_bits b) as [s|s|s pl H|s m e H] eqn:E; try discriminate.
  - exfalso. simpl in V. symmetry in V.
    assert (0 < value_bottom b) by (apply Z.pow_pos_nonneg; lia).
    apply Rmult_integral in V as [V|V]; [apply eq_IZR in V; lia|].
    apply Rinv_neq_0_compat in V; [lra|apply not_0_IZR; lia].
  - exists s, m, e, H. reflexivity.
Qed.

(** The product of the values of two finite floats is the fraction
    [product_outcome] rounds. *)
Lemma product_fraction a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) -> Finite a -> Finite b ->
  (B2R (of_bits a) * B2R (of_bits b) =
    IZR (value_top a * value_top b) / IZR (value_bottom a * value_bottom b))%R.
Proof.
  intros Ha Hb Fa Fb. rewrite !value_B2R by assumption.
  assert (0 < value_bottom a) by (apply Z.pow_pos_nonneg; lia).
  assert (0 < value_bottom b) by (apply Z.pow_pos_nonneg; lia).
  rewrite !mult_IZR. field. split; apply not_0_IZR; lia.
Qed.

Lemma value_zero b :
  0 <= b < 2 ^ (mw + ew + 1) -> class_of b = CZero -> value_top b = 0.
Proof.
  intros Hb C. unfold class_of in C. unfold value_top, significand.
  destruct (Z.eqb_spec (exponent_field b) 0) as [E0|E0];
    [|destruct (Z.leb exponent_top (exponent_field b)); [destruct (Z.eqb _ 0)|]; discriminate].
  destruct (Z.eqb_spec (fraction_field b) 0) as [F0|F0]; [|discriminate].
  rewrite F0. simpl. destruct (Z.eqb (sign_bit b) 0); reflexivity.
Qed.

Lemma finite_not_nan f : is_finite prec emax f = true -> is_nan prec emax f = false.
Proof. destruct f; easy. Qed.

(** Of two finite operands, the first no zero, the bits of Flocq's product
    are [nearest] of the exact product. *)
Lemma product_finite_spec nan a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) ->
  (class_of a = CSubnormal \/ class_of a = CNormal) ->
  (class_of b = CZero \/ class_of b = CSubnormal \/ class_of b = CNormal) ->
  Gives (nearest (sign_xor a b) (value_top a * value_top b) (value_bottom a * value_bottom b))
    (bits_of_binary_float mw ew (Bmult prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b))).
Proof.
  intros Ha Hb Ca Cb.
  assert (Fa : Finite a) by (apply class_finite; [lia|destruct Ca as [C|C]; rewrite C; reflexivity]).
  assert (Fb : Finite b) by (apply class_finite; [lia|destruct Cb as [C|[C|C]]; rewrite C; reflexivity]).
  destruct (of_bits_finite a Ha Fa) as [Ia Sa]. destruct (of_bits_finite b Hb Fb) as [Ib Sb].
  set (N := value_top a * value_top b). set (D := value_bottom a * value_bottom b).
  assert (HD : 0 < D) by (unfold D; apply Z.mul_pos_pos; apply Z.pow_pos_nonneg; lia).
  pose proof (product_fraction a b Ha Hb Fa Fb) as Prod. fold N D in Prod.
  pose proof (Bmult_correct prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b)) as C.
  set (z := Bmult prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b)) in *.
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE in C.
  rewrite Prod, Ia, Ib in C. simpl andb in C.
  assert (Pd : (0 < IZR D)%R) by (apply IZR_lt; lia).
  assert (Xs : xorb (Bsign prec emax (of_bits a)) (Bsign prec emax (of_bits b)) =
               (if Z.eqb (sign_xor a b) 0 then false else true)).
  { rewrite Sa, Sb, (xor_bits a b Ha Hb).
    destruct (xorb (negb (sign_bit a =? 0)) (negb (sign_bit b =? 0))); reflexivity. }
  unfold nearest. simpl.
  destruct (Z.eqb_spec N 0) as [N0|N0].
  - rewrite N0 in C. replace (IZR 0 / IZR D)%R with 0%R in C by (simpl; field; lra).
    rewrite round_0 in C by apply valid_rnd_N. rewrite Rabs_R0, Rlt_bool_true in C by apply bpow_pos.
    destruct C as [Bz [Fz Sz]].
    specialize (Sz (finite_not_nan z Fz)).
    rewrite (zero_bits z Fz Bz), Sz, Xs. unfold zero_of.
    destruct (range_split a Ha) as [A|A], (range_split b Hb) as [B|B];
      unfold sign_xor; rewrite A, B; reflexivity.
  - (* Both are no zero, and the sign of the product is the xor. *)
    assert (Cb' : class_of b = CSubnormal \/ class_of b = CNormal).
    { destruct Cb as [Z0|Cb]; [|exact Cb]. exfalso. apply N0. unfold N. rewrite (value_zero b Hb Z0). lia. }
    assert (Sgn : forall c, 0 <= c < 2 ^ (mw + ew + 1) -> (class_of c = CSubnormal \/ class_of c = CNormal) ->
              (sign_bit c = 0 /\ 0 < value_top c) \/ (sign_bit c = 1 /\ value_top c < 0)).
    { intros c Hc Cc. destruct (value_nonzero c Hc Cc) as [Nc Lc].
      destruct (range_split c Hc) as [S|S]; [left|right]; split; try exact S.
      - destruct (Z_lt_le_dec (value_top c) 0) as [X|X]; [apply Lc in X; lia|lia].
      - apply Lc. exact S. }
    assert (Neg : (if Z.eqb (sign_xor a b) 0 then false else true) = Z.ltb N 0).
    { unfold sign_xor, N.
      destruct (Sgn a Ha Ca) as [[A PA]|[A PA]], (Sgn b Hb Cb') as [[B PB]|[B PB]]; rewrite A, B; simpl;
        symmetry; [apply Z.ltb_ge|apply Z.ltb_lt|apply Z.ltb_lt|apply Z.ltb_ge]; nia. }
    destruct (Rlt_bool_spec (Rabs (round radix2 fexp ZnearestE (IZR N / IZR D))) (bpow radix2 emax)) as [Lt|Ge].
    + rewrite Rlt_bool_true in C by exact Lt. destruct C as [Bz [Fz Sz]].
      specialize (Sz (finite_not_nan z Fz)).
      apply round_fraction_bits; [exact HD|exact N0|exact Fz|exact Bz|]. rewrite Sz, Xs. exact Neg.
    + rewrite Rlt_bool_false in C by exact Ge.
      pose proof (round_fraction_nearest N D HD N0) as T. simpl in T.
      rewrite Rlt_bool_false in T by exact Ge. rewrite T.
      assert (Zinf : z = @B754_infinity prec emax (xorb (Bsign prec emax (of_bits a)) (Bsign prec emax (of_bits b)))).
      { apply B2FF_inj. rewrite C. reflexivity. }
      rewrite Zinf, infinity_bits, Xs, Neg. unfold infinity_of.
      destruct (Z.ltb N 0); unfold Gives; lia.
Qed.

(** The sign of the float bits of no NaN decode to. *)
Lemma sign_of_bits c :
  0 <= c < 2 ^ (mw + ew + 1) -> class_of c <> CNan ->
  BinarySingleNaN.Bsign (B2BSN prec emax (of_bits c)) = negb (Z.eqb (sign_bit c) 0).
Proof.
  intros Hc Cc. destruct (class_of c) eqn:C; try contradiction.
  1: rewrite (of_bits_infinity c Hc C); reflexivity.
  all: assert (Fin : Finite c) by (apply class_finite; [lia|rewrite C; reflexivity]).
  all: destruct (of_bits_finite c Hc Fin) as [F S].
  all: rewrite Bsign_B2BSN by (apply finite_not_nan; exact F); exact S.
Qed.

Lemma infinity_sign a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) ->
  infinity_of (sign_xor a b) =
    infinity_of (if xorb (negb (Z.eqb (sign_bit a) 0)) (negb (Z.eqb (sign_bit b) 0)) then 1 else 0).
Proof. intros. rewrite xor_bits by assumption. reflexivity. Qed.

Lemma zero_sign a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) ->
  zero_of (sign_xor a b) =
    bits_of_binary_float mw ew (@B754_zero prec emax (xorb (negb (Z.eqb (sign_bit a) 0)) (negb (Z.eqb (sign_bit b) 0)))).
Proof.
  intros. rewrite xor_bits by assumption. simpl. unfold join_bits, zero_of.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite sign_place_split.
  destruct (xorb _ _); lia.
Qed.

(** The shape of the float that bits of no NaN decode to, at the level of
    the floats with one NaN, as its class says. *)
Lemma shape_of c :
  0 <= c < 2 ^ (mw + ew + 1) ->
  match class_of c with
  | CNan => B2BSN prec emax (of_bits c) = BinarySingleNaN.B754_nan
  | CInfinite => B2BSN prec emax (of_bits c) = BinarySingleNaN.B754_infinity (negb (Z.eqb (sign_bit c) 0))
  | CZero => B2BSN prec emax (of_bits c) = BinarySingleNaN.B754_zero (negb (Z.eqb (sign_bit c) 0))
  | _ => exists m e H, B2BSN prec emax (of_bits c) = BinarySingleNaN.B754_finite (negb (Z.eqb (sign_bit c) 0)) m e H
  end.
Proof.
  intros Hc. destruct (class_of c) eqn:C.
  1: exact (B2BSN_nan _ (of_bits_nan c Hc C)).
  1: rewrite (of_bits_infinity c Hc C); reflexivity.
  1: rewrite (of_bits_zero c Hc C); reflexivity.
  all: destruct (of_bits_number c Hc ltac:(rewrite C; auto)) as [s [m [e [H E]]]].
  all: pose proof (sign_of_bits c Hc ltac:(rewrite C; discriminate)) as S.
  all: rewrite E in S; simpl in S; subst s; exists m, e, H; exact E.
Qed.

Theorem product_outcome_spec nan a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) ->
  Gives (product_outcome a b)
    (bits_of_binary_float mw ew (Bmult prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b))).
Proof.
  intros Ha Hb.
  assert (NaN : is_nan prec emax (Bmult prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b)) = true ->
                class_of (bits_of_binary_float mw ew (Bmult prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b))) = CNan)
    by apply nan_class.
  pose proof (shape_of a Ha) as Pa. pose proof (shape_of b Hb) as Pb.
  unfold product_outcome.
  destruct (class_of a) eqn:Ca; destruct (class_of b) eqn:Cb.
  all: try solve [apply product_finite_spec; auto].
  all: repeat match goal with H : exists _, _ |- _ => destruct H as [? [? [? ?]]] end.
  all: unfold Gives; try apply NaN; unfold Bmult.
  all: repeat match goal with H : B2BSN _ _ (of_bits _) = _ |- _ => rewrite H; clear H end.
  all: simpl BinarySingleNaN.Bmult; simpl BSN2B.
  all: try reflexivity.
  all: first [ rewrite infinity_bits, (infinity_sign a b Ha Hb); reflexivity
             | rewrite (zero_sign a b Ha Hb); reflexivity ].
Qed.

(** ** The quotient *)

Definition quotient_outcome (a b : Z) : Outcome :=
  let sign := sign_xor a b in
  match class_of a with
  | CNan => Nan
  | CInfinite =>
      match class_of b with
      | CNan => Nan
      | CInfinite => Nan
      | _ => Bits (infinity_of sign)
      end
  | CZero =>
      match class_of b with
      | CNan => Nan
      | CZero => Nan
      | _ => Bits (zero_of sign)
      end
  | _ =>
      match class_of b with
      | CNan => Nan
      | CInfinite => Bits (zero_of sign)
      | CZero => Bits (infinity_of sign)
      | _ =>
          let top := value_top a * value_bottom b in
          nearest sign (if Z.eqb (sign_bit b) 0 then top else - top)
            (value_bottom a * Z.abs (value_top b))
      end
  end.

Lemma quotient_finite_spec nan a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) ->
  (class_of a = CSubnormal \/ class_of a = CNormal) ->
  (class_of b = CSubnormal \/ class_of b = CNormal) ->
  Gives (let top := value_top a * value_bottom b in
         nearest (sign_xor a b) (if Z.eqb (sign_bit b) 0 then top else - top)
           (value_bottom a * Z.abs (value_top b)))
    (bits_of_binary_float mw ew (Bdiv prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b))).
Proof.
  intros Ha Hb Ca Cb.
  assert (Fa : Finite a) by (apply class_finite; [lia|destruct Ca as [C|C]; rewrite C; reflexivity]).
  assert (Fb : Finite b) by (apply class_finite; [lia|destruct Cb as [C|C]; rewrite C; reflexivity]).
  destruct (of_bits_finite a Ha Fa) as [Ia Sa]. destruct (of_bits_finite b Hb Fb) as [Ib Sb].
  assert (Sgn : forall c, 0 <= c < 2 ^ (mw + ew + 1) -> (class_of c = CSubnormal \/ class_of c = CNormal) ->
            (sign_bit c = 0 /\ 0 < value_top c) \/ (sign_bit c = 1 /\ value_top c < 0)).
  { intros c Hc Cc. destruct (value_nonzero c Hc Cc) as [Nc Lc].
    destruct (range_split c Hc) as [S|S]; [left|right]; split; try exact S.
    - destruct (Z_lt_le_dec (value_top c) 0) as [X|X]; [apply Lc in X; lia|lia].
    - apply Lc. exact S. }
  set (N := if Z.eqb (sign_bit b) 0 then value_top a * value_bottom b else - (value_top a * value_bottom b)).
  set (D := value_bottom a * Z.abs (value_top b)).
  assert (Pa : 0 < value_bottom a) by (apply Z.pow_pos_nonneg; lia).
  assert (Pb : 0 < value_bottom b) by (apply Z.pow_pos_nonneg; lia).
  destruct (value_nonzero b Hb Cb) as [Nb _]. destruct (value_nonzero a Ha Ca) as [Na _].
  assert (HD : 0 < D) by (unfold D; apply Z.mul_pos_pos; lia).
  assert (Q : (B2R (of_bits a) / B2R (of_bits b) = IZR N / IZR D)%R).
  { rewrite !value_B2R by assumption.
    unfold N, D. destruct (Sgn b Hb Cb) as [[S P]|[S P]]; rewrite S; simpl.
    - rewrite Z.abs_eq by lia. rewrite !mult_IZR. field.
      repeat split; apply not_0_IZR; lia.
    - rewrite Z.abs_neq by lia. rewrite opp_IZR, !mult_IZR, opp_IZR. field.
      repeat split; apply not_0_IZR; lia. }
  assert (Y : B2R (of_bits b) <> 0%R).
  { rewrite value_B2R by assumption. intros E.
    apply Rmult_integral in E as [E|E]; [apply eq_IZR in E; lia|].
    apply Rinv_neq_0_compat in E; [lra|apply not_0_IZR; lia]. }
  pose proof (Bdiv_correct prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b) Y) as C.
  set (z := Bdiv prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b)) in *.
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE in C.
  rewrite Q, Ia in C.
  assert (Xs : xorb (Bsign prec emax (of_bits a)) (Bsign prec emax (of_bits b)) =
               (if Z.eqb (sign_xor a b) 0 then false else true)).
  { rewrite Sa, Sb, (xor_bits a b Ha Hb).
    destruct (xorb (negb (sign_bit a =? 0)) (negb (sign_bit b =? 0))); reflexivity. }
  assert (N0 : N <> 0) by (unfold N; destruct (Z.eqb (sign_bit b) 0); nia).
  assert (Neg : (if Z.eqb (sign_xor a b) 0 then false else true) = Z.ltb N 0).
  { unfold sign_xor, N.
    destruct (Sgn a Ha Ca) as [[A PA]|[A PA]], (Sgn b Hb Cb) as [[B PB]|[B PB]]; rewrite A, B; simpl;
      symmetry; [apply Z.ltb_ge|apply Z.ltb_lt|apply Z.ltb_lt|apply Z.ltb_ge]; nia. }
  cbv zeta. unfold nearest. fold N D. rewrite (proj2 (Z.eqb_neq N 0) N0).
  destruct (Rlt_bool_spec (Rabs (round radix2 fexp ZnearestE (IZR N / IZR D))) (bpow radix2 emax)) as [Lt|Ge].
  - rewrite Rlt_bool_true in C by exact Lt. destruct C as [Bz [Fz Sz]].
    specialize (Sz (finite_not_nan z Fz)).
    apply round_fraction_bits; [exact HD|exact N0|exact Fz|exact Bz|]. rewrite Sz, Xs. exact Neg.
  - rewrite Rlt_bool_false in C by exact Ge.
    pose proof (round_fraction_nearest N D HD N0) as T. simpl in T.
    rewrite Rlt_bool_false in T by exact Ge. rewrite T.
    assert (Zinf : z = @B754_infinity prec emax (xorb (Bsign prec emax (of_bits a)) (Bsign prec emax (of_bits b)))).
    { apply B2FF_inj. rewrite C. reflexivity. }
    rewrite Zinf, infinity_bits, Xs, Neg. unfold infinity_of, Gives.
    destruct (Z.ltb N 0); lia.
Qed.

Theorem quotient_outcome_spec nan a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) ->
  Gives (quotient_outcome a b)
    (bits_of_binary_float mw ew (Bdiv prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b))).
Proof.
  intros Ha Hb.
  assert (NaN : is_nan prec emax (Bdiv prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b)) = true ->
                class_of (bits_of_binary_float mw ew (Bdiv prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b))) = CNan)
    by apply nan_class.
  pose proof (shape_of a Ha) as Pa. pose proof (shape_of b Hb) as Pb.
  unfold quotient_outcome.
  destruct (class_of a) eqn:Ca; destruct (class_of b) eqn:Cb.
  all: try solve [apply quotient_finite_spec; auto].
  all: repeat match goal with H : exists _, _ |- _ => destruct H as [? [? [? ?]]] end.
  all: unfold Gives; try apply NaN; unfold Bdiv.
  all: repeat match goal with H : B2BSN _ _ (of_bits _) = _ |- _ => rewrite H; clear H end.
  all: simpl BinarySingleNaN.Bdiv; simpl BSN2B.
  all: try reflexivity.
  all: first [ rewrite infinity_bits, (infinity_sign a b Ha Hb); reflexivity
             | rewrite (zero_sign a b Ha Hb); reflexivity ].
Qed.

(** ** The difference *)

(** IEEE-754 defines a difference as the sum with the sign of the second
    operand flipped, and [difference_outcome] is that: the bits of Flocq's
    sum of the first float and the one the flipped bits decode to. *)
Theorem difference_outcome_spec nan a b :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) ->
  Gives (difference_outcome a b)
    (bits_of_binary_float mw ew (Bplus prec emax Hprec Hmax nan BinarySingleNaN.mode_NE
      (of_bits a) (of_bits ((b + sign_place) mod 2 ^ (mw + ew + 1))))).
Proof.
  intros Ha Hb. unfold difference_outcome. apply sum_outcome_spec; [exact Ha|].
  apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

(** ** The fused multiply-add *)

Definition fused_outcome (a b c : Z) : Outcome :=
  let sign := sign_xor a b in
  let product :=
    match class_of a with
    | CNan => Nan
    | CInfinite =>
        match class_of b with CNan => Nan | CZero => Nan | _ => Bits (infinity_of sign) end
    | CZero =>
        match class_of b with CNan => Nan | CInfinite => Nan | _ => Bits 0 end
    | _ =>
        match class_of b with CNan => Nan | CInfinite => Bits (infinity_of sign) | _ => Bits 0 end
    end in
  match product with
  | Nan => Nan
  | Bits made =>
      match class_of c with
      | CNan => Nan
      | _ =>
          match class_of made with
          | CInfinite => sum_outcome made c
          | _ =>
              match class_of c with
              | CInfinite => Bits c
              | _ =>
                  nearest (sign * sign_bit c)
                    (value_top a * value_top b * value_bottom c + value_top c * (value_bottom a * value_bottom b))
                    (value_bottom a * value_bottom b * value_bottom c)
              end
          end
      end
  end.

Lemma infinity_fields sg :
  (sg = 0 \/ sg = 1) -> class_of (infinity_of sg) = CInfinite /\ sign_bit (infinity_of sg) = sg /\
  0 <= infinity_of sg < 2 ^ (mw + ew + 1).
Proof.
  intros Hs. pose proof top_below as T. pose proof sign_place_split as SP.
  assert (2 <= 2 ^ ew) by (apply (Z.pow_le_mono_r 2 1 ew); lia).
  destruct (fields_of sg (exponent_top * 2 ^ mw) Hs ltac:(unfold exponent_top in *; nia)) as [Sg [Ex Fr]].
  unfold infinity_of. split; [|split; [exact Sg|]].
  - unfold class_of. rewrite Ex, Fr. rewrite Z.div_mul by lia. rewrite Z.mod_mul by lia.
    unfold exponent_top. rewrite (proj2 (Z.eqb_neq (2 ^ ew - 1) 0)) by lia. rewrite Z.leb_refl. reflexivity.
  - rewrite !Z.pow_add_r by lia. rewrite SP in T. unfold exponent_top in *. split; nia.
Qed.

Lemma zero_class : class_of 0 = CZero.
Proof. reflexivity. Qed.

Lemma fused_finite_spec nan a b c :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) -> 0 <= c < 2 ^ (mw + ew + 1) ->
  Finite a -> Finite b -> Finite c ->
  Gives (nearest (sign_xor a b * sign_bit c)
           (value_top a * value_top b * value_bottom c + value_top c * (value_bottom a * value_bottom b))
           (value_bottom a * value_bottom b * value_bottom c))
    (bits_of_binary_float mw ew (Bfma prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b) (of_bits c))).
Proof.
  intros Ha Hb Hc Fa Fb Fc.
  destruct (of_bits_finite a Ha Fa) as [Ia Sa]. destruct (of_bits_finite b Hb Fb) as [Ib Sb].
  destruct (of_bits_finite c Hc Fc) as [Ic Sc].
  set (N := value_top a * value_top b * value_bottom c + value_top c * (value_bottom a * value_bottom b)).
  set (D := value_bottom a * value_bottom b * value_bottom c).
  assert (Pa : 0 < value_bottom a) by (apply Z.pow_pos_nonneg; lia).
  assert (Pb : 0 < value_bottom b) by (apply Z.pow_pos_nonneg; lia).
  assert (Pc : 0 < value_bottom c) by (apply Z.pow_pos_nonneg; lia).
  assert (HD : 0 < D) by (unfold D; apply Z.mul_pos_pos; [apply Z.mul_pos_pos|]; lia).
  assert (Res : (B2R (of_bits a) * B2R (of_bits b) + B2R (of_bits c) = IZR N / IZR D)%R).
  { rewrite !value_B2R by assumption. unfold N, D. rewrite plus_IZR, !mult_IZR. field.
    repeat split; apply not_0_IZR; lia. }
  pose proof (Bfma_correct prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b) (of_bits c) Ia Ib Ic) as C.
  set (z := Bfma prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b) (of_bits c)) in *.
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE in C.
  simpl in C. rewrite Res in C.
  assert (Pd : (0 < IZR D)%R) by (apply IZR_lt; lia).
  assert (SgN : Rcompare (IZR N / IZR D) 0 = Z.compare N 0).
  { rewrite <- (Rcompare_mult_r (IZR D)) by exact Pd.
    replace (IZR N / IZR D * IZR D)%R with (IZR N) by (field; lra). rewrite Rmult_0_l.
    apply Rcompare_IZR. }
  unfold nearest.
  destruct (Z.eqb_spec N 0) as [N0|N0].
  - rewrite N0 in C, SgN. replace (IZR 0 / IZR D)%R with 0%R in C by (simpl; field; lra).
    rewrite round_0 in C by apply valid_rnd_N. rewrite Rabs_R0, Rlt_bool_true in C by apply bpow_pos.
    destruct C as [Bz [Fz Sz]]. rewrite Rcompare_Eq in Sz by reflexivity.
    unfold Gives. rewrite (zero_bits z Fz Bz), Sz. unfold Bfma_szero, BinarySingleNaN.Bfma_szero.
    rewrite !Bsign_B2BSN by (apply finite_not_nan; assumption). rewrite Sa, Sb, Sc.
    unfold zero_of, sign_xor.
    destruct (range_split a Ha) as [A|A], (range_split b Hb) as [B|B], (range_split c Hc) as [Q|Q];
      rewrite A, B, Q; reflexivity.
  - destruct (Rlt_bool_spec (Rabs (round radix2 fexp ZnearestE (IZR N / IZR D))) (bpow radix2 emax)) as [Lt|Ge].
    + rewrite Rlt_bool_true in C by exact Lt. destruct C as [Bz [Fz Sz]]. rewrite SgN in Sz.
      apply round_fraction_bits; [exact HD|exact N0|exact Fz|exact Bz|].
      rewrite Sz. destruct (Z.compare_spec N 0); [lia| |]; symmetry; [apply Z.ltb_lt|apply Z.ltb_ge]; lia.
    + rewrite Rlt_bool_false in C by exact Ge.
      pose proof (round_fraction_nearest N D HD N0) as T. simpl in T.
      rewrite Rlt_bool_false in T by exact Ge. unfold Gives. rewrite T.
      assert (Neg : Rlt_bool (IZR N / IZR D) 0 = Z.ltb N 0).
      { destruct (Z.ltb_spec N 0) as [L|L].
        - apply Rlt_bool_true. apply Rmult_lt_reg_r with (IZR D); [lra|].
          replace (IZR N / IZR D * IZR D)%R with (IZR N) by (field; lra). rewrite Rmult_0_l. apply IZR_lt. lia.
        - apply Rlt_bool_false. unfold Rdiv. apply Rmult_le_pos; [apply IZR_le; lia|].
          apply Rlt_le, Rinv_0_lt_compat. lra. }
      assert (Zinf : z = @B754_infinity prec emax (Rlt_bool (IZR N / IZR D) 0)).
      { apply B2FF_inj. rewrite C. reflexivity. }
      rewrite Zinf, infinity_bits, Neg. unfold infinity_of. destruct (Z.ltb N 0); lia.
Qed.

(** Bits of the class of an infinity are those of the infinity of their
    sign. *)
Lemma infinity_of_bits c :
  0 <= c < 2 ^ (mw + ew + 1) -> class_of c = CInfinite -> c = infinity_of (sign_bit c).
Proof.
  intros Hc C. rewrite <- (bits_of_of_bits c Hc) at 1. rewrite (of_bits_infinity c Hc C), infinity_bits.
  destruct (range_split c Hc) as [S|S]; rewrite S; reflexivity.
Qed.

Theorem fused_outcome_spec nan a b c :
  0 <= a < 2 ^ (mw + ew + 1) -> 0 <= b < 2 ^ (mw + ew + 1) -> 0 <= c < 2 ^ (mw + ew + 1) ->
  Gives (fused_outcome a b c)
    (bits_of_binary_float mw ew (Bfma prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b) (of_bits c))).
Proof.
  intros Ha Hb Hc.
  assert (NaN : is_nan prec emax (Bfma prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b) (of_bits c)) = true ->
                class_of (bits_of_binary_float mw ew (Bfma prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a) (of_bits b) (of_bits c))) = CNan)
    by apply nan_class.
  pose proof (shape_of a Ha) as Pa. pose proof (shape_of b Hb) as Pb. pose proof (shape_of c Hc) as Pc.
  assert (Sx : (sign_xor a b = 0 \/ sign_xor a b = 1)) by (unfold sign_xor; pose proof (Z.mod_pos_bound (sign_bit a + sign_bit b) 2 ltac:(lia)); lia).
  destruct (infinity_fields (sign_xor a b) Sx) as [IC [IS IR]].
  unfold fused_outcome.
  destruct (class_of a) eqn:Ca; destruct (class_of b) eqn:Cb; cbv beta iota zeta;
    rewrite ?IC, ?zero_class; destruct (class_of c) eqn:Cc; cbv beta iota zeta.
  all: try solve [apply fused_finite_spec; try assumption; apply class_finite; try lia; rewrite ?Ca, ?Cb, ?Cc; reflexivity].
  (* The infinite products: the sum of the infinity with [c]. *)
  all: try (unfold sum_outcome; rewrite IC, Cc; cbv beta iota zeta).
  all: try (assert (Ec := infinity_of_bits c Hc Cc)).
  all: repeat match goal with H : exists _, _ |- _ => destruct H as [? [? [? ?]]] end.
  all: unfold Gives; try apply NaN; unfold Bfma.
  all: repeat match goal with H : B2BSN _ _ (of_bits _) = _ |- _ => rewrite H; clear H end.
  all: unfold sign_xor in *; rewrite ?IS in *.
  all: destruct (range_split a Ha) as [A|A], (range_split b Hb) as [B|B], (range_split c Hc) as [Q|Q];
    rewrite ?A, ?B, ?Q in *; simpl BinarySingleNaN.Bfma; simpl BSN2B; cbv beta iota zeta in *.
  all: try reflexivity.
  all: try (rewrite infinity_bits; reflexivity).
  all: try (rewrite Ec, infinity_bits; reflexivity).
  all: try (rewrite <- (bits_of_of_bits c Hc), shape_c; reflexivity).
  all: cbn - [bits_of_binary_float infinity_of class_of sign_place exponent_top build_nan].
  all: try (apply nan_class; reflexivity).
  all: try (rewrite infinity_bits; reflexivity).
Qed.

(** ** The square root *)

Fixpoint isqrt (k : nat) (x : Z) : Z :=
  match k with
  | O => 0
  | S k1 =>
      let twice := 2 * isqrt k1 (x / 4) in
      twice + below ((twice + 1) * (twice + 1)) (x + 1)
  end.

Definition root_bits (a : Z) : Z :=
  let p := mw + 1 in
  let M := significand a in
  let E := scale a - point in
  let most := Z.max 0 (2 * p - length_of M) in
  let t := Z.max 0 (most - (E - most) mod 2) in
  let X := M * 2 ^ t in
  let q := isqrt (Z.to_nat p) X in
  let kept := q + below q (Z.max 0 (X - q * q)) in
  let f := (E - t) / 2 in
  Z.abs (f + point - 1) * 2 ^ mw + kept.

Definition root_outcome (a : Z) : Outcome :=
  match class_of a with
  | CNan => Nan
  | CZero => Bits a
  | _ =>
      if Z.eqb (sign_bit a) 0 then
        match class_of a with CInfinite => Bits a | _ => Bits (root_bits a) end
      else Nan
  end.

(** [isqrt k x] is the root of [x], below [4 ^ k], rounded down. *)
Lemma isqrt_spec k x :
  0 <= x < 2 ^ (2 * Z.of_nat k) ->
  let q := isqrt k x in 0 <= q /\ q * q <= x < (q + 1) * (q + 1).
Proof.
  revert x. induction k as [|k IH]; intros x Hx q.
  - simpl in Hx. unfold q. simpl. lia.
  - assert (Hk : 2 ^ (2 * Z.of_nat (S k)) = 4 * 2 ^ (2 * Z.of_nat k)).
    { rewrite Nat2Z.inj_succ. replace (2 * Z.succ (Z.of_nat k)) with (2 + 2 * Z.of_nat k) by lia.
      rewrite Z.pow_add_r by lia. reflexivity. }
    assert (Hx4 : 0 <= x / 4 < 2 ^ (2 * Z.of_nat k)) by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]).
    destruct (IH (x / 4) Hx4) as [P [L U]].
    set (r := isqrt k (x / 4)) in *.
    pose proof (Z.div_mod x 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound x 4 ltac:(lia)) as R.
    unfold q. cbn [isqrt]. fold r. unfold below.
    set (y := x / 4) in *.
    assert (Lo : 4 * (r * r) <= x) by lia.
    assert (Hi : x < (2 * r + 2) * (2 * r + 2)) by nia.
    destruct (Z.ltb_spec ((2 * r + 1) * (2 * r + 1)) (x + 1)); split; nia.
Qed.

Lemma scale_pos b : 0 <= b -> 1 <= scale b.
Proof.
  intros Hb. unfold scale. destruct (Z.eqb_spec (exponent_field b) 0); [lia|].
  assert (0 <= exponent_field b); [|lia].
  unfold exponent_field, unsigned_bits. apply Z.div_pos; [|lia].
  apply Z.mod_pos_bound. unfold sign_place. apply Z.pow_pos_nonneg; lia.
Qed.

(** Bits whose exponent field and digits are past the largest finite float
    spell a number past the largest power of the format. *)
Lemma past_largest G kept :
  1 <= G -> 2 ^ mw <= kept <= 2 ^ (mw + 1) ->
  exponent_top * 2 ^ mw <= (G - 1) * 2 ^ mw + kept ->
  (bpow radix2 emax <= IZR kept * bpow radix2 (G - point))%R.
Proof.
  intros HG Hk Over. pose proof emax_point as EP.
  assert (Pt : point = bias + mw) by reflexivity.
  assert (P2 : 2 ^ (mw + 1) = 2 * 2 ^ mw) by (rewrite Z.pow_add_r by lia; lia).
  replace emax with ((emax - (G - point)) + (G - point)) by lia. rewrite bpow_plus.
  apply Rmult_le_compat_r; [apply Rlt_le, bpow_pos|].
  destruct (Z_le_gt_dec G exponent_top) as [Below|Past].
  - assert (Two : exponent_top - G <= 1) by nia.
    rewrite bpow_nonneg by lia. apply IZR_le.
    replace (emax - (G - point)) with (mw + (exponent_top - G)) by lia.
    rewrite Z.pow_add_r by lia.
    assert (exponent_top - G = 0 \/ exponent_top - G = 1) as [Z0|Z1] by lia.
    + rewrite Z0. lia.
    + rewrite Z1. nia.
  - apply Rle_trans with (bpow radix2 mw).
    + apply bpow_le. lia.
    + rewrite bpow_nonneg by lia. apply IZR_le. lia.
Qed.

Lemma sqrt_bpow2 f : sqrt (bpow radix2 (2 * f)) = bpow radix2 f.
Proof.
  replace (2 * f) with (f + f) by lia. rewrite bpow_plus. apply sqrt_square. apply Rlt_le, bpow_pos.
Qed.

(** The root of a finite float above zero: [root_bits] is the bits of
    Flocq's square root. A format whose largest exponent is at least two
    past its precision has room for every root: both formats of the
    library do. *)
Theorem root_bits_spec nan a :
  prec + 2 <= emax ->
  0 <= a < 2 ^ (mw + ew + 1) -> (class_of a = CSubnormal \/ class_of a = CNormal) -> sign_bit a = 0 ->
  bits_of_binary_float mw ew (Bsqrt prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a)) = root_bits a.
Proof.
  intros Hroot Ha Ca Sa.
  assert (Fa : Finite a) by (apply class_finite; [lia|destruct Ca as [C|C]; rewrite C; reflexivity]).
  destruct (of_bits_finite a Ha Fa) as [Ia Sga]. rewrite Sa in Sga. simpl in Sga.
  set (p := mw + 1).
  set (M := significand a). set (E := scale a - point).
  set (most := Z.max 0 (2 * p - length_of M)).
  set (t := Z.max 0 (most - (E - most) mod 2)).
  set (X := M * 2 ^ t).
  set (q := isqrt (Z.to_nat p) X).
  set (kept := q + below q (Z.max 0 (X - q * q))).
  set (f := (E - t) / 2).
  (* The digits of the significand, and the integer X. *)
  assert (Hm : 1 <= M < 2 ^ (mw + 1)).
  { destruct (value_nonzero a Ha Ca) as [NZ _].
    assert (NZ' : M <> 0).
    { intros Z0. apply NZ. unfold value_top. rewrite Sa. simpl. fold M. rewrite Z0. reflexivity. }
    assert (P2 : 2 ^ (mw + 1) = 2 * 2 ^ mw) by (rewrite Z.pow_add_r by lia; lia).
    destruct (fields_bound a ltac:(lia)) as [_ Fr].
    unfold M, significand in *. destruct (Z.eqb (exponent_field a) 0); lia. }
  pose proof (size_bounds M ltac:(lia)) as [Ml Mh]. pose proof (size_pos M ltac:(lia)) as Ms.
  assert (Msz : size M <= p).
  { destruct (Z_le_gt_dec (size M) p) as [|G]; [lia|].
    assert (2 ^ p <= 2 ^ (size M - 1)) by (apply Z.pow_le_mono_r; lia). unfold p in *. lia. }
  assert (Hmost : most = 2 * p - size M) by (unfold most; rewrite length_of_size by lia; lia).
  pose proof (Z.mod_pos_bound (E - most) 2 ltac:(lia)) as Rm.
  assert (Ht : t = most - (E - most) mod 2) by (unfold t; lia).
  assert (Even : E - t = 2 * f).
  { unfold f. rewrite Ht. pose proof (Z.div_mod (E - most) 2 ltac:(lia)) as DM.
    replace (E - (most - (E - most) mod 2)) with (2 * ((E - most) / 2) + 2 * ((E - most) mod 2)) by lia.
    rewrite Z.mul_comm, Z.div_add_l, Z.mul_comm by lia. 
    replace (2 * ((E - most) mod 2) / 2) with ((E - most) mod 2) by (rewrite Z.mul_comm, Z.div_mul; lia). lia. }
  assert (HX : 2 ^ (2 * p - 2) <= X < 2 ^ (2 * p)).
  { unfold X. assert (T : 0 <= t) by lia.
    split.
    - apply Z.le_trans with (2 ^ (size M - 1) * 2 ^ t).
      + rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia.
      + apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg|]; lia.
    - apply Z.lt_le_trans with (2 ^ size M * 2 ^ t).
      + apply Z.mul_lt_mono_pos_r; [apply Z.pow_pos_nonneg|]; lia.
      + rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  destruct (isqrt_spec (Z.to_nat p) X ltac:(rewrite Z2Nat.id by lia; lia)) as [Q0 [QL QU]].
  fold q in Q0, QL, QU.
  assert (Qb : 2 ^ (p - 1) <= q < 2 ^ p).
  { split.
    - destruct (Z_le_gt_dec (2 ^ (p - 1)) q) as [|L]; [lia|].
      assert ((q + 1) * (q + 1) <= 2 ^ (p - 1) * 2 ^ (p - 1)) by nia.
      rewrite <- Z.pow_add_r in H by lia. replace (p - 1 + (p - 1)) with (2 * p - 2) in H by lia. lia.
    - destruct (Z_lt_le_dec q (2 ^ p)) as [|L]; [lia|].
      assert (2 ^ p * 2 ^ p <= q * q) by nia.
      rewrite <- Z.pow_add_r in H by lia. replace (p + p) with (2 * p) in H by lia. lia. }
  (* The value, and its root. *)
  assert (V : B2R (of_bits a) = (IZR M * bpow radix2 E)%R).
  { rewrite value_B2R by assumption. unfold value_top, value_bottom. rewrite Sa. simpl. fold M.
    rewrite bpow_split. unfold E. replace (- (scale a - point)) with (point - scale a) by lia.
    rewrite mult_IZR. field. apply not_0_IZR, Z.pow_nonzero; lia. }
  assert (VX : (IZR M * bpow radix2 E = IZR X * bpow radix2 (2 * f))%R).
  { unfold X. rewrite mult_IZR, <- bpow_nonneg by lia. rewrite Rmult_assoc, <- bpow_plus.
    f_equal. f_equal. lia. }
  set (y := (sqrt (IZR X) * bpow radix2 f)%R).
  assert (Xpos : (0 <= IZR X)%R) by (apply IZR_le; lia).
  assert (Y : sqrt (B2R (of_bits a)) = y).
  { rewrite V, VX. rewrite sqrt_mult by (try exact Xpos; apply Rlt_le, bpow_pos).
    rewrite sqrt_bpow2. reflexivity. }
  assert (SX : (bpow radix2 (p - 1) <= sqrt (IZR X) < bpow radix2 p)%R).
  { split.
    - rewrite <- sqrt_bpow2. apply sqrt_le_1_alt. rewrite bpow_nonneg by lia. apply IZR_le.
      replace (2 * (p - 1)) with (2 * p - 2) by lia. lia.
    - rewrite <- sqrt_bpow2. apply sqrt_lt_1_alt. split; [exact Xpos|].
      rewrite bpow_nonneg by lia. apply IZR_lt. lia. }
  assert (My : mag radix2 y = p + f :> Z).
  { apply mag_unique_pos. unfold y. replace (p + f - 1) with ((p - 1) + f) by lia. rewrite !bpow_plus.
    split; apply Rmult_le_compat_r || apply Rmult_lt_compat_r; try apply bpow_pos;
      try apply Rlt_le, bpow_pos; lra. }
  assert (Bias : bias = emax - 1) by (unfold bias, emax; lia).
  assert (Fge : 1 - point <= f).
  { assert (Sc : 1 <= scale a) by (apply scale_pos; lia).
    unfold point, fraction_bits, prec in *. unfold E in Even. lia. }
  assert (Cy : cexp radix2 fexp y = f).
  { unfold cexp, FLT_exp. rewrite My. unfold prec, emax. rewrite emin_point. unfold p. lia. }
  assert (Sy : scaled_mantissa radix2 fexp y = sqrt (IZR X)).
  { unfold scaled_mantissa. rewrite Cy. unfold y. rewrite Rmult_assoc, <- bpow_plus.
    rewrite Z.add_opp_diag_r. simpl. ring. }
  (* To the nearest: the root of an integer is never a half. *)
  assert (Fl : Zfloor (sqrt (IZR X)) = q).
  { apply Zfloor_imp. split.
    - rewrite <- (sqrt_square (IZR q)) by (apply IZR_le; lia). apply sqrt_le_1_alt.
      rewrite <- mult_IZR. apply IZR_le. lia.
    - rewrite <- (sqrt_square (IZR (q + 1))) by (apply IZR_le; lia). apply sqrt_lt_1_alt.
      split; [exact Xpos|]. rewrite <- mult_IZR. apply IZR_lt. lia. }
  assert (Half : (0 <= IZR q + / 2)%R) by (assert ((0 <= IZR q)%R) by (apply IZR_le; lia); lra).
  assert (Sq : (sqrt ((IZR q + / 2) * (IZR q + / 2)) = IZR q + / 2)%R) by (apply sqrt_square; exact Half).
  assert (Nq : ZnearestE (sqrt (IZR X)) = kept).
  { unfold Znearest. rewrite Fl. unfold kept, below.
    destruct (Z.ltb_spec q (Z.max 0 (X - q * q))) as [Up|Down].
    - (* past the half *)
      assert (G : (IZR q + / 2 < sqrt (IZR X))%R).
      { rewrite <- Sq. apply sqrt_lt_1_alt. split; [nra|].
        assert ((IZR (q * q + q + 1) <= IZR X)%R) by (apply IZR_le; lia).
        rewrite !plus_IZR, mult_IZR in H. nra. }
      rewrite Rcompare_Gt by lra.
      rewrite Zceil_floor_neq; rewrite Fl; [reflexivity|lra].
    - assert (L : (sqrt (IZR X) < IZR q + / 2)%R).
      { rewrite <- Sq. apply sqrt_lt_1_alt. split; [exact Xpos|].
        assert ((IZR X <= IZR (q * q + q))%R) by (apply IZR_le; lia).
        rewrite plus_IZR, mult_IZR in H. nra. }
      rewrite Rcompare_Lt by lra. lia. }
  assert (Rd : round radix2 fexp ZnearestE y = (IZR kept * bpow radix2 f)%R).
  { unfold round, F2R. simpl. rewrite Sy, Nq, Cy. reflexivity. }
  (* Flocq's root of the float. *)
  set (x := of_bits a) in *.
  assert (Shape : exists m e H, x = @B754_finite prec emax false m e H).
  { destruct (of_bits_number a Ha Ca) as [s0 [m [e [H E0]]]].
    pose proof (sign_of_bits a Ha ltac:(destruct Ca as [C|C]; rewrite C; discriminate)) as S0.
    fold x in E0, S0. rewrite E0 in S0. simpl in S0. rewrite Sa in S0. simpl in S0. subst s0.
    destruct x as [s1|s1|s1 pl Hp|s1 m1 e1 H1]; try discriminate.
    simpl in E0. injection E0 as -> -> ->. exists m, e, H1. reflexivity. }
  destruct Shape as [m [e [H Ex]]].
  destruct (Bsqrt_correct prec emax Hprec Hmax nan BinarySingleNaN.mode_NE x) as [Bz [Fz Sz]].
  set (z := Bsqrt prec emax Hprec Hmax nan BinarySingleNaN.mode_NE x) in *.
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE in Bz.
  assert (Bz' : B2R z = (IZR kept * bpow radix2 f)%R) by (rewrite Bz, Y; exact Rd).
  clear Bz. rename Bz' into Bz. rewrite Ex in Fz. simpl in Fz.
  specialize (Sz (finite_not_nan z Fz)). rewrite Sga in Sz.
  (* The bits are below an infinity, and spell the root. *)
  assert (Kb : 2 ^ mw <= kept <= 2 ^ (mw + 1)).
  { unfold kept, below. replace (p - 1) with mw in Qb by (unfold p; lia). unfold p in Qb.
    destruct (Z.ltb _ _); lia. }
  set (G := f + point).
  assert (HG : 1 <= G) by (unfold G; lia).
  assert (Fit : (G - 1) * 2 ^ mw + kept < exponent_top * 2 ^ mw).
  { destruct (Z_lt_le_dec ((G - 1) * 2 ^ mw + kept) (exponent_top * 2 ^ mw)) as [L|Ov]; [exact L|].
    exfalso. pose proof (past_largest G kept HG Kb Ov) as P.
    replace (G - point) with f in P by (unfold G; lia).
    pose proof (abs_B2R_lt_emax prec emax z) as A. rewrite Bz in A.
    rewrite Rabs_pos_eq in A by (apply Rmult_le_pos; [apply IZR_le; lia|apply Rlt_le, bpow_pos]). lra. }
  destruct (encode G kept 0 HG ltac:(lia) ltac:(right; lia) Fit ltac:(lia)) as [R [Fin [Sg VV]]].
  rewrite Z.mul_0_l, Z.add_0_l in R, Fin, Sg, VV.
  assert (RB : root_bits a = (G - 1) * 2 ^ mw + kept).
  { unfold root_bits. fold p M E most t X q kept f. unfold G. rewrite Z.abs_eq by lia. reflexivity. }
  rewrite RB.
  destruct (of_bits_finite _ R Fin) as [F2 S2].
  assert (EQ : z = of_bits ((G - 1) * 2 ^ mw + kept)).
  { apply B2R_Bsign_inj; [exact Fz|exact F2| |].
    - rewrite value_B2R by assumption. rewrite VV, Bz. simpl. replace (G - point) with f by (unfold G; lia). ring.
    - rewrite S2, Sg, Sz. reflexivity. }
  rewrite EQ. apply bits_of_of_bits. exact R.
Qed.

Theorem root_outcome_spec nan a :
  prec + 2 <= emax -> 0 <= a < 2 ^ (mw + ew + 1) ->
  Gives (root_outcome a)
    (bits_of_binary_float mw ew (Bsqrt prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a))).
Proof.
  intros Hroot Ha.
  assert (NaN : is_nan prec emax (Bsqrt prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a)) = true ->
                class_of (bits_of_binary_float mw ew (Bsqrt prec emax Hprec Hmax nan BinarySingleNaN.mode_NE (of_bits a))) = CNan)
    by apply nan_class.
  pose proof (shape_of a Ha) as Pa.
  unfold root_outcome. destruct (class_of a) eqn:Ca.
  - unfold Gives. apply NaN. unfold Bsqrt. rewrite Pa. reflexivity.
  - destruct (range_split a Ha) as [S|S]; rewrite S in *; simpl in Pa |- *; unfold Gives.
    + transitivity (bits_of_binary_float mw ew (of_bits a)); [|apply bits_of_of_bits; exact Ha].
      f_equal. rewrite (of_bits_infinity a Ha Ca), S. reflexivity.
    + apply NaN. unfold Bsqrt. rewrite Pa. reflexivity.
  - unfold Gives. transitivity (bits_of_binary_float mw ew (of_bits a)); [|apply bits_of_of_bits; exact Ha].
    f_equal. rewrite (of_bits_zero a Ha Ca). reflexivity.
  - destruct (range_split a Ha) as [S|S]; rewrite S; simpl; unfold Gives.
    + apply root_bits_spec; auto.
    + destruct Pa as [m [e [H E]]]. rewrite S in E. apply NaN. unfold Bsqrt. rewrite E. reflexivity.
  - destruct (range_split a Ha) as [S|S]; rewrite S; simpl; unfold Gives.
    + apply root_bits_spec; auto.
    + destruct Pa as [m [e [H E]]]. rewrite S in E. apply NaN. unfold Bsqrt. rewrite E. reflexivity.
Qed.

End Format.

(** * A float at another precision *)

Section Conversion.

Variables mw ew mw' ew' : Z.
Hypothesis Hmw : 0 < mw.
Hypothesis Hew : 0 < ew.
Hypothesis Hmax : mw + 1 < 2 ^ (ew - 1).
Hypothesis Hmw' : 0 < mw'.
Hypothesis Hew' : 0 < ew'.
Hypothesis Hmax' : mw' + 1 < 2 ^ (ew' - 1).
Notation prec' := (mw' + 1).
Notation emax' := (2 ^ (ew' - 1)).
Let Hprec' : 0 < prec'.
Proof. lia. Qed.

Notation of_bits := (binary_float_of_bits mw ew Hmw Hew Hmax).

(** [converted_outcome from to b], as [floats.lus] writes it. *)
Definition converted_outcome (b : Z) : Outcome :=
  match class_of mw ew b with
  | CNan => Nan
  | CInfinite => Bits (infinity_of mw' ew' (sign_bit mw ew b))
  | _ => nearest mw' ew' (sign_bit mw ew b) (value_top mw ew b) (value_bottom mw ew b)
  end.

(** The conversion of IEEE-754 to the format of [mw'] and [ew'], to the
    nearest with ties to even, as LLVM states [fpext] and [fptrunc]: a NaN
    to the NaN [nan], an infinity and a zero to those of their sign, and a
    finite float to its value rounded. *)
Definition convert (nan : binary_float prec' emax') (f : binary_float (mw + 1) (2 ^ (ew - 1))) :
    binary_float prec' emax' :=
  match B2BSN (mw + 1) (2 ^ (ew - 1)) f with
  | BinarySingleNaN.B754_nan => nan
  | BinarySingleNaN.B754_infinity s => @B754_infinity prec' emax' s
  | BinarySingleNaN.B754_zero s => @B754_zero prec' emax' s
  | BinarySingleNaN.B754_finite s m e _ =>
      binary_normalize prec' emax' Hprec' Hmax' BinarySingleNaN.mode_NE (cond_Zopp s (Zpos m)) e s
  end.

(** Of a finite float that is not zero, the bits of the conversion are
    [nearest] of its value at the other format. *)
Lemma convert_finite nan b :
  0 <= b < 2 ^ (mw + ew + 1) ->
  (class_of mw ew b = CSubnormal \/ class_of mw ew b = CNormal) ->
  Gives mw' ew' (nearest mw' ew' (sign_bit mw ew b) (value_top mw ew b) (value_bottom mw ew b))
    (bits_of_binary_float mw' ew' (convert nan (of_bits b))).
Proof.
  intros Hb Cl.
  destruct (value_nonzero mw ew Hmw Hew Hmax b Hb Cl) as [N0 _].
  assert (Fin : Finite mw ew b).
  { apply class_finite; [lia|lia|lia|]. destruct Cl as [C|C]; rewrite C; reflexivity. }
  pose proof (value_B2R mw ew Hmw Hew Hmax b Hb Fin) as V.
  set (N := value_top mw ew b) in *. set (D := value_bottom mw ew b) in *.
  assert (HD : 0 < D) by (unfold D, value_bottom; apply Z.pow_pos_nonneg; lia).
  assert (Sh : exists m e H, B2BSN (mw + 1) (2 ^ (ew - 1)) (of_bits b) =
                 BinarySingleNaN.B754_finite (negb (Z.eqb (sign_bit mw ew b) 0)) m e H).
  { pose proof (shape_of mw ew Hmw Hew Hmax b Hb) as Sh.
    destruct Cl as [C|C]; rewrite C in Sh; exact Sh. }
  destruct Sh as (m & e & Hm & Sh).
  set (s := negb (Z.eqb (sign_bit mw ew b) 0)) in *.
  assert (Val : F2R (Float radix2 (cond_Zopp s (Zpos m)) e) = (IZR N / IZR D)%R).
  { rewrite <- V, <- B2R_B2BSN, Sh. reflexivity. }
  unfold convert. rewrite Sh.
  pose proof (binary_normalize_correct prec' emax' Hprec' Hmax' BinarySingleNaN.mode_NE
                (cond_Zopp s (Zpos m)) e s) as C.
  set (z := binary_normalize prec' emax' Hprec' Hmax' BinarySingleNaN.mode_NE
              (cond_Zopp s (Zpos m)) e s) in *.
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE in C.
  rewrite Val in C.
  assert (Pd : (0 < IZR D)%R) by (apply IZR_lt; lia).
  assert (SgN : Rcompare (IZR N / IZR D) 0 = Z.compare N 0).
  { rewrite <- (Rcompare_mult_r (IZR D)) by exact Pd.
    replace (IZR N / IZR D * IZR D)%R with (IZR N) by (field; lra). rewrite Rmult_0_l.
    apply Rcompare_IZR. }
  unfold nearest. rewrite (proj2 (Z.eqb_neq N 0) N0).
  pose proof (round_fraction_nearest mw' ew' Hmw' Hew' Hmax' N D HD N0) as T. simpl in T.
  change (FLT_exp (SpecFloat.emin prec' emax') prec') with (SpecFloat.fexp prec' emax') in T.
  revert C T. case Rlt_bool_spec; intros Lim C T.
  - destruct C as [Bz [Fz Sz]]. rewrite SgN in Sz.
    apply (round_fraction_bits mw' ew' Hmw' Hew' Hmax'); [exact HD|exact N0|exact Fz|exact Bz|].
    rewrite Sz. destruct (Z.compare_spec N 0); [lia| |]; symmetry; [apply Z.ltb_lt|apply Z.ltb_ge]; lia.
  -
    (* An overflow is the infinity of the sign of the value. *)
    assert (Neg : Rlt_bool (IZR N / IZR D) 0 = Z.ltb N 0).
    { destruct (Rlt_bool_spec (IZR N / IZR D) 0) as [L|L]; symmetry.
      - apply Z.ltb_lt. destruct (Z.compare_spec N 0) as [E|E|E]; [lia|lia|].
        exfalso. assert ((0 < IZR N / IZR D)%R) by (apply Rdiv_lt_0_compat; [apply IZR_lt; lia|exact Pd]). lra.
      - apply Z.ltb_ge. destruct (Z.compare_spec N 0) as [E|E|E]; [lia| |lia].
        exfalso. assert ((IZR N / IZR D < 0)%R).
        { apply Rmult_lt_reg_r with (IZR D); [lra|].
          replace (IZR N / IZR D * IZR D)%R with (IZR N) by (field; lra).
          rewrite Rmult_0_l. apply IZR_lt. lia. }
        lra. }
    assert (Zinf : z = @B754_infinity prec' emax' (Z.ltb N 0)).
    { apply B2FF_inj. rewrite C, Neg. reflexivity. }
    simpl. rewrite Zinf, (infinity_bits mw' ew' Hmw' Hew'), T. unfold infinity_of.
    destruct (Z.ltb N 0); lia.
Qed.

Theorem converted_outcome_spec nan b :
  is_nan prec' emax' nan = true ->
  0 <= b < 2 ^ (mw + ew + 1) ->
  Gives mw' ew' (converted_outcome b) (bits_of_binary_float mw' ew' (convert nan (of_bits b))).
Proof.
  intros Nan Hb. unfold converted_outcome.
  pose proof (shape_of mw ew Hmw Hew Hmax b Hb) as Sh.
  destruct (class_of mw ew b) eqn:Cb.
  - unfold convert. rewrite Sh. apply nan_class; assumption.
  - unfold convert. rewrite Sh. cbv beta iota. rewrite infinity_bits by assumption. f_equal.
    destruct (range_split mw ew Hmw Hew b Hb) as [E|E]; rewrite E; reflexivity.
  - unfold convert. rewrite Sh. rewrite (value_zero mw ew b Hb Cb). unfold nearest. cbv beta iota.
    rewrite Z.eqb_refl. simpl.
    unfold zero_of. simpl. unfold join_bits. rewrite Z.shiftl_mul_pow2 by lia.
    rewrite (sign_place_split mw' ew' Hmw' Hew').
    destruct (range_split mw ew Hmw Hew b Hb) as [E|E]; rewrite E; cbn -[Z.pow Z.mul Z.add]; ring.
  - apply convert_finite; [exact Hb|left; exact Cb].
  - apply convert_finite; [exact Hb|right; exact Cb].
Qed.

End Conversion.
