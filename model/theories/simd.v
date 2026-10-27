(** The vectors of machine integers: [Vector(sign, width, lanes)] of
    [simd.lus], and its operations, as programs over the pure operators of
    the machine.

    The machine has no vector. A vector is its lanes: [count lanes] integers
    of the sign and the width, lane 0 first ([vector]). [lane v i] is the
    pattern of the integer of lane [i], and 0 past the last lane.

    A word of the machine is one integer, so a vector is never one value. An
    operation that gives a vector ends in a call of [ok] with the words of
    its lanes, lane 0 first, as [mul_wide] of [widths.v] ends in a call with
    two words. Each lane of the result is the program of the scalar
    operation of [machine.lus] on the words of that lane, the one [widths.v]
    proves: LLVM states each instruction on a vector lane by lane. A
    reduction is the scalar operation folded over the lanes, lane 0 first,
    each step named before the next reads it.

    The functions of [simd.lus] that its statements name are written again
    over [nat], and [Int] is read as [Z], line against line. *)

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

Inductive lanes := X2 | X4 | X8 | X16 | X32 | X64.

Definition count (l : lanes) : nat :=
  match l with
  | X2 => 2 | X4 => 4 | X8 => 8 | X16 => 16 | X32 => 32 | X64 => 64
  end.

Lemma count_two l : (2 ≤ count l)%nat.
Proof. destruct l; simpl; lia. Qed.

(** A vector: its lanes, as many as the count. The length is a boolean, so
    two vectors of the same lanes are one vector. *)
Record vector (s : sign) (w : width) (l : lanes) := MkVector {
  vlanes : list (integer s w);
  vector_count : bool_decide (length vlanes = count l);
}.
Global Arguments vlanes {_ _ _} _.

Definition vector_of {s w l} (xs : list (integer s w)) (H : length xs = count l) :
    vector s w l :=
  MkVector s w l xs (bool_decide_pack _ H).

Lemma vlanes_length {s w l} (v : vector s w l) : length (vlanes v) = count l.
Proof. destruct v as [xs H]. exact (bool_decide_unpack _ H). Qed.

(** [lane(v, i)]: the pattern of lane [i], and 0 past the last lane. *)
Definition lane {s w l} (v : vector s w l) (i : nat) : nat :=
  match vlanes v !! i with Some x => Z.to_nat (pattern x) | None => O end.

Lemma lane_some {s w l} (v : vector s w l) i x :
  vlanes v !! i = Some x → lane v i = Z.to_nat (pattern x).
Proof. rewrite /lane. by intros ->. Qed.

Lemma lane_Z {s w l} (v : vector s w l) i x :
  vlanes v !! i = Some x → Z.of_nat (lane v i) = pattern x.
Proof.
  intros Hx. rewrite (lane_some _ _ _ Hx). pose proof (pattern_bound x). lia.
Qed.

Lemma lane_below {s w l} (v : vector s w l) i :
  (i < count l)%nat → ∃ x, vlanes v !! i = Some x.
Proof. intros Hi. apply lookup_lt_is_Some_2. by rewrite vlanes_length. Qed.

(** The width as numbers of [Nat]: [pow2(bits(width))] and the place of
    the top bit. *)
Lemma width_pow2 w : Z.of_nat (pow2 (Z.to_nat (bits w))) = pow2_bits w.
Proof. by rewrite pow2_Z bits_of_width pow2_bits_unfold. Qed.

Lemma width_high w : Z.of_nat (pow2 (Z.to_nat (bits w) - 1)) = int_high w.
Proof.
  pose proof (bits_pos w). rewrite pow2_Z Nat2Z.inj_sub; [|lia].
  by rewrite bits_of_width int_high_unfold.
Qed.

(** [lane_bound]. *)
Lemma lane_bound {s w l} (v : vector s w l) (i : nat) :
  (lane v i < pow2 (Z.to_nat (bits w)))%nat.
Proof.
  apply Nat2Z.inj_lt. rewrite width_pow2. rewrite /lane.
  destruct (vlanes v !! i) as [x|].
  - pose proof (pattern_bound x). lia.
  - pose proof (pow2_bits_high w). pose proof (int_high_pos w). lia.
Qed.

(** The pattern of an integer: its word where that is not below zero, and
    its word and [2 ^ bits] where it is. *)
Lemma pattern_cases {s w} (x : integer s w) :
  (0 ≤ int_of x ∧ pattern x = int_of x) ∨
  (int_of x < 0 ∧ pattern x = int_of x + pow2_bits w).
Proof.
  pose proof (int_range x) as Hr. pose proof (range_bounds s w) as [? HM].
  rewrite /in_range in Hr. rewrite /pattern.
  destruct (decide (0 ≤ int_of x)).
  - left. split; [done|]. apply Z.mod_small. lia.
  - right. split; [lia|]. symmetry. apply (Z.mod_unique _ _ (-1)); lia.
Qed.

(** Two integers of one pattern are one integer: the range is as wide as
    the patterns. *)
Lemma pattern_inj {s w} (a b : integer s w) : pattern a = pattern b → a = b.
Proof.
  intros Hp. apply int_inj.
  pose proof (int_range a) as Ha. pose proof (int_range b) as Hb.
  pose proof (range_bounds s w) as [? HM]. rewrite /in_range in Ha Hb.
  destruct (pattern_cases a) as [[??]|[??]], (pattern_cases b) as [[??]|[??]];
    destruct s; simpl in *; lia.
Qed.

(** [vector_inj]. *)
Lemma vector_inj {s w l} (a b : vector s w l) :
  (∀ i, (i < count l)%nat → lane a i = lane b i) → a = b.
Proof.
  intros Hs. destruct a as [xs Hx], b as [ys Hy].
  assert (xs = ys) as ->.
  { pose proof (bool_decide_unpack _ Hx). pose proof (bool_decide_unpack _ Hy).
    apply list_eq. intros i. destruct (decide (i < count l)%nat) as [Hi|Hi].
    - destruct (lookup_lt_is_Some_2 xs i) as [x Ex]; [lia|].
      destruct (lookup_lt_is_Some_2 ys i) as [y Ey]; [lia|].
      rewrite Ex Ey. f_equal. apply pattern_inj.
      specialize (Hs i Hi). rewrite /lane /= Ex Ey in Hs.
      pose proof (pattern_bound x). pose proof (pattern_bound y). lia.
    - rewrite !lookup_ge_None_2; [done|lia..]. }
  f_equal. apply proof_irrel.
Qed.

(** ** The functions of [simd.lus] *)

(** [value_of(sign, width, p)]: the value of the bits [p] of a lane at a
    sign. [int_diff(p, q)] is [p - q]. *)
Definition value_of (s : sign) (w : width) (p : nat) : Z :=
  match s with
  | Unsigned => Z.of_nat p
  | Signed =>
      match (pow2 (Z.to_nat (bits w) - 1) - p)%nat with
      | O => Z.of_nat p - Z.of_nat (pow2 (Z.to_nat (bits w)))
      | S _ => Z.of_nat p
      end
  end.

(** Of an integer [x], [value_of(sign, width, pattern(x))] is [int(x)]. *)
Lemma value_of_pattern {s w} (x : integer s w) :
  value_of s w (Z.to_nat (pattern x)) = int_of x.
Proof.
  pose proof (pattern_bound x). pose proof (int_range x) as Hr.
  pose proof (pow2_bits_high w). pose proof (int_high_pos w).
  destruct s; rewrite /value_of.
  - rewrite pattern_unsigned Nat2Z.id -int_nat. done.
  - rewrite /in_range /= /int_low in Hr.
    pose proof (width_high w) as Hh. pose proof (width_pow2 w) as HM.
    destruct (pow2 _ - _)%nat eqn:E.
    + assert (int_high w ≤ pattern x) by lia.
      destruct (pattern_cases x) as [[??]|[??]]; lia.
    + assert (pattern x < int_high w) by lia.
      destruct (pattern_cases x) as [[??]|[??]]; lia.
Qed.

Lemma value_of_lane {s w l} (v : vector s w l) i x :
  vlanes v !! i = Some x → value_of s w (lane v i) = int_of x.
Proof. intros Hx. rewrite (lane_some _ _ _ Hx). apply value_of_pattern. Qed.

(** [vector_bits(v, k)]: the first [k] lanes as one number, lane 0 lowest. *)
Fixpoint vector_bits {s w l} (v : vector s w l) (k : nat) : nat :=
  match k with
  | O => O
  | S j => (lane v j * pow2 (Z.to_nat (bits w) * j) + vector_bits v j)%nat
  end.

(** [int_before], [nat_same], [mask_lane], [top_set] and [pick]. A [Bool]
    of the prelude is a [bool]. *)
Definition int_before (x y : Z) : bool := if decide (0 ≤ x - y) then false else true.

Definition nat_same (a b : nat) : bool :=
  match (a - b + (b - a))%nat with O => true | S _ => false end.

Definition mask_lane (w : width) (holds : bool) : nat :=
  if holds then (pow2 (Z.to_nat (bits w)) - 1)%nat else O.

Definition top_set (w : width) (p : nat) : bool :=
  match (p / pow2 (Z.to_nat (bits w) - 1))%nat with O => false | S _ => true end.

Definition pick (holds : bool) (a b : nat) : nat := if holds then a else b.

(** [int_floor(x, m)] of the prelude: the quotient rounded down. *)
Definition int_floor (x : Z) (m : nat) : Z :=
  if decide (0 ≤ x) then Z.of_nat (Z.to_nat x / m)
  else - Z.of_nat (Z.to_nat (- x - 1) / m) - 1.

Lemma int_floor_div x m : (0 < m)%nat → int_floor x m = x `div` Z.of_nat m.
Proof.
  intros Hm. rewrite /int_floor. destruct (decide (0 ≤ x)).
  - rewrite Nat2Z.inj_div Z2Nat.id; [done|lia].
  - rewrite Nat2Z.inj_div Z2Nat.id; [|lia].
    pose proof (Z.div_mod (- x - 1) (Z.of_nat m) ltac:(lia)).
    pose proof (Z.mod_pos_bound (- x - 1) (Z.of_nat m) ltac:(lia)).
    apply (Z.div_unique _ _ _ (Z.of_nat m - 1 - (- x - 1) `mod` Z.of_nat m));
      [left|]; lia.
Qed.

(** The reductions: each folds the first [k] lanes, lane 0 first. *)
Fixpoint sum_lanes {s w l} (v : vector s w l) (k : nat) : nat :=
  match k with
  | O => O
  | S j => (lane v j + sum_lanes v j)%nat
  end.

Fixpoint bits_lanes (op : bitwise_op) {s w l} (v : vector s w l) (k : nat) : nat :=
  match k with
  | O =>
      match op with
      | BitAnd => (pow2 (Z.to_nat (bits w)) - 1)%nat
      | _ => O
      end
  | S j => bitwise op (Z.to_nat (bits w)) (bits_lanes op v j) (lane v j)
  end.

Fixpoint least_lanes {s w l} (v : vector s w l) (k : nat) : Z :=
  match k with
  | O => value_of s w (lane v 0)
  | S j => Z.min (least_lanes v j) (value_of s w (lane v j))
  end.

Fixpoint greatest_lanes {s w l} (v : vector s w l) (k : nat) : Z :=
  match k with
  | O => value_of s w (lane v 0)
  | S j => Z.max (greatest_lanes v j) (value_of s w (lane v j))
  end.

(** ** The bytes of a vector *)

(** A vector is [count * bytes(width)] bytes: the bytes of each lane, lane 0
    first. Those are the digits of [vector_bits] of every lane. *)
Definition vector_bytes {s w l} (v : vector s w l) : list byte :=
  concat (integer_bytes <$> vlanes v).

Definition width_bytes_of (w : width) : nat := Z.to_nat (bits w `div` 8).

Lemma bits_width_bytes w : Z.to_nat (bits w) = (8 * width_bytes_of w)%nat.
Proof. by destruct w. Qed.

Lemma pow2_bytes (n : nat) : pow2 (8 * n) = (256 ^ n)%nat.
Proof.
  apply Nat2Z.inj. rewrite pow2_Z Nat2Z.inj_pow Nat2Z.inj_mul Z.pow_mul_r; [|lia..].
  done.
Qed.

Lemma pow2_lanes w k :
  pow2 (Z.to_nat (bits w) * k) = (256 ^ (k * width_bytes_of w))%nat.
Proof.
  rewrite bits_width_bytes.
  replace (8 * width_bytes_of w * k)%nat with (8 * (k * width_bytes_of w))%nat by lia.
  apply pow2_bytes.
Qed.

Lemma length_digits n k : length (digits n k) = k.
Proof. revert n. induction k as [|k IH]; intros n; [done|]. by rewrite /= IH. Qed.

(** The digits of a number of two parts, the low one below [256 ^ m]. *)
Lemma digits_add (a b m n : nat) :
  (a < 256 ^ m)%nat →
  digits (a + 256 ^ m * b) (m + n) = digits a m ++ digits b n.
Proof.
  revert a. induction m as [|m IH]; intros a Ha.
  { simpl in Ha. assert (a = O) as -> by lia. simpl. by rewrite Nat.add_0_r. }
  cbn [digits Nat.add app].
  rewrite Nat.pow_succ_r'. rewrite Nat.pow_succ_r' in Ha. f_equal.
  - rewrite /u8_byte. f_equal.
    change (int_of (low_byte ?n)) with (Z.of_nat n `mod` 256).
    rewrite !Nat2Z.inj_add !Nat2Z.inj_mul.
    replace (Z.of_nat a + Z.of_nat 256 * Z.of_nat (256 ^ m) * Z.of_nat b)
      with (Z.of_nat a + (Z.of_nat (256 ^ m) * Z.of_nat b) * 256) by lia.
    by rewrite Z_mod_plus_full.
  - assert ((a + 256 * 256 ^ m * b) `div` 256 = a `div` 256 + 256 ^ m * b)%nat as ->.
    { replace (a + 256 * 256 ^ m * b)%nat with (a + (256 ^ m * b) * 256)%nat by lia.
      by rewrite Nat.div_add. }
    apply IH. apply Nat.Div0.div_lt_upper_bound. lia.
Qed.

Lemma vector_bits_bound {s w l} (v : vector s w l) k :
  (vector_bits v k < pow2 (Z.to_nat (bits w) * k))%nat.
Proof.
  induction k as [|k IH]; simpl.
  { rewrite Nat.mul_0_r. apply Nat2Z.inj_lt. rewrite pow2_Z. simpl. lia. }
  pose proof (lane_bound v k).
  assert (pow2 (Z.to_nat (bits w) * S k) =
          pow2 (Z.to_nat (bits w)) * pow2 (Z.to_nat (bits w) * k))%nat as ->.
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mul !pow2_Z -Z.pow_add_r; [|lia..].
    f_equal. lia. }
  nia.
Qed.

(** The bytes of the first [k] lanes are the digits of their bits. *)
Lemma take_bytes_digits {s w l} (v : vector s w l) k :
  (k ≤ count l)%nat →
  concat (integer_bytes <$> take k (vlanes v)) =
  digits (vector_bits v k) (k * width_bytes_of w).
Proof.
  induction k as [|k IH]; intros Hk; [done|].
  destruct (lane_below v k) as [x Hx]; [lia|].
  replace (S k * width_bytes_of w)%nat with (k * width_bytes_of w + width_bytes_of w)%nat
    by lia.
  rewrite (take_S_r _ _ _ Hx) fmap_app concat_app IH; [|lia].
  cbn [vector_bits]. rewrite /= app_nil_r Nat.add_comm.
  pose proof (vector_bits_bound v k) as Hb. rewrite pow2_lanes in Hb |- *.
  rewrite (Nat.mul_comm (lane v k)) digits_add //.
  rewrite /integer_bytes (lane_some _ _ _ Hx). done.
Qed.

Lemma vector_bytes_length {s w l} (v : vector s w l) :
  length (vector_bytes v) = (count l * width_bytes_of w)%nat.
Proof.
  rewrite /vector_bytes -(take_ge (vlanes v) (count l)); [|by rewrite vlanes_length].
  rewrite take_bytes_digits //. apply length_digits.
Qed.

(** The bytes of a vector are [digits(vector_bits(v, count), size)]. *)
Lemma vector_bytes_digits {s w l} (v : vector s w l) :
  vector_bytes v =
  digits (vector_bits v (count l)) (count l * width_bytes_of w).
Proof.
  rewrite /vector_bytes -(take_ge (vlanes v) (count l)); [|by rewrite vlanes_length].
  by apply take_bytes_digits.
Qed.

(** ** The programs *)

(** The words of the lanes, lane 0 first. *)
Definition words {s w l} (v : vector s w l) : list expr :=
  (λ x : integer s w, #(int_of x))%E <$> vlanes v.

(** A program on each lane, then [ok] with the words. *)
Definition lanes1 (f : expr → expr) (a : list expr) (ok : val) : expr :=
  App (of_val ok) (f <$> a).
Definition lanes2 (f : expr → expr → expr) (a b : list expr) (ok : val) : expr :=
  App (of_val ok) (zip_with f a b).

(** The scalar operation folded over the lanes from [init], lane 0 first:
    each step is named, and the next reads the name. *)
Definition fold_lanes (f : expr → expr → expr) (init : expr) (es : list expr) : expr :=
  foldl (λ acc e, (let: "acc" := acc in f "acc" e)%E) init es.

(** The word of every bit set: all ones at the width, which is [-1] on a
    signed type. *)
Definition true_word (s : sign) (w : width) : Z :=
  match s with Unsigned => pow2_bits w - 1 | Signed => -1 end.

(** Making a vector and taking it apart. [extract] compares the index with
    each lane's, and [insert] does so in each lane. *)
Definition vector_splat (n : nat) (x : expr) (ok : val) : expr :=
  App (of_val ok) (replicate n x).

Fixpoint lane_at (es : list expr) (i : expr) (j : nat) : expr :=
  match es with
  | [] => #0
  | e :: es => if: i = #(Z.of_nat j) then e else lane_at es i (S j)
  end.
Definition vector_extract (a : list expr) (i : expr) : expr := lane_at a i 0.

Definition vector_insert (a : list expr) (i x : expr) (ok : val) : expr :=
  App (of_val ok) (imap (λ j e, if: i = #(Z.of_nat j) then x else e)%E a).

(** The operations of [machine.lus], lane by lane. *)
Definition vector_add_wrap s w := lanes2 (add_wrap s w).
Definition vector_sub_wrap s w := lanes2 (sub_wrap s w).
Definition vector_mul_wrap s w := lanes2 (mul_wrap s w).
Definition vector_min := lanes2 min.
Definition vector_max := lanes2 max.
Definition vector_bits_op op := lanes2 (bits_exact op).
Definition vector_not s w := lanes1 (not s w).
Definition vector_shl s w := lanes2 (shl s w).
Definition vector_shr := lanes2 shr.
Definition vector_rotate_left s w := lanes2 (rotate_left s w).
Definition vector_rotate_right s w := lanes2 (rotate_right s w).
Definition vector_popcount w := lanes1 (popcount w).
Definition vector_clz w := lanes1 (clz w).
Definition vector_ctz w := lanes1 (ctz w).
Definition vector_bswap s w := lanes1 (bswap s w).
Definition vector_bitreverse s w := lanes1 (bitreverse s w).

(** A mask: a comparison, then every bit set where it holds ([icmp], then
    [sext]). [select] reads the top bit of the lane of the mask: its pattern
    is below the place of the top bit where the bit is clear. *)
Definition vector_lt s w :=
  lanes2 (λ a b, if: a < b then #(true_word s w) else #0)%E.
Definition vector_eq s w :=
  lanes2 (λ a b, if: a = b then #(true_word s w) else #0)%E.

Definition top_lane w (m a b : expr) : expr :=
  if: m `mod` #(pow2_bits w) < #(int_high w) then b else a.
Definition vector_select w (m a b : list expr) (ok : val) : expr :=
  App (of_val ok) (zip_with (λ m ab, top_lane w m ab.1 ab.2) m (zip a b)).

(** The reductions. [reduce_min] and [reduce_max] start from lane 0, as
    [least_lanes] does, and the bits from all ones for [and] and from zero
    for the other two. *)
Definition bits_start (s : sign) (w : width) (op : bitwise_op) : Z :=
  match op with BitAnd => true_word s w | _ => 0 end.

Definition vector_reduce_add s w := fold_lanes (add_wrap s w) #0.
Definition vector_reduce_bits s w op := fold_lanes (bits_exact op) #(bits_start s w op).
Definition vector_reduce_min (es : list expr) := fold_lanes min (default (#0)%E (head es)) es.
Definition vector_reduce_max (es : list expr) := fold_lanes max (default (#0)%E (head es)) es.

(** ** Facts of the words *)

Lemma zero_range s w : in_range s w 0.
Proof. pose proof (range_bounds s w). rewrite /in_range. lia. Qed.

Lemma true_word_range s w : in_range s w (true_word s w).
Proof.
  pose proof (pow2_bits_high w). pose proof (int_high_pos w).
  destruct s; rewrite /in_range /true_word /= ?/int_low; lia.
Qed.

Lemma true_word_pattern s w : true_word s w `mod` pow2_bits w = pow2_bits w - 1.
Proof.
  pose proof (pow2_bits_high w). pose proof (int_high_pos w).
  destruct s; rewrite /true_word.
  - apply Z.mod_small. lia.
  - symmetry. apply (Z.mod_unique _ _ (-1)); lia.
Qed.

Lemma zero_pattern w : 0 `mod` pow2_bits w = 0.
Proof. by rewrite Z.mod_0_l; [|pose proof (pow2_bits_high w); pose proof (int_high_pos w); lia]. Qed.

Lemma pow2_bits_nat w : Z.of_nat (pow2 (Z.to_nat (bits w)) - 1) = pow2_bits w - 1.
Proof.
  pose proof (width_pow2 w). pose proof (pow2_bits_high w). pose proof (int_high_pos w).
  lia.
Qed.

(** A count of bits is its own pattern. *)
Lemma count_pattern {s w} (r : integer s w) :
  0 ≤ int_of r ≤ bits w → pattern r = int_of r.
Proof.
  intros Hr. rewrite /pattern. apply Z.mod_small.
  rewrite pow2_bits_unfold. destruct w; simpl in *; lia.
Qed.

(** What [min] and [max] give, in [Z] at both signs. *)
Lemma Min_int {s w} (r a b : integer s w) :
  Min r a b → int_of r = Z.min (int_of a) (int_of b).
Proof.
  destruct s; rewrite /Min /lesser; [|done]. intros Hr.
  rewrite !int_nat Hr. lia.
Qed.

Lemma Max_int {s w} (r a b : integer s w) :
  Max r a b → int_of r = Z.max (int_of a) (int_of b).
Proof.
  destruct s; rewrite /Max /greater; [|done]. intros Hr.
  rewrite !int_nat Hr. lia.
Qed.

(** What [not] gives, on the patterns. *)
Lemma Complement_pattern {s w} (r a : integer s w) :
  Complement r a → pattern r = pow2_bits w - 1 - pattern a.
Proof.
  pose proof (int_range a) as Ha. pose proof (int_range r) as Hr'.
  pose proof (pow2_bits_high w). pose proof (int_high_pos w).
  destruct s; rewrite /Complement; intros Hr.
  - rewrite !pattern_unsigned. rewrite /in_range /= in Ha.
    pose proof (int_nat _ a). rewrite Hr Nat2Z.inj_sub; [|lia].
    rewrite Nat2Z.inj_sub; [|lia]. rewrite Z2Nat.id; lia.
  - rewrite /in_range /= /int_low in Ha Hr'.
    destruct (pattern_cases a) as [[??]|[??]], (pattern_cases r) as [[??]|[??]]; lia.
Qed.

(** A count of a shift whose pattern is below the width: on a signed type
    its word is not below zero, since a word below zero has a pattern of at
    least half of [2 ^ bits], which is above the width. *)
Lemma shift_lane {s w} (b : integer s w) :
  (Z.to_nat (pattern b) < Z.to_nat (bits w))%nat →
  Counts b ∧ Shifts b ∧ Z.of_nat (shift b) = pattern b.
Proof.
  intros Hb. pose proof (pattern_bound b). pose proof (int_range b) as Hr.
  pose proof (pow2_bits_high w). pose proof (bits_pos w).
  assert (bits w < int_high w) by (rewrite int_high_unfold; destruct w; simpl; lia).
  assert (pattern b < bits w) as Hp by lia.
  destruct (pattern_cases b) as [[? He]|[? He]].
  2:{ destruct s; rewrite /in_range /= ?/int_low in Hr; lia. }
  assert (Counts b) as Hc by (destruct s; rewrite /Counts; done).
  split; [done|]. split; [apply shifts_int; lia|].
  destruct (shift_count b Hc) as [_ ->]. done.
Qed.

(** [top_set] reads the top bit: the bits are at least its place. *)
Lemma top_set_high w (p : nat) :
  top_set w p = bool_decide (int_high w ≤ Z.of_nat p).
Proof.
  pose proof (width_high w) as Hh. pose proof (int_high_pos w).
  rewrite /top_set. case_bool_decide as Hp.
  - destruct (p / _)%nat eqn:E; [|done].
    apply Nat.div_small_iff in E; [lia|]. lia.
  - assert (p < pow2 (Z.to_nat (bits w) - 1))%nat by lia.
    by rewrite Nat.div_small.
Qed.

(** ** What each program gives *)

Section simd.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (tid : thread_id) (E : coPset) (Φ : val → vProp).

  (** *** The lanes, one after the other *)

  (** The arguments of a call, each a program on one lane, are run in
      order, and the call is made with their words. *)
  Local Lemma lanes_args {s w} (k : val) (vl : list val) (es : list expr)
      (R : nat → integer s w → Prop) tid E Φ :
    (∀ i e Ψ, es !! i = Some e →
      (∀ r : integer s w, ⌜R i r⌝ -∗ Ψ #(int_of r)) ⊢ vlwp tid E e Ψ) →
    (∀ rs : list (integer s w),
      ⌜length rs = length es ∧ ∀ i r, rs !! i = Some r → R i r⌝ -∗
      vlwp tid E (App (of_val k) ((of_val <$> vl) ++
        ((λ x : integer s w, #(int_of x))%E <$> rs))) Φ) ⊢
    vlwp tid E (App (of_val k) ((of_val <$> vl) ++ es)) Φ.
  Proof.
    revert vl R Φ. induction es as [|e es IH]; intros vl R Φ He.
    { iIntros "H". iApply ("H" $! []). iPureIntro. split; [done|].
      intros ??; rewrite lookup_nil; done. }
    iIntros "H". iApply (vlwp_bind [AppRCtx k vl es] tid E e).
    iApply (He 0%nat); [done|]. iIntros (r Hr). simpl.
    assert ((of_val <$> vl) ++ Lit (LitInt (int_of r)) :: es =
            (of_val <$> (vl ++ [LitV (LitInt (int_of r))])) ++ es) as ->.
    { by rewrite fmap_app -app_assoc. }
    iApply (IH _ (λ i, R (S i)) with "[H]").
    { intros i e' Ψ Hi. by apply He. }
    iIntros (rs [Hl Hrs]). rewrite fmap_app -app_assoc /=.
    iApply ("H" $! (r :: rs) with "[%]").
    split; [simpl; lia|]. intros [|i] x Hx; simplify_eq/=; [done|]. by apply Hrs.
  Qed.

  (** So a call with as many programs as the lanes is a call with the words
      of a vector. *)
  Local Lemma lanes_spec {s w l} (k : val) (es : list expr)
      (R : nat → integer s w → Prop) tid E Φ :
    length es = count l →
    (∀ i e Ψ, es !! i = Some e →
      (∀ r : integer s w, ⌜R i r⌝ -∗ Ψ #(int_of r)) ⊢ vlwp tid E e Ψ) →
    (∀ v : vector s w l, ⌜∀ i x, vlanes v !! i = Some x → R i x⌝ -∗
      vlwp tid E (App (of_val k) (words v)) Φ) ⊢
    vlwp tid E (App (of_val k) es) Φ.
  Proof.
    iIntros (Hl He) "H".
    iApply (lanes_args k [] es R with "[H]"); [done|].
    iIntros (rs [Hrs HR]).
    iApply ("H" $! (vector_of (l := l) rs ltac:(lia))). by iPureIntro.
  Qed.

  Local Lemma lanes1_spec {s w l} (f : expr → expr)
      (Rel : integer s w → integer s w → Prop) (a : vector s w l) ok tid E Φ :
    (∀ i x Ψ, vlanes a !! i = Some x →
      ▷ (∀ r : integer s w, ⌜Rel r x⌝ -∗ Ψ #(int_of r)) ⊢
      vlwp tid E (f #(int_of x)) Ψ) →
    (∀ r : vector s w l,
      ⌜∀ i x z, vlanes a !! i = Some x → vlanes r !! i = Some z → Rel z x⌝ -∗
      vlwp tid E (App (of_val ok) (words r)) Φ) ⊢
    vlwp tid E (lanes1 f (words a) ok) Φ.
  Proof.
    iIntros (Hf) "H". rewrite /lanes1.
    iApply (lanes_spec (l := l) ok _ (λ i r, ∀ x, vlanes a !! i = Some x → Rel r x) with "[H]").
    - by rewrite /words !length_fmap vlanes_length.
    - intros i e Ψ He. rewrite /words -list_fmap_compose list_lookup_fmap in He.
      destruct (vlanes a !! i) as [x|] eqn:Ex; simplify_eq/=.
      iIntros "H". iApply Hf; [done|]. iNext. iIntros (r Hr). iApply "H".
      iPureIntro. intros x' Hx'. by simplify_eq.
    - iIntros (v Hv). iApply "H". iPureIntro. intros i x z Hx Hz. by apply (Hv i z).
  Qed.

  Local Lemma lanes2_spec {s w l} (f : expr → expr → expr)
      (Rel : integer s w → integer s w → integer s w → Prop) (a b : vector s w l)
      ok tid E Φ :
    (∀ i x y Ψ, vlanes a !! i = Some x → vlanes b !! i = Some y →
      ▷ (∀ r : integer s w, ⌜Rel r x y⌝ -∗ Ψ #(int_of r)) ⊢
      vlwp tid E (f #(int_of x) #(int_of y)) Ψ) →
    (∀ r : vector s w l,
      ⌜∀ i x y z, vlanes a !! i = Some x → vlanes b !! i = Some y →
        vlanes r !! i = Some z → Rel z x y⌝ -∗
      vlwp tid E (App (of_val ok) (words r)) Φ) ⊢
    vlwp tid E (lanes2 f (words a) (words b) ok) Φ.
  Proof.
    iIntros (Hf) "H". rewrite /lanes2.
    iApply (lanes_spec (l := l) ok _ (λ i r, ∀ x y, vlanes a !! i = Some x →
      vlanes b !! i = Some y → Rel r x y) with "[H]").
    - rewrite length_zip_with /words !length_fmap !vlanes_length. lia.
    - intros i e Ψ He. apply lookup_zip_with_Some in He as (ea & eb & -> & Ha & Hb).
      rewrite /words !list_lookup_fmap in Ha Hb.
      destruct (vlanes a !! i) as [x|] eqn:Ex, (vlanes b !! i) as [y|] eqn:Ey;
        simplify_eq/=.
      iIntros "H". iApply Hf; [done..|]. iNext. iIntros (r Hr). iApply "H".
      iPureIntro. intros x' y' Hx' Hy'. by simplify_eq.
    - iIntros (v Hv). iApply "H". iPureIntro. intros i x y z Hx Hy Hz.
      by apply (Hv i z).
  Qed.

  (** The fold of a step over the lanes keeps [I] of the lanes it has
      read. *)
  Local Lemma fold_lanes_spec {s w} (f : expr → expr → expr)
      (Hc : ∀ z : Z, Closed ["acc"] (f "acc" #z))
      (I : nat → integer s w → Prop) (init : integer s w) (xs : list (integer s w))
      tid E Φ :
    I 0%nat init →
    (∀ i acc x Ψ, I i acc → xs !! i = Some x →
      (∀ r : integer s w, ⌜I (S i) r⌝ -∗ Ψ #(int_of r)) ⊢
      vlwp tid E (let: "acc" := #(int_of acc) in f "acc" #(int_of x))%E Ψ) →
    (∀ r : integer s w, ⌜I (length xs) r⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (fold_lanes f #(int_of init) ((λ x : integer s w, #(int_of x))%E <$> xs)) Φ.
  Proof.
    intros H0. revert Φ. induction xs as [|x xs IH] using rev_ind; intros Φ Hs.
    { iIntros "H". iApply (vlwp_value _ _ _ (LitV _)). by iApply "H". }
    iIntros "H". rewrite /fold_lanes fmap_app foldl_app /=.
    iApply (vlwp_bind [AppRCtx (@RecV BAnon ["acc"]%binder (f "acc" #(int_of x)) (Hc _)) [] []]).
    iApply (IH with "[H]").
    { intros i acc y Ψ Hi Hy. apply Hs; [done|]. by apply lookup_app_l_Some. }
    iIntros (r Hr). simpl.
    iApply (Hs (length xs) r x with "[H]"); [done|by apply list_lookup_middle|].
    iIntros (r' Hr'). iApply "H". iPureIntro. by rewrite length_app /= Nat.add_1_r.
  Qed.

  (** *** Making a vector and taking it apart *)

  Lemma vector_splat_spec {s w} l (x : integer s w) ok tid E Φ :
    (∀ v : vector s w l,
      ⌜∀ i, (i < count l)%nat → Z.of_nat (lane v i) = pattern x⌝ -∗
      vlwp tid E (App (of_val ok) (words v)) Φ) ⊢
    vlwp tid E (vector_splat (count l) #(int_of x) ok) Φ.
  Proof.
    iIntros "H". rewrite /vector_splat.
    iApply (lanes_spec (l := l) ok _ (λ _ r, r = x) with "[H]").
    - apply length_replicate.
    - intros i e Ψ [-> _]%lookup_replicate. iIntros "H".
      iApply (vlwp_value _ _ _ (LitV _)). by iApply "H".
    - iIntros (v Hv). iApply "H". iPureIntro. intros i Hi.
      destruct (lane_below v i Hi) as [y Hy]. rewrite (lane_Z _ _ _ Hy).
      by rewrite (Hv _ _ Hy).
  Qed.

  Local Lemma lane_at_spec {s w} (xs : list (integer s w)) (n j : nat) x tid E Φ :
    (j ≤ n)%nat → xs !! (n - j)%nat = Some x →
    Φ #(int_of x) ⊢
    vlwp tid E (lane_at ((λ x : integer s w, #(int_of x))%E <$> xs) #(Z.of_nat n) j) Φ.
  Proof.
    revert j. induction xs as [|y xs IH]; intros j Hj Hx; [done|].
    iIntros "H". simpl. vlwp_op. vlwp_if. case_bool_decide as Hn.
    - assert (n - j = 0)%nat as Hz by lia. rewrite Hz in Hx. simplify_eq/=.
      by iApply (vlwp_value _ _ _ (LitV _)).
    - iApply (IH with "H"); [lia|].
      replace (n - j)%nat with (S (n - S j)) in Hx by lia. done.
  Qed.

  Lemma vector_extract_spec {s w l} (v : vector s w l) (i : integer Unsigned W64)
      tid E Φ :
    (nat_of i < count l)%nat →
    (∀ x : integer s w, ⌜pattern x = Z.of_nat (lane v (nat_of i))⌝ -∗ Φ #(int_of x)) ⊢
    vlwp tid E (vector_extract (words v) #(int_of i)) Φ.
  Proof.
    iIntros (Hi) "H". destruct (lane_below v _ Hi) as [x Hx].
    rewrite /vector_extract int_nat.
    iApply (lane_at_spec (vlanes v) (nat_of i) 0 x with "[H]"); [lia|by rewrite Nat.sub_0_r|].
    iApply "H". iPureIntro. by rewrite (lane_Z _ _ _ Hx).
  Qed.

  Lemma vector_insert_spec {s w l} (v : vector s w l) (i : integer Unsigned W64)
      (x : integer s w) ok tid E Φ :
    (nat_of i < count l)%nat →
    (∀ result : vector s w l,
      ⌜Z.of_nat (lane result (nat_of i)) = pattern x ∧
       ∀ j, (j < count l)%nat → j ≠ nat_of i → lane result j = lane v j⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_insert (words v) #(int_of i) #(int_of x) ok) Φ.
  Proof.
    iIntros (Hi) "H". rewrite /vector_insert.
    iApply (lanes_spec (l := l) ok _ (λ j r, (j = nat_of i → r = x) ∧
      (j ≠ nat_of i → vlanes v !! j = Some r)) with "[H]").
    - by rewrite length_imap /words length_fmap vlanes_length.
    - intros j e Ψ He. rewrite list_lookup_imap /words list_lookup_fmap in He.
      destruct (vlanes v !! j) as [y|] eqn:Ey; simplify_eq/=.
      iIntros "H". rewrite int_nat. vlwp_op. vlwp_if. case_bool_decide as Hn.
      + iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
        split; [done|]. lia.
      + iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
        split; [lia|done].
    - iIntros (r Hr). iApply "H". iPureIntro. split.
      + destruct (lane_below r _ Hi) as [z Hz]. rewrite (lane_Z _ _ _ Hz).
        by rewrite (proj1 (Hr _ _ Hz)).
      + intros j Hj Hne. destruct (lane_below r _ Hj) as [z Hz].
        rewrite (lane_some _ _ _ Hz). by rewrite (lane_some _ _ _ (proj2 (Hr _ _ Hz) Hne)).
  Qed.

  (** *** The arithmetic *)

  Lemma vector_add_wrap_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ sum : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane sum i = ((lane a i + lane b i) `mod` pow2 (Z.to_nat (bits w)))%nat⌝ -∗
      vlwp tid E (App (of_val ok) (words sum)) Φ) ⊢
    vlwp tid E (vector_add_wrap s w (words a) (words b) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes2_spec _ (λ r x y, pattern r = (pattern x + pattern y) `mod` pow2_bits w)
      with "[H]").
    { intros. apply add_wrap_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    apply Nat2Z.inj. rewrite Nat2Z.inj_mod Nat2Z.inj_add width_pow2.
    rewrite !(lane_Z _ _ _ Hx) (lane_Z _ _ _ Hy) (lane_Z _ _ _ Hz). by eapply Hr.
  Qed.

  Lemma vector_sub_wrap_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ diff : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane diff i = ((lane a i + (pow2 (Z.to_nat (bits w)) - lane b i))
          `mod` pow2 (Z.to_nat (bits w)))%nat⌝ -∗
      vlwp tid E (App (of_val ok) (words diff)) Φ) ⊢
    vlwp tid E (vector_sub_wrap s w (words a) (words b) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes2_spec _ (λ r x y,
      pattern r = (pattern x + (pow2_bits w - pattern y)) `mod` pow2_bits w) with "[H]").
    { intros. apply sub_wrap_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    pose proof (lane_bound b i).
    apply Nat2Z.inj. rewrite Nat2Z.inj_mod Nat2Z.inj_add Nat2Z.inj_sub; [|lia].
    rewrite width_pow2.
    rewrite !(lane_Z _ _ _ Hx) (lane_Z _ _ _ Hy) (lane_Z _ _ _ Hz). by eapply Hr.
  Qed.

  Lemma vector_mul_wrap_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ product : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane product i = ((lane a i * lane b i) `mod` pow2 (Z.to_nat (bits w)))%nat⌝ -∗
      vlwp tid E (App (of_val ok) (words product)) Φ) ⊢
    vlwp tid E (vector_mul_wrap s w (words a) (words b) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes2_spec _ (λ r x y, pattern r = (pattern x * pattern y) `mod` pow2_bits w)
      with "[H]").
    { intros. apply mul_wrap_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    apply Nat2Z.inj. rewrite Nat2Z.inj_mod Nat2Z.inj_mul width_pow2.
    rewrite !(lane_Z _ _ _ Hx) (lane_Z _ _ _ Hy) (lane_Z _ _ _ Hz). by eapply Hr.
  Qed.

  Lemma vector_min_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        value_of s w (lane result i) =
        Z.min (value_of s w (lane a i)) (value_of s w (lane b i))⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_min (words a) (words b) ok) Φ.
  Proof.
    iIntros "H". iApply (lanes2_spec _ Min with "[H]").
    { intros. apply min_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    rewrite (value_of_lane _ _ _ Hx) (value_of_lane _ _ _ Hy) (value_of_lane _ _ _ Hz).
    apply Min_int. by eapply Hr.
  Qed.

  Lemma vector_max_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        value_of s w (lane result i) =
        Z.max (value_of s w (lane a i)) (value_of s w (lane b i))⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_max (words a) (words b) ok) Φ.
  Proof.
    iIntros "H". iApply (lanes2_spec _ Max with "[H]").
    { intros. apply max_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    rewrite (value_of_lane _ _ _ Hx) (value_of_lane _ _ _ Hy) (value_of_lane _ _ _ Hz).
    apply Max_int. by eapply Hr.
  Qed.

  (** *** The bits *)

  Local Lemma bits_op_spec {s w} op (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r =
          Z.of_nat (bitwise op (Z.to_nat (bits w))
            (Z.to_nat (pattern a)) (Z.to_nat (pattern b)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (bits_exact op #(int_of a) #(int_of b)) Φ.
  Proof. destruct op; [apply and_spec|apply or_spec|apply xor_spec]. Qed.

  Lemma vector_bits_spec {s w l} op (a b : vector s w l) ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane result i = bitwise op (Z.to_nat (bits w)) (lane a i) (lane b i)⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_bits_op op (words a) (words b) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes2_spec _ (λ r x y, pattern r = Z.of_nat (bitwise op (Z.to_nat (bits w))
      (Z.to_nat (pattern x)) (Z.to_nat (pattern y)))) with "[H]").
    { intros. apply bits_op_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    rewrite (lane_some _ _ _ Hx) (lane_some _ _ _ Hy) (lane_some _ _ _ Hz).
    rewrite (Hr i x y z Hx Hy Hz). lia.
  Qed.

  Lemma vector_and_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane result i = bitwise BitAnd (Z.to_nat (bits w)) (lane a i) (lane b i)⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_bits_op BitAnd (words a) (words b) ok) Φ.
  Proof. apply vector_bits_spec. Qed.

  Lemma vector_or_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane result i = bitwise BitOr (Z.to_nat (bits w)) (lane a i) (lane b i)⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_bits_op BitOr (words a) (words b) ok) Φ.
  Proof. apply vector_bits_spec. Qed.

  Lemma vector_xor_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane result i = bitwise BitXor (Z.to_nat (bits w)) (lane a i) (lane b i)⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_bits_op BitXor (words a) (words b) ok) Φ.
  Proof. apply vector_bits_spec. Qed.

  Lemma vector_not_spec {s w l} (a : vector s w l) ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane result i = (pow2 (Z.to_nat (bits w)) - 1 - lane a i)%nat⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_not s w (words a) ok) Φ.
  Proof.
    iIntros "H". iApply (lanes1_spec _ Complement with "[H]").
    { intros. apply not_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below r i Hi) as [z Hz].
    pose proof (lane_bound a i).
    apply Nat2Z.inj. rewrite !Nat2Z.inj_sub; [|lia..].
    rewrite width_pow2 (lane_Z _ _ _ Hx) (lane_Z _ _ _ Hz).
    apply Complement_pattern. by eapply Hr.
  Qed.

  Lemma vector_shl_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ i, (i < count l)%nat → (lane b i < Z.to_nat (bits w))%nat) →
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane result i =
        ((lane a i * pow2 (lane b i)) `mod` pow2 (Z.to_nat (bits w)))%nat⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_shl s w (words a) (words b) ok) Φ.
  Proof.
    iIntros (Hs) "H".
    iApply (lanes2_spec _ (λ r x y, ∀ k : nat, Z.of_nat k = pattern y →
      pattern r = (pattern x * 2 ^ Z.of_nat k) `mod` pow2_bits w) with "[H]").
    { intros i x y Ψ Hx Hy.
      assert (i < count l)%nat as Hi.
      { rewrite -(vlanes_length a). by eapply lookup_lt_Some. }
      specialize (Hs i Hi). rewrite (lane_some _ _ _ Hy) in Hs.
      destruct (shift_lane y Hs) as (Hc & Hsh & Hk).
      iIntros "H". iApply shl_spec; [done..|]. iNext. iIntros (r Hr).
      iApply "H". iPureIntro. intros k Hk'. rewrite Hr. do 3 f_equal. lia. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    apply Nat2Z.inj. rewrite Nat2Z.inj_mod Nat2Z.inj_mul width_pow2 pow2_Z.
    rewrite (lane_Z _ _ _ Hx) (lane_Z _ _ _ Hz). eapply Hr; [done..|].
    by rewrite (lane_Z _ _ _ Hy).
  Qed.

  Lemma vector_shr_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ i, (i < count l)%nat → (lane b i < Z.to_nat (bits w))%nat) →
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        value_of s w (lane result i) =
        int_floor (value_of s w (lane a i)) (pow2 (lane b i))⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_shr (words a) (words b) ok) Φ.
  Proof.
    iIntros (Hs) "H".
    iApply (lanes2_spec _ (λ r x y, ∀ k : nat, Z.of_nat k = pattern y →
      int_of r = int_of x `div` 2 ^ Z.of_nat k) with "[H]").
    { intros i x y Ψ Hx Hy.
      assert (i < count l)%nat as Hi.
      { rewrite -(vlanes_length a). by eapply lookup_lt_Some. }
      specialize (Hs i Hi). rewrite (lane_some _ _ _ Hy) in Hs.
      destruct (shift_lane y Hs) as (Hc & Hsh & Hk).
      iIntros "H". iApply shr_spec; [done..|]. iNext. iIntros (r Hr).
      iApply "H". iPureIntro. intros k Hk'.
      assert (k = shift y) as -> by lia.
      destruct s; rewrite /ShiftedRight in Hr; [|done].
      rewrite !int_nat Hr Nat2Z.inj_div Nat2Z.inj_pow. done. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    rewrite (value_of_lane _ _ _ Hx) (value_of_lane _ _ _ Hz).
    rewrite int_floor_div; [|apply Nat2Z.inj_lt; rewrite pow2_Z; simpl; lia].
    rewrite pow2_Z. eapply Hr; [done..|]. by rewrite (lane_Z _ _ _ Hy).
  Qed.

  Lemma vector_rotate_left_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane result i =
        rotation (Z.to_nat (bits w)) (lane b i `mod` Z.to_nat (bits w)) (lane a i)⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_rotate_left s w (words a) (words b) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes2_spec _ (λ r x y, pattern r = Z.of_nat (rotation (Z.to_nat (bits w))
      (Z.to_nat (pattern y) `mod` Z.to_nat (bits w)) (Z.to_nat (pattern x)))) with "[H]").
    { intros. apply rotate_left_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    rewrite (lane_some _ _ _ Hx) (lane_some _ _ _ Hy) (lane_some _ _ _ Hz).
    rewrite (Hr i x y z Hx Hy Hz). lia.
  Qed.

  Lemma vector_rotate_right_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane result i =
        rotation (Z.to_nat (bits w))
          (Z.to_nat (bits w) - lane b i `mod` Z.to_nat (bits w)) (lane a i)⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_rotate_right s w (words a) (words b) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes2_spec _ (λ r x y, pattern r = Z.of_nat (rotation (Z.to_nat (bits w))
      (Z.to_nat (bits w) - Z.to_nat (pattern y) `mod` Z.to_nat (bits w))
      (Z.to_nat (pattern x)))) with "[H]").
    { intros. apply rotate_right_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    rewrite (lane_some _ _ _ Hx) (lane_some _ _ _ Hy) (lane_some _ _ _ Hz).
    rewrite (Hr i x y z Hx Hy Hz). lia.
  Qed.

  (** *** The counts and the orders of bytes and of bits *)

  Lemma vector_popcount_spec {s w l} (a : vector s w l) ok tid E Φ :
    (∀ counts : vector s w l,
      ⌜∀ i, (i < count l)%nat → lane counts i = ones (Z.to_nat (bits w)) (lane a i)⌝ -∗
      vlwp tid E (App (of_val ok) (words counts)) Φ) ⊢
    vlwp tid E (vector_popcount w (words a) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes1_spec _ (λ r x,
      int_of r = Z.of_nat (ones (Z.to_nat (bits w)) (Z.to_nat (pattern x)))) with "[H]").
    { intros. apply popcount_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below r i Hi) as [z Hz].
    rewrite (lane_some _ _ _ Hx) (lane_some _ _ _ Hz).
    pose proof (Hr i x z Hx Hz) as Hc.
    pose proof (ctpop_bound (Z.to_nat (bits w)) (Z.of_nat (Z.to_nat (pattern x)))) as Hb.
    rewrite -ones_ctpop bits_of_width -Hc in Hb.
    rewrite count_pattern; [|lia]. rewrite Hc. lia.
  Qed.

  Lemma vector_clz_spec {s w l} (a : vector s w l) ok tid E Φ :
    (∀ counts : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane counts i = leading_zeros (Z.to_nat (bits w)) (lane a i)⌝ -∗
      vlwp tid E (App (of_val ok) (words counts)) Φ) ⊢
    vlwp tid E (vector_clz w (words a) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes1_spec _ (λ r x,
      int_of r = Z.of_nat (leading_zeros (Z.to_nat (bits w)) (Z.to_nat (pattern x))))
      with "[H]").
    { intros. apply clz_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below r i Hi) as [z Hz].
    rewrite (lane_some _ _ _ Hx) (lane_some _ _ _ Hz).
    pose proof (Hr i x z Hx Hz) as Hc.
    pose proof (pattern_bound x).
    assert (int_of z ≤ bits w).
    { rewrite Hc leading_zeros_ctlz.
      - pose proof (ctlz_bound (Z.to_nat (bits w)) (Z.of_nat (Z.to_nat (pattern x)))).
        rewrite bits_of_width in H0. lia.
      - rewrite bits_of_width -pow2_bits_unfold. lia. }
    rewrite count_pattern; [|lia]. rewrite Hc. lia.
  Qed.

  Lemma vector_ctz_spec {s w l} (a : vector s w l) ok tid E Φ :
    (∀ counts : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane counts i = trailing_zeros (Z.to_nat (bits w)) (lane a i)⌝ -∗
      vlwp tid E (App (of_val ok) (words counts)) Φ) ⊢
    vlwp tid E (vector_ctz w (words a) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes1_spec _ (λ r x,
      int_of r = Z.of_nat (trailing_zeros (Z.to_nat (bits w)) (Z.to_nat (pattern x))))
      with "[H]").
    { intros. apply ctz_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below r i Hi) as [z Hz].
    rewrite (lane_some _ _ _ Hx) (lane_some _ _ _ Hz).
    pose proof (Hr i x z Hx Hz) as Hc.
    pose proof (cttz_bound (Z.to_nat (bits w)) (Z.of_nat (Z.to_nat (pattern x)))) as Hb.
    rewrite -trailing_zeros_cttz bits_of_width -Hc in Hb.
    rewrite count_pattern; [|lia]. rewrite Hc. lia.
  Qed.

  Lemma vector_bswap_spec {s w l} (a : vector s w l) ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane result i = reverse_digits 8 (Z.to_nat (bits w) / 8) (lane a i)⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_bswap s w (words a) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes1_spec _ (λ r x, pattern r =
      Z.of_nat (reverse_digits 8 (Z.to_nat (bits w) / 8) (Z.to_nat (pattern x))))
      with "[H]").
    { intros. apply bswap_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below r i Hi) as [z Hz].
    rewrite (lane_some _ _ _ Hx) (lane_some _ _ _ Hz) (Hr i x z Hx Hz). lia.
  Qed.

  Lemma vector_bitreverse_spec {s w l} (a : vector s w l) ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane result i = reverse_digits 1 (Z.to_nat (bits w)) (lane a i)⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_bitreverse s w (words a) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes1_spec _ (λ r x, pattern r =
      Z.of_nat (reverse_digits 1 (Z.to_nat (bits w)) (Z.to_nat (pattern x)))) with "[H]").
    { intros. apply bitreverse_spec. }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below r i Hi) as [z Hz].
    rewrite (lane_some _ _ _ Hx) (lane_some _ _ _ Hz) (Hr i x z Hx Hz). lia.
  Qed.

  (** *** Masks *)

  (** A lane of a mask: all ones where [holds], and zero where not. *)
  Local Lemma mask_spec {s w} (holds : bool) Φ tid E :
    ▷ (∀ r : integer s w,
        ⌜pattern r = if holds then pow2_bits w - 1 else 0⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (if: #holds then #(true_word s w) else #0)%E Φ.
  Proof.
    iIntros "H". vlwp_if. destruct holds; iApply (vlwp_value _ _ _ (LitV _)).
    - iApply ("H" $! (integer_of _ (true_word_range s w))). iPureIntro.
      apply true_word_pattern.
    - iApply ("H" $! (integer_of _ (zero_range s w))). iPureIntro. apply zero_pattern.
  Qed.

  Local Lemma mask_lane_pattern {s w} (r : integer s w) (holds : bool) :
    pattern r = (if holds then pow2_bits w - 1 else 0) →
    Z.to_nat (pattern r) = mask_lane w holds.
  Proof.
    intros ->. rewrite /mask_lane. destruct holds; [|done].
    pose proof (pow2_bits_nat w). lia.
  Qed.

  Lemma vector_lt_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ mask : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane mask i =
        mask_lane w (int_before (value_of s w (lane a i)) (value_of s w (lane b i)))⌝ -∗
      vlwp tid E (App (of_val ok) (words mask)) Φ) ⊢
    vlwp tid E (vector_lt s w (words a) (words b) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes2_spec _ (λ r x y, pattern r =
      if bool_decide (int_of x < int_of y) then pow2_bits w - 1 else 0) with "[H]").
    { intros i x y Ψ _ _. iIntros "H". simpl. vlwp_op. iApply mask_spec. iNext. iExact "H". }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    rewrite (lane_some _ _ _ Hz) (value_of_lane _ _ _ Hx) (value_of_lane _ _ _ Hy).
    apply mask_lane_pattern. rewrite (Hr i x y z Hx Hy Hz).
    rewrite /int_before. case_bool_decide; case_decide; done || lia.
  Qed.

  Lemma vector_eq_spec {s w l} (a b : vector s w l) ok tid E Φ :
    (∀ mask : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane mask i = mask_lane w (nat_same (lane a i) (lane b i))⌝ -∗
      vlwp tid E (App (of_val ok) (words mask)) Φ) ⊢
    vlwp tid E (vector_eq s w (words a) (words b) ok) Φ.
  Proof.
    iIntros "H".
    iApply (lanes2_spec _ (λ r x y, pattern r =
      if bool_decide (int_of x = int_of y) then pow2_bits w - 1 else 0) with "[H]").
    { intros i x y Ψ _ _. iIntros "H". simpl. vlwp_op. iApply mask_spec. iNext. iExact "H". }
    iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
    destruct (lane_below a i Hi) as [x Hx], (lane_below b i Hi) as [y Hy],
      (lane_below r i Hi) as [z Hz].
    rewrite (lane_some _ _ _ Hz) (lane_some _ _ _ Hx) (lane_some _ _ _ Hy).
    apply mask_lane_pattern. rewrite (Hr i x y z Hx Hy Hz).
    pose proof (pattern_bound x). pose proof (pattern_bound y).
    rewrite /nat_same. case_bool_decide as Hxy.
    - assert (x = y) as -> by (by apply int_inj). by rewrite !Nat.sub_diag.
    - destruct (_ - _ + (_ - _))%nat eqn:Ed; [|done].
      exfalso. apply Hxy. f_equal. apply pattern_inj. lia.
  Qed.

  Lemma vector_select_spec {ms s w l} (mask : vector ms w l) (a b : vector s w l)
      ok tid E Φ :
    (∀ result : vector s w l,
      ⌜∀ i, (i < count l)%nat →
        lane result i = pick (top_set w (lane mask i)) (lane a i) (lane b i)⌝ -∗
      vlwp tid E (App (of_val ok) (words result)) Φ) ⊢
    vlwp tid E (vector_select w (words mask) (words a) (words b) ok) Φ.
  Proof.
    iIntros "H". rewrite /vector_select.
    iApply (lanes_spec (l := l) ok _ (λ i r, ∀ m x y, vlanes mask !! i = Some m →
      vlanes a !! i = Some x → vlanes b !! i = Some y →
      r = if top_set w (Z.to_nat (pattern m)) then x else y) with "[H]").
    - rewrite length_zip_with length_zip /words !length_fmap !vlanes_length. lia.
    - intros i e Ψ He.
      apply lookup_zip_with_Some in He as (em & [ex ey] & -> & Hm & Hab).
      apply lookup_zip_Some in Hab as [Ha Hb].
      rewrite /words !list_lookup_fmap in Hm Ha Hb.
      destruct (vlanes mask !! i) as [m|] eqn:Em, (vlanes a !! i) as [x|] eqn:Ex,
        (vlanes b !! i) as [y|] eqn:Ey; simplify_eq/=.
      iIntros "H". rewrite /top_lane. vlwp_op. vlwp_op. vlwp_if.
      fold (pattern m). pose proof (pattern_bound m).
      case_bool_decide as Hc; iApply (vlwp_value _ _ _ (LitV _)); iApply "H";
        iPureIntro; intros ??? [= <-] [= <-] [= <-]; rewrite top_set_high;
        case_bool_decide; done || lia.
    - iIntros (r Hr). iApply "H". iPureIntro. intros i Hi.
      destruct (lane_below mask i Hi) as [m Hm], (lane_below a i Hi) as [x Hx],
        (lane_below b i Hi) as [y Hy], (lane_below r i Hi) as [z Hz].
      rewrite (lane_some _ _ _ Hm) (lane_some _ _ _ Hx) (lane_some _ _ _ Hy)
        (lane_some _ _ _ Hz) (Hr i z Hz m x y Hm Hx Hy).
      rewrite /pick. by destruct (top_set _ _).
  Qed.

  (** *** Reductions *)

  (** One step of each fold: the step named, then the scalar operation. *)
  Local Lemma add_step {s w} (acc x : integer s w) tid E Ψ :
    (∀ r : integer s w,
      ⌜pattern r = (pattern acc + pattern x) `mod` pow2_bits w⌝ -∗ Ψ #(int_of r)) ⊢
    vlwp tid E (let: "acc" := #(int_of acc) in add_wrap s w "acc" #(int_of x))%E Ψ.
  Proof.
    iIntros "H". destruct s; rewrite /add_wrap /wrap; vlwp_let;
      iApply (add_wrap_spec acc x); iNext; iExact "H".
  Qed.

  Local Lemma bits_step {s w} op (acc x : integer s w) tid E Ψ :
    (∀ r : integer s w,
      ⌜pattern r = Z.of_nat (bitwise op (Z.to_nat (bits w))
        (Z.to_nat (pattern acc)) (Z.to_nat (pattern x)))⌝ -∗ Ψ #(int_of r)) ⊢
    vlwp tid E (let: "acc" := #(int_of acc) in bits_exact op "acc" #(int_of x))%E Ψ.
  Proof.
    iIntros "H". rewrite /bits_exact. vlwp_let.
    iApply (bits_op_spec op acc x). iNext. iExact "H".
  Qed.

  Local Lemma min_step {s w} (acc x : integer s w) tid E Ψ :
    (∀ r : integer s w, ⌜Min r acc x⌝ -∗ Ψ #(int_of r)) ⊢
    vlwp tid E (let: "acc" := #(int_of acc) in min "acc" #(int_of x))%E Ψ.
  Proof.
    iIntros "H". rewrite /min. vlwp_let. iApply (min_spec acc x). iNext. iExact "H".
  Qed.

  Local Lemma max_step {s w} (acc x : integer s w) tid E Ψ :
    (∀ r : integer s w, ⌜Max r acc x⌝ -∗ Ψ #(int_of r)) ⊢
    vlwp tid E (let: "acc" := #(int_of acc) in max "acc" #(int_of x))%E Ψ.
  Proof.
    iIntros "H". rewrite /max. vlwp_let. iApply (max_spec acc x). iNext. iExact "H".
  Qed.

  Lemma vector_reduce_add_spec {s w l} (v : vector s w l) tid E Φ :
    (∀ sum : integer s w,
      ⌜pattern sum =
        Z.of_nat (sum_lanes v (count l) `mod` pow2 (Z.to_nat (bits w)))⌝ -∗
      Φ #(int_of sum)) ⊢
    vlwp tid E (vector_reduce_add s w (words v)) Φ.
  Proof.
    iIntros "H". rewrite /vector_reduce_add /words.
    change (#0)%E with (#(int_of (integer_of (s := s) (w := w) 0 (zero_range s w))))%E.
    assert (∀ z : Z, Closed ["acc"] (add_wrap s w "acc" #z)) as Hc
      by (intros; destruct s; rewrite /add_wrap /wrap; solve_closed).
    iApply (fold_lanes_spec _ Hc
      (λ k r, pattern r = Z.of_nat (sum_lanes v k) `mod` pow2_bits w) with "[H]").
    - simpl. rewrite /pattern /=. done.
    - intros i acc x Ψ Hacc Hx. iIntros "H". iApply add_step.
      iIntros (r Hr). iApply "H". iPureIntro. rewrite Hr Hacc /=.
      rewrite (Nat.add_comm (lane v i)) Nat2Z.inj_add (lane_Z _ _ _ Hx) Zplus_mod_idemp_l. done.
    - iIntros (r Hr). iApply "H". iPureIntro.
      rewrite vlanes_length in Hr. by rewrite Nat2Z.inj_mod width_pow2.
  Qed.

  Lemma vector_reduce_bits_spec {s w l} op (v : vector s w l) tid E Φ :
    (∀ result : integer s w,
      ⌜pattern result = Z.of_nat (bits_lanes op v (count l))⌝ -∗
      Φ #(int_of result)) ⊢
    vlwp tid E (vector_reduce_bits s w op (words v)) Φ.
  Proof.
    iIntros "H". rewrite /vector_reduce_bits /words.
    assert (in_range s w (bits_start s w op)) as Hs.
    { destruct op; [apply true_word_range|apply zero_range..]. }
    change (#(bits_start s w op))%E with (#(int_of (integer_of (s := s) (w := w) _ Hs)))%E.
    assert (∀ z : Z, Closed ["acc"] (bits_exact op "acc" #z)) as Hc
      by (intros; rewrite /bits_exact; solve_closed).
    iApply (fold_lanes_spec _ Hc
      (λ k r, pattern r = Z.of_nat (bits_lanes op v k)) with "[H]").
    - rewrite /pattern /=. destruct op; rewrite /bits_start /=.
      + rewrite true_word_pattern pow2_bits_nat. done.
      + apply zero_pattern.
      + apply zero_pattern.
    - intros i acc x Ψ Hacc Hx. iIntros "H". iApply bits_step.
      iIntros (r Hr). iApply "H". iPureIntro. rewrite Hr Hacc /= Nat2Z.id.
      by rewrite (lane_some _ _ _ Hx).
    - iIntros (r Hr). iApply "H". iPureIntro. by rewrite vlanes_length in Hr.
  Qed.

  Lemma vector_reduce_and_spec {s w l} (v : vector s w l) tid E Φ :
    (∀ result : integer s w,
      ⌜pattern result = Z.of_nat (bits_lanes BitAnd v (count l))⌝ -∗
      Φ #(int_of result)) ⊢
    vlwp tid E (vector_reduce_bits s w BitAnd (words v)) Φ.
  Proof. apply vector_reduce_bits_spec. Qed.

  Lemma vector_reduce_or_spec {s w l} (v : vector s w l) tid E Φ :
    (∀ result : integer s w,
      ⌜pattern result = Z.of_nat (bits_lanes BitOr v (count l))⌝ -∗
      Φ #(int_of result)) ⊢
    vlwp tid E (vector_reduce_bits s w BitOr (words v)) Φ.
  Proof. apply vector_reduce_bits_spec. Qed.

  Lemma vector_reduce_xor_spec {s w l} (v : vector s w l) tid E Φ :
    (∀ result : integer s w,
      ⌜pattern result = Z.of_nat (bits_lanes BitXor v (count l))⌝ -∗
      Φ #(int_of result)) ⊢
    vlwp tid E (vector_reduce_bits s w BitXor (words v)) Φ.
  Proof. apply vector_reduce_bits_spec. Qed.

  (** Lane 0 is where [reduce_min] and [reduce_max] start. *)
  Local Lemma first_lane {s w l} (v : vector s w l) :
    ∃ x, vlanes v !! 0%nat = Some x ∧
      default (#0)%E (head (words v)) = (#(int_of x))%E.
  Proof.
    destruct (lane_below v 0) as [x Hx]; [pose proof (count_two l); lia|].
    exists x. split; [done|]. rewrite /words.
    destruct (vlanes v); simplify_eq/=. done.
  Qed.

  Lemma vector_reduce_min_spec {s w l} (v : vector s w l) tid E Φ :
    (∀ least : integer s w,
      ⌜int_of least = least_lanes v (count l)⌝ -∗ Φ #(int_of least)) ⊢
    vlwp tid E (vector_reduce_min (words v)) Φ.
  Proof.
    iIntros "H". destruct (first_lane v) as (x0 & Hx0 & Hh).
    rewrite /vector_reduce_min Hh /words.
    assert (∀ z : Z, Closed ["acc"] (min "acc" #z)) as Hc
      by (intros; rewrite /min; solve_closed).
    iApply (fold_lanes_spec _ Hc (λ k r, int_of r = least_lanes v k) with "[H]").
    - by rewrite /= (value_of_lane _ _ _ Hx0).
    - intros i acc x Ψ Hacc Hx. iIntros "H". iApply min_step.
      iIntros (r Hr). iApply "H". iPureIntro.
      rewrite (Min_int _ _ _ Hr) Hacc /= (value_of_lane _ _ _ Hx). done.
    - iIntros (r Hr). iApply "H". iPureIntro. by rewrite vlanes_length in Hr.
  Qed.

  Lemma vector_reduce_max_spec {s w l} (v : vector s w l) tid E Φ :
    (∀ greatest : integer s w,
      ⌜int_of greatest = greatest_lanes v (count l)⌝ -∗ Φ #(int_of greatest)) ⊢
    vlwp tid E (vector_reduce_max (words v)) Φ.
  Proof.
    iIntros "H". destruct (first_lane v) as (x0 & Hx0 & Hh).
    rewrite /vector_reduce_max Hh /words.
    assert (∀ z : Z, Closed ["acc"] (max "acc" #z)) as Hc
      by (intros; rewrite /max; solve_closed).
    iApply (fold_lanes_spec _ Hc (λ k r, int_of r = greatest_lanes v k) with "[H]").
    - by rewrite /= (value_of_lane _ _ _ Hx0).
    - intros i acc x Ψ Hacc Hx. iIntros "H". iApply max_step.
      iIntros (r Hr). iApply "H". iPureIntro.
      rewrite (Max_int _ _ _ Hr) Hacc /= (value_of_lane _ _ _ Hx). done.
    - iIntros (r Hr). iApply "H". iPureIntro. by rewrite vlanes_length in Hr.
  Qed.
End simd.
