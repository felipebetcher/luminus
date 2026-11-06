(** The integers of every width: [Integer(sign, width)] of [fixed_integers.lus],
    and its operations, as programs over the pure operators of the machine.

    A word of the machine is an integer with no width. An integer of a sign
    and a width is a word in the range of its type ([integer]), so [int] is
    the word and [nat] is the word of an unsigned type as a natural number.
    The bounds and the two injectivity facts follow.

    An operation is an expression over [+], [-], [*], [`mod`], [≤], [<] and
    [=] of the machine. An operand is a word or a name: an operation may
    write it more than once.

    - An exact form is the operator alone: what it owes says that the word
      it gives is in the range.
    - A wrapping form takes the result modulo [2 ^ bits]. On a signed type
      it adds [2 ^ (bits - 1)] before and takes it away after.
    - A checked form compares the result with the two ends of the range. It
      ends in one of two calls, [ok] with the result or [err] with nothing:
      the two branches of a [match] on what the extern gives.
    - The machine has no quotient. A division is a program: [udiv] halves
      the quotient by doubling the divisor, and [sdiv] divides the two
      distances from zero and puts the sign back.

    The numbers of [Nat] next to a power of two are read in [Z], where they
    are not below zero: [Fits] on an unsigned type, and [pattern].

    The bytes of an integer, [low_byte] and [from_numbers] of
    [std/bytes.lus], are here too: they are integers of a width. *)

From Stdlib Require Import Zquot.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus.atomics Require Export shared.
From luminus Require Import access instructions builtin wide.
From luminus.threads Require Import soundness.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.

#[local] Open Scope Z_scope.

(** ** The types *)

Inductive sign := Unsigned | Signed.
Inductive width := W8 | W16 | W32 | W64.

Definition bits (w : width) : Z :=
  match w with W8 => 8 | W16 => 16 | W32 => 32 | W64 => 64 end.

(** [pow2(bits(width))], and one past the highest value of a signed type. *)
Definition pow2_bits (w : width) : Z := 2 ^ bits w.
Definition int_high (w : width) : Z := 2 ^ (bits w - 1).
Definition int_low (w : width) : Z := - int_high w.

Lemma pow2_bits_high w : pow2_bits w = 2 * int_high w.
Proof. by destruct w. Qed.
Lemma int_high_pos w : 0 < int_high w.
Proof. by destruct w. Qed.

Definition range_low (s : sign) (w : width) : Z :=
  match s with Unsigned => 0 | Signed => int_low w end.
Definition range_high (s : sign) (w : width) : Z :=
  match s with Unsigned => pow2_bits w | Signed => int_high w end.

Lemma pow2_bits_unfold w : pow2_bits w = 2 ^ bits w.
Proof. done. Qed.
Lemma int_high_unfold w : int_high w = 2 ^ (bits w - 1).
Proof. done. Qed.
Lemma bits_pos w : 0 < bits w.
Proof. by destruct w. Qed.

Global Opaque pow2_bits int_high.

Definition in_range (s : sign) (w : width) (z : Z) : Prop :=
  range_low s w ≤ z < range_high s w.

Global Instance in_range_dec s w z : Decision (in_range s w z).
Proof. rewrite /in_range. apply _. Defined.

Lemma range_bounds s w :
  range_low s w ≤ 0 < range_high s w ∧
  range_high s w - range_low s w = pow2_bits w.
Proof.
  pose proof (pow2_bits_high w). pose proof (int_high_pos w).
  destruct s; rewrite /= /int_low; lia.
Qed.

(** An integer of a sign and a width: a word in the range of its type. The
    range is a boolean, so two integers with one word are equal. *)
Record integer (s : sign) (w : width) := Integer {
  int_of : Z;
  integer_range : bool_decide (in_range s w int_of);
}.
Global Arguments int_of {_ _} _.

Section values.
  Context {s : sign} {w : width}.
  Implicit Types (a b x : integer s w).

  Lemma int_range x : in_range s w (int_of x).
  Proof. destruct x as [z Hz]. exact (bool_decide_unpack _ Hz). Qed.

  Definition integer_of (z : Z) (Hz : in_range s w z) : integer s w :=
    Integer s w z (bool_decide_pack _ Hz).

  Lemma integer_eq a b : int_of a = int_of b → a = b.
  Proof.
    destruct a as [x Hx], b as [y Hy]; simpl. intros ->. f_equal.
    apply proof_irrel.
  Qed.
End values.

(** [nat(x)] and [int(x)]: the value of an integer. *)
Definition nat_of {w} (x : integer Unsigned w) : nat := Z.to_nat (int_of x).

Lemma int_nat w (x : integer Unsigned w) : int_of x = Z.of_nat (nat_of x).
Proof. pose proof (int_range x) as [? ?]. rewrite /nat_of. simpl in *. lia. Qed.

Lemma int_range_low s w (x : integer s w) : range_low s w ≤ int_of x.
Proof. by pose proof (int_range x) as [? ?]. Qed.

Lemma int_range_high s w (x : integer s w) : int_of x < range_high s w.
Proof. by pose proof (int_range x) as [? ?]. Qed.

Lemma int_inj s w (a b : integer s w) : int_of a = int_of b → a = b.
Proof. apply integer_eq. Qed.

(** [nat_bound] and [nat_inj] are proved in the library from the three
    above and [int_nat]. The model keeps them for its own proofs. *)
Lemma nat_bound w (x : integer Unsigned w) : Z.of_nat (nat_of x) < pow2_bits w.
Proof. rewrite -int_nat. apply (int_range_high Unsigned). Qed.

Lemma nat_inj w (a b : integer Unsigned w) : nat_of a = nat_of b → a = b.
Proof. intros H. apply int_inj. rewrite !int_nat. by rewrite H. Qed.

(** [pattern]: the bits of an integer as a number below [pow2_bits]. *)
Definition pattern {s w} (x : integer s w) : Z := int_of x `mod` pow2_bits w.

Lemma pattern_bound {s w} (x : integer s w) : 0 ≤ pattern x < pow2_bits w.
Proof.
  apply Z.mod_pos_bound. pose proof (pow2_bits_high w).
  pose proof (int_high_pos w). lia.
Qed.

Lemma pattern_unsigned w (x : integer Unsigned w) :
  pattern x = Z.of_nat (nat_of x).
Proof.
  rewrite -int_nat /pattern. apply Z.mod_small. apply (int_range x).
Qed.

(** ** What an operation owes and gives *)

Inductive arith := Add | Sub | Mul | Div | Rem.

Definition nat_op (op : arith) (a b : nat) : nat :=
  match op with
  | Add => a + b | Sub => a - b | Mul => a * b
  | Div => a / b | Rem => a `mod` b
  end%nat.

(** On [Int] the quotient is rounded towards zero, and the remainder has
    the sign of the first operand. *)
Definition int_op (op : arith) (x y : Z) : Z :=
  match op with
  | Add => x + y | Sub => x - y | Mul => x * y
  | Div => x `quot` y | Rem => x `rem` y
  end.

Definition Is {s w} (op : arith) :
    integer s w → integer s w → integer s w → Prop :=
  match s with
  | Unsigned => λ r a b, nat_of r = nat_op op (nat_of a) (nat_of b)
  | Signed => λ r a b, int_of r = int_op op (int_of a) (int_of b)
  end.

Definition Fits {s w} (op : arith) : integer s w → integer s w → Prop :=
  match s with
  | Unsigned => λ a b,
      match op with
      | Sub => (nat_of b ≤ nat_of a)%nat
      | _ => Z.of_nat (nat_op op (nat_of a) (nat_of b)) < pow2_bits w
      end
  | Signed => λ a b, int_low w ≤ int_op op (int_of a) (int_of b)
  end.

Definition Under {s w} (op : arith) : integer s w → integer s w → Prop :=
  match s with
  | Unsigned => λ _ _, True
  | Signed => λ a b, int_op op (int_of a) (int_of b) < int_high w
  end.

Definition Misses {s w} (op : arith) (a b : integer s w) : Prop :=
  match s with
  | Unsigned => ¬ Fits op a b
  | Signed => Fits op a b → ¬ Under op a b
  end.

Definition Less {s w} : integer s w → integer s w → Prop :=
  match s with
  | Unsigned => λ a b, (nat_of a < nat_of b)%nat
  | Signed => λ a b, int_of a < int_of b
  end.

Definition NotZero {s w} : integer s w → Prop :=
  match s with
  | Unsigned => λ b, nat_of b ≠ 0%nat
  | Signed => λ b, int_of b ≠ 0
  end.

Definition Divides {s w} : integer s w → integer s w → Prop :=
  match s with
  | Unsigned => λ _ _, True
  | Signed => λ a b, int_of a = int_low w → int_of b ≠ -1
  end.

Definition DivisionMisses {s w} : integer s w → integer s w → Prop :=
  match s with
  | Unsigned => λ _ b, nat_of b = 0%nat
  | Signed => λ a b,
      int_of b ≠ 0 → int_of a = int_low w ∧ int_of b = -1
  end.

(** The three operations on bits, and [bitwise] of the prelude: the
    operation on the low [n] bits of two numbers, bit by bit. *)
Inductive bitwise_op := BitAnd | BitOr | BitXor.

Definition bit (op : bitwise_op) (a b : nat) : nat :=
  match op with
  | BitAnd => match a with O => O | S _ => b end
  | BitOr => match a with O => b | S _ => 1 end
  | BitXor => match a with O => b | S _ => 1 - b end
  end%nat.

Fixpoint bitwise (op : bitwise_op) (n a b : nat) : nat :=
  match n with
  | O => O
  | S n1 =>
      let rest := bitwise op n1 (Nat.div2 a) (Nat.div2 b) in
      (bit op (a `mod` 2) (b `mod` 2) + (rest + rest))%nat
  end.

(** The lesser and the greater of two numbers, and the functions of the
    prelude on the bits of a number: how many are ones, how many zeros stand
    above the highest one and below the lowest one, the digits in the other
    order, and a rotation. Each but the first two and [rotation] takes the
    number apart first. *)
Definition lesser (a b : nat) : nat := (a - (a - b))%nat.
Definition greater (a b : nat) : nat := (b + (a - b))%nat.

Fixpoint ones (w n : nat) : nat :=
  match n with
  | O => O
  | S _ =>
      match w with
      | O => O
      | S w1 => (n `mod` 2 + ones w1 (Nat.div2 n))%nat
      end
  end.

Fixpoint leading_zeros (w n : nat) : nat :=
  match n with
  | O => w
  | S _ =>
      match w with
      | O => O
      | S w1 =>
          match (n / 2 ^ w1)%nat with
          | O => S (leading_zeros w1 n)
          | S _ => O
          end
      end
  end.

Fixpoint trailing_zeros (w n : nat) : nat :=
  match n with
  | O => w
  | S _ =>
      match w with
      | O => O
      | S w1 =>
          match (n `mod` 2)%nat with
          | O => S (trailing_zeros w1 (Nat.div2 n))
          | S _ => O
          end
      end
  end.

Fixpoint reverse_digits (d k n : nat) : nat :=
  match n with
  | O => O
  | S _ =>
      match k with
      | O => O
      | S k1 => (n `mod` 2 ^ d * 2 ^ (d * k1) + reverse_digits d k1 (n / 2 ^ d))%nat
      end
  end.

Definition rotation (w s n : nat) : nat :=
  (n `mod` 2 ^ (w - s) * 2 ^ s + n / 2 ^ (w - s))%nat.

(** What a shift owes: its count is not below zero, and is below the
    width. [shift] is that count. *)
Definition Counts {s w} : integer s w → Prop :=
  match s with
  | Unsigned => λ _, True
  | Signed => λ b, 0 ≤ int_of b
  end.

Definition Shifts {s w} : integer s w → Prop :=
  match s with
  | Unsigned => λ b, (nat_of b < Z.to_nat (bits w))%nat
  | Signed => λ b, int_of b < bits w
  end.

Definition ShiftMisses {s w} (b : integer s w) : Prop :=
  match s with
  | Unsigned => ¬ Shifts b
  | Signed => Counts b → ¬ Shifts b
  end.

Definition shift {s w} : integer s w → nat :=
  match s with
  | Unsigned => λ b, nat_of b
  | Signed => λ b, Z.abs_nat (int_of b)
  end.

(** [int_floor] of the prelude, by a power of two, is the quotient of [Z],
    which is rounded down. *)
Definition ShiftedRight {s w} : integer s w → integer s w → integer s w → Prop :=
  match s with
  | Unsigned => λ r a b, nat_of r = (nat_of a / 2 ^ shift b)%nat
  | Signed => λ r a b, int_of r = int_of a `div` 2 ^ Z.of_nat (shift b)
  end.

(** What [not] gives: every bit flipped. *)
Definition Complement {s w} : integer s w → integer s w → Prop :=
  match s with
  | Unsigned => λ r a, nat_of r = (Z.to_nat (pow2_bits w) - 1 - nat_of a)%nat
  | Signed => λ r a, int_of r = -1 - int_of a
  end.

(** What [min] and [max] give. [int_lesser] and [int_greater] of the
    prelude are [Z.min] and [Z.max]. *)
Definition Min {s w} : integer s w → integer s w → integer s w → Prop :=
  match s with
  | Unsigned => λ r a b, nat_of r = lesser (nat_of a) (nat_of b)
  | Signed => λ r a b, int_of r = Z.min (int_of a) (int_of b)
  end.

Definition Max {s w} : integer s w → integer s w → integer s w → Prop :=
  match s with
  | Unsigned => λ r a b, nat_of r = greater (nat_of a) (nat_of b)
  | Signed => λ r a b, int_of r = Z.max (int_of a) (int_of b)
  end.

(** ** The arithmetic *)

(** The quotient rounded towards zero is, up to the two signs, a number
    that is not below zero and that the divisor times it does not pass. *)
Lemma quot_abs x y :
  y ≠ 0 →
  ∃ d,
    x `quot` y = Z.sgn x * Z.sgn y * d ∧ 0 ≤ d ∧ Z.abs y * d ≤ Z.abs x.
Proof.
  intros Hy. exists (Z.abs x `div` Z.abs y). split; [by apply Z.quot_div|].
  split; [apply Z.div_pos; lia|apply Z.mul_div_le; lia].
Qed.

Lemma quot_bound x y h :
  - h ≤ x < h → y ≠ 0 → (x = - h → y ≠ -1) →
  - h ≤ x `quot` y < h.
Proof.
  intros Hx Hy Hd. destruct (quot_abs x y Hy) as (d & -> & Hd0 & Hd1).
  destruct (Z.abs_spec x) as [[? Hax]|[? Hax]],
           (Z.abs_spec y) as [[? Hay]|[? Hay]];
    rewrite Hax Hay in Hd1;
    destruct (Z.sgn_spec x) as [[? ->]|[[? ->]|[? ->]]],
             (Z.sgn_spec y) as [[? ->]|[[? ->]|[? ->]]]; try lia; try nia.
  all: destruct (decide (x = - h)) as [Hx'|]; [specialize (Hd Hx')|]; nia.
Qed.

Lemma quot_bound_nonneg x y m :
  0 ≤ x < m → 0 ≤ y → y ≠ 0 → 0 ≤ x `quot` y < m.
Proof.
  intros Hx Hy0 Hy. destruct (quot_abs x y Hy) as (d & -> & Hd0 & Hd1).
  rewrite !Z.abs_eq in Hd1; [|lia..]. rewrite (Z.sgn_pos y); [|lia].
  destruct (Z.sgn_spec x) as [[? ->]|[[? ->]|[? ->]]]; try lia; nia.
Qed.

Lemma rem_bound x y h : - h ≤ x < h → y ≠ 0 → - h ≤ x `rem` y < h.
Proof.
  intros Hx Hy. rewrite Z.rem_mod; [|done].
  assert (0 ≤ Z.abs x `mod` Z.abs y < Z.abs y)
    by (apply Z.mod_pos_bound; lia).
  assert (Z.abs x `mod` Z.abs y ≤ Z.abs x) by (apply Z.mod_le; lia).
  destruct (Z.sgn_spec x) as [[? ->]|[[? ->]|[? ->]]]; lia.
Qed.

Lemma rem_bound_nonneg x y m : 0 ≤ x < m → y ≠ 0 → 0 ≤ x `rem` y < m.
Proof.
  intros Hx Hy. rewrite Z.rem_mod; [|done].
  assert (0 ≤ Z.abs x `mod` Z.abs y < Z.abs y)
    by (apply Z.mod_pos_bound; lia).
  assert (Z.abs x `mod` Z.abs y ≤ Z.abs x) by (apply Z.mod_le; lia).
  destruct (Z.sgn_spec x) as [[? ->]|[[? ->]|[? ->]]]; lia.
Qed.

(** The quotient is twice the quotient by twice the divisor, or one more. *)
Lemma div_double x y :
  0 ≤ x → 0 < y →
  let h := x `div` (y + y) in
  (x - (h + h) * y < y → x `div` y = h + h) ∧
  (¬ x - (h + h) * y < y → x `div` y = h + h + 1).
Proof.
  intros Hx Hy h. subst h.
  assert (x `div` (y + y) = (x `div` y) `div` 2) as ->.
  { rewrite Z.div_div; [|lia..]. f_equal; lia. }
  pose proof (Z.div_mod x y). pose proof (Z.mod_pos_bound x y).
  pose proof (Z.div_mod (x `div` y) 2).
  pose proof (Z.mod_pos_bound (x `div` y) 2).
  set (d := x `div` y) in *. set (h := d `div` 2) in *. split; intros; nia.
Qed.

(** The operation of [Nat] on two numbers not below zero is that of [Int]. *)
Lemma nat_int_op op x y :
  0 ≤ x → 0 ≤ y → (op = Sub → y ≤ x) →
  Z.of_nat (nat_op op (Z.to_nat x) (Z.to_nat y)) = int_op op x y.
Proof.
  intros Hx Hy Hs. destruct op; simpl.
  - lia.
  - specialize (Hs eq_refl). lia.
  - rewrite Nat2Z.inj_mul !Z2Nat.id //.
  - rewrite Nat2Z.inj_div !Z2Nat.id //.
    destruct (decide (y = 0)) as [->|].
    + by rewrite Z.div_0_r Zquot_0_r.
    + rewrite Z.quot_div_nonneg //. lia.
  - rewrite Nat2Z.inj_mod !Z2Nat.id //.
    destruct (decide (y = 0)) as [->|].
    + by rewrite Z.mod_0_r Zrem_0_r.
    + rewrite Z.rem_mod_nonneg //. lia.
Qed.

Section arithmetic.
  Context {s : sign} {w : width}.
  Implicit Types (a b r : integer s w).

  (** A result with the word of the operation of [Int] is the result. *)
  Lemma Is_int op r a b :
    int_of r = int_op op (int_of a) (int_of b) → Is op r a b.
  Proof.
    destruct s; [|done]. rewrite /Is. intros Hr.
    pose proof (int_range a) as [? _]. pose proof (int_range b) as [? _].
    pose proof (int_range r) as [? _]. simpl in *.
    apply Nat2Z.inj. rewrite -int_nat Hr /nat_of nat_int_op //.
    intros ->. simpl in *. lia.
  Qed.

  (** What an operation owes says that its word is in the range. *)
  Lemma fits_range op a b :
    Fits op a b → Under op a b →
    in_range s w (int_op op (int_of a) (int_of b)).
  Proof.
    destruct s; [|by split]. rewrite /Fits /in_range /=. intros Hf _.
    pose proof (int_range a) as [? ?]. pose proof (int_range b) as [? ?].
    simpl in *.
    destruct op;
      try (rewrite /nat_of nat_int_op // in Hf; split; [|done]).
    - simpl. lia.
    - rewrite /nat_of in Hf. simpl. lia.
    - simpl. lia.
    - simpl. by apply Z_quot_pos.
    - simpl. destruct (decide (int_of b = 0)) as [->|].
      + by rewrite Zrem_0_r.
      + by apply Z.rem_nonneg.
  Qed.

  Lemma misses_range op a b :
    ¬ in_range s w (int_op op (int_of a) (int_of b)) → Misses op a b.
  Proof.
    intros Hn. pose proof (fits_range op a b) as Hr.
    destruct s; rewrite /Misses.
    - intros Hf. by apply Hn, Hr.
    - intros Hf Hu. by apply Hn, Hr.
  Qed.

  Lemma not_zero_int b : NotZero b ↔ int_of b ≠ 0.
  Proof.
    destruct s; [|done]. rewrite /NotZero /nat_of.
    pose proof (int_range b) as [? _]. simpl in *. lia.
  Qed.

  (** The quotient is in the range: the one that is not is owed. *)
  Lemma quot_range a b :
    NotZero b → Divides a b → in_range s w (int_of a `quot` int_of b).
  Proof.
    rewrite not_zero_int. intros Hb Hd.
    pose proof (int_range a) as Ha. pose proof (int_range b) as [Hbl _].
    destruct s; rewrite /in_range /= /int_low in Ha Hbl Hd |- *.
    - by apply quot_bound_nonneg.
    - by apply quot_bound.
  Qed.

  (** The remainder is in the range, whatever the divisor. *)
  Lemma rem_range a b :
    NotZero b → in_range s w (int_of a `rem` int_of b).
  Proof.
    rewrite not_zero_int. intros Hb. pose proof (int_range a) as Ha.
    destruct s; rewrite /in_range /= /int_low in Ha |- *.
    - by apply rem_bound_nonneg.
    - by apply rem_bound.
  Qed.
End arithmetic.

(** The word of a wrapping form: the one of the range that is the same
    modulo [pow2_bits]. *)
Definition wrap_z (s : sign) (w : width) (z : Z) : Z :=
  match s with
  | Unsigned => z `mod` pow2_bits w
  | Signed => (z + int_high w) `mod` pow2_bits w - int_high w
  end.

Lemma wrap_z_range s w z : in_range s w (wrap_z s w z).
Proof.
  pose proof (int_high_pos w). pose proof (pow2_bits_high w).
  destruct s; rewrite /in_range /wrap_z /= /int_low.
  - apply Z.mod_pos_bound. lia.
  - pose proof (Z.mod_pos_bound (z + int_high w) (pow2_bits w)). lia.
Qed.

Lemma wrap_z_mod s w z :
  wrap_z s w z `mod` pow2_bits w = z `mod` pow2_bits w.
Proof.
  destruct s; rewrite /wrap_z.
  - by rewrite Zmod_mod.
  - rewrite Zminus_mod_idemp_l. f_equal. lia.
Qed.

(** A wrapping form gives the exact result where it fits. *)
Lemma wrap_z_fits s w z : in_range s w z → wrap_z s w z = z.
Proof.
  pose proof (pow2_bits_high w).
  destruct s; rewrite /in_range /wrap_z /= /int_low; intros ?.
  - by apply Z.mod_small.
  - rewrite Z.mod_small; lia.
Qed.

(** ** The bytes of an integer *)

(** The functions of [std/bytes.lus] that name the bytes of an integer,
    written again over [nat] and [Z]. A [Byte] is a [byte] of [types.v]. *)

(** [low_byte(n)]: the lowest byte of [n], a [u8]. *)
Lemma low_byte_range (n : nat) : in_range Unsigned W8 (Z.of_nat n `mod` 256).
Proof.
  rewrite /in_range /= pow2_bits_unfold /=. apply Z.mod_pos_bound. lia.
Qed.

Definition low_byte (n : nat) : integer Unsigned W8 :=
  integer_of (Z.of_nat n `mod` 256) (low_byte_range n).

(** [nat_low_byte]. *)
Lemma nat_low_byte (n : nat) : nat_of (low_byte n) = (n `mod` 256)%nat.
Proof.
  rewrite /nat_of. change (int_of (low_byte n)) with (Z.of_nat n `mod` 256).
  apply Nat2Z.inj. rewrite Z2Nat.id; [|apply Z.mod_pos_bound; lia].
  by rewrite Nat2Z.inj_mod.
Qed.

(** [number(n)]: the byte of a [u8] is its number. *)
Definition u8_byte (x : integer Unsigned W8) : byte := Num (int_of x).

(** [numbers(values)]: a byte for each number. *)
Definition numbers (values : list (integer Unsigned W8)) : list byte :=
  u8_byte <$> values.

(** [digits(n, count)]: the first [count] bytes of [n], the lowest first. *)
Fixpoint digits (n count : nat) : list byte :=
  match count with
  | O => []
  | S rest => u8_byte (low_byte n) :: digits (n `div` 256)%nat rest
  end.

(** [integer_bytes(x)]: the bytes of the pattern of [x], one for each 8
    bits of its width. *)
Definition integer_bytes {s w} (x : integer s w) : list byte :=
  digits (Z.to_nat (pattern x)) (Z.to_nat (bits w `div` 8)).

(** [from_numbers(values)]: the integer whose bytes, the lowest first, are
    [values]. The number they are is [le_num], as a load of several bytes
    reads it. The integer is the one of the range that is that number
    modulo [pow2_bits]: where the values are as many as the bytes of the
    width, the one whose pattern is that number. *)
Definition from_numbers (s : sign) (w : width)
    (values : list (integer Unsigned W8)) : integer s w :=
  integer_of (wrap_z s w (le_num (int_of <$> values))) (wrap_z_range _ _ _).

(** The bytes of a width are the bits of the width. *)
Lemma width_bytes w : 256 ^ Z.to_nat (bits w `div` 8) = pow2_bits w.
Proof. rewrite pow2_bits_unfold. by destruct w. Qed.

Lemma u8_range (x : integer Unsigned W8) : 0 ≤ int_of x < 256.
Proof.
  pose proof (int_range x) as Hx. by rewrite /in_range /= pow2_bits_unfold in Hx.
Qed.

(** The number that [k] values below 256 are is below [256 ^ k]. *)
Lemma le_num_range (values : list (integer Unsigned W8)) :
  0 ≤ le_num (int_of <$> values) < 256 ^ length values.
Proof.
  induction values as [|x values IH]; [simpl; lia|].
  pose proof (u8_range x). rewrite fmap_cons. cbn [le_num length].
  rewrite Nat2Z.inj_succ Z.pow_succ_r; [|lia]. nia.
Qed.

(** The digits of that number are the values. *)
Lemma digits_le_num (values : list (integer Unsigned W8)) :
  digits (Z.to_nat (le_num (int_of <$> values))) (length values) =
  numbers values.
Proof.
  induction values as [|x values IH]; [done|].
  pose proof (u8_range x). pose proof (le_num_range values).
  rewrite fmap_cons. cbn [le_num length digits].
  set (m := le_num (int_of <$> values)) in *.
  have Hlow : int_of (low_byte (Z.to_nat (int_of x + 256 * m))) = int_of x.
  { change (int_of (low_byte ?n)) with (Z.of_nat n `mod` 256).
    rewrite Z2Nat.id; [|lia].
    symmetry. apply (Z.mod_unique_pos _ _ m); lia. }
  have Hhigh : (Z.to_nat (int_of x + 256 * m) `div` 256)%nat = Z.to_nat m.
  { apply Nat2Z.inj. rewrite Nat2Z.inj_div !Z2Nat.id; [|lia..].
    symmetry. apply (Z.div_unique_pos _ _ _ (int_of x)); lia. }
  rewrite /u8_byte Hlow Hhigh IH. done.
Qed.

(** The pattern of [from_numbers] is the number its values are. *)
Lemma pattern_from_numbers s w values :
  length values = Z.to_nat (bits w `div` 8) →
  pattern (from_numbers s w values) = le_num (int_of <$> values).
Proof.
  intros Hlen. pose proof (le_num_range values) as Hm.
  rewrite Hlen width_bytes in Hm.
  rewrite /pattern /from_numbers /= wrap_z_mod. by apply Z.mod_small.
Qed.

(** [bytes_from_numbers]: the bytes of [from_numbers(values)] are
    [numbers(values)], where they are as many as the bytes of the width.
    It holds at both signs and at every width. *)
Lemma bytes_from_numbers s w values :
  length values = Z.to_nat (bits w `div` 8) →
  integer_bytes (from_numbers s w values) = numbers values.
Proof.
  intros Hlen. rewrite /integer_bytes pattern_from_numbers; [|done].
  rewrite -Hlen. apply digits_le_num.
Qed.

(** The digits of [n] are its bytes, as [byte_of] takes them. *)
Lemma digits_byte_of (n count : nat) :
  digits n count = (λ j, Num (byte_of (Z.of_nat n) j)) <$> seq 0 count.
Proof.
  revert n. induction count as [|count IH]; intros n; [done|].
  cbn [digits seq]. rewrite IH fmap_cons -fmap_S_seq -list_fmap_compose.
  f_equal.
  - rewrite /u8_byte. change (int_of (low_byte n)) with (Z.of_nat n `mod` 256).
    by rewrite /byte_of Z.pow_0_r Z.div_1_r.
  - apply list_fmap_ext. intros _ j _. cbv beta delta [compose]. f_equal.
    rewrite /byte_of Nat2Z.inj_div. f_equal.
    rewrite Z.div_div; [|lia|apply Z.pow_pos_nonneg; lia].
    f_equal. rewrite (Nat2Z.inj_succ j) Z.pow_succ_r; lia.
Qed.

(** [integer_bytes] is what a cell of the integer holds: [num_bytes] of
    [types.v], the low bytes of its word. *)
Lemma integer_bytes_num_bytes {s w} (x : integer s w) :
  integer_bytes x = num_bytes (int_of x) (Z.to_nat (bits w `div` 8)).
Proof.
  pose proof (pattern_bound x).
  rewrite /integer_bytes digits_byte_of Z2Nat.id; [|lia].
  rewrite /num_bytes. apply list_fmap_ext. intros i j Hj.
  apply lookup_seq in Hj as [-> Hi]. f_equal.
  rewrite /pattern -width_bytes. apply byte_of_mod_pow. lia.
Qed.

(** The sign as [types.v] names it. *)
Definition signed (s : sign) : bool :=
  match s with Unsigned => false | Signed => true end.

(** [from_numbers] is what the model decodes the bytes of the integer as
    ([num_decode] of [types.v]), where the values are as many as the bytes
    of the width. *)
Lemma from_numbers_decode s w values :
  length values = Z.to_nat (bits w `div` 8) →
  num_decode (signed s) (Z.to_nat (bits w `div` 8)) (numbers values) =
  Some (int_of (from_numbers s w values)).
Proof.
  intros Hlen. pose proof (le_num_range values) as Hm.
  rewrite Hlen width_bytes in Hm.
  rewrite /num_decode.
  have -> : mapM num_of (numbers values) = Some (int_of <$> values).
  { clear. induction values as [|x values IH]; [done|]. by rewrite /= IH. }
  rewrite /= /from_pattern width_bytes. f_equal.
  set (m := le_num (int_of <$> values)) in *.
  pose proof (pow2_bits_high w). pose proof (int_high_pos w).
  destruct s; rewrite /wrap_z /=.
  - by rewrite Z.mod_small.
  - case_bool_decide.
    + have -> : ((m + int_high w) `mod` pow2_bits w = m - int_high w).
      { symmetry. apply (Z.mod_unique_pos _ _ 1); lia. }
      lia.
    + rewrite Z.mod_small; lia.
Qed.

(** ** The bits *)

(** The operation of the machine on two words: it reads each in two's
    complement, with no width. *)
Definition bits_op (op : bitwise_op) : Z → Z → Z :=
  match op with BitAnd => Z.land | BitOr => Z.lor | BitXor => Z.lxor end.

Lemma bits_op_spec op x y i :
  Z.testbit (bits_op op x y) i =
  match op with BitAnd => andb | BitOr => orb | BitXor => xorb end
    (Z.testbit x i) (Z.testbit y i).
Proof. destruct op; [apply Z.land_spec|apply Z.lor_spec|apply Z.lxor_spec]. Qed.

Lemma bits_op_shiftr op x y k :
  bits_op op x y ≫ k = bits_op op (x ≫ k) (y ≫ k).
Proof.
  destruct op; [apply Z.shiftr_land|apply Z.shiftr_lor|apply Z.shiftr_lxor].
Qed.

Lemma nat_low_bit (a : nat) :
  (a `mod` 2)%nat = Nat.b2n (Z.testbit (Z.of_nat a) 0).
Proof.
  apply Nat2Z.inj. rewrite Nat2Z.inj_mod -Z.bit0_mod.
  by destruct (Z.testbit _ 0).
Qed.

(** [bitwise] is the operation of the machine, cut to its low bits. *)
Lemma bitwise_bits_op op n a b :
  Z.of_nat (bitwise op n a b) =
  bits_op op (Z.of_nat a) (Z.of_nat b) `mod` 2 ^ Z.of_nat n.
Proof.
  revert a b. induction n as [|n IH]; intros a b.
  { by rewrite Z.pow_0_r Z.mod_1_r. }
  cbn [bitwise]. rewrite !Nat2Z.inj_add IH !Nat.div2_div !Nat2Z.inj_div.
  change (Z.of_nat 2) with (2 ^ 1).
  rewrite -!Z.shiftr_div_pow2 // -bits_op_shiftr Z.shiftr_div_pow2 //.
  rewrite Z.pow_1_r Nat2Z.inj_succ Z.pow_succ_r; [|lia].
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat n)).
  rewrite Z.rem_mul_r; [|lia..].
  rewrite -(Z.bit0_mod (bits_op _ _ _)) bits_op_spec !nat_low_bit.
  destruct op, (Z.testbit (Z.of_nat a) 0), (Z.testbit (Z.of_nat b) 0);
    simpl; lia.
Qed.

(** The low bits of the result are those of the low bits of the operands. *)
Lemma bits_op_mod op x y n :
  0 ≤ n →
  bits_op op x y `mod` 2 ^ n =
  bits_op op (x `mod` 2 ^ n) (y `mod` 2 ^ n) `mod` 2 ^ n.
Proof.
  intros Hn. apply Z.bits_inj'. intros i Hi. destruct (decide (i < n)).
  - rewrite !Z.mod_pow2_bits_low; [|lia..].
    rewrite !bits_op_spec !Z.mod_pow2_bits_low; [done|lia..].
  - rewrite !Z.mod_pow2_bits_high; [done|lia..].
Qed.

Lemma shiftr_zero z k : 0 ≤ k → z ≫ k = 0 ↔ 0 ≤ z < 2 ^ k.
Proof.
  intros Hk. rewrite Z.shiftr_div_pow2 //.
  pose proof (Z.pow_pos_nonneg 2 k). pose proof (Z.div_mod z (2 ^ k)).
  pose proof (Z.mod_pos_bound z (2 ^ k)). nia.
Qed.

Lemma shiftr_minus_one z k : 0 ≤ k → z ≫ k = -1 ↔ - 2 ^ k ≤ z < 0.
Proof.
  intros Hk. rewrite Z.shiftr_div_pow2 //.
  pose proof (Z.pow_pos_nonneg 2 k). pose proof (Z.div_mod z (2 ^ k)).
  pose proof (Z.mod_pos_bound z (2 ^ k)). nia.
Qed.

Lemma div_pow2_bound z k l h :
  0 ≤ k → l ≤ 0 < h → l ≤ z < h → l ≤ z `div` 2 ^ k < h.
Proof.
  intros Hk Hlh Hz.
  pose proof (Z.pow_pos_nonneg 2 k). pose proof (Z.div_mod z (2 ^ k)).
  pose proof (Z.mod_pos_bound z (2 ^ k)). nia.
Qed.

(** A word is in the range where the bits above its width are all zeros
    or, on a signed type, all ones. *)
Lemma in_range_shiftr s w z :
  in_range s w z ↔
  match s with
  | Unsigned => z ≫ bits w = 0
  | Signed => z ≫ (bits w - 1) = 0 ∨ z ≫ (bits w - 1) = -1
  end.
Proof.
  pose proof (bits_pos w).
  destruct s; rewrite /in_range /= /int_low ?pow2_bits_unfold ?int_high_unfold.
  - pose proof (shiftr_zero z (bits w)). lia.
  - pose proof (shiftr_zero z (bits w - 1)).
    pose proof (shiftr_minus_one z (bits w - 1)). lia.
Qed.

(** So the operation on two words of a type gives a word of that type. *)
Lemma bits_op_range s w op x y :
  in_range s w x → in_range s w y → in_range s w (bits_op op x y).
Proof.
  rewrite !in_range_shiftr.
  destruct s; rewrite bits_op_shiftr; [intros -> ->; by destruct op|].
  intros [-> | ->] [-> | ->]; destruct op; auto.
Qed.

Lemma shr_range s w x k : 0 ≤ k → in_range s w x → in_range s w (x ≫ k).
Proof.
  intros Hk Hx. rewrite Z.shiftr_div_pow2 //.
  apply div_pow2_bound; [done| |done]. pose proof (range_bounds s w). lia.
Qed.

Section bits.
  Context {s : sign} {w : width}.
  Implicit Types (a b r : integer s w).

  Lemma bits_pattern op r a b :
    int_of r = bits_op op (int_of a) (int_of b) →
    pattern r =
    Z.of_nat (bitwise op (Z.to_nat (bits w))
      (Z.to_nat (pattern a)) (Z.to_nat (pattern b))).
  Proof.
    intros Hr. pose proof (bits_pos w).
    pose proof (pattern_bound a) as [? _]. pose proof (pattern_bound b) as [? _].
    rewrite bitwise_bits_op !Z2Nat.id; [|lia..].
    rewrite /pattern Hr pow2_bits_unfold. apply bits_op_mod. lia.
  Qed.

  (** The count of a shift is the word of its second operand. *)
  Lemma shift_count b :
    Counts b → 0 ≤ int_of b ∧ Z.of_nat (shift b) = int_of b.
  Proof.
    pose proof (int_range b) as [? _].
    destruct s; rewrite /Counts /shift; simpl in *.
    - intros _. by rewrite -int_nat.
    - lia.
  Qed.

  Lemma shifts_int b : Shifts b ↔ int_of b < bits w.
  Proof.
    pose proof (bits_pos w). pose proof (int_range b) as [? _].
    destruct s; rewrite /Shifts; [|done]. rewrite /nat_of. simpl in *. lia.
  Qed.

  Lemma ShiftedRight_int r a b :
    Counts b → int_of r = int_of a ≫ int_of b → ShiftedRight r a b.
  Proof.
    intros [Hk Hs]%shift_count Hr. rewrite Z.shiftr_div_pow2 // in Hr.
    destruct s; rewrite /ShiftedRight; [|by rewrite Hs].
    apply Nat2Z.inj. by rewrite Nat2Z.inj_div Nat2Z.inj_pow Hs -!int_nat Hr.
  Qed.
End bits.

(** ** The counts of bits *)

(** Each operation of the machine on the low [n] bits of a word reads those
    bits alone, and each is the function of the prelude on them. *)
Lemma testbit_shiftr_one z i : 0 ≤ i → Z.testbit (z ≫ 1) i = Z.testbit z (i + 1).
Proof. intros. by rewrite Z.shiftr_spec. Qed.

Lemma ctpop_low n z z' :
  (∀ i, 0 ≤ i < Z.of_nat n → Z.testbit z i = Z.testbit z' i) →
  ctpop_z n z = ctpop_z n z'.
Proof.
  revert z z'. induction n as [|n IH]; intros z z' Hb; [done|]. cbn [ctpop_z].
  rewrite (Hb 0); [|lia]. f_equal. apply IH. intros i Hi.
  rewrite !testbit_shiftr_one; [|lia..]. apply Hb. lia.
Qed.

Lemma ctlz_low n z z' :
  (∀ i, 0 ≤ i < Z.of_nat n → Z.testbit z i = Z.testbit z' i) →
  ctlz_z n z = ctlz_z n z'.
Proof.
  revert z z'. induction n as [|n IH]; intros z z' Hb; [done|]. cbn [ctlz_z].
  rewrite (Hb (Z.of_nat n)); [|lia]. rewrite (IH z z'); [done|].
  intros i Hi. apply Hb. lia.
Qed.

Lemma cttz_low n z z' :
  (∀ i, 0 ≤ i < Z.of_nat n → Z.testbit z i = Z.testbit z' i) →
  cttz_z n z = cttz_z n z'.
Proof.
  revert z z'. induction n as [|n IH]; intros z z' Hb; [done|]. cbn [cttz_z].
  rewrite (Hb 0); [|lia]. rewrite (IH (z ≫ 1) (z' ≫ 1)); [done|].
  intros i Hi. rewrite !testbit_shiftr_one; [|lia..]. apply Hb. lia.
Qed.

Lemma reverse_low d k z z' :
  0 ≤ d →
  (∀ i, 0 ≤ i < d * Z.of_nat k → Z.testbit z i = Z.testbit z' i) →
  reverse_z d k z = reverse_z d k z'.
Proof.
  intros Hd. revert z z'. induction k as [|k IH]; intros z z' Hb; [done|].
  simpl. f_equal.
  - f_equal. apply Z.bits_inj'. intros i Hi.
    rewrite !Z.land_spec. destruct (decide (i < d)).
    + rewrite Hb; [done|lia].
    + by rewrite Z.ones_spec_high; [rewrite !andb_false_r|lia].
  - apply IH. intros i Hi. rewrite !Z.shiftr_spec; [|lia..]. apply Hb. lia.
Qed.

Lemma pattern_low {s w} (a : integer s w) i :
  0 ≤ i < bits w → Z.testbit (pattern a) i = Z.testbit (int_of a) i.
Proof.
  intros Hi. rewrite /pattern pow2_bits_unfold. apply Z.mod_pow2_bits_low. lia.
Qed.

(** Of zero each count is the width, or nothing. *)
Lemma ctpop_zero n : ctpop_z n 0 = 0.
Proof. induction n as [|n IH]; [done|]. simpl. by rewrite IH. Qed.

Lemma ctlz_zero n : ctlz_z n 0 = Z.of_nat n.
Proof.
  induction n as [|n IH]; [done|]. simpl. rewrite Z.testbit_0_l IH. lia.
Qed.

Lemma cttz_zero n : cttz_z n 0 = Z.of_nat n.
Proof.
  induction n as [|n IH]; [done|]. simpl. rewrite IH. lia.
Qed.

Lemma reverse_zero d k : reverse_z d k 0 = 0.
Proof.
  induction k as [|k IH]; [done|]. simpl. rewrite Z.shiftr_0_l IH Z.land_0_l.
  by rewrite Z.shiftl_0_l.
Qed.

Lemma nat_div2_shiftr (a : nat) : Z.of_nat (Nat.div2 a) = Z.of_nat a ≫ 1.
Proof.
  rewrite Nat.div2_div Nat2Z.inj_div Z.shiftr_div_pow2; [|lia]. done.
Qed.

Lemma ones_ctpop n a : Z.of_nat (ones n a) = ctpop_z n (Z.of_nat a).
Proof.
  revert a. induction n as [|n IH]; intros a.
  - destruct a; [done|]. simpl. done.
  - destruct a as [|a']; [cbn [Z.of_nat]; by rewrite ctpop_zero|].
    cbn [ones ctpop_z]. rewrite Nat2Z.inj_add IH nat_div2_shiftr. f_equal.
    rewrite nat_low_bit. by destruct (Z.testbit _ 0).
Qed.

Lemma leading_zeros_ctlz n a :
  Z.of_nat a < 2 ^ Z.of_nat n →
  Z.of_nat (leading_zeros n a) = ctlz_z n (Z.of_nat a).
Proof.
  revert a. induction n as [|n IH]; intros a Ha.
  - destruct a; [done|]. simpl in Ha. lia.
  - destruct a as [|a']; [cbn [Z.of_nat]; by rewrite ctlz_zero|].
    remember (S a') as a eqn:Ea.
    assert (Z.of_nat (a / 2 ^ n) = Z.of_nat a `div` 2 ^ Z.of_nat n) as Hq.
    { by rewrite Nat2Z.inj_div Nat2Z.inj_pow. }
    pose proof (Z.pow_pos_nonneg 2 (Z.of_nat n)) as Hp.
    rewrite Nat2Z.inj_succ Z.pow_succ_r in Ha; [|lia].
    assert (Z.b2z (Z.testbit (Z.of_nat a) (Z.of_nat n)) =
            (Z.of_nat a `div` 2 ^ Z.of_nat n) `mod` 2) as Hbit.
    { apply Z.testbit_spec'. lia. }
    assert (0 ≤ Z.of_nat a `div` 2 ^ Z.of_nat n < 2) as Hlt.
    { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
    cbn [ctlz_z]. rewrite {1}Ea. cbn [leading_zeros]. rewrite -Ea.
    destruct (a / 2 ^ n)%nat as [|q] eqn:Eq.
    + assert (Z.testbit (Z.of_nat a) (Z.of_nat n) = false) as ->.
      { rewrite Z.mod_small in Hbit; [|lia]. rewrite -Hq in Hbit.
        by destruct (Z.testbit _ _). }
      rewrite Nat2Z.inj_succ IH; [lia|].
      pose proof (Z.div_mod (Z.of_nat a) (2 ^ Z.of_nat n)).
      pose proof (Z.mod_pos_bound (Z.of_nat a) (2 ^ Z.of_nat n)). lia.
    + assert (Z.testbit (Z.of_nat a) (Z.of_nat n) = true) as ->.
      { rewrite Z.mod_small in Hbit; [|lia]. rewrite -Hq in Hbit.
        destruct (Z.testbit _ _); [done|]. simpl in Hbit. lia. }
      done.
Qed.

Lemma trailing_zeros_cttz n a :
  Z.of_nat (trailing_zeros n a) = cttz_z n (Z.of_nat a).
Proof.
  revert a. induction n as [|n IH]; intros a.
  - destruct a; [done|]. simpl. done.
  - destruct a as [|a']; [cbn [Z.of_nat]; by rewrite cttz_zero|].
    remember (S a') as a eqn:Ea.
    cbn [cttz_z]. rewrite {1}Ea. cbn [trailing_zeros]. rewrite -Ea.
    pose proof (nat_low_bit a) as Hlow.
    destruct (a `mod` 2)%nat as [|m] eqn:Em.
    + destruct (Z.testbit (Z.of_nat a) 0); [done|].
      rewrite Nat2Z.inj_succ IH nat_div2_shiftr. lia.
    + destruct (Z.testbit (Z.of_nat a) 0); [done|]. done.
Qed.

Lemma reverse_digits_reverse d k a :
  Z.of_nat (reverse_digits d k a) = reverse_z (Z.of_nat d) k (Z.of_nat a).
Proof.
  revert a. induction k as [|k IH]; intros a.
  - destruct a; [done|]. simpl. done.
  - destruct a as [|a']; [cbn [Z.of_nat]; by rewrite reverse_zero|].
    remember (S a') as a eqn:Ea.
    cbn [reverse_z]. rewrite {1}Ea. cbn [reverse_digits]. rewrite -Ea.
    rewrite Nat2Z.inj_add IH Nat2Z.inj_mul Nat2Z.inj_mod !Nat2Z.inj_pow
      Nat2Z.inj_div Nat2Z.inj_pow Nat2Z.inj_mul.
    rewrite Z.land_ones; [|lia]. rewrite Z.shiftl_mul_pow2; [|lia].
    rewrite Z.shiftr_div_pow2; [|lia]. done.
Qed.

(** The counts are at most the width. *)
Lemma ctpop_bound n z : 0 ≤ ctpop_z n z ≤ Z.of_nat n.
Proof.
  revert z. induction n as [|n IH]; intros z; [simpl; lia|]. cbn [ctpop_z].
  specialize (IH (z ≫ 1)). destruct (Z.testbit z 0); simpl; lia.
Qed.

Lemma ctlz_bound n z : 0 ≤ ctlz_z n z ≤ Z.of_nat n.
Proof.
  induction n as [|n IH]; [simpl; lia|]. cbn [ctlz_z].
  destruct (Z.testbit z _); lia.
Qed.

Lemma cttz_bound n z : 0 ≤ cttz_z n z ≤ Z.of_nat n.
Proof.
  revert z. induction n as [|n IH]; intros z; [simpl; lia|]. cbn [cttz_z].
  specialize (IH (z ≫ 1)). destruct (Z.testbit z 0); lia.
Qed.

Lemma reverse_bound d k z : 0 ≤ d → 0 ≤ reverse_z d k z < 2 ^ (d * Z.of_nat k).
Proof.
  intros Hd. revert z. induction k as [|k IH]; intros z.
  { rewrite Z.mul_0_r. simpl. lia. }
  simpl. specialize (IH (z ≫ d)).
  rewrite Z.land_ones; [|lia]. rewrite Z.shiftl_mul_pow2; [|lia].
  pose proof (Z.mod_pos_bound z (2 ^ d)) as Hm.
  pose proof (Z.pow_pos_nonneg 2 d). pose proof (Z.pow_pos_nonneg 2 (d * Z.of_nat k)).
  replace (d * Z.of_nat (S k)) with (d + d * Z.of_nat k) by lia.
  rewrite Z.pow_add_r; [|lia..]. nia.
Qed.

(** A count of a width is a value of every type of that width. *)
Lemma count_range s w c : 0 ≤ c ≤ bits w → in_range s w c.
Proof.
  intros Hc. rewrite /in_range. destruct s; simpl.
  - rewrite pow2_bits_unfold. destruct w; simpl in *; lia.
  - rewrite /int_low int_high_unfold. destruct w; simpl in *; lia.
Qed.

Lemma bits_of_width w : Z.of_nat (Z.to_nat (bits w)) = bits w.
Proof. by destruct w. Qed.

(** A rotation of [p] below [2 ^ w] by [k] at most [w]: the bits that a
    shift left pushes past the width come back at the bottom. *)
Lemma rotation_mod (w k p : Z) :
  0 ≤ k ≤ w → 0 ≤ p < 2 ^ w →
  (p * 2 ^ k + p `div` 2 ^ (w - k)) `mod` 2 ^ w =
  p `mod` 2 ^ (w - k) * 2 ^ k + p `div` 2 ^ (w - k).
Proof.
  intros Hk Hp.
  assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  assert (0 < 2 ^ (w - k)) by (apply Z.pow_pos_nonneg; lia).
  assert (2 ^ w = 2 ^ (w - k) * 2 ^ k) as Hw.
  { rewrite -Z.pow_add_r; [|lia..]. f_equal. lia. }
  pose proof (Z.div_mod p (2 ^ (w - k)) ltac:(lia)).
  pose proof (Z.mod_pos_bound p (2 ^ (w - k)) ltac:(lia)).
  assert (p `div` 2 ^ (w - k) < 2 ^ k).
  { apply Z.div_lt_upper_bound; lia. }
  assert (0 ≤ p `div` 2 ^ (w - k)) by (apply Z.div_pos; lia).
  symmetry. apply (Z.mod_unique _ _ (p `div` 2 ^ (w - k))); [left; nia|nia].
Qed.

(** ** The programs *)

(** The exact forms of a sum, a difference and a product, and the two
    comparisons: one operator each. *)
Definition add_exact (a b : expr) : expr := a + b.
Definition sub_exact (a b : expr) : expr := a - b.
Definition mul_exact (a b : expr) : expr := a * b.
Definition lt (a b : expr) : expr := a < b.
Definition eq (a b : expr) : expr := a = b.

(** The quotient of [a] not below zero by [b] above zero, rounded down. The
    quotient by twice the divisor is half of it, rounded down. *)
Definition udiv : val :=
  rec: "div" ["a"; "b"] :=
    if: "a" < "b" then #0 else
    let: "h" := "div" ["a"; "b" + "b"] in
    let: "q" := "h" + "h" in
    if: "a" - "q" * "b" < "b" then "q" else "q" + #1.

(** The quotient rounded towards zero. *)
Definition sdiv : val :=
  λ: ["a"; "b"],
    let: "x" := if: "a" < #0 then #0 - "a" else "a" in
    let: "y" := if: "b" < #0 then #0 - "b" else "b" in
    let: "q" := udiv ["x"; "y"] in
    if: "a" < #0 then (if: "b" < #0 then "q" else #0 - "q")
    else (if: "b" < #0 then #0 - "q" else "q").

(** The remainder with the sign of the first operand. *)
Definition srem : val :=
  λ: ["a"; "b"],
    let: "y" := if: "b" < #0 then #0 - "b" else "b" in
    if: "a" < #0 then #0 - (#0 - "a") `mod` "y" else "a" `mod` "y".

Definition div_exact (s : sign) (a b : expr) : expr :=
  match s with Unsigned => udiv [a; b] | Signed => sdiv [a; b] end.
Definition rem_exact (s : sign) (a b : expr) : expr :=
  match s with Unsigned => a `mod` b | Signed => srem [a; b] end.

(** The word of [e] brought into the range. *)
Definition wrap (s : sign) (w : width) (e : expr) : expr :=
  match s with
  | Unsigned => e `mod` #(pow2_bits w)
  | Signed => (e + #(int_high w)) `mod` #(pow2_bits w) - #(int_high w)
  end.

Definition add_wrap s w (a b : expr) : expr := wrap s w (a + b).
Definition sub_wrap s w (a b : expr) : expr := wrap s w (a - b).
Definition mul_wrap s w (a b : expr) : expr := wrap s w (a * b).

(** [ok] with the word of [e] where it is in the range, and [err] where it
    is not. *)
Definition checked (s : sign) (w : width) (e : expr) (ok err : val) : expr :=
  let: "r" := e in
  if: #(range_low s w) ≤ "r" then
    if: "r" < #(range_high s w) then App (of_val ok) ["r"]
    else App (of_val err) []
  else App (of_val err) [].

Definition add_checked s w (a b : expr) ok err : expr :=
  checked s w (a + b) ok err.
Definition sub_checked s w (a b : expr) ok err : expr :=
  checked s w (a - b) ok err.
Definition mul_checked s w (a b : expr) ok err : expr :=
  checked s w (a * b) ok err.

(** [ok] with the word of [e] where the division of [a] by [b] owes
    nothing more, and [err] where it does. *)
Definition division_checked (s : sign) (w : width) (a b e : expr)
    (ok err : val) : expr :=
  if: b = #0 then App (of_val err) [] else
  match s with
  | Unsigned => App (of_val ok) [e]
  | Signed =>
      if: a = #(int_low w) then
        if: b = #(-1) then App (of_val err) [] else App (of_val ok) [e]
      else App (of_val ok) [e]
  end.

Definition div_checked s w (a b : expr) ok err : expr :=
  division_checked s w a b (div_exact s a b) ok err.
Definition rem_checked s w (a b : expr) ok err : expr :=
  division_checked s w a b (rem_exact s a b) ok err.

(** The operations on bits: one operator each, on the two words as they
    are. *)
Definition bit_instr (op : bitwise_op) : bin_op :=
  match op with BitAnd => AndOp | BitOr => OrOp | BitXor => XorOp end.
Definition bits_exact (op : bitwise_op) (a b : expr) : expr :=
  BinOp (bit_instr op) a b.

(** The shifts. A shift left is brought into the range: the bits pushed
    past the width are lost. A shift right is the operator alone. *)
Definition shl s w (a b : expr) : expr := wrap s w (BinOp ShlOp a b).
Definition shr (a b : expr) : expr := BinOp ShrOp a b.

(** [ok] with the word of [e] where the count [b] is not below zero and is
    below the width, and [err] where it is not. *)
Definition shift_checked (w : width) (b e : expr) (ok err : val) : expr :=
  if: #0 ≤ b then
    if: b < #(bits w) then App (of_val ok) [e] else App (of_val err) []
  else App (of_val err) [].

Definition shl_checked s w (a b : expr) ok err : expr :=
  shift_checked w b (shl s w a b) ok err.
Definition shr_checked w (a b : expr) ok err : expr :=
  shift_checked w b (shr a b) ok err.

(** The conversions to the type of [s] and [w]. [convert] is no instruction:
    the word is kept. *)
Definition convert (x : expr) : expr := x.
Definition convert_checked s w (x : expr) ok err : expr := checked s w x ok err.
Definition convert_wrap s w (x : expr) : expr := wrap s w x.

(** The operations called by name. [not] is an [xor] with all ones. The
    counts are one operator each at the width, and the orders of bytes and
    of bits too, brought into the range. A rotation is the pattern shifted
    both ways, the bits pushed past the width brought back by the range.
    [min] and [max] are a comparison. *)
Definition not s w (a : expr) : expr := wrap s w (BinOp XorOp a #(-1)).
Definition popcount w (a : expr) : expr := BinOp CtpopOp a #(bits w).
Definition clz w (a : expr) : expr := BinOp CtlzOp a #(bits w).
Definition ctz w (a : expr) : expr := BinOp CttzOp a #(bits w).
Definition bswap s w (a : expr) : expr := wrap s w (BinOp BswapOp a #(bits w)).
Definition bitreverse s w (a : expr) : expr := wrap s w (BinOp BitrevOp a #(bits w)).
Definition min (a b : expr) : expr := if: a ≤ b then a else b.
Definition max (a b : expr) : expr := if: a ≤ b then b else a.

(** [k] is the count, at most the width. *)
Definition rotate s w (a k : expr) : expr :=
  wrap s w (BinOp ShlOp (a `mod` #(pow2_bits w)) k +
            BinOp ShrOp (a `mod` #(pow2_bits w)) (#(bits w) - k)).
Definition rotate_left s w (a b : expr) : expr :=
  let: "k" := (b `mod` #(pow2_bits w)) `mod` #(bits w) in rotate s w a "k".
Definition rotate_right s w (a b : expr) : expr :=
  let: "k" := #(bits w) - (b `mod` #(pow2_bits w)) `mod` #(bits w) in
  rotate s w a "k".

(** The three in two words end in a call of [ok] with the low word and the
    high word, as a checked form ends in a call. *)
Definition mul_wide w (a b : expr) (ok : val) : expr :=
  App (of_val ok) [(a * b) `mod` #(pow2_bits w); BinOp ShrOp (a * b) #(bits w)].
Definition add_carry w (a b c : expr) (ok : val) : expr :=
  App (of_val ok) [(a + b + c) `mod` #(pow2_bits w); BinOp ShrOp (a + b + c) #(bits w)].
Definition sub_borrow w (a b c : expr) (ok : val) : expr :=
  App (of_val ok) [(a - b - c) `mod` #(pow2_bits w); if: a - b - c < #0 then #1 else #0].

(** ** What each program gives *)

Section widths.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (tid : thread_id) (E : coPset) (Φ : val → vProp).
  Implicit Types (s : sign) (w : width) (ok err : val).

  (** *** The exact forms *)

  (** An expression that gives the word of [op] gives the result of [op],
      where [op] owes that it fits. *)
  Local Lemma exact_spec {s w} op (a b : integer s w) e tid E Φ :
    in_range s w (int_op op (int_of a) (int_of b)) →
    (∀ Ψ,
      ▷ Ψ #(int_op op (int_of a) (int_of b)) -∗ vlwp tid E e Ψ) -∗
    ▷ (∀ r : integer s w, ⌜Is op r a b⌝ -∗ Φ #(int_of r)) -∗
    vlwp tid E e Φ.
  Proof.
    iIntros (Hr) "He H". iApply "He". iNext.
    iApply ("H" $! (integer_of _ Hr)). iPureIntro. by apply Is_int.
  Qed.

  Lemma add_exact_spec {s w} (a b : integer s w) tid E Φ :
    Fits Add a b → Under Add a b →
    ▷ (∀ r : integer s w, ⌜Is Add r a b⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (add_exact #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros (Hf Hu) "H". iApply (exact_spec Add with "[] H").
    { by apply fits_range. }
    iIntros (Ψ) "H". rewrite /add_exact. vlwp_op.
    by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  Lemma sub_exact_spec {s w} (a b : integer s w) tid E Φ :
    Fits Sub a b → Under Sub a b →
    ▷ (∀ r : integer s w, ⌜Is Sub r a b⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (sub_exact #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros (Hf Hu) "H". iApply (exact_spec Sub with "[] H").
    { by apply fits_range. }
    iIntros (Ψ) "H". rewrite /sub_exact. vlwp_op.
    by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  Lemma mul_exact_spec {s w} (a b : integer s w) tid E Φ :
    Fits Mul a b → Under Mul a b →
    ▷ (∀ r : integer s w, ⌜Is Mul r a b⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (mul_exact #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros (Hf Hu) "H". iApply (exact_spec Mul with "[] H").
    { by apply fits_range. }
    iIntros (Ψ) "H". rewrite /mul_exact. vlwp_op.
    by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  (** *** The division *)

  Lemma udiv_spec (x y : Z) tid E Φ :
    0 ≤ x → 0 < y →
    ▷ Φ #(x `div` y) ⊢ vlwp tid E (udiv [ #x; #y])%E Φ.
  Proof.
    iIntros (Hx Hy) "H". iLöb as "IH" forall (y Hy Φ).
    rewrite /udiv. vlwp_rec. vlwp_op. case_bool_decide.
    - vlwp_if. rewrite Z.div_small; [|lia].
      by iApply (vlwp_value _ _ _ (LitV _)).
    - vlwp_if. vlwp_op. vlwp_bind (App _ [ _; _ ])%E.
      iApply ("IH" $! (y + y)); [iPureIntro; lia|]. iNext.
      vlwp_let. vlwp_op. vlwp_let. vlwp_op. vlwp_op. vlwp_op.
      destruct (div_double x y Hx Hy) as [Hlt Hge].
      case_bool_decide as Hc; vlwp_if.
      + rewrite (Hlt Hc). by iApply (vlwp_value _ _ _ (LitV _)).
      + vlwp_op. rewrite (Hge Hc). by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  (** The distance from zero. *)
  Local Lemma abs_steps (x : Z) tid E Φ :
    Φ #(Z.abs x) ⊢
    vlwp tid E (if bool_decide (x < 0)%Z then (#0 - #x)%E else (#x)%E) Φ.
  Proof.
    iIntros "H". case_bool_decide.
    - vlwp_op. rewrite Z.abs_neq; [|lia]. rewrite Z.sub_0_l.
      by iApply (vlwp_value _ _ _ (LitV _)).
    - rewrite Z.abs_eq; [|lia]. by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  Lemma sdiv_spec (x y : Z) tid E Φ :
    y ≠ 0 →
    ▷ Φ #(x `quot` y) ⊢ vlwp tid E (sdiv [ #x; #y])%E Φ.
  Proof.
    iIntros (Hy) "H". rewrite /sdiv. vlwp_rec. rewrite Z.quot_div //.
    vlwp_op. vlwp_if.
    vlwp_bind (if bool_decide (_ < _)%Z then _ else _ : expr).
    iApply abs_steps. vlwp_let.
    vlwp_op. vlwp_if.
    vlwp_bind (if bool_decide (_ < _)%Z then _ else _ : expr).
    iApply abs_steps. vlwp_let.
    vlwp_bind (App _ [ _; _ ])%E. iApply udiv_spec; [lia..|]. iNext.
    vlwp_let. set (q := Z.abs x `div` Z.abs y).
    vlwp_op. vlwp_if.
    assert (Z.sgn x * Z.sgn y * q =
      if bool_decide (x < 0) then
        if bool_decide (y < 0) then q else 0 - q
      else if bool_decide (y < 0) then 0 - q else q) as ->.
    { destruct (decide (x = 0)) as [->|].
      { rewrite bool_decide_false; [|lia]. subst q. rewrite Z.abs_0 Z.div_0_l;
          [|lia]. by case_bool_decide. }
      destruct (Z.sgn_spec x) as [[? ->]|[[? ->]|[? ->]]],
               (Z.sgn_spec y) as [[? ->]|[[? ->]|[? ->]]]; try lia;
        repeat case_bool_decide; lia. }
    case_bool_decide; vlwp_op; vlwp_if; case_bool_decide; try vlwp_op;
      by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  Lemma srem_spec (x y : Z) tid E Φ :
    y ≠ 0 →
    ▷ Φ #(x `rem` y) ⊢ vlwp tid E (srem [ #x; #y])%E Φ.
  Proof.
    iIntros (Hy) "H". rewrite /srem. vlwp_rec. rewrite Z.rem_mod //.
    vlwp_op. vlwp_if.
    vlwp_bind (if bool_decide (_ < _)%Z then _ else _ : expr).
    iApply abs_steps. vlwp_let.
    vlwp_op. vlwp_if. set (m := Z.abs y).
    assert (Z.sgn x * (Z.abs x `mod` m) =
      if bool_decide (x < 0) then 0 - (0 - x) `mod` m else x `mod` m) as ->.
    { case_bool_decide.
      - rewrite Z.sgn_neg; [|lia]. rewrite Z.abs_neq; [|lia].
        replace (0 - x) with (- x) by lia. lia.
      - rewrite Z.abs_eq; [|lia]. destruct (decide (x = 0)) as [->|].
        + by rewrite Z.sgn_0 Zmod_0_l.
        + rewrite Z.sgn_pos; lia. }
    case_bool_decide; repeat vlwp_op; by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  (** The two programs give the word of [int_op]. *)
  Local Lemma div_steps {s w} (a b : integer s w) tid E Φ :
    NotZero b →
    ▷ Φ #(int_op Div (int_of a) (int_of b)) ⊢
    vlwp tid E (div_exact s #(int_of a) #(int_of b)) Φ.
  Proof.
    rewrite not_zero_int. iIntros (Hb) "H".
    pose proof (int_range a) as [? _]. pose proof (int_range b) as [? _].
    destruct s; simpl in *.
    - rewrite Z.quot_div_nonneg; [|lia..]. iApply udiv_spec; [lia..|done].
    - by iApply sdiv_spec.
  Qed.

  Local Lemma rem_steps {s w} (a b : integer s w) tid E Φ :
    NotZero b →
    ▷ Φ #(int_op Rem (int_of a) (int_of b)) ⊢
    vlwp tid E (rem_exact s #(int_of a) #(int_of b)) Φ.
  Proof.
    rewrite not_zero_int. iIntros (Hb) "H".
    pose proof (int_range a) as [? _]. pose proof (int_range b) as [? _].
    destruct s; simpl in *.
    - rewrite Z.rem_mod_nonneg; [|lia..]. vlwp_op.
      by iApply (vlwp_value _ _ _ (LitV _)).
    - by iApply srem_spec.
  Qed.

  Lemma div_exact_spec {s w} (a b : integer s w) tid E Φ :
    NotZero b → Divides a b →
    ▷ (∀ r : integer s w, ⌜Is Div r a b⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (div_exact s #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros (Hb Hd) "H". iApply (exact_spec Div with "[] H").
    { by apply quot_range. }
    iIntros (Ψ) "H". by iApply div_steps.
  Qed.

  Lemma rem_exact_spec {s w} (a b : integer s w) tid E Φ :
    NotZero b → Divides a b →
    ▷ (∀ r : integer s w, ⌜Is Rem r a b⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (rem_exact s #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros (Hb _) "H". iApply (exact_spec Rem with "[] H").
    { by apply rem_range. }
    iIntros (Ψ) "H". by iApply rem_steps.
  Qed.

  (** *** The comparisons *)

  Lemma lt_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ d : bool, ⌜d ↔ Less a b⌝ -∗ Φ #d) ⊢
    vlwp tid E (lt #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros "H". rewrite /lt. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
    rewrite bool_decide_spec.
    pose proof (int_range a) as [? _]. pose proof (int_range b) as [? _].
    destruct s; [|done]. rewrite /Less /nat_of. simpl in *. lia.
  Qed.

  Lemma eq_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ d : bool, ⌜d ↔ a = b⌝ -∗ Φ #d) ⊢
    vlwp tid E (eq #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros "H". rewrite /eq. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
    rewrite bool_decide_spec. split; [apply integer_eq|by intros ->].
  Qed.

  (** *** The wrapping forms *)

  Local Lemma wrap_steps s w (z : Z) tid E Φ :
    ▷ Φ #(wrap_z s w z) ⊢ vlwp tid E (wrap s w #z) Φ.
  Proof.
    iIntros "H". destruct s; rewrite /wrap /wrap_z.
    - vlwp_op. by iApply (vlwp_value _ _ _ (LitV _)).
    - vlwp_op. vlwp_op. vlwp_op. by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  (** The integer of the type whose bits are those of [z]. *)
  Local Lemma wrap_spec s w (z : Z) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r = z `mod` pow2_bits w ∧ (in_range s w z → int_of r = z)⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (wrap s w #z) Φ.
  Proof.
    iIntros "H". iApply wrap_steps. iNext.
    iApply ("H" $! (integer_of _ (wrap_z_range s w z))). iPureIntro.
    split; [apply wrap_z_mod|apply wrap_z_fits].
  Qed.

  Local Lemma wrap_bind s w e tid E Φ :
    vlwp tid E e (λ v, vlwp tid E (wrap s w (of_val v)) Φ) ⊢
    vlwp tid E (wrap s w e) Φ.
  Proof.
    iIntros "H". destruct s; rewrite /wrap; vlwp_bind e; iApply "H".
  Qed.

  Lemma add_wrap_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r = (pattern a + pattern b) `mod` pow2_bits w⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (add_wrap s w #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros "H". rewrite /add_wrap.
    iApply wrap_bind. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply wrap_spec. iNext. iIntros (r [Hr _]). iApply "H". iPureIntro.
    by rewrite Hr /pattern -Zplus_mod.
  Qed.

  Lemma sub_wrap_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r =
          (pattern a + (pow2_bits w - pattern b)) `mod` pow2_bits w⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (sub_wrap s w #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros "H". rewrite /sub_wrap.
    iApply wrap_bind. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply wrap_spec. iNext. iIntros (r [Hr _]). iApply "H". iPureIntro.
    rewrite Hr /pattern.
    replace (int_of a `mod` pow2_bits w +
             (pow2_bits w - int_of b `mod` pow2_bits w))
      with (int_of a `mod` pow2_bits w - int_of b `mod` pow2_bits w +
            1 * pow2_bits w) by lia.
    by rewrite Z_mod_plus_full -Zminus_mod.
  Qed.

  Lemma mul_wrap_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r = (pattern a * pattern b) `mod` pow2_bits w⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (mul_wrap s w #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros "H". rewrite /mul_wrap.
    iApply wrap_bind. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply wrap_spec. iNext. iIntros (r [Hr _]). iApply "H". iPureIntro.
    by rewrite Hr /pattern -Zmult_mod.
  Qed.

  (** *** The bits and the shifts *)

  Local Lemma bits_spec {s w} op (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r =
          Z.of_nat (bitwise op (Z.to_nat (bits w))
            (Z.to_nat (pattern a)) (Z.to_nat (pattern b)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (bits_exact op #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros "H". rewrite /bits_exact.
    iAssert (▷ Φ #(bits_op op (int_of a) (int_of b)))%I with "[H]" as "H".
    { iNext.
      iApply ("H" $! (integer_of _
        (bits_op_range s w op _ _ (int_range a) (int_range b)))).
      iPureIntro. by apply bits_pattern. }
    destruct op; simpl; vlwp_op; by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  Lemma and_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r =
          Z.of_nat (bitwise BitAnd (Z.to_nat (bits w))
            (Z.to_nat (pattern a)) (Z.to_nat (pattern b)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (bits_exact BitAnd #(int_of a) #(int_of b)) Φ.
  Proof. apply bits_spec. Qed.

  Lemma or_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r =
          Z.of_nat (bitwise BitOr (Z.to_nat (bits w))
            (Z.to_nat (pattern a)) (Z.to_nat (pattern b)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (bits_exact BitOr #(int_of a) #(int_of b)) Φ.
  Proof. apply bits_spec. Qed.

  Lemma xor_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r =
          Z.of_nat (bitwise BitXor (Z.to_nat (bits w))
            (Z.to_nat (pattern a)) (Z.to_nat (pattern b)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (bits_exact BitXor #(int_of a) #(int_of b)) Φ.
  Proof. apply bits_spec. Qed.

  Lemma shl_spec {s w} (a b : integer s w) tid E Φ :
    Counts b → Shifts b →
    ▷ (∀ r : integer s w,
        ⌜pattern r =
          (pattern a * 2 ^ Z.of_nat (shift b)) `mod` pow2_bits w⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (shl s w #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros ([Hk Hs]%shift_count _) "H". rewrite /shl.
    iApply wrap_bind. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply wrap_spec. iNext. iIntros (r [Hr _]). iApply "H". iPureIntro.
    by rewrite Hr Hs Z.shiftl_mul_pow2 // /pattern Zmult_mod_idemp_l.
  Qed.

  Lemma shr_spec {s w} (a b : integer s w) tid E Φ :
    Counts b → Shifts b →
    ▷ (∀ r : integer s w, ⌜ShiftedRight r a b⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (shr #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros (Hc _) "H". destruct (shift_count b Hc) as [Hk _].
    rewrite /shr. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply ("H" $! (integer_of _ (shr_range s w _ _ Hk (int_range a)))).
    iPureIntro. by apply ShiftedRight_int.
  Qed.

  Local Lemma shift_checked_spec {s w} (b : integer s w) e ok err tid E Φ :
    (⌜Counts b ∧ Shifts b⌝ -∗ vlwp tid E (App (of_val ok) [e]) Φ) ∧
    (⌜ShiftMisses b⌝ -∗ vlwp tid E (App (of_val err) []) Φ) ⊢
    vlwp tid E (shift_checked w #(int_of b) e ok err) Φ.
  Proof.
    iIntros "H". rewrite /shift_checked. vlwp_op. vlwp_if.
    pose proof (shifts_int b) as Hsh. pose proof (int_range b) as [Hb0 _].
    case_bool_decide as Hc.
    - vlwp_op. vlwp_if. case_bool_decide as Hl.
      + iDestruct "H" as "[H _]". iApply "H". iPureIntro.
        split; [by destruct s|by apply Hsh].
      + iDestruct "H" as "[_ H]". iApply "H". iPureIntro.
        destruct s; rewrite /ShiftMisses; [|intros _]; by rewrite Hsh.
    - iDestruct "H" as "[_ H]". iApply "H". iPureIntro.
      destruct s; rewrite /ShiftMisses; simpl in *; [lia|by intros ?].
  Qed.

  Lemma shl_checked_spec {s w} (a b : integer s w) ok err tid E Φ :
    (∀ r : integer s w,
        ⌜pattern r =
          (pattern a * 2 ^ Z.of_nat (shift b)) `mod` pow2_bits w⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of r)]) Φ) ∧
    (⌜ShiftMisses b⌝ -∗ vlwp tid E (App (of_val err) []) Φ) ⊢
    vlwp tid E (shl_checked s w #(int_of a) #(int_of b) ok err) Φ.
  Proof.
    iIntros "H". iApply shift_checked_spec. iSplit.
    - iDestruct "H" as "[H _]". iIntros ([Hc Hs]).
      vlwp_bind (shl _ _ _ _). iApply shl_spec; [done..|].
      iNext. iIntros (r Hr). by iApply "H".
    - iDestruct "H" as "[_ H]". done.
  Qed.

  Lemma shr_checked_spec {s w} (a b : integer s w) ok err tid E Φ :
    (∀ r : integer s w, ⌜ShiftedRight r a b⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of r)]) Φ) ∧
    (⌜ShiftMisses b⌝ -∗ vlwp tid E (App (of_val err) []) Φ) ⊢
    vlwp tid E (shr_checked w #(int_of a) #(int_of b) ok err) Φ.
  Proof.
    iIntros "H". iApply shift_checked_spec. iSplit.
    - iDestruct "H" as "[H _]". iIntros ([Hc Hs]).
      vlwp_bind (shr _ _). iApply shr_spec; [done..|].
      iNext. iIntros (r Hr). by iApply "H".
    - iDestruct "H" as "[_ H]". done.
  Qed.

  (** *** The checked forms *)

  Local Lemma checked_spec s w (z : Z) ok err tid E Φ :
    (∀ r : integer s w, ⌜int_of r = z⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of r)]) Φ) ∧
    (⌜¬ in_range s w z⌝ -∗ vlwp tid E (App (of_val err) []) Φ) ⊢
    vlwp tid E (checked s w #z ok err) Φ.
  Proof.
    iIntros "H". rewrite /checked. vlwp_let. vlwp_op. vlwp_if.
    case_bool_decide as Hl.
    - vlwp_op. vlwp_if. case_bool_decide as Hh.
      + iDestruct "H" as "[H _]".
        by iApply ("H" $! (integer_of z (conj Hl Hh))).
      + iDestruct "H" as "[_ H]". iApply "H". iPureIntro. intros [? ?]. lia.
    - iDestruct "H" as "[_ H]". iApply "H". iPureIntro. intros [? ?]. lia.
  Qed.

  Local Lemma arith_checked_spec {s w} op (a b : integer s w) ok err tid E Φ :
    (∀ r : integer s w, ⌜Is op r a b⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of r)]) Φ) ∧
    (⌜Misses op a b⌝ -∗ vlwp tid E (App (of_val err) []) Φ) ⊢
    vlwp tid E (checked s w #(int_op op (int_of a) (int_of b)) ok err) Φ.
  Proof.
    iIntros "H". iApply checked_spec. iSplit.
    - iDestruct "H" as "[H _]". iIntros (r Hr). iApply "H". iPureIntro.
      by apply Is_int.
    - iDestruct "H" as "[_ H]". iIntros (Hn). iApply "H". iPureIntro.
      by apply misses_range.
  Qed.

  Lemma add_checked_spec {s w} (a b : integer s w) ok err tid E Φ :
    (∀ r : integer s w, ⌜Is Add r a b⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of r)]) Φ) ∧
    (⌜Misses Add a b⌝ -∗ vlwp tid E (App (of_val err) []) Φ) ⊢
    vlwp tid E (add_checked s w #(int_of a) #(int_of b) ok err) Φ.
  Proof.
    iIntros "H". rewrite /add_checked /checked.
    vlwp_bind (#_ + #_)%E. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    by iApply (arith_checked_spec Add).
  Qed.

  Lemma sub_checked_spec {s w} (a b : integer s w) ok err tid E Φ :
    (∀ r : integer s w, ⌜Is Sub r a b⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of r)]) Φ) ∧
    (⌜Misses Sub a b⌝ -∗ vlwp tid E (App (of_val err) []) Φ) ⊢
    vlwp tid E (sub_checked s w #(int_of a) #(int_of b) ok err) Φ.
  Proof.
    iIntros "H". rewrite /sub_checked /checked.
    vlwp_bind (#_ - #_)%E. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    by iApply (arith_checked_spec Sub).
  Qed.

  Lemma mul_checked_spec {s w} (a b : integer s w) ok err tid E Φ :
    (∀ r : integer s w, ⌜Is Mul r a b⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of r)]) Φ) ∧
    (⌜Misses Mul a b⌝ -∗ vlwp tid E (App (of_val err) []) Φ) ⊢
    vlwp tid E (mul_checked s w #(int_of a) #(int_of b) ok err) Φ.
  Proof.
    iIntros "H". rewrite /mul_checked /checked.
    vlwp_bind (#_ * #_)%E. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    by iApply (arith_checked_spec Mul).
  Qed.

  Local Lemma division_checked_spec {s w} (a b : integer s w) e ok err
      tid E Φ :
    (⌜NotZero b ∧ Divides a b⌝ -∗ vlwp tid E (App (of_val ok) [e]) Φ) ∧
    (⌜DivisionMisses a b⌝ -∗ vlwp tid E (App (of_val err) []) Φ) ⊢
    vlwp tid E (division_checked s w #(int_of a) #(int_of b) e ok err) Φ.
  Proof.
    iIntros "H". rewrite /division_checked. vlwp_op. vlwp_if.
    pose proof (not_zero_int b) as Hnz.
    case_bool_decide as Hb.
    { iDestruct "H" as "[_ H]". iApply "H". iPureIntro.
      destruct s; rewrite /DivisionMisses; [|done].
      rewrite /nat_of Hb. done. }
    destruct s.
    - iDestruct "H" as "[H _]". iApply "H". iPureIntro.
      split; [by apply Hnz|done].
    - vlwp_op. vlwp_if. case_bool_decide as Ha.
      + vlwp_op. vlwp_if. case_bool_decide as Hm.
        * iDestruct "H" as "[_ H]". iApply "H". iPureIntro. by intros _.
        * iDestruct "H" as "[H _]". iApply "H". iPureIntro.
          split; [by apply Hnz|by intros _].
      + iDestruct "H" as "[H _]". iApply "H". iPureIntro.
        split; [by apply Hnz|by intros ?].
  Qed.

  Lemma div_checked_spec {s w} (a b : integer s w) ok err tid E Φ :
    (∀ r : integer s w, ⌜Is Div r a b⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of r)]) Φ) ∧
    (⌜DivisionMisses a b⌝ -∗ vlwp tid E (App (of_val err) []) Φ) ⊢
    vlwp tid E (div_checked s w #(int_of a) #(int_of b) ok err) Φ.
  Proof.
    iIntros "H". iApply division_checked_spec. iSplit.
    - iDestruct "H" as "[H _]". iIntros ([Hb Hd]).
      vlwp_bind (div_exact _ _ _). iApply div_exact_spec; [done..|].
      iNext. iIntros (r Hr). by iApply "H".
    - iDestruct "H" as "[_ H]". done.
  Qed.

  Lemma rem_checked_spec {s w} (a b : integer s w) ok err tid E Φ :
    (∀ r : integer s w, ⌜Is Rem r a b⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of r)]) Φ) ∧
    (⌜DivisionMisses a b⌝ -∗ vlwp tid E (App (of_val err) []) Φ) ⊢
    vlwp tid E (rem_checked s w #(int_of a) #(int_of b) ok err) Φ.
  Proof.
    iIntros "H". iApply division_checked_spec. iSplit.
    - iDestruct "H" as "[H _]". iIntros ([Hb Hd]).
      vlwp_bind (rem_exact _ _ _). iApply rem_exact_spec; [done..|].
      iNext. iIntros (r Hr). by iApply "H".
    - iDestruct "H" as "[_ H]". done.
  Qed.

  (** *** The conversions *)

  Lemma convert_spec {s0 w0} s w (x : integer s0 w0) tid E Φ :
    range_low s w ≤ int_of x → int_of x < range_high s w →
    (∀ t : integer s w, ⌜int_of t = int_of x⌝ -∗ Φ #(int_of t)) ⊢
    vlwp tid E (convert #(int_of x)) Φ.
  Proof.
    iIntros (Hl Hh) "H". rewrite /convert.
    iApply (vlwp_value _ _ _ (LitV _)).
    by iApply ("H" $! (integer_of (int_of x) (conj Hl Hh))).
  Qed.

  Lemma convert_checked_spec {s0 w0} s w (x : integer s0 w0) ok err
      tid E Φ :
    (∀ t : integer s w, ⌜int_of t = int_of x⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of t)]) Φ) ∧
    vlwp tid E (App (of_val err) []) Φ ⊢
    vlwp tid E (convert_checked s w #(int_of x) ok err) Φ.
  Proof.
    iIntros "H". iApply checked_spec. iSplit.
    - by iDestruct "H" as "[H _]".
    - iDestruct "H" as "[_ H]". by iIntros (_).
  Qed.

  Lemma convert_wrap_spec {s0 w0} s w (x : integer s0 w0) tid E Φ :
    ▷ (∀ t : integer s w,
        ⌜pattern t = int_of x `mod` pow2_bits w⌝ -∗ Φ #(int_of t)) ⊢
    vlwp tid E (convert_wrap s w #(int_of x)) Φ.
  Proof.
    iIntros "H". iApply wrap_spec. iNext. iIntros (t [Ht _]). by iApply "H".
  Qed.

  (** *** The operations called by name *)

  Lemma not_spec {s w} (a : integer s w) tid E Φ :
    ▷ (∀ r : integer s w, ⌜Complement r a⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (not s w #(int_of a)) Φ.
  Proof.
    iIntros "H". rewrite /not.
    iApply wrap_bind. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply wrap_spec. iNext. iIntros (r [Hr Hin]). iApply "H". iPureIntro.
    rewrite Z.lxor_m1_r Z.lnot_eq_pred_opp in Hr Hin.
    pose proof (int_range a) as Ha. pose proof (range_bounds s w) as Hb.
    destruct s; simpl in *.
    - rewrite pattern_unsigned in Hr.
      assert ((- int_of a - 1) `mod` pow2_bits w = pow2_bits w - 1 - int_of a)
        as Hm.
      { symmetry. apply (Z.mod_unique _ _ (-1)); [left|];
          rewrite /in_range /= in Ha; lia. }
      rewrite Hm in Hr. pose proof (int_nat _ a). lia.
    - rewrite /in_range /= /int_low in Ha Hin. rewrite Hin; lia.
  Qed.

  Lemma popcount_spec {s w} (a : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜int_of r = Z.of_nat (ones (Z.to_nat (bits w)) (Z.to_nat (pattern a)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (popcount w #(int_of a)) Φ.
  Proof.
    iIntros "H". rewrite /popcount. pose proof (bits_pos w). assert (0 ≤ bits w) by lia.
    pose proof (pattern_bound a) as [? _].
    assert (ctpop_z (Z.to_nat (bits w)) (int_of a) =
            Z.of_nat (ones (Z.to_nat (bits w)) (Z.to_nat (pattern a)))) as Hc.
    { rewrite ones_ctpop Z2Nat.id; [|lia]. apply ctpop_low. intros i Hi.
      rewrite bits_of_width in Hi. rewrite pattern_low; [done|lia]. }
    assert (0 ≤ ctpop_z (Z.to_nat (bits w)) (int_of a) ≤ bits w) as Hr.
    { pose proof (ctpop_bound (Z.to_nat (bits w)) (int_of a)) as Hb.
      rewrite bits_of_width in Hb. lia. }
    vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply ("H" $! (integer_of _ (count_range s w _ Hr))). iPureIntro. exact Hc.
  Qed.

  Lemma clz_spec {s w} (a : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜int_of r =
          Z.of_nat (leading_zeros (Z.to_nat (bits w)) (Z.to_nat (pattern a)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (clz w #(int_of a)) Φ.
  Proof.
    iIntros "H". rewrite /clz. pose proof (bits_pos w). assert (0 ≤ bits w) by lia.
    pose proof (pattern_bound a) as [? Hp].
    assert (ctlz_z (Z.to_nat (bits w)) (int_of a) =
            Z.of_nat (leading_zeros (Z.to_nat (bits w)) (Z.to_nat (pattern a))))
      as Hc.
    { rewrite leading_zeros_ctlz.
      - rewrite Z2Nat.id; [|lia]. apply ctlz_low. intros i Hi.
        rewrite bits_of_width in Hi. rewrite pattern_low; [done|lia].
      - rewrite Z2Nat.id; [|lia]. by rewrite bits_of_width -pow2_bits_unfold. }
    assert (0 ≤ ctlz_z (Z.to_nat (bits w)) (int_of a) ≤ bits w) as Hr.
    { pose proof (ctlz_bound (Z.to_nat (bits w)) (int_of a)) as Hb.
      rewrite bits_of_width in Hb. lia. }
    vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply ("H" $! (integer_of _ (count_range s w _ Hr))). iPureIntro. exact Hc.
  Qed.

  Lemma ctz_spec {s w} (a : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜int_of r =
          Z.of_nat (trailing_zeros (Z.to_nat (bits w)) (Z.to_nat (pattern a)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (ctz w #(int_of a)) Φ.
  Proof.
    iIntros "H". rewrite /ctz. pose proof (bits_pos w). assert (0 ≤ bits w) by lia.
    pose proof (pattern_bound a) as [? _].
    assert (cttz_z (Z.to_nat (bits w)) (int_of a) =
            Z.of_nat (trailing_zeros (Z.to_nat (bits w)) (Z.to_nat (pattern a))))
      as Hc.
    { rewrite trailing_zeros_cttz Z2Nat.id; [|lia]. apply cttz_low. intros i Hi.
      rewrite bits_of_width in Hi. rewrite pattern_low; [done|lia]. }
    assert (0 ≤ cttz_z (Z.to_nat (bits w)) (int_of a) ≤ bits w) as Hr.
    { pose proof (cttz_bound (Z.to_nat (bits w)) (int_of a)) as Hb.
      rewrite bits_of_width in Hb. lia. }
    vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply ("H" $! (integer_of _ (count_range s w _ Hr))). iPureIntro. exact Hc.
  Qed.

  (** The digits of [d] bits of a word, [k] of them, in the other order:
      a number below [2 ^ (d * k)], read off the low bits of the word. *)
  Local Lemma reverse_pattern {s w} (a : integer s w) (d k : nat) :
    (0 < d)%nat → Z.of_nat d * Z.of_nat k = bits w →
    reverse_z (Z.of_nat d) k (int_of a) `mod` pow2_bits w =
    Z.of_nat (reverse_digits d k (Z.to_nat (pattern a))).
  Proof.
    intros Hd Hk. pose proof (pattern_bound a) as [? _].
    rewrite reverse_digits_reverse Z2Nat.id; [|lia].
    rewrite (reverse_low _ _ (pattern a) (int_of a)); [|lia|].
    - rewrite Z.mod_small; [done|]. rewrite pow2_bits_unfold -Hk.
      apply reverse_bound. lia.
    - intros i Hi. rewrite pattern_low; [done|lia].
  Qed.

  Lemma bswap_spec {s w} (a : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r =
          Z.of_nat (reverse_digits 8 (Z.to_nat (bits w) / 8) (Z.to_nat (pattern a)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (bswap s w #(int_of a)) Φ.
  Proof.
    iIntros "H". rewrite /bswap. pose proof (bits_pos w). assert (0 ≤ bits w) by lia.
    iApply wrap_bind. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply wrap_spec. iNext. iIntros (r [Hr _]). iApply "H". iPureIntro.
    rewrite Hr -(reverse_pattern a 8); [|lia|by destruct w].
    by destruct w.
  Qed.

  Lemma bitreverse_spec {s w} (a : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r =
          Z.of_nat (reverse_digits 1 (Z.to_nat (bits w)) (Z.to_nat (pattern a)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (bitreverse s w #(int_of a)) Φ.
  Proof.
    iIntros "H". rewrite /bitreverse. pose proof (bits_pos w). assert (0 ≤ bits w) by lia.
    iApply wrap_bind. vlwp_op. iApply (vlwp_value _ _ _ (LitV _)).
    iApply wrap_spec. iNext. iIntros (r [Hr _]). iApply "H". iPureIntro.
    rewrite Hr -(reverse_pattern a 1); [|lia|by destruct w]. done.
  Qed.

  Lemma min_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w, ⌜Min r a b⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (min #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros "H". rewrite /min. vlwp_op. vlwp_if.
    case_bool_decide as Hab; iApply (vlwp_value _ _ _ (LitV _)).
    - iApply ("H" $! a). iPureIntro. destruct s; rewrite /Min /lesser; simpl.
      + pose proof (int_nat _ a). pose proof (int_nat _ b). lia.
      + lia.
    - iApply ("H" $! b). iPureIntro. destruct s; rewrite /Min /lesser; simpl.
      + pose proof (int_nat _ a). pose proof (int_nat _ b). lia.
      + lia.
  Qed.

  Lemma max_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w, ⌜Max r a b⌝ -∗ Φ #(int_of r)) ⊢
    vlwp tid E (max #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros "H". rewrite /max. vlwp_op. vlwp_if.
    case_bool_decide as Hab; iApply (vlwp_value _ _ _ (LitV _)).
    - iApply ("H" $! b). iPureIntro. destruct s; rewrite /Max /greater; simpl.
      + pose proof (int_nat _ a). pose proof (int_nat _ b). lia.
      + lia.
    - iApply ("H" $! a). iPureIntro. destruct s; rewrite /Max /greater; simpl.
      + pose proof (int_nat _ a). pose proof (int_nat _ b). lia.
      + lia.
  Qed.

  (** A rotation by a count [k] at most the width. *)
  Local Lemma rotate_steps {s w} (a : integer s w) (k : Z) tid E Φ :
    0 ≤ k ≤ bits w →
    ▷ (∀ r : integer s w,
        ⌜pattern r = Z.of_nat (rotation (Z.to_nat (bits w)) (Z.to_nat k)
            (Z.to_nat (pattern a)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (rotate s w #(int_of a) #k) Φ.
  Proof.
    iIntros (Hk) "H". rewrite /rotate. pose proof (bits_pos w).
    assert (0 ≤ k) by lia. assert (0 ≤ bits w - k) by lia.
    pose proof (pattern_bound a) as [? Hp]. rewrite pow2_bits_unfold in Hp.
    iApply wrap_bind. vlwp_op. vlwp_op. vlwp_op. vlwp_op. vlwp_op. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)).
    iApply wrap_spec. iNext. iIntros (r [Hr _]). iApply "H". iPureIntro.
    rewrite Hr. fold (pattern a).
    rewrite Z.shiftl_mul_pow2; [|lia]. rewrite Z.shiftr_div_pow2; [|lia].
    rewrite pow2_bits_unfold rotation_mod; [|lia|lia].
    rewrite /rotation Nat2Z.inj_add Nat2Z.inj_mul Nat2Z.inj_mod Nat2Z.inj_div
      !Nat2Z.inj_pow Nat2Z.inj_sub; [|lia].
    rewrite !Z2Nat.id; [|lia..]. done.
  Qed.

  Lemma rotate_left_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r = Z.of_nat (rotation (Z.to_nat (bits w))
            (Z.to_nat (pattern b) `mod` Z.to_nat (bits w)) (Z.to_nat (pattern a)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (rotate_left s w #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros "H". rewrite /rotate_left /rotate. pose proof (bits_pos w). assert (0 ≤ bits w) by lia.
    pose proof (pattern_bound b) as [? _].
    (* The body is closed once the sign is known. *)
    destruct s; rewrite /wrap;
      vlwp_bind ((#_ `mod` #_) `mod` #_)%E; vlwp_op; vlwp_op;
      iApply (vlwp_value _ _ _ (LitV _)); vlwp_let; fold (pattern b);
      (iApply (rotate_steps a); [pose proof (Z.mod_pos_bound (pattern b) (bits w)); lia|]);
      iNext; iIntros (r Hr); iApply "H"; iPureIntro;
      rewrite Hr Z2Nat.inj_mod; [done|lia..].
  Qed.

  Lemma rotate_right_spec {s w} (a b : integer s w) tid E Φ :
    ▷ (∀ r : integer s w,
        ⌜pattern r = Z.of_nat (rotation (Z.to_nat (bits w))
            (Z.to_nat (bits w) - Z.to_nat (pattern b) `mod` Z.to_nat (bits w))
            (Z.to_nat (pattern a)))⌝ -∗
        Φ #(int_of r)) ⊢
    vlwp tid E (rotate_right s w #(int_of a) #(int_of b)) Φ.
  Proof.
    iIntros "H". rewrite /rotate_right /rotate. pose proof (bits_pos w). assert (0 ≤ bits w) by lia.
    pose proof (pattern_bound b) as [? _].
    pose proof (Z.mod_pos_bound (pattern b) (bits w)).
    destruct s; rewrite /wrap;
      vlwp_bind (#_ - (#_ `mod` #_) `mod` #_)%E; vlwp_op; vlwp_op; vlwp_op;
      iApply (vlwp_value _ _ _ (LitV _)); vlwp_let; fold (pattern b);
      (iApply (rotate_steps a); [lia|]);
      iNext; iIntros (r Hr); iApply "H"; iPureIntro;
      rewrite Hr Z2Nat.inj_sub; try lia; rewrite Z2Nat.inj_mod; try lia; done.
  Qed.

  (** The three in two words: a number not below zero is its remainder and
      its quotient by [2 ^ bits], two words of an unsigned type. *)
  Local Lemma two_words w (low high : Z) Hl Hh (x : Z) :
    0 ≤ x → low = x `mod` pow2_bits w → high = x `div` pow2_bits w →
    Z.of_nat (nat_of (integer_of (s := Unsigned) (w := w) low Hl) +
      nat_of (integer_of (s := Unsigned) (w := w) high Hh) * Z.to_nat (pow2_bits w)) = x.
  Proof.
    intros Hx -> ->. rewrite /nat_of /=.
    pose proof (Z.mod_pos_bound x (pow2_bits w)).
    assert (0 < pow2_bits w) by (rewrite pow2_bits_unfold; pose proof (bits_pos w); lia).
    assert (0 ≤ x `div` pow2_bits w) by (apply Z.div_pos; lia).
    pose proof (Z.div_mod x (pow2_bits w)). nia.
  Qed.

  Lemma mul_wide_spec {w} (a b : integer Unsigned w) ok tid E Φ :
    (∀ low high : integer Unsigned w,
        ⌜(nat_of low + nat_of high * Z.to_nat (pow2_bits w) = nat_of a * nat_of b)%nat⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of low); #(int_of high)]) Φ) ⊢
    vlwp tid E (mul_wide w #(int_of a) #(int_of b) ok) Φ.
  Proof.
    iIntros "H". rewrite /mul_wide. pose proof (bits_pos w). assert (0 ≤ bits w) by lia.
    pose proof (int_range a) as Ha. pose proof (int_range b) as Hb.
    rewrite /in_range /= in Ha Hb.
    assert (0 < pow2_bits w) as HP by lia.
    set (x := int_of a * int_of b).
    assert (0 ≤ x < pow2_bits w * pow2_bits w) as Hx by (subst x; nia).
    assert (in_range Unsigned w (x `mod` pow2_bits w)) as Hl
      by (rewrite /in_range /=; apply Z.mod_pos_bound; lia).
    assert (in_range Unsigned w (x `div` pow2_bits w)) as Hh.
    { rewrite /in_range /=. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
    vlwp_bind ((#_ * #_) `mod` #_)%E. vlwp_op. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)).
    vlwp_bind (BinOp ShrOp (#_ * #_) #_)%E. vlwp_op. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)).
    rewrite Z.shiftr_div_pow2; [|lia]. rewrite -pow2_bits_unfold.
    iApply ("H" $! (integer_of (x `mod` pow2_bits w) Hl)
                   (integer_of (x `div` pow2_bits w) Hh)).
    iPureIntro. apply Nat2Z.inj. rewrite (two_words _ _ _ _ _ x); [|lia|done|done].
    rewrite Nat2Z.inj_mul -!int_nat. done.
  Qed.

  Lemma add_carry_spec {w} (a b c : integer Unsigned w) ok tid E Φ :
    (nat_of c ≤ 1)%nat →
    (∀ sum carry : integer Unsigned w,
        ⌜(nat_of sum + nat_of carry * Z.to_nat (pow2_bits w) =
          nat_of a + nat_of b + nat_of c)%nat⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of sum); #(int_of carry)]) Φ) ⊢
    vlwp tid E (add_carry w #(int_of a) #(int_of b) #(int_of c) ok) Φ.
  Proof.
    iIntros (Hc) "H". rewrite /add_carry. pose proof (bits_pos w). assert (0 ≤ bits w) by lia.
    pose proof (int_range a) as Ha. pose proof (int_range b) as Hb.
    pose proof (int_nat _ c). rewrite /in_range /= in Ha Hb.
    assert (0 < pow2_bits w) as HP by lia.
    assert (2 ≤ pow2_bits w) by (rewrite pow2_bits_unfold; destruct w; simpl; lia).
    set (x := int_of a + int_of b + int_of c).
    assert (in_range Unsigned w (x `mod` pow2_bits w)) as Hl
      by (rewrite /in_range /=; apply Z.mod_pos_bound; lia).
    assert (in_range Unsigned w (x `div` pow2_bits w)) as Hh.
    { rewrite /in_range /=. split; [apply Z.div_pos; subst x; lia|]. apply Z.div_lt_upper_bound; subst x; nia. }
    vlwp_bind ((#_ + #_ + #_) `mod` #_)%E. vlwp_op. vlwp_op. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)).
    vlwp_bind (BinOp ShrOp (#_ + #_ + #_) #_)%E. vlwp_op. vlwp_op. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)).
    rewrite Z.shiftr_div_pow2; [|lia]. rewrite -pow2_bits_unfold.
    iApply ("H" $! (integer_of (x `mod` pow2_bits w) Hl)
                   (integer_of (x `div` pow2_bits w) Hh)).
    iPureIntro. apply Nat2Z.inj. rewrite (two_words _ _ _ _ _ x); [|subst x; lia|done|done].
    rewrite !Nat2Z.inj_add -!int_nat. done.
  Qed.

  Lemma sub_borrow_spec {w} (a b c : integer Unsigned w) ok tid E Φ :
    (nat_of c ≤ 1)%nat →
    (∀ diff borrow : integer Unsigned w,
        ⌜(nat_of diff + (nat_of b + nat_of c) =
          nat_of a + nat_of borrow * Z.to_nat (pow2_bits w))%nat⌝ -∗
        vlwp tid E (App (of_val ok) [ #(int_of diff); #(int_of borrow)]) Φ) ⊢
    vlwp tid E (sub_borrow w #(int_of a) #(int_of b) #(int_of c) ok) Φ.
  Proof.
    iIntros (Hc) "H". rewrite /sub_borrow. pose proof (bits_pos w). assert (0 ≤ bits w) by lia.
    pose proof (int_range a) as Ha. pose proof (int_range b) as Hb.
    pose proof (int_nat _ a). pose proof (int_nat _ b). pose proof (int_nat _ c).
    rewrite /in_range /= in Ha Hb.
    assert (2 ≤ pow2_bits w) by (rewrite pow2_bits_unfold; destruct w; simpl; lia).
    set (x := int_of a - int_of b - int_of c).
    set (o := if bool_decide (x < 0) then 1 else 0).
    assert (in_range Unsigned w (x `mod` pow2_bits w)) as Hl
      by (rewrite /in_range /=; apply Z.mod_pos_bound; lia).
    assert (in_range Unsigned w o) as Ho
      by (rewrite /in_range /=; subst o; case_bool_decide; lia).
    assert (x `mod` pow2_bits w = x + o * pow2_bits w) as Hm.
    { subst o. case_bool_decide.
      - symmetry. apply (Z.mod_unique _ _ (-1)); [left|]; subst x; lia.
      - rewrite Z.mod_small; subst x; lia. }
    vlwp_bind ((#_ - #_ - #_) `mod` #_)%E. vlwp_op. vlwp_op. vlwp_op.
    iApply (vlwp_value _ _ _ (LitV _)).
    iAssert (vlwp tid E (App (of_val ok) [ #(x `mod` pow2_bits w); #o]) Φ)%I
      with "[H]" as "H".
    { iApply ("H" $! (integer_of (x `mod` pow2_bits w) Hl) (integer_of o Ho)).
      iPureIntro. apply Nat2Z.inj. rewrite /nat_of /=.
      assert (0 ≤ x `mod` pow2_bits w) by (apply Z.mod_pos_bound; lia).
      assert (0 ≤ o) by (subst o; case_bool_decide; lia).
      rewrite !Nat2Z.inj_add Nat2Z.inj_mul !Z2Nat.id; [|lia..].
      rewrite Hm. subst x. lia. }
    vlwp_bind (if: #_ - #_ - #_ < #0 then #1 else #0)%E.
    vlwp_op. vlwp_op. vlwp_op. subst o x.
    destruct (bool_decide (int_of a - int_of b - int_of c < 0)); vlwp_if;
      by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.
End widths.
