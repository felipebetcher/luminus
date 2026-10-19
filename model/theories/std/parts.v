(** The parts of [std/memory.lus], and their reading as positive rationals.

    A [Part] is data of the library: the continued fraction of a positive
    rational ([lang.md] 2.10). The model reads a part as the [Qp]
    [part_top p / part_bottom p]. Here the data and the functions of the
    library are transcribed over [nat], line against line, and the reading
    is shown to agree with them: it is a bijection onto [Qp], and it takes
    [part_sum], [part_half], [part_of], [PartLe] and [PartLt] to [+], [/ 2],
    [*], [≤] and [<].

    [Nat] is [nat]. [add], [mul] and [sub] are [+], [*] and the [-] that
    stops at zero. [div] and [rem] are [Nat.div] and [Nat.modulo]: at a
    divisor of zero both give what the prelude's give, [0] and [a]. *)

From Stdlib Require Import QArith Qcanon Lia.
From stdpp Require Import numbers.
From iris.prelude Require Import options.

(** * The data and the functions, as the library writes them *)

(** A rational above 1: [Last n] is [n + 2], and [More n rest] is
    [n + 1 + 1/rest], with [rest] above 1. *)
Inductive Above :=
  | Last (n : nat)
  | More (n : nat) (rest : Above).

(** [Whole n] is [n + 1], and [Frac whole rest] is [whole + 1/rest]. *)
Inductive Part :=
  | Whole (n : nat)
  | Frac (whole : nat) (rest : Above).

(** The tuple [(top: Nat, bottom: Nat)] that [above_fraction] gives. *)
Record fraction := Fraction { top : nat; bottom : nat }.

(** A rational above 1 as a fraction in lowest terms. *)
Fixpoint above_fraction (a : Above) : fraction :=
  match a with
  | Last n => Fraction (n + 2) 1
  | More n rest =>
      let inner := above_fraction rest in
      Fraction (S n * inner.(top) + inner.(bottom)) inner.(top)
  end.

(** The numerator and the denominator of a part, in lowest terms. *)
Definition part_top (p : Part) : nat :=
  match p with
  | Whole n => S n
  | Frac whole rest =>
      let inner := above_fraction rest in
      whole * inner.(top) + inner.(bottom)
  end.

Definition part_bottom (p : Part) : nat :=
  match p with
  | Whole n => 1
  | Frac whole rest => (above_fraction rest).(top)
  end.

(** [top / bottom], for [top] above [bottom] and [bottom] above zero. *)
Fixpoint above_of (fuel top bottom : nat) : Above :=
  match fuel with
  | 0 => Last 0
  | S less =>
      let whole := Nat.div top bottom in
      let left := Nat.modulo top bottom in
      match left with
      | 0 => Last (whole - 2)
      | S r => More (whole - 1) (above_of less bottom left)
      end
  end.

(** The part [top / bottom], for [top] and [bottom] above zero. *)
Definition part_fraction (top bottom : nat) : Part :=
  let whole := Nat.div top bottom in
  let left := Nat.modulo top bottom in
  match left with
  | 0 => Whole (whole - 1)
  | S r => Frac whole (above_of bottom bottom left)
  end.

Definition part_sum (p q : Part) : Part :=
  part_fraction
    (part_top p * part_bottom q + part_top q * part_bottom p)
    (part_bottom p * part_bottom q).

Definition part_half (p : Part) : Part :=
  part_fraction (part_top p) (2 * part_bottom p).

Definition part_of (outer inner : Part) : Part :=
  part_fraction
    (part_top outer * part_top inner)
    (part_bottom outer * part_bottom inner).

Definition PartLe (p q : Part) : Prop :=
  part_top p * part_bottom q ≤ part_top q * part_bottom p.

Definition PartLt (p q : Part) : Prop :=
  part_top p * part_bottom q < part_top q * part_bottom p.

(** * The reading *)

(** A number above zero as a [Qp]. At zero it is 1, which no lemma reads. *)
Definition nat_q (n : nat) : Qp := pos_to_Qp (Pos.of_nat n).

Definition part_q (p : Part) : Qp := (nat_q (part_top p) / nat_q (part_bottom p))%Qp.

(** ** Numbers above zero *)

Lemma nat_q_add a b : 0 < a → 0 < b → nat_q (a + b) = (nat_q a + nat_q b)%Qp.
Proof.
  intros. unfold nat_q. rewrite pos_to_Qp_add, Nat2Pos.inj_add; [done|lia|lia].
Qed.

Lemma nat_q_mul a b : 0 < a → 0 < b → nat_q (a * b) = (nat_q a * nat_q b)%Qp.
Proof.
  intros. unfold nat_q. rewrite pos_to_Qp_mul, Nat2Pos.inj_mul; [done|lia|lia].
Qed.

Lemma nat_q_inj a b : 0 < a → 0 < b → nat_q a = nat_q b ↔ a = b.
Proof.
  intros. unfold nat_q. rewrite pos_to_Qp_inj_iff.
  split; [|by intros ->]. apply Nat2Pos.inj; lia.
Qed.

Lemma nat_q_le a b : 0 < a → 0 < b → (nat_q a ≤ nat_q b)%Qp ↔ a ≤ b.
Proof.
  intros. unfold nat_q. rewrite <-pos_to_Qp_inj_le, Pos2Nat.inj_le.
  rewrite !Nat2Pos.id; [done|lia|lia].
Qed.

Lemma nat_q_lt a b : 0 < a → 0 < b → (nat_q a < nat_q b)%Qp ↔ a < b.
Proof.
  intros. unfold nat_q. rewrite <-pos_to_Qp_inj_lt, Pos2Nat.inj_lt.
  rewrite !Nat2Pos.id; [done|lia|lia].
Qed.

(** ** Fractions of [Qp], by cross products *)

Local Lemma frac_common (x y z w : Qp) :
  (x / y = (x * w) / (y * w) ∧ z / w = (z * y) / (y * w))%Qp.
Proof.
  rewrite Qp.div_mul_cancel_r, (comm_L Qp.mul y w), Qp.div_mul_cancel_r. done.
Qed.

Lemma frac_eq (x y z w : Qp) : (x / y = z / w ↔ x * w = z * y)%Qp.
Proof.
  destruct (frac_common x y z w) as [-> ->]. split; [|by intros ->].
  apply (inj (λ q, q / (y * w))%Qp).
Qed.

Lemma frac_le (x y z w : Qp) : (x / y ≤ z / w ↔ x * w ≤ z * y)%Qp.
Proof.
  destruct (frac_common x y z w) as [-> ->]. symmetry. apply Qp.div_le_mono_r.
Qed.

Lemma frac_lt (x y z w : Qp) : (x / y < z / w ↔ x * w < z * y)%Qp.
Proof.
  destruct (frac_common x y z w) as [-> ->]. symmetry. apply Qp.div_lt_mono_r.
Qed.

Lemma frac_add (x y z w : Qp) : (x / y + z / w = (x * w + z * y) / (y * w))%Qp.
Proof.
  destruct (frac_common x y z w) as [-> ->]. by rewrite Qp.div_add_distr.
Qed.

Lemma frac_mul (x y z w : Qp) : (x / y * (z / w) = (x * z) / (y * w))%Qp.
Proof.
  unfold Qp.div. rewrite Qp.inv_mul_distr, <-!(assoc_L Qp.mul). f_equal.
  rewrite !(assoc_L Qp.mul). f_equal. apply (comm_L Qp.mul).
Qed.

Lemma frac_half (x y : Qp) : (x / y / 2 = x / (2 * y))%Qp.
Proof. by rewrite Qp.div_div, (comm_L Qp.mul y 2%Qp). Qed.

Lemma nat_frac_eq a b c d :
  0 < a → 0 < b → 0 < c → 0 < d →
  (nat_q a / nat_q b = nat_q c / nat_q d)%Qp ↔ a * d = c * b.
Proof.
  intros. rewrite frac_eq, <-!nat_q_mul by lia. apply nat_q_inj; lia.
Qed.

(** ** Each part is above zero *)

(** A rational above 1 has its top above its bottom, and its bottom above
    zero. *)
Lemma above_fraction_pos a :
  0 < (above_fraction a).(bottom) < (above_fraction a).(top).
Proof. induction a; simpl; lia. Qed.

(** So [part_q] divides by a number above zero, and [nat_q] reads both
    numbers as they are. *)
Lemma part_top_pos p : 0 < part_top p.
Proof. destruct p as [|w rest]; simpl; [lia|]. pose proof (above_fraction_pos rest). lia. Qed.

Lemma part_bottom_pos p : 0 < part_bottom p.
Proof. destruct p as [|w rest]; simpl; [lia|]. pose proof (above_fraction_pos rest). lia. Qed.

(** ** The part of a fraction *)

(** [above_of] computes the continued fraction of [top / bottom]. Each step
    takes the remainder below [bottom] as the next [bottom], so a [fuel] at
    least [bottom] never runs out, and the fraction it gives is [top /
    bottom]: the cross products are equal. *)
Lemma above_of_cross fuel t b :
  0 < b → b < t → b ≤ fuel →
  let inner := above_fraction (above_of fuel t b) in
  inner.(top) * b = t * inner.(bottom).
Proof.
  revert t b. induction fuel as [|less IH]; intros t b Hb Ht Hf; [lia|].
  pose proof (Nat.div_mod_eq t b) as Hdm.
  pose proof (Nat.mod_upper_bound t b ltac:(lia)) as Hlt.
  cbn [above_of]. destruct (t mod b) as [|r] eqn:Hr.
  - cbn. assert (2 ≤ t / b) by nia. nia.
  - specialize (IH b (S r) ltac:(lia) ltac:(lia) ltac:(lia)). cbn in IH |- *.
    assert (1 ≤ t / b) by nia.
    replace (S (t / b - 1)) with (t / b) by lia. nia.
Qed.

Lemma part_fraction_cross t b :
  0 < t → 0 < b →
  part_top (part_fraction t b) * b = t * part_bottom (part_fraction t b).
Proof.
  intros Ht Hb.
  pose proof (Nat.div_mod_eq t b) as Hdm.
  pose proof (Nat.mod_upper_bound t b ltac:(lia)) as Hlt.
  unfold part_fraction. destruct (t mod b) as [|r] eqn:Hr.
  - cbn. assert (1 ≤ t / b) by nia.
    replace (S (t / b - 1)) with (t / b) by lia. nia.
  - pose proof (above_of_cross b b (S r) ltac:(lia) ltac:(lia) ltac:(lia)) as H.
    cbn in H |- *. nia.
Qed.

(** The core: [part_fraction t b] reads as [t / b]. The literal [m/n] of a
    part is the one spelling of [m / n] ([lang.md] 2.10, 2.11), which is
    [part_fraction m n] by this lemma and [part_q_inj]: see [part_literal]. *)
Lemma part_q_fraction t b :
  0 < t → 0 < b → part_q (part_fraction t b) = (nat_q t / nat_q b)%Qp.
Proof.
  intros. unfold part_q. apply nat_frac_eq; auto using part_top_pos, part_bottom_pos.
  by apply part_fraction_cross.
Qed.

(** ** One spelling for each rational *)

(** Past [bottom], more fuel changes nothing. *)
Lemma above_of_fuel f f' t b :
  0 < b → b ≤ f → b ≤ f' → above_of f t b = above_of f' t b.
Proof.
  revert f' t b. induction f as [|f IH]; intros [|f'] t b Hb Hf Hf'; [lia..|].
  pose proof (Nat.mod_upper_bound t b ltac:(lia)).
  cbn [above_of]. destruct (t mod b) as [|r] eqn:Hr; [done|].
  f_equal. apply IH; lia.
Qed.

(** [above_of] reads only the ratio of [top] and [bottom]. *)
Lemma above_of_scale f k t b :
  0 < k → 0 < b → above_of f (k * t) (k * b) = above_of f t b.
Proof.
  revert t b. induction f as [|f IH]; intros t b Hk Hb; [done|].
  cbn [above_of]. rewrite Nat.Div0.div_mul_cancel_l, Nat.Div0.mul_mod_distr_l by lia.
  destruct (t mod b) as [|r] eqn:Hr; [by rewrite Nat.mul_0_r|].
  destruct (k * S r) as [|m] eqn:Hm; [nia|].
  f_equal. rewrite <-Hm. apply IH; lia.
Qed.

Lemma part_fraction_scale k t b :
  0 < k → 0 < b → part_fraction (k * t) (k * b) = part_fraction t b.
Proof.
  intros Hk Hb. pose proof (Nat.mod_upper_bound t b ltac:(lia)).
  unfold part_fraction. rewrite Nat.Div0.div_mul_cancel_l, Nat.Div0.mul_mod_distr_l by lia.
  destruct (t mod b) as [|r] eqn:Hr; [by rewrite Nat.mul_0_r|].
  destruct (k * S r) as [|m] eqn:Hm; [nia|].
  f_equal. rewrite <-Hm, above_of_scale by lia. apply above_of_fuel; nia.
Qed.

(** [above_of] gives back the value whose fraction it is given: the
    structure keeps [rest] above 1, so each step finds the term it was
    built from. *)
Lemma above_of_above_fraction a f :
  (above_fraction a).(bottom) ≤ f →
  above_of f (above_fraction a).(top) (above_fraction a).(bottom) = a.
Proof.
  revert f. induction a as [n|n rest IH]; intros f Hf; cbn in Hf.
  - destruct f as [|f]; [lia|]. cbn [above_of above_fraction top bottom].
    rewrite Nat.div_1_r, Nat.mod_1_r. f_equal. lia.
  - pose proof (above_fraction_pos rest) as [Hb Ht].
    destruct f as [|f]; [lia|]. cbn [above_of above_fraction top bottom].
    set (T := (above_fraction rest).(top)) in *.
    set (B := (above_fraction rest).(bottom)) in *.
    rewrite <-(Nat.div_unique (S n * T + B) T (S n) B),
      <-(Nat.mod_unique (S n * T + B) T (S n) B) by lia.
    specialize (IH f ltac:(lia)). fold T B in IH.
    destruct B as [|B']; [lia|]. rewrite IH. f_equal. lia.
Qed.

Lemma part_fraction_top_bottom p : part_fraction (part_top p) (part_bottom p) = p.
Proof.
  destruct p as [n|w rest].
  - unfold part_fraction. cbn [part_top part_bottom].
    rewrite Nat.div_1_r, Nat.mod_1_r. f_equal. lia.
  - pose proof (above_fraction_pos rest) as [Hb Ht].
    unfold part_fraction. cbn [part_top part_bottom].
    set (T := (above_fraction rest).(top)) in *.
    set (B := (above_fraction rest).(bottom)) in *.
    rewrite <-(Nat.div_unique (w * T + B) T w B),
      <-(Nat.mod_unique (w * T + B) T w B) by lia.
    pose proof (above_of_above_fraction rest T ltac:(lia)) as H. fold T B in H.
    destruct B as [|B']; [lia|]. by rewrite H.
Qed.

(** Two parts of one reading are one value. *)
Lemma part_q_inj p q : part_q p = part_q q → p = q.
Proof.
  intros H. unfold part_q in H.
  apply nat_frac_eq in H; auto using part_top_pos, part_bottom_pos.
  pose proof (part_bottom_pos p). pose proof (part_bottom_pos q).
  rewrite <-(part_fraction_top_bottom p), <-(part_fraction_top_bottom q).
  rewrite <-(part_fraction_scale (part_bottom q) (part_top p) (part_bottom p)),
    <-(part_fraction_scale (part_bottom p) (part_top q) (part_bottom q)) by done.
  f_equal; lia.
Qed.

(** Every positive rational is [t / b] with [t] and [b] above zero. *)
Lemma Qp_fraction (q : Qp) : ∃ t b : positive, q = (pos_to_Qp t / pos_to_Qp b)%Qp.
Proof.
  destruct q as [[[[|t|t] b] Hcanon] Hpos];
    unfold Qclt, Qlt in Hpos; simpl in Hpos; [lia| |lia].
  exists t, b. apply Qp.to_Qc_inj_iff. apply Qc_is_canon. simpl.
  rewrite !Qred_correct, Qmake_Qdiv. done.
Qed.

(** Every positive rational is the reading of a part: the reading is onto. *)
Lemma part_q_onto (q : Qp) : ∃ t b, 0 < t ∧ 0 < b ∧ q = part_q (part_fraction t b).
Proof.
  destruct (Qp_fraction q) as (t & b & ->).
  exists (Pos.to_nat t), (Pos.to_nat b). split_and!; [lia|lia|].
  rewrite part_q_fraction by lia. unfold nat_q. by rewrite !Pos2Nat.id.
Qed.

Lemma part_q_surj (q : Qp) : ∃ p, part_q p = q.
Proof. destruct (part_q_onto q) as (t & b & _ & _ & ->). eauto. Qed.

(** The literal [m/n] is the one spelling of [m / n] ([lang.md] 2.10): any
    value that reads as [m / n] is [part_fraction m n]. *)
Lemma part_literal m n p :
  0 < m → 0 < n → part_q p = (nat_q m / nat_q n)%Qp → p = part_fraction m n.
Proof. intros ?? H. apply part_q_inj. by rewrite H, part_q_fraction. Qed.

(** ** The functions and the orders *)

Lemma part_q_sum p q : part_q (part_sum p q) = (part_q p + part_q q)%Qp.
Proof.
  pose proof (part_top_pos p). pose proof (part_top_pos q).
  pose proof (part_bottom_pos p). pose proof (part_bottom_pos q).
  unfold part_sum. rewrite part_q_fraction by nia. unfold part_q.
  rewrite frac_add, nat_q_add, !nat_q_mul by nia. done.
Qed.

Lemma part_q_half p : part_q (part_half p) = (part_q p / 2)%Qp.
Proof.
  pose proof (part_top_pos p). pose proof (part_bottom_pos p).
  unfold part_half. rewrite part_q_fraction by lia. unfold part_q.
  rewrite frac_half, nat_q_mul by lia. done.
Qed.

Lemma part_q_of p q : part_q (part_of p q) = (part_q p * part_q q)%Qp.
Proof.
  pose proof (part_top_pos p). pose proof (part_top_pos q).
  pose proof (part_bottom_pos p). pose proof (part_bottom_pos q).
  unfold part_of. rewrite part_q_fraction by nia. unfold part_q.
  rewrite frac_mul, !nat_q_mul by lia. done.
Qed.

Lemma part_le p q : PartLe p q ↔ (part_q p ≤ part_q q)%Qp.
Proof.
  pose proof (part_top_pos p). pose proof (part_top_pos q).
  pose proof (part_bottom_pos p). pose proof (part_bottom_pos q).
  unfold PartLe, part_q. rewrite frac_le, <-!nat_q_mul by lia.
  rewrite nat_q_le by nia. done.
Qed.

Lemma part_lt p q : PartLt p q ↔ (part_q p < part_q q)%Qp.
Proof.
  pose proof (part_top_pos p). pose proof (part_top_pos q).
  pose proof (part_bottom_pos p). pose proof (part_bottom_pos q).
  unfold PartLt, part_q. rewrite frac_lt, <-!nat_q_mul by lia.
  rewrite nat_q_lt by nia. done.
Qed.

(** ** The literals *)

(** [1] is the spelling of [1/1]: [Whole 0], which reads as 1. *)
Lemma part_fraction_one : part_fraction 1 1 = Whole 0.
Proof. done. Qed.

Lemma part_q_one : part_q (Whole 0) = 1%Qp.
Proof. apply Qp.div_diag. Qed.

(** The examples of [lang.md] 2.10: [1/2] is [Frac 0 (Last 0)], [2/4] is
    the same value, and [part_sum(1/2, 1/2)] is [1] by conversion. *)
Lemma part_fraction_half : part_fraction 1 2 = Frac 0 (Last 0).
Proof. done. Qed.

Lemma part_fraction_two_quarters : part_fraction 2 4 = Frac 0 (Last 0).
Proof. done. Qed.

Lemma part_sum_halves : part_sum (Frac 0 (Last 0)) (Frac 0 (Last 0)) = Whole 0.
Proof. done. Qed.
