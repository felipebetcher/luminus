(** The reading of the types of memory.

    A type of the language is read as a count of cells, a relation between
    a value, a part and the words of those cells, which of the cells a
    value fills, and the erased part of a value: what the value names and
    no word holds. A content is empty or holds a value. An access is a run
    of cells, what the content says of their words, which are full, and the
    erased part of the content. *)

From luminus Require Import layout.
From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Export machine.
From luminus Require Import wide.
From iris.prelude Require Import options.
(** A byte and the pieces of an address are those of [layout.v]. The rest of
    [layout.v] is imported where it is read: its names are the library's,
    and some are names of stdpp and of the model too. *)
Export layout(byte(..), pieces).

(** * Lists *)

Lemma fmap_plus_0 (xs : list nat) : plus 0 <$> xs = xs.
Proof. induction xs as [|x xs IH]; [done|]. by rewrite fmap_cons IH. Qed.

Lemma fmap_plus_S (k : nat) (xs : list nat) :
  plus k <$> (S <$> xs) = plus (S k) <$> xs.
Proof.
  rewrite -list_fmap_compose. apply list_fmap_ext. intros _ x _. simpl. lia.
Qed.

(** A list of marks is not itself with more added to each. *)
Lemma fmap_plus_S_ne (k : nat) (xs : list nat) :
  xs ≠ [] → xs ≠ plus (S k) <$> xs.
Proof. destruct xs as [|x xs]; [done|]. intros _ [= ? _]. lia. Qed.

(** One value added on top of each list. *)
Definition tops {A} (t : A) (gs : list (list A)) : list (list A) :=
  (λ g, g ++ [t]) <$> gs.

Lemma tops_inj {A} (t1 t2 : A) gs1 gs2 :
  tops t1 gs1 = tops t2 gs2 → gs1 = gs2 ∧ (gs1 ≠ [] → t1 = t2).
Proof.
  revert gs2. induction gs1 as [|g1 gs1 IH]; intros [|g2 gs2] Heq;
    simplify_eq/=; [done|].
  destruct (IH _ H0) as [-> _].
  apply app_inj_tail in H as [-> ->]. done.
Qed.

Lemma tops_heights {A} (t : A) gs : length <$> tops t gs = S <$> (length <$> gs).
Proof.
  rewrite /tops -!list_fmap_compose. apply list_fmap_ext. intros _ g _.
  rewrite /= length_app /=. lia.
Qed.

Lemma blanks_heights {A} (hs : list nat) :
  length <$> ((λ h, replicate h (@blank A)) <$> hs) = hs.
Proof.
  induction hs as [|h hs IH]; [done|].
  by rewrite !fmap_cons length_replicate IH.
Qed.

(** * Bytes *)

Definition byte_lit (b : byte) : lit :=
  match b with Num n => LitInt n | Piece l k => LitPiece l k end.

Global Instance byte_lit_inj : Inj (=) (=) byte_lit.
Proof. by intros [?|??] [?|??] [=]; subst. Qed.

Global Instance byte_eq_dec : EqDecision byte.
Proof. solve_decision. Defined.

(** A byte is a number below 256, or one of the eight pieces of an
    address. A piece names an address and no type. *)
Definition byte_ok (b : byte) : Prop :=
  match b with Num n => (0 ≤ n < 256)%Z | Piece _ k => (k < 8)%nat end.

Lemma byte_ok_byte b : byte_ok b → is_byte_val (LitV (byte_lit b)).
Proof. by destruct b. Qed.

(** The mark of a byte that a value defines, and of a byte it leaves free:
    full and empty. *)
Definition byte_mark (ob : option byte) : nat :=
  match ob with Some _ => 0%nat | None => 1%nat end.

(** The words [ws] hold the bytes [obs]: each byte a value defines is in its
    cell, and a byte it leaves free is any word. *)
Definition bytes_held (obs : list (option byte)) (ws : list val) : Prop :=
  Forall2 (λ ob w, ∀ b, ob = Some b → w = LitV (byte_lit b) ∧ byte_ok b) obs ws.

Lemma bytes_held_app obs1 obs2 ws1 ws2 :
  bytes_held obs1 ws1 → bytes_held obs2 ws2 →
  bytes_held (obs1 ++ obs2) (ws1 ++ ws2).
Proof. apply Forall2_app. Qed.

Lemma bytes_held_none (n : nat) ws :
  length ws = n → bytes_held (replicate n None) ws.
Proof.
  intros <-. induction ws as [|w ws IH]; constructor; [done|apply IH].
Qed.

Lemma bytes_held_some (bs : list byte) :
  Forall byte_ok bs →
  bytes_held (Some <$> bs) ((λ b, LitV (byte_lit b)) <$> bs).
Proof.
  induction 1 as [|b bs Hb _ IH]; constructor; [|done].
  by intros ? [= <-].
Qed.

(** Each byte that [obs1] defines is defined the same in [obs2]. *)
Definition bytes_below (obs1 obs2 : list (option byte)) : Prop :=
  Forall2 (λ o1 o2, ∀ b, o1 = Some b → o2 = Some b) obs1 obs2.

(** Words that hold bytes hold the bytes below them. *)
Lemma bytes_held_below obs1 obs2 ws :
  bytes_below obs1 obs2 → bytes_held obs2 ws → bytes_held obs1 ws.
Proof.
  revert obs2 ws. induction obs1 as [|o1 obs1 IH]; intros obs2 ws Hb Hh.
  - apply Forall2_nil_inv_l in Hb as ->. apply Forall2_nil_inv_l in Hh as ->.
    constructor.
  - apply Forall2_cons_inv_l in Hb as (o2 & obs2' & Ho & Hb & ->).
    apply Forall2_cons_inv_l in Hh as (w & ws' & Hw & Hh & ->).
    constructor; [|by eapply IH]. intros b Hb1. by apply Hw, Ho.
Qed.

Lemma bytes_below_some (bs1 bs2 : list byte) :
  bytes_below (Some <$> bs1) (Some <$> bs2) → bs1 = bs2.
Proof.
  revert bs2. induction bs1 as [|b1 bs1 IH]; intros [|b2 bs2] H;
    inversion H as [|?? ?? Hb Hbs]; subst; [done|].
  specialize (Hb b1 eq_refl). simplify_eq. f_equal. by apply IH.
Qed.

(** The bytes [bs] hold each byte that [obs] defines, at its index: what
    [Reads] of [layout.v] says of the bytes of a value. A byte that [obs]
    leaves free is any content. *)
Definition bytes_read (obs bs : list (option byte)) : Prop :=
  ∀ (i : nat) b, obs !! i = Some (Some b) → bs !! i = Some (Some b).

Lemma bytes_read_app obs1 obs2 bs :
  bytes_read obs1 bs → bytes_read obs2 (drop (length obs1) bs) →
  bytes_read (obs1 ++ obs2) bs.
Proof.
  intros H1 H2 i b Hi. destruct (decide (i < length obs1)%nat).
  - rewrite lookup_app_l in Hi; [|done]. by apply H1.
  - rewrite lookup_app_r in Hi; [|lia]. apply H2 in Hi.
    rewrite lookup_drop in Hi. rewrite -Hi. f_equal. lia.
Qed.

Lemma bytes_read_none (n : nat) bs : bytes_read (replicate n None) bs.
Proof. intros i b Hi. by apply lookup_replicate in Hi as [? _]. Qed.

Lemma bytes_read_nil bs : bytes_read [] bs.
Proof. by intros ??. Qed.

Lemma bytes_read_take (n : nat) obs bs : take n bs = obs → bytes_read obs bs.
Proof. intros <- i b Hi. by apply lookup_take_Some in Hi as [? _]. Qed.

(** The words that hold the bytes of a run of bytes are those bytes. *)
Lemma bytes_held_some_inv (bs : list byte) ws :
  bytes_held (Some <$> bs) ws → ws = (λ b, LitV (byte_lit b)) <$> bs.
Proof.
  revert ws. induction bs as [|b bs IH]; intros ws H.
  - by apply Forall2_nil_inv_l in H.
  - apply Forall2_cons_inv_l in H as (w & ws' & Hw & Hws & ->).
    destruct (Hw b eq_refl) as [-> _]. by rewrite fmap_cons (IH ws' Hws).
Qed.

Lemma bytes_below_app obs1 obs2 obs1' obs2' :
  length obs1 = length obs1' →
  bytes_below (obs1 ++ obs2) (obs1' ++ obs2') →
  bytes_below obs1 obs1' ∧ bytes_below obs2 obs2'.
Proof. apply Forall2_app_inv. Qed.

Lemma byte_mark_some (bs : list byte) :
  byte_mark <$> (Some <$> bs) = replicate (length bs) 0%nat.
Proof. induction bs as [|b bs IH]; [done|]. by rewrite !fmap_cons IH. Qed.

Lemma byte_mark_none (n : nat) :
  byte_mark <$> replicate n None = replicate n 1%nat.
Proof. by rewrite fmap_replicate. Qed.

(** * Layout *)

(** The layout of section 5 of [lang.md], in bytes. An alignment is a power
    of two below [2^64]. *)
Definition is_align (a : nat) : Prop := ∃ k : nat, (k < 64 ∧ a = 2 ^ k)%nat.

Lemma is_align_pos a : is_align a → (0 < a)%nat.
Proof. intros (k & _ & ->). apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia. Qed.

Lemma is_align_1 : is_align 1.
Proof. exists 0%nat. split; [lia|done]. Qed.

Lemma is_align_8 : is_align 8.
Proof. exists 3%nat. split; [lia|done]. Qed.

Lemma is_align_bound a : is_align a → (Z.of_nat a < 2 ^ 64)%Z.
Proof.
  intros (k & ? & ->). rewrite Nat2Z.inj_pow.
  apply Z.pow_lt_mono_r; lia.
Qed.

(** The larger of two alignments is one, and both divide it. *)
Lemma is_align_max a b : is_align a → is_align b → is_align (a `max` b).
Proof. intros ??. destruct (Nat.max_spec a b) as [[_ ->]|[_ ->]]; done. Qed.

Lemma is_align_divide a b : is_align a → is_align b → (a ≤ b)%nat → (a | b)%nat.
Proof.
  intros (i & _ & ->) (j & _ & ->) Hle.
  assert (i ≤ j)%nat as Hij.
  { destruct (decide (i ≤ j)%nat); [done|].
    pose proof (Nat.pow_lt_mono_r 2 j i ltac:(lia) ltac:(lia)). lia. }
  exists (2 ^ (j - i))%nat. rewrite -Nat.pow_add_r. f_equal. lia.
Qed.

(** The bytes from the offset [o] to the next offset that [a] divides. *)
Definition pad (o a : nat) : nat := ((a - o `mod` a) `mod` a)%nat.

(** [o] rounded up to a multiple of [a]. *)
Definition round_up (o a : nat) : nat := (o + pad o a)%nat.

Lemma round_up_spec o a :
  (0 < a)%nat → (a | round_up o a)%nat ∧ (o ≤ round_up o a < o + a)%nat.
Proof.
  intros Ha. rewrite /round_up /pad.
  pose proof (Nat.mod_upper_bound o a ltac:(lia)) as Hlt.
  destruct (decide (o `mod` a = 0)%nat) as [H0|H0].
  - rewrite H0 Nat.sub_0_r Nat.Div0.mod_same Nat.add_0_r. split; [|lia].
    by apply Nat.Lcm0.mod_divide.
  - rewrite (Nat.mod_small (a - o `mod` a)); [|lia]. split; [|lia].
    exists (S (o `div` a)).
    pose proof (Nat.div_mod_eq o a). lia.
Qed.

Lemma round_up_aligned o a : (a | o)%nat → round_up o a = o.
Proof.
  intros [k ->]. rewrite /round_up /pad.
  destruct (decide (a = 0)%nat) as [->|?]; [done|].
  rewrite Nat.Div0.mod_mul Nat.sub_0_r Nat.Div0.mod_same. lia.
Qed.

(** The fields of a C struct, each a size and an alignment: each at the
    next offset its alignment divides, from the offset [o]. *)
Fixpoint struct_offsets (o : nat) (fs : list (nat * nat)) : list nat :=
  match fs with
  | [] => []
  | (s, a) :: fs => round_up o a :: struct_offsets (round_up o a + s) fs
  end.

(** Where the last field ends. *)
Fixpoint struct_end (o : nat) (fs : list (nat * nat)) : nat :=
  match fs with
  | [] => o
  | (s, a) :: fs => struct_end (round_up o a + s) fs
  end.

(** The largest alignment of the fields, 1 with none. *)
Definition struct_align (fs : list (nat * nat)) : nat :=
  foldr Nat.max 1%nat (snd <$> fs).

(** The size, rounded up to the alignment. *)
Definition struct_size (fs : list (nat * nat)) : nat :=
  round_up (struct_end 0 fs) (struct_align fs).

Lemma struct_align_is_align fs :
  Forall (λ f, is_align f.2) fs → is_align (struct_align fs).
Proof.
  induction 1 as [|[s a] fs Ha _ IH]; [apply is_align_1|].
  by apply is_align_max.
Qed.

Lemma struct_align_divide fs f :
  Forall (λ f, is_align f.2) fs → f ∈ fs → (f.2 | struct_align fs)%nat.
Proof.
  intros Hfs Hf. apply is_align_divide.
  - by eapply Forall_forall in Hfs.
  - by apply struct_align_is_align.
  - clear Hfs. rewrite /struct_align.
    induction fs as [|[s a] fs IH]; [by apply elem_of_nil in Hf|].
    rewrite fmap_cons /=.
    apply elem_of_cons in Hf as [->|Hf]; [simpl; lia|].
    specialize (IH Hf). lia.
Qed.

Lemma struct_size_divide fs :
  Forall (λ f, is_align f.2) fs → (struct_align fs | struct_size fs)%nat.
Proof.
  intros Hfs. apply round_up_spec, is_align_pos, struct_align_is_align, Hfs.
Qed.

(** A type of the tag shape: the tag is [w] bytes at offset 0, and each
    constructor is a struct of its own, at one offset: the first after the
    tag that the largest alignment among them divides ([lang.md] 5). The
    bytes between the tag and that offset are padding. *)
Definition tag_fields_align (cs : list (list (nat * nat))) : nat :=
  foldr Nat.max 1%nat (struct_align <$> cs).
Definition tag_offset (w : nat) (cs : list (list (nat * nat))) : nat :=
  round_up w (tag_fields_align cs).
Definition tag_align (w : nat) (cs : list (list (nat * nat))) : nat :=
  w `max` tag_fields_align cs.
Definition tag_size (w : nat) (cs : list (list (nat * nat))) : nat :=
  round_up (tag_offset w cs + foldr Nat.max 0%nat (struct_size <$> cs))
    (tag_align w cs).

Lemma tag_fields_align_is_align cs :
  Forall (Forall (λ f, is_align f.2)) cs → is_align (tag_fields_align cs).
Proof.
  induction 1 as [|fs cs Hfs _ IH]; [apply is_align_1|].
  apply is_align_max; [|done]. by apply struct_align_is_align.
Qed.

Lemma tag_align_is_align w cs :
  is_align w → Forall (Forall (λ f, is_align f.2)) cs → is_align (tag_align w cs).
Proof.
  intros. apply is_align_max; [done|].
  by apply tag_fields_align_is_align.
Qed.

Lemma tag_size_divide w cs :
  is_align w → Forall (Forall (λ f, is_align f.2)) cs → (tag_align w cs | tag_size w cs)%nat.
Proof.
  intros. apply round_up_spec, is_align_pos, tag_align_is_align; done.
Qed.

(** The offset of the constructors is aligned for each of their fields. *)
Lemma tag_offset_divide w cs :
  Forall (Forall (λ f, is_align f.2)) cs → (tag_fields_align cs | tag_offset w cs)%nat.
Proof.
  intros. apply round_up_spec, is_align_pos, tag_fields_align_is_align. done.
Qed.

Section types.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (l : loc) (q : Qp) (w : val) (ws : list val) (n : nat).

  (** * A type *)

  (** [ty_car] is the values of the type, as a content names them: every
      field, erased or not. [ty_size] is its length in cells. [ty_rep v q ws]
      says that [ws] are the words of [v] in the program, and holds the part
      [q] of every token [v] holds. A value held by the program, in
      registers, is its words with [ty_rep v 1].

      [ty_fill v] is the mark of each cell: a value fills its cells, but
      for an array, whose value has an empty cell where its element is
      empty. [ty_empty] is the marks of the cells when the content is
      empty.

      [ty_ghost v] is the erased part of [v], cell by cell and level by
      level, and [ty_heights] is how many levels each cell has. [ty_code v]
      is the erased part of [v] as one value. It is read for a type of no
      cell, which has no level to keep it: the record around it keeps it.

      [ty_align] is the alignment of section 5 of [lang.md]: a power of two
      that divides the size. [ty_bytes v] is [to_bytes] of [v]: one entry
      for each byte, and none for a byte that nothing defines, padding and
      an empty element.

      [ty_filled v] is [Filled(v)] of the prelude: every cell of every
      array in [v] is full ([lang.md] 3.1). A filled value marks a byte it
      defines full and a byte it leaves free empty, and its words hold its
      bytes. So its access is the access to its bytes, at any part.

      [ty_fixed] says that a value of no cell is known from its type: its
      erased part is one value. A record whose fields are all fixed keeps
      no level of its own.

      Three laws. No value marks its cells as an empty content does, or as
      an empty array around it does. A value is known from its words, its
      tokens, its marks and its erased part. Two parts of the tokens of a
      value join.

      The words of any value hold the bytes it defines. A filled value of a
      type that keeps no erased level, and that is fixed where it takes no
      cell, is known from the bytes it defines. Every word of a value is a
      byte, as every cell holds one: the stores of a value write its
      words.

      [ty_layout] is [layout(T)] of the prelude, the layout the checker
      computes for the type ([lang.md] 2.10, section 5), and [ty_view v] is
      [rep(v)], the value seen through it. [ty_erased] says that the type
      has no bits: it is held at [0] or tracked, as a field held at [0], a
      token and a fact are. A field of such a type is [Erased] in the
      layout of its record. The model needs the flag to tell these from a
      type in the program that takes no cell, such as an empty record, whose
      field is a [Field].

      The laws of the layout say that the definitions of [layout.v] over
      [ty_layout] and [ty_view] agree with what the model has: the size,
      the alignment, [Filled], [Bounded], the bytes of a value, and, where
      the layout is [whole], what reading a value off bytes needs. A value
      the laws speak of is well formed: it is a value of the type.

      [Filled] of the library skips a field that is [Erased], so
      [ty_filled] of a record skips a field of no bits too, and the two
      agree at every type. Two laws say what is left of such a field: it
      marks no cell and defines no byte, and where its type is fixed, every
      value of it is filled. *)
  Record type := Ty {
    ty_car : Type;
    ty_size : nat;
    ty_rep : ty_car → Qp → list val → vProp;
    ty_fill : ty_car → list nat;
    ty_empty : list nat;
    ty_heights : list nat;
    ty_ghost : ty_car → list (list erasure);
    ty_code : ty_car → erasure;
    ty_align : nat;
    ty_bytes : ty_car → list (option byte);
    ty_filled : ty_car → Prop;
    ty_fixed : bool;
    ty_wf : ty_car → Prop;
    ty_decode : list val → option ty_car;
    ty_layout : Layout;
    ty_view : ty_car → Rep ty_layout;
    ty_erased : bool;
    ty_rep_size v q ws : ty_rep v q ws ⊢ ⌜length ws = ty_size⌝;
    ty_fill_size v q ws : ty_rep v q ws ⊢ ⌜length (ty_fill v) = ty_size⌝;
    ty_empty_size : length ty_empty = ty_size;
    ty_heights_size : length ty_heights = ty_size;
    ty_ghost_heights v q ws :
      ty_rep v q ws ⊢ ⌜length <$> ty_ghost v = ty_heights⌝;
    ty_fill_mark v q ws :
      ty_rep v q ws ⊢
      ⌜(0 < ty_size)%nat → ∀ k : nat, ty_fill v ≠ plus k <$> ty_empty⌝;
    ty_agree v1 v2 q1 q2 ws :
      ty_rep v1 q1 ws -∗ ty_rep v2 q2 ws -∗
      ⌜ty_fill v1 = ty_fill v2 → ty_ghost v1 = ty_ghost v2 →
       (ty_size = O → ty_code v1 = ty_code v2) → v1 = v2⌝;
    ty_join v p q ws : ty_rep v p ws -∗ ty_rep v q ws -∗ ty_rep v (p + q) ws;
    ty_align_ok : is_align ty_align;
    ty_align_size : (ty_align | ty_size)%nat;
    ty_wf_bytes v : ty_wf v → length (ty_bytes v) = ty_size;
    ty_rep_wf v q ws : ty_rep v q ws ⊢ ⌜ty_wf v⌝;
    ty_filled_fill v : ty_filled v → ty_fill v = byte_mark <$> ty_bytes v;
    ty_filled_rep v q ws :
      ty_rep v q ws ⊢ ⌜ty_filled v → bytes_held (ty_bytes v) ws⌝;
    ty_fixed_code v1 v2 q1 q2 ws1 ws2 :
      ty_rep v1 q1 ws1 -∗ ty_rep v2 q2 ws2 -∗
      ⌜ty_fixed = true → ty_size = O → ty_code v1 = ty_code v2⌝;
    ty_decode_rep v q ws :
      ty_rep v q ws ⊢
      ⌜ty_filled v → Forall (λ h, h = O) ty_heights → (ty_size = O → ty_fixed = true) →
       ty_decode ws = Some v⌝;
    ty_rep_bytes v q ws : ty_rep v q ws ⊢ ⌜bytes_held (ty_bytes v) ws⌝;
    ty_bytes_known v1 v2 :
      ty_wf v1 → ty_wf v2 → ty_filled v1 → ty_filled v2 →
      ty_heights = replicate ty_size 0%nat → (ty_size = O → ty_fixed = true) →
      bytes_below (ty_bytes v1) (ty_bytes v2) → v1 = v2;
    ty_rep_byte v q ws : ty_rep v q ws ⊢ ⌜Forall is_byte_val ws⌝;
    ty_layout_size : size_of ty_layout = ty_size;
    ty_layout_align : align_of ty_layout = ty_align;
    ty_layout_sized : sized ty_layout = true;
    ty_erased_none : ty_erased = true → ty_size = O ∧ ty_align = 1%nat;
    ty_view_filled v : ty_wf v → ty_filled v → FilledRep ty_layout (ty_view v);
    ty_filled_view v : ty_wf v → FilledRep ty_layout (ty_view v) → ty_filled v;
    ty_view_bounded v : ty_wf v → BoundedRep ty_layout (ty_view v);
    ty_view_bytes v : ty_wf v → fit ty_size (serialize ty_layout (ty_view v) 0) = ty_bytes v;
    ty_view_apart v :
      ty_wf v → whole ty_layout = true → laid_apart ty_layout (ty_view v) = true;
    ty_view_reads v bs (at' : nat) :
      ty_wf v → Reads ty_layout (ty_view v) bs at' → bytes_read (ty_bytes v) (drop at' bs);
    ty_whole_heights : whole ty_layout = true → ty_heights = replicate ty_size 0%nat;
    ty_whole_fixed : whole ty_layout = true → ty_fixed = true;
    ty_whole_rep v q ws :
      whole ty_layout = true → ty_wf v → ty_filled v →
      bytes_held (ty_bytes v) ws → Forall is_byte_val ws → ⊢ ty_rep v q ws;
    ty_erased_bare v : ty_erased = true → ty_fill v = [] ∧ ty_bytes v = [];
    ty_erased_filled v : ty_erased = true → ty_fixed = true → ty_wf v → ty_filled v;
    ty_rep_timeless v q ws : Timeless (ty_rep v q ws);
  }.
  Global Existing Instance ty_rep_timeless.

  (** The bytes of a value the program holds are as many as the cells of
      its type. *)
  Lemma ty_bytes_size T v q ws :
    ty_rep T v q ws ⊢ ⌜length (ty_bytes T v) = ty_size T⌝.
  Proof.
    iIntros "H". iDestruct (ty_rep_wf with "H") as %Hv. iPureIntro.
    by apply ty_wf_bytes.
  Qed.

  (** The bytes of a value seen through its layout, uncut: a layout of a
      type has a size of its own, so they are as many as its size. *)
  Lemma ty_view_serialize T v :
    ty_wf T v → serialize (ty_layout T) (ty_view T v) 0 = ty_bytes T v.
  Proof.
    intros Hv. rewrite -(ty_view_bytes T v Hv) fit_exact //.
    rewrite serialize_len ?ty_layout_size //. apply ty_layout_sized.
  Qed.

  (** [Filled] of a value is [ty_filled], at every type. *)
  Lemma ty_view_filled_iff T v :
    ty_wf T v → FilledRep (ty_layout T) (ty_view T v) ↔ ty_filled T v.
  Proof.
    intros Hv. split; [by apply ty_filled_view|by apply ty_view_filled].
  Qed.

  (** [to_bytes(item)] of the library is [ty_bytes] of a value. *)
  Lemma ty_to_bytes T v :
    ty_wf T v → layout.to_bytes (ty_layout T) (ty_view T) v = ty_bytes T v.
  Proof.
    intros Hv. rewrite /layout.to_bytes /layout.size ty_layout_size. by apply ty_view_bytes.
  Qed.

  (** What [Valid(T, bytes)] of the library gives of the value it holds,
      where that value is well formed, a value of [T]: the value is filled, each byte it defines is the byte at its index in
      [bytes], [T] keeps no erased level and is fixed where it takes no
      cell, and the words that hold the bytes it defines are its words,
      where each word is a byte. *)
  Lemma valid_reads T bs (valid : layout.Valid (ty_layout T) (ty_view T) bs) :
    ty_wf T (valid_value valid) →
    ty_filled T (valid_value valid) ∧
    bytes_below (ty_bytes T (valid_value valid)) bs ∧
    ty_heights T = replicate (ty_size T) 0%nat ∧
    (ty_size T = O → ty_fixed T = true) ∧
    (∀ q ws, bytes_held (ty_bytes T (valid_value valid)) ws → Forall is_byte_val ws →
       ⊢ ty_rep T (valid_value valid) q ws).
  Proof.
    destruct valid as [v Hw Hl Hf Hb Hr]; simpl. intros Wv.
    have Fv := ty_filled_view T v Wv Hf.
    split_and!; [done| |by apply ty_whole_heights|by intros; apply ty_whole_fixed|].
    - have Hread := ty_view_reads T v bs 0 Wv Hr. rewrite drop_0 in Hread.
      apply Forall2_same_length_lookup. split.
      + rewrite ty_wf_bytes // Hl /layout.size ty_layout_size //.
      + intros i ob c Hob Hc b ->. specialize (Hread i b Hob). congruence.
    - intros q ws Hbs Hbyte. by apply ty_whole_rep.
  Qed.

  (** A type of class [*]: a value holds no token, so its relation is a
      fact that no part changes. *)
  Class Copy (T : type) := {
    #[global] copy_persistent v q ws :: Persistent (ty_rep T v q ws);
    copy_part v q q' ws : ty_rep T v q ws ⊢ ty_rep T v q' ws;
  }.

  (** [Splits(T)]: every token a value of the type holds has a part. An
      access to it is cut by part. *)
  Class Splits (T : type) :=
    #[global] splits v ws :: Fractional (λ q, ty_rep T v q ws).

  Global Instance copy_splits T : Copy T → Splits T.
  Proof.
    intros ? v ws p q. iSplit.
    - iIntros "#H". iSplit; by iApply (copy_part with "H").
    - iIntros "[#H _]". by iApply (copy_part with "H").
  Qed.

  (** A family of tokens whose parts join. *)
  Class Joins (P : Qp → vProp) := joins p q : P p -∗ P q -∗ P (p + q)%Qp.

  Global Instance fractional_joins P : Fractional P → Joins P.
  Proof. intros HP p q. rewrite HP. iIntros "$ $". Qed.

  (** A family that is the same at every part joins: of the two parts, one
      is dropped. A token with no part, and a fact, are read so. *)
  Global Instance const_joins P : Joins (λ _, P).
  Proof. intros p q. iIntros "H _". iExact "H". Qed.

  (** * A content and an access *)

  (** [Content(T)]: empty, or a value. *)
  Inductive content (T : type) :=
    | Uninit
    | Init (v : ty_car T).
  Global Arguments Uninit {_}.
  Global Arguments Init {_} _.

  (** What a content says of the words of its cell. An empty cell holds
      words nobody knows. *)
  Definition content_rep T (c : content T) q ws : vProp :=
    match c with
    | Uninit => ⌜length ws = ty_size T⌝
    | Init v => ty_rep T v q ws
    end.

  (** The marks of the cells of a content. *)
  Definition content_fill T (c : content T) : list nat :=
    match c with
    | Uninit => ty_empty T
    | Init v => ty_fill T v
    end.

  (** The erased part of a content. An empty content has none: every level
      is blank. *)
  Definition content_ghost T (c : content T) : list (list erasure) :=
    match c with
    | Uninit => (λ h, replicate h blank) <$> ty_heights T
    | Init v => ty_ghost T v
    end.

  (** A content as one erased value. *)
  Definition content_code T (c : content T) : erasure :=
    match c with
    | Uninit => GenNode 0 []
    | Init v => GenNode 1 [ty_code T v]
    end.

  (** The bytes of a content: those of its value, and none where it is
      empty. *)
  Definition content_bytes T (c : content T) : list (option byte) :=
    match c with
    | Uninit => replicate (ty_size T) None
    | Init v => ty_bytes T v
    end.

  (** A content of a value that is well formed. *)
  Definition content_wf T (c : content T) : Prop :=
    match c with
    | Uninit => True
    | Init v => ty_wf T v
    end.

  Lemma content_bytes_size T c q ws :
    content_rep T c q ws ⊢ ⌜length (content_bytes T c) = ty_size T⌝.
  Proof.
    destruct c; simpl; [|apply ty_bytes_size].
    iIntros "_". by rewrite length_replicate.
  Qed.

  (** * The address of a cell *)

  (** What the number of a [Ref(T)] says, with [n] the size of [T]: it is
      above zero, and a cell of [T] there ends below [2^64] ([lang.md]
      2.10). *)
  Definition fits_at (n : nat) (l : loc) : Prop :=
    (0 < addr l ∧ addr l + n < 2 ^ 64)%Z.

  (** [Aligned(T, at)]: the alignment of [T] divides the number. *)
  Definition aligned T l : Prop := (addr l `mod` Z.of_nat (ty_align T) = 0)%Z.

  (** The three facts of the address of a cell of [T], which [placed]
      gives: the alignment of [T] divides its number, the number is above
      zero, and the cell ends below [2^64]. *)
  Definition placed_at T l : Prop := aligned T l ∧ fits_at (ty_size T) l.

  Lemma aligned_divide T l : aligned T l ↔ (Z.of_nat (ty_align T) | addr l)%Z.
  Proof.
    pose proof (is_align_pos _ (ty_align_ok T)). rewrite /aligned.
    split; [apply Z.mod_divide; lia|apply Z.mod_divide; lia].
  Qed.

  (** The facts hold of a part of the cell: an address [k] cells after
      [l], aligned for its own type, whose cell ends inside the cell at
      [l]. *)
  Lemma placed_at_inner T U l k :
    placed_at U l → (ty_align T | ty_align U)%nat → (ty_align T | k)%nat →
    (k + ty_size T ≤ ty_size U)%nat → placed_at T (l >> k).
  Proof.
    rewrite /placed_at /fits_at !aligned_divide addr_shift.
    intros (Hal & H0 & Hend) HTU HTk Hk. split; [|lia].
    apply Z.divide_add_r; [|by apply Nat2Z.divide].
    etrans; [|exact Hal]. by apply Nat2Z.divide.
  Qed.

  (** The facts hold of the whole cell where they hold of its start, and
      where a part of it that reaches its end holds them. *)
  Lemma placed_at_outer T U l k :
    aligned U l → (0 < addr l)%Z → placed_at T (l >> k) →
    (ty_size U ≤ k + ty_size T)%nat → placed_at U l.
  Proof.
    rewrite /placed_at /fits_at addr_shift. intros ?? (_ & _ & Hend) ?.
    split; [done|lia].
  Qed.

  (** The part [q] of a run of cells at [l], whose words satisfy [A],
      whose marks are [bs] and whose erased part is [gs]. *)
  Definition owned l q (A : list val → vProp) (bs : list nat)
      (gs : list (list erasure)) : vProp :=
    (∃ ws, cells l q ws ∗ A ws) ∗ fills l q bs ∗ towers l q gs.

  (** [Access(at, content, part)]: the three facts of the address [l],
      and the part [q] of the cells of [T] at [l], with the words the
      content says, the part [q] of every token the content holds, the
      cells full where the content fills them, and the part [q] of the
      erased part of the content. Any part reads the erased part, and only
      the whole changes it. The facts come from the allocation of the
      cells, and a cell of no size has them too: an access to it is at an
      address where a cell of its type could be. *)
  Definition access T l (c : content T) q : vProp :=
    ⌜placed_at T l⌝ ∗
    owned l q (content_rep T c q) (content_fill T c) (content_ghost T c).

  (** [Alloc(at, part)], by the heap: the part [q] of the right to free
      the block that starts at [l]. *)
  Definition alloc T l q : vProp := block l (ty_size T) q.

  (** [Heap], the state of the allocator. The allocator of the machine
      keeps nothing, so the token only puts its calls in an order. *)
  Definition heap : vProp := True.

  Global Instance content_rep_timeless T c q ws :
    Timeless (content_rep T c q ws).
  Proof. destruct c; apply _. Qed.
  Global Instance access_timeless T l c q : Timeless (access T l c q).
  Proof. apply _. Qed.
  Global Instance alloc_timeless T l q : Timeless (alloc T l q).
  Proof. apply _. Qed.

  Lemma content_rep_size T c q ws :
    content_rep T c q ws ⊢ ⌜length ws = ty_size T⌝.
  Proof. destruct c; [done|apply ty_rep_size]. Qed.

  Lemma content_fill_size T c q ws :
    content_rep T c q ws ⊢ ⌜length (content_fill T c) = ty_size T⌝.
  Proof.
    destruct c; simpl; [|apply ty_fill_size].
    iIntros "_". by rewrite ty_empty_size.
  Qed.

  Lemma content_ghost_heights T c q ws :
    content_rep T c q ws ⊢ ⌜length <$> content_ghost T c = ty_heights T⌝.
  Proof.
    destruct c; simpl; [|apply ty_ghost_heights].
    iIntros "_". by rewrite blanks_heights.
  Qed.

  Lemma content_ghost_size T c q ws :
    content_rep T c q ws ⊢ ⌜length (content_ghost T c) = ty_size T⌝.
  Proof.
    rewrite content_ghost_heights. iIntros (Heq). iPureIntro.
    by rewrite -(ty_heights_size T) -Heq length_fmap.
  Qed.

  (** A content is known from the words of its cell, its tokens, its marks
      and its erased part. *)
  Lemma content_agree T (c1 c2 : content T) q1 q2 ws :
    content_rep T c1 q1 ws -∗ content_rep T c2 q2 ws -∗
    ⌜content_fill T c1 = content_fill T c2 →
     content_ghost T c1 = content_ghost T c2 →
     (ty_size T = O → content_code T c1 = content_code T c2) → c1 = c2⌝.
  Proof.
    destruct c1 as [|v1], c2 as [|v2]; simpl.
    - by iIntros "_ _ !%".
    - iIntros "_ H". iDestruct (ty_fill_mark with "H") as %Hm. iPureIntro.
      intros Hf _ Hc. destruct (decide (ty_size T = O)) as [Hs|Hs].
      { by specialize (Hc Hs). }
      exfalso. apply (Hm ltac:(lia) O). by rewrite fmap_plus_0.
    - iIntros "H _". iDestruct (ty_fill_mark with "H") as %Hm. iPureIntro.
      intros Hf _ Hc. destruct (decide (ty_size T = O)) as [Hs|Hs].
      { by specialize (Hc Hs). }
      exfalso. apply (Hm ltac:(lia) O). by rewrite fmap_plus_0.
    - iIntros "H1 H2". iDestruct (ty_agree with "H1 H2") as %Ha. iPureIntro.
      intros Hf Hg Hc. f_equal. apply Ha; [done..|].
      intros Hs. specialize (Hc Hs). by simplify_eq.
  Qed.

  Lemma content_join T (c : content T) p q ws :
    content_rep T c p ws -∗ content_rep T c q ws -∗ content_rep T c (p + q) ws.
  Proof. destruct c; simpl; [by iIntros "$ _"|apply ty_join]. Qed.

  (** Two runs of cells side by side. Every access to a record or to an
      array is cut and mended by this. *)
  Lemma owned_split l q (A B : list val → vProp) bs1 bs2 gs1 gs2 (n : nat) :
    (∀ ws, A ws ⊢ ⌜length ws = n⌝) →
    (∀ ws, A ws ⊢ ⌜length bs1 = n⌝) →
    (∀ ws, A ws ⊢ ⌜length gs1 = n⌝) →
    owned l q (λ ws, ∃ ws1 ws2, ⌜ws = ws1 ++ ws2⌝ ∗ A ws1 ∗ B ws2)%I
      (bs1 ++ bs2) (gs1 ++ gs2) ⊣⊢
    owned l q A bs1 gs1 ∗ owned (l >> n) q B bs2 gs2.
  Proof.
    intros HA HA' HA''. rewrite /owned fills_app towers_app. iSplit.
    - iIntros "[(%ws & Hl & %ws1 & %ws2 & -> & HA & HB) [[Hf1 Hf2] [Hg1 Hg2]]]".
      iDestruct (HA with "HA") as %<-. iDestruct (HA' with "HA") as %->.
      iDestruct (HA'' with "HA") as %->.
      rewrite cells_app. iDestruct "Hl" as "[H1 H2]". iFrame.
    - iIntros "[[(%ws1 & H1 & HA) [Hf1 Hg1]] [(%ws2 & H2 & HB) [Hf2 Hg2]]]".
      iDestruct (HA with "HA") as %<-. iDestruct (HA' with "HA") as %->.
      iDestruct (HA'' with "HA") as %->.
      iFrame "Hf1 Hf2 Hg1 Hg2". iExists (ws1 ++ ws2). rewrite cells_app.
      by iFrame.
  Qed.

  (** The cells of an access hold bytes, so what its content says is read
      of bytes only. *)
  Lemma owned_proper_bytes l q (A B : list val → vProp) bs gs :
    (∀ ws, Forall is_byte_val ws → A ws ⊣⊢ B ws) →
    owned l q A bs gs ⊣⊢ owned l q B bs gs.
  Proof.
    intros HAB. rewrite /owned.
    iSplit; iIntros "[(%ws & Hl & HA) $]";
      iDestruct (cells_bytes with "Hl") as %Hb; iExists ws; iFrame "Hl";
      iRevert "HA"; rewrite (HAB ws Hb); by iIntros "$".
  Qed.

  (** [join_part]: two accesses at one address with one content are one
      access, of the sum of their parts. It asks nothing of the type. *)
  Lemma join_part T l (c : content T) p q :
    access T l c p ∗ access T l c q ⊢ access T l c (p + q).
  Proof.
    iIntros "[[$ [(%ws1 & H1 & Hc1) [Hf1 Hg1]]] [_ [(%ws2 & H2 & Hc2) [Hf2 Hg2]]]]".
    iDestruct (content_rep_size with "Hc1") as %?.
    iDestruct (content_rep_size with "Hc2") as %?.
    iDestruct (cells_agree with "H1 H2") as %<-; [congruence|].
    iCombine "Hf1 Hf2" as "$". iCombine "Hg1 Hg2" as "$".
    iExists ws1. iCombine "H1 H2" as "$".
    iApply (content_join with "Hc1 Hc2").
  Qed.

  Global Instance access_joins T l (c : content T) : Joins (access T l c).
  Proof. intros p q. iIntros "H1 H2". iApply join_part. iFrame. Qed.

  (** * Words *)

  (** A type of one cell whose value is its word, which is a byte. A value
      fills its cell, and it has no erased part. The model knows no byte of
      it, and no type of the language is a word, so the checker gives it no
      layout. Its layout is one byte that holds nothing, [Array(Byte, 1)]
      with its cell empty: it has the size and the alignment of the word,
      defines no byte, and is not filled, as [ty_bytes] and [ty_filled]
      say. *)
  Local Obligation Tactic := idtac.

  Program Definition word (A : Type) (f : A → val) `{!Inj (=) (=) f} : type := {|
    ty_car := A;
    ty_size := 1;
    ty_rep a q ws := ⌜ws = [f a] ∧ is_byte_val (f a)⌝%I;
    ty_fill _ := [0%nat];
    ty_empty := [1%nat];
    ty_heights := [0%nat];
    ty_ghost _ := [[]];
    ty_code _ := blank;
    ty_align := 1;
    ty_bytes _ := [None];
    ty_filled _ := False;
    ty_fixed := true;
    ty_wf _ := True;
    ty_decode _ := None;
    ty_layout := Array (Scalar' Byte 1 1) 1;
    ty_view _ := [None];
    ty_erased := false;
  |}.
  Next Obligation. by iIntros (A f ? a q ws [-> _]). Qed.
  Next Obligation. by iIntros (A f ? a q ws [-> _]). Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by iIntros (A f ? a q ws [-> _]). Qed.
  Next Obligation.
    iIntros (A f ? a q ws [-> _]). iPureIntro. intros _ k [= ?]. lia.
  Qed.
  Next Obligation.
    iIntros (A f ? a1 a2 q1 q2 ws [-> _] [[= ?%(inj f)] _]). by iPureIntro.
  Qed.
  Next Obligation. by iIntros (A f ? a p q ws) "$ _". Qed.
  Next Obligation. intros. apply is_align_1. Qed.
  Next Obligation. intros. apply Nat.divide_1_l. Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by iIntros (A f ? a q ws) "_". Qed.
  Next Obligation. by intros ????[]. Qed.
  Next Obligation. iIntros (A f ? a q ws) "_ !%". by intros []. Qed.
  Next Obligation. by iIntros (A f ? a1 a2 q1 q2 ws1 ws2) "_ _ !%". Qed.
  Next Obligation. iIntros (A f ? a q ws) "_ !%". by intros []. Qed.
  Next Obligation.
    iIntros (A f ? a q ws [-> _]) "!%". constructor; [by intros ? [=]|constructor].
  Qed.
  Next Obligation. by intros A f ? a1 a2 _ _ []. Qed.
  Next Obligation. iIntros (A f ? a q ws [-> ?]) "!%". by apply Forall_singleton. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by intros A f ? a _ []. Qed.
  Next Obligation. by intros A f ? a _ []. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. intros. apply (bytes_read_none 1). Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. by iIntros (A f ? a q ws _ _ []). Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Solve All Obligations with (intros; apply _).

  Global Instance word_copy A f `{!Inj (=) (=) f} : Copy (word A f).
  Proof. split; [apply _|done]. Qed.

  (** * Runs of bytes *)

  Local Instance byte_val_inj : Inj (=) (=) (λ b, LitV (byte_lit b)).
  Proof. intros ?? [= ?%(inj byte_lit)]. done. Qed.

  (** The bytes that words are, where each is a byte. *)
  Definition val_to_byte (w : val) : option byte :=
    match w with
    | LitV (LitInt n) => Some (Num n)
    | LitV (LitPiece l k) => Some (Piece l k)
    | _ => None
    end.
  Definition vals_to_bytes (ws : list val) : option (list byte) :=
    mapM val_to_byte ws.

  Lemma vals_bytes bs : vals_to_bytes ((λ b, LitV (byte_lit b)) <$> bs) = Some bs.
  Proof.
    rewrite /vals_to_bytes. induction bs as [|[n|l k] bs IH]; [done| |];
      by rewrite /= IH.
  Qed.

  (** What the layout of a run of [k] bytes at the alignment [a] owes, with
      the view [view] of its values: its size and alignment are [k] and
      [a], every value is filled and bounded, its bytes are those of [f],
      its parts lie apart where it is whole, and bytes that read as it hold
      the bytes of [f]. *)
  Record run_layout {A} (P : A → Prop) (k a : nat) (f : A → list byte)
      (L : Layout) (view : A → Rep L) : Prop := {
    run_size : size_of L = k;
    run_align : align_of L = a;
    run_sized : sized L = true;
    run_filled x : P x → FilledRep L (view x);
    run_bounded x : P x → BoundedRep L (view x);
    run_bytes x : P x → fit k (serialize L (view x) 0) = Some <$> f x;
    run_apart x : P x → whole L = true → laid_apart L (view x) = true;
    run_reads x bs (at' : nat) :
      P x → Reads L (view x) bs at' → bytes_read (Some <$> f x) (drop at' bs);
  }.

  (** A type whose value is a run of [k] bytes in its cells, at the
      alignment [a]. [f x] are the bytes of [x], and [P] says which values
      the type has. Two values of the type have two runs of bytes. The cells
      of a value are full, and it has no erased part. A value holds no
      array, so it is filled. [L] is its layout and [view] the view of a
      value through it. A run has bits. *)
  Program Definition run (A : Type) (P : A → Prop) (k a : nat)
      (f : A → list byte) (Hf : ∀ x y, P x → P y → f x = f y → x = y)
      (Hk : ∀ x, length (f x) = k) (Ha : is_align a) (Hak : (a | k)%nat)
      (Hok : ∀ x, P x → Forall byte_ok (f x))
      (g : list byte → option A) (Hg : ∀ x, P x → g (f x) = Some x)
      (L : Layout) (view : A → Rep L) (HL : run_layout P k a f L view) :
      type := {|
    ty_car := A;
    ty_size := k;
    ty_rep x q ws := ⌜P x ∧ ws = (λ b, LitV (byte_lit b)) <$> f x⌝%I;
    ty_fill _ := replicate k 0%nat;
    ty_empty := replicate k 1%nat;
    ty_heights := replicate k 0%nat;
    ty_ghost _ := replicate k [];
    ty_code _ := blank;
    ty_align := a;
    ty_bytes x := Some <$> f x;
    ty_filled _ := True;
    ty_fixed := true;
    ty_wf := P;
    ty_decode ws := vals_to_bytes ws ≫= g;
    ty_layout := L;
    ty_view := view;
    ty_erased := false;
  |}.
  Next Obligation.
    iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x q ws [_ ->]).
    by rewrite length_fmap Hk.
  Qed.
  Next Obligation.
    iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x q ws) "_". by rewrite length_replicate.
  Qed.
  Next Obligation. intros. by rewrite length_replicate. Qed.
  Next Obligation. intros. by rewrite length_replicate. Qed.
  Next Obligation.
    iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x q ws) "_". by rewrite fmap_replicate.
  Qed.
  Next Obligation.
    iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x q ws) "_". iPureIntro. intros ? j.
    rewrite fmap_replicate. destruct k as [|k]; [lia|]. simpl.
    intros [= ?]. lia.
  Qed.
  Next Obligation.
    iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x1 x2 q1 q2 ws [H1 ->] [H2 Heq]).
    iPureIntro. intros _ _ _. apply Hf; [done..|].
    by apply (inj (fmap (λ b, LitV (byte_lit b)))).
  Qed.
  Next Obligation. by iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x p q ws) "$ _". Qed.
  Next Obligation. intros. done. Qed.
  Next Obligation. intros. done. Qed.
  Next Obligation.
    intros A P k a f Hf Hk Ha Hak Hok g Hg L view HL x _. by rewrite length_fmap Hk.
  Qed.
  Next Obligation. by iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x q ws [Hx _]). Qed.
  Next Obligation.
    intros A P k a f Hf Hk Ha Hak Hok g Hg L view HL x _. by rewrite byte_mark_some Hk.
  Qed.
  Next Obligation.
    iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x q ws [Hx ->]) "!%". intros _.
    by apply bytes_held_some, Hok.
  Qed.
  Next Obligation. by iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x1 x2 q1 q2 ws1 ws2) "_ _ !%". Qed.
  Next Obligation.
    iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x q ws [Hx ->]) "!%". intros _ _ _.
    rewrite /= vals_bytes. by apply Hg.
  Qed.
  Next Obligation.
    iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x q ws [Hx ->]) "!%".
    by apply bytes_held_some, Hok.
  Qed.
  Next Obligation.
    intros A P k a f Hf Hk Ha Hak Hok g Hg L view HL x y Hx Hy _ _ _ _ Hb.
    by apply Hf, bytes_below_some.
  Qed.
  Next Obligation.
    iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x q ws [Hx ->]) "!%".
    apply Forall_fmap. eapply Forall_impl; [by apply Hok|]. apply byte_ok_byte.
  Qed.
  Next Obligation. intros. destruct HL. eauto. Qed.
  Next Obligation. intros. destruct HL. eauto. Qed.
  Next Obligation. intros. destruct HL. eauto. Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. intros. destruct HL. eauto. Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. intros. destruct HL. eauto. Qed.
  Next Obligation. intros. destruct HL. eauto. Qed.
  Next Obligation. intros. destruct HL. eauto. Qed.
  Next Obligation. intros. destruct HL. eauto. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation.
    iIntros (A P k a f Hf Hk Ha Hak Hok g Hg L view HL x q ws _ Hx _ Hb _) "!%".
    split; [done|]. by apply bytes_held_some_inv.
  Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Solve All Obligations with (intros; apply _).

  Global Instance run_copy A P k a f Hf Hk Ha Hak Hok g Hg L view HL :
    Copy (run A P k a f Hf Hk Ha Hak Hok g Hg L view HL).
  Proof. split; [apply _|done]. Qed.

  (** The layout of a scalar of [k] bytes at the alignment [k], whose word
      is the run of bytes [f] ([lang.md] section 5). *)
  Lemma scalar_layout {A} (P : A → Prop) kind (k : nat) (f : A → list byte)
      (view : A → ScalarRep kind) :
    (∀ x, scalar_word kind (view x) = f x) → (∀ x, length (f x) = k) →
    (∀ x, P x → BoundedScalar kind (view x)) →
    run_layout P k k f (Scalar' kind k k) view.
  Proof.
    intros Hw Hk Hb. split; try done.
    - intros x _. cbn [serialize]. rewrite Hw contents_fmap.
      rewrite fit_exact; [|apply fit_len]. apply fit_exact.
      by rewrite length_fmap Hk.
    - intros x _ _. rewrite /laid_apart. cbn [apart_in size_of].
      apply both_true. split; [done|]. apply both_true.
      split; [by apply at_most_le|]. apply equal_eq. by rewrite Hw Hk.
    - intros x bs at' _. cbn [Reads]. rewrite Hw contents_fmap.
      apply bytes_read_take.
  Qed.

  (** ** Integers *)

  (** The values of an integer of [k] bytes, unsigned or signed. *)
  Definition in_width (signed : bool) (k : nat) (z : Z) : Prop :=
    if signed then (- 256 ^ k ≤ 2 * z < 256 ^ k)%Z else (0 ≤ z < 256 ^ k)%Z.

  (** The bytes of a number, lowest first: its [k] low bytes, which are
      those of its pattern of [8 * k] bits. *)
  Definition num_bytes (z : Z) (k : nat) : list byte :=
    (λ j, Num (byte_of z j)) <$> seq 0 k.

  Lemma num_bytes_length z k : length (num_bytes z k) = k.
  Proof. by rewrite /num_bytes length_fmap length_seq. Qed.

  Lemma num_bytes_lit z k : byte_lit <$> num_bytes z k = mem_int z k.
  Proof. by rewrite /num_bytes /mem_int -list_fmap_compose. Qed.

  Lemma num_bytes_mod z k :
    (λ b, match b with Num n => n | Piece _ _ => 0%Z end) <$> num_bytes z k =
    (λ j, byte_of z j) <$> seq 0 k.
  Proof. by rewrite /num_bytes -list_fmap_compose. Qed.

  Lemma num_bytes_inj signed k z1 z2 :
    in_width signed k z1 → in_width signed k z2 →
    num_bytes z1 k = num_bytes z2 k → z1 = z2.
  Proof.
    intros H1 H2 Heq.
    assert (z1 `mod` 256 ^ k = z2 `mod` 256 ^ k)%Z as Hm.
    { rewrite -!le_num_bytes -!num_bytes_mod. by rewrite Heq. }
    assert (0 < 256 ^ k)%Z by (apply Z.pow_pos_nonneg; lia).
    assert ((256 ^ k | z1 - z2)%Z) as [c Hc].
    { apply Z.mod_divide; [lia|]. by rewrite Zminus_mod Hm Z.sub_diag. }
    set (M := (256 ^ k)%Z) in *.
    assert (- M < z1 - z2 < M)%Z by (destruct signed; simpl in *; lia).
    assert (c = 0)%Z as ->; [|lia].
    destruct (Z.lt_trichotomy c 0) as [?|[?|?]]; [nia|done|nia].
  Qed.

  Lemma num_bytes_ok z k : Forall byte_ok (num_bytes z k).
  Proof.
    apply Forall_fmap, Forall_forall. intros ??. apply byte_of_range.
  Qed.

  (** The number that bytes are, where each is a number: their pattern,
      lowest byte first, read with a sign or not. *)
  Definition num_of (b : byte) : option Z :=
    match b with Num n => Some n | Piece _ _ => None end.

  Definition from_pattern (signed : bool) (k : nat) (m : Z) : Z :=
    if signed && bool_decide (256 ^ k ≤ 2 * m)%Z then (m - 256 ^ k)%Z else m.

  Definition num_decode (signed : bool) (k : nat) (bs : list byte) : option Z :=
    (λ ns, from_pattern signed k (le_num ns)) <$> mapM num_of bs.

  Lemma num_decode_bytes signed k z :
    in_width signed k z → num_decode signed k (num_bytes z k) = Some z.
  Proof.
    intros Hz. rewrite /num_decode.
    assert (mapM num_of (num_bytes z k) = Some ((λ j, byte_of z j) <$> seq 0 k))
      as ->.
    { rewrite /num_bytes. generalize (seq 0 k).
      intros js. induction js as [|j js IH]; [done|]. by rewrite /= IH. }
    rewrite /= le_num_bytes. f_equal. rewrite /from_pattern.
    assert (0 < 256 ^ k)%Z by (apply Z.pow_pos_nonneg; lia).
    destruct signed; simpl in *.
    - destruct (decide (0 ≤ z)%Z).
      + rewrite Z.mod_small; [|lia]. rewrite bool_decide_false; [done|lia].
      + replace (z `mod` 256 ^ k)%Z with (z + 256 ^ k)%Z.
        { rewrite bool_decide_true; lia. }
        apply (Z.mod_unique_pos _ _ (-1)); lia.
    - by rewrite Z.mod_small.
  Qed.

  (** An integer is a scalar of its width, seen as [integer_bytes] of its
      pattern, which are the bytes the machine stores. *)
  Lemma integer_layout (signed : bool) (k : nat) :
    run_layout (in_width signed k) k k (λ z, num_bytes z k)
      (Scalar' (Number signed) k k) (integer_bytes (8 * k)%nat).
  Proof.
    apply scalar_layout; [|intros z; apply num_bytes_length|done].
    intros z. apply integer_bytes_byte_of.
  Qed.

  (** [Integer(sign, width)]: [k] bytes, at the alignment [k]. *)

  Definition integer (signed : bool) (k : nat) (Hk : is_align k) : type :=
    run Z (in_width signed k) k k (λ z, num_bytes z k)
      (num_bytes_inj signed k) (λ z, num_bytes_length z k) Hk
      (Nat.divide_refl k) (λ z _, num_bytes_ok z k)
      (num_decode signed k) (num_decode_bytes signed k)
      (Scalar' (Number signed) k k) (integer_bytes (8 * k)%nat) (integer_layout signed k).

  Definition u8 : type := integer false 1 is_align_1.
  Definition u64 : type := integer false 8 is_align_8.
  Definition i64 : type := integer true 8 is_align_8.

  (** ** [Byte] *)

  Lemma byte_single_inj (x y : byte) :
    byte_ok x → byte_ok y → [x] = [y] → x = y.
  Proof. by intros _ _ [= ->]. Qed.

  Definition byte_decode (bs : list byte) : option byte :=
    match bs with [b] => Some b | _ => None end.

  (** [Byte]: one byte, at the alignment 1. *)
  Lemma byte_layout :
    run_layout byte_ok 1 1 (λ b, [b]) (Scalar' Byte 1 1) (λ b, [b]).
  Proof. by apply scalar_layout. Qed.

  Definition byte_ty : type :=
    run byte byte_ok 1 1 (λ b, [b]) byte_single_inj (λ _, eq_refl) is_align_1
      (Nat.divide_refl 1) (λ b Hb, proj2 (Forall_singleton _ b) Hb)
      byte_decode (λ _ _, eq_refl) (Scalar' Byte 1 1) (λ b, [b]) byte_layout.

  (** ** Addresses *)

  (** [pieces l] of [layout.v] are the eight pieces of an address, in
      order. *)
  Lemma pieces_lit l : byte_lit <$> pieces l = mem_loc l 8.
  Proof. done. Qed.

  Lemma pieces_length l : length (pieces l) = 8%nat.
  Proof. done. Qed.

  Lemma pieces_inj (P : loc → Prop) l1 l2 :
    P l1 → P l2 → pieces l1 = pieces l2 → l1 = l2.
  Proof. by intros _ _ [= ->]. Qed.

  Lemma pieces_ok l : Forall byte_ok (pieces l).
  Proof. rewrite /pieces. repeat (constructor; [simpl; lia|]). constructor. Qed.

  (** The address whose eight pieces bytes are. *)
  Definition pieces_decode (bs : list byte) : option loc :=
    match bs with
    | Piece l _ :: _ => if decide (bs = pieces l) then Some l else None
    | _ => None
    end.

  Lemma pieces_decode_pieces l : pieces_decode (pieces l) = Some l.
  Proof. by rewrite /pieces_decode /= decide_True. Qed.

  (** The bound of a [Ref(T)] is [Bounded] of its address: its number is
      not zero, and a cell of [T] there ends below [2^64]. *)
  Lemma fits_at_bounded T l :
    fits_at (ty_size T) l → BoundedScalar Address (address_rep (ty_layout T) l).
  Proof.
    rewrite /fits_at /address_rep /layout.size ty_layout_size /=. intros [H0 H64].
    split; [lia|]. apply Nat2Z.inj_lt. rewrite Nat2Z.inj_add pow2_Z Z2Nat.id; lia.
  Qed.

  (** An address is a scalar of one word, seen as [address_rep]: its
      number, the size of [T], and its pieces. *)
  Lemma ref_layout T :
    run_layout (fits_at (ty_size T)) 8 8 pieces (Scalar' Address 8 8)
      (address_rep (ty_layout T)).
  Proof. apply scalar_layout; [done|done|apply fits_at_bounded]. Qed.

  (** [Ref(T)]: the eight pieces of an address, at the alignment 8. Its
      number has the bound of [T]. *)
  Definition ref (T : type) : type :=
    run loc (fits_at (ty_size T)) 8 8 pieces (pieces_inj _) pieces_length
      is_align_8 (Nat.divide_refl 8) (λ l _, pieces_ok l)
      pieces_decode (λ l _, pieces_decode_pieces l)
      (Scalar' Address 8 8) (address_rep (ty_layout T)) (ref_layout T).

  (** The one-word shape, [Option(Ref(T))]: the pieces of the address, or
      eight zeros for [.None]. *)
  Definition opt_ok (n : nat) (o : option loc) : Prop :=
    match o with None => True | Some l => fits_at n l end.

  Definition opt_bytes (o : option loc) : list byte :=
    match o with None => replicate 8 (Num 0) | Some l => pieces l end.

  Lemma opt_bytes_inj n o1 o2 :
    opt_ok n o1 → opt_ok n o2 → opt_bytes o1 = opt_bytes o2 → o1 = o2.
  Proof. destruct o1, o2; simpl; by intros _ _ [=]; subst. Qed.

  Lemma opt_bytes_length o : length (opt_bytes o) = 8%nat.
  Proof. by destruct o. Qed.

  Lemma opt_bytes_ok o : Forall byte_ok (opt_bytes o).
  Proof.
    destruct o as [l|]; [apply pieces_ok|].
    apply Forall_replicate. simpl. lia.
  Qed.

  Definition opt_decode (bs : list byte) : option (option loc) :=
    if decide (bs = replicate 8 (Num 0)) then Some None else Some <$> pieces_decode bs.

  Lemma opt_decode_bytes o : opt_decode (opt_bytes o) = Some o.
  Proof.
    rewrite /opt_decode. destruct o as [l|]; cbn [opt_bytes].
    - case_decide as Hd; [|by rewrite pieces_decode_pieces].
      revert Hd. rewrite /pieces. by intros [=].
    - by case_decide.
  Qed.

  (** The layout of [Option(Ref(T))] is the niche shape ([lang.md] 3.3,
      section 5): [.None] takes no byte, and [.Some] holds one address,
      which is never 0. So the record of [.Some], one field of one word at
      offset 0, is held in the word, and [.None] is the number 0 there,
      the one value taken just below the lowest valid one, 1. *)
  Definition option_ref_layout : Layout :=
    Niche (Choice (Record' End' 0 1) (Last (Record' (Field 0 (Scalar' Address 8 8) End') 8 8)))
      1 0 8 0 8 8.

  Definition option_ref_view (T : type) (o : option loc) : Rep option_ref_layout :=
    match o with
    | None => inl ()
    | Some l => inr (address_rep (ty_layout T) l, ())
    end.

  Lemma option_ref_run T :
    run_layout (opt_ok (ty_size T)) 8 8 opt_bytes option_ref_layout
      (option_ref_view T).
  Proof.
    split; try done.
    - intros [l|] _; simpl; tauto.
    - intros [l|] Hl; simpl; [|done]. split; [by apply fits_at_bounded|done].
    - by intros [l|] _.
    - by intros [l|] _ _.
    - intros [l|] bs at' _ Hr; rewrite /option_ref_layout in Hr;
        cbn [Reads option_ref_view fst snd choice equal is_held Pick OnSide] in Hr.
      + destruct Hr as [Hr _]. cbn [Reads fst scalar_word] in Hr.
        rewrite Nat.add_0_r contents_fmap in Hr.
        by apply bytes_read_take in Hr.
      + rewrite Nat.add_0_r in Hr. by apply bytes_read_take in Hr.
  Qed.

  Definition option_ref (T : type) : type :=
    run (option loc) (opt_ok (ty_size T)) 8 8 opt_bytes
      (opt_bytes_inj _) opt_bytes_length is_align_8 (Nat.divide_refl 8)
      (λ o _, opt_bytes_ok o) opt_decode (λ o _, opt_decode_bytes o)
      option_ref_layout (option_ref_view T) (option_ref_run T).

  (** ** [Unaligned(T)] *)

  (** [T] at the alignment 1: the same values, cells and bytes. *)
  Program Definition unaligned (T : type) : type := {|
    ty_car := ty_car T;
    ty_size := ty_size T;
    ty_rep := ty_rep T;
    ty_fill := ty_fill T;
    ty_empty := ty_empty T;
    ty_heights := ty_heights T;
    ty_ghost := ty_ghost T;
    ty_code := ty_code T;
    ty_align := 1;
    ty_bytes := ty_bytes T;
    ty_filled := ty_filled T;
    ty_fixed := ty_fixed T;
    ty_wf := ty_wf T;
    ty_decode := ty_decode T;
    ty_layout := Unaligned (ty_layout T);
    ty_view := ty_view T;
    ty_erased := ty_erased T;
  |}.
  Next Obligation. intros T. apply ty_rep_size. Qed.
  Next Obligation. intros T. apply ty_fill_size. Qed.
  Next Obligation. intros T. apply ty_empty_size. Qed.
  Next Obligation. intros T. apply ty_heights_size. Qed.
  Next Obligation. intros T. apply ty_ghost_heights. Qed.
  Next Obligation. intros T. apply ty_fill_mark. Qed.
  Next Obligation. intros T. apply ty_agree. Qed.
  Next Obligation. intros T. apply ty_join. Qed.
  Next Obligation. intros. apply is_align_1. Qed.
  Next Obligation. intros. apply Nat.divide_1_l. Qed.
  Next Obligation. intros T. apply ty_wf_bytes. Qed.
  Next Obligation. intros T. apply ty_rep_wf. Qed.
  Next Obligation. intros T. apply ty_filled_fill. Qed.
  Next Obligation. intros T. apply ty_filled_rep. Qed.
  Next Obligation. intros T. apply ty_fixed_code. Qed.
  Next Obligation. intros T. apply ty_decode_rep. Qed.
  Next Obligation. intros T. apply ty_rep_bytes. Qed.
  Next Obligation. intros T. apply ty_bytes_known. Qed.
  Next Obligation. intros T. apply ty_rep_byte. Qed.
  Next Obligation. intros T. apply ty_layout_size. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. intros T H. split; [by apply ty_erased_none|done]. Qed.
  Next Obligation. intros T. apply ty_view_filled. Qed.
  Next Obligation. intros T. apply ty_filled_view. Qed.
  Next Obligation. intros T. apply ty_view_bounded. Qed.
  Next Obligation.
    intros T v Hv. cbn [serialize]. rewrite ty_layout_size fit_fit; [|done].
    by apply ty_view_bytes.
  Qed.
  Next Obligation.
    intros T v Hv Hw. rewrite /laid_apart. cbn [apart_in size_of].
    apply both_true. split; [done|]. apply both_true.
    split; [by apply at_most_le|]. by apply ty_view_apart.
  Qed.
  Next Obligation. intros T. apply ty_view_reads. Qed.
  Next Obligation. intros T. apply ty_whole_heights. Qed.
  Next Obligation. intros T. apply ty_whole_fixed. Qed.
  Next Obligation. intros T. apply ty_whole_rep. Qed.
  Next Obligation. intros T. apply ty_erased_bare. Qed.
  Next Obligation. intros T. apply ty_erased_filled. Qed.
  Solve All Obligations with (intros; apply _).

  Global Instance unaligned_copy T : Copy T → Copy (unaligned T).
  Proof. intros [??]. split; [apply _|done]. Qed.

  (** The layout of a type that has no bits, held at [0] or tracked: the
      checker gives it a record of size 0 at the alignment 1 whose chain is
      one [Erased] link ([lang.md] 2.10, 3.5, section 5). So it is not
      [whole]: no bytes are a value of it. *)
  Definition no_bits : Layout := Record' (Erased End') 0 1.

  (** An erased field: a value the content names and no cell holds. [f]
      says which erased value it is. *)
  Program Definition erased (A : Type) (f : A → erasure) `{!Inj (=) (=) f} :
      type := {|
    ty_car := A;
    ty_size := 0;
    ty_rep a q ws := ⌜ws = []⌝%I;
    ty_fill _ := [];
    ty_empty := [];
    ty_heights := [];
    ty_ghost _ := [];
    ty_code := f;
    ty_align := 1;
    ty_bytes _ := [];
    ty_filled _ := True;
    ty_fixed := false;
    ty_wf _ := True;
    ty_decode _ := None;
    ty_layout := no_bits;
    ty_view _ := ();
    ty_erased := true;
  |}.
  Next Obligation. by iIntros (A f ? a q ws ->). Qed.
  Next Obligation. by iIntros (A f ? a q ws ->). Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by iIntros (A f ? a q ws ->). Qed.
  Next Obligation. iIntros (A f ? a q ws ->). iPureIntro. simpl. lia. Qed.
  Next Obligation.
    iIntros (A f ? a1 a2 q1 q2 ws -> _). iPureIntro. intros _ _ Hc.
    by apply (inj f), Hc.
  Qed.
  Next Obligation. by iIntros (A f ? a p q ws) "$ _". Qed.
  Next Obligation. intros. apply is_align_1. Qed.
  Next Obligation. intros. apply Nat.divide_1_l. Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by iIntros (A f ? a q ws) "_". Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. iIntros (A f ? a q ws ->) "!%". intros _. by constructor. Qed.
  Next Obligation. by iIntros (A f ? a1 a2 q1 q2 ws1 ws2) "_ _ !%". Qed.
  Next Obligation.
    iIntros (A f ? a q ws) "_ !%". intros _ _ Hfx. by specialize (Hfx eq_refl).
  Qed.
  Next Obligation. iIntros (A f ? a q ws ->) "!%". by constructor. Qed.
  Next Obligation. intros A f ? a1 a2 _ _ _ _ _ Hfx. by specialize (Hfx eq_refl). Qed.
  Next Obligation. iIntros (A f ? a q ws ->) "!%". by constructor. Qed.
  Solve Obligations with (intros; first [done|apply bytes_read_nil|congruence]).
  Solve All Obligations with (intros; apply _).

  Global Instance erased_copy A f `{!Inj (=) (=) f} : Copy (erased A f).
  Proof. split; [apply _|done]. Qed.

  Local Instance gen_leaf_inj : Inj (=) (=) (@GenLeaf mem_atom).
  Proof. by intros ?? [= ?]. Qed.

  (** An erased atom. *)
  Definition erased_atom : type := erased mem_atom GenLeaf.

  (** * Tokens *)

  (** A token with a part, as a type: no cell, and the part of the cell
      scales the part of the token. [Stake] and [Device] are read this
      way, as [Access] and [Alloc] are below. *)
  Program Definition token (P : Qp → vProp) `{!∀ q, Timeless (P q)}
      `{!Joins P} (p : Qp) : type := {|
    ty_car := unit;
    ty_size := 0;
    ty_rep _ q ws := (⌜ws = []⌝ ∗ P (q * p)%Qp)%I;
    ty_fill _ := [];
    ty_empty := [];
    ty_heights := [];
    ty_ghost _ := [];
    ty_code _ := blank;
    ty_align := 1;
    ty_bytes _ := [];
    ty_filled _ := True;
    ty_fixed := true;
    ty_wf _ := True;
    ty_decode _ := Some ();
    ty_layout := no_bits;
    ty_view _ := ();
    ty_erased := true;
  |}.
  Next Obligation. by iIntros (P ?? p [] q ws) "[-> _]". Qed.
  Next Obligation. by iIntros (P ?? p [] q ws) "_". Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by iIntros (P ?? p [] q ws) "_". Qed.
  Next Obligation. iIntros (P ?? p [] q ws) "_". iPureIntro. simpl. lia. Qed.
  Next Obligation. iIntros (P ?? p [] [] q1 q2 ws) "_ _". by iPureIntro. Qed.
  Next Obligation.
    iIntros (P ? HP p [] q1 q2 ws) "[$ H1] [_ H2]".
    rewrite Qp.mul_add_distr_r. iApply (HP with "H1 H2").
  Qed.
  Next Obligation. intros. apply is_align_1. Qed.
  Next Obligation. intros. apply Nat.divide_1_l. Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by iIntros (P ?? p [] q ws) "_". Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. iIntros (P ?? p [] q ws) "[-> _] !%". intros _. by constructor. Qed.
  Next Obligation. by iIntros (P ?? p [] [] q1 q2 ws1 ws2) "_ _ !%". Qed.
  Next Obligation. by iIntros (P ?? p [] q ws) "_ !%". Qed.
  Next Obligation. iIntros (P ?? p [] q ws) "[-> _] !%". by constructor. Qed.
  Next Obligation. by intros P ?? p [] []. Qed.
  Next Obligation. iIntros (P ?? p [] q ws) "[-> _] !%". by constructor. Qed.
  Solve Obligations with (intros; first [done|apply bytes_read_nil|congruence]).
  Solve All Obligations with (intros; apply _).

  Global Instance token_splits P `{!∀ q, Timeless (P q)} `{!Joins P} p :
    Fractional P → Splits (token P p).
  Proof.
    intros HP [] ws q1 q2. rewrite /= Qp.mul_add_distr_r HP. iSplit.
    - iIntros "[#$ [$ $]]".
    - iIntros "[[$ $] [_ $]]".
  Qed.

  (** A token with no part, as a type. It is in a content only when the
      access is whole. *)
  Program Definition whole_token (P : vProp) `{!Timeless P} : type := {|
    ty_car := unit;
    ty_size := 0;
    ty_rep _ q ws := (⌜ws = []⌝ ∗ ⌜(1 ≤ q)%Qp⌝ ∗ P)%I;
    ty_fill _ := [];
    ty_empty := [];
    ty_heights := [];
    ty_ghost _ := [];
    ty_code _ := blank;
    ty_align := 1;
    ty_bytes _ := [];
    ty_filled _ := True;
    ty_fixed := true;
    ty_wf _ := True;
    ty_decode _ := Some ();
    ty_layout := no_bits;
    ty_view _ := ();
    ty_erased := true;
  |}.
  Next Obligation. by iIntros (P ? [] q ws) "[-> _]". Qed.
  Next Obligation. by iIntros (P ? [] q ws) "_". Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by iIntros (P ? [] q ws) "_". Qed.
  Next Obligation. iIntros (P ? [] q ws) "_". iPureIntro. simpl. lia. Qed.
  Next Obligation. iIntros (P ? [] [] q1 q2 ws) "_ _". by iPureIntro. Qed.
  Next Obligation.
    iIntros (P ? [] p q ws) "($ & %Hp & $) _". iPureIntro.
    etrans; [exact Hp|]. apply Qp.le_add_l.
  Qed.
  Next Obligation. intros. apply is_align_1. Qed.
  Next Obligation. intros. apply Nat.divide_1_l. Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. by iIntros (P ? [] q ws) "_". Qed.
  Next Obligation. by intros. Qed.
  Next Obligation. iIntros (P ? [] q ws) "[-> _] !%". intros _. by constructor. Qed.
  Next Obligation. by iIntros (P ? [] [] q1 q2 ws1 ws2) "_ _ !%". Qed.
  Next Obligation. by iIntros (P ? [] q ws) "_ !%". Qed.
  Next Obligation. iIntros (P ? [] q ws) "[-> _] !%". by constructor. Qed.
  Next Obligation. by intros P ? [] []. Qed.
  Next Obligation. iIntros (P ? [] q ws) "[-> _] !%". by constructor. Qed.
  Solve Obligations with (intros; first [done|apply bytes_read_nil|congruence]).
  Solve All Obligations with (intros; apply _).

  (** * A record *)

  (** The values of a record: one for each field, in the order the fields
      are declared. *)
  Fixpoint fields (Ts : list type) : Type :=
    match Ts with
    | [] => unit
    | T :: Ts => (ty_car T * fields Ts)%type
    end.

  (** The layout of a record is a C struct of its fields ([lang.md] section
      5): each field at the next offset its alignment divides, then padding
      up to the alignment of the record. [A] is that alignment, and [o] the
      offset a field starts from. *)
  Definition layout (Ts : list type) : list (nat * nat) :=
    (λ T, (ty_size T, ty_align T)) <$> Ts.

  Definition record_align (Ts : list type) : nat := struct_align (layout Ts).

  (** The offsets of the fields of a record. *)
  Definition record_offsets (Ts : list type) : list nat :=
    struct_offsets 0 (layout Ts).

  (** The offset after the field [T], which starts from [o]. *)
  Definition next (o : nat) (T : type) : nat :=
    (round_up o (ty_align T) + ty_size T)%nat.

  Fixpoint fields_size (A o : nat) (Ts : list type) : nat :=
    match Ts with
    | [] => pad o A
    | T :: Ts => (pad o (ty_align T) + ty_size T + fields_size A (next o T) Ts)%nat
    end.

  (** The words of a record are the words of its fields, each after the
      padding before it, and the padding at the end. The padding holds any
      words. *)
  Fixpoint fields_rep (A o : nat) (Ts : list type) :
      fields Ts → Qp → list val → vProp :=
    match Ts with
    | [] => λ _ _ ws, ⌜length ws = pad o A⌝%I
    | T :: Ts => λ vs q ws,
      (∃ wp ws1 ws2, ⌜ws = wp ++ ws1 ++ ws2 ∧ length wp = pad o (ty_align T)⌝ ∗
        ty_rep T vs.1 q ws1 ∗ fields_rep A (next o T) Ts vs.2 q ws2)%I
    end.

  (** A record fills the cells its fields fill. Its padding is empty: a
      value defines no byte there. *)
  Fixpoint fields_fill (A o : nat) (Ts : list type) : fields Ts → list nat :=
    match Ts with
    | [] => λ _, replicate (pad o A) 1%nat
    | T :: Ts => λ vs, replicate (pad o (ty_align T)) 1%nat ++ ty_fill T vs.1 ++
        fields_fill A (next o T) Ts vs.2
    end.

  (** An empty record is its fields, empty, and its padding, empty. *)
  Fixpoint fields_empty (A o : nat) (Ts : list type) : list nat :=
    match Ts with
    | [] => replicate (pad o A) 1%nat
    | T :: Ts => replicate (pad o (ty_align T)) 1%nat ++ ty_empty T ++
        fields_empty A (next o T) Ts
    end.

  Fixpoint fields_heights (A o : nat) (Ts : list type) : list nat :=
    match Ts with
    | [] => replicate (pad o A) 0%nat
    | T :: Ts => replicate (pad o (ty_align T)) 0%nat ++ ty_heights T ++
        fields_heights A (next o T) Ts
    end.

  (** The erased parts of the fields, on the cells of each. A cell of
      padding has none. *)
  Fixpoint fields_ghost (A o : nat) (Ts : list type) :
      fields Ts → list (list erasure) :=
    match Ts with
    | [] => λ _, replicate (pad o A) []
    | T :: Ts => λ vs, replicate (pad o (ty_align T)) [] ++ ty_ghost T vs.1 ++
        fields_ghost A (next o T) Ts vs.2
    end.

  (** The bytes of a record are the bytes of its fields, and none for its
      padding. *)
  Fixpoint fields_bytes (A o : nat) (Ts : list type) :
      fields Ts → list (option byte) :=
    match Ts with
    | [] => λ _, replicate (pad o A) None
    | T :: Ts => λ vs, replicate (pad o (ty_align T)) None ++ ty_bytes T vs.1 ++
        fields_bytes A (next o T) Ts vs.2
    end.

  (** The fields as erased values. An erased field is there whole. *)
  Fixpoint fields_codes (Ts : list type) : fields Ts → list erasure :=
    match Ts with
    | [] => λ _, []
    | T :: Ts => λ vs, ty_code T vs.1 :: fields_codes Ts vs.2
    end.

  (** What a record keeps above its fields: on each of its cells, one
      level more, which holds the fields as erased values. *)
  Definition fields_top (Ts : list type) (vs : fields Ts) : erasure :=
    GenNode 1 (fields_codes Ts vs).

  (** The size of a record is where its last field ends, rounded up to its
      alignment: the size of section 5. *)
  Lemma fields_size_end A o Ts :
    (o + fields_size A o Ts)%nat = round_up (struct_end o (layout Ts)) A.
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; simpl; [done|].
    rewrite -IH /next /round_up. lia.
  Qed.

  Lemma record_align_ok Ts : is_align (record_align Ts).
  Proof.
    apply struct_align_is_align. apply Forall_fmap, Forall_forall.
    intros T _. apply ty_align_ok.
  Qed.

  Lemma record_size_divide Ts :
    (record_align Ts | fields_size (record_align Ts) 0 Ts)%nat.
  Proof.
    pose proof (fields_size_end (record_align Ts) 0 Ts) as H. simpl in H.
    rewrite H. apply round_up_spec, is_align_pos, record_align_ok.
  Qed.

  Lemma fields_rep_size A o Ts vs q ws :
    fields_rep A o Ts vs q ws ⊢ ⌜length ws = fields_size A o Ts⌝.
  Proof.
    revert o vs ws. induction Ts as [|T Ts IH]; intros o vs ws; simpl.
    - by iIntros (?).
    - iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
      iDestruct (ty_rep_size with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite !length_app. lia.
  Qed.

  Global Instance fields_rep_timeless A o Ts vs q ws :
    Timeless (fields_rep A o Ts vs q ws).
  Proof. revert o vs ws. induction Ts; intros; apply _. Qed.

  Lemma fields_fill_size A o Ts vs q ws :
    fields_rep A o Ts vs q ws ⊢ ⌜length (fields_fill A o Ts vs) = fields_size A o Ts⌝.
  Proof.
    revert o vs ws. induction Ts as [|T Ts IH]; intros o vs ws; simpl.
    - iIntros (?). by rewrite length_replicate.
    - iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
      iDestruct (ty_fill_size with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite !length_app length_replicate. lia.
  Qed.

  Lemma fields_bytes_size A o Ts vs q ws :
    fields_rep A o Ts vs q ws ⊢ ⌜length (fields_bytes A o Ts vs) = fields_size A o Ts⌝.
  Proof.
    revert o vs ws. induction Ts as [|T Ts IH]; intros o vs ws; simpl.
    - iIntros (?). by rewrite length_replicate.
    - iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
      iDestruct (ty_bytes_size with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite !length_app length_replicate. lia.
  Qed.

  Lemma fields_empty_size A o Ts : length (fields_empty A o Ts) = fields_size A o Ts.
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; simpl.
    - by rewrite length_replicate.
    - rewrite !length_app length_replicate ty_empty_size IH. lia.
  Qed.

  Lemma fields_heights_size A o Ts :
    length (fields_heights A o Ts) = fields_size A o Ts.
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; simpl.
    - by rewrite length_replicate.
    - rewrite !length_app length_replicate ty_heights_size IH. lia.
  Qed.

  Lemma fields_ghost_heights A o Ts vs q ws :
    fields_rep A o Ts vs q ws ⊢
    ⌜length <$> fields_ghost A o Ts vs = fields_heights A o Ts⌝.
  Proof.
    revert o vs ws. induction Ts as [|T Ts IH]; intros o vs ws; simpl.
    - iIntros (?). by rewrite fmap_replicate.
    - iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
      iDestruct (ty_ghost_heights with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite !fmap_app fmap_replicate /=. congruence.
  Qed.

  Lemma fields_ghost_size A o Ts vs q ws :
    fields_rep A o Ts vs q ws ⊢
    ⌜length (fields_ghost A o Ts vs) = fields_size A o Ts⌝.
  Proof.
    rewrite fields_ghost_heights. iIntros (Heq). iPureIntro.
    by rewrite -(fields_heights_size A o Ts) -Heq length_fmap.
  Qed.

  (** A cell of padding is empty in a value and in an empty record. So a
      record is told from an empty one by a field that takes a cell, and
      from an empty array around it by any cell. *)
  Lemma pad_plus_ne (p k : nat) :
    (0 < p)%nat → (0 < k)%nat → replicate p 1%nat ≠ plus k <$> replicate p 1%nat.
  Proof. destruct p as [|p]; [lia|]. simpl. intros _ ? [= ?]. lia. Qed.

  Lemma pad_0 a : pad 0 a = 0%nat.
  Proof. rewrite /pad Nat.Div0.mod_0_l Nat.sub_0_r. apply Nat.Div0.mod_same. Qed.

  (** A record of fields of no cell takes no cell. *)
  Lemma fields_size_none A Ts :
    Forall (λ T, ty_size T = 0%nat) Ts → fields_size A 0 Ts = 0%nat.
  Proof.
    induction 1 as [|T Ts HT _ IH]; simpl; [apply pad_0|].
    rewrite /next /round_up !pad_0 HT. simpl. exact IH.
  Qed.

  Lemma fields_fill_mark A o Ts vs q ws :
    fields_rep A o Ts vs q ws ⊢
    ⌜∀ k : nat,
       ((0 < k)%nat ∧ (0 < fields_size A o Ts)%nat ∨
        Exists (λ T, 0 < ty_size T)%nat Ts) →
       fields_fill A o Ts vs ≠ plus k <$> fields_empty A o Ts⌝.
  Proof.
    revert o vs ws. induction Ts as [|T Ts IH]; intros o vs ws; simpl.
    { iIntros (?). iPureIntro. intros k [[Hk Hs]|HE].
      - by apply pad_plus_ne.
      - by apply Exists_nil in HE. }
    iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
    iDestruct (ty_fill_size with "H1") as %Hf.
    iDestruct (ty_fill_mark with "H1") as %Hm.
    iDestruct (IH with "H2") as %Hms. iPureIntro.
    intros k Hk. rewrite !fmap_app.
    intros [Hpad Heq]%app_inj_1; last first.
    { by rewrite length_fmap !length_replicate. }
    apply app_inj_1 in Heq as [HT Hrest]; last first.
    { by rewrite Hf length_fmap ty_empty_size. }
    destruct (decide (0 < ty_size T)%nat) as [Hpos|Hpos].
    { by apply (Hm Hpos k). }
    apply (Hms k); [|done].
    destruct Hk as [[Hk Hs]|HE].
    - destruct (decide (0 < pad o (ty_align T))%nat) as [Hp0|Hp0].
      { by apply (pad_plus_ne _ k) in Hpad. }
      left. split; [done|lia].
    - apply Exists_cons in HE as [?|?]; [lia|by right].
  Qed.

  (** A record that takes a cell has a field that takes one. *)
  Lemma fields_size_some A Ts :
    (0 < fields_size A 0 Ts)%nat → Exists (λ T, 0 < ty_size T)%nat Ts.
  Proof.
    intros Hs. destruct (decide (Exists (λ T, 0 < ty_size T)%nat Ts)) as [|HE];
      [done|].
    exfalso. apply not_Exists_Forall in HE; [|apply _].
    rewrite fields_size_none in Hs; [lia|].
    eapply Forall_impl; [done|]. simpl. lia.
  Qed.

  Lemma fields_agree A o Ts vs1 vs2 q1 q2 ws :
    fields_rep A o Ts vs1 q1 ws -∗ fields_rep A o Ts vs2 q2 ws -∗
    ⌜fields_fill A o Ts vs1 = fields_fill A o Ts vs2 →
     fields_ghost A o Ts vs1 = fields_ghost A o Ts vs2 →
     fields_codes Ts vs1 = fields_codes Ts vs2 → vs1 = vs2⌝.
  Proof.
    revert o vs1 vs2 ws. induction Ts as [|T Ts IH]; intros o vs1 vs2 ws; simpl.
    { destruct vs1, vs2. by iIntros "_ _ !%". }
    destruct vs1 as [v1 vs1], vs2 as [v2 vs2]; simpl.
    iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
    iIntros "(%wp' & %ws1' & %ws2' & [%Heq %Hp'] & H1' & H2')".
    iDestruct (ty_rep_size with "H1") as %?.
    iDestruct (ty_rep_size with "H1'") as %?.
    apply app_inj_1 in Heq as [<- Heq]; [|congruence].
    apply app_inj_1 in Heq as [<- <-]; [|congruence].
    iDestruct (ty_fill_size with "H1") as %?.
    iDestruct (ty_fill_size with "H1'") as %?.
    iDestruct (ty_ghost_heights with "H1") as %Hg1.
    iDestruct (ty_ghost_heights with "H1'") as %Hg2.
    iDestruct (ty_agree with "H1 H1'") as %Ha.
    iDestruct (IH with "H2 H2'") as %Has. iPureIntro.
    intros [_ Hf]%app_inj_1 [_ Hg]%app_inj_1 [= Hc Hcs]; [|done..].
    apply app_inj_1 in Hf as [Hf Hfs]; [|congruence].
    apply app_inj_1 in Hg as [Hg Hgs]; last first.
    { rewrite -(length_fmap length (ty_ghost T v1)) Hg1 -Hg2.
      by rewrite length_fmap. }
    f_equal; [by apply Ha|by apply Has].
  Qed.

  Lemma fields_join A o Ts vs p q ws :
    fields_rep A o Ts vs p ws -∗ fields_rep A o Ts vs q ws -∗
    fields_rep A o Ts vs (p + q) ws.
  Proof.
    revert o vs ws. induction Ts as [|T Ts IH]; intros o vs ws; simpl.
    { by iIntros "$ _". }
    iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
    iIntros "(%wp' & %ws1' & %ws2' & [%Heq %Hp'] & H1' & H2')".
    iDestruct (ty_rep_size with "H1") as %?.
    iDestruct (ty_rep_size with "H1'") as %?.
    apply app_inj_1 in Heq as [<- Heq]; [|congruence].
    apply app_inj_1 in Heq as [<- <-]; [|congruence].
    iExists _, _, _. iSplit; [iPureIntro; by split|].
    iSplitL "H1 H1'"; [iApply (ty_join with "H1 H1'")|iApply (IH with "H2 H2'")].
  Qed.

  (** Where every field of no cell is fixed, a value is known from its
      fields' words, marks and erased parts: no code of the fields is
      needed. *)
  Lemma fields_agree_fixed A o Ts vs1 vs2 q1 q2 ws :
    forallb ty_fixed Ts = true →
    fields_rep A o Ts vs1 q1 ws -∗ fields_rep A o Ts vs2 q2 ws -∗
    ⌜fields_fill A o Ts vs1 = fields_fill A o Ts vs2 →
     fields_ghost A o Ts vs1 = fields_ghost A o Ts vs2 → vs1 = vs2⌝.
  Proof.
    revert o vs1 vs2 ws. induction Ts as [|T Ts IH]; intros o vs1 vs2 ws; simpl.
    { destruct vs1, vs2. by iIntros "_ _ _ !%". }
    intros [HT HTs]%andb_true_iff.
    destruct vs1 as [v1 vs1], vs2 as [v2 vs2]; simpl.
    iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
    iIntros "(%wp' & %ws1' & %ws2' & [%Heq %Hp'] & H1' & H2')".
    iDestruct (ty_rep_size with "H1") as %?.
    iDestruct (ty_rep_size with "H1'") as %?.
    apply app_inj_1 in Heq as [<- Heq]; [|congruence].
    apply app_inj_1 in Heq as [<- <-]; [|congruence].
    iDestruct (ty_fill_size with "H1") as %?.
    iDestruct (ty_fill_size with "H1'") as %?.
    iDestruct (ty_ghost_heights with "H1") as %Hg1.
    iDestruct (ty_ghost_heights with "H1'") as %Hg2.
    iDestruct (ty_fixed_code with "H1 H1'") as %Hc.
    iDestruct (ty_agree with "H1 H1'") as %Ha.
    iDestruct (IH with "H2 H2'") as %Has; [done|]. iPureIntro.
    intros [_ Hf]%app_inj_1 [_ Hg]%app_inj_1; [|done..].
    apply app_inj_1 in Hf as [Hf Hfs]; [|congruence].
    apply app_inj_1 in Hg as [Hg Hgs]; last first.
    { rewrite -(length_fmap length (ty_ghost T v1)) Hg1 -Hg2.
      by rewrite length_fmap. }
    f_equal; [apply Ha; [done..|by apply Hc]|by apply Has].
  Qed.

  (** [Filled] of a record: every field with bits is filled. A field of no
      bits is [Erased] in the layout, and [Filled] of the library does not
      look at it ([lang.md] 3.1). *)
  Fixpoint fields_filled (Ts : list type) : fields Ts → Prop :=
    match Ts with
    | [] => λ _, True
    | T :: Ts => λ vs, (ty_erased T = false → ty_filled T vs.1) ∧ fields_filled Ts vs.2
    end.

  (** A field of no bits marks no cell and defines no byte, filled or not. *)
  Lemma field_filled_fill T v :
    (ty_erased T = false → ty_filled T v) → ty_fill T v = byte_mark <$> ty_bytes T v.
  Proof.
    intros Fv. destruct (ty_erased T) eqn:He; [|by apply ty_filled_fill, Fv].
    by destruct (ty_erased_bare T v He) as [-> ->].
  Qed.

  (** A field of no bits whose type is fixed is filled. *)
  Lemma field_filled T v :
    ty_fixed T = true → ty_wf T v → (ty_erased T = false → ty_filled T v) → ty_filled T v.
  Proof.
    intros Hfx Wv Fv. destruct (ty_erased T) eqn:He; [|by apply Fv].
    by apply ty_erased_filled.
  Qed.

  (** A value of a record is well formed where each field is. *)
  Fixpoint fields_wf (Ts : list type) : fields Ts → Prop :=
    match Ts with
    | [] => λ _, True
    | T :: Ts => λ vs, ty_wf T vs.1 ∧ fields_wf Ts vs.2
    end.

  Lemma fields_wf_bytes A o Ts vs :
    fields_wf Ts vs → length (fields_bytes A o Ts vs) = fields_size A o Ts.
  Proof.
    revert o vs. induction Ts as [|T Ts IH]; intros o vs; simpl.
    - intros _. by rewrite length_replicate.
    - intros [H1 H2]. rewrite !length_app length_replicate (ty_wf_bytes T _ H1).
      rewrite (IH _ _ H2). lia.
  Qed.

  Lemma fields_rep_wf A o Ts vs q ws : fields_rep A o Ts vs q ws ⊢ ⌜fields_wf Ts vs⌝.
  Proof.
    revert o vs ws. induction Ts as [|T Ts IH]; intros o vs ws; simpl.
    - by iIntros "_".
    - iIntros "(%wp & %ws1 & %ws2 & _ & H1 & H2)".
      iDestruct (ty_rep_wf with "H1") as %?. iDestruct (IH with "H2") as %?.
      by iPureIntro.
  Qed.

  (** The fields that words are: each field from its offset, as its type
      reads its words. *)
  Fixpoint fields_decode (A o : nat) (Ts : list type) :
      list val → option (fields Ts) :=
    match Ts with
    | [] => λ _, Some ()
    | T :: Ts => λ ws,
      let ws' := drop (pad o (ty_align T)) ws in
      v ← ty_decode T (take (ty_size T) ws');
      vs ← fields_decode A (next o T) Ts (drop (ty_size T) ws');
      Some (v, vs)
    end.

  Lemma fields_decode_rep A o Ts vs q ws :
    fields_rep A o Ts vs q ws ⊢
    ⌜fields_filled Ts vs → Forall (λ h, h = O) (fields_heights A o Ts) →
     forallb ty_fixed Ts → fields_decode A o Ts ws = Some vs⌝.
  Proof.
    revert o vs ws. induction Ts as [|T Ts IH]; intros o vs ws; simpl.
    - iIntros "_ !%". by destruct vs.
    - destruct vs as [v vs]. iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
      iDestruct (ty_rep_size with "H1") as %Hs.
      iDestruct (ty_rep_wf with "H1") as %W1.
      iDestruct (ty_decode_rep with "H1") as %H1.
      iDestruct (IH with "H2") as %H2. iPureIntro.
      intros [Hf1 Hf2] [_ [Hh1 Hh2]%Forall_app]%Forall_app [Hx1 Hx2]%andb_True.
      apply (field_filled T v (proj1 (Is_true_true _) Hx1) W1) in Hf1.
      rewrite -Hp drop_app_length -Hs take_app_length drop_app_length.
      rewrite (H1 Hf1 Hh1 (λ _, proj1 (Is_true_true _) Hx1)) /= (H2 Hf2 Hh2 Hx2).
      done.
  Qed.

  Lemma fields_filled_fill A o Ts vs :
    fields_filled Ts vs →
    fields_fill A o Ts vs = byte_mark <$> fields_bytes A o Ts vs.
  Proof.
    revert o vs. induction Ts as [|T Ts IH]; intros o vs; simpl.
    { intros _. by rewrite byte_mark_none. }
    intros [H1 H2]. rewrite !fmap_app byte_mark_none.
    by rewrite (field_filled_fill T _ H1) (IH _ _ H2).
  Qed.

  Lemma fields_filled_rep A o Ts vs q ws :
    fields_rep A o Ts vs q ws ⊢
    ⌜fields_filled Ts vs → bytes_held (fields_bytes A o Ts vs) ws⌝.
  Proof.
    revert o vs ws. induction Ts as [|T Ts IH]; intros o vs ws; simpl.
    { iIntros (Hl) "!%". intros _. by apply bytes_held_none. }
    iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
    iDestruct (ty_filled_rep with "H1") as %H1.
    iDestruct (ty_rep_size with "H1") as %Hs1.
    iDestruct (IH with "H2") as %H2. iPureIntro. intros [F1 F2].
    apply bytes_held_app; [by apply bytes_held_none|].
    apply bytes_held_app; [|by apply H2].
    destruct (ty_erased T) eqn:He; [|by apply H1, F1].
    destruct (ty_erased_bare T vs.1 He) as [_ ->].
    have [Hz _] := ty_erased_none T He. rewrite Hz in Hs1.
    rewrite (nil_length_inv ws1 Hs1). constructor.
  Qed.

  Lemma fields_rep_bytes A o Ts vs q ws :
    fields_rep A o Ts vs q ws ⊢ ⌜bytes_held (fields_bytes A o Ts vs) ws⌝.
  Proof.
    revert o vs ws. induction Ts as [|T Ts IH]; intros o vs ws; simpl.
    { iIntros (Hl) "!%". by apply bytes_held_none. }
    iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
    iDestruct (ty_rep_bytes with "H1") as %H1.
    iDestruct (IH with "H2") as %H2. iPureIntro.
    apply bytes_held_app; [by apply bytes_held_none|by apply bytes_held_app].
  Qed.

  (** Where every field is fixed and keeps no level, filled fields are
      known from their bytes. *)
  Lemma fields_bytes_known A o Ts vs1 vs2 :
    forallb ty_fixed Ts = true →
    fields_heights A o Ts = replicate (fields_size A o Ts) 0%nat →
    fields_wf Ts vs1 → fields_wf Ts vs2 →
    fields_filled Ts vs1 → fields_filled Ts vs2 →
    bytes_below (fields_bytes A o Ts vs1) (fields_bytes A o Ts vs2) → vs1 = vs2.
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; simpl.
    { by destruct vs1, vs2. }
    destruct vs1 as [v1 vs1], vs2 as [v2 vs2]; simpl.
    intros [HT HTs]%andb_true_iff Hh [W1 Ws1] [W2 Ws2] [F1 Fs1] [F2 Fs2] Hb.
    apply (field_filled T v1 HT W1) in F1. apply (field_filled T v2 HT W2) in F2.
    rewrite !replicate_add -app_assoc in Hh.
    apply app_inj_1 in Hh as [_ Hh]; [|by rewrite !length_replicate].
    apply app_inj_1 in Hh as [HhT Hhs];
      [|by rewrite length_replicate ty_heights_size].
    apply bytes_below_app in Hb as [_ Hb]; [|by rewrite !length_replicate].
    apply bytes_below_app in Hb as [HbT Hbs];
      [|by rewrite !ty_wf_bytes].
    f_equal; [|by eapply IH].
    by apply (ty_bytes_known T).
  Qed.

  Lemma fields_fixed_codes A o Ts vs1 vs2 q1 q2 ws1 ws2 :
    fields_rep A o Ts vs1 q1 ws1 -∗ fields_rep A o Ts vs2 q2 ws2 -∗
    ⌜forallb ty_fixed Ts = true → fields_size A o Ts = O →
     fields_codes Ts vs1 = fields_codes Ts vs2⌝.
  Proof.
    revert o vs1 vs2 ws1 ws2.
    induction Ts as [|T Ts IH]; intros o vs1 vs2 ws1 ws2; simpl.
    { by iIntros "_ _ !%". }
    iIntros "(%wp & %ws3 & %ws4 & [-> %Hp] & H1 & H2)".
    iIntros "(%wp' & %ws3' & %ws4' & [-> %Hp'] & H1' & H2')".
    iDestruct (ty_fixed_code with "H1 H1'") as %Hc.
    iDestruct (IH with "H2 H2'") as %Hcs. iPureIntro.
    intros [HT HTs]%andb_true_iff Hs. f_equal; [apply Hc; [done|lia]|].
    apply Hcs; [done|lia].
  Qed.

  (** A record keeps a level of its own only where a field of no cell is
      not fixed: an erased field, or an array of cells of no size. *)
  Definition record_fixed (Ts : list type) : bool := forallb ty_fixed Ts.

  Definition record_heights (Ts : list type) : list nat :=
    if record_fixed Ts then fields_heights (record_align Ts) 0 Ts
    else S <$> fields_heights (record_align Ts) 0 Ts.

  Definition record_ghost (Ts : list type) (vs : fields Ts) :
      list (list erasure) :=
    if record_fixed Ts then fields_ghost (record_align Ts) 0 Ts vs
    else tops (fields_top Ts vs) (fields_ghost (record_align Ts) 0 Ts vs).

  Lemma record_decode_rep Ts vs q ws :
    fields_rep (record_align Ts) 0 Ts vs q ws ⊢
    ⌜fields_filled Ts vs → Forall (λ h, h = O) (record_heights Ts) →
     (fields_size (record_align Ts) 0 Ts = O → record_fixed Ts = true) →
     fields_decode (record_align Ts) 0 Ts ws = Some vs⌝.
  Proof.
    iIntros "H". iDestruct (fields_decode_rep with "H") as %Hd. iPureIntro.
    intros Hf Hh Hfx. rewrite /record_heights in Hh.
    destruct (record_fixed Ts) eqn:Hr.
    { apply Hd; [done..|]. rewrite /record_fixed in Hr. by rewrite Hr. }
    exfalso.
    destruct (fields_heights (record_align Ts) 0 Ts) eqn:Hl.
    - assert (fields_size (record_align Ts) 0 Ts = O) as Hz.
      { by rewrite -(fields_heights_size (record_align Ts) 0 Ts) Hl. }
      by specialize (Hfx Hz).
    - rewrite fmap_cons in Hh. by apply Forall_cons in Hh as [? _].
  Qed.

  (** ** The layout of a record *)

  (** The chain of the fields of a record from the offset [o], as section
      5 of [lang.md] lays it out: each field at the next offset its
      alignment divides, with its layout, or [Erased] where its type has no
      bits. A field of no bits takes no byte and moves no offset. *)
  Fixpoint fields_layout (o : nat) (Ts : list type) : Layout :=
    match Ts with
    | [] => End'
    | T :: Ts =>
        if ty_erased T then Erased (fields_layout o Ts)
        else Field (round_up o (ty_align T)) (ty_layout T) (fields_layout (next o T) Ts)
    end.

  (** The fields seen through that chain. An erased field is not in it. *)
  Fixpoint fields_view (o : nat) (Ts : list type) :
      fields Ts → Rep (fields_layout o Ts) :=
    match Ts return fields Ts → Rep (fields_layout o Ts) with
    | [] => λ _, ()
    | T :: Ts => λ vs,
        match ty_erased T as e return
          Rep (if e then Erased (fields_layout o Ts)
               else Field (round_up o (ty_align T)) (ty_layout T)
                      (fields_layout (next o T) Ts))
        with
        | true => fields_view o Ts vs.2
        | false => (ty_view T vs.1, fields_view (next o T) Ts vs.2)
        end
    end.

  (** The chain of the fields at the offsets [os]. *)
  Fixpoint fields_chain (Ts : list type) (os : list nat) : Layout :=
    match Ts, os with
    | T :: Ts, o :: os =>
        if ty_erased T then Erased (fields_chain Ts os)
        else Field o (ty_layout T) (fields_chain Ts os)
    | _, _ => End'
    end.

  Lemma pad_1 o : pad o 1 = 0%nat.
  Proof. by rewrite /pad !Nat.mod_1_r. Qed.

  (** A field of no bits ends where it starts. *)
  Lemma next_erased o T : ty_erased T = true → next o T = o.
  Proof.
    intros [Hs Ha]%ty_erased_none. rewrite /next Hs Ha round_up_aligned; [lia|].
    apply Nat.divide_1_l.
  Qed.

  (** The offsets of the fields in the chain are [record_offsets]. *)
  Lemma fields_layout_offsets Ts :
    fields_layout 0 Ts = fields_chain Ts (record_offsets Ts).
  Proof.
    rewrite /record_offsets. generalize 0%nat as o.
    induction Ts as [|T Ts IH]; intros o; [done|].
    rewrite /layout fmap_cons -/(layout Ts).
    cbn [fields_layout struct_offsets fields_chain].
    destruct (ty_erased T) eqn:He; [|by rewrite IH].
    have Hn : (round_up o (ty_align T) + ty_size T)%nat = o by apply next_erased.
    by rewrite Hn IH.
  Qed.

  Lemma round_up_ge o a : (o ≤ round_up o a)%nat.
  Proof. rewrite /round_up. lia. Qed.

  Lemma struct_end_ge o fs : (o ≤ struct_end o fs)%nat.
  Proof.
    revert o. induction fs as [|[s a] fs IH]; intros o; simpl; [lia|].
    etrans; [|apply IH]. pose proof (round_up_ge o a). lia.
  Qed.

  Lemma fields_view_filled o Ts vs :
    fields_wf Ts vs → fields_filled Ts vs →
    FilledRep (fields_layout o Ts) (fields_view o Ts vs).
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; [done|].
    destruct vs as [v vs]. intros [Wv Wvs] [Fv Fvs]. cbn [fields_layout fields_view].
    destruct (ty_erased T); cbn [FilledRep fst snd]; [by apply IH|].
    split; [by apply ty_view_filled, Fv|by apply IH].
  Qed.

  Lemma fields_filled_view o Ts vs :
    fields_wf Ts vs →
    FilledRep (fields_layout o Ts) (fields_view o Ts vs) → fields_filled Ts vs.
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; [done|].
    destruct vs as [v vs]. intros [Wv Wvs]. cbn [fields_layout fields_view].
    destruct (ty_erased T) eqn:He; cbn [FilledRep fst snd].
    - intros F. split; [congruence|by eapply IH].
    - intros [F1 F2]. split; [intros _; by eapply ty_filled_view|by eapply IH].
  Qed.

  Lemma fields_view_bounded o Ts vs :
    fields_wf Ts vs → BoundedRep (fields_layout o Ts) (fields_view o Ts vs).
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; [done|].
    destruct vs as [v vs]. intros [Wv Wvs]. cbn [fields_layout fields_view].
    destruct (ty_erased T); cbn [BoundedRep fst snd]; [by apply IH|].
    split; [by apply ty_view_bounded|by apply IH].
  Qed.

  (** The bytes of the fields from [o] are those the chain gives from [o],
      then the padding after the last field. *)
  Lemma fields_view_bytes A o Ts vs :
    fields_wf Ts vs →
    fields_bytes A o Ts vs =
      serialize (fields_layout o Ts) (fields_view o Ts vs) o ++
      replicate (pad (struct_end o (layout Ts)) A) None.
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; [done|].
    destruct vs as [v vs]. intros [Wv Wvs]. cbn [fields_layout fields_view fields_bytes].
    rewrite /layout fmap_cons -/(layout Ts). cbn [struct_end fst snd].
    destruct (ty_erased T) eqn:He; cbn [serialize fst snd].
    - have [Hs Ha] := ty_erased_none T He.
      have Hn : (round_up o (ty_align T) + ty_size T)%nat = o by apply next_erased.
      rewrite Hn (next_erased o T He) Ha pad_1 IH //.
      rewrite (nil_length_inv (ty_bytes T v)); [done|]. by rewrite ty_wf_bytes.
    - rewrite ty_view_serialize // ty_layout_size IH //.
      have -> : (round_up o (ty_align T) - o = pad o (ty_align T))%nat
        by rewrite /round_up; lia.
      by rewrite -!app_assoc.
  Qed.

  Lemma fields_view_apart o Ts vs (room : nat) :
    fields_wf Ts vs → whole (fields_layout o Ts) = true →
    (struct_end o (layout Ts) ≤ room)%nat →
    apart_in (fields_layout o Ts) (fields_view o Ts vs) o room = true.
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; [done|].
    destruct vs as [v vs]. intros [Wv Wvs]. cbn [fields_layout fields_view].
    rewrite /layout fmap_cons -/(layout Ts). cbn [struct_end].
    destruct (ty_erased T); cbn [whole]; [intros [=]|].
    intros [Hw1 Hw2]%both_true Hroom. cbn [apart_in fst snd].
    have Hend := struct_end_ge (round_up o (ty_align T) + ty_size T) (layout Ts).
    rewrite ty_layout_size. apply both_true. split.
    { apply at_most_le, round_up_ge. }
    apply both_true. split; [apply at_most_le; lia|].
    apply both_true. split; [apply ty_layout_sized|].
    apply both_true. split.
    - rewrite -ty_layout_size. by apply ty_view_apart.
    - by apply IH.
  Qed.

  Lemma fields_view_reads A o Ts vs bs (at' : nat) :
    fields_wf Ts vs → Reads (fields_layout o Ts) (fields_view o Ts vs) bs at' →
    bytes_read (fields_bytes A o Ts vs) (drop (at' + o) bs).
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; [intros; apply bytes_read_none|].
    destruct vs as [v vs]. intros [Wv Wvs]. cbn [fields_layout fields_view fields_bytes].
    destruct (ty_erased T) eqn:He; cbn [Reads fst snd].
    - intros Hr. have [Hs Ha] := ty_erased_none T He.
      rewrite (next_erased o T He) Ha pad_1.
      rewrite (nil_length_inv (ty_bytes T v)); [by apply IH|]. by rewrite ty_wf_bytes.
    - intros [Hr1 Hr2]. apply bytes_read_app; [apply bytes_read_none|].
      rewrite length_replicate drop_drop. apply bytes_read_app.
      + have := ty_view_reads T v bs _ Wv Hr1. by rewrite /round_up Nat.add_assoc.
      + rewrite drop_drop (ty_wf_bytes T v Wv).
        have -> : (at' + o + pad o (ty_align T) + ty_size T = at' + next o T)%nat
          by rewrite /next /round_up; lia.
        by apply IH.
  Qed.

  (** A whole chain has no erased field, and each of its fields is whole. *)
  Lemma fields_whole o Ts :
    whole (fields_layout o Ts) = true →
    Forall (λ T, ty_erased T = false ∧ whole (ty_layout T) = true) Ts.
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; cbn [fields_layout]; [constructor|].
    destruct (ty_erased T) eqn:He; cbn [whole]; [intros [=]|].
    intros [Hw1 Hw2]%both_true. constructor; [done|]. by eapply IH.
  Qed.

  Lemma fields_whole_fixed o Ts :
    whole (fields_layout o Ts) = true → record_fixed Ts = true.
  Proof.
    intros Hw%fields_whole. rewrite /record_fixed.
    induction Hw as [|T Ts [He HwT] _ IH]; [done|].
    by rewrite /= (ty_whole_fixed T HwT) IH.
  Qed.

  Lemma fields_heights_whole A o Ts :
    Forall (λ T, ty_heights T = replicate (ty_size T) 0%nat) Ts →
    fields_heights A o Ts = replicate (fields_size A o Ts) 0%nat.
  Proof.
    intros HTs. revert o. induction HTs as [|T Ts HT _ IH]; intros o; [done|].
    rewrite /= HT IH -!replicate_add. f_equal. lia.
  Qed.

  (** The words that hold the bytes of filled fields of whole types are
      the words of the fields. *)
  Lemma fields_whole_rep A o Ts vs q ws :
    Forall (λ T, ty_erased T = false ∧ whole (ty_layout T) = true) Ts →
    fields_wf Ts vs → fields_filled Ts vs →
    bytes_held (fields_bytes A o Ts vs) ws → Forall is_byte_val ws →
    ⊢ fields_rep A o Ts vs q ws.
  Proof.
    intros HTs. revert o vs ws.
    induction HTs as [|T Ts [He Hw] _ IH]; intros o vs ws Wvs Fvs Hb Hbyte; simpl.
    - apply Forall2_length in Hb. rewrite length_replicate in Hb. by iPureIntro.
    - destruct vs as [v vs], Wvs as [Wv Wvs], Fvs as [Fv Fvs]. simpl in Hb.
      apply Forall2_app_inv_l in Hb as (wp & ws' & Hp & Hb & ->).
      apply Forall2_app_inv_l in Hb as (ws1 & ws2 & H1 & H2 & ->).
      apply Forall_app in Hbyte as [_ Hbyte]. apply Forall_app in Hbyte as [Hb1 Hb2].
      iExists wp, ws1, ws2. iSplit.
      + iPureIntro. split; [done|].
        apply Forall2_length in Hp. by rewrite length_replicate in Hp.
      + iSplitR; [iApply (ty_whole_rep T v q ws1 Hw Wv (Fv He) H1 Hb1)|].
        by iApply IH.
  Qed.

  (** The words of a record are bytes, its padding too. *)
  Program Definition record (Ts : list type) : type := {|
    ty_car := fields Ts;
    ty_size := fields_size (record_align Ts) 0 Ts;
    ty_rep vs q ws :=
      (fields_rep (record_align Ts) 0 Ts vs q ws ∗ ⌜Forall is_byte_val ws⌝)%I;
    ty_fill := fields_fill (record_align Ts) 0 Ts;
    ty_empty := fields_empty (record_align Ts) 0 Ts;
    ty_heights := record_heights Ts;
    ty_ghost := record_ghost Ts;
    ty_code := fields_top Ts;
    ty_align := record_align Ts;
    ty_bytes := fields_bytes (record_align Ts) 0 Ts;
    ty_filled := fields_filled Ts;
    ty_fixed := record_fixed Ts;
    ty_wf := fields_wf Ts;
    ty_decode := fields_decode (record_align Ts) 0 Ts;
    ty_layout :=
      Record' (fields_layout 0 Ts) (fields_size (record_align Ts) 0 Ts) (record_align Ts);
    ty_view := fields_view 0 Ts;
    ty_erased := false;
  |}.
  Next Obligation.
    iIntros (Ts vs q ws) "[H _]". iApply (fields_rep_size with "H").
  Qed.
  Next Obligation.
    iIntros (Ts vs q ws) "[H _]". iApply (fields_fill_size with "H").
  Qed.
  Next Obligation. intros. apply fields_empty_size. Qed.
  Next Obligation.
    intros. rewrite /record_heights. destruct (record_fixed Ts);
      by rewrite ?length_fmap fields_heights_size.
  Qed.
  Next Obligation.
    intros Ts vs q ws.
    trans (fields_rep (record_align Ts) 0 Ts vs q ws); [simpl; iIntros "[$ _]"|].
    rewrite /record_ghost /record_heights.
    destruct (record_fixed Ts); [by rewrite fields_ghost_heights|].
    rewrite fields_ghost_heights. iIntros (<-). by rewrite tops_heights.
  Qed.
  Next Obligation.
    intros Ts vs q ws. simpl. iIntros "[H _]".
    iDestruct (fields_fill_mark with "H") as %Hm. iPureIntro.
    intros Hs k. apply Hm. destruct k as [|k].
    - right. by eapply fields_size_some.
    - left. split; [lia|done].
  Qed.
  Next Obligation.
    intros Ts vs1 vs2 q1 q2 ws. simpl. rewrite /record_ghost.
    destruct (record_fixed Ts) eqn:Hfx.
    { iIntros "[H1 _] [H2 _]". iDestruct (fields_agree_fixed with "H1 H2") as %Ha;
        [done|]. iPureIntro. intros Hf Hg _. by apply Ha. }
    iIntros "[H1 _] [H2 _]".
    iDestruct (fields_ghost_size with "H1") as %Hlen.
    iDestruct (fields_agree with "H1 H2") as %Ha. iPureIntro.
    intros Hf [Hg Ht]%tops_inj Hc. apply Ha; [done..|].
    destruct (decide (fields_size (record_align Ts) 0 Ts = O)) as [Hs|Hs].
    - specialize (Hc Hs). rewrite /fields_top in Hc. by simplify_eq.
    - assert (fields_ghost (record_align Ts) 0 Ts vs1 ≠ []) as Hne.
      { intros Hnil. rewrite Hnil in Hlen. simpl in Hlen. lia. }
      specialize (Ht Hne). rewrite /fields_top in Ht. by simplify_eq.
  Qed.
  Next Obligation.
    iIntros (Ts vs p q ws) "[H1 $] [H2 _]". iApply (fields_join with "H1 H2").
  Qed.
  Next Obligation. intros. apply record_align_ok. Qed.
  Next Obligation. intros. apply record_size_divide. Qed.
  Next Obligation. intros. by apply fields_wf_bytes. Qed.
  Next Obligation.
    iIntros (Ts vs q ws) "[H _]". iApply (fields_rep_wf with "H").
  Qed.
  Next Obligation. intros. by apply fields_filled_fill. Qed.
  Next Obligation.
    iIntros (Ts vs q ws) "[H _]". iApply (fields_filled_rep with "H").
  Qed.
  Next Obligation.
    intros Ts vs1 vs2 q1 q2 ws1 ws2. simpl. iIntros "[H1 _] [H2 _]".
    iDestruct (fields_fixed_codes with "H1 H2") as %Hc. iPureIntro.
    intros Hfx Hs. rewrite /fields_top. f_equal. by apply Hc.
  Qed.
  Next Obligation.
    iIntros (Ts vs q ws) "[H _]". iApply (record_decode_rep with "H").
  Qed.
  Next Obligation.
    iIntros (Ts vs q ws) "[H _]". iApply (fields_rep_bytes with "H").
  Qed.
  Next Obligation.
    intros Ts vs1 vs2 W1 W2 F1 F2 Hh Hfx Hb. simpl in *.
    rewrite /record_heights in Hh.
    destruct (record_fixed Ts) eqn:Hf; [by eapply fields_bytes_known|].
    exfalso. destruct (decide (fields_size (record_align Ts) 0 Ts = O)) as [Hs|Hs].
    { by specialize (Hfx Hs). }
    rewrite -(fields_heights_size (record_align Ts) 0 Ts) in Hh Hs.
    destruct (fields_heights _ _ Ts); simplify_eq/=; lia.
  Qed.
  Next Obligation. by iIntros (Ts vs q ws) "[_ %H] !%". Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. by intros Ts [=]. Qed.
  Next Obligation. intros Ts vs. apply fields_view_filled. Qed.
  Next Obligation. intros Ts vs. apply fields_filled_view. Qed.
  Next Obligation. intros Ts vs. apply fields_view_bounded. Qed.
  Next Obligation.
    intros Ts vs Wvs. cbn [serialize]. rewrite fit_fit; [|done].
    pose proof (fields_wf_bytes (record_align Ts) 0 Ts vs Wvs) as Hlen.
    rewrite (fields_view_bytes (record_align Ts) 0 Ts vs Wvs) length_app
      length_replicate in Hlen.
    rewrite (fields_view_bytes (record_align Ts) 0 Ts vs Wvs).
    rewrite fit_pad; [|lia]. f_equal. f_equal. lia.
  Qed.
  Next Obligation.
    intros Ts vs Wvs Hw. rewrite /laid_apart. cbn [apart_in size_of whole] in *.
    apply both_true. split; [done|]. apply both_true.
    split; [by apply at_most_le|]. apply fields_view_apart; [done..|].
    pose proof (fields_size_end (record_align Ts) 0 Ts) as Hend.
    pose proof (round_up_ge (struct_end 0 (layout Ts)) (record_align Ts)). lia.
  Qed.
  Next Obligation.
    intros Ts vs bs at' Wvs Hr. rewrite -(Nat.add_0_r at').
    by apply fields_view_reads.
  Qed.
  Next Obligation.
    intros Ts Hw. cbn [whole] in Hw. rewrite /record_heights (fields_whole_fixed _ _ Hw).
    apply fields_heights_whole. apply fields_whole in Hw.
    eapply Forall_impl; [exact Hw|]. intros T [_ HwT]. by apply ty_whole_heights.
  Qed.
  Next Obligation. intros Ts Hw. by eapply fields_whole_fixed. Qed.
  Next Obligation.
    iIntros (Ts vs q ws Hw Wvs Fvs Hb Hbyte). cbn [whole] in Hw. iSplit; [|done].
    iApply fields_whole_rep; [by eapply fields_whole|done..].
  Qed.
  Next Obligation. by intros Ts vs [=]. Qed.
  Next Obligation. by intros Ts vs [=]. Qed.
  Solve All Obligations with (intros; apply _).

  Global Instance record_copy Ts : TCForall Copy Ts → Copy (record Ts).
  Proof.
    intros HTs. split.
    - intros vs q ws. simpl. apply bi.sep_persistent; [|apply _].
      generalize (record_align Ts) 0%nat. revert vs ws.
      induction HTs; intros vs ws A o; simpl; apply _.
    - intros vs q q' ws. simpl. iIntros "[H $]". iStopProof.
      generalize (record_align Ts) 0%nat. revert vs ws.
      induction HTs as [|T Ts ? ? IH]; intros vs ws A o; simpl; [done|].
      iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)". iExists _, _, _.
      iSplit; [iPureIntro; by split|].
      iSplitL "H1"; [by iApply copy_part|by iApply IH].
  Qed.

  Lemma fields_rep_split Ts A o vs ws p q :
    TCForall Splits Ts →
    fields_rep A o Ts vs (p + q) ws ⊣⊢
    fields_rep A o Ts vs p ws ∗ fields_rep A o Ts vs q ws.
  Proof.
    intros HTs. revert A o vs ws.
    induction HTs as [|T Ts ? ? IH]; intros A o vs ws; simpl.
    { iSplit; [iIntros "#$"|iIntros "[$ _]"]. }
    iSplit.
    - iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
      iDestruct (splits with "H1") as "[H1 H1']".
      iDestruct (IH with "H2") as "[H2 H2']".
      iSplitL "H1 H2"; iExists _, _, _; iFrame; iPureIntro; by split.
    - iIntros "[H H']". iApply (fields_join A o (T :: Ts) with "H H'").
  Qed.

  Global Instance record_splits Ts : TCForall Splits Ts → Splits (record Ts).
  Proof.
    intros HTs vs ws p q. simpl. rewrite fields_rep_split //.
    iSplit; [|iIntros "[[$ $] [$ _]]"].
    iIntros "[[H1 H2] %Hb]". iSplitL "H1"; iFrame; iPureIntro; done.
  Qed.

  (** One content for each field. *)
  Fixpoint contents (Ts : list type) : Type :=
    match Ts with
    | [] => unit
    | T :: Ts => (content T * contents Ts)%type
    end.

  Fixpoint inits (Ts : list type) : fields Ts → contents Ts :=
    match Ts with
    | [] => λ _, ()
    | T :: Ts => λ vs, (Init vs.1, inits Ts vs.2)
    end.

  Fixpoint uninits (Ts : list type) : contents Ts :=
    match Ts with
    | [] => ()
    | T :: Ts => (Uninit, uninits Ts)
    end.

  (** One access for each field of the record at [l], each at its offset
      and all at one part. *)
  Fixpoint accesses (Ts : list type) (os : list nat) l :
      contents Ts → Qp → vProp :=
    match Ts with
    | [] => λ _ _, True%I
    | T :: Ts => λ cs q,
      match os with
      | [] => False%I
      | o :: os => (access T (l >> o) cs.1 q ∗ accesses Ts os l cs.2 q)%I
      end
    end.

  (** * An array *)

  (** The content of an array is the list of the contents of its cells. *)
  Fixpoint array_rep (T : type) (cs : list (content T)) q ws : vProp :=
    match cs with
    | [] => ⌜ws = []⌝
    | c :: cs =>
      ∃ ws1 ws2, ⌜ws = ws1 ++ ws2⌝ ∗
        content_rep T c q ws1 ∗ array_rep T cs q ws2
    end.

  (** An array fills the cells its full elements fill. *)
  Fixpoint array_fill (T : type) (cs : list (content T)) : list nat :=
    match cs with
    | [] => []
    | c :: cs => content_fill T c ++ array_fill T cs
    end.

  (** The marks of [n] empty elements. An array that is empty as a whole
      has one more on each cell: [.Uninit] and [[.Uninit; n]] are two
      contents, and the marks tell them apart. *)
  Fixpoint array_empty (T : type) (n : nat) : list nat :=
    match n with
    | O => []
    | S n => ty_empty T ++ array_empty T n
    end.

  Fixpoint array_heights (T : type) (n : nat) : list nat :=
    match n with
    | O => []
    | S n => ty_heights T ++ array_heights T n
    end.

  (** An array keeps nothing above its elements: its erased part is
      theirs. *)
  Fixpoint array_ghost (T : type) (cs : list (content T)) :
      list (list erasure) :=
    match cs with
    | [] => []
    | c :: cs => content_ghost T c ++ array_ghost T cs
    end.

  (** The bytes of an array are those of its elements, and none for an
      empty element. *)
  Fixpoint array_bytes (T : type) (cs : list (content T)) : list (option byte) :=
    match cs with
    | [] => []
    | c :: cs => content_bytes T c ++ array_bytes T cs
    end.

  Lemma array_rep_size T cs q ws :
    array_rep T cs q ws ⊢ ⌜length ws = (length cs * ty_size T)%nat⌝.
  Proof.
    revert ws. induction cs as [|c cs IH]; intros ws; simpl.
    - by iIntros (->).
    - iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
      iDestruct (content_rep_size with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite length_app. lia.
  Qed.

  Global Instance array_rep_timeless T cs q ws : Timeless (array_rep T cs q ws).
  Proof. revert ws. induction cs; intros; apply _. Qed.

  Lemma array_fill_size T cs q ws :
    array_rep T cs q ws ⊢
    ⌜length (array_fill T cs) = (length cs * ty_size T)%nat⌝.
  Proof.
    revert ws. induction cs as [|c cs IH]; intros ws; simpl.
    - by iIntros (->).
    - iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
      iDestruct (content_fill_size with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite length_app. lia.
  Qed.

  Lemma array_bytes_size T cs q ws :
    array_rep T cs q ws ⊢
    ⌜length (array_bytes T cs) = (length cs * ty_size T)%nat⌝.
  Proof.
    revert ws. induction cs as [|c cs IH]; intros ws; simpl.
    - by iIntros (->).
    - iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
      iDestruct (content_bytes_size with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite length_app. lia.
  Qed.

  Lemma array_wf_bytes T cs :
    Forall (content_wf T) cs → length (array_bytes T cs) = (length cs * ty_size T)%nat.
  Proof.
    induction 1 as [|c cs Hc _ IH]; [done|]. rewrite /= length_app IH.
    destruct c; simpl in *; [by rewrite length_replicate|by rewrite (ty_wf_bytes T _ Hc)].
  Qed.

  Lemma array_rep_wf T cs q ws : array_rep T cs q ws ⊢ ⌜Forall (content_wf T) cs⌝.
  Proof.
    revert ws. induction cs as [|c cs IH]; intros ws; simpl.
    - iIntros "_". iPureIntro. constructor.
    - iIntros "(%ws1 & %ws2 & -> & H1 & H2)". iDestruct (IH with "H2") as %?.
      destruct c; simpl.
      + iPureIntro. by constructor.
      + iDestruct (ty_rep_wf with "H1") as %?. iPureIntro. by constructor.
  Qed.

  Lemma array_empty_size T n : length (array_empty T n) = (n * ty_size T)%nat.
  Proof.
    induction n as [|n IH]; [done|].
    by rewrite /= length_app ty_empty_size IH.
  Qed.

  Lemma array_heights_size T n :
    length (array_heights T n) = (n * ty_size T)%nat.
  Proof.
    induction n as [|n IH]; [done|].
    by rewrite /= length_app ty_heights_size IH.
  Qed.

  Lemma array_ghost_heights T cs q ws :
    array_rep T cs q ws ⊢
    ⌜length <$> array_ghost T cs = array_heights T (length cs)⌝.
  Proof.
    revert ws. induction cs as [|c cs IH]; intros ws; simpl.
    - by iIntros (->).
    - iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
      iDestruct (content_ghost_heights with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite fmap_app. congruence.
  Qed.

  (** [n] empty elements, spelled one by one. *)
  Lemma array_fill_uninit T n :
    array_fill T (replicate n Uninit) = array_empty T n.
  Proof. induction n as [|n IH]; [done|]. by rewrite /= IH. Qed.

  Lemma array_ghost_uninit T n :
    array_ghost T (replicate n Uninit) =
    (λ h, replicate h blank) <$> array_heights T n.
  Proof.
    induction n as [|n IH]; [done|]. by rewrite /= IH fmap_app.
  Qed.

  Lemma array_rep_uninit T n q ws :
    length ws = (n * ty_size T)%nat → ⊢ array_rep T (replicate n Uninit) q ws.
  Proof.
    revert ws. induction n as [|n IH]; intros ws Hlen; simpl.
    { destruct ws; [by iPureIntro|done]. }
    iExists (take (ty_size T) ws), (drop (ty_size T) ws).
    rewrite take_drop. iSplit; [done|]. iSplit.
    - iPureIntro. rewrite length_take. simpl in Hlen. lia.
    - iApply IH. rewrite length_drop. simpl in Hlen. lia.
  Qed.

  Lemma array_fill_mark T cs q ws :
    array_rep T cs q ws ⊢
    ⌜(0 < length cs * ty_size T)%nat →
     ∀ k : nat, array_fill T cs ≠ plus k <$> (S <$> array_empty T (length cs))⌝.
  Proof.
    destruct cs as [|c cs]; simpl.
    { iIntros (->). iPureIntro. lia. }
    iIntros "(%ws1 & %ws2 & -> & H1 & _)".
    iDestruct (content_fill_size with "H1") as %Hf.
    iAssert ⌜(0 < ty_size T)%nat →
      ∀ k : nat, content_fill T c ≠ plus (S k) <$> ty_empty T⌝%I as %Hm.
    { destruct c as [|v]; simpl.
      - iPureIntro. intros ? k. apply fmap_plus_S_ne.
        intros Hnil. pose proof (ty_empty_size T) as Hs.
        rewrite Hnil in Hs. simpl in Hs. lia.
      - iDestruct (ty_fill_mark with "H1") as %Hm. iPureIntro.
        intros Hpos k. exact (Hm Hpos (S k)). }
    iPureIntro. intros Hs k. rewrite fmap_plus_S fmap_app.
    intros [H1 _]%app_inj_1; last first.
    { by rewrite Hf length_fmap ty_empty_size. }
    apply (Hm ltac:(lia) k). done.
  Qed.

  Lemma array_agree T cs1 cs2 q1 q2 ws :
    array_rep T cs1 q1 ws -∗ array_rep T cs2 q2 ws -∗
    ⌜length cs1 = length cs2 →
     array_fill T cs1 = array_fill T cs2 →
     array_ghost T cs1 = array_ghost T cs2 →
     (ty_size T = O → content_code T <$> cs1 = content_code T <$> cs2) →
     cs1 = cs2⌝.
  Proof.
    revert cs2 ws. induction cs1 as [|c1 cs1 IH]; intros [|c2 cs2] ws; simpl;
      try by iIntros "_ _ !%".
    iIntros "(%ws1 & %ws2 & -> & H1 & H2) (%ws1' & %ws2' & %Heq & H1' & H2')".
    iDestruct (content_rep_size with "H1") as %?.
    iDestruct (content_rep_size with "H1'") as %?.
    apply app_inj_1 in Heq as [<- <-]; [|congruence].
    iDestruct (content_fill_size with "H1") as %?.
    iDestruct (content_fill_size with "H1'") as %?.
    iDestruct (content_ghost_size with "H1") as %?.
    iDestruct (content_ghost_size with "H1'") as %?.
    iDestruct (content_agree with "H1 H1'") as %Ha.
    iDestruct (IH with "H2 H2'") as %Has. iPureIntro.
    intros [= Hlen] [Hf Hfs]%app_inj_1 [Hg Hgs]%app_inj_1 Hc; [|congruence..].
    f_equal.
    - apply Ha; [done..|]. intros Hs. specialize (Hc Hs). by simplify_eq.
    - apply Has; [done..|]. intros Hs. specialize (Hc Hs). by simplify_eq.
  Qed.

  Lemma array_join T cs p q ws :
    array_rep T cs p ws -∗ array_rep T cs q ws -∗ array_rep T cs (p + q) ws.
  Proof.
    revert ws. induction cs as [|c cs IH]; intros ws; simpl.
    { by iIntros "$ _". }
    iIntros "(%ws1 & %ws2 & -> & H1 & H2) (%ws1' & %ws2' & %Heq & H1' & H2')".
    iDestruct (content_rep_size with "H1") as %?.
    iDestruct (content_rep_size with "H1'") as %?.
    apply app_inj_1 in Heq as [<- <-]; [|congruence].
    iExists _, _. iSplit; [done|]. iSplitL "H1 H1'".
    - iApply (content_join with "H1 H1'").
    - iApply (IH with "H2 H2'").
  Qed.

  (** [Filled] of an array: every cell is full, of a filled value. *)
  Definition array_filled (T : type) (cs : list (content T)) : Prop :=
    Forall (λ c, ∃ v, c = Init v ∧ ty_filled T v) cs.

  Lemma array_filled_fill T cs :
    array_filled T cs → array_fill T cs = byte_mark <$> array_bytes T cs.
  Proof.
    induction 1 as [|c cs (v & -> & Hv) _ IH]; [done|].
    by rewrite /= fmap_app (ty_filled_fill T _ Hv) IH.
  Qed.

  Lemma array_filled_rep T cs q ws :
    array_rep T cs q ws ⊢ ⌜array_filled T cs → bytes_held (array_bytes T cs) ws⌝.
  Proof.
    revert ws. induction cs as [|c cs IH]; intros ws; simpl.
    { iIntros (->) "!%". intros _. constructor. }
    iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
    iDestruct (IH with "H2") as %H2.
    destruct c as [|v]; simpl.
    { iPureIntro. by intros [(? & ? & _) _]%Forall_cons. }
    iDestruct (ty_filled_rep with "H1") as %H1. iPureIntro.
    intros [(v' & [= <-] & Hv) Hcs]%Forall_cons.
    apply bytes_held_app; [by apply H1|by apply H2].
  Qed.

  (** The cells that words are: [n] values of [T], one after the other. *)
  Fixpoint array_decode (T : type) (n : nat) (ws : list val) :
      option (list (content T)) :=
    match n with
    | O => Some []
    | S n =>
      v ← ty_decode T (take (ty_size T) ws);
      cs ← array_decode T n (drop (ty_size T) ws);
      Some (Init v :: cs)
    end.

  Lemma array_decode_rep T n cs q ws :
    (⌜length cs = n⌝ ∗ array_rep T cs q ws) ⊢
    ⌜array_filled T cs → Forall (λ h, h = O) (array_heights T n) →
     ((n * ty_size T)%nat = O → bool_decide (n = 0 ∨ ty_size T ≠ 0)%nat = true) →
     array_decode T n ws = Some cs⌝.
  Proof.
    iIntros "[<- H]". iInduction cs as [|c cs IH] forall (ws); simpl.
    { by iPureIntro. }
    iDestruct "H" as "(%ws1 & %ws2 & -> & H1 & H2)".
    iDestruct ("IH" with "H2") as %H2.
    iDestruct (content_rep_size with "H1") as %Hs.
    destruct c as [|v]; simpl.
    { iPureIntro. by intros [(? & [=] & _) _]%Forall_cons. }
    iDestruct (ty_decode_rep with "H1") as %H1. iPureIntro.
    intros [(v' & [= <-] & Hv) Hcs]%Forall_cons [Hh1 Hh2]%Forall_app Hfx.
    assert (ty_size T ≠ O) as Hnz.
    { intros Hz. rewrite Hz Nat.mul_0_r in Hfx. specialize (Hfx eq_refl).
      apply bool_decide_eq_true in Hfx. lia. }
    rewrite -Hs take_app_length drop_app_length (H1 Hv Hh1 (λ Hz, ltac:(lia))) /=.
    rewrite (H2 Hcs Hh2); [done|]. intros _. apply bool_decide_eq_true. lia.
  Qed.

  Lemma array_rep_bytes T cs q ws :
    array_rep T cs q ws ⊢ ⌜bytes_held (array_bytes T cs) ws⌝.
  Proof.
    revert ws. induction cs as [|c cs IH]; intros ws; simpl.
    { iIntros (->) "!%". constructor. }
    iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
    iDestruct (IH with "H2") as %H2.
    destruct c as [|v]; simpl.
    - iDestruct "H1" as %H1. iPureIntro.
      apply bytes_held_app; [by apply bytes_held_none|done].
    - iDestruct (ty_rep_bytes with "H1") as %H1. iPureIntro.
      by apply bytes_held_app.
  Qed.

  (** Filled cells of a type that takes a cell and keeps no level are
      known from their bytes. *)
  Lemma array_bytes_known T cs1 cs2 :
    ty_heights T = replicate (ty_size T) 0%nat → ty_size T ≠ O →
    length cs1 = length cs2 →
    Forall (content_wf T) cs1 → Forall (content_wf T) cs2 →
    array_filled T cs1 → array_filled T cs2 →
    bytes_below (array_bytes T cs1) (array_bytes T cs2) → cs1 = cs2.
  Proof.
    intros Hh Hs. revert cs2.
    induction cs1 as [|c1 cs1 IH]; intros [|c2 cs2] Hl W1 W2 F1 F2 Hb;
      simplify_eq/=; [done|].
    apply Forall_cons in W1 as [W1 Ws1], W2 as [W2 Ws2].
    apply Forall_cons in F1 as [(v1 & -> & F1) Fs1], F2 as [(v2 & -> & F2) Fs2].
    simpl in *. apply bytes_below_app in Hb as [Hb Hbs]; [|by rewrite !ty_wf_bytes].
    f_equal; [|by apply IH]. f_equal. by apply (ty_bytes_known T).
  Qed.

  (** ** The layout of an array *)

  (** A content as [layout.v] has it: [.Uninit] is [None]. *)
  Definition content_option {T} (c : content T) : option (ty_car T) :=
    match c with Uninit => None | Init v => Some v end.

  (** The cells of an array seen through the layout of the element:
      [rep_cells] of the prelude. *)
  Definition array_view (T : type) (cs : list (content T)) :
      list (option (Rep (ty_layout T))) :=
    rep_cells (ty_layout T) (ty_view T) (content_option <$> cs).

  Lemma array_view_cons T c cs :
    array_view T (c :: cs) =
      (match c with Uninit => None | Init v => Some (ty_view T v) end) :: array_view T cs.
  Proof. by destruct c. Qed.

  Lemma array_view_length T cs : length (array_view T cs) = length cs.
  Proof.
    induction cs as [|c cs IH]; [done|]. by rewrite array_view_cons /= IH.
  Qed.

  Lemma array_view_filled T cs :
    Forall (content_wf T) cs → array_filled T cs →
    AllFull (λ cell, FilledRep (ty_layout T) cell) (array_view T cs).
  Proof.
    intros Wcs. induction 1 as [|c cs (v & -> & Fv) _ IH]; [done|].
    apply Forall_cons in Wcs as [Wv Wcs]. rewrite array_view_cons /=.
    split; [by apply ty_view_filled|by apply IH].
  Qed.

  Lemma array_filled_view T cs :
    Forall (content_wf T) cs →
    AllFull (λ cell, FilledRep (ty_layout T) cell) (array_view T cs) →
    array_filled T cs.
  Proof.
    intros Wcs. induction Wcs as [|c cs Wc _ IH]; [constructor|].
    rewrite array_view_cons. destruct c as [|v]; [done|]. intros [F1 F2].
    constructor; [|by apply IH]. exists v. split; [done|].
    by apply ty_filled_view.
  Qed.

  (** The cells of an array of a type of no bits mark nothing and define no
      byte. *)
  Lemma array_erased_bare T cs :
    ty_erased T = true → array_fill T cs = [] ∧ array_bytes T cs = [].
  Proof.
    intros He. have [Hz _] := ty_erased_none T He.
    induction cs as [|c cs [IH1 IH2]]; [done|]. cbn [array_fill array_bytes].
    rewrite IH1 IH2 !app_nil_r. destruct c as [|v]; cbn [content_fill content_bytes].
    - rewrite Hz /=. split; [|done]. apply nil_length_inv. by rewrite ty_empty_size.
    - apply ty_erased_bare, He.
  Qed.

  Lemma array_view_bounded T cs :
    Forall (content_wf T) cs →
    OnCells (λ cell, BoundedRep (ty_layout T) cell) (array_view T cs).
  Proof.
    induction 1 as [|c cs Wc _ IH]; [done|].
    rewrite array_view_cons. destruct c as [|v]; [done|].
    split; [by apply ty_view_bounded|done].
  Qed.

  Lemma array_view_bytes T cs :
    Forall (content_wf T) cs →
    layout.cells_bytes (λ item, serialize (ty_layout T) item 0) (size_of (ty_layout T))
      (array_view T cs) = array_bytes T cs.
  Proof.
    induction 1 as [|c cs Wc _ IH]; [done|].
    rewrite array_view_cons.
    destruct c as [|v]; cbn [layout.cells_bytes array_bytes content_bytes].
    - by rewrite IH ty_layout_size.
    - by rewrite IH ty_view_serialize.
  Qed.

  Lemma array_view_apart T cs :
    Forall (content_wf T) cs → whole (ty_layout T) = true →
    all_cells (λ cell, apart_in (ty_layout T) cell 0 (size_of (ty_layout T)))
      (array_view T cs) = true.
  Proof.
    intros Wcs Hw. induction Wcs as [|c cs Wc _ IH]; [done|].
    rewrite array_view_cons. destruct c as [|v]; [done|]. cbn [all_cells].
    apply both_true. split; [by apply ty_view_apart|done].
  Qed.

  Lemma array_view_reads T cs bs (at' : nat) :
    Forall (content_wf T) cs →
    ReadCells (λ cell from, Reads (ty_layout T) cell bs from) (size_of (ty_layout T))
      (array_view T cs) at' →
    bytes_read (array_bytes T cs) (drop at' bs).
  Proof.
    intros Wcs. revert at'. induction Wcs as [|c cs Wc _ IH]; intros at'.
    { intros _. apply bytes_read_nil. }
    rewrite array_view_cons ty_layout_size. destruct c as [|v]; cbn [ReadCells array_bytes content_bytes].
    - intros Hr. apply bytes_read_app; [apply bytes_read_none|].
      rewrite length_replicate drop_drop. apply IH. by rewrite ty_layout_size.
    - intros [H1 H2]. apply bytes_read_app; [by apply ty_view_reads|].
      rewrite drop_drop (ty_wf_bytes T v Wc). apply IH. by rewrite ty_layout_size.
  Qed.

  Lemma array_heights_whole T n :
    ty_heights T = replicate (ty_size T) 0%nat →
    array_heights T n = replicate (n * ty_size T) 0%nat.
  Proof.
    intros Hh. induction n as [|n IH]; [done|]. by rewrite /= Hh IH replicate_add.
  Qed.

  (** The layout of an array is whole only where its element is. *)
  Lemma array_whole L n : whole (Array L n) = true → whole L = true.
  Proof. cbn [whole]. destruct n; [done|]. by destruct (size_of L). Qed.

  Lemma array_whole_rep T cs q ws :
    whole (ty_layout T) = true →
    Forall (content_wf T) cs → array_filled T cs →
    bytes_held (array_bytes T cs) ws → Forall is_byte_val ws → ⊢ array_rep T cs q ws.
  Proof.
    intros Hw Wcs Fcs. revert ws.
    induction Fcs as [|c cs (v & -> & Fv) _ IH]; intros ws Hb Hbyte; simpl in *.
    - apply Forall2_nil_inv_l in Hb as ->. by iPureIntro.
    - apply Forall_cons in Wcs as [Wv Wcs].
      apply Forall2_app_inv_l in Hb as (ws1 & ws2 & H1 & H2 & ->).
      apply Forall_app in Hbyte as [Hb1 Hb2].
      iExists ws1, ws2. iSplit; [done|]. iSplitR.
      + iApply (ty_whole_rep T v q ws1 Hw Wv Fv H1 Hb1).
      + by iApply IH.
  Qed.

  (** [Array(T, n)]: [n] times [T], with nothing between two elements. *)
  Program Definition array (T : type) (n : nat) : type := {|
    ty_car := list (content T);
    ty_size := n * ty_size T;
    ty_rep cs q ws :=
      (⌜length cs = n⌝ ∗ array_rep T cs q ws ∗ ⌜Forall is_byte_val ws⌝)%I;
    ty_fill := array_fill T;
    ty_empty := S <$> array_empty T n;
    ty_heights := array_heights T n;
    ty_ghost := array_ghost T;
    ty_code cs := GenNode 0 (content_code T <$> cs);
    ty_align := ty_align T;
    ty_bytes cs := array_bytes T cs;
    ty_filled := array_filled T;
    ty_fixed := bool_decide (n = 0 ∨ ty_size T ≠ 0)%nat;
    ty_wf cs := length cs = n ∧ Forall (content_wf T) cs;
    ty_decode := array_decode T n;
    ty_layout := Array (ty_layout T) n;
    ty_view := array_view T;
    ty_erased := ty_erased T;
  |}.
  Next Obligation.
    iIntros (T n cs q ws) "(<- & H & _)". iApply (array_rep_size with "H").
  Qed.
  Next Obligation.
    iIntros (T n cs q ws) "(<- & H & _)". iApply (array_fill_size with "H").
  Qed.
  Next Obligation. intros. by rewrite length_fmap array_empty_size. Qed.
  Next Obligation. intros. apply array_heights_size. Qed.
  Next Obligation.
    iIntros (T n cs q ws) "(<- & H & _)". iApply (array_ghost_heights with "H").
  Qed.
  Next Obligation.
    iIntros (T n cs q ws) "(<- & H & _)". iApply (array_fill_mark with "H").
  Qed.
  Next Obligation.
    iIntros (T n cs1 cs2 q1 q2 ws) "(<- & H1 & _) (%Hlen & H2 & _)". simpl.
    iDestruct (array_agree with "H1 H2") as %Ha. iPureIntro.
    intros Hf Hg Hc. apply Ha; [done..|]. intros Hs.
    rewrite Hs Nat.mul_0_r in Hc. specialize (Hc eq_refl). by simplify_eq.
  Qed.
  Next Obligation.
    iIntros (T n cs p q ws) "($ & H1 & $) (_ & H2 & _)".
    iApply (array_join with "H1 H2").
  Qed.
  Next Obligation. intros. apply ty_align_ok. Qed.
  Next Obligation. intros. apply Nat.divide_mul_r, ty_align_size. Qed.
  Next Obligation. intros T n cs [<- Hcs]. by apply array_wf_bytes. Qed.
  Next Obligation.
    iIntros (T n cs q ws) "(%Hn & H & _)". iDestruct (array_rep_wf with "H") as %?.
    by iPureIntro.
  Qed.
  Next Obligation. intros. by apply array_filled_fill. Qed.
  Next Obligation.
    iIntros (T n cs q ws) "(_ & H & _)". iApply (array_filled_rep with "H").
  Qed.
  Next Obligation.
    iIntros (T n cs1 cs2 q1 q2 ws1 ws2) "[%H1 _] [%H2 _]". iPureIntro.
    intros Hfx%bool_decide_eq_true Hz.
    assert (n = 0)%nat as -> by (destruct Hfx; nia).
    destruct cs1, cs2; simplify_eq/=. done.
  Qed.
  Next Obligation.
    iIntros (T n cs q ws) "(H1 & H2 & _)". iApply (array_decode_rep with "[$H1 $H2]").
  Qed.
  Next Obligation.
    iIntros (T n cs q ws) "(_ & H & _)". iApply (array_rep_bytes with "H").
  Qed.
  Next Obligation.
    intros T n cs1 cs2 [Hl1 W1] [Hl2 W2] F1 F2 Hh Hfx Hb.
    destruct n as [|n]; [by destruct cs1, cs2; simplify_eq/=|].
    assert (ty_size T ≠ O) as Hs.
    { intros Hs. rewrite Hs Nat.mul_0_r in Hfx.
      specialize (Hfx eq_refl). apply bool_decide_eq_true in Hfx. lia. }
    apply (array_bytes_known T); [|done|congruence|done..].
    rewrite /= replicate_add in Hh.
    apply app_inj_1 in Hh as [-> _]; [done|].
    by rewrite ty_heights_size length_replicate.
  Qed.
  Next Obligation. by iIntros (T n cs q ws) "(_ & _ & %H) !%". Qed.
  Next Obligation. intros T n. by rewrite /= ty_layout_size. Qed.
  Next Obligation. intros T n. apply ty_layout_align. Qed.
  Next Obligation. done. Qed.
  Next Obligation.
    intros T n He. destruct (ty_erased_none T He) as [-> ->]. split; [lia|done].
  Qed.
  Next Obligation. intros T n cs [_ Wcs] Fcs. by apply array_view_filled. Qed.
  Next Obligation.
    intros T n cs [_ Wcs]. by apply array_filled_view.
  Qed.
  Next Obligation. intros T n cs [_ Wcs]. by apply array_view_bounded. Qed.
  Next Obligation.
    intros T n cs [Hl Wcs]. cbn [serialize].
    rewrite array_view_bytes // ty_layout_size fit_fit // fit_exact //.
    by rewrite array_wf_bytes // Hl.
  Qed.
  Next Obligation.
    intros T n cs [Hl Wcs] Hw. rewrite /laid_apart. cbn [apart_in size_of].
    apply both_true. split; [done|].
    apply both_true. split; [by apply at_most_le|].
    apply both_true. split; [by apply equal_eq; rewrite array_view_length|].
    apply both_true. split; [apply ty_layout_sized|].
    apply array_view_apart; [done|by eapply array_whole].
  Qed.
  Next Obligation. intros T n cs bs at' [Hl Wcs] [_ Hr]. by apply array_view_reads. Qed.
  Next Obligation.
    intros T n Hw. apply array_heights_whole, ty_whole_heights. by eapply array_whole.
  Qed.
  Next Obligation.
    intros T n Hw. apply bool_decide_eq_true. destruct n as [|n]; [by left|right].
    cbn [whole] in Hw. rewrite -ty_layout_size. by destruct (size_of (ty_layout T)).
  Qed.
  Next Obligation.
    iIntros (T n cs q ws Hw [Hl Wcs] Fcs Hb Hbyte). iSplit; [done|]. iSplit; [|done].
    iApply array_whole_rep; [by eapply array_whole|done..].
  Qed.
  Next Obligation. intros T n cs. apply array_erased_bare. Qed.
  Next Obligation.
    intros T n cs He Hfx%bool_decide_eq_true [Hl _].
    have [Hz _] := ty_erased_none T He.
    assert (n = 0)%nat as -> by (destruct Hfx; lia).
    destruct cs; [constructor|done].
  Qed.
  Solve All Obligations with (intros; apply _).

  Global Instance array_splits T n : Splits T → Splits (array T n).
  Proof.
    intros HT cs ws p q. simpl.
    assert (array_rep T cs (p + q) ws ⊣⊢
      array_rep T cs p ws ∗ array_rep T cs q ws) as ->.
    { revert ws. induction cs as [|c cs IH]; intros ws; simpl.
      { iSplit; [iIntros "#$"|iIntros "[$ _]"]. }
      iSplit.
      - iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
        iDestruct (IH with "H2") as "[H2 H2']".
        iAssert (content_rep T c p ws1 ∗ content_rep T c q ws1)%I
          with "[H1]" as "[H1 H1']".
        { destruct c; simpl; [by iDestruct "H1" as "#$"|by iApply splits]. }
        iSplitL "H1 H2"; iExists _, _; by iFrame.
      - iIntros "[H H']". iApply (array_join T (c :: cs) with "H H'"). }
    iSplit.
    - iIntros "(#$ & [$ $] & #$)".
    - iIntros "[($ & $ & $) (_ & $ & _)]".
  Qed.

  (** The address of the cell [i] of an array, and the address of the
      range that starts at its cell [from]. The count of a range is in its
      type only. *)
  Definition at_cell (T : type) l (i : nat) : loc := l >> (i * ty_size T)%nat.
  Definition at_offset (T : type) l (from : nat) : loc :=
    l >> (from * ty_size T)%nat.

  (** * The tokens of memory, as types *)

  (** A field of type [Access(at, content, part)]. *)
  Definition access_token T l (c : content T) (p : Qp) : type :=
    token (access T l c) p.

  Global Instance alloc_fractional T l : Fractional (alloc T l).
  Proof. intros p q. apply block_fractional. Qed.

  (** A field of type [Alloc(at, part)]. *)
  Definition alloc_token T l (p : Qp) : type := token (alloc T l) p.
End types.

Global Arguments type _ {_}.
Global Arguments content {_ _} _.
Global Arguments Uninit {_ _ _}.
Global Arguments Init {_ _ _} & _.
Global Typeclasses Opaque owned access alloc heap.
