(** The types of several constructors.

    Section 5 of [lang.md] lays out a type of several constructors in the
    program in one of three shapes: the tag shape, a tag of 1, 2, 4 or 8
    bytes at offset 0 that holds the number of the constructor, then the
    fields of each constructor as a struct of its own at one offset; with no
    tag, where its indices leave one constructor at each instance; and the
    niche shape, where every constructor but one takes no byte and each of
    them is a number that the record of the one with bytes never holds. A
    constructor holds tokens and erased values as any record does, so
    [run], which reads plain bytes, does not reach these. This file gives a
    [type] for each shape, over the [type]s of the records of the
    constructors, with the laws of [types.v]. *)

From luminus Require Import layout.
From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Export types.
From luminus Require Import wide.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** * Lists of marks *)

(** The larger of two marks at each cell. *)
Definition max_marks (xs ys : list nat) : list nat := zip_with Nat.max xs ys.

Lemma length_max_marks xs ys :
  length xs = length ys → length (max_marks xs ys) = length xs.
Proof. intros. rewrite /max_marks length_zip_with. lia. Qed.

Lemma lookup_max_marks xs ys i x y :
  xs !! i = Some x → ys !! i = Some y → max_marks xs ys !! i = Some (x `max` y).
Proof. intros. rewrite /max_marks lookup_zip_with. by simplify_option_eq. Qed.

Section variants.
  Context `{!memG Σ}.
  Implicit Types (R T : type Σ) (Rs : list (type Σ)) (q : Qp) (ws : list val).

  (** * The constructors *)

  (** The values of a type of several constructors, [R] the first and [Rs]
      the others: a value of one of them. *)
  Fixpoint ctors_car R Rs : Type :=
    match Rs with
    | [] => ty_car R
    | R' :: Rs => (ty_car R + ctors_car R' Rs)%type
    end.

  (** Their layouts, as [layout(T)] chains them: [Choice] to [Last]. *)
  Fixpoint ctors_layout R Rs : Layout :=
    match Rs with
    | [] => Last (ty_layout R)
    | R' :: Rs => Choice (ty_layout R) (ctors_layout R' Rs)
    end.

  Fixpoint ctors_view R Rs : ctors_car R Rs → Rep (ctors_layout R Rs) :=
    match Rs return ctors_car R Rs → Rep (ctors_layout R Rs) with
    | [] => λ v, ty_view R v
    | R' :: Rs => λ v,
        match v with
        | inl a => inl (ty_view R a)
        | inr b => inr (ctors_view R' Rs b)
        end
    end.

  (** What the constructor of a value is, read off the value: its place
      from 0, its size, and what [types.v] reads of its value. *)
  Fixpoint ctors_index R Rs : ctors_car R Rs → nat :=
    match Rs return ctors_car R Rs → nat with
    | [] => λ _, 0%nat
    | R' :: Rs => λ v, match v with inl _ => 0%nat | inr b => S (ctors_index R' Rs b) end
    end.

  Fixpoint ctors_size R Rs : ctors_car R Rs → nat :=
    match Rs return ctors_car R Rs → nat with
    | [] => λ _, ty_size R
    | R' :: Rs => λ v, match v with inl _ => ty_size R | inr b => ctors_size R' Rs b end
    end.

  Fixpoint ctors_rep R Rs : ctors_car R Rs → Qp → list val → vProp Σ :=
    match Rs return ctors_car R Rs → Qp → list val → vProp Σ with
    | [] => λ v, ty_rep R v
    | R' :: Rs => λ v,
        match v with inl a => ty_rep R a | inr b => ctors_rep R' Rs b end
    end.

  Fixpoint ctors_fill R Rs : ctors_car R Rs → list nat :=
    match Rs return ctors_car R Rs → list nat with
    | [] => λ v, ty_fill R v
    | R' :: Rs => λ v, match v with inl a => ty_fill R a | inr b => ctors_fill R' Rs b end
    end.

  Fixpoint ctors_ghost R Rs : ctors_car R Rs → list (list erasure) :=
    match Rs return ctors_car R Rs → list (list erasure) with
    | [] => λ v, ty_ghost R v
    | R' :: Rs => λ v, match v with inl a => ty_ghost R a | inr b => ctors_ghost R' Rs b end
    end.

  Fixpoint ctors_code R Rs : ctors_car R Rs → erasure :=
    match Rs return ctors_car R Rs → erasure with
    | [] => λ v, ty_code R v
    | R' :: Rs => λ v, match v with inl a => ty_code R a | inr b => ctors_code R' Rs b end
    end.

  Fixpoint ctors_bytes R Rs : ctors_car R Rs → list (option byte) :=
    match Rs return ctors_car R Rs → list (option byte) with
    | [] => λ v, ty_bytes R v
    | R' :: Rs => λ v, match v with inl a => ty_bytes R a | inr b => ctors_bytes R' Rs b end
    end.

  Fixpoint ctors_filled R Rs : ctors_car R Rs → Prop :=
    match Rs return ctors_car R Rs → Prop with
    | [] => λ v, ty_filled R v
    | R' :: Rs => λ v, match v with inl a => ty_filled R a | inr b => ctors_filled R' Rs b end
    end.

  Fixpoint ctors_wf R Rs : ctors_car R Rs → Prop :=
    match Rs return ctors_car R Rs → Prop with
    | [] => λ v, ty_wf R v
    | R' :: Rs => λ v, match v with inl a => ty_wf R a | inr b => ctors_wf R' Rs b end
    end.

  (** The value of the constructor [i] from its words. *)
  Fixpoint ctors_decode R Rs (i : nat) (ws : list val) : option (ctors_car R Rs) :=
    match Rs return option (ctors_car R Rs) with
    | [] => match i with 0%nat => ty_decode R (take (ty_size R) ws) | S _ => None end
    | R' :: Rs =>
        match i with
        | 0%nat => inl <$> ty_decode R (take (ty_size R) ws)
        | S i => inr <$> ctors_decode R' Rs i ws
        end
    end.

  (** A value is the value [a] of its constructor [T]: what each reading
      of the value is. *)
  Record chosen R Rs (v : ctors_car R Rs) T (a : ty_car T) : Prop := {
    chosen_at : (R :: Rs) !! ctors_index R Rs v = Some T;
    chosen_size : ctors_size R Rs v = ty_size T;
    chosen_rep q ws : ctors_rep R Rs v q ws ⊣⊢ ty_rep T a q ws;
    chosen_fill : ctors_fill R Rs v = ty_fill T a;
    chosen_ghost : ctors_ghost R Rs v = ty_ghost T a;
    chosen_code : ctors_code R Rs v = ty_code T a;
    chosen_bytes : ctors_bytes R Rs v = ty_bytes T a;
    chosen_filled : ctors_filled R Rs v ↔ ty_filled T a;
    chosen_wf : ctors_wf R Rs v ↔ ty_wf T a;
    chosen_decode ws :
      ty_decode T (take (ty_size T) ws) = Some a →
      ctors_decode R Rs (ctors_index R Rs v) ws = Some v;
    chosen_choice : layout.choice (ctors_layout R Rs) (ctors_view R Rs v) = ctors_index R Rs v;
    chosen_filled_rep :
      FilledRep (ctors_layout R Rs) (ctors_view R Rs v) ↔ FilledRep (ty_layout T) (ty_view T a);
    chosen_bounded :
      BoundedRep (ctors_layout R Rs) (ctors_view R Rs v) ↔ BoundedRep (ty_layout T) (ty_view T a);
    chosen_serialize :
      serialize (ctors_layout R Rs) (ctors_view R Rs v) 0 = serialize (ty_layout T) (ty_view T a) 0;
    chosen_reads bs at' :
      Reads (ctors_layout R Rs) (ctors_view R Rs v) bs at' ↔
      Reads (ty_layout T) (ty_view T a) bs at';
    chosen_apart room :
      apart_in (ctors_layout R Rs) (ctors_view R Rs v) 0 room =
      apart_in (ty_layout T) (ty_view T a) 0 room;
  }.

  Lemma chosen_here R a : chosen R [] a R a.
  Proof. split; simpl; done. Qed.

  Lemma chosen_first R R' Rs a : chosen R (R' :: Rs) (inl a) R a.
  Proof. split; simpl; try done. intros ws ->. done. Qed.

  Lemma chosen_next R R' Rs b T a :
    chosen R' Rs b T a → chosen R (R' :: Rs) (inr b) T a.
  Proof.
    intros [Hat Hs Hr Hf Hg Hc Hb Hfl Hw Hd Hch Hfr Hbd Hse Hrd Hap].
    split; try done; simpl.
    - intros ws HT. by rewrite (Hd ws HT).
    - by rewrite Hch.
  Qed.

  Lemma chosen_in R Rs v T a : chosen R Rs v T a → T ∈ R :: Rs.
  Proof. intros [Hat]. by eapply list_elem_of_lookup_2. Qed.

  (** Every value is the value of one constructor. *)
  Lemma chosen_exists R Rs v : ∃ T a, chosen R Rs v T a.
  Proof.
    revert R v. induction Rs as [|R' Rs IH]; intros R v.
    - exists R, v. apply chosen_here.
    - destruct v as [a|b].
      + exists R, a. apply chosen_first.
      + destruct (IH R' b) as (T & a & Hc). exists T, a. by apply chosen_next.
  Qed.

  (** Two values of one constructor are the values of one type, and they
      are equal where those values are. *)
  Lemma chosen_same R Rs v1 v2 :
    ctors_index R Rs v1 = ctors_index R Rs v2 →
    ∃ T a1 a2, chosen R Rs v1 T a1 ∧ chosen R Rs v2 T a2 ∧ (a1 = a2 → v1 = v2).
  Proof.
    revert R v1 v2. induction Rs as [|R' Rs IH]; intros R v1 v2 Hi.
    - exists R, v1, v2. split_and!; [apply chosen_here..|done].
    - destruct v1 as [a1|b1], v2 as [a2|b2]; simplify_eq/=.
      + exists R, a1, a2. split_and!; [apply chosen_first..|by intros ->].
      + destruct (IH R' b1 b2 Hi) as (T & c1 & c2 & H1 & H2 & Heq).
        exists T, c1, c2. split_and!; [by apply chosen_next..|].
        intros ->. by rewrite (Heq eq_refl).
  Qed.

  Lemma ctors_index_lt R Rs v : (ctors_index R Rs v < S (length Rs))%nat.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & [Hat]).
    apply lookup_lt_Some in Hat. simpl in Hat. lia.
  Qed.

  (** A layout of the chain of constructors holds no byte of its own. *)
  Lemma ctors_whole R Rs T :
    whole (ctors_layout R Rs) = true → T ∈ R :: Rs → whole (ty_layout T) = true.
  Proof.
    revert R. induction Rs as [|R' Rs IH]; intros R Hw HT; simpl in Hw.
    - by apply list_elem_of_singleton in HT as ->.
    - apply both_true in Hw as [HR Hw].
      apply elem_of_cons in HT as [->|HT]; [done|]. by apply (IH R').
  Qed.

  (** ** What every constructor has *)

  (** The largest alignment of the constructors, 1 with none, and the
      largest size. *)
  Definition ctors_align R Rs : nat := foldr Nat.max 1 (ty_align <$> R :: Rs).
  Definition ctors_max R Rs : nat := foldr Nat.max 0 (ty_size <$> R :: Rs).

  Lemma ctors_align_is_align R Rs : is_align (ctors_align R Rs).
  Proof.
    rewrite /ctors_align. generalize (R :: Rs). intros Ts.
    induction Ts as [|T Ts IH]; [apply is_align_1|].
    apply is_align_max; [apply ty_align_ok|done].
  Qed.

  Lemma ctors_align_le R Rs T : T ∈ R :: Rs → ty_align T ≤ ctors_align R Rs.
  Proof.
    rewrite /ctors_align. generalize (R :: Rs). intros Ts HT.
    induction Ts as [|T' Ts IH]; [by apply elem_of_nil in HT|].
    apply elem_of_cons in HT as [->|HT]; simpl; [apply Nat.le_max_l|].
    etrans; [by apply IH|apply Nat.le_max_r].
  Qed.

  Lemma ctors_align_divide R Rs T : T ∈ R :: Rs → (ty_align T | ctors_align R Rs).
  Proof.
    intros HT. apply is_align_divide; [apply ty_align_ok|apply ctors_align_is_align|].
    by apply ctors_align_le.
  Qed.

  Lemma ctors_max_le R Rs T : T ∈ R :: Rs → ty_size T ≤ ctors_max R Rs.
  Proof.
    rewrite /ctors_max. generalize (R :: Rs). intros Ts HT.
    induction Ts as [|T' Ts IH]; [by apply elem_of_nil in HT|].
    apply elem_of_cons in HT as [->|HT]; simpl; [apply Nat.le_max_l|].
    etrans; [by apply IH|apply Nat.le_max_r].
  Qed.

  (** ** Heights *)

  (** The heights of a constructor on [room] cells, its own and none past
      its end, and the largest of them at each cell. A cell keeps as many
      levels as the constructor that keeps the most there. *)
  Definition ctor_heights (room : nat) T : list nat :=
    ty_heights T ++ replicate (room - ty_size T) 0.

  Definition max_heights (room : nat) (Ts : list (type Σ)) : list nat :=
    foldr (λ T hs, max_marks (ctor_heights room T) hs) (replicate room 0) Ts.

  Lemma length_ctor_heights room T :
    ty_size T ≤ room → length (ctor_heights room T) = room.
  Proof. intros. rewrite /ctor_heights length_app length_replicate ty_heights_size. lia. Qed.

  Lemma length_max_heights room Ts :
    Forall (λ T, ty_size T ≤ room) Ts → length (max_heights room Ts) = room.
  Proof.
    induction 1 as [|T Ts HT _ IH]; simpl; [by rewrite length_replicate|].
    rewrite length_max_marks ?length_ctor_heights ?IH //.
  Qed.

  Lemma max_marks_ge_l xs ys : length xs = length ys → Forall2 le xs (max_marks xs ys).
  Proof.
    revert ys. induction xs as [|x xs IH]; intros [|y ys] Hl; simplify_eq/=; constructor;
      [lia|by apply IH].
  Qed.

  Lemma max_marks_ge_r xs ys : length xs = length ys → Forall2 le ys (max_marks xs ys).
  Proof.
    revert ys. induction xs as [|x xs IH]; intros [|y ys] Hl; simplify_eq/=; constructor;
      [lia|by apply IH].
  Qed.

  (** A constructor keeps no more levels at a cell than the type. *)
  Lemma max_heights_ge room Ts T :
    Forall (λ T, ty_size T ≤ room) Ts → T ∈ Ts →
    Forall2 le (ctor_heights room T) (max_heights room Ts).
  Proof.
    induction 1 as [|T' Ts HT' HTs IH]; intros HT; [by apply elem_of_nil in HT|].
    simpl. have Hl : length (ctor_heights room T') = length (max_heights room Ts).
    { rewrite length_ctor_heights // length_max_heights //. }
    apply elem_of_cons in HT as [->|HT]; [by apply max_marks_ge_l|].
    etrans; [by apply IH|by apply max_marks_ge_r].
  Qed.

  Lemma max_marks_zero xs ys :
    Forall (λ h, h = 0) xs → Forall (λ h, h = 0) ys → Forall (λ h, h = 0) (max_marks xs ys).
  Proof.
    intros Hx. revert ys. induction Hx as [|x xs -> _ IH]; intros ys Hy; [constructor|].
    destruct Hy as [|y ys -> Hy]; constructor; [done|by apply IH].
  Qed.

  (** Where every constructor keeps no level, neither does the type. *)
  Lemma max_heights_zero room Ts :
    Forall (λ T, Forall (λ h, h = 0) (ty_heights T)) Ts →
    Forall (λ h, h = 0) (max_heights room Ts).
  Proof.
    induction 1 as [|T Ts Hh _ IH]; simpl; [by apply Forall_replicate|].
    apply max_marks_zero; [|done]. apply Forall_app. split; [done|].
    by apply Forall_replicate.
  Qed.

  (** And where the type keeps no level, no constructor does. *)
  Lemma max_heights_zero_inv room Ts T :
    Forall (λ T, ty_size T ≤ room) Ts → T ∈ Ts →
    Forall (λ h, h = 0) (max_heights room Ts) → Forall (λ h, h = 0) (ty_heights T).
  Proof.
    intros HTs HT Hz. have Hle := max_heights_ge room Ts T HTs HT.
    apply Forall_lookup. intros i h Hi.
    have Hi' : ctor_heights room T !! i = Some h.
    { rewrite /ctor_heights lookup_app_l //. by eapply lookup_lt_Some. }
    destruct (Forall2_lookup_l _ _ _ _ _ Hle Hi') as (H & HH & Hle').
    eapply Forall_lookup in Hz; [|done]. lia.
  Qed.

  (** The levels of a cell, filled up with blank levels to the height [h]. *)
  Definition raise (gs : list (list erasure)) (hs : list nat) : list (list erasure) :=
    zip_with (λ g h, g ++ replicate (h - length g) blank) gs hs.

  Lemma raise_heights gs hs :
    Forall2 (λ g h, length g ≤ h) gs hs → length <$> raise gs hs = hs.
  Proof.
    induction 1 as [|g h gs hs Hgh _ IH]; [done|].
    change (raise (g :: gs) (h :: hs))
      with ((g ++ replicate (h - length g) blank) :: raise gs hs).
    rewrite fmap_cons IH length_app length_replicate. f_equal. lia.
  Qed.

  Lemma raise_inj gs1 gs2 hs :
    length <$> gs1 = length <$> gs2 → length gs1 = length hs →
    raise gs1 hs = raise gs2 hs → gs1 = gs2.
  Proof.
    revert gs2 hs. induction gs1 as [|g1 gs1 IH]; intros gs2 hs Hl Hn Hr.
    { by destruct gs2. }
    destruct gs2 as [|g2 gs2]; [done|]. destruct hs as [|h hs]; [done|].
    rewrite !fmap_cons in Hl. injection Hl as Hl1 Hl2. injection Hn as Hn.
    change (raise (?g :: ?gs) (?h :: ?hs))
      with ((g ++ replicate (h - length g) blank) :: raise gs hs) in Hr.
    injection Hr as Hr1 Hr2.
    rewrite Hl1 in Hr1. apply app_inv_tail in Hr1 as ->. f_equal. by eapply IH.
  Qed.

  (** * A type with a tag *)

  (** The tag shape of [lang.md] 5. The tag is [w] bytes at offset 0, and
      holds the number of the constructor; [w] is one of 1, 2, 4 and 8,
      the smallest that holds the number of the last constructor. Every
      constructor starts at one offset, the first after the tag that the
      largest alignment among them divides; the bytes between are padding.
      The alignment is the largest of the tag's and theirs, and the size is
      that offset plus the largest of their sizes, rounded up to the
      alignment. Past the end of a constructor, up to the size, is
      padding. The model asks of [w] that it is an alignment, and that its
      bytes hold the number of the last constructor. *)
  Definition tagged_start R Rs (w : nat) : nat := round_up w (ctors_align R Rs).
  Definition tagged_align R Rs (w : nat) : nat := w `max` ctors_align R Rs.
  Definition tagged_size R Rs (w : nat) : nat :=
    round_up (tagged_start R Rs w + ctors_max R Rs) (tagged_align R Rs w).
  Definition tagged_room R Rs (w : nat) : nat := tagged_size R Rs w - tagged_start R Rs w.

  Lemma tagged_align_is_align R Rs w : is_align w → is_align (tagged_align R Rs w).
  Proof. intros Hw. apply is_align_max; [done|apply ctors_align_is_align]. Qed.

  Lemma tagged_start_ge R Rs w : w ≤ tagged_start R Rs w.
  Proof.
    rewrite /tagged_start.
    destruct (round_up_spec w (ctors_align R Rs)) as [_ ?];
      [apply is_align_pos, ctors_align_is_align|lia].
  Qed.

  Lemma tagged_size_ge R Rs w : tagged_start R Rs w + ctors_max R Rs ≤ tagged_size R Rs w.
  Proof.
    rewrite /tagged_size /tagged_align.
    destruct (round_up_spec (tagged_start R Rs w + ctors_max R Rs) (w `max` ctors_align R Rs))
      as [_ ?]; [|lia].
    have := is_align_pos _ (ctors_align_is_align R Rs). lia.
  Qed.

  Lemma tagged_room_ge R Rs w T : T ∈ R :: Rs → ty_size T ≤ tagged_room R Rs w.
  Proof.
    intros HT. have := ctors_max_le R Rs T HT. have := tagged_size_ge R Rs w.
    rewrite /tagged_room. lia.
  Qed.

  Lemma tagged_rooms R Rs w : Forall (λ T, ty_size T ≤ tagged_room R Rs w) (R :: Rs).
  Proof. apply Forall_forall. intros T HT. by apply tagged_room_ge. Qed.

  Lemma tagged_size_room R Rs w : tagged_size R Rs w = tagged_start R Rs w + tagged_room R Rs w.
  Proof. have := tagged_size_ge R Rs w. rewrite /tagged_room. lia. Qed.

  (** The tag: the number of the constructor, in [w] bytes, lowest first. *)
  Definition tag_bytes (w i : nat) : list byte := num_bytes (Z.of_nat i) w.
  Definition tag_words (w i : nat) : list val := (λ b, LitV (byte_lit b)) <$> tag_bytes w i.

  Lemma length_tag_bytes w i : length (tag_bytes w i) = w.
  Proof. apply num_bytes_length. Qed.
  Lemma length_tag_words w i : length (tag_words w i) = w.
  Proof. by rewrite /tag_words length_fmap length_tag_bytes. Qed.

  Lemma tag_bytes_ok w i : Forall byte_ok (tag_bytes w i).
  Proof. apply num_bytes_ok. Qed.

  (** The tag is the [digits] of the layout of the checker. *)
  Lemma tag_bytes_digits w i : tag_bytes w i = digits i w.
  Proof. by rewrite digits_byte_of. Qed.

  Local Instance byte_words_inj : Inj (=) (=) (λ b, LitV (byte_lit b)).
  Proof. intros ?? [= ?%(inj byte_lit)]. done. Qed.

  (** Two tags of numbers below [2^(8 w)] are one where their numbers are. *)
  Lemma tag_bytes_inj w i j :
    (Z.of_nat i < 256 ^ Z.of_nat w)%Z → (Z.of_nat j < 256 ^ Z.of_nat w)%Z →
    tag_bytes w i = tag_bytes w j → i = j.
  Proof.
    intros Hi Hj Heq. apply Nat2Z.inj.
    apply (num_bytes_inj false w); [rewrite /in_width /=; lia..|done].
  Qed.

  Lemma tag_words_inj w i j :
    (Z.of_nat i < 256 ^ Z.of_nat w)%Z → (Z.of_nat j < 256 ^ Z.of_nat w)%Z →
    tag_words w i = tag_words w j → i = j.
  Proof. intros Hi Hj Heq%(inj (fmap _)). by eapply tag_bytes_inj. Qed.

  (** The words of the tag read back as its number. *)
  Lemma tag_decode w i :
    (Z.of_nat i < 256 ^ Z.of_nat w)%Z →
    (vals_to_bytes (tag_words w i) ≫= num_decode false w) = Some (Z.of_nat i).
  Proof.
    intros Hi. rewrite /tag_words vals_bytes /=. apply num_decode_bytes.
    rewrite /in_width /=. lia.
  Qed.

  (** The readings of a value of a type with a tag. *)
  Definition tagged_rep R Rs (w : nat) (v : ctors_car R Rs) q ws : vProp Σ :=
    (∃ ws1 ws2 ws3,
      ⌜ws = tag_words w (ctors_index R Rs v) ++ ws1 ++ ws2 ++ ws3 ∧
       length ws1 = tagged_start R Rs w - w ∧
       length ws3 = tagged_room R Rs w - ctors_size R Rs v⌝ ∗
      ctors_rep R Rs v q ws2 ∗ ⌜Forall is_byte_val ws⌝)%I.

  Definition tagged_fill R Rs (w : nat) (v : ctors_car R Rs) : list nat :=
    replicate w 0 ++ replicate (tagged_start R Rs w - w) 1 ++ ctors_fill R Rs v ++
    replicate (tagged_room R Rs w - ctors_size R Rs v) 1.

  Definition tagged_bytes R Rs (w : nat) (v : ctors_car R Rs) : list (option byte) :=
    (Some <$> tag_bytes w (ctors_index R Rs v)) ++ replicate (tagged_start R Rs w - w) None ++
    ctors_bytes R Rs v ++ replicate (tagged_room R Rs w - ctors_size R Rs v) None.

  (** The type keeps a level of its own on each cell, which holds the value
      as an erased value, where a constructor is not fixed. *)
  Definition tagged_fixed R Rs : bool := forallb ty_fixed (R :: Rs).

  Definition tagged_code R Rs (v : ctors_car R Rs) : erasure :=
    GenNode (ctors_index R Rs v) [ctors_code R Rs v].

  Definition tagged_base_heights R Rs (w : nat) : list nat :=
    replicate (tagged_start R Rs w) 0 ++ max_heights (tagged_room R Rs w) (R :: Rs).

  Definition tagged_base_ghost R Rs (w : nat) (v : ctors_car R Rs) : list (list erasure) :=
    replicate (tagged_start R Rs w) [] ++
    raise (ctors_ghost R Rs v ++ replicate (tagged_room R Rs w - ctors_size R Rs v) [])
      (max_heights (tagged_room R Rs w) (R :: Rs)).

  Definition tagged_heights R Rs (w : nat) : list nat :=
    if tagged_fixed R Rs then tagged_base_heights R Rs w else S <$> tagged_base_heights R Rs w.

  Definition tagged_ghost R Rs (w : nat) (v : ctors_car R Rs) : list (list erasure) :=
    if tagged_fixed R Rs then tagged_base_ghost R Rs w v
    else tops (tagged_code R Rs v) (tagged_base_ghost R Rs w v).

  Definition tagged_decode R Rs (w : nat) (ws : list val) : option (ctors_car R Rs) :=
    z ← vals_to_bytes (take w ws) ≫= num_decode false w;
    ctors_decode R Rs (Z.to_nat z) (drop (tagged_start R Rs w) ws).

  Definition tagged_layout R Rs (w : nat) : Layout :=
    Tagged (ctors_layout R Rs) w (tagged_start R Rs w) (tagged_size R Rs w) (tagged_align R Rs w).

  (** ** Each reading at the constructor of the value *)

  Lemma tagged_rep_chosen R Rs w v T a q ws :
    chosen R Rs v T a →
    tagged_rep R Rs w v q ws ⊣⊢
    ∃ ws1 ws2 ws3,
      ⌜ws = tag_words w (ctors_index R Rs v) ++ ws1 ++ ws2 ++ ws3 ∧
       length ws1 = tagged_start R Rs w - w ∧
       length ws3 = tagged_room R Rs w - ty_size T⌝ ∗
      ty_rep T a q ws2 ∗ ⌜Forall is_byte_val ws⌝.
  Proof.
    intros Hc. rewrite /tagged_rep (chosen_size _ _ _ _ _ Hc).
    iSplit; iIntros "(%ws1 & %ws2 & %ws3 & Hp & H & Hb)";
      iExists ws1, ws2, ws3; iFrame "Hp Hb"; by iApply (chosen_rep _ _ _ _ _ Hc).
  Qed.

  Lemma tagged_rep_size R Rs w v q ws :
    tagged_rep R Rs w v q ws ⊢ ⌜length ws = tagged_size R Rs w⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & [-> [%H1 %H3]] & H & _)".
    iDestruct (ty_rep_size with "H") as %H2. iPureIntro.
    have := tagged_room_ge R Rs w T (chosen_in _ _ _ _ _ Hc).
    have := tagged_start_ge R Rs w. have := tagged_size_room R Rs w.
    rewrite !length_app length_tag_words. lia.
  Qed.

  Lemma tagged_fill_size R Rs w v q ws :
    tagged_rep R Rs w v q ws ⊢ ⌜length (tagged_fill R Rs w v) = tagged_size R Rs w⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & _ & H & _)".
    iDestruct (ty_fill_size with "H") as %H2. iPureIntro.
    have := tagged_room_ge R Rs w T (chosen_in _ _ _ _ _ Hc).
    have := tagged_start_ge R Rs w. have := tagged_size_room R Rs w.
    rewrite /tagged_fill (chosen_fill _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc)
      !length_app !length_replicate. lia.
  Qed.

  Lemma length_tagged_base_heights R Rs w :
    length (tagged_base_heights R Rs w) = tagged_size R Rs w.
  Proof.
    rewrite /tagged_base_heights length_app length_replicate length_max_heights;
      [|apply tagged_rooms]. by rewrite tagged_size_room.
  Qed.

  Lemma tagged_heights_size R Rs w : length (tagged_heights R Rs w) = tagged_size R Rs w.
  Proof.
    rewrite /tagged_heights. destruct (tagged_fixed R Rs);
      by rewrite ?length_fmap length_tagged_base_heights.
  Qed.

  (** The levels of the cells of a constructor, with blank levels up to the
      heights of the type, keep the heights of the type. *)
  Lemma tagged_base_ghost_heights R Rs w v T a q ws :
    chosen R Rs v T a → ty_rep T a q ws ⊢
    ⌜length <$> tagged_base_ghost R Rs w v = tagged_base_heights R Rs w⌝.
  Proof.
    intros Hc. iIntros "H". iDestruct (ty_ghost_heights with "H") as %Hg. iPureIntro.
    have HT := chosen_in _ _ _ _ _ Hc.
    rewrite /tagged_base_ghost /tagged_base_heights fmap_app fmap_replicate.
    f_equal. apply raise_heights.
    rewrite (chosen_ghost _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc).
    have Hle := max_heights_ge (tagged_room R Rs w) (R :: Rs) T (tagged_rooms R Rs w) HT.
    rewrite /ctor_heights -Hg in Hle.
    apply Forall2_fmap_l. by rewrite fmap_app fmap_replicate.
  Qed.

  Lemma tagged_ghost_heights R Rs w v q ws :
    tagged_rep R Rs w v q ws ⊢ ⌜length <$> tagged_ghost R Rs w v = tagged_heights R Rs w⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & _ & H & _)".
    iDestruct (tagged_base_ghost_heights with "H") as %Hg; [done|]. iPureIntro.
    rewrite /tagged_ghost /tagged_heights. destruct (tagged_fixed R Rs); [done|].
    by rewrite tops_heights Hg.
  Qed.

  Lemma tagged_fixed_in R Rs T :
    tagged_fixed R Rs = true → T ∈ R :: Rs → ty_fixed T = true.
  Proof. rewrite /tagged_fixed forallb_forall. intros H HT. apply H. by apply list_elem_of_In. Qed.

  Lemma tagged_index_bound R Rs w v :
    (Z.of_nat (length Rs) < 256 ^ Z.of_nat w)%Z →
    (Z.of_nat (ctors_index R Rs v) < 256 ^ Z.of_nat w)%Z.
  Proof. have := ctors_index_lt R Rs v. lia. Qed.

  (** The levels of a constructor are read back from the levels of the
      type, where the two values keep as many at each cell. *)
  Lemma tagged_base_ghost_inj R Rs w v1 v2 T a1 a2 :
    chosen R Rs v1 T a1 → chosen R Rs v2 T a2 →
    length <$> ty_ghost T a1 = ty_heights T → length <$> ty_ghost T a2 = ty_heights T →
    tagged_base_ghost R Rs w v1 = tagged_base_ghost R Rs w v2 → ty_ghost T a1 = ty_ghost T a2.
  Proof.
    intros Hc1 Hc2 Hg1 Hg2 Heq.
    rewrite /tagged_base_ghost (chosen_ghost _ _ _ _ _ Hc1) (chosen_ghost _ _ _ _ _ Hc2)
      (chosen_size _ _ _ _ _ Hc1) (chosen_size _ _ _ _ _ Hc2) in Heq.
    apply app_inv_head in Heq. apply raise_inj in Heq.
    - by apply app_inv_tail in Heq.
    - by rewrite !fmap_app Hg1 Hg2.
    - have HT := chosen_in _ _ _ _ _ Hc1.
      rewrite length_app length_replicate length_max_heights; [|apply tagged_rooms].
      rewrite -(length_fmap length) Hg1 ty_heights_size.
      have := tagged_room_ge R Rs w T HT. lia.
  Qed.

  Lemma tagged_agree R Rs w v1 v2 q1 q2 ws :
    0 < w → (Z.of_nat (length Rs) < 256 ^ Z.of_nat w)%Z →
    tagged_rep R Rs w v1 q1 ws -∗ tagged_rep R Rs w v2 q2 ws -∗
    ⌜tagged_fill R Rs w v1 = tagged_fill R Rs w v2 →
     tagged_ghost R Rs w v1 = tagged_ghost R Rs w v2 →
     (tagged_size R Rs w = O → tagged_code R Rs v1 = tagged_code R Rs v2) → v1 = v2⌝.
  Proof.
    iIntros (Hw Hn) "H1 H2".
    iDestruct "H1" as (ws1 ws2 ws3) "([-> [%H1 %H3]] & R1 & _)".
    iDestruct "H2" as (ws1' ws2' ws3') "([%Heq [%H1' %H3']] & R2 & _)".
    assert (ctors_index R Rs v1 = ctors_index R Rs v2) as Hidx.
    { apply app_inj_1 in Heq as [Ht _]; [|by rewrite !length_tag_words].
      apply tag_words_inj in Ht; [done|by apply tagged_index_bound..]. }
    destruct (chosen_same R Rs v1 v2 Hidx) as (T & a1 & a2 & Hc1 & Hc2 & Hv).
    rewrite (chosen_rep _ _ _ _ _ Hc1) (chosen_rep _ _ _ _ _ Hc2).
    rewrite (chosen_size _ _ _ _ _ Hc1) in H3. rewrite (chosen_size _ _ _ _ _ Hc2) in H3'.
    rewrite Hidx in Heq. apply app_inv_head in Heq.
    apply app_inj_1 in Heq as [<- Heq]; [|lia].
    iDestruct (ty_rep_size with "R1") as %Hs1. iDestruct (ty_rep_size with "R2") as %Hs2.
    apply app_inj_1 in Heq as [<- <-]; [|lia].
    iDestruct (ty_agree with "R1 R2") as %Ha.
    iDestruct (ty_fill_size with "R1") as %Hf1. iDestruct (ty_fill_size with "R2") as %Hf2.
    iDestruct (ty_ghost_heights with "R1") as %Hg1.
    iDestruct (ty_ghost_heights with "R2") as %Hg2.
    iDestruct (ty_fixed_code with "R1 R2") as %Hcode.
    iPureIntro. intros Hfill Hghost _. apply Hv, Ha.
    - rewrite /tagged_fill (chosen_fill _ _ _ _ _ Hc1) (chosen_fill _ _ _ _ _ Hc2)
        (chosen_size _ _ _ _ _ Hc1) (chosen_size _ _ _ _ _ Hc2) in Hfill.
      do 2 apply app_inv_head in Hfill. apply app_inj_1 in Hfill as [? _]; [done|lia].
    - rewrite /tagged_ghost in Hghost. destruct (tagged_fixed R Rs).
      + by eapply tagged_base_ghost_inj.
      + apply tops_inj in Hghost as [Hb _]. by eapply tagged_base_ghost_inj.
    - intros HT0. rewrite /tagged_ghost in Hghost.
      destruct (tagged_fixed R Rs) eqn:Hfx.
      + apply Hcode; [|done]. by eapply tagged_fixed_in, chosen_in.
      + apply tops_inj in Hghost as [_ Ht].
        assert (tagged_base_ghost R Rs w v1 ≠ []) as Hne.
        { intros Hnil. have := tagged_start_ge R Rs w.
          rewrite /tagged_base_ghost in Hnil. destruct (tagged_start R Rs w); [lia|done]. }
        specialize (Ht Hne). rewrite /tagged_code in Ht. simplify_eq.
        by rewrite -(chosen_code _ _ _ _ _ Hc1) -(chosen_code _ _ _ _ _ Hc2).
  Qed.

  Lemma tagged_join R Rs w v p q ws :
    tagged_rep R Rs w v p ws -∗ tagged_rep R Rs w v q ws -∗ tagged_rep R Rs w v (p + q) ws.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite !tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & [-> [%H1 %H3]] & R1 & %Hb)
             (%ws1' & %ws2' & %ws3' & [%Heq [%H1' %H3']] & R2 & _)".
    apply app_inv_head in Heq. apply app_inj_1 in Heq as [<- Heq]; [|lia].
    iDestruct (ty_rep_size with "R1") as %Hs1. iDestruct (ty_rep_size with "R2") as %Hs2.
    apply app_inj_1 in Heq as [<- <-]; [|lia].
    iExists ws1, ws2, ws3. iSplit; [done|]. iSplit; [|done].
    iApply (ty_join with "R1 R2").
  Qed.

  Definition tagged_wf R Rs (v : ctors_car R Rs) : Prop := ctors_wf R Rs v.
  Definition tagged_filled R Rs (v : ctors_car R Rs) : Prop := ctors_filled R Rs v.

  Lemma zeros_replicate (hs : list nat) :
    Forall (λ h, h = 0) hs → hs = replicate (length hs) 0.
  Proof. induction 1 as [|h hs -> _ IH]; [done|]. by rewrite /= -IH. Qed.

  Lemma tagged_wf_bytes R Rs w v :
    tagged_wf R Rs v → length (tagged_bytes R Rs w v) = tagged_size R Rs w.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /tagged_wf /tagged_bytes (chosen_wf _ _ _ _ _ Hc) (chosen_bytes _ _ _ _ _ Hc)
      (chosen_size _ _ _ _ _ Hc).
    intros Hw. have := ty_wf_bytes T a Hw. have := tagged_room_ge R Rs w T (chosen_in _ _ _ _ _ Hc).
    have := tagged_start_ge R Rs w. have := tagged_size_room R Rs w.
    rewrite !length_app !length_replicate length_fmap length_tag_bytes. lia.
  Qed.

  Lemma tagged_rep_wf R Rs w v q ws : tagged_rep R Rs w v q ws ⊢ ⌜tagged_wf R Rs v⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & _ & H & _)". iDestruct (ty_rep_wf with "H") as %Hw.
    iPureIntro. by rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc).
  Qed.

  Lemma tagged_filled_fill R Rs w v :
    tagged_filled R Rs v → tagged_fill R Rs w v = byte_mark <$> tagged_bytes R Rs w v.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /tagged_filled /tagged_fill /tagged_bytes (chosen_filled _ _ _ _ _ Hc)
      (chosen_fill _ _ _ _ _ Hc) (chosen_bytes _ _ _ _ _ Hc). intros Hf.
    rewrite !fmap_app byte_mark_some length_tag_bytes !byte_mark_none.
    by rewrite (ty_filled_fill T a Hf).
  Qed.

  (** The words of a value hold the bytes it defines, given those of its
      constructor. *)
  Lemma tagged_bytes_held R Rs w v T a ws1 ws2 ws3 :
    chosen R Rs v T a →
    length ws1 = tagged_start R Rs w - w → length ws3 = tagged_room R Rs w - ty_size T →
    bytes_held (ty_bytes T a) ws2 →
    bytes_held (tagged_bytes R Rs w v) (tag_words w (ctors_index R Rs v) ++ ws1 ++ ws2 ++ ws3).
  Proof.
    intros Hc H1 H3 H2. rewrite /tagged_bytes (chosen_bytes _ _ _ _ _ Hc)
      (chosen_size _ _ _ _ _ Hc).
    apply bytes_held_app; [apply bytes_held_some, tag_bytes_ok|].
    apply bytes_held_app; [by apply bytes_held_none|].
    apply bytes_held_app; [done|by apply bytes_held_none].
  Qed.

  Lemma tagged_filled_rep R Rs w v q ws :
    tagged_rep R Rs w v q ws ⊢
    ⌜tagged_filled R Rs v → bytes_held (tagged_bytes R Rs w v) ws⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & [-> [%H1 %H3]] & H & _)".
    iDestruct (ty_filled_rep with "H") as %Hf. iPureIntro.
    rewrite /tagged_filled (chosen_filled _ _ _ _ _ Hc). intros HF.
    apply (tagged_bytes_held _ _ _ _ T a); auto.
  Qed.

  Lemma tagged_rep_bytes R Rs w v q ws :
    tagged_rep R Rs w v q ws ⊢ ⌜bytes_held (tagged_bytes R Rs w v) ws⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & [-> [%H1 %H3]] & H & _)".
    iDestruct (ty_rep_bytes with "H") as %Hb. iPureIntro.
    by apply (tagged_bytes_held _ _ _ _ T a).
  Qed.

  Lemma tagged_rep_byte R Rs w v q ws : tagged_rep R Rs w v q ws ⊢ ⌜Forall is_byte_val ws⌝.
  Proof. iIntros "(%ws1 & %ws2 & %ws3 & _ & _ & $)". Qed.

  Lemma tagged_fill_mark R Rs w v q ws :
    0 < w → tagged_rep R Rs w v q ws ⊢
    ⌜(0 < tagged_size R Rs w)%nat →
     ∀ k : nat, tagged_fill R Rs w v ≠ plus k <$> replicate (tagged_size R Rs w) 1⌝.
  Proof.
    iIntros (Hw) "_ !%". intros Hs k Heq. rewrite /tagged_fill in Heq.
    destruct w as [|w]; [lia|]. destruct (tagged_size R Rs (S w)) as [|n]; [lia|].
    simpl in Heq. injection Heq. lia.
  Qed.

  (** Where the type keeps no level, every constructor is fixed and keeps
      none. *)
  Lemma tagged_heights_zero R Rs w :
    0 < w → Forall (λ h, h = 0) (tagged_heights R Rs w) →
    tagged_fixed R Rs = true ∧
    ∀ T, T ∈ R :: Rs → Forall (λ h, h = 0) (ty_heights T).
  Proof.
    intros Hw Hz. assert (tagged_fixed R Rs = true) as Hfx.
    { rewrite /tagged_heights in Hz. destruct (tagged_fixed R Rs); [done|].
      have := length_tagged_base_heights R Rs w. have := tagged_start_ge R Rs w.
      have := tagged_size_ge R Rs w.
      destruct (tagged_base_heights R Rs w); simpl; [lia|]. intros _ _ _.
      apply Forall_cons in Hz as [? _]. lia. }
    split; [done|]. intros T HT.
    rewrite /tagged_heights Hfx /tagged_base_heights in Hz.
    apply Forall_app in Hz as [_ Hz].
    by apply (max_heights_zero_inv (tagged_room R Rs w) (R :: Rs)); [apply tagged_rooms|..].
  Qed.

  Lemma tagged_decode_rep R Rs w v q ws :
    0 < w → (Z.of_nat (length Rs) < 256 ^ Z.of_nat w)%Z →
    tagged_rep R Rs w v q ws ⊢
    ⌜tagged_filled R Rs v → Forall (λ h, h = O) (tagged_heights R Rs w) →
     (tagged_size R Rs w = O → tagged_fixed R Rs = true) →
     tagged_decode R Rs w ws = Some v⌝.
  Proof.
    intros Hw Hn. destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & [-> [%H1 %H3]] & H & _)".
    iDestruct (ty_decode_rep with "H") as %Hd. iDestruct (ty_rep_size with "H") as %Hs.
    iPureIntro. intros Hf Hz _.
    destruct (tagged_heights_zero R Rs w Hw Hz) as [Hfx HTz].
    have HT := chosen_in _ _ _ _ _ Hc.
    rewrite /tagged_decode take_app_length' ?length_tag_words //.
    rewrite tag_decode; [|by apply tagged_index_bound]. simpl. rewrite Nat2Z.id.
    have := tagged_start_ge R Rs w. intros Hst.
    rewrite app_assoc drop_app_length'; [|rewrite length_app length_tag_words H1; lia].
    apply (chosen_decode _ _ _ _ _ Hc). rewrite take_app_length' //.
    apply Hd.
    - by rewrite -(chosen_filled _ _ _ _ _ Hc).
    - by apply HTz.
    - intros _. by apply (tagged_fixed_in R Rs).
  Qed.

  Lemma tagged_bytes_known R Rs w v1 v2 :
    0 < w → (Z.of_nat (length Rs) < 256 ^ Z.of_nat w)%Z →
    tagged_wf R Rs v1 → tagged_wf R Rs v2 → tagged_filled R Rs v1 → tagged_filled R Rs v2 →
    tagged_heights R Rs w = replicate (tagged_size R Rs w) 0 →
    bytes_below (tagged_bytes R Rs w v1) (tagged_bytes R Rs w v2) → v1 = v2.
  Proof.
    intros Hw Hn W1 W2 F1 F2 Hh Hb.
    destruct (tagged_heights_zero R Rs w Hw) as [Hfx HTz].
    { rewrite Hh. by apply Forall_replicate. }
    rewrite /tagged_bytes in Hb.
    apply bytes_below_app in Hb as [Ht Hb]; [|by rewrite !length_fmap ?length_tag_bytes].
    apply bytes_below_some, tag_bytes_inj in Ht; [|by apply tagged_index_bound..].
    destruct (chosen_same R Rs v1 v2 Ht) as (T & a1 & a2 & Hc1 & Hc2 & Hv).
    have HT := chosen_in _ _ _ _ _ Hc1.
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc1) in W1.
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc2) in W2.
    rewrite /tagged_filled (chosen_filled _ _ _ _ _ Hc1) in F1.
    rewrite /tagged_filled (chosen_filled _ _ _ _ _ Hc2) in F2.
    rewrite (chosen_bytes _ _ _ _ _ Hc1) (chosen_bytes _ _ _ _ _ Hc2)
      (chosen_size _ _ _ _ _ Hc1) (chosen_size _ _ _ _ _ Hc2) in Hb.
    apply bytes_below_app in Hb as [_ Hb]; [|by rewrite !length_replicate].
    apply bytes_below_app in Hb as [Hb _]; [|by rewrite !ty_wf_bytes].
    apply Hv. apply (ty_bytes_known T a1 a2); try done.
    - rewrite -ty_heights_size. by apply zeros_replicate, HTz.
    - intros _. by apply (tagged_fixed_in R Rs).
  Qed.

  (** ** The view of a value through its layout *)

  (** A part with a size whose parts lie apart in its own size lies apart in
      any room that holds it. *)
  Lemma apart_in_room layout (value : Rep layout) room :
    sized layout = true → apart_in layout value 0 (size_of layout) = true →
    size_of layout ≤ room → apart_in layout value 0 room = true.
  Proof.
    destruct layout; cbn [sized apart_in size_of]; intros Hs Ha Hr; try done;
      rewrite ?both_true ?at_most_le in Ha |- *;
      repeat match goal with H : _ ∧ _ |- _ => destruct H end;
      rewrite ?both_true ?at_most_le; naive_solver lia.
  Qed.

  Lemma tagged_view_bytes R Rs w v :
    tagged_wf R Rs v →
    fit (tagged_size R Rs w) (serialize (tagged_layout R Rs w) (ctors_view R Rs v) 0) =
    tagged_bytes R Rs w v.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). intros W.
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    rewrite /tagged_layout. cbn [serialize]. rewrite fit_fit; [|done].
    rewrite (chosen_choice _ _ _ _ _ Hc) (chosen_serialize _ _ _ _ _ Hc)
      ty_view_serialize // contents_fmap -tag_bytes_digits.
    have := tagged_start_ge R Rs w. have := tagged_room_ge R Rs w T (chosen_in _ _ _ _ _ Hc).
    have := tagged_size_room R Rs w. have := ty_wf_bytes T a W. intros Hl ? ? ?.
    rewrite (fit_pad (tagged_start R Rs w)); [|rewrite length_fmap length_tag_bytes; lia].
    rewrite fit_pad; last first.
    { rewrite !length_app length_fmap length_tag_bytes length_replicate. lia. }
    rewrite /tagged_bytes (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc)
      length_fmap length_tag_bytes -!app_assoc. f_equal. f_equal. f_equal. f_equal.
    rewrite !length_app length_fmap length_tag_bytes length_replicate Hl. lia.
  Qed.

  Lemma tagged_view_apart R Rs w v :
    tagged_wf R Rs v → whole (tagged_layout R Rs w) = true →
    laid_apart (tagged_layout R Rs w) (ctors_view R Rs v) = true.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). intros W Hw.
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    have HT := chosen_in _ _ _ _ _ Hc. cbn [whole tagged_layout] in Hw.
    have HwT := ctors_whole R Rs T Hw HT.
    rewrite /laid_apart /tagged_layout. cbn [apart_in size_of].
    have := tagged_start_ge R Rs w. have := tagged_size_ge R Rs w.
    have := tagged_room_ge R Rs w T HT. rewrite /tagged_room. intros ???.
    rewrite !both_true !at_most_le ?equal_eq. split_and!; try done; try lia.
    rewrite (chosen_apart _ _ _ _ _ Hc). apply apart_in_room.
    - apply ty_layout_sized.
    - by apply ty_view_apart.
    - rewrite ty_layout_size. lia.
  Qed.

  Lemma tagged_view_reads R Rs w v bs (at' : nat) :
    tagged_wf R Rs v → Reads (tagged_layout R Rs w) (ctors_view R Rs v) bs at' →
    bytes_read (tagged_bytes R Rs w v) (drop at' bs).
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). intros W [Ht Hr].
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    rewrite (chosen_reads _ _ _ _ _ Hc) in Hr.
    rewrite (chosen_choice _ _ _ _ _ Hc) contents_fmap -tag_bytes_digits in Ht.
    have HrT := ty_view_reads T a bs _ W Hr.
    have Hst := tagged_start_ge R Rs w.
    rewrite /tagged_bytes (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc).
    apply bytes_read_app; [by eapply bytes_read_take|].
    rewrite length_fmap length_tag_bytes.
    apply bytes_read_app; [apply bytes_read_none|].
    rewrite length_replicate drop_drop.
    apply bytes_read_app; [|apply bytes_read_none].
    rewrite ?drop_drop.
    by replace (at' + (w + (tagged_start R Rs w - w)))%nat with (at' + tagged_start R Rs w)%nat
      by lia.
  Qed.

  Lemma tagged_whole_fixed R Rs w :
    whole (tagged_layout R Rs w) = true → tagged_fixed R Rs = true.
  Proof.
    intros Hw. rewrite /tagged_fixed forallb_forall. intros T HT%list_elem_of_In.
    by apply ty_whole_fixed, (ctors_whole R Rs).
  Qed.

  Lemma tagged_whole_heights R Rs w :
    whole (tagged_layout R Rs w) = true →
    tagged_heights R Rs w = replicate (tagged_size R Rs w) 0.
  Proof.
    intros Hw. rewrite -tagged_heights_size. apply zeros_replicate.
    rewrite /tagged_heights (tagged_whole_fixed R Rs w) // /tagged_base_heights.
    apply Forall_app. split; [by apply Forall_replicate|].
    apply max_heights_zero. apply Forall_forall. intros T HT.
    rewrite ty_whole_heights; [by apply Forall_replicate|by apply (ctors_whole R Rs)].
  Qed.

  Lemma tagged_whole_rep R Rs w v q ws :
    whole (tagged_layout R Rs w) = true → tagged_wf R Rs v → tagged_filled R Rs v →
    bytes_held (tagged_bytes R Rs w v) ws → Forall is_byte_val ws →
    ⊢ tagged_rep R Rs w v q ws.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). intros Hw W F Hb Hbyte.
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    rewrite /tagged_filled (chosen_filled _ _ _ _ _ Hc) in F.
    have HwT := ctors_whole R Rs T Hw (chosen_in _ _ _ _ _ Hc).
    rewrite /tagged_bytes (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc) in Hb.
    apply Forall2_app_inv_l in Hb as (wt & wr & Ht & Hb & ->).
    apply Forall2_app_inv_l in Hb as (ws1 & wr' & H1 & Hb & ->).
    apply Forall2_app_inv_l in Hb as (ws2 & ws3 & H2 & H3 & ->).
    apply bytes_held_some_inv in Ht as ->.
    have Hall := Hbyte.
    apply Forall_app in Hbyte as [_ Hbyte]. apply Forall_app in Hbyte as [_ Hbyte].
    apply Forall_app in Hbyte as [Hb2 _].
    rewrite tagged_rep_chosen //. iExists ws1, ws2, ws3. iSplit.
    { iPureIntro. split_and!; [done|..].
      - apply Forall2_length in H1. by rewrite length_replicate in H1.
      - apply Forall2_length in H3. by rewrite length_replicate in H3. }
    iSplit; [by iApply ty_whole_rep|by iPureIntro].
  Qed.


  (** [Tagged] of the checker's layout: the tag of [w] bytes, then the
      records of the constructors at [tagged_start]. [w] is an alignment,
      one of 1, 2, 4 and 8 in [lang.md] 5, and its bytes hold the number of
      the last constructor. *)
  Program Definition tagged R Rs (w : nat) (Hw : is_align w)
      (Hn : (Z.of_nat (length Rs) < 256 ^ Z.of_nat w)%Z) : type Σ := {|
    ty_car := ctors_car R Rs;
    ty_size := tagged_size R Rs w;
    ty_rep := tagged_rep R Rs w;
    ty_fill := tagged_fill R Rs w;
    ty_empty := replicate (tagged_size R Rs w) 1;
    ty_heights := tagged_heights R Rs w;
    ty_ghost := tagged_ghost R Rs w;
    ty_code := tagged_code R Rs;
    ty_align := tagged_align R Rs w;
    ty_bytes := tagged_bytes R Rs w;
    ty_filled := tagged_filled R Rs;
    ty_fixed := tagged_fixed R Rs;
    ty_wf := tagged_wf R Rs;
    ty_decode := tagged_decode R Rs w;
    ty_layout := tagged_layout R Rs w;
    ty_view := ctors_view R Rs;
    ty_erased := false;
  |}.
  Next Obligation. intros. apply tagged_rep_size. Qed.
  Next Obligation. intros. apply tagged_fill_size. Qed.
  Next Obligation. intros. apply length_replicate. Qed.
  Next Obligation. intros. apply tagged_heights_size. Qed.
  Next Obligation. intros. apply tagged_ghost_heights. Qed.
  Next Obligation. intros. by apply tagged_fill_mark, is_align_pos. Qed.
  Next Obligation. intros. by apply tagged_agree; [apply is_align_pos|]. Qed.
  Next Obligation. intros. apply tagged_join. Qed.
  Next Obligation. intros. by apply tagged_align_is_align. Qed.
  Next Obligation.
    intros. by apply round_up_spec, is_align_pos, tagged_align_is_align.
  Qed.
  Next Obligation. intros. by apply tagged_wf_bytes. Qed.
  Next Obligation. intros. apply tagged_rep_wf. Qed.
  Next Obligation. intros. by apply tagged_filled_fill. Qed.
  Next Obligation. intros. apply tagged_filled_rep. Qed.
  Next Obligation.
    iIntros (R Rs w Hw Hn v1 v2 q1 q2 ws1 ws2) "H1 _".
    iDestruct (tagged_rep_size with "H1") as %Hs. pose proof (is_align_pos w Hw).
    iPureIntro. intros _ Hz. have := tagged_start_ge R Rs w. have := tagged_size_ge R Rs w. lia.
  Qed.
  Next Obligation. intros. by apply tagged_decode_rep; [apply is_align_pos|]. Qed.
  Next Obligation. intros. apply tagged_rep_bytes. Qed.
  Next Obligation. intros. by eapply tagged_bytes_known; [apply is_align_pos|..]. Qed.
  Next Obligation. intros. apply tagged_rep_byte. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. by intros ????? [=]. Qed.
  Next Obligation.
    intros R Rs w Hw Hn v W F. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    rewrite /tagged_filled (chosen_filled _ _ _ _ _ Hc) in F.
    cbn [FilledRep tagged_layout]. rewrite (chosen_filled_rep _ _ _ _ _ Hc).
    by apply ty_view_filled.
  Qed.
  Next Obligation.
    intros R Rs w Hw Hn v W F. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    rewrite /tagged_filled (chosen_filled _ _ _ _ _ Hc).
    cbn [FilledRep tagged_layout] in F. rewrite (chosen_filled_rep _ _ _ _ _ Hc) in F.
    by apply ty_filled_view.
  Qed.
  Next Obligation.
    intros R Rs w Hw Hn v W. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    cbn [BoundedRep tagged_layout]. rewrite (chosen_bounded _ _ _ _ _ Hc).
    by apply ty_view_bounded.
  Qed.
  Next Obligation. intros. by apply tagged_view_bytes. Qed.
  Next Obligation. intros. by apply tagged_view_apart. Qed.
  Next Obligation. intros. by eapply tagged_view_reads. Qed.
  Next Obligation. intros. by apply tagged_whole_heights. Qed.
  Next Obligation. intros R Rs w Hw Hn. by apply tagged_whole_fixed. Qed.
  Next Obligation. intros. by iApply tagged_whole_rep. Qed.
  Next Obligation. by intros ?????? [=]. Qed.
  Next Obligation. by intros ?????? [=]. Qed.
  Next Obligation.
    intros R Rs w Hw Hn v q ws. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /= tagged_rep_chosen //. apply _.
  Qed.

  (** Where its constructors are records, the layout of a type with a tag is
      the one [layout(T)] computes: [Tagged] of their records, at the offset,
      the size and the alignment of [lang.md] 5 over the sizes and the
      alignments of their fields. *)
  Lemma record_size_struct Ts : ty_size (record Ts) = struct_size (layout Ts).
  Proof.
    have H := fields_size_end (record_align Ts) 0 Ts. rewrite /struct_size. simpl.
    rewrite -H. lia.
  Qed.

  Lemma tagged_records_layout Ts Tss w :
    tagged_layout (record Ts) (record <$> Tss) w =
    Tagged (ctors_layout (record Ts) (record <$> Tss)) w
      (tag_offset w (layout <$> Ts :: Tss)) (tag_size w (layout <$> Ts :: Tss))
      (tag_align w (layout <$> Ts :: Tss)).
  Proof.
    assert (ctors_align (record Ts) (record <$> Tss) =
            tag_fields_align (layout <$> Ts :: Tss)) as Ha.
    { rewrite /ctors_align /tag_fields_align -fmap_cons -!list_fmap_compose. done. }
    assert (ctors_max (record Ts) (record <$> Tss) =
            foldr Nat.max 0 (struct_size <$> (layout <$> Ts :: Tss))) as Hm.
    { rewrite /ctors_max -fmap_cons -!list_fmap_compose. f_equal.
      apply list_fmap_ext. intros _ Ts' _. apply record_size_struct. }
    rewrite /tagged_layout /tagged_size /tagged_start /tagged_align /tag_size /tag_offset
      /tag_align Ha Hm. done.
  Qed.

  (** * A type with no tag *)

  (** A type of several constructors whose indices leave one constructor at
      each instance, [j], has no tag. Each constructor is a struct of its
      own at offset 0; the size is the largest of their sizes rounded up to
      the largest of their alignments ([lang.md] 5). Only values of the
      constructor [j] are held. *)
  Definition untagged_size R Rs : nat := round_up (ctors_max R Rs) (ctors_align R Rs).

  Lemma untagged_size_ge R Rs : ctors_max R Rs ≤ untagged_size R Rs.
  Proof.
    rewrite /untagged_size. destruct (round_up_spec (ctors_max R Rs) (ctors_align R Rs))
      as [_ ?]; [apply is_align_pos, ctors_align_is_align|lia].
  Qed.

  Lemma untagged_room_ge R Rs T : T ∈ R :: Rs → ty_size T ≤ untagged_size R Rs.
  Proof. intros HT. have := ctors_max_le R Rs T HT. have := untagged_size_ge R Rs. lia. Qed.

  Definition untagged_fixed R Rs (j : nat) : bool :=
    match (R :: Rs) !! j with Some T => ty_fixed T | None => true end.

  Definition untagged_base_heights R Rs (j : nat) : list nat :=
    match (R :: Rs) !! j with
    | Some T => ctor_heights (untagged_size R Rs) T
    | None => replicate (untagged_size R Rs) 0
    end.

  Definition untagged_heights R Rs j : list nat :=
    if untagged_fixed R Rs j then untagged_base_heights R Rs j
    else S <$> untagged_base_heights R Rs j.

  (** The padding past a constructor is marked [2] in the empty content, so
      that a constructor of no size is not read as an empty content. *)
  Definition untagged_empty R Rs (j : nat) : list nat :=
    match (R :: Rs) !! j with
    | Some T => ty_empty T ++ replicate (untagged_size R Rs - ty_size T) 2
    | None => replicate (untagged_size R Rs) 2
    end.

  Definition untagged_rep R Rs (j : nat) (v : ctors_car R Rs) q ws : vProp Σ :=
    (⌜ctors_index R Rs v = j⌝ ∗
     ∃ ws1 ws2, ⌜ws = ws1 ++ ws2 ∧ length ws2 = untagged_size R Rs - ctors_size R Rs v⌝ ∗
       ctors_rep R Rs v q ws1 ∗ ⌜Forall is_byte_val ws⌝)%I.

  Definition untagged_fill R Rs (v : ctors_car R Rs) : list nat :=
    ctors_fill R Rs v ++ replicate (untagged_size R Rs - ctors_size R Rs v) 1.

  Definition untagged_bytes R Rs (v : ctors_car R Rs) : list (option byte) :=
    ctors_bytes R Rs v ++ replicate (untagged_size R Rs - ctors_size R Rs v) None.

  Definition untagged_base_ghost R Rs (v : ctors_car R Rs) : list (list erasure) :=
    ctors_ghost R Rs v ++ replicate (untagged_size R Rs - ctors_size R Rs v) [].

  Definition untagged_ghost R Rs j (v : ctors_car R Rs) : list (list erasure) :=
    if untagged_fixed R Rs j then untagged_base_ghost R Rs v
    else tops (ctors_code R Rs v) (untagged_base_ghost R Rs v).

  Definition untagged_wf R Rs j (v : ctors_car R Rs) : Prop :=
    ctors_index R Rs v = j ∧ ctors_wf R Rs v.

  Definition untagged_layout R Rs : Layout :=
    Untagged (ctors_layout R Rs) (untagged_size R Rs) (ctors_align R Rs).

  (** A value of the constructor [j]: the readings of the type are those of
      that constructor. *)
  Lemma untagged_chosen R Rs j v T a :
    chosen R Rs v T a → ctors_index R Rs v = j →
    untagged_fixed R Rs j = ty_fixed T ∧
    untagged_base_heights R Rs j = ctor_heights (untagged_size R Rs) T ∧
    untagged_empty R Rs j = ty_empty T ++ replicate (untagged_size R Rs - ty_size T) 2.
  Proof.
    intros Hc <-. rewrite /untagged_fixed /untagged_base_heights /untagged_empty
      (chosen_at _ _ _ _ _ Hc). done.
  Qed.

  Lemma untagged_rep_chosen R Rs j v T a q ws :
    chosen R Rs v T a →
    untagged_rep R Rs j v q ws ⊣⊢
    ⌜ctors_index R Rs v = j⌝ ∗
    ∃ ws1 ws2, ⌜ws = ws1 ++ ws2 ∧ length ws2 = untagged_size R Rs - ty_size T⌝ ∗
      ty_rep T a q ws1 ∗ ⌜Forall is_byte_val ws⌝.
  Proof.
    intros Hc. rewrite /untagged_rep (chosen_size _ _ _ _ _ Hc).
    iSplit; iIntros "[$ (%ws1 & %ws2 & Hp & H & Hb)]";
      iExists ws1, ws2; iFrame "Hp Hb"; by iApply (chosen_rep _ _ _ _ _ Hc).
  Qed.

  Lemma untagged_ghost_heights R Rs j v q ws :
    untagged_rep R Rs j v q ws ⊢
    ⌜length <$> untagged_ghost R Rs j v = untagged_heights R Rs j⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite untagged_rep_chosen //.
    iIntros "[%Hj (%ws1 & %ws2 & _ & H & _)]". iDestruct (ty_ghost_heights with "H") as %Hg.
    iPureIntro. destruct (untagged_chosen R Rs j v T a Hc Hj) as (Hfx & Hh & _).
    assert (length <$> untagged_base_ghost R Rs v = untagged_base_heights R Rs j) as Hb.
    { rewrite Hh /untagged_base_ghost /ctor_heights (chosen_ghost _ _ _ _ _ Hc)
        (chosen_size _ _ _ _ _ Hc) fmap_app Hg fmap_replicate. done. }
    rewrite /untagged_ghost /untagged_heights. destruct (untagged_fixed R Rs j); [done|].
    by rewrite tops_heights Hb.
  Qed.

  Lemma untagged_agree R Rs j v1 v2 q1 q2 ws :
    untagged_rep R Rs j v1 q1 ws -∗ untagged_rep R Rs j v2 q2 ws -∗
    ⌜untagged_fill R Rs v1 = untagged_fill R Rs v2 →
     untagged_ghost R Rs j v1 = untagged_ghost R Rs j v2 →
     (untagged_size R Rs = O → ctors_code R Rs v1 = ctors_code R Rs v2) → v1 = v2⌝.
  Proof.
    iIntros "[%Hj1 H1] [%Hj2 H2]".
    destruct (chosen_same R Rs v1 v2 ltac:(congruence)) as (T & a1 & a2 & Hc1 & Hc2 & Hv).
    iDestruct "H1" as (ws1 ws2) "([-> %H2] & R1 & _)".
    iDestruct "H2" as (ws1' ws2') "([%Heq %H2'] & R2 & _)".
    rewrite (chosen_rep _ _ _ _ _ Hc1) (chosen_rep _ _ _ _ _ Hc2).
    rewrite (chosen_size _ _ _ _ _ Hc1) in H2. rewrite (chosen_size _ _ _ _ _ Hc2) in H2'.
    iDestruct (ty_rep_size with "R1") as %Hs1. iDestruct (ty_rep_size with "R2") as %Hs2.
    apply app_inj_1 in Heq as [<- <-]; [|lia].
    iDestruct (ty_agree with "R1 R2") as %Ha.
    iDestruct (ty_fill_size with "R1") as %Hf1. iDestruct (ty_fill_size with "R2") as %Hf2.
    iDestruct (ty_ghost_heights with "R1") as %Hg1.
    iDestruct (ty_ghost_heights with "R2") as %Hg2.
    iDestruct (ty_fixed_code with "R1 R2") as %Hcode.
    iPureIntro. intros Hfill Hghost Hc. apply Hv, Ha.
    - rewrite /untagged_fill (chosen_fill _ _ _ _ _ Hc1) (chosen_fill _ _ _ _ _ Hc2)
        (chosen_size _ _ _ _ _ Hc1) (chosen_size _ _ _ _ _ Hc2) in Hfill.
      apply app_inj_1 in Hfill as [? _]; [done|lia].
    - assert (untagged_base_ghost R Rs v1 = untagged_base_ghost R Rs v2 →
              ty_ghost T a1 = ty_ghost T a2) as Hbase.
      { rewrite /untagged_base_ghost (chosen_ghost _ _ _ _ _ Hc1) (chosen_ghost _ _ _ _ _ Hc2)
          (chosen_size _ _ _ _ _ Hc1) (chosen_size _ _ _ _ _ Hc2).
        intros Hb. apply app_inj_1 in Hb as [? _]; [done|].
        by rewrite -!(length_fmap length) Hg1 Hg2. }
      rewrite /untagged_ghost in Hghost. destruct (untagged_fixed R Rs j).
      + by apply Hbase.
      + apply tops_inj in Hghost as [Hb _]. by apply Hbase.
    - intros HT0. destruct (untagged_chosen R Rs j v1 T a1 Hc1 Hj1) as (Hfx & _).
      rewrite /untagged_ghost Hfx in Hghost. destruct (ty_fixed T) eqn:HfT.
      + by apply Hcode.
      + destruct (decide (untagged_size R Rs = 0)) as [Hz|Hz].
        { rewrite -(chosen_code _ _ _ _ _ Hc1) -(chosen_code _ _ _ _ _ Hc2). by apply Hc. }
        apply tops_inj in Hghost as [_ Ht].
        rewrite -(chosen_code _ _ _ _ _ Hc1) -(chosen_code _ _ _ _ _ Hc2). apply Ht.
        rewrite /untagged_base_ghost. intros Hnil.
        apply (f_equal length) in Hnil. rewrite length_app length_replicate in Hnil.
        rewrite (chosen_size _ _ _ _ _ Hc1) in Hnil. simpl in Hnil.
        have := untagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc1). lia.
  Qed.

  Lemma untagged_rep_size R Rs j v q ws :
    untagged_rep R Rs j v q ws ⊢ ⌜length ws = untagged_size R Rs⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite untagged_rep_chosen //.
    iIntros "[_ (%ws1 & %ws2 & [-> %H2] & H & _)]". iDestruct (ty_rep_size with "H") as %H1.
    iPureIntro. have := untagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc).
    rewrite length_app. lia.
  Qed.

  Lemma untagged_fill_size R Rs j v q ws :
    untagged_rep R Rs j v q ws ⊢ ⌜length (untagged_fill R Rs v) = untagged_size R Rs⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite untagged_rep_chosen //.
    iIntros "[_ (%ws1 & %ws2 & _ & H & _)]". iDestruct (ty_fill_size with "H") as %H1.
    iPureIntro. have := untagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc).
    rewrite /untagged_fill (chosen_fill _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc)
      length_app length_replicate. lia.
  Qed.

  Lemma untagged_empty_size R Rs j : length (untagged_empty R Rs j) = untagged_size R Rs.
  Proof.
    rewrite /untagged_empty. destruct ((R :: Rs) !! j) as [T|] eqn:HT;
      [|by rewrite length_replicate].
    have := untagged_room_ge R Rs T (list_elem_of_lookup_2 _ _ _ HT).
    rewrite length_app length_replicate ty_empty_size. lia.
  Qed.

  Lemma untagged_heights_size R Rs j :
    length (untagged_heights R Rs j) = untagged_size R Rs.
  Proof.
    assert (length (untagged_base_heights R Rs j) = untagged_size R Rs) as Hb.
    { rewrite /untagged_base_heights. destruct ((R :: Rs) !! j) as [T|] eqn:HT;
        [|by rewrite length_replicate].
      apply length_ctor_heights, untagged_room_ge. by eapply list_elem_of_lookup_2. }
    rewrite /untagged_heights. by destruct (untagged_fixed R Rs j); rewrite ?length_fmap.
  Qed.

  Lemma untagged_fill_mark R Rs j v q ws :
    untagged_rep R Rs j v q ws ⊢
    ⌜(0 < untagged_size R Rs)%nat →
     ∀ k : nat, untagged_fill R Rs v ≠ plus k <$> untagged_empty R Rs j⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite untagged_rep_chosen //.
    iIntros "[%Hj (%ws1 & %ws2 & _ & H & _)]". iDestruct (ty_fill_mark with "H") as %Hm.
    iDestruct (ty_fill_size with "H") as %Hf. iPureIntro. intros Hs k.
    destruct (untagged_chosen R Rs j v T a Hc Hj) as (_ & _ & ->).
    rewrite /untagged_fill (chosen_fill _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc) fmap_app.
    intros Heq. apply app_inj_1 in Heq as [Hl Hr]; last first.
    { by rewrite length_fmap ty_empty_size. }
    destruct (decide (ty_size T = 0)) as [Hz|Hz].
    - have := untagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc).
      rewrite fmap_replicate Hz Nat.sub_0_r in Hr.
      destruct (untagged_size R Rs); [lia|]. simpl in Hr. injection Hr. lia.
    - apply (Hm ltac:(lia) k Hl).
  Qed.

  Lemma untagged_join R Rs j v p q ws :
    untagged_rep R Rs j v p ws -∗ untagged_rep R Rs j v q ws -∗ untagged_rep R Rs j v (p + q) ws.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite !untagged_rep_chosen //.
    iIntros "[$ (%ws1 & %ws2 & [-> %H2] & R1 & %Hb)] [_ (%ws1' & %ws2' & [%Heq %H2'] & R2 & _)]".
    iDestruct (ty_rep_size with "R1") as %Hs1. iDestruct (ty_rep_size with "R2") as %Hs2.
    apply app_inj_1 in Heq as [<- <-]; [|lia].
    iExists ws1, ws2. iSplit; [done|]. iSplit; [|done]. iApply (ty_join with "R1 R2").
  Qed.

  Lemma untagged_wf_bytes R Rs j v :
    untagged_wf R Rs j v → length (untagged_bytes R Rs v) = untagged_size R Rs.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). intros [_ W].
    rewrite (chosen_wf _ _ _ _ _ Hc) in W.
    rewrite /untagged_bytes (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc)
      length_app length_replicate ty_wf_bytes //.
    have := untagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc). lia.
  Qed.

  Lemma untagged_rep_wf R Rs j v q ws : untagged_rep R Rs j v q ws ⊢ ⌜untagged_wf R Rs j v⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite untagged_rep_chosen //.
    iIntros "[%Hj (%ws1 & %ws2 & _ & H & _)]". iDestruct (ty_rep_wf with "H") as %Hw.
    iPureIntro. split; [done|]. by rewrite (chosen_wf _ _ _ _ _ Hc).
  Qed.

  Lemma untagged_filled_fill R Rs v :
    ctors_filled R Rs v → untagged_fill R Rs v = byte_mark <$> untagged_bytes R Rs v.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /untagged_fill /untagged_bytes (chosen_filled _ _ _ _ _ Hc)
      (chosen_fill _ _ _ _ _ Hc) (chosen_bytes _ _ _ _ _ Hc). intros Hf.
    by rewrite fmap_app byte_mark_none (ty_filled_fill T a Hf).
  Qed.

  Lemma untagged_filled_rep R Rs j v q ws :
    untagged_rep R Rs j v q ws ⊢
    ⌜ctors_filled R Rs v → bytes_held (untagged_bytes R Rs v) ws⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite untagged_rep_chosen //.
    iIntros "[_ (%ws1 & %ws2 & [-> %H2] & H & _)]". iDestruct (ty_filled_rep with "H") as %Hf.
    iPureIntro. rewrite (chosen_filled _ _ _ _ _ Hc) /untagged_bytes
      (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc). intros HF.
    apply bytes_held_app; [by apply Hf|by apply bytes_held_none].
  Qed.

  Lemma untagged_rep_bytes R Rs j v q ws :
    untagged_rep R Rs j v q ws ⊢ ⌜bytes_held (untagged_bytes R Rs v) ws⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite untagged_rep_chosen //.
    iIntros "[_ (%ws1 & %ws2 & [-> %H2] & H & _)]". iDestruct (ty_rep_bytes with "H") as %Hb.
    iPureIntro. rewrite /untagged_bytes (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc).
    apply bytes_held_app; [done|by apply bytes_held_none].
  Qed.

  (** Where the type keeps no level, its constructor is fixed and keeps
      none. *)
  Lemma untagged_heights_zero R Rs j v T a :
    chosen R Rs v T a → ctors_index R Rs v = j →
    Forall (λ h, h = 0) (untagged_heights R Rs j) →
    (untagged_size R Rs = O → untagged_fixed R Rs j = true) →
    ty_fixed T = true ∧ Forall (λ h, h = 0) (ty_heights T).
  Proof.
    intros Hc Hj Hz Hs0. destruct (untagged_chosen R Rs j v T a Hc Hj) as (Hfx & Hh & _).
    have Hroom := untagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc).
    assert (ty_fixed T = true) as HfT.
    { destruct (decide (untagged_size R Rs = 0)) as [Hs|Hs]; [rewrite -Hfx; by apply Hs0|].
      destruct (ty_fixed T) eqn:Ht; [done|exfalso].
      rewrite /untagged_heights Hfx in Hz.
      have Hl := untagged_heights_size R Rs j.
      rewrite /untagged_heights Hfx length_fmap in Hl.
      destruct (untagged_base_heights R Rs j); simpl in *; [lia|].
      apply Forall_cons in Hz as [? _]. lia. }
    split; [done|]. rewrite /untagged_heights Hfx HfT Hh /ctor_heights in Hz.
    by apply Forall_app in Hz as [? _].
  Qed.

  Lemma untagged_decode_rep R Rs j v q ws :
    untagged_rep R Rs j v q ws ⊢
    ⌜ctors_filled R Rs v → Forall (λ h, h = O) (untagged_heights R Rs j) →
     (untagged_size R Rs = O → untagged_fixed R Rs j = true) →
     ctors_decode R Rs j ws = Some v⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite untagged_rep_chosen //.
    iIntros "[%Hj (%ws1 & %ws2 & [-> %H2] & H & _)]".
    iDestruct (ty_decode_rep with "H") as %Hd. iDestruct (ty_rep_size with "H") as %Hs.
    iPureIntro. intros Hf Hz Hs0.
    destruct (untagged_heights_zero R Rs j v T a Hc Hj Hz Hs0) as [HfT HzT].
    rewrite -Hj. apply (chosen_decode _ _ _ _ _ Hc). rewrite take_app_length' //.
    apply Hd; [by rewrite -(chosen_filled _ _ _ _ _ Hc)|done|done].
  Qed.

  Lemma untagged_bytes_known R Rs j v1 v2 :
    untagged_wf R Rs j v1 → untagged_wf R Rs j v2 → ctors_filled R Rs v1 → ctors_filled R Rs v2 →
    untagged_heights R Rs j = replicate (untagged_size R Rs) 0 →
    (untagged_size R Rs = O → untagged_fixed R Rs j = true) →
    bytes_below (untagged_bytes R Rs v1) (untagged_bytes R Rs v2) → v1 = v2.
  Proof.
    intros [Hj1 W1] [Hj2 W2] F1 F2 Hh Hs0 Hb.
    destruct (chosen_same R Rs v1 v2 ltac:(congruence)) as (T & a1 & a2 & Hc1 & Hc2 & Hv).
    destruct (untagged_heights_zero R Rs j v1 T a1 Hc1 Hj1) as [HfT HzT];
      [rewrite Hh; by apply Forall_replicate|done|].
    rewrite (chosen_wf _ _ _ _ _ Hc1) in W1. rewrite (chosen_wf _ _ _ _ _ Hc2) in W2.
    rewrite (chosen_filled _ _ _ _ _ Hc1) in F1. rewrite (chosen_filled _ _ _ _ _ Hc2) in F2.
    rewrite /untagged_bytes (chosen_bytes _ _ _ _ _ Hc1) (chosen_bytes _ _ _ _ _ Hc2) in Hb.
    apply bytes_below_app in Hb as [Hb _]; [|by rewrite !ty_wf_bytes].
    apply Hv, (ty_bytes_known T a1 a2); try done.
    rewrite -ty_heights_size. by apply zeros_replicate.
  Qed.

  Lemma untagged_view_bytes R Rs v :
    ctors_wf R Rs v →
    fit (untagged_size R Rs) (serialize (untagged_layout R Rs) (ctors_view R Rs v) 0) =
    untagged_bytes R Rs v.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). intros W.
    rewrite (chosen_wf _ _ _ _ _ Hc) in W.
    rewrite /untagged_layout. cbn [serialize]. rewrite fit_fit; [|done].
    rewrite (chosen_serialize _ _ _ _ _ Hc) ty_view_serialize //.
    rewrite fit_pad; [|rewrite ty_wf_bytes //; by apply untagged_room_ge, (chosen_in _ _ _ _ _ Hc)].
    by rewrite /untagged_bytes (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc)
      ty_wf_bytes.
  Qed.

  Lemma untagged_view_reads R Rs v bs (at' : nat) :
    ctors_wf R Rs v → Reads (untagged_layout R Rs) (ctors_view R Rs v) bs at' →
    bytes_read (untagged_bytes R Rs v) (drop at' bs).
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). intros W Hr.
    rewrite (chosen_wf _ _ _ _ _ Hc) in W. cbn [Reads untagged_layout] in Hr.
    rewrite (chosen_reads _ _ _ _ _ Hc) in Hr.
    rewrite /untagged_bytes (chosen_bytes _ _ _ _ _ Hc).
    apply bytes_read_app; [by apply (ty_view_reads T a)|apply bytes_read_none].
  Qed.

  (** [Untagged] of the checker's layout, for the instance at which the
      indices leave the constructor [j]. *)
  Program Definition untagged R Rs (j : nat) : type Σ := {|
    ty_car := ctors_car R Rs;
    ty_size := untagged_size R Rs;
    ty_rep := untagged_rep R Rs j;
    ty_fill := untagged_fill R Rs;
    ty_empty := untagged_empty R Rs j;
    ty_heights := untagged_heights R Rs j;
    ty_ghost := untagged_ghost R Rs j;
    ty_code := ctors_code R Rs;
    ty_align := ctors_align R Rs;
    ty_bytes := untagged_bytes R Rs;
    ty_filled := ctors_filled R Rs;
    ty_fixed := untagged_fixed R Rs j;
    ty_wf := untagged_wf R Rs j;
    ty_decode := ctors_decode R Rs j;
    ty_layout := untagged_layout R Rs;
    ty_view := ctors_view R Rs;
    ty_erased := false;
  |}.
  Next Obligation. intros. apply untagged_rep_size. Qed.
  Next Obligation. intros. apply untagged_fill_size. Qed.
  Next Obligation. intros. apply untagged_empty_size. Qed.
  Next Obligation. intros. apply untagged_heights_size. Qed.
  Next Obligation. intros. apply untagged_ghost_heights. Qed.
  Next Obligation. intros. apply untagged_fill_mark. Qed.
  Next Obligation. intros. apply untagged_agree. Qed.
  Next Obligation. intros. apply untagged_join. Qed.
  Next Obligation. intros. apply ctors_align_is_align. Qed.
  Next Obligation.
    intros. apply round_up_spec, is_align_pos, ctors_align_is_align.
  Qed.
  Next Obligation. intros R Rs j v. by apply untagged_wf_bytes. Qed.
  Next Obligation. intros. apply untagged_rep_wf. Qed.
  Next Obligation. intros. by apply untagged_filled_fill. Qed.
  Next Obligation. intros. apply untagged_filled_rep. Qed.
  Next Obligation.
    iIntros (R Rs j v1 v2 q1 q2 ws1 ws2) "H1 H2".
    destruct (chosen_exists R Rs v1) as (T1 & a1 & Hc1).
    destruct (chosen_exists R Rs v2) as (T2 & a2 & Hc2).
    rewrite !untagged_rep_chosen //.
    iDestruct "H1" as "[%Hj1 (%w1 & %w1' & _ & R1 & _)]".
    iDestruct "H2" as "[%Hj2 (%w2 & %w2' & _ & R2 & _)]".
    have HT : T1 = T2.
    { have := chosen_at _ _ _ _ _ Hc1. have := chosen_at _ _ _ _ _ Hc2. congruence. }
    subst T2. iDestruct (ty_fixed_code with "R1 R2") as %Hcode. iPureIntro.
    intros Hfx Hs. destruct (untagged_chosen R Rs j v1 T1 a1 Hc1 Hj1) as (Hf & _).
    rewrite (chosen_code _ _ _ _ _ Hc1) (chosen_code _ _ _ _ _ Hc2). apply Hcode.
    - by rewrite -Hf.
    - have := untagged_room_ge R Rs T1 (chosen_in _ _ _ _ _ Hc1). lia.
  Qed.
  Next Obligation. intros. apply untagged_decode_rep. Qed.
  Next Obligation. intros. apply untagged_rep_bytes. Qed.
  Next Obligation. intros. by eapply untagged_bytes_known. Qed.
  Next Obligation. iIntros (R Rs j v q ws) "[_ (%ws1 & %ws2 & _ & _ & $)]". Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. by intros ??? [=]. Qed.
  Next Obligation.
    intros R Rs j v [_ W] F. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite (chosen_wf _ _ _ _ _ Hc) in W. rewrite (chosen_filled _ _ _ _ _ Hc) in F.
    cbn [FilledRep untagged_layout]. rewrite (chosen_filled_rep _ _ _ _ _ Hc).
    by apply ty_view_filled.
  Qed.
  Next Obligation.
    intros R Rs j v [_ W] F. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite (chosen_wf _ _ _ _ _ Hc) in W. rewrite (chosen_filled _ _ _ _ _ Hc).
    cbn [FilledRep untagged_layout] in F. rewrite (chosen_filled_rep _ _ _ _ _ Hc) in F.
    by apply ty_filled_view.
  Qed.
  Next Obligation.
    intros R Rs j v [_ W]. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite (chosen_wf _ _ _ _ _ Hc) in W.
    cbn [BoundedRep untagged_layout]. rewrite (chosen_bounded _ _ _ _ _ Hc).
    by apply ty_view_bounded.
  Qed.
  Next Obligation. intros R Rs j v [_ W]. by apply untagged_view_bytes. Qed.
  Next Obligation. by intros ????? [=]. Qed.
  Next Obligation. intros R Rs j v bs at' [_ W]. by apply untagged_view_reads. Qed.
  Next Obligation. by intros ??? [=]. Qed.
  Next Obligation. by intros ??? [=]. Qed.
  Next Obligation. intros R Rs j v q ws Hw. exfalso. by cbn in Hw. Qed.
  Next Obligation. by intros ???? [=]. Qed.
  Next Obligation. by intros ???? [=]. Qed.
  Next Obligation.
    intros R Rs j v q ws. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /= untagged_rep_chosen //. apply _.
  Qed.

  (** * The niche shape *)

  (** A type of several constructors whose every constructor but one,
      [held], takes no byte may write the others in the niche of the record
      of [held]: values its scalar at [at'] never holds ([lang.md] 5). The
      [j]-th other constructor, in the order they are declared, is the
      number [low + j] in the [width] bytes at [at'], lowest byte first and
      modulo [2^(8 width)]; every other byte is free. Any value not taken
      is [held], whose record is at offset 0. Every record is at offset 0,
      the alignment is the largest of theirs, and the size is that of
      [held] rounded up to it: the size of a type with no tag. *)

  (** One of the [width] bytes of [bs] from [at'] is defined and is not that
      byte of the number [n]. Words that hold [bs] do not hold [n] there. *)
  Definition bytes_avoid (bs : list (option byte)) (at' width n : nat) : Prop :=
    ∃ i b, i < width ∧ bs !! (at' + i) = Some (Some b) ∧ digits n width !! i ≠ Some b.

  (** The value [a] of [T] never holds the number [n] in its [width] bytes
      at [at']: [n] is in the niche of the scalar there ([lang.md] 5). The
      niche shape asks it of the record of [held], for every number it
      takes. *)
  Definition leaves_out T (at' width n : nat) (a : ty_car T) : Prop :=
    bytes_avoid (ty_bytes T a) at' width n.

  (** Two runs of digits that differ differ at one byte. *)
  Lemma digits_differ (m n width : nat) :
    digits m width ≠ digits n width →
    ∃ i b, i < width ∧ digits m width !! i = Some b ∧ digits n width !! i ≠ Some b.
  Proof.
    revert m n. induction width as [|width IH]; intros m n Hne; [done|].
    cbn [digits] in *.
    destruct (decide (number_of (low_byte_of m) = number_of (low_byte_of n))) as [Heq|Hne'].
    - destruct (IH (m / 256) (n / 256)) as (i & b & Hi & Hm & Hn).
      { intros Ht. apply Hne. by rewrite Heq Ht. }
      exists (S i), b. split_and!; [lia|done|done].
    - exists 0, (number_of (low_byte_of m)). split_and!; [lia|done|].
      simpl. congruence.
  Qed.

  (** The digits of two numbers are one where the numbers are, modulo
      [2^(8 width)]. *)
  Lemma digits_mod (n m width : nat) :
    digits n width = digits m width →
    (Z.of_nat n `mod` 256 ^ Z.of_nat width = Z.of_nat m `mod` 256 ^ Z.of_nat width)%Z.
  Proof.
    rewrite !digits_byte_of. intros Heq.
    apply (f_equal (fmap (λ b, match b with Num z => z | Piece _ _ => 0%Z end))) in Heq.
    rewrite -!list_fmap_compose in Heq. rewrite -!le_num_bytes. f_equal. exact Heq.
  Qed.

  Lemma add_mod_inj (low j1 j2 M : Z) :
    (0 ≤ j1 < M)%Z → (0 ≤ j2 < M)%Z → ((low + j1) `mod` M = (low + j2) `mod` M)%Z →
    j1 = j2.
  Proof.
    intros ?? Hm. assert (0 < M)%Z by lia.
    assert ((M | (low + j1) - (low + j2))%Z) as [c Hc].
    { apply Z.mod_divide; [lia|]. by rewrite Zminus_mod Hm Z.sub_diag. }
    assert (c = 0)%Z as ->; [|lia].
    destruct (Z.lt_trichotomy c 0) as [?|[?|?]]; [nia|done|nia].
  Qed.

  (** Words that hold bytes that avoid [n] do not hold [n]. *)
  Lemma bytes_avoid_words bs ws (at' width n : nat) :
    bytes_avoid bs at' width n → bytes_held bs ws →
    take width (drop at' ws) ≠ tag_words width n.
  Proof.
    intros (i & b & Hi & Hb & Hd) Hh Heq.
    destruct (Forall2_lookup_l _ _ _ _ _ Hh Hb) as (w & Hw & Hwb).
    destruct (Hwb b eq_refl) as [-> _].
    have Ht : take width (drop at' ws) !! i = Some (LitV (byte_lit b)).
    { rewrite lookup_take_lt; [|done]. by rewrite lookup_drop. }
    rewrite Heq /tag_words list_lookup_fmap tag_bytes_digits in Ht.
    by destruct (digits n width !! i) as [d|]; simplify_eq/=.
  Qed.

  (** The bytes of a number written at [at'], with free bytes around. *)
  Lemma lookup_window (at' r i : nat) (bs : list byte) :
    i < length bs →
    (replicate at' None ++ (Some <$> bs) ++ replicate r None) !! (at' + i) =
    Some <$> bs !! i.
  Proof.
    intros Hi. rewrite lookup_app_r length_replicate; [|lia].
    replace (at' + i - at') with i by lia.
    rewrite lookup_app_l; [|by rewrite length_fmap]. apply list_lookup_fmap.
  Qed.

  Lemma equal_decide a b : equal a b = bool_decide (a = b).
  Proof.
    destruct (equal a b) eqn:He.
    - apply equal_eq in He. by rewrite bool_decide_true.
    - rewrite bool_decide_false; [done|]. intros Hab%equal_eq. congruence.
  Qed.

  (** The record of [held]. *)
  Definition niche_held R Rs (held : nat) : type Σ := default R ((R :: Rs) !! held).

  (** What the shape asks of its constructors: [held] is one of them, the
      others take no byte, the number is inside the record of [held], its
      bytes tell the others apart, and the empty content of [held] marks no
      cell as a value does. Each is decided on the types. *)
  Definition niche_ok R Rs (held at' width : nat) : Prop :=
    held ≤ length Rs ∧ Forall (λ T, ty_size T = 0) (delete held (R :: Rs)) ∧
    0 < width ∧ at' + width ≤ ty_size (niche_held R Rs held) ∧
    (Z.of_nat (length Rs) ≤ 256 ^ Z.of_nat width)%Z ∧
    Forall (λ m, 0 < m) (ty_empty (niche_held R Rs held)).

  Global Instance niche_ok_dec R Rs held at' width : Decision (niche_ok R Rs held at' width).
  Proof. rewrite /niche_ok. apply _. Defined.

  (** The place of the constructor [c] among those other than [held], and
      back. *)
  Definition niche_place (held c : nat) : nat := if decide (c < held) then c else c - 1.
  Definition niche_ctor (held j : nat) : nat := if decide (j < held) then j else S j.

  Lemma niche_number_place held low c :
    c ≠ held → niche_number c held low = low + niche_place held c.
  Proof.
    intros Hc. rewrite /niche_number /niche_place. destruct (at_most c held) eqn:Ha.
    - apply at_most_le in Ha. rewrite decide_True //. lia.
    - assert (¬ c ≤ held) by (intros ?%at_most_le; congruence).
      rewrite decide_False //. lia.
  Qed.

  Lemma niche_ctor_place held c : c ≠ held → niche_ctor held (niche_place held c) = c.
  Proof. intros. rewrite /niche_ctor /niche_place. repeat case_decide; lia. Qed.

  Lemma niche_place_lt held c n : c ≠ held → c ≤ n → held ≤ n → niche_place held c < n.
  Proof. intros. rewrite /niche_place. case_decide; lia. Qed.

  Lemma untagged_rooms R Rs : Forall (λ T, ty_size T ≤ untagged_size R Rs) (R :: Rs).
  Proof. apply Forall_forall. intros T HT. by apply untagged_room_ge. Qed.

  Section niche.
    Local Set Default Proof Using "All".
    Context (R : type Σ) (Rs : list (type Σ)) (held at' width low : nat).
    Context (Hok : niche_ok R Rs held at' width).

    Local Notation held_ty := (niche_held R Rs held).
    Local Notation room := (untagged_size R Rs).

    Lemma niche_held_at : (R :: Rs) !! held = Some held_ty.
    Proof.
      destruct Hok as [Hh _]. rewrite /niche_held.
      destruct (lookup_lt_is_Some_2 (R :: Rs) held) as [T ->]; [simpl; lia|done].
    Qed.

    Lemma niche_other i T : (R :: Rs) !! i = Some T → i ≠ held → ty_size T = 0.
    Proof.
      destruct Hok as (_ & Hz & _). intros Hi Hne. destruct (decide (i < held)).
      - eapply (Forall_lookup_1 _ _ i) in Hz; [done|]. by rewrite list_lookup_delete_lt.
      - destruct i as [|i]; [lia|]. eapply (Forall_lookup_1 _ _ i) in Hz; [done|].
        rewrite list_lookup_delete_ge; [done|lia].
    Qed.

    Lemma niche_chosen_held v T a :
      chosen R Rs v T a → ctors_index R Rs v = held → T = held_ty.
    Proof. intros Hc Hi. have := chosen_at _ _ _ _ _ Hc. rewrite Hi niche_held_at. congruence. Qed.

    Lemma niche_chosen_other v T a :
      chosen R Rs v T a → ctors_index R Rs v ≠ held → ty_size T = 0.
    Proof. intros Hc Hi. by eapply niche_other; [apply (chosen_at _ _ _ _ _ Hc)|]. Qed.

    Lemma niche_size_held : ty_size held_ty ≤ room.
    Proof. apply untagged_room_ge. eapply list_elem_of_lookup_2, niche_held_at. Qed.

    Lemma niche_window : at' + width ≤ room.
    Proof. destruct Hok as (_ & _ & _ & ? & _). have := niche_size_held. lia. Qed.

    Lemma niche_room_pos : 0 < room.
    Proof. destruct Hok as (_ & _ & ? & _). have := niche_window. lia. Qed.

    (** The number written for a value of a constructor other than [held]. *)
    Definition niche_value (v : ctors_car R Rs) : nat :=
      niche_number (ctors_index R Rs v) held low.

    Lemma niche_value_place v :
      ctors_index R Rs v ≠ held →
      niche_value v = low + niche_place held (ctors_index R Rs v) ∧
      niche_place held (ctors_index R Rs v) < length Rs.
    Proof.
      intros Hi. split; [by apply niche_number_place|].
      destruct Hok as [Hh _]. have := ctors_index_lt R Rs v.
      intros. apply niche_place_lt; [done|lia|lia].
    Qed.

    (** Two numbers taken are one where their places are: there are no more
        of them than [width] bytes hold. *)
    Lemma niche_words_inj j1 j2 :
      j1 < length Rs → j2 < length Rs →
      tag_words width (low + j1) = tag_words width (low + j2) → j1 = j2.
    Proof.
      intros H1 H2 Heq%(inj (fmap _)). rewrite !tag_bytes_digits in Heq.
      apply digits_mod in Heq. destruct Hok as (_ & _ & _ & _ & Hc & _).
      apply Nat2Z.inj. rewrite !Nat2Z.inj_add in Heq.
      eapply add_mod_inj; [..|exact Heq]; lia.
    Qed.

    (** ** The readings of a value *)

    Definition niche_fill (v : ctors_car R Rs) : list nat :=
      if decide (ctors_index R Rs v = held) then
        ctors_fill R Rs v ++ replicate (room - ctors_size R Rs v) 1
      else replicate at' 1 ++ replicate width 0 ++ replicate (room - at' - width) 1.

    Definition niche_bytes (v : ctors_car R Rs) : list (option byte) :=
      if decide (ctors_index R Rs v = held) then
        ctors_bytes R Rs v ++ replicate (room - ctors_size R Rs v) None
      else replicate at' None ++ (Some <$> tag_bytes width (niche_value v)) ++
        replicate (room - at' - width) None.

    (** The padding past [held] is marked [2] in the empty content, as with
        no tag. *)
    Definition niche_empty : list nat :=
      ty_empty held_ty ++ replicate (room - ty_size held_ty) 2.

    (** What a value of [held] carries: its bytes leave out every number
        the others take. *)
    Definition niche_free (v : ctors_car R Rs) : Prop :=
      ctors_index R Rs v = held →
      ∀ j, j < length Rs → bytes_avoid (ctors_bytes R Rs v) at' width (low + j).

    Definition niche_rep (v : ctors_car R Rs) q ws : vProp Σ :=
      (∃ ws1 ws2, ⌜ws = ws1 ++ ws2 ∧ length ws2 = room - ctors_size R Rs v ∧
        niche_free v ∧
        (ctors_index R Rs v ≠ held →
         take width (drop at' ws) = tag_words width (niche_value v))⌝ ∗
       ctors_rep R Rs v q ws1 ∗ ⌜Forall is_byte_val ws⌝)%I.

    Definition niche_wf (v : ctors_car R Rs) : Prop := ctors_wf R Rs v ∧ niche_free v.

    Definition niche_base_heights : list nat := max_heights room (R :: Rs).

    Definition niche_base_ghost (v : ctors_car R Rs) : list (list erasure) :=
      raise (ctors_ghost R Rs v ++ replicate (room - ctors_size R Rs v) []) niche_base_heights.

    Definition niche_heights : list nat :=
      if tagged_fixed R Rs then niche_base_heights else S <$> niche_base_heights.

    Definition niche_ghost (v : ctors_car R Rs) : list (list erasure) :=
      if tagged_fixed R Rs then niche_base_ghost v
      else tops (tagged_code R Rs v) (niche_base_ghost v).

    (** A number taken names its constructor; any other word is [held]. *)
    Definition niche_decode (ws : list val) : option (ctors_car R Rs) :=
      match list_find (λ j, take width (drop at' ws) = tag_words width (low + j))
              (seq 0 (length Rs)) with
      | Some (_, j) => ctors_decode R Rs (niche_ctor held j) ws
      | None => ctors_decode R Rs held ws
      end.

    Definition niche_layout : Layout :=
      Niche (ctors_layout R Rs) held at' width low room (ctors_align R Rs).

    Lemma niche_rep_chosen v T a q ws :
      chosen R Rs v T a →
      niche_rep v q ws ⊣⊢
      ∃ ws1 ws2, ⌜ws = ws1 ++ ws2 ∧ length ws2 = room - ty_size T ∧ niche_free v ∧
        (ctors_index R Rs v ≠ held →
         take width (drop at' ws) = tag_words width (niche_value v))⌝ ∗
      ty_rep T a q ws1 ∗ ⌜Forall is_byte_val ws⌝.
    Proof.
      intros Hc. rewrite /niche_rep (chosen_size _ _ _ _ _ Hc).
      iSplit; iIntros "(%ws1 & %ws2 & Hp & H & Hb)";
        iExists ws1, ws2; iFrame "Hp Hb"; by iApply (chosen_rep _ _ _ _ _ Hc).
    Qed.

    Lemma niche_rep_size v q ws : niche_rep v q ws ⊢ ⌜length ws = room⌝.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite niche_rep_chosen //.
      iIntros "(%ws1 & %ws2 & [-> [%H2 _]] & H & _)". iDestruct (ty_rep_size with "H") as %H1.
      iPureIntro. have := untagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc).
      rewrite length_app. lia.
    Qed.

    Lemma niche_fill_size v q ws : niche_rep v q ws ⊢ ⌜length (niche_fill v) = room⌝.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite niche_rep_chosen //.
      iIntros "(%ws1 & %ws2 & _ & H & _)". iDestruct (ty_fill_size with "H") as %Hf.
      iPureIntro. have := niche_window. rewrite /niche_fill. case_decide.
      - rewrite (chosen_fill _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc) length_app length_replicate.
        have := untagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc). lia.
      - rewrite !length_app !length_replicate. lia.
    Qed.

    Lemma niche_empty_size : length niche_empty = room.
    Proof.
      rewrite /niche_empty length_app length_replicate ty_empty_size.
      have := niche_size_held. lia.
    Qed.

    Lemma length_niche_base_heights : length niche_base_heights = room.
    Proof. apply length_max_heights, untagged_rooms. Qed.

    Lemma niche_heights_size : length niche_heights = room.
    Proof.
      rewrite /niche_heights. destruct (tagged_fixed R Rs);
        by rewrite ?length_fmap length_niche_base_heights.
    Qed.

    Lemma niche_base_ghost_heights v T a q ws :
      chosen R Rs v T a → ty_rep T a q ws ⊢
      ⌜length <$> niche_base_ghost v = niche_base_heights⌝.
    Proof.
      intros Hc. iIntros "H". iDestruct (ty_ghost_heights with "H") as %Hg. iPureIntro.
      have HT := chosen_in _ _ _ _ _ Hc.
      rewrite /niche_base_ghost. apply raise_heights.
      rewrite (chosen_ghost _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc).
      have Hle := max_heights_ge room (R :: Rs) T (untagged_rooms R Rs) HT.
      rewrite /ctor_heights -Hg in Hle.
      apply Forall2_fmap_l. by rewrite fmap_app fmap_replicate.
    Qed.

    Lemma niche_ghost_heights v q ws :
      niche_rep v q ws ⊢ ⌜length <$> niche_ghost v = niche_heights⌝.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite niche_rep_chosen //.
      iIntros "(%ws1 & %ws2 & _ & H & _)".
      iDestruct (niche_base_ghost_heights with "H") as %Hg; [done|]. iPureIntro.
      rewrite /niche_ghost /niche_heights. destruct (tagged_fixed R Rs); [done|].
      by rewrite tops_heights Hg.
    Qed.

    Lemma niche_base_ghost_inj v1 v2 T a1 a2 :
      chosen R Rs v1 T a1 → chosen R Rs v2 T a2 →
      length <$> ty_ghost T a1 = ty_heights T → length <$> ty_ghost T a2 = ty_heights T →
      niche_base_ghost v1 = niche_base_ghost v2 → ty_ghost T a1 = ty_ghost T a2.
    Proof.
      intros Hc1 Hc2 Hg1 Hg2 Heq.
      rewrite /niche_base_ghost (chosen_ghost _ _ _ _ _ Hc1) (chosen_ghost _ _ _ _ _ Hc2)
        (chosen_size _ _ _ _ _ Hc1) (chosen_size _ _ _ _ _ Hc2) in Heq.
      apply raise_inj in Heq.
      - by apply app_inv_tail in Heq.
      - by rewrite !fmap_app Hg1 Hg2.
      - have HT := chosen_in _ _ _ _ _ Hc1.
        rewrite length_app length_replicate length_niche_base_heights.
        rewrite -(length_fmap length) Hg1 ty_heights_size.
        have := untagged_room_ge R Rs T HT. lia.
    Qed.

    (** A value of [held] never holds a number taken. *)
    Lemma niche_rep_held_words v q ws :
      ctors_index R Rs v = held → niche_rep v q ws ⊢
      ⌜∀ j, j < length Rs → take width (drop at' ws) ≠ tag_words width (low + j)⌝.
    Proof.
      intros Hi. destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite niche_rep_chosen //.
      iIntros "(%ws1 & %ws2 & [-> [_ [%Hf _]]] & H & _)".
      iDestruct (ty_rep_bytes with "H") as %Hb. iPureIntro. intros j Hj.
      apply (bytes_avoid_words (ty_bytes T a ++ replicate (length ws2) None)).
      - destruct (Hf Hi j Hj) as (i & b & ? & Hb' & ?). exists i, b.
        split_and!; [done| |done]. rewrite (chosen_bytes _ _ _ _ _ Hc) in Hb'.
        by apply lookup_app_l_Some.
      - apply bytes_held_app; [done|by apply bytes_held_none].
    Qed.

    (** Two values held in one run of words are of one constructor. *)
    Lemma niche_rep_index v1 v2 q1 q2 ws :
      niche_rep v1 q1 ws -∗ niche_rep v2 q2 ws -∗
      ⌜ctors_index R Rs v1 = ctors_index R Rs v2⌝.
    Proof.
      iIntros "H1 H2".
      destruct (decide (ctors_index R Rs v1 = held)) as [Hi1|Hi1],
        (decide (ctors_index R Rs v2 = held)) as [Hi2|Hi2]; [by rewrite Hi1 Hi2|..].
      - iDestruct (niche_rep_held_words with "H1") as %Hw1; [done|].
        iDestruct "H2" as (??) "([_ [_ [_ %Hw2]]] & _)". iPureIntro. exfalso.
        destruct (niche_value_place v2 Hi2) as [Hv Hp].
        apply (Hw1 _ Hp). rewrite -Hv. by apply Hw2.
      - iDestruct (niche_rep_held_words with "H2") as %Hw2; [done|].
        iDestruct "H1" as (??) "([_ [_ [_ %Hw1]]] & _)". iPureIntro. exfalso.
        destruct (niche_value_place v1 Hi1) as [Hv Hp].
        apply (Hw2 _ Hp). rewrite -Hv. by apply Hw1.
      - iDestruct "H1" as (??) "([_ [_ [_ %Hw1]]] & _)".
        iDestruct "H2" as (??) "([_ [_ [_ %Hw2]]] & _)". iPureIntro.
        destruct (niche_value_place v1 Hi1) as [Hv1 Hp1].
        destruct (niche_value_place v2 Hi2) as [Hv2 Hp2].
        have Heq : tag_words width (niche_value v1) = tag_words width (niche_value v2).
        { by rewrite -Hw1 // -Hw2. }
        rewrite Hv1 Hv2 in Heq. apply niche_words_inj in Heq; [|done|done].
        by rewrite -(niche_ctor_place held (ctors_index R Rs v1)) // Heq niche_ctor_place.
    Qed.

    Lemma niche_agree v1 v2 q1 q2 ws :
      niche_rep v1 q1 ws -∗ niche_rep v2 q2 ws -∗
      ⌜niche_fill v1 = niche_fill v2 → niche_ghost v1 = niche_ghost v2 →
       (room = O → tagged_code R Rs v1 = tagged_code R Rs v2) → v1 = v2⌝.
    Proof.
      iIntros "H1 H2". iDestruct (niche_rep_index with "H1 H2") as %Hidx.
      destruct (chosen_same R Rs v1 v2 Hidx) as (T & a1 & a2 & Hc1 & Hc2 & Hv).
      rewrite (niche_rep_chosen _ _ _ _ _ Hc1) (niche_rep_chosen _ _ _ _ _ Hc2).
      iDestruct "H1" as (ws1 ws2) "([-> [%H2 _]] & R1 & _)".
      iDestruct "H2" as (ws1' ws2') "([%Heq [%H2' _]] & R2 & _)".
      iDestruct (ty_rep_size with "R1") as %Hs1. iDestruct (ty_rep_size with "R2") as %Hs2.
      apply app_inj_1 in Heq as [<- <-]; [|lia].
      iDestruct (ty_agree with "R1 R2") as %Ha.
      iDestruct (ty_fill_size with "R1") as %Hf1. iDestruct (ty_fill_size with "R2") as %Hf2.
      iDestruct (ty_ghost_heights with "R1") as %Hg1.
      iDestruct (ty_ghost_heights with "R2") as %Hg2.
      iDestruct (ty_fixed_code with "R1 R2") as %Hcode.
      iPureIntro. intros Hfill Hghost _. apply Hv, Ha.
      - destruct (decide (ctors_index R Rs v1 = held)) as [Hi|Hi].
        + rewrite /niche_fill decide_True // decide_True -?Hidx // in Hfill.
          rewrite (chosen_fill _ _ _ _ _ Hc1) (chosen_fill _ _ _ _ _ Hc2)
            (chosen_size _ _ _ _ _ Hc1) (chosen_size _ _ _ _ _ Hc2) in Hfill.
          apply app_inj_1 in Hfill as [? _]; [done|lia].
        + have := niche_chosen_other _ _ _ Hc1 Hi. intros Hz.
          rewrite Hz in Hf1 Hf2. by rewrite (nil_length_inv _ Hf1) (nil_length_inv _ Hf2).
      - rewrite /niche_ghost in Hghost. destruct (tagged_fixed R Rs).
        + by eapply niche_base_ghost_inj.
        + apply tops_inj in Hghost as [Hb _]. by eapply niche_base_ghost_inj.
      - intros HT0. rewrite /niche_ghost in Hghost.
        destruct (tagged_fixed R Rs) eqn:Hfx.
        + apply Hcode; [|done]. by eapply tagged_fixed_in, chosen_in.
        + apply tops_inj in Hghost as [_ Ht].
          assert (niche_base_ghost v1 ≠ []) as Hne.
          { intros Hnil. apply (f_equal length) in Hnil.
            rewrite /niche_base_ghost /raise length_zip_with length_niche_base_heights
              length_app length_replicate (chosen_ghost _ _ _ _ _ Hc1)
              (chosen_size _ _ _ _ _ Hc1) in Hnil.
            have := f_equal length Hg1. rewrite length_fmap ty_heights_size.
            have := niche_room_pos. simpl in Hnil. lia. }
          specialize (Ht Hne). rewrite /tagged_code in Ht. simplify_eq.
          by rewrite -(chosen_code _ _ _ _ _ Hc1) -(chosen_code _ _ _ _ _ Hc2).
    Qed.

    Lemma niche_join v p q ws :
      niche_rep v p ws -∗ niche_rep v q ws -∗ niche_rep v (p + q) ws.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite !niche_rep_chosen //.
      iIntros "(%ws1 & %ws2 & [-> %Hp] & R1 & %Hb) (%ws1' & %ws2' & [%Heq %Hp'] & R2 & _)".
      iDestruct (ty_rep_size with "R1") as %Hs1. iDestruct (ty_rep_size with "R2") as %Hs2.
      destruct Hp as [H2 Hp]. destruct Hp' as [H2' _].
      apply app_inj_1 in Heq as [<- <-]; [|lia].
      iExists ws1, ws2. iSplit; [done|]. iSplit; [|done]. iApply (ty_join with "R1 R2").
    Qed.

    Lemma niche_fill_mark v q ws :
      niche_rep v q ws ⊢
      ⌜(0 < room)%nat → ∀ k : nat, niche_fill v ≠ plus k <$> niche_empty⌝.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite niche_rep_chosen //.
      iIntros "(%ws1 & %ws2 & _ & H & _)". iDestruct (ty_fill_mark with "H") as %Hm.
      iDestruct (ty_fill_size with "H") as %Hf. iPureIntro. intros _ k.
      rewrite /niche_fill /niche_empty. destruct Hok as (_ & _ & Hw & Hat & _ & Hpos).
      case_decide as Hi.
      - have HT := niche_chosen_held _ _ _ Hc Hi. subst T.
        rewrite (chosen_fill _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc) fmap_app.
        intros Heq. apply app_inj_1 in Heq as [Hl _]; [|by rewrite length_fmap ty_empty_size].
        apply (Hm ltac:(lia) k Hl).
      - have Hlen := ty_empty_size held_ty.
        destruct (lookup_lt_is_Some_2 (ty_empty held_ty) at') as [e He]; [lia|].
        have He0 := Forall_lookup_1 _ _ _ _ Hpos He. simpl in He0.
        intros Heq. apply (f_equal (.!! at')) in Heq.
        rewrite list_lookup_fmap (lookup_app_l (ty_empty held_ty)) in Heq; [|lia].
        rewrite He (lookup_app_r (replicate at' 1)) length_replicate in Heq; [|lia].
        rewrite Nat.sub_diag lookup_app_l in Heq; [|rewrite length_replicate; lia].
        rewrite lookup_replicate_2 in Heq; [|lia]. simpl in Heq. injection Heq. lia.
    Qed.

    Lemma niche_wf_bytes v : niche_wf v → length (niche_bytes v) = room.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). intros [W _].
      rewrite (chosen_wf _ _ _ _ _ Hc) in W. have := niche_window. rewrite /niche_bytes.
      case_decide.
      - rewrite (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc) length_app length_replicate
          ty_wf_bytes //.
        have := untagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc). lia.
      - rewrite !length_app !length_replicate length_fmap length_tag_bytes. lia.
    Qed.

    Lemma niche_rep_wf v q ws : niche_rep v q ws ⊢ ⌜niche_wf v⌝.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite niche_rep_chosen //.
      iIntros "(%ws1 & %ws2 & [_ [_ [%Hf _]]] & H & _)". iDestruct (ty_rep_wf with "H") as %W.
      iPureIntro. split; [by rewrite (chosen_wf _ _ _ _ _ Hc)|done].
    Qed.

    Lemma niche_filled_fill v :
      ctors_filled R Rs v → niche_fill v = byte_mark <$> niche_bytes v.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite (chosen_filled _ _ _ _ _ Hc).
      intros Hf. rewrite /niche_fill /niche_bytes. case_decide.
      - by rewrite (chosen_fill _ _ _ _ _ Hc) (chosen_bytes _ _ _ _ _ Hc) fmap_app byte_mark_none
          (ty_filled_fill T a Hf).
      - by rewrite !fmap_app !byte_mark_none byte_mark_some length_tag_bytes.
    Qed.

    (** Words of the length of the type whose window holds the number of
        [v] hold the bytes of [v]. *)
    Lemma niche_window_held v ws :
      ctors_index R Rs v ≠ held → length ws = room →
      take width (drop at' ws) = tag_words width (niche_value v) →
      bytes_held (niche_bytes v) ws.
    Proof.
      intros Hi Hl Hw. rewrite /niche_bytes decide_False //. have := niche_window. intros Hwin.
      rewrite -(take_drop at' ws) -(take_drop width (drop at' ws)) Hw.
      apply bytes_held_app; [apply bytes_held_none; rewrite length_take; lia|].
      apply bytes_held_app; [apply bytes_held_some, tag_bytes_ok|].
      apply bytes_held_none. rewrite !length_drop. lia.
    Qed.

    Lemma niche_rep_bytes v q ws : niche_rep v q ws ⊢ ⌜bytes_held (niche_bytes v) ws⌝.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite niche_rep_chosen //.
      iIntros "(%ws1 & %ws2 & [-> [%H2 [_ %Hwin]]] & H & _)".
      iDestruct (ty_rep_bytes with "H") as %Hb. iDestruct (ty_rep_size with "H") as %Hs.
      iPureIntro. destruct (decide (ctors_index R Rs v = held)) as [Hi|Hi].
      - rewrite /niche_bytes decide_True // (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc).
        apply bytes_held_app; [done|by apply bytes_held_none].
      - apply niche_window_held; [done| |by apply Hwin].
        have := niche_chosen_other _ _ _ Hc Hi. rewrite length_app. lia.
    Qed.

    Lemma niche_heights_zero :
      Forall (λ h, h = 0) niche_heights →
      tagged_fixed R Rs = true ∧ ∀ T, T ∈ R :: Rs → Forall (λ h, h = 0) (ty_heights T).
    Proof.
      intros Hz. assert (tagged_fixed R Rs = true) as Hfx.
      { rewrite /niche_heights in Hz. destruct (tagged_fixed R Rs); [done|].
        have := length_niche_base_heights. have := niche_room_pos.
        destruct niche_base_heights; simpl; [lia|]. intros _ _.
        apply Forall_cons in Hz as [? _]. lia. }
      split; [done|]. intros T HT. rewrite /niche_heights Hfx /niche_base_heights in Hz.
      by apply (max_heights_zero_inv room (R :: Rs)); [apply untagged_rooms|..].
    Qed.

    Lemma niche_decode_rep v q ws :
      niche_rep v q ws ⊢
      ⌜ctors_filled R Rs v → Forall (λ h, h = O) niche_heights →
       (room = O → tagged_fixed R Rs = true) → niche_decode ws = Some v⌝.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). iIntros "Hr".
      iAssert ⌜ctors_index R Rs v = held →
        ∀ j, j < length Rs →
        take width (drop at' ws) ≠ tag_words width (low + j)⌝%I as %Hheld.
      { iIntros (Hi). by iApply (niche_rep_held_words with "Hr"). }
      rewrite niche_rep_chosen //. iDestruct "Hr" as "(%ws1 & %ws2 & [-> [_ [_ %Hwin]]] & H & _)".
      iDestruct (ty_decode_rep with "H") as %Hd. iDestruct (ty_rep_size with "H") as %Hs.
      iPureIntro. intros Hf Hz _. destruct (niche_heights_zero Hz) as [Hfx HTz].
      have HT := chosen_in _ _ _ _ _ Hc.
      have Ha : ty_decode T (take (ty_size T) (ws1 ++ ws2)) = Some a.
      { rewrite take_app_length' //. apply Hd.
        - by rewrite -(chosen_filled _ _ _ _ _ Hc).
        - by apply HTz.
        - intros _. by apply (tagged_fixed_in R Rs). }
      rewrite /niche_decode. destruct (decide (ctors_index R Rs v = held)) as [Hi|Hi].
      - rewrite (proj2 (list_find_None _ _)).
        + rewrite -Hi. by apply (chosen_decode _ _ _ _ _ Hc).
        + apply Forall_forall. intros j Hj%elem_of_seq. apply (Hheld Hi). lia.
      - destruct (niche_value_place v Hi) as [Hval Hp].
        specialize (Hwin Hi). rewrite Hval in Hwin.
        destruct (list_find_elem_of
          (λ j, take width (drop at' (ws1 ++ ws2)) = tag_words width (low + j))
          (seq 0 (length Rs)) (niche_place held (ctors_index R Rs v))) as [[i j] Hfind];
          [apply elem_of_seq; lia|done|].
        rewrite Hfind. apply list_find_Some in Hfind as (Hij & Hj & _).
        apply lookup_seq in Hij as [-> Hlt].
        rewrite Hwin in Hj. apply niche_words_inj in Hj; [|done|lia].
        rewrite Nat.add_0_l in Hj. rewrite /= -Hj niche_ctor_place //.
        by apply (chosen_decode _ _ _ _ _ Hc).
    Qed.

    Lemma niche_bytes_known v1 v2 :
      niche_wf v1 → niche_wf v2 → ctors_filled R Rs v1 → ctors_filled R Rs v2 →
      niche_heights = replicate room 0 →
      bytes_below (niche_bytes v1) (niche_bytes v2) → v1 = v2.
    Proof.
      intros [W1 N1] [W2 N2] F1 F2 Hh Hb.
      destruct niche_heights_zero as [Hfx HTz]; [rewrite Hh; by apply Forall_replicate|].
      assert (ctors_index R Rs v1 = ctors_index R Rs v2) as Hidx.
      { rewrite /niche_bytes in Hb.
        destruct (decide (ctors_index R Rs v1 = held)) as [Hi1|Hi1],
          (decide (ctors_index R Rs v2 = held)) as [Hi2|Hi2]; [congruence|..].
        - exfalso. destruct (niche_value_place v2 Hi2) as [Hv Hp].
          destruct (N1 Hi1 _ Hp) as (i & b & Hi & Hb1 & Hd).
          apply (lookup_app_l_Some _ (replicate (room - ctors_size R Rs v1) None)) in Hb1.
          destruct (Forall2_lookup_l _ _ _ _ _ Hb Hb1) as (o & Ho & Hs).
          rewrite lookup_window in Ho; [|by rewrite length_tag_bytes].
          rewrite Hv tag_bytes_digits in Ho.
          specialize (Hs b eq_refl). subst o.
          destruct (digits (low + niche_place held (ctors_index R Rs v2)) width !! i);
            simplify_eq/=; done.
        - exfalso. destruct (niche_value_place v1 Hi1) as [Hv Hp].
          destruct (N2 Hi2 _ Hp) as (i & b & Hi & Hb2 & Hd).
          rewrite -Hv -tag_bytes_digits in Hd.
          destruct (lookup_lt_is_Some_2 (tag_bytes width (niche_value v1)) i) as [d Hdi];
            [by rewrite length_tag_bytes|].
          have Ho : (replicate at' None ++ (Some <$> tag_bytes width (niche_value v1)) ++
            replicate (room - at' - width) None) !! (at' + i) = Some (Some d).
          { by rewrite lookup_window ?Hdi // length_tag_bytes. }
          destruct (Forall2_lookup_l _ _ _ _ _ Hb Ho) as (o & Ho2 & Hs).
          specialize (Hs d eq_refl). subst o.
          rewrite (lookup_app_l_Some _ _ _ _ Hb2) in Ho2. by simplify_eq.
        - destruct (niche_value_place v1 Hi1) as [Hv1 Hp1].
          destruct (niche_value_place v2 Hi2) as [Hv2 Hp2].
          apply bytes_below_app in Hb as [_ Hb]; [|by rewrite !length_replicate].
          apply bytes_below_app in Hb as [Hb _]; [|by rewrite !length_fmap ?length_tag_bytes].
          apply bytes_below_some in Hb.
          apply (f_equal (fmap (λ b, LitV (byte_lit b)))) in Hb.
          change (tag_words width (niche_value v1) = tag_words width (niche_value v2)) in Hb.
          rewrite Hv1 Hv2 in Hb. apply niche_words_inj in Hb; [|done|done].
          by rewrite -(niche_ctor_place held (ctors_index R Rs v1)) // Hb niche_ctor_place. }
      destruct (chosen_same R Rs v1 v2 Hidx) as (T & a1 & a2 & Hc1 & Hc2 & Hv).
      have HT := chosen_in _ _ _ _ _ Hc1.
      rewrite (chosen_wf _ _ _ _ _ Hc1) in W1. rewrite (chosen_wf _ _ _ _ _ Hc2) in W2.
      rewrite (chosen_filled _ _ _ _ _ Hc1) in F1. rewrite (chosen_filled _ _ _ _ _ Hc2) in F2.
      apply Hv, (ty_bytes_known T a1 a2); try done.
      - rewrite -ty_heights_size. by apply zeros_replicate, HTz.
      - intros _. by apply (tagged_fixed_in R Rs).
      - destruct (decide (ctors_index R Rs v1 = held)) as [Hi|Hi].
        + rewrite /niche_bytes decide_True // decide_True -?Hidx // in Hb.
          rewrite (chosen_bytes _ _ _ _ _ Hc1) (chosen_bytes _ _ _ _ _ Hc2) in Hb.
          by apply bytes_below_app in Hb as [Hb _]; [|rewrite !ty_wf_bytes].
        + have Hz := niche_chosen_other _ _ _ Hc1 Hi.
          have H1 := ty_wf_bytes T a1 W1. have H2 := ty_wf_bytes T a2 W2.
          rewrite Hz in H1 H2. rewrite (nil_length_inv _ H1) (nil_length_inv _ H2). constructor.
    Qed.

    (** ** The view of a value through its layout *)

    Lemma niche_choice v :
      layout.choice (ctors_layout R Rs) (ctors_view R Rs v) = ctors_index R Rs v.
    Proof. destruct (chosen_exists R Rs v) as (T & a & Hc). apply (chosen_choice _ _ _ _ _ Hc). Qed.

    Lemma niche_view_bytes v :
      niche_wf v → fit room (serialize niche_layout (ctors_view R Rs v) 0) = niche_bytes v.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). intros [W _].
      rewrite (chosen_wf _ _ _ _ _ Hc) in W. have Hwin := niche_window.
      rewrite /niche_layout. cbn [serialize].
      rewrite /is_held niche_choice equal_decide /niche_bytes.
      case_decide as Hi; [rewrite bool_decide_true //|rewrite bool_decide_false //]; cbn [pick].
      - rewrite fit_fit // (chosen_serialize _ _ _ _ _ Hc) ty_view_serialize //.
        rewrite fit_pad; last first.
        { rewrite ty_wf_bytes //. by apply untagged_room_ge, (chosen_in _ _ _ _ _ Hc). }
        by rewrite (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc) ty_wf_bytes.
      - rewrite fit_fit // contents_fmap -tag_bytes_digits fit_pad; last first.
        { rewrite length_app length_replicate length_fmap length_tag_bytes. lia. }
        rewrite -app_assoc length_app length_replicate length_fmap length_tag_bytes
          Nat.sub_add_distr. done.
    Qed.

    Lemma niche_view_apart v :
      niche_wf v → whole niche_layout = true →
      laid_apart niche_layout (ctors_view R Rs v) = true.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). intros [W _] Hw.
      rewrite (chosen_wf _ _ _ _ _ Hc) in W.
      have HT := chosen_in _ _ _ _ _ Hc. cbn [whole niche_layout] in Hw.
      have HwT := ctors_whole R Rs T Hw HT.
      rewrite /laid_apart /niche_layout. cbn [apart_in size_of].
      rewrite !both_true !at_most_le equal_eq /is_held niche_choice equal_decide.
      split_and!; [done|done|apply niche_window|]. case_bool_decide; cbn [pick]; [|done].
      rewrite (chosen_apart _ _ _ _ _ Hc). apply apart_in_room.
      + apply ty_layout_sized.
      + by apply ty_view_apart.
      + rewrite ty_layout_size. by apply untagged_room_ge.
    Qed.

    Lemma niche_view_reads v bs (k : nat) :
      niche_wf v → Reads niche_layout (ctors_view R Rs v) bs k →
      bytes_read (niche_bytes v) (drop k bs).
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). intros [W _] Hr.
      rewrite (chosen_wf _ _ _ _ _ Hc) in W. cbn [Reads niche_layout] in Hr.
      rewrite /is_held niche_choice equal_decide in Hr. rewrite /niche_bytes /niche_value.
      destruct (decide (ctors_index R Rs v = held)) as [Hi|Hi];
        [rewrite bool_decide_true // in Hr|rewrite bool_decide_false // in Hr]; cbn [Pick] in Hr.
      - rewrite (chosen_reads _ _ _ _ _ Hc) in Hr.
        rewrite (chosen_bytes _ _ _ _ _ Hc).
        apply bytes_read_app; [by apply (ty_view_reads T a)|apply bytes_read_none].
      - apply bytes_read_app; [apply bytes_read_none|].
        rewrite length_replicate drop_drop.
        apply bytes_read_app; [|apply bytes_read_none].
        rewrite contents_fmap -tag_bytes_digits in Hr. by eapply bytes_read_take.
    Qed.

    Lemma niche_whole_fixed : whole niche_layout = true → tagged_fixed R Rs = true.
    Proof.
      intros Hw. rewrite /tagged_fixed forallb_forall. intros T HT%list_elem_of_In.
      by apply ty_whole_fixed, (ctors_whole R Rs).
    Qed.

    Lemma niche_whole_heights : whole niche_layout = true → niche_heights = replicate room 0.
    Proof.
      intros Hw. rewrite -niche_heights_size. apply zeros_replicate.
      rewrite /niche_heights niche_whole_fixed // /niche_base_heights.
      apply max_heights_zero. apply Forall_forall. intros T HT.
      rewrite ty_whole_heights; [by apply Forall_replicate|by apply (ctors_whole R Rs)].
    Qed.

    Lemma niche_whole_rep v q ws :
      whole niche_layout = true → niche_wf v → ctors_filled R Rs v →
      bytes_held (niche_bytes v) ws → Forall is_byte_val ws → ⊢ niche_rep v q ws.
    Proof.
      destruct (chosen_exists R Rs v) as (T & a & Hc). intros Hw [W N] F Hb Hbyte.
      rewrite (chosen_wf _ _ _ _ _ Hc) in W. rewrite (chosen_filled _ _ _ _ _ Hc) in F.
      have HwT := ctors_whole R Rs T Hw (chosen_in _ _ _ _ _ Hc).
      rewrite niche_rep_chosen //. rewrite /niche_bytes in Hb. case_decide as Hi.
      - rewrite (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc) in Hb.
        apply Forall2_app_inv_l in Hb as (ws1 & ws2 & H1 & H2 & ->).
        iExists ws1, ws2. iSplit.
        { iPureIntro. split_and!; [done| |done|done].
          apply Forall2_length in H2. by rewrite length_replicate in H2. }
        iSplit; [|done]. iApply ty_whole_rep; [done..|].
        by apply Forall_app in Hbyte as [? _].
      - have HT0 := niche_chosen_other _ _ _ Hc Hi.
        have Hl := Forall2_length _ _ _ Hb.
        rewrite !length_app !length_replicate length_fmap length_tag_bytes in Hl.
        have Hwin := niche_window.
        apply Forall2_app_inv_l in Hb as (w1 & wr & H1 & Hb & Hws).
        apply Forall2_app_inv_l in Hb as (w2 & w3 & H2 & _ & ->).
        apply bytes_held_some_inv in H2. apply Forall2_length in H1.
        rewrite length_replicate in H1.
        iExists [], ws. iSplit.
        { iPureIntro. split_and!; [done|rewrite HT0; lia|done|]. intros _.
          rewrite Hws drop_app_length' // take_app_length' //.
          by rewrite H2 length_fmap length_tag_bytes. }
        iSplit; [|done]. iApply ty_whole_rep; [done..| |constructor].
        have := ty_wf_bytes T a W. rewrite HT0. intros ->%nil_length_inv. constructor.
    Qed.

    Program Definition niche : type Σ := {|
      ty_car := ctors_car R Rs;
      ty_size := room;
      ty_rep := niche_rep;
      ty_fill := niche_fill;
      ty_empty := niche_empty;
      ty_heights := niche_heights;
      ty_ghost := niche_ghost;
      ty_code := tagged_code R Rs;
      ty_align := ctors_align R Rs;
      ty_bytes := niche_bytes;
      ty_filled := ctors_filled R Rs;
      ty_fixed := tagged_fixed R Rs;
      ty_wf := niche_wf;
      ty_decode := niche_decode;
      ty_layout := niche_layout;
      ty_view := ctors_view R Rs;
      ty_erased := false;
    |}.
    Next Obligation. apply niche_rep_size. Qed.
    Next Obligation. apply niche_fill_size. Qed.
    Next Obligation. apply niche_empty_size. Qed.
    Next Obligation. apply niche_heights_size. Qed.
    Next Obligation. apply niche_ghost_heights. Qed.
    Next Obligation. apply niche_fill_mark. Qed.
    Next Obligation. apply niche_agree. Qed.
    Next Obligation. apply niche_join. Qed.
    Next Obligation. apply ctors_align_is_align. Qed.
    Next Obligation. apply round_up_spec, is_align_pos, ctors_align_is_align. Qed.
    Next Obligation. apply niche_wf_bytes. Qed.
    Next Obligation. apply niche_rep_wf. Qed.
    Next Obligation. apply niche_filled_fill. Qed.
    Next Obligation.
      iIntros (v q ws) "H". iDestruct (niche_rep_bytes with "H") as %Hb. auto.
    Qed.
    Next Obligation.
      iIntros (v1 v2 q1 q2 ws1 ws2) "_ _ !%". intros _ Hz. have := niche_room_pos. lia.
    Qed.
    Next Obligation. apply niche_decode_rep. Qed.
    Next Obligation. apply niche_rep_bytes. Qed.
    Next Obligation. intros. by apply niche_bytes_known. Qed.
    Next Obligation. iIntros (v q ws) "(%ws1 & %ws2 & _ & _ & $)". Qed.
    Next Obligation. done. Qed.
    Next Obligation. done. Qed.
    Next Obligation. done. Qed.
    Next Obligation. by intros [=]. Qed.
    Next Obligation.
      intros v [W _] F. destruct (chosen_exists R Rs v) as (T & a & Hc).
      rewrite (chosen_wf _ _ _ _ _ Hc) in W. rewrite (chosen_filled _ _ _ _ _ Hc) in F.
      cbn [FilledRep niche_layout]. rewrite (chosen_filled_rep _ _ _ _ _ Hc).
      by apply ty_view_filled.
    Qed.
    Next Obligation.
      intros v [W _] F. destruct (chosen_exists R Rs v) as (T & a & Hc).
      rewrite (chosen_wf _ _ _ _ _ Hc) in W. rewrite (chosen_filled _ _ _ _ _ Hc).
      cbn [FilledRep niche_layout] in F. rewrite (chosen_filled_rep _ _ _ _ _ Hc) in F.
      by apply ty_filled_view.
    Qed.
    Next Obligation.
      intros v [W _]. destruct (chosen_exists R Rs v) as (T & a & Hc).
      rewrite (chosen_wf _ _ _ _ _ Hc) in W.
      cbn [BoundedRep niche_layout]. rewrite (chosen_bounded _ _ _ _ _ Hc).
      by apply ty_view_bounded.
    Qed.
    Next Obligation. apply niche_view_bytes. Qed.
    Next Obligation. apply niche_view_apart. Qed.
    Next Obligation. apply niche_view_reads. Qed.
    Next Obligation. apply niche_whole_heights. Qed.
    Next Obligation. apply niche_whole_fixed. Qed.
    Next Obligation. intros. by iApply niche_whole_rep. Qed.
    Next Obligation. by intros ? [=]. Qed.
    Next Obligation. by intros ? [=]. Qed.
    Next Obligation.
      intros v q ws. destruct (chosen_exists R Rs v) as (T & a & Hc).
      rewrite /= niche_rep_chosen //. apply _.
    Qed.
  End niche.

  (** A tag of [S (length Rs)] constructors at the width [w] leaves out
      every number from [S (length Rs)] below [2^(8 w)] ([lang.md] 5). *)
  Lemma tagged_leaves_out R Rs w Hw Hn (v : ctors_car R Rs) (n : nat) :
    S (length Rs) ≤ n → (Z.of_nat n < 256 ^ Z.of_nat w)%Z →
    leaves_out (tagged R Rs w Hw Hn) 0 w n v.
  Proof.
    intros Hn1 Hn2. rewrite /leaves_out /=. rewrite /tagged_bytes.
    have Hne : digits (ctors_index R Rs v) w ≠ digits n w.
    { rewrite -!tag_bytes_digits. intros Heq.
      apply tag_bytes_inj in Heq; [|by apply tagged_index_bound|done].
      have := ctors_index_lt R Rs v. lia. }
    destruct (digits_differ _ _ _ Hne) as (i & b & Hi & Hb & Hd).
    exists i, b. split_and!; [done| |done].
    rewrite lookup_app_l; [|rewrite length_fmap length_tag_bytes; lia].
    by rewrite list_lookup_fmap tag_bytes_digits Hb.
  Qed.

  (** An address of a [Ref] is never 0: its first piece is no number. *)
  Lemma ref_leaves_out T (l : loc) : leaves_out (ref T) 0 8 0 l.
  Proof. exists 0, (Piece l 0). split_and!; [lia|done|]. cbn. intros [=]. Qed.

  (** ** Niches of a proof, and of a field *)

  (** The bytes of a number are its bytes modulo [2^(8 w)]. *)
  Lemma digits_mod_pow (m w : nat) : digits (m `mod` 256 ^ w) w = digits m w.
  Proof.
    rewrite !digits_byte_of. apply list_fmap_ext. intros i j Hj.
    apply lookup_seq in Hj as [-> Hj]. f_equal.
    rewrite Nat2Z.inj_mod Nat2Z.inj_pow. by apply byte_of_mod.
  Qed.

  (** Below [2^(8 w)], two numbers of one digits are one. *)
  Lemma digits_inj (n m w : nat) :
    (Z.of_nat n < 256 ^ Z.of_nat w)%Z → (Z.of_nat m < 256 ^ Z.of_nat w)%Z →
    digits n w = digits m w → n = m.
  Proof.
    intros Hn Hm Heq%digits_mod. apply Nat2Z.inj.
    rewrite !Z.mod_small in Heq; lia.
  Qed.

  (** The bytes of a number avoid those of any other number below
      [2^(8 w)]. *)
  Lemma digits_avoid (n m w : nat) :
    n ≠ m → (Z.of_nat n < 256 ^ Z.of_nat w)%Z → (Z.of_nat m < 256 ^ Z.of_nat w)%Z →
    bytes_avoid (Some <$> digits n w) 0 w m.
  Proof.
    intros Hne Hn Hm.
    destruct (digits_differ n m w) as (i & b & Hi & Hb & Hd).
    { intros Heq. by apply Hne, (digits_inj n m w). }
    exists i, b. split_and!; [done| |done]. by rewrite list_lookup_fmap Hb.
  Qed.

  (** The numbers the niche shape takes below a bound [lo ..= hi] of a
      scalar of [w] bytes: the [k] just below [lo], counting down and
      wrapping, are [low + j] for [j] below [k], where [low + k] is [lo]
      modulo [2^(8 w)] ([lang.md] 5). Where [k] values fit outside the
      bound, each of them is outside it. *)
  Lemma taken_outside (lo hi low k j M : Z) :
    (0 ≤ lo ≤ hi)%Z → (hi < M)%Z → (k + (hi - lo + 1) ≤ M)%Z →
    (0 ≤ low)%Z → ((low + k) `mod` M = lo)%Z → (0 ≤ j < k)%Z →
    ((low + j) `mod` M < lo ∨ hi < (low + j) `mod` M)%Z.
  Proof.
    intros Hb HM Hk Hl Hlow Hj. assert (0 < M)%Z by lia.
    assert ((low + j) `mod` M = (lo - (k - j)) `mod` M)%Z as ->.
    { rewrite -Hlow Zminus_mod_idemp_l. f_equal. lia. }
    destruct (decide (k - j ≤ lo)%Z).
    - left. rewrite Z.mod_small; lia.
    - right. rewrite -(Z.mod_unique (lo - (k - j)) M (-1) (lo - (k - j) + M)); lia.
  Qed.

  (** A field of an unsigned integer of [w] bytes whose value a proof
      beside it holds in [lo ..= hi] ([lang.md] 5, the niche of a scalar)
      leaves out every number below [2^(8 w)] outside the bound. *)
  Lemma integer_leaves_out w Hk (z : Z) (m : nat) (lo hi : Z) :
    (0 ≤ lo ≤ z)%Z → (z ≤ hi)%Z → (hi < 256 ^ Z.of_nat w)%Z →
    (Z.of_nat m < 256 ^ Z.of_nat w)%Z → (Z.of_nat m < lo ∨ hi < Z.of_nat m)%Z →
    leaves_out (integer false w Hk) 0 w m z.
  Proof.
    intros Hlo Hhi HM Hm Hout. rewrite /leaves_out /=.
    assert (num_bytes z w = digits (Z.to_nat z) w) as ->.
    { by rewrite digits_byte_of Z2Nat.id; [|lia]. }
    apply digits_avoid; lia.
  Qed.

  (** So it leaves out each number the niche shape takes below the bound. *)
  Lemma integer_leaves_out_taken w Hk (z : Z) (lo hi : Z) (low k j : nat) :
    (0 ≤ lo ≤ z)%Z → (z ≤ hi)%Z → (hi < 256 ^ Z.of_nat w)%Z →
    (Z.of_nat k + (hi - lo + 1) ≤ 256 ^ Z.of_nat w)%Z →
    ((Z.of_nat low + Z.of_nat k) `mod` 256 ^ Z.of_nat w = lo)%Z → j < k →
    leaves_out (integer false w Hk) 0 w (low + j) z.
  Proof.
    intros Hlo Hhi HM Hk' Hlow Hj. rewrite /leaves_out /bytes_avoid -digits_mod_pow.
    apply (integer_leaves_out w Hk z _ lo hi); [lia..| |].
    - rewrite Nat2Z.inj_mod Nat2Z.inj_pow. apply Z.mod_pos_bound. lia.
    - rewrite Nat2Z.inj_mod Nat2Z.inj_pow Nat2Z.inj_add.
      apply (taken_outside lo hi (Z.of_nat low) (Z.of_nat k)); lia.
  Qed.

  (** [NonZero]: a field that a proof holds above 0 leaves out 0, the one
      number of [Option] over it. *)
  Lemma integer_leaves_out_zero w Hk (z : Z) :
    (0 < z < 256 ^ Z.of_nat w)%Z → leaves_out (integer false w Hk) 0 w 0 z.
  Proof.
    intros Hz. apply (integer_leaves_out w Hk z 0 1 (256 ^ Z.of_nat w - 1)); lia.
  Qed.

  Lemma lookup_app_plus {A} (l1 l2 : list A) (i : nat) : (l1 ++ l2) !! (length l1 + i) = l2 !! i.
  Proof. rewrite lookup_app_r; [|lia]. f_equal. lia. Qed.

  (** The field [k] of a record, of the value [vs], leaves out [n] at
      [at'] in its own bytes. *)
  Fixpoint field_leaves_out (Ts : list (type Σ)) (k at' width n : nat) :
      fields Ts → Prop :=
    match Ts with
    | [] => λ _, False
    | T :: Ts => λ vs,
        match k with
        | 0 => leaves_out T at' width n vs.1
        | S k => field_leaves_out Ts k at' width n vs.2
        end
    end.

  Lemma field_leaves_out_lt Ts k at' width n vs :
    field_leaves_out Ts k at' width n vs → k < length Ts.
  Proof.
    revert k vs. induction Ts as [|T Ts IH]; intros [|k] vs; simpl; [done|done|lia|].
    intros Hk. apply IH in Hk. lia.
  Qed.

  Lemma struct_offsets_ge o fs k : k < length fs → o ≤ nth k (struct_offsets o fs) 0.
  Proof.
    revert o k. induction fs as [|[s a] fs IH]; intros o [|k] Hk; simpl in *; [lia|lia|..].
    - rewrite /round_up. lia.
    - etrans; [|apply IH; lia]. rewrite /round_up. lia.
  Qed.

  Lemma fields_leaves_out A o Ts (vs : fields Ts) k at' width n :
    fields_wf Ts vs → field_leaves_out Ts k at' width n vs →
    bytes_avoid (fields_bytes A o Ts vs) (nth k (struct_offsets o (layout Ts)) 0 - o + at')
      width n.
  Proof.
    revert o k vs. induction Ts as [|T Ts IH]; intros o [|k] vs Wvs Hk; [done|done|..].
    - destruct Hk as (i & b & Hi & Hb & Hd). exists i, b. split_and!; [done| |done].
      cbn [fields_bytes layout fmap list_fmap struct_offsets nth].
      replace (round_up o (ty_align T) - o + at' + i)
        with (length (replicate (pad o (ty_align T)) (@None byte)) + (at' + i))
        by (rewrite length_replicate /round_up; lia).
      rewrite lookup_app_plus. by apply lookup_app_l_Some.
    - destruct Wvs as [W1 Ws]. have Hlt := field_leaves_out_lt _ _ _ _ _ _ Hk.
      destruct (IH (next o T) k vs.2 Ws Hk) as (i & b & Hi & Hb & Hd).
      exists i, b. split_and!; [done| |done].
      cbn [fields_bytes layout fmap list_fmap struct_offsets nth].
      change ((λ T, (ty_size T, ty_align T)) <$> Ts) with (layout Ts).
      have Hlen : length (layout Ts) = length Ts by apply length_fmap. simpl in Hlt.
      have Hge := struct_offsets_ge (next o T) (layout Ts) k ltac:(lia).
      rewrite /next in Hge Hb |- *. rewrite app_assoc.
      replace (nth k (struct_offsets (round_up o (ty_align T) + ty_size T) (layout Ts)) 0
          - o + at' + i)
        with (length (replicate (pad o (ty_align T)) (@None byte) ++ ty_bytes T vs.1) +
          (nth k (struct_offsets (round_up o (ty_align T) + ty_size T) (layout Ts)) 0 -
            (round_up o (ty_align T) + ty_size T) + at' + i)); last first.
      { rewrite length_app length_replicate (ty_wf_bytes T _ W1) /round_up.
        rewrite /round_up in Hge. lia. }
      by rewrite lookup_app_plus.
  Qed.

  (** A record leaves out what one of its fields leaves out, at the offset
      of the field ([lang.md] 5: the niche of a record is the niche of one
      of its fields). *)
  Lemma record_leaves_out Ts (vs : fields Ts) k at' width n :
    fields_wf Ts vs → field_leaves_out Ts k at' width n vs →
    leaves_out (record Ts) (nth k (record_offsets Ts) 0 + at') width n vs.
  Proof.
    intros W Hk. rewrite /leaves_out /=.
    have := fields_leaves_out (record_align Ts) 0 Ts vs k at' width n W Hk.
    by rewrite /record_offsets Nat.sub_0_r.
  Qed.

  (** The record of [.Some] of [Option(Ref(T))], whose first field is the
      address, leaves out 0 at offset 0. *)
  Lemma record_ref_leaves_out T Ts (vs : fields (ref T :: Ts)) :
    fields_wf (ref T :: Ts) vs → leaves_out (record (ref T :: Ts)) 0 8 0 vs.
  Proof.
    intros W. apply (record_leaves_out (ref T :: Ts) vs 0 0 8 0 W), ref_leaves_out.
  Qed.

  (** A value of [held] whose record leaves out every number taken carries
      what the niche shape asks of it. *)
  Lemma niche_free_leaves_out R Rs held at' width low (v : ctors_car R Rs) :
    (∀ T a, chosen R Rs v T a → ctors_index R Rs v = held →
      ∀ j, j < length Rs → leaves_out T at' width (low + j) a) →
    niche_free R Rs held at' width low v.
  Proof.
    intros H Hi j Hj. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite (chosen_bytes _ _ _ _ _ Hc). by apply H.
  Qed.

End variants.
