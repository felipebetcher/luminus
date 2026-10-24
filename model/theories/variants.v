(** The types of several constructors.

    Section 5 of [lang.md] lays out a type of several constructors in the
    program in one of three shapes: with a tag, one word at offset 0 that
    holds the number of the constructor, then the fields of each
    constructor as a struct of its own at one offset; with no tag, where its
    indices leave one constructor at each instance; and in one word, where
    one constructor has no leaf in the program and the other has one
    address. A constructor holds tokens and erased values as any record
    does, so [run], which reads plain bytes, does not reach these. This file
    gives a [type] for each shape, over the [type]s of the records of the
    constructors, with the laws of [types.v]. *)

From luminus Require Import layout.
From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Export types.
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

  (** One word at offset 0 holds the number of the constructor. Every
      constructor starts at one offset, the first after the tag that the
      largest alignment among them divides. The alignment is the largest of
      the word's and theirs, and the size is that offset plus the largest of
      their sizes, rounded up to the alignment ([lang.md] 5). Past the end
      of a constructor, up to the size, is padding. *)
  Definition tagged_start R Rs : nat := round_up 8 (ctors_align R Rs).
  Definition tagged_align R Rs : nat := 8 `max` ctors_align R Rs.
  Definition tagged_size R Rs : nat :=
    round_up (tagged_start R Rs + ctors_max R Rs) (tagged_align R Rs).
  Definition tagged_room R Rs : nat := tagged_size R Rs - tagged_start R Rs.

  Lemma tagged_align_is_align R Rs : is_align (tagged_align R Rs).
  Proof. apply is_align_max; [apply is_align_8|apply ctors_align_is_align]. Qed.

  Lemma tagged_start_ge R Rs : 8 ≤ tagged_start R Rs.
  Proof.
    rewrite /tagged_start.
    destruct (round_up_spec 8 (ctors_align R Rs)) as [_ ?];
      [apply is_align_pos, ctors_align_is_align|lia].
  Qed.

  Lemma tagged_size_ge R Rs : tagged_start R Rs + ctors_max R Rs ≤ tagged_size R Rs.
  Proof.
    rewrite /tagged_size.
    destruct (round_up_spec (tagged_start R Rs + ctors_max R Rs) (tagged_align R Rs))
      as [_ ?]; [apply is_align_pos, tagged_align_is_align|lia].
  Qed.

  Lemma tagged_room_ge R Rs T : T ∈ R :: Rs → ty_size T ≤ tagged_room R Rs.
  Proof.
    intros HT. have := ctors_max_le R Rs T HT. have := tagged_size_ge R Rs.
    rewrite /tagged_room. lia.
  Qed.

  Lemma tagged_rooms R Rs : Forall (λ T, ty_size T ≤ tagged_room R Rs) (R :: Rs).
  Proof. apply Forall_forall. intros T HT. by apply tagged_room_ge. Qed.

  Lemma tagged_size_room R Rs : tagged_size R Rs = tagged_start R Rs + tagged_room R Rs.
  Proof. have := tagged_size_ge R Rs. rewrite /tagged_room. lia. Qed.

  (** The tag: the number of the constructor, in eight bytes, lowest first. *)
  Definition tag_bytes (i : nat) : list byte := num_bytes (Z.of_nat i) 8.
  Definition tag_words (i : nat) : list val := (λ b, LitV (byte_lit b)) <$> tag_bytes i.

  Lemma length_tag_bytes i : length (tag_bytes i) = 8.
  Proof. apply num_bytes_length. Qed.
  Lemma length_tag_words i : length (tag_words i) = 8.
  Proof. by rewrite /tag_words length_fmap length_tag_bytes. Qed.

  Lemma tag_bytes_ok i : Forall byte_ok (tag_bytes i).
  Proof. apply num_bytes_ok. Qed.

  (** The tag is the [digits] of the layout of the checker. *)
  Lemma tag_bytes_digits i : tag_bytes i = digits i 8.
  Proof. by rewrite digits_byte_of. Qed.

  Local Instance byte_words_inj : Inj (=) (=) (λ b, LitV (byte_lit b)).
  Proof. intros ?? [= ?%(inj byte_lit)]. done. Qed.

  (** Two tags of numbers of 64 bits are one where their numbers are. *)
  Lemma tag_bytes_inj i j :
    (Z.of_nat i < 256 ^ 8)%Z → (Z.of_nat j < 256 ^ 8)%Z →
    tag_bytes i = tag_bytes j → i = j.
  Proof.
    intros Hi Hj Heq. apply Nat2Z.inj.
    apply (num_bytes_inj false 8); [rewrite /in_width /=; lia..|done].
  Qed.

  Lemma tag_words_inj i j :
    (Z.of_nat i < 256 ^ 8)%Z → (Z.of_nat j < 256 ^ 8)%Z →
    tag_words i = tag_words j → i = j.
  Proof. intros Hi Hj Heq%(inj (fmap _)). by apply tag_bytes_inj. Qed.

  (** The words of the tag read back as its number. *)
  Lemma tag_decode i :
    (Z.of_nat i < 256 ^ 8)%Z →
    (vals_to_bytes (tag_words i) ≫= num_decode false 8) = Some (Z.of_nat i).
  Proof.
    intros Hi. rewrite /tag_words vals_bytes /=. apply num_decode_bytes.
    rewrite /in_width /=. lia.
  Qed.

  (** The readings of a value of a type with a tag. *)
  Definition tagged_rep R Rs (v : ctors_car R Rs) q ws : vProp Σ :=
    (∃ ws1 ws2 ws3,
      ⌜ws = tag_words (ctors_index R Rs v) ++ ws1 ++ ws2 ++ ws3 ∧
       length ws1 = tagged_start R Rs - 8 ∧
       length ws3 = tagged_room R Rs - ctors_size R Rs v⌝ ∗
      ctors_rep R Rs v q ws2 ∗ ⌜Forall is_byte_val ws⌝)%I.

  Definition tagged_fill R Rs (v : ctors_car R Rs) : list nat :=
    replicate 8 0 ++ replicate (tagged_start R Rs - 8) 1 ++ ctors_fill R Rs v ++
    replicate (tagged_room R Rs - ctors_size R Rs v) 1.

  Definition tagged_bytes R Rs (v : ctors_car R Rs) : list (option byte) :=
    (Some <$> tag_bytes (ctors_index R Rs v)) ++ replicate (tagged_start R Rs - 8) None ++
    ctors_bytes R Rs v ++ replicate (tagged_room R Rs - ctors_size R Rs v) None.

  (** The type keeps a level of its own on each cell, which holds the value
      as an erased value, where a constructor is not fixed. *)
  Definition tagged_fixed R Rs : bool := forallb ty_fixed (R :: Rs).

  Definition tagged_code R Rs (v : ctors_car R Rs) : erasure :=
    GenNode (ctors_index R Rs v) [ctors_code R Rs v].

  Definition tagged_base_heights R Rs : list nat :=
    replicate (tagged_start R Rs) 0 ++ max_heights (tagged_room R Rs) (R :: Rs).

  Definition tagged_base_ghost R Rs (v : ctors_car R Rs) : list (list erasure) :=
    replicate (tagged_start R Rs) [] ++
    raise (ctors_ghost R Rs v ++ replicate (tagged_room R Rs - ctors_size R Rs v) [])
      (max_heights (tagged_room R Rs) (R :: Rs)).

  Definition tagged_heights R Rs : list nat :=
    if tagged_fixed R Rs then tagged_base_heights R Rs else S <$> tagged_base_heights R Rs.

  Definition tagged_ghost R Rs (v : ctors_car R Rs) : list (list erasure) :=
    if tagged_fixed R Rs then tagged_base_ghost R Rs v
    else tops (tagged_code R Rs v) (tagged_base_ghost R Rs v).

  Definition tagged_decode R Rs (ws : list val) : option (ctors_car R Rs) :=
    z ← vals_to_bytes (take 8 ws) ≫= num_decode false 8;
    ctors_decode R Rs (Z.to_nat z) (drop (tagged_start R Rs) ws).

  Definition tagged_layout R Rs : Layout :=
    Tagged (ctors_layout R Rs) (tagged_start R Rs) (tagged_size R Rs) (tagged_align R Rs).

  (** ** Each reading at the constructor of the value *)

  Lemma tagged_rep_chosen R Rs v T a q ws :
    chosen R Rs v T a →
    tagged_rep R Rs v q ws ⊣⊢
    ∃ ws1 ws2 ws3,
      ⌜ws = tag_words (ctors_index R Rs v) ++ ws1 ++ ws2 ++ ws3 ∧
       length ws1 = tagged_start R Rs - 8 ∧
       length ws3 = tagged_room R Rs - ty_size T⌝ ∗
      ty_rep T a q ws2 ∗ ⌜Forall is_byte_val ws⌝.
  Proof.
    intros Hc. rewrite /tagged_rep (chosen_size _ _ _ _ _ Hc).
    iSplit; iIntros "(%ws1 & %ws2 & %ws3 & Hp & H & Hb)";
      iExists ws1, ws2, ws3; iFrame "Hp Hb"; by iApply (chosen_rep _ _ _ _ _ Hc).
  Qed.

  Lemma tagged_rep_size R Rs v q ws :
    tagged_rep R Rs v q ws ⊢ ⌜length ws = tagged_size R Rs⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & [-> [%H1 %H3]] & H & _)".
    iDestruct (ty_rep_size with "H") as %H2. iPureIntro.
    have := tagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc).
    have := tagged_start_ge R Rs. have := tagged_size_room R Rs.
    rewrite !length_app length_tag_words. lia.
  Qed.

  Lemma tagged_fill_size R Rs v q ws :
    tagged_rep R Rs v q ws ⊢ ⌜length (tagged_fill R Rs v) = tagged_size R Rs⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & _ & H & _)".
    iDestruct (ty_fill_size with "H") as %H2. iPureIntro.
    have := tagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc).
    have := tagged_start_ge R Rs. have := tagged_size_room R Rs.
    rewrite /tagged_fill (chosen_fill _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc)
      !length_app !length_replicate. lia.
  Qed.

  Lemma length_tagged_base_heights R Rs :
    length (tagged_base_heights R Rs) = tagged_size R Rs.
  Proof.
    rewrite /tagged_base_heights length_app length_replicate length_max_heights;
      [|apply tagged_rooms]. by rewrite tagged_size_room.
  Qed.

  Lemma tagged_heights_size R Rs : length (tagged_heights R Rs) = tagged_size R Rs.
  Proof.
    rewrite /tagged_heights. destruct (tagged_fixed R Rs);
      by rewrite ?length_fmap length_tagged_base_heights.
  Qed.

  (** The levels of the cells of a constructor, with blank levels up to the
      heights of the type, keep the heights of the type. *)
  Lemma tagged_base_ghost_heights R Rs v T a q ws :
    chosen R Rs v T a → ty_rep T a q ws ⊢
    ⌜length <$> tagged_base_ghost R Rs v = tagged_base_heights R Rs⌝.
  Proof.
    intros Hc. iIntros "H". iDestruct (ty_ghost_heights with "H") as %Hg. iPureIntro.
    have HT := chosen_in _ _ _ _ _ Hc.
    rewrite /tagged_base_ghost /tagged_base_heights fmap_app fmap_replicate.
    f_equal. apply raise_heights.
    rewrite (chosen_ghost _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc).
    have Hle := max_heights_ge (tagged_room R Rs) (R :: Rs) T (tagged_rooms R Rs) HT.
    rewrite /ctor_heights -Hg in Hle.
    apply Forall2_fmap_l. by rewrite fmap_app fmap_replicate.
  Qed.

  Lemma tagged_ghost_heights R Rs v q ws :
    tagged_rep R Rs v q ws ⊢ ⌜length <$> tagged_ghost R Rs v = tagged_heights R Rs⌝.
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

  Lemma tagged_index_bound R Rs v :
    (Z.of_nat (length Rs) < 256 ^ 8)%Z → (Z.of_nat (ctors_index R Rs v) < 256 ^ 8)%Z.
  Proof. have := ctors_index_lt R Rs v. lia. Qed.

  (** The levels of a constructor are read back from the levels of the
      type, where the two values keep as many at each cell. *)
  Lemma tagged_base_ghost_inj R Rs v1 v2 T a1 a2 :
    chosen R Rs v1 T a1 → chosen R Rs v2 T a2 →
    length <$> ty_ghost T a1 = ty_heights T → length <$> ty_ghost T a2 = ty_heights T →
    tagged_base_ghost R Rs v1 = tagged_base_ghost R Rs v2 → ty_ghost T a1 = ty_ghost T a2.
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
      have := tagged_room_ge R Rs T HT. lia.
  Qed.

  Lemma tagged_agree R Rs v1 v2 q1 q2 ws :
    (Z.of_nat (length Rs) < 256 ^ 8)%Z →
    tagged_rep R Rs v1 q1 ws -∗ tagged_rep R Rs v2 q2 ws -∗
    ⌜tagged_fill R Rs v1 = tagged_fill R Rs v2 →
     tagged_ghost R Rs v1 = tagged_ghost R Rs v2 →
     (tagged_size R Rs = O → tagged_code R Rs v1 = tagged_code R Rs v2) → v1 = v2⌝.
  Proof.
    iIntros (Hn) "H1 H2".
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
        assert (tagged_base_ghost R Rs v1 ≠ []) as Hne.
        { intros Hnil. have := tagged_start_ge R Rs.
          rewrite /tagged_base_ghost in Hnil. destruct (tagged_start R Rs); [lia|done]. }
        specialize (Ht Hne). rewrite /tagged_code in Ht. simplify_eq.
        by rewrite -(chosen_code _ _ _ _ _ Hc1) -(chosen_code _ _ _ _ _ Hc2).
  Qed.

  Lemma tagged_join R Rs v p q ws :
    tagged_rep R Rs v p ws -∗ tagged_rep R Rs v q ws -∗ tagged_rep R Rs v (p + q) ws.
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

  Lemma tagged_wf_bytes R Rs v :
    tagged_wf R Rs v → length (tagged_bytes R Rs v) = tagged_size R Rs.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /tagged_wf /tagged_bytes (chosen_wf _ _ _ _ _ Hc) (chosen_bytes _ _ _ _ _ Hc)
      (chosen_size _ _ _ _ _ Hc).
    intros Hw. have := ty_wf_bytes T a Hw. have := tagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc).
    have := tagged_start_ge R Rs. have := tagged_size_room R Rs.
    rewrite !length_app !length_replicate length_fmap length_tag_bytes. lia.
  Qed.

  Lemma tagged_rep_wf R Rs v q ws : tagged_rep R Rs v q ws ⊢ ⌜tagged_wf R Rs v⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & _ & H & _)". iDestruct (ty_rep_wf with "H") as %Hw.
    iPureIntro. by rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc).
  Qed.

  Lemma tagged_filled_fill R Rs v :
    tagged_filled R Rs v → tagged_fill R Rs v = byte_mark <$> tagged_bytes R Rs v.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /tagged_filled /tagged_fill /tagged_bytes (chosen_filled _ _ _ _ _ Hc)
      (chosen_fill _ _ _ _ _ Hc) (chosen_bytes _ _ _ _ _ Hc). intros Hf.
    rewrite !fmap_app byte_mark_some length_tag_bytes !byte_mark_none.
    by rewrite (ty_filled_fill T a Hf).
  Qed.

  (** The words of a value hold the bytes it defines, given those of its
      constructor. *)
  Lemma tagged_bytes_held R Rs v T a ws1 ws2 ws3 :
    chosen R Rs v T a →
    length ws1 = tagged_start R Rs - 8 → length ws3 = tagged_room R Rs - ty_size T →
    bytes_held (ty_bytes T a) ws2 →
    bytes_held (tagged_bytes R Rs v) (tag_words (ctors_index R Rs v) ++ ws1 ++ ws2 ++ ws3).
  Proof.
    intros Hc H1 H3 H2. rewrite /tagged_bytes (chosen_bytes _ _ _ _ _ Hc)
      (chosen_size _ _ _ _ _ Hc).
    apply bytes_held_app; [apply bytes_held_some, tag_bytes_ok|].
    apply bytes_held_app; [by apply bytes_held_none|].
    apply bytes_held_app; [done|by apply bytes_held_none].
  Qed.

  Lemma tagged_filled_rep R Rs v q ws :
    tagged_rep R Rs v q ws ⊢ ⌜tagged_filled R Rs v → bytes_held (tagged_bytes R Rs v) ws⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & [-> [%H1 %H3]] & H & _)".
    iDestruct (ty_filled_rep with "H") as %Hf. iPureIntro.
    rewrite /tagged_filled (chosen_filled _ _ _ _ _ Hc). intros HF.
    apply (tagged_bytes_held _ _ _ T a); auto.
  Qed.

  Lemma tagged_rep_bytes R Rs v q ws :
    tagged_rep R Rs v q ws ⊢ ⌜bytes_held (tagged_bytes R Rs v) ws⌝.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & [-> [%H1 %H3]] & H & _)".
    iDestruct (ty_rep_bytes with "H") as %Hb. iPureIntro.
    by apply (tagged_bytes_held _ _ _ T a).
  Qed.

  Lemma tagged_rep_byte R Rs v q ws : tagged_rep R Rs v q ws ⊢ ⌜Forall is_byte_val ws⌝.
  Proof. iIntros "(%ws1 & %ws2 & %ws3 & _ & _ & $)". Qed.

  Lemma tagged_fill_mark R Rs v q ws :
    tagged_rep R Rs v q ws ⊢
    ⌜(0 < tagged_size R Rs)%nat →
     ∀ k : nat, tagged_fill R Rs v ≠ plus k <$> replicate (tagged_size R Rs) 1⌝.
  Proof.
    iIntros "_ !%". intros Hs k Heq. have := tagged_start_ge R Rs.
    have := tagged_size_ge R Rs. rewrite /tagged_fill in Heq.
    destruct (tagged_size R Rs) as [|n]; [lia|]. simpl in Heq. injection Heq. lia.
  Qed.

  (** Where the type keeps no level, every constructor is fixed and keeps
      none. *)
  Lemma tagged_heights_zero R Rs :
    Forall (λ h, h = 0) (tagged_heights R Rs) →
    tagged_fixed R Rs = true ∧
    ∀ T, T ∈ R :: Rs → Forall (λ h, h = 0) (ty_heights T).
  Proof.
    intros Hz. assert (tagged_fixed R Rs = true) as Hfx.
    { rewrite /tagged_heights in Hz. destruct (tagged_fixed R Rs); [done|].
      have := length_tagged_base_heights R Rs. have := tagged_start_ge R Rs.
      have := tagged_size_ge R Rs.
      destruct (tagged_base_heights R Rs); simpl; [lia|]. intros _ _ _.
      apply Forall_cons in Hz as [? _]. lia. }
    split; [done|]. intros T HT.
    rewrite /tagged_heights Hfx /tagged_base_heights in Hz.
    apply Forall_app in Hz as [_ Hz].
    by apply (max_heights_zero_inv (tagged_room R Rs) (R :: Rs)); [apply tagged_rooms|..].
  Qed.

  Lemma tagged_decode_rep R Rs v q ws :
    (Z.of_nat (length Rs) < 256 ^ 8)%Z →
    tagged_rep R Rs v q ws ⊢
    ⌜tagged_filled R Rs v → Forall (λ h, h = O) (tagged_heights R Rs) →
     (tagged_size R Rs = O → tagged_fixed R Rs = true) →
     tagged_decode R Rs ws = Some v⌝.
  Proof.
    intros Hn. destruct (chosen_exists R Rs v) as (T & a & Hc). rewrite tagged_rep_chosen //.
    iIntros "(%ws1 & %ws2 & %ws3 & [-> [%H1 %H3]] & H & _)".
    iDestruct (ty_decode_rep with "H") as %Hd. iDestruct (ty_rep_size with "H") as %Hs.
    iPureIntro. intros Hf Hz _.
    destruct (tagged_heights_zero R Rs Hz) as [Hfx HTz].
    have HT := chosen_in _ _ _ _ _ Hc.
    rewrite /tagged_decode take_app_length' ?length_tag_words //.
    rewrite tag_decode; [|by apply tagged_index_bound]. simpl. rewrite Nat2Z.id.
    have := tagged_start_ge R Rs. intros Hst.
    rewrite drop_app_length'; [|rewrite H1 /tagged_start /round_up; lia].
    apply (chosen_decode _ _ _ _ _ Hc). rewrite take_app_length' //.
    apply Hd.
    - by rewrite -(chosen_filled _ _ _ _ _ Hc).
    - by apply HTz.
    - intros _. by apply (tagged_fixed_in R Rs).
  Qed.

  Lemma tagged_bytes_known R Rs v1 v2 :
    (Z.of_nat (length Rs) < 256 ^ 8)%Z →
    tagged_wf R Rs v1 → tagged_wf R Rs v2 → tagged_filled R Rs v1 → tagged_filled R Rs v2 →
    tagged_heights R Rs = replicate (tagged_size R Rs) 0 →
    bytes_below (tagged_bytes R Rs v1) (tagged_bytes R Rs v2) → v1 = v2.
  Proof.
    intros Hn W1 W2 F1 F2 Hh Hb.
    destruct (tagged_heights_zero R Rs) as [Hfx HTz].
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

  Lemma tagged_view_bytes R Rs v :
    tagged_wf R Rs v →
    fit (tagged_size R Rs) (serialize (tagged_layout R Rs) (ctors_view R Rs v) 0) =
    tagged_bytes R Rs v.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). intros W.
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    rewrite /tagged_layout. cbn [serialize]. rewrite fit_fit; [|done].
    rewrite (chosen_choice _ _ _ _ _ Hc) (chosen_serialize _ _ _ _ _ Hc)
      ty_view_serialize // contents_fmap -tag_bytes_digits.
    have := tagged_start_ge R Rs. have := tagged_room_ge R Rs T (chosen_in _ _ _ _ _ Hc).
    have := tagged_size_room R Rs. have := ty_wf_bytes T a W. intros Hl ? ? ?.
    rewrite (fit_pad (tagged_start R Rs)); [|rewrite length_fmap length_tag_bytes; lia].
    rewrite fit_pad; last first.
    { rewrite !length_app length_fmap length_tag_bytes length_replicate. lia. }
    rewrite /tagged_bytes (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc)
      length_fmap length_tag_bytes -!app_assoc. f_equal. f_equal. f_equal. f_equal.
    rewrite !length_app length_fmap length_tag_bytes length_replicate Hl. lia.
  Qed.

  Lemma tagged_view_apart R Rs v :
    tagged_wf R Rs v → whole (tagged_layout R Rs) = true →
    laid_apart (tagged_layout R Rs) (ctors_view R Rs v) = true.
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). intros W Hw.
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    have HT := chosen_in _ _ _ _ _ Hc. cbn [whole tagged_layout] in Hw.
    have HwT := ctors_whole R Rs T Hw HT.
    rewrite /laid_apart /tagged_layout. cbn [apart_in size_of].
    have := tagged_start_ge R Rs. have := tagged_size_ge R Rs.
    have := tagged_room_ge R Rs T HT. rewrite /tagged_room. intros ???.
    rewrite !both_true !at_most_le ?equal_eq. split_and!; try done; try lia.
    rewrite (chosen_apart _ _ _ _ _ Hc). apply apart_in_room.
    - apply ty_layout_sized.
    - by apply ty_view_apart.
    - rewrite ty_layout_size. lia.
  Qed.

  Lemma tagged_view_reads R Rs v bs (at' : nat) :
    tagged_wf R Rs v → Reads (tagged_layout R Rs) (ctors_view R Rs v) bs at' →
    bytes_read (tagged_bytes R Rs v) (drop at' bs).
  Proof.
    destruct (chosen_exists R Rs v) as (T & a & Hc). intros W [Ht Hr].
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    rewrite (chosen_reads _ _ _ _ _ Hc) in Hr.
    rewrite (chosen_choice _ _ _ _ _ Hc) contents_fmap -tag_bytes_digits in Ht.
    have HrT := ty_view_reads T a bs _ W Hr.
    have Hst := tagged_start_ge R Rs.
    rewrite /tagged_bytes (chosen_bytes _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc).
    apply bytes_read_app; [by eapply bytes_read_take|].
    rewrite length_fmap length_tag_bytes.
    apply bytes_read_app; [apply bytes_read_none|].
    rewrite length_replicate drop_drop.
    apply bytes_read_app; [|apply bytes_read_none].
    rewrite ?drop_drop.
    by replace (at' + (8 + (tagged_start R Rs - 8)))%nat with (at' + tagged_start R Rs)%nat
      by lia.
  Qed.

  Lemma tagged_whole_fixed R Rs :
    whole (tagged_layout R Rs) = true → tagged_fixed R Rs = true.
  Proof.
    intros Hw. rewrite /tagged_fixed forallb_forall. intros T HT%list_elem_of_In.
    by apply ty_whole_fixed, (ctors_whole R Rs).
  Qed.

  Lemma tagged_whole_heights R Rs :
    whole (tagged_layout R Rs) = true →
    tagged_heights R Rs = replicate (tagged_size R Rs) 0.
  Proof.
    intros Hw. rewrite -tagged_heights_size. apply zeros_replicate.
    rewrite /tagged_heights tagged_whole_fixed // /tagged_base_heights.
    apply Forall_app. split; [by apply Forall_replicate|].
    apply max_heights_zero. apply Forall_forall. intros T HT.
    rewrite ty_whole_heights; [by apply Forall_replicate|by apply (ctors_whole R Rs)].
  Qed.

  Lemma tagged_whole_rep R Rs v q ws :
    whole (tagged_layout R Rs) = true → tagged_wf R Rs v → tagged_filled R Rs v →
    bytes_held (tagged_bytes R Rs v) ws → Forall is_byte_val ws → ⊢ tagged_rep R Rs v q ws.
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


  (** [Tagged] of the checker's layout: the tag, then the records of the
      constructors at [tagged_start]. A type of several constructors has a
      number of constructors of 64 bits, which the tag holds. *)
  Program Definition tagged R Rs (Hn : (Z.of_nat (length Rs) < 256 ^ 8)%Z) : type Σ := {|
    ty_car := ctors_car R Rs;
    ty_size := tagged_size R Rs;
    ty_rep := tagged_rep R Rs;
    ty_fill := tagged_fill R Rs;
    ty_empty := replicate (tagged_size R Rs) 1;
    ty_heights := tagged_heights R Rs;
    ty_ghost := tagged_ghost R Rs;
    ty_code := tagged_code R Rs;
    ty_align := tagged_align R Rs;
    ty_bytes := tagged_bytes R Rs;
    ty_filled := tagged_filled R Rs;
    ty_fixed := tagged_fixed R Rs;
    ty_wf := tagged_wf R Rs;
    ty_decode := tagged_decode R Rs;
    ty_layout := tagged_layout R Rs;
    ty_view := ctors_view R Rs;
    ty_erased := false;
  |}.
  Next Obligation. intros. apply tagged_rep_size. Qed.
  Next Obligation. intros. apply tagged_fill_size. Qed.
  Next Obligation. intros. apply length_replicate. Qed.
  Next Obligation. intros. apply tagged_heights_size. Qed.
  Next Obligation. intros. apply tagged_ghost_heights. Qed.
  Next Obligation. intros. apply tagged_fill_mark. Qed.
  Next Obligation. intros. by apply tagged_agree. Qed.
  Next Obligation. intros. apply tagged_join. Qed.
  Next Obligation. intros. apply tagged_align_is_align. Qed.
  Next Obligation.
    intros. apply round_up_spec, is_align_pos, tagged_align_is_align.
  Qed.
  Next Obligation. intros. by apply tagged_wf_bytes. Qed.
  Next Obligation. intros. apply tagged_rep_wf. Qed.
  Next Obligation. intros. by apply tagged_filled_fill. Qed.
  Next Obligation. intros. apply tagged_filled_rep. Qed.
  Next Obligation.
    iIntros (R Rs Hn v1 v2 q1 q2 ws1 ws2) "H1 _". iDestruct (tagged_rep_size with "H1") as %Hs.
    iPureIntro. intros _ Hz. have := tagged_start_ge R Rs. have := tagged_size_ge R Rs. lia.
  Qed.
  Next Obligation. intros. by apply tagged_decode_rep. Qed.
  Next Obligation. intros. apply tagged_rep_bytes. Qed.
  Next Obligation. intros. by eapply tagged_bytes_known. Qed.
  Next Obligation. intros. apply tagged_rep_byte. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. by intros ??? [=]. Qed.
  Next Obligation.
    intros R Rs Hn v W F. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    rewrite /tagged_filled (chosen_filled _ _ _ _ _ Hc) in F.
    cbn [FilledRep tagged_layout]. rewrite (chosen_filled_rep _ _ _ _ _ Hc).
    by apply ty_view_filled.
  Qed.
  Next Obligation.
    intros R Rs Hn v W F. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    rewrite /tagged_filled (chosen_filled _ _ _ _ _ Hc).
    cbn [FilledRep tagged_layout] in F. rewrite (chosen_filled_rep _ _ _ _ _ Hc) in F.
    by apply ty_filled_view.
  Qed.
  Next Obligation.
    intros R Rs Hn v W. destruct (chosen_exists R Rs v) as (T & a & Hc).
    rewrite /tagged_wf (chosen_wf _ _ _ _ _ Hc) in W.
    cbn [BoundedRep tagged_layout]. rewrite (chosen_bounded _ _ _ _ _ Hc).
    by apply ty_view_bounded.
  Qed.
  Next Obligation. intros. by apply tagged_view_bytes. Qed.
  Next Obligation. intros. by apply tagged_view_apart. Qed.
  Next Obligation. intros. by eapply tagged_view_reads. Qed.
  Next Obligation. intros. by apply tagged_whole_heights. Qed.
  Next Obligation. intros. by apply tagged_whole_fixed. Qed.
  Next Obligation. intros. by iApply tagged_whole_rep. Qed.
  Next Obligation. by intros ???? [=]. Qed.
  Next Obligation. by intros ???? [=]. Qed.
  Next Obligation.
    intros R Rs Hn v q ws. destruct (chosen_exists R Rs v) as (T & a & Hc).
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

  Lemma tagged_records_layout Ts Tss :
    tagged_layout (record Ts) (record <$> Tss) =
    Tagged (ctors_layout (record Ts) (record <$> Tss))
      (tag_offset (layout <$> Ts :: Tss)) (tag_size (layout <$> Ts :: Tss))
      (tag_align (layout <$> Ts :: Tss)).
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

  (** * A type in one word *)

  (** A type of two constructors that needs a tag, one with no leaf in the
      program, [E], and one whose one leaf is an address, [F], is one word:
      the bytes of [F], and eight zero bytes for [E] ([lang.md] 5). [ne] and
      [nf] are their places in the declaration. The address is a byte that
      is no zero, so the word tells the two apart. *)
  Definition zero_bytes : list byte := replicate 8 (Num 0).
  Definition zero_words : list val := replicate 8 (LitV (LitInt 0)).

  Lemma zero_words_bytes : zero_words = (λ b, LitV (byte_lit b)) <$> zero_bytes.
  Proof. done. Qed.

  Section one_word.
    Local Set Default Proof Using "All".
    Context (E F : type Σ) (ne nf : nat).
    Context (HF : ty_size F = 8).

    (** What a value of each constructor is to be: [E] has no cell and its
        values are filled, the empty content of [F] marks no cell as a value
        does, and a value of [F] defines a byte that is no zero, the byte of
        an address. These are facts of the records of the constructors, and
        each value carries the ones it needs. *)
    Definition ow_empty_ok (e : ty_car E) : Prop :=
      ty_size E = 0 ∧ ty_filled E e ∧ Forall (λ m, 0 < m) (ty_empty F).
    Definition ow_nonzero (f : ty_car F) : Prop :=
      ∃ (i : nat) b, ty_bytes F f !! i = Some (Some b) ∧ b ≠ Num 0.

    Definition ow_rep (v : ty_car E + ty_car F) q ws : vProp Σ :=
      match v with
      | inl e => ⌜ws = zero_words ∧ ow_empty_ok e⌝ ∗ ty_rep E e q []
      | inr f => ⌜ow_nonzero f⌝ ∗ ty_rep F f q ws
      end%I.

    Definition ow_fill (v : ty_car E + ty_car F) : list nat :=
      match v with inl _ => replicate 8 0 | inr f => ty_fill F f end.

    Definition ow_bytes (v : ty_car E + ty_car F) : list (option byte) :=
      match v with inl _ => Some <$> zero_bytes | inr f => ty_bytes F f end.

    Definition ow_wf (v : ty_car E + ty_car F) : Prop :=
      match v with inl e => ty_wf E e ∧ ow_empty_ok e | inr f => ty_wf F f ∧ ow_nonzero f end.

    Definition ow_filled (v : ty_car E + ty_car F) : Prop :=
      match v with inl e => ty_filled E e | inr f => ty_filled F f end.

    Definition ow_code (v : ty_car E + ty_car F) : erasure :=
      match v with inl e => GenNode 0 [ty_code E e] | inr f => GenNode 1 [ty_code F f] end.

    (** The empty constructor keeps no cell, so its erased part is in the
        level the type keeps where a constructor is not fixed. *)
    Definition ow_fixed : bool := ty_fixed E && ty_fixed F.

    Definition ow_base_ghost (v : ty_car E + ty_car F) : list (list erasure) :=
      match v with inl _ => raise (replicate 8 []) (ty_heights F) | inr f => ty_ghost F f end.

    Definition ow_heights : list nat :=
      if ow_fixed then ty_heights F else S <$> ty_heights F.

    Definition ow_ghost (v : ty_car E + ty_car F) : list (list erasure) :=
      if ow_fixed then ow_base_ghost v else tops (ow_code v) (ow_base_ghost v).

    Definition ow_decode (ws : list val) : option (ty_car E + ty_car F) :=
      if bool_decide (ws = zero_words) then inl <$> ty_decode E [] else inr <$> ty_decode F ws.

    Definition ow_layout : Layout := OneWord ne nf (ty_layout E) (ty_layout F).

    Definition ow_view (v : ty_car E + ty_car F) : Rep ow_layout :=
      match v with inl _ => None | inr f => Some (ty_view F f) end.

    Lemma length_zero_words : length zero_words = 8.
    Proof. done. Qed.

    (** No value of [F] is held in the zero word. *)
    Lemma ow_not_zero f q ws : ow_nonzero f → ty_rep F f q ws ⊢ ⌜ws ≠ zero_words⌝.
    Proof.
      iIntros (Hnz) "H".
      iDestruct (ty_rep_bytes with "H") as %Hb. iPureIntro. intros ->.
      destruct Hnz as (i & b & Hi & Hb0).
      destruct (Forall2_lookup_l _ _ _ _ _ Hb Hi) as (w & Hw & Hwb).
      destruct (Hwb b eq_refl) as [-> _].
      apply lookup_replicate in Hw as [Hw _]. destruct b; simplify_eq/=.
    Qed.

    Lemma ow_base_ghost_heights v q ws :
      ow_rep v q ws ⊢ ⌜length <$> ow_base_ghost v = ty_heights F⌝.
    Proof.
      destruct v as [e|f]; cbn [ow_rep ow_base_ghost].
      - iIntros "_ !%". apply raise_heights. apply Forall2_replicate_l;
          [by rewrite ty_heights_size|]. apply Forall_forall. intros. simpl. lia.
      - iIntros "[_ H]". iApply (ty_ghost_heights with "H").
    Qed.

    Lemma ow_agree v1 v2 q1 q2 ws :
      ow_rep v1 q1 ws -∗ ow_rep v2 q2 ws -∗
      ⌜ow_fill v1 = ow_fill v2 → ow_ghost v1 = ow_ghost v2 → v1 = v2⌝.
    Proof.
      destruct v1 as [e1|f1], v2 as [e2|f2]; cbn [ow_rep ow_fill].
      - iIntros "[[-> [%HE _]] H1] [_ H2]". iDestruct (ty_agree with "H1 H2") as %Ha.
        iDestruct (ty_fill_size with "H1") as %Hf1. iDestruct (ty_fill_size with "H2") as %Hf2.
        iDestruct (ty_ghost_heights with "H1") as %Hg1.
        iDestruct (ty_ghost_heights with "H2") as %Hg2.
        iDestruct (ty_fixed_code with "H1 H2") as %Hc. iPureIntro. intros _ Hg.
        have Hh : ty_heights E = [] by apply nil_length_inv; rewrite ty_heights_size.
        rewrite HE in Hf1 Hf2. f_equal. apply Ha.
        + by rewrite (nil_length_inv _ Hf1) (nil_length_inv _ Hf2).
        + rewrite Hh in Hg1 Hg2. by rewrite (fmap_nil_inv _ _ Hg1) (fmap_nil_inv _ _ Hg2).
        + intros _. rewrite /ow_ghost /ow_fixed in Hg.
          destruct (ty_fixed E) eqn:HfE; [by apply Hc|].
          assert (ow_base_ghost (inl e1) ≠ []) as Hne.
          { intros Hn. apply (f_equal length) in Hn.
            rewrite /ow_base_ghost /raise length_zip_with length_replicate ty_heights_size HF
              in Hn. simpl in Hn. lia. }
          apply tops_inj in Hg as [_ Ht]. specialize (Ht Hne). rewrite /ow_code in Ht.
          by simplify_eq.
      - iIntros "[[-> _] _] [%Hn H2]". iDestruct (ow_not_zero with "H2") as %Hnz2; done.
      - iIntros "[%Hn H1] [[-> _] _]". iDestruct (ow_not_zero with "H1") as %Hnz1; done.
      - iIntros "[_ H1] [_ H2]". iDestruct (ty_agree with "H1 H2") as %Ha.
        iDestruct (ty_ghost_heights with "H1") as %Hg1.
        iDestruct (ty_ghost_heights with "H2") as %Hg2. iPureIntro. intros Hf Hg.
        f_equal. apply Ha; [done| |by rewrite HF].
        rewrite /ow_ghost in Hg. destruct ow_fixed; [done|]. by apply tops_inj in Hg as [? _].
    Qed.

    Lemma ow_zero_held : bytes_held (Some <$> zero_bytes) zero_words.
    Proof. rewrite zero_words_bytes. apply bytes_held_some. by repeat constructor. Qed.

    Lemma ow_rep_bytes v q ws : ow_rep v q ws ⊢ ⌜bytes_held (ow_bytes v) ws⌝.
    Proof.
      destruct v as [e|f]; cbn [ow_rep ow_bytes].
      - iIntros "[[-> _] _] !%". apply ow_zero_held.
      - iIntros "[_ H]". iApply (ty_rep_bytes with "H").
    Qed.

    Lemma ow_heights_zero :
      Forall (λ h, h = 0) ow_heights →
      ow_fixed = true ∧ Forall (λ h, h = 0) (ty_heights F).
    Proof.
      rewrite /ow_heights. destruct ow_fixed; [done|]. intros Hz. exfalso.
      have Hl := ty_heights_size F. rewrite HF in Hl.
      destruct (ty_heights F); simplify_eq/=. apply Forall_cons in Hz as [? _]. lia.
    Qed.

    Lemma ow_decode_rep v q ws :
      ow_rep v q ws ⊢
      ⌜ow_filled v → Forall (λ h, h = O) ow_heights → ow_decode ws = Some v⌝.
    Proof.
      destruct v as [e|f]; cbn [ow_rep ow_filled].
      - iIntros "[[-> [%HE _]] H]". iDestruct (ty_decode_rep with "H") as %Hd. iPureIntro.
        intros Hf Hz. destruct (ow_heights_zero Hz) as [Hfx _].
        apply andb_true_iff in Hfx as [HfE _].
        assert (Forall (λ h, h = 0) (ty_heights E)) as HzE.
        { have Hl := ty_heights_size E. rewrite HE in Hl. by destruct (ty_heights E). }
        rewrite /ow_decode bool_decide_true // Hd //.
      - iIntros "[%Hn H]". iDestruct (ty_decode_rep with "H") as %Hd.
        iDestruct (ow_not_zero with "H") as %Hz0; [done|]. iPureIntro. intros Hf Hz.
        destruct (ow_heights_zero Hz) as [Hfx HzF].
        rewrite /ow_decode bool_decide_false // Hd //. by rewrite HF.
    Qed.

    Lemma ow_bytes_known v1 v2 :
      ow_wf v1 → ow_wf v2 → ow_filled v1 → ow_filled v2 →
      ow_heights = replicate 8 0 → bytes_below (ow_bytes v1) (ow_bytes v2) → v1 = v2.
    Proof.
      intros W1 W2 F1 F2 Hh Hb.
      destruct (ow_heights_zero) as [Hfx HzF]; [rewrite Hh; by apply Forall_replicate|].
      apply andb_true_iff in Hfx as [HfE HfF].
      destruct v1 as [e1|f1], v2 as [e2|f2]; cbn [ow_wf ow_filled ow_bytes] in *.
      - destruct W1 as [W1 [HE _]], W2 as [W2 _].
        f_equal. apply (ty_bytes_known E e1 e2); try done.
        + have Hl := ty_heights_size E. rewrite HE in Hl. rewrite HE.
          by destruct (ty_heights E).
        + have H1 := ty_wf_bytes E e1 W1. have H2 := ty_wf_bytes E e2 W2. rewrite HE in H1 H2.
          rewrite (nil_length_inv _ H1) (nil_length_inv _ H2). constructor.
      - exfalso. destruct W2 as [W2 (i & b & Hi & Hb0)].
        have Hlen := ty_wf_bytes F f2 W2. rewrite HF in Hlen.
        have Hi8 : i < 8 by rewrite -Hlen; eapply lookup_lt_Some.
        destruct (lookup_lt_is_Some_2 (Some <$> zero_bytes) i) as [o Ho]; [done|].
        have := Forall2_lookup_lr _ _ _ i o (Some b) Hb Ho Hi.
        rewrite list_lookup_fmap lookup_replicate_2 // in Ho. simplify_eq/=.
        intros Hs. specialize (Hs (Num 0) eq_refl). by simplify_eq.
      - exfalso. destruct W1 as [W1 (i & b & Hi & Hb0)].
        destruct (Forall2_lookup_l _ _ _ _ _ Hb Hi) as (o & Ho & Hs).
        specialize (Hs b eq_refl). subst o.
        rewrite list_lookup_fmap in Ho. apply fmap_Some in Ho as (b' & Hb' & [= ->]).
        by apply lookup_replicate in Hb' as [-> _].
      - destruct W1 as [W1 _], W2 as [W2 _].
        f_equal. apply (ty_bytes_known F f1 f2); try done.
        rewrite -ty_heights_size. by apply zeros_replicate.
    Qed.

    Lemma ow_fill_mark v q ws :
      ow_rep v q ws ⊢ ⌜∀ k : nat, ow_fill v ≠ plus k <$> ty_empty F⌝.
    Proof.
      destruct v as [e|f]; cbn [ow_rep ow_fill].
      - iIntros "[[_ (_ & _ & %HFe)] _] !%". intros k Heq. have Hl := ty_empty_size F.
        rewrite HF in Hl. destruct (ty_empty F) as [|m ms]; simplify_eq/=.
        apply Forall_cons in HFe as [? _]. lia.
      - iIntros "[_ H]". iDestruct (ty_fill_mark with "H") as %Hm. iPureIntro.
        apply Hm. rewrite HF. lia.
    Qed.

    Program Definition one_word : type Σ := {|
      ty_car := ty_car E + ty_car F;
      ty_size := 8;
      ty_rep v q ws := (ow_rep v q ws ∗ ⌜Forall is_byte_val ws⌝)%I;
      ty_fill := ow_fill;
      ty_empty := ty_empty F;
      ty_heights := ow_heights;
      ty_ghost := ow_ghost;
      ty_code := ow_code;
      ty_align := 8;
      ty_bytes := ow_bytes;
      ty_filled := ow_filled;
      ty_fixed := ow_fixed;
      ty_wf := ow_wf;
      ty_decode := ow_decode;
      ty_layout := ow_layout;
      ty_view := ow_view;
      ty_erased := false;
    |}.
    Next Obligation.
      iIntros ([e|f] q ws) "[H _]"; cbn [ow_rep]; [by iDestruct "H" as "[[-> _] _]"|].
      iDestruct "H" as "[_ H]". rewrite -HF. iApply (ty_rep_size with "H").
    Qed.
    Next Obligation.
      iIntros ([e|f] q ws) "[H _]"; cbn [ow_rep ow_fill]; [done|].
      iDestruct "H" as "[_ H]". rewrite -HF. iApply (ty_fill_size with "H").
    Qed.
    Next Obligation. by rewrite ty_empty_size. Qed.
    Next Obligation.
      rewrite /ow_heights. destruct ow_fixed; by rewrite ?length_fmap ty_heights_size.
    Qed.
    Next Obligation.
      iIntros (v q ws) "[H _]". iDestruct (ow_base_ghost_heights with "H") as %Hg.
      iPureIntro. rewrite /ow_ghost /ow_heights. destruct ow_fixed; [done|].
      by rewrite tops_heights Hg.
    Qed.
    Next Obligation. iIntros (v q ws) "[H _]". iDestruct (ow_fill_mark with "H") as %Hm. auto. Qed.
    Next Obligation.
      iIntros (v1 v2 q1 q2 ws) "[H1 _] [H2 _]". iDestruct (ow_agree with "H1 H2") as %Ha.
      iPureIntro. auto.
    Qed.
    Next Obligation.
      iIntros ([e|f] p q ws) "[H1 $] [H2 _]"; cbn [ow_rep];
        iDestruct "H1" as "[$ H1]"; iDestruct "H2" as "[_ H2]"; iApply (ty_join with "H1 H2").
    Qed.
    Next Obligation. apply is_align_8. Qed.
    Next Obligation. done. Qed.
    Next Obligation.
      intros [e|f] W; cbn [ow_bytes ow_wf] in *; [done|]. destruct W as [W _].
      by rewrite ty_wf_bytes.
    Qed.
    Next Obligation.
      iIntros ([e|f] q ws) "[H _]"; cbn [ow_rep ow_wf].
      - iDestruct "H" as "[[_ %Hok] H]". iDestruct (ty_rep_wf with "H") as %W. done.
      - iDestruct "H" as "[%Hn H]". iDestruct (ty_rep_wf with "H") as %W. done.
    Qed.
    Next Obligation.
      intros [e|f] Hf; cbn [ow_fill ow_bytes ow_filled] in *; [|by apply ty_filled_fill].
      by rewrite byte_mark_some.
    Qed.
    Next Obligation.
      iIntros (v q ws) "[H _]". iDestruct (ow_rep_bytes with "H") as %Hb. auto.
    Qed.
    Next Obligation. iIntros (v1 v2 q1 q2 ws1 ws2) "_ _ !%". lia. Qed.
    Next Obligation.
      iIntros (v q ws) "[H _]". iDestruct (ow_decode_rep with "H") as %Hd. auto.
    Qed.
    Next Obligation. iIntros (v q ws) "[H _]". by iApply ow_rep_bytes. Qed.
    Next Obligation. intros. by eapply ow_bytes_known. Qed.
    Next Obligation. by iIntros (v q ws) "[_ $]". Qed.
    Next Obligation. done. Qed.
    Next Obligation. done. Qed.
    Next Obligation. done. Qed.
    Next Obligation. by intros [=]. Qed.
    Next Obligation.
      intros [e|f] W Fv; cbn [ow_view ow_layout FilledRep OnSome] in *; [done|].
      apply ty_view_filled; [apply W|done].
    Qed.
    Next Obligation.
      intros [e|f] W Fv; cbn [ow_view ow_layout FilledRep OnSome ow_filled ow_wf] in *.
      - by destruct W as [_ (_ & ? & _)].
      - apply ty_filled_view; [apply W|done].
    Qed.
    Next Obligation.
      intros [e|f] W; cbn [ow_view ow_layout BoundedRep OnSome] in *; [done|].
      apply ty_view_bounded, W.
    Qed.
    Next Obligation.
      intros [e|f] W; cbn [ow_view ow_layout serialize ow_bytes ow_wf] in *; [done|].
      rewrite fit_fit // -HF -(ty_layout_size F). rewrite ty_layout_size ty_view_bytes //.
      apply W.
    Qed.
    Next Obligation.
      intros [e|f] W Hw; rewrite /laid_apart; cbn [ow_view ow_layout apart_in size_of whole] in *;
        [done|].
      apply both_true in Hw as [_ Hw].
      have := ty_view_apart F f (proj1 W) Hw. rewrite /laid_apart ty_layout_size HF. done.
    Qed.
    Next Obligation.
      intros [e|f] bs at' W Hr; cbn [ow_view ow_layout Reads OnOption ow_bytes ow_wf] in *.
      - apply bytes_read_take with 8. rewrite Hr. done.
      - by apply ty_view_reads; [apply W|].
    Qed.
    Next Obligation.
      intros Hw. cbn [ow_layout whole] in Hw. apply both_true in Hw as [HwE HwF].
      have HfE := ty_whole_fixed E HwE. have HfF := ty_whole_fixed F HwF.
      rewrite /ow_heights /ow_fixed HfE HfF /= ty_whole_heights // HF. done.
    Qed.
    Next Obligation.
      intros Hw. cbn [ow_layout whole] in Hw. apply both_true in Hw as [HwE HwF].
      by rewrite /ow_fixed ty_whole_fixed // ty_whole_fixed.
    Qed.
    Next Obligation.
      iIntros ([e|f] q ws Hw W Fv Hb Hbyte); cbn [ow_layout whole ow_rep ow_bytes ow_wf ow_filled]
        in *; apply both_true in Hw as [HwE HwF]; (iSplit; [|done]).
      - destruct W as [W Hok]. destruct Hok as (HE & HfE & HFe).
        rewrite zero_words_bytes in Hb |- *. apply bytes_held_some_inv in Hb as ->.
        iSplit; [done|]. iApply ty_whole_rep; [done..| |constructor].
        have := ty_wf_bytes E e W. rewrite HE. intros ->%nil_length_inv. constructor.
      - destruct W as [W Hn]. iSplit; [done|]. by iApply ty_whole_rep.
    Qed.
    Next Obligation. by intros ? [=]. Qed.
    Next Obligation. by intros ? [=]. Qed.
    Next Obligation. intros [e|f] q ws; cbn [ow_rep]; apply _. Qed.
  End one_word.

End variants.
