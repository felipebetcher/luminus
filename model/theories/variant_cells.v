(** A variant in a cell ([lang.md] 2.10, "A variant in a cell"): the cut of
    the access to a type of several constructors at the constructor its
    content states, with its shell, and its mend. The cell is laid out as
    section 5 of [lang.md] says. With a tag, the tag is at offset 0 and the
    record of the constructor at [tagged_start]. With no tag, the record is
    at offset 0. At the niche shape, the record of [held] is at offset 0,
    and only it is cut: every other constructor takes no byte. The cut
    gives the access to that record at its offset, and the shell keeps the
    rest of the cell. *)

From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Export variants builtin.
From luminus Require Import wide.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

Section variant_cells.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (R T : type Σ) (Rs : list (type Σ)) (l : loc) (q : Qp) (ws : list val).
  Local Typeclasses Transparent access owned.

  (** * Runs of cells *)

  (** A run of cells whose words a persistent fact of one length describes
      is cut by part. *)
  Lemma owned_fractional l (A : list val → vProp) (n : nat) bs gs :
    (∀ ws, Persistent (A ws)) → (∀ ws, A ws ⊢ ⌜length ws = n⌝) →
    Fractional (λ q, owned l q A bs gs).
  Proof.
    intros HP HA p q. rewrite /owned. iSplit.
    - iIntros "[(%ws & [H1 H2] & #Ha) [[F1 F2] [G1 G2]]]".
      iSplitL "H1 F1 G1"; [iFrame "F1 G1"; iExists ws; by iFrame "H1 Ha"|].
      iFrame "F2 G2". iExists ws. by iFrame "H2 Ha".
    - iIntros "[[(%ws1 & H1 & Ha1) [F1 G1]] [(%ws2 & H2 & Ha2) [F2 G2]]]".
      iDestruct (HA with "Ha1") as %?. iDestruct (HA with "Ha2") as %?.
      iDestruct (cells_agree with "H1 H2") as %<-; [congruence|].
      iCombine "F1 F2" as "$". iCombine "G1 G2" as "$". iExists ws1.
      iCombine "H1 H2" as "$". iFrame "Ha1".
  Qed.

  Lemma cells_three l q w1 w2 w3 (s n : nat) :
    length w1 = s → length w2 = n →
    cells l q (w1 ++ w2 ++ w3) ⊣⊢
    cells l q w1 ∗ cells (l >> s) q w2 ∗ cells (l >> (s + n)) q w3.
  Proof.
    intros <- <-. rewrite cells_app (cells_app (l >> length w1)) shift_lblock_assoc.
    done.
  Qed.

  Lemma fills_three l q (b1 b2 b3 : list nat) (s n : nat) :
    length b1 = s → length b2 = n →
    fills l q (b1 ++ b2 ++ b3) ⊣⊢
    fills l q b1 ∗ fills (l >> s) q b2 ∗ fills (l >> (s + n)) q b3.
  Proof.
    intros <- <-. rewrite fills_app (fills_app (l >> length b1)) shift_lblock_assoc.
    done.
  Qed.

  (** * The levels above a record *)

  (** On each cell from [l], the levels from the height [hT] that a record
      keeps there up to the height [h] that the type keeps there: blank
      levels, then [tp], the level of the type itself where it keeps one. *)
  Fixpoint lifts l q (hTs hs : list nat) (tp : list erasure) : vProp :=
    match hTs, hs with
    | hT :: hTs, h :: hs =>
        (tower l q hT (replicate (h - hT) blank ++ tp) ∗ lifts (l >> 1) q hTs hs tp)%I
    | _, _ => True%I
    end.

  Lemma lifts_nil l q hs tp : lifts l q [] hs tp ⊣⊢ True.
  Proof. done. Qed.

  Lemma lifts_cons l q hT hTs h hs tp :
    lifts l q (hT :: hTs) (h :: hs) tp ⊣⊢
    tower l q hT (replicate (h - hT) blank ++ tp) ∗ lifts (l >> 1) q hTs hs tp.
  Proof. done. Qed.

  Global Instance lifts_timeless l q hTs hs tp : Timeless (lifts l q hTs hs tp).
  Proof. revert l hs. induction hTs as [|hT hTs IH]; intros l [|h hs]; simpl; apply _. Qed.

  Global Instance lifts_fractional l hTs hs tp : Fractional (λ q, lifts l q hTs hs tp).
  Proof.
    revert l hs. induction hTs as [|hT hTs IH]; intros l [|h hs]; simpl;
      [apply _..|apply fractional_sep; [apply _|apply IH]].
  Qed.

  (** The whole of these levels changes the level of the type. *)
  Lemma lifts_update l hTs hs (tp tp' : list erasure) :
    length tp = length tp' → lifts l 1 hTs hs tp ⊢ |==> lifts l 1 hTs hs tp'.
  Proof.
    intros Ht. revert l hs. induction hTs as [|hT hTs IH]; intros l [|h hs]; simpl;
      [by iIntros "_ !>"..|].
    iIntros "[H Hs]".
    iMod (tower_update _ _ _ (replicate (h - hT) blank ++ tp') with "H") as "H";
      [by rewrite !length_app Ht|].
    iMod (IH with "Hs") as "Hs". iModIntro. iFrame.
  Qed.

  (** The levels of each cell, raised to the heights [hs] and topped with
      [tp], are those levels and the levels above them. *)
  Lemma towers_raise l q (gs : list (list erasure)) hs (tp : list erasure) :
    length gs = length hs →
    towers l q ((λ g, g ++ tp) <$> raise gs hs) ⊣⊢
    towers l q gs ∗ lifts l q (length <$> gs) hs tp.
  Proof.
    revert l hs. induction gs as [|g gs IH]; intros l [|h hs] Hl; simpl in Hl;
      try discriminate.
    - change (raise [] []) with (@nil (list erasure)).
      rewrite !fmap_nil towers_nil lifts_nil.
      iSplit; [iIntros "_"; by iSplit|by iIntros "_"].
    - change (raise (g :: gs) (h :: hs))
        with ((g ++ replicate (h - length g) blank) :: raise gs hs).
      rewrite !fmap_cons. cbv beta.
      rewrite lifts_cons !towers_cons -app_assoc tower_app Nat.add_0_l.
      rewrite IH; [|lia].
      iSplit; iIntros "[[$ $] [$ $]]".
  Qed.

  (** The levels of a cell of a type with a tag, cut where the record of a
      constructor starts and where it ends. *)
  Lemma towers_variant l q gh gs hs tp (s n k : nat) hT :
    length gh = s → length gs = n → length <$> gs = hT → length hs = n + k →
    towers l q (gh ++ ((λ g, g ++ tp) <$> raise (gs ++ replicate k []) hs)) ⊣⊢
    towers l q gh ∗ towers (l >> s) q gs ∗ towers (l >> (s + n)) q (replicate k []) ∗
    lifts (l >> s) q (hT ++ replicate k 0) hs tp.
  Proof.
    intros <- <- <- Hhs.
    rewrite towers_app towers_raise; last first.
    { rewrite length_app length_replicate. lia. }
    rewrite (towers_app (l >> length gh)) shift_lblock_assoc fmap_app fmap_replicate /=.
    iSplit; [iIntros "($ & [$ $] & $)"|iIntros "($ & $ & $ & $)"].
  Qed.

  (** A run of cells cut in three: a head of [s] cells, the cells of a
      record of [n] cells, and [k] cells of padding past it, with the
      levels above the record. The record's own facts give its lengths. *)
  Lemma owned_variant l q (A B : list val → vProp) (s n k : nat) bh bs gh gs hT hs tp :
    (∀ ws, A ws ⊢ ⌜length ws = s⌝) → length bh = s → length gh = s →
    (∀ ws, B ws ⊢ ⌜length ws = n ∧ length bs = n ∧ length <$> gs = hT⌝) →
    length hT = n → length hs = n + k →
    owned l q (λ ws, ∃ w1 w2 w3, ⌜ws = w1 ++ w2 ++ w3 ∧ length w3 = k⌝ ∗ A w1 ∗ B w2)%I
      (bh ++ bs ++ replicate k 1)
      (gh ++ ((λ g, g ++ tp) <$> raise (gs ++ replicate k []) hs)) ⊣⊢
    owned l q A bh gh ∗ owned (l >> s) q B bs gs ∗
    owned (l >> (s + n)) q (λ ws, ⌜length ws = k⌝)%I (replicate k 1) (replicate k []) ∗
    lifts (l >> s) q (hT ++ replicate k 0) hs tp.
  Proof.
    intros HA Hbh Hgh HB HhT Hhs. rewrite /owned. iSplit.
    - iIntros "[(%ws & Hl & %w1 & %w2 & %w3 & [-> %H3] & Ha & Hb) [Hf Hg]]".
      iDestruct (HA with "Ha") as %H1. iDestruct (HB with "Hb") as %(H2 & Hbs & Hgs).
      have Hgl : length gs = n by rewrite -HhT -Hgs length_fmap.
      iDestruct (cells_three l q w1 w2 w3 s n H1 H2 with "Hl") as "(Hl1 & Hl2 & Hl3)".
      iDestruct (fills_three l q bh bs (replicate k 1) s n Hbh Hbs with "Hf")
        as "(Hf1 & Hf2 & Hf3)".
      iDestruct (towers_variant l q gh gs hs tp s n k hT Hgh Hgl Hgs Hhs with "Hg")
        as "(Hg1 & Hg2 & Hg3 & Hg4)".
      iSplitL "Hl1 Ha Hf1 Hg1"; [iFrame "Hf1 Hg1"; iExists w1; iFrame|].
      iSplitL "Hl2 Hb Hf2 Hg2"; [iFrame "Hf2 Hg2"; iExists w2; iFrame|].
      iFrame "Hf3 Hg3 Hg4". iExists w3. iFrame "Hl3". by iPureIntro.
    - iIntros "([(%w1 & Hl1 & Ha) [Hf1 Hg1]] & [(%w2 & Hl2 & Hb) [Hf2 Hg2]] &
        [(%w3 & Hl3 & %H3) [Hf3 Hg3]] & Hg4)".
      iDestruct (HA with "Ha") as %H1. iDestruct (HB with "Hb") as %(H2 & Hbs & Hgs).
      have Hgl : length gs = n by rewrite -HhT -Hgs length_fmap.
      rewrite (fills_three l q bh bs (replicate k 1) s n Hbh Hbs)
        (towers_variant l q gh gs hs tp s n k hT Hgh Hgl Hgs Hhs).
      iFrame "Hf1 Hf2 Hf3 Hg1 Hg2 Hg3 Hg4". iExists (w1 ++ w2 ++ w3).
      rewrite (cells_three l q w1 w2 w3 s n H1 H2). iFrame "Hl1 Hl2 Hl3".
      iExists w1, w2, w3. iFrame "Ha Hb". by iPureIntro.
  Qed.

  Lemma split3_length (A B : list val → vProp) (s n k : nat) :
    (∀ ws, A ws ⊢ ⌜length ws = s⌝) → (∀ ws, B ws ⊢ ⌜length ws = n⌝) →
    ∀ ws, (∃ w1 w2 w3, ⌜ws = w1 ++ w2 ++ w3 ∧ length w3 = k⌝ ∗ A w1 ∗ B w2) ⊢
      ⌜length ws = (s + n + k)%nat⌝.
  Proof.
    iIntros (HA HB ws) "(%w1 & %w2 & %w3 & [-> %H3] & Ha & Hb)".
    iDestruct (HA with "Ha") as %H1. iDestruct (HB with "Hb") as %H2.
    iPureIntro. rewrite !length_app. lia.
  Qed.

  (** * An access as a run of cells *)

  Lemma access_init_owned T l (a : ty_car T) q :
    access T l (Init a) q ⊣⊢
    ⌜placed_at T l⌝ ∗ owned l q (ty_rep T a q) (ty_fill T a) (ty_ghost T a).
  Proof. done. Qed.

  Lemma access_uninit_owned T l q :
    access T l Uninit q ⊣⊢
    ⌜placed_at T l⌝ ∗ owned l q (λ ws, ⌜length ws = ty_size T⌝)%I (ty_empty T)
      ((λ h, replicate h blank) <$> ty_heights T).
  Proof. done. Qed.

  (** The whole of a run of cells, of the length, the count of marks and
      the heights of [T], is the whole access to an empty cell of [T]: the
      whole part sets the marks and the levels. *)
  Lemma owned_uninit T l (A : list val → vProp) bs gs (N : nat) :
    placed_at T l → (∀ ws, A ws ⊢ ⌜length ws = N⌝) → N = ty_size T →
    length bs = ty_size T → length <$> gs = ty_heights T →
    owned l 1 A bs gs ⊢ |==> access T l Uninit 1.
  Proof.
    intros Hp HA -> Hb Hg. rewrite access_uninit_owned /owned.
    iIntros "[(%ws & Hl & Ha) [Hf Hg]]". iDestruct (HA with "Ha") as %Hlen.
    iMod (fills_update _ _ (ty_empty T) with "Hf") as "Hf"; [by rewrite ty_empty_size|].
    iMod (towers_update _ _ ((λ h, replicate h blank) <$> ty_heights T) with "Hg") as "Hg";
      [by rewrite blanks_heights|].
    iModIntro. iSplit; [done|]. iFrame "Hf Hg". iExists ws. iFrame "Hl". by iPureIntro.
  Qed.

  Lemma ty_rep_facts T (a : ty_car T) q ws :
    ty_rep T a q ws ⊢
    ⌜length ws = ty_size T ∧ length (ty_fill T a) = ty_size T ∧
     length <$> ty_ghost T a = ty_heights T⌝.
  Proof.
    iIntros "H". iDestruct (ty_rep_size with "H") as %?.
    iDestruct (ty_fill_size with "H") as %?. iDestruct (ty_ghost_heights with "H") as %?.
    iPureIntro. done.
  Qed.

  (** * The constructor of a value *)

  (** The record of the constructor of [v]. *)
  Definition ctor_of R Rs (v : ctors_car R Rs) : type Σ :=
    default R ((R :: Rs) !! ctors_index R Rs v).

  Lemma chosen_ctor_of R Rs (v : ctors_car R Rs) T (a : ty_car T) :
    chosen R Rs v T a → ctor_of R Rs v = T.
  Proof. intros Hc. by rewrite /ctor_of (chosen_at _ _ _ _ _ Hc). Qed.

  (** The level the type keeps above every cell, where a constructor is not
      fixed: the value as an erased value. *)
  Definition variant_top R Rs (v : ctors_car R Rs) : list erasure :=
    if tagged_fixed R Rs then [] else [tagged_code R Rs v].

  Lemma tagged_ghost_top R Rs w (v : ctors_car R Rs) :
    tagged_ghost R Rs w v = (λ g, g ++ variant_top R Rs v) <$> tagged_base_ghost R Rs w v.
  Proof.
    rewrite /tagged_ghost /variant_top. destruct (tagged_fixed R Rs); [|done].
    rewrite -{1}(list_fmap_id (tagged_base_ghost R Rs w v)). apply list_fmap_ext.
    intros _ g _. by rewrite app_nil_r.
  Qed.

  Lemma tagged_heights_top R Rs w (v : ctors_car R Rs) :
    tagged_heights R Rs w = (λ h, h + length (variant_top R Rs v)) <$> tagged_base_heights R Rs w.
  Proof.
    rewrite /tagged_heights /variant_top. destruct (tagged_fixed R Rs).
    - rewrite -{1}(list_fmap_id (tagged_base_heights R Rs w)). apply list_fmap_ext.
      intros _ h _. unfold id. simpl. lia.
    - apply list_fmap_ext. intros _ h _. simpl. lia.
  Qed.

  Lemma heights_top (tp : list erasure) (gs : list (list erasure)) :
    length <$> ((λ g, g ++ tp) <$> gs) = (λ h, h + length tp) <$> (length <$> gs).
  Proof.
    rewrite -!list_fmap_compose. apply list_fmap_ext. intros _ g _.
    by rewrite /= length_app.
  Qed.

  (** The levels of the room of a constructor, raised, have the heights of
      the type. *)
  Lemma raise_room_heights R Rs w T (gs : list (list erasure)) :
    T ∈ R :: Rs → length <$> gs = ty_heights T →
    length <$> raise (gs ++ replicate (tagged_room R Rs w - ty_size T) [])
      (max_heights (tagged_room R Rs w) (R :: Rs)) =
    max_heights (tagged_room R Rs w) (R :: Rs).
  Proof.
    intros HT Hg. apply raise_heights.
    have Hle := max_heights_ge (tagged_room R Rs w) (R :: Rs) T (tagged_rooms R Rs w) HT.
    rewrite /ctor_heights -Hg in Hle.
    apply Forall2_fmap_l. by rewrite fmap_app fmap_replicate.
  Qed.

  (** The words of the head of a cell of [v]: the tag of its constructor,
      then any words of padding up to [tagged_start]. *)
  Definition tag_head R Rs w (v : ctors_car R Rs) ws : vProp :=
    ⌜∃ wp, ws = tag_words w (ctors_index R Rs v) ++ wp ∧
      length wp = tagged_start R Rs w - w⌝%I.

  Global Instance tag_head_persistent R Rs w (v : ctors_car R Rs) ws :
    Persistent (tag_head R Rs w v ws).
  Proof. rewrite /tag_head. apply _. Qed.

  Global Instance tag_head_timeless R Rs w (v : ctors_car R Rs) ws :
    Timeless (tag_head R Rs w v ws).
  Proof. rewrite /tag_head. apply _. Qed.

  Lemma tag_head_length R Rs w (v : ctors_car R Rs) ws :
    tag_head R Rs w v ws ⊢ ⌜length ws = tagged_start R Rs w⌝.
  Proof.
    rewrite /tag_head. apply bi.pure_mono. intros (wp & -> & Hwp).
    have := tagged_start_ge R Rs w. rewrite length_app length_tag_words. lia.
  Qed.

  Lemma head_fill_length R Rs w :
    length (replicate w 0 ++ replicate (tagged_start R Rs w - w) 1) = tagged_start R Rs w.
  Proof. rewrite length_app !length_replicate. have := tagged_start_ge R Rs w. lia. Qed.

  Lemma room_heights_length R Rs w T :
    T ∈ R :: Rs →
    length (max_heights (tagged_room R Rs w) (R :: Rs)) =
    ty_size T + (tagged_room R Rs w - ty_size T).
  Proof.
    intros HT. rewrite length_max_heights; [|apply tagged_rooms].
    have := tagged_room_ge R Rs w T HT. lia.
  Qed.

  (** Each reading of a value of a type with a tag, cut where the record of
      its constructor starts and ends. *)
  Lemma tagged_fill_chosen R Rs w (v : ctors_car R Rs) T (a : ty_car T) :
    chosen R Rs v T a →
    tagged_fill R Rs w v =
    (replicate w 0 ++ replicate (tagged_start R Rs w - w) 1) ++ ty_fill T a ++
      replicate (tagged_room R Rs w - ty_size T) 1.
  Proof.
    intros Hc. by rewrite /tagged_fill (chosen_fill _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc)
      -app_assoc.
  Qed.

  Lemma tagged_ghost_chosen R Rs w (v : ctors_car R Rs) T (a : ty_car T) :
    chosen R Rs v T a →
    tagged_ghost R Rs w v =
    replicate (tagged_start R Rs w) (variant_top R Rs v) ++
      ((λ g, g ++ variant_top R Rs v) <$>
        raise (ty_ghost T a ++ replicate (tagged_room R Rs w - ty_size T) [])
          (max_heights (tagged_room R Rs w) (R :: Rs))).
  Proof.
    intros Hc. rewrite tagged_ghost_top /tagged_base_ghost (chosen_ghost _ _ _ _ _ Hc)
      (chosen_size _ _ _ _ _ Hc) fmap_app fmap_replicate.
    done.
  Qed.

  (** The cells hold bytes, so what the type says of their words is the
      head, the record and the room past it. *)
  Lemma tagged_rep_parts R Rs w (v : ctors_car R Rs) T (a : ty_car T) q ws :
    chosen R Rs v T a → Forall is_byte_val ws →
    tagged_rep R Rs w v q ws ⊣⊢
    ∃ w1 w2 w3, ⌜ws = w1 ++ w2 ++ w3 ∧ length w3 = tagged_room R Rs w - ty_size T⌝ ∗
      tag_head R Rs w v w1 ∗ ty_rep T a q w2.
  Proof.
    intros Hc Hb. rewrite (tagged_rep_chosen _ _ _ _ _ _ _ _ Hc) /tag_head. iSplit.
    - iIntros "(%ws1 & %ws2 & %ws3 & [-> [%H1 %H3]] & H & _)".
      iExists (tag_words w (ctors_index R Rs v) ++ ws1), ws2, ws3. iFrame "H".
      iPureIntro. split; [split; [by rewrite -app_assoc|done]|by exists ws1].
    - iIntros "(%w1 & %w2 & %w3 & [-> %H3] & %Hh & H)". destruct Hh as (wp & -> & Hwp).
      iExists wp, w2, w3. iFrame "H". iPureIntro.
      split_and!; [by rewrite -app_assoc|done..].
  Qed.

  Lemma access_tagged_owned R Rs w Hw Hn l (v : ctors_car R Rs) q :
    access (tagged R Rs w Hw Hn) l (Init v) q ⊣⊢
    ⌜placed_at (tagged R Rs w Hw Hn) l⌝ ∗
    owned l q (tagged_rep R Rs w v q) (tagged_fill R Rs w v) (tagged_ghost R Rs w v).
  Proof. done. Qed.

  (** The record of a constructor is at an address that has the facts of
      its type, where the cell has those of the type with a tag: every
      alignment of a constructor divides [tagged_start] and the alignment
      of the type, and the record ends inside the cell ([lang.md] 5). *)
  Lemma variant_placed R Rs (w : nat) (Hw : is_align w)
      (Hn : (Z.of_nat (length Rs) < 256 ^ Z.of_nat w)%Z) l T :
    T ∈ R :: Rs → placed_at (tagged R Rs w Hw Hn) l → placed_at T (l >> tagged_start R Rs w).
  Proof.
    intros HT Hp. apply (placed_at_inner T (tagged R Rs w Hw Hn) l (tagged_start R Rs w) Hp).
    - change (ty_align (tagged R Rs w Hw Hn)) with (tagged_align R Rs w).
      apply is_align_divide; [apply ty_align_ok|by apply tagged_align_is_align|].
      have := ctors_align_le R Rs T HT. rewrite /tagged_align. lia.
    - eapply Nat.divide_trans; [exact (ctors_align_divide R Rs T HT)|].
      apply round_up_spec, is_align_pos, ctors_align_is_align.
    - change (ty_size (tagged R Rs w Hw Hn)) with (tagged_size R Rs w).
      have := tagged_room_ge R Rs w T HT. have := tagged_size_room R Rs w. lia.
  Qed.

  (** * The shell of a variant *)

  (** What is left of the access to a cell of [v] when the access to the
      record [T] of its constructor is taken: the facts of the address of
      the cell; the tag and the padding up to [tagged_start], full and empty
      as the type marks them; the cells past the record up to the size of
      the type, which are empty; and the levels the type keeps above those
      of the record, which hold the value where the type keeps a level of
      its own. Any part reads the tag, and only the whole changes the
      levels. *)
  Definition variant_parts R Rs (w : nat) (Hw : is_align w)
      (Hn : (Z.of_nat (length Rs) < 256 ^ Z.of_nat w)%Z) l
      (v : ctors_car R Rs) T q : vProp :=
    (⌜placed_at (tagged R Rs w Hw Hn) l⌝ ∗
     owned l q (tag_head R Rs w v) (replicate w 0 ++ replicate (tagged_start R Rs w - w) 1)
       (replicate (tagged_start R Rs w) (variant_top R Rs v)) ∗
     owned (l >> (tagged_start R Rs w + ty_size T)) q
       (λ ws, ⌜length ws = tagged_room R Rs w - ty_size T⌝)%I
       (replicate (tagged_room R Rs w - ty_size T) 1)
       (replicate (tagged_room R Rs w - ty_size T) []) ∗
     lifts (l >> tagged_start R Rs w) q (ctor_heights (tagged_room R Rs w) T)
       (max_heights (tagged_room R Rs w) (R :: Rs)) (variant_top R Rs v))%I.

  Global Instance variant_parts_timeless R Rs w Hw Hn l (v : ctors_car R Rs) T q :
    Timeless (variant_parts R Rs w Hw Hn l v T q).
  Proof. rewrite /variant_parts. apply _. Qed.

  Global Instance variant_parts_fractional R Rs w Hw Hn l (v : ctors_car R Rs) T :
    Fractional (variant_parts R Rs w Hw Hn l v T).
  Proof.
    rewrite /variant_parts. apply fractional_sep; [apply _|].
    apply fractional_sep.
    { apply (owned_fractional _ _ (tagged_start R Rs w)); [intros ?; apply _|].
      apply tag_head_length. }
    apply fractional_sep; [apply owned_len_fractional|apply _].
  Qed.

  (** [Shell(at, content, part)] of a variant ([lang.md] 2.10): the shell
      of the constructor the content states. An empty cell states none, so
      it is never cut and has no shell. *)
  Definition variant_shell R Rs (w : nat) (Hw : is_align w)
      (Hn : (Z.of_nat (length Rs) < 256 ^ Z.of_nat w)%Z) l
      (c : content (tagged R Rs w Hw Hn)) q : vProp :=
    match c with
    | Uninit => False%I
    | Init v => variant_parts R Rs w Hw Hn l v (ctor_of R Rs v) q
    end.

  Lemma variant_shell_init R Rs w Hw Hn l (v : ctors_car R Rs) q :
    variant_shell R Rs w Hw Hn l (Init v) q = variant_parts R Rs w Hw Hn l v (ctor_of R Rs v) q.
  Proof. done. Qed.

  Global Instance variant_shell_timeless R Rs w Hw Hn l (c : content (tagged R Rs w Hw Hn)) q :
    Timeless (variant_shell R Rs w Hw Hn l c q).
  Proof. destruct c as [|v]; cbn [variant_shell]; apply _. Qed.

  (** The shell is cut by part, as the shell of a record is. *)
  Global Instance variant_shell_fractional R Rs w Hw Hn l (c : content (tagged R Rs w Hw Hn)) :
    Fractional (variant_shell R Rs w Hw Hn l c).
  Proof.
    destruct c as [|v]; [|exact (variant_parts_fractional R Rs w Hw Hn l v (ctor_of R Rs v))].
    intros p q. cbn [variant_shell]. iSplit; [iIntros "[]"|iIntros "[[] _]"].
  Qed.

  (** The whole shell is given any value of the same constructor: the tag
      stays, and the level of the type changes. *)
  Lemma variant_shell_update R Rs w Hw Hn l (v v' : ctors_car R Rs) :
    ctors_index R Rs v' = ctors_index R Rs v →
    variant_shell R Rs w Hw Hn l (Init v) 1 ⊢ |==> variant_shell R Rs w Hw Hn l (Init v') 1.
  Proof.
    intros Hi. rewrite !variant_shell_init.
    have Hct : ctor_of R Rs v' = ctor_of R Rs v by rewrite /ctor_of Hi.
    have Hth : tag_head R Rs w v' = tag_head R Rs w v by rewrite /tag_head Hi.
    have Ht : length (variant_top R Rs v) = length (variant_top R Rs v').
    { rewrite /variant_top. by destruct (tagged_fixed R Rs). }
    rewrite Hct /variant_parts Hth /owned.
    iIntros "(Hp & (Hw & Hf & Hg) & Hr & Hl)".
    iMod (lifts_update _ _ _ _ (variant_top R Rs v') Ht with "Hl") as "Hl".
    iMod (towers_update _ _ (replicate (tagged_start R Rs w) (variant_top R Rs v')) with "Hg")
      as "Hg"; [by rewrite !fmap_replicate Ht|].
    iModIntro. iFrame.
  Qed.

  (** * The tag, read through the shell *)

  (** The shell holds the [w] bytes at offset 0, which are the tag of the
      constructor its content states, and is whole again with them. *)
  Lemma variant_shell_tag R Rs w Hw Hn l (v : ctors_car R Rs) q :
    variant_shell R Rs w Hw Hn l (Init v) q ⊢
    cells l q (tag_words w (ctors_index R Rs v)) ∗
    (cells l q (tag_words w (ctors_index R Rs v)) -∗ variant_shell R Rs w Hw Hn l (Init v) q).
  Proof.
    rewrite variant_shell_init /variant_parts /owned /tag_head.
    iIntros "(Hp & [(%ws & Hl & %Hh) [Hf Hg]] & Hr & Hlift)".
    destruct Hh as (pad & -> & Hpad).
    iDestruct (cells_app with "Hl") as "[$ Hpads]". iIntros "Ht".
    iFrame "Hp Hf Hg Hr Hlift". iExists (tag_words w (ctors_index R Rs v) ++ pad).
    rewrite cells_app. iFrame "Ht Hpads". iPureIntro. exists pad. by split.
  Qed.

  (** A [match] on the address of a cell whose access was cut reads the tag
      through the shell, at any part ([lang.md] 2.6 and 2.10, "A variant in
      a cell"): the load of the [w] bytes at offset 0 gives the number of the
      constructor the content of the shell states, and the shell is given
      back as it was. *)
  Lemma shell_reads_tag R Rs w Hw Hn tid E l (v : ctors_car R Rs) q :
    ↑histN ⊆ E →
    {{{ variant_shell R Rs w Hw Hn l (Init v) q }}}
      load_int [ #l; #w; #0] @ tid; E
    {{{ RET #(ctors_index R Rs v); variant_shell R Rs w Hw Hn l (Init v) q }}}.
  Proof.
    iIntros (HE Φ) "Hs Post".
    have Hi : (Z.of_nat (ctors_index R Rs v) < 256 ^ Z.of_nat w)%Z
      by exact (tagged_index_bound R Rs w v Hn).
    have Hws : tag_words w (ctors_index R Rs v) =
      LitV <$> (byte_lit <$> tag_bytes w (ctors_index R Rs v)) by apply bytes_vals.
    have H8 : (Z.of_nat w = Z.of_nat (length (byte_lit <$> tag_bytes w (ctors_index R Rs v))))%Z
      by rewrite length_fmap length_tag_bytes.
    have Hnums : Forall2 (λ b n, byte_num b = Some n)
        (byte_lit <$> tag_bytes w (ctors_index R Rs v))
        ((λ j, byte_of (Z.of_nat (ctors_index R Rs v)) j) <$> seq 0 w).
    { rewrite /tag_bytes num_bytes_lit. apply mem_int_nums. }
    pose proof (load_int_spec tid E l q _ _ 0 HE Hnums) as Hload.
    rewrite -H8 le_num_bytes Z.mul_0_l Z.add_0_l Z.mod_small in Hload;
      [|split; [lia|exact Hi]].
    iDestruct (variant_shell_tag with "Hs") as "[Ht Hback]".
    iEval (rewrite Hws) in "Ht".
    iDestruct (cells_bytes with "Ht") as %Hbs.
    iDestruct (cells_vec_acc with "Ht") as "[Ht Hclose]".
    iApply (Hload with "Ht"). iIntros "!> Ht".
    iDestruct ("Hclose" $! (LitV <$> (byte_lit <$> tag_bytes w (ctors_index R Rs v)))
      with "[//] [//] Ht") as "Ht".
    iEval (rewrite -Hws) in "Ht".
    iApply "Post". by iApply "Hback".
  Qed.

  (** * Cutting the access to a variant at its constructor, and mending it *)

  (** The cut of a cell whose content is the constructor [T] applied to
      [a], and its mend at any part: the access to the cell is its shell
      and the access to the record of [T] at [tagged_start], at the same
      part. Left to right it is the cut. Right to left it is the mend, which
      gives back the content of the shell. *)
  Lemma variant_cut_mend R Rs w Hw Hn l (v : ctors_car R Rs) T (a : ty_car T) q :
    chosen R Rs v T a →
    access (tagged R Rs w Hw Hn) l (Init v) q ⊣⊢
    variant_shell R Rs w Hw Hn l (Init v) q ∗ access T (l >> tagged_start R Rs w) (Init a) q.
  Proof.
    intros Hc. have HT := chosen_in _ _ _ _ _ Hc.
    rewrite access_tagged_owned access_init_owned variant_shell_init
      (chosen_ctor_of _ _ _ _ _ Hc) /variant_parts /ctor_heights.
    rewrite (owned_proper_bytes l q _ (λ ws, ∃ w1 w2 w3,
      ⌜ws = w1 ++ w2 ++ w3 ∧ length w3 = tagged_room R Rs w - ty_size T⌝ ∗
      tag_head R Rs w v w1 ∗ ty_rep T a q w2)%I); last first.
    { intros ws Hb. by apply tagged_rep_parts. }
    rewrite (tagged_fill_chosen _ _ _ _ _ _ Hc) (tagged_ghost_chosen _ _ _ _ _ _ Hc).
    rewrite (owned_variant l q _ _ _ _ _ _ _ _ _ _ _ (variant_top R Rs v)
      (tag_head_length R Rs w v) (head_fill_length R Rs w)
      (length_replicate (tagged_start R Rs w) (variant_top R Rs v)) (ty_rep_facts T a q)
      (ty_heights_size T) (room_heights_length R Rs w T HT)).
    iSplit.
    - iIntros "(%Hp & Hh & Ht & Hr & Hl)". iSplitR "Ht".
      + iSplit; [done|]. iFrame.
      + iSplit; [iPureIntro; by apply (variant_placed R Rs w Hw Hn)|]. iFrame.
    - iIntros "[(%Hp & Hh & Hr & Hl) [_ Ht]]". iSplit; [done|]. iFrame.
  Qed.

  (** The mend at part 1: the whole shell, whatever value of the constructor
      it holds, and the record as it is give the access to the constructor
      applied to the record. The constructor is the one of the shell: a
      type may have two constructors of one record, so the place of the
      constructor is asked, not its record alone. *)
  Lemma variant_mend_whole R Rs w Hw Hn l (v v' : ctors_car R Rs) T (a' : ty_car T) :
    chosen R Rs v' T a' → ctors_index R Rs v' = ctors_index R Rs v →
    variant_shell R Rs w Hw Hn l (Init v) 1 ∗ access T (l >> tagged_start R Rs w) (Init a') 1 ⊢
    |==> access (tagged R Rs w Hw Hn) l (Init v') 1.
  Proof.
    iIntros (Hc' Hi) "[Hs Ht]".
    iMod (variant_shell_update _ _ _ _ _ _ v v' Hi with "Hs") as "Hs".
    iModIntro. rewrite (variant_cut_mend R Rs w Hw Hn l v' T a' 1 Hc'). iFrame.
  Qed.

  (** The same of a record that is empty as a whole: the cell is mended to
      [.Uninit], as a record is. *)
  Lemma variant_uninit_mend_whole R Rs w Hw Hn l (v : ctors_car R Rs) T (a : ty_car T) :
    chosen R Rs v T a →
    variant_shell R Rs w Hw Hn l (Init v) 1 ∗ access T (l >> tagged_start R Rs w) Uninit 1 ⊢
    |==> access (tagged R Rs w Hw Hn) l Uninit 1.
  Proof.
    intros Hc. have HT := chosen_in _ _ _ _ _ Hc.
    have HA := tag_head_length R Rs w v.
    have HB : ∀ ws, (λ ws, ⌜length ws = ty_size T⌝)%I ws ⊢@{vProp}
      ⌜length ws = ty_size T ∧ length (ty_empty T) = ty_size T ∧
       length <$> ((λ h, replicate h (@blank mem_atom)) <$> ty_heights T) = ty_heights T⌝.
    { iIntros (ws) "%H". iPureIntro. cbv beta.
      split; [done|split; [apply ty_empty_size|apply blanks_heights]]. }
    have HBlen : ∀ ws, (λ ws, ⌜length ws = ty_size T⌝)%I ws ⊢@{vProp} ⌜length ws = ty_size T⌝.
    { iIntros (ws) "%H". by iPureIntro. }
    have Hsize : tagged_start R Rs w + ty_size T + (tagged_room R Rs w - ty_size T) =
      ty_size (tagged R Rs w Hw Hn).
    { change (ty_size (tagged R Rs w Hw Hn)) with (tagged_size R Rs w). rewrite tagged_size_room.
      have := tagged_room_ge R Rs w T HT. lia. }
    have Hb : length ((replicate w 0 ++ replicate (tagged_start R Rs w - w) 1) ++ ty_empty T ++
        replicate (tagged_room R Rs w - ty_size T) 1) = ty_size (tagged R Rs w Hw Hn).
    { change (ty_size (tagged R Rs w Hw Hn)) with (tagged_size R Rs w).
      rewrite !length_app !length_replicate ty_empty_size tagged_size_room.
      have := tagged_start_ge R Rs w. have := tagged_room_ge R Rs w T HT. lia. }
    have Hg : length <$> (replicate (tagged_start R Rs w) (variant_top R Rs v) ++
        ((λ g, g ++ variant_top R Rs v) <$>
          raise (((λ h, replicate h blank) <$> ty_heights T) ++
            replicate (tagged_room R Rs w - ty_size T) [])
          (max_heights (tagged_room R Rs w) (R :: Rs)))) = ty_heights (tagged R Rs w Hw Hn).
    { change (ty_heights (tagged R Rs w Hw Hn)) with (tagged_heights R Rs w).
      rewrite (tagged_heights_top R Rs w v) /tagged_base_heights !fmap_app !fmap_replicate
        heights_top (raise_room_heights R Rs w T _ HT (blanks_heights (ty_heights T))).
      done. }
    rewrite variant_shell_init (chosen_ctor_of _ _ _ _ _ Hc) /variant_parts /ctor_heights
      (access_uninit_owned T).
    iIntros "[(%Hp & Hh & Hr & Hl) [_ Ht]]".
    iDestruct (bi.equiv_entails_1_2 _ _ (owned_variant l 1 _ _ _ _ _ _ _ _ _ _ _
      (variant_top R Rs v) HA (head_fill_length R Rs w)
      (length_replicate (tagged_start R Rs w) (variant_top R Rs v)) HB (ty_heights_size T)
      (room_heights_length R Rs w T HT)) with "[$Hh $Ht $Hr $Hl]") as "H".
    iApply (owned_uninit (tagged R Rs w Hw Hn) l _ _ _ _ Hp
      (split3_length _ _ _ _ (tagged_room R Rs w - ty_size T) HA HBlen) Hsize Hb Hg with "H").
  Qed.

  (** * The levels on top of a run of cells *)

  (** A list of levels raised to its own heights is itself. *)
  Lemma raise_self (gs : list (list erasure)) : raise gs (length <$> gs) = gs.
  Proof.
    induction gs as [|g gs IH]; [done|].
    change (raise (g :: gs) (length <$> g :: gs))
      with ((g ++ replicate (length g - length g) blank) :: raise gs (length <$> gs)).
    by rewrite Nat.sub_diag app_nil_r IH.
  Qed.

  (** The levels of each cell topped with [tp] are those levels, and [tp]
      above them. *)
  Lemma towers_tops l q (gs : list (list erasure)) (tp : list erasure) :
    towers l q ((λ g, g ++ tp) <$> gs) ⊣⊢
    towers l q gs ∗ lifts l q (length <$> gs) (length <$> gs) tp.
  Proof. rewrite -{1}(raise_self gs) towers_raise ?length_fmap //. Qed.

  (** A run of cells whose levels are topped with [tp], cut from the levels
      on top. The record's own facts give its heights. *)
  Lemma owned_tops l q (B : list val → vProp) bs gs hT tp :
    (∀ ws, B ws ⊢ ⌜length <$> gs = hT⌝) →
    owned l q B bs ((λ g, g ++ tp) <$> gs) ⊣⊢ owned l q B bs gs ∗ lifts l q hT hT tp.
  Proof.
    intros HB. rewrite /owned towers_tops. iSplit.
    - iIntros "[(%ws & Hl & Hb) [Hf [Hg Ht]]]". iDestruct (HB with "Hb") as %<-.
      iFrame.
    - iIntros "[[(%ws & Hl & Hb) [Hf Hg]] Ht]". iDestruct (HB with "Hb") as %<-.
      iFrame.
  Qed.

  (** A pure fact of the words of a run of cells is a fact apart. *)
  Lemma owned_pure l q (P : Prop) (A : list val → vProp) bs gs :
    owned l q (λ ws, ⌜P⌝ ∗ A ws)%I bs gs ⊣⊢ ⌜P⌝ ∗ owned l q A bs gs.
  Proof.
    rewrite /owned. iSplit.
    - iIntros "[(%ws & Hl & %HP & Ha) $]". iSplit; [done|]. iExists ws. iFrame.
    - iIntros "[%HP [(%ws & Hl & Ha) $]]". iExists ws. by iFrame.
  Qed.

  Lemma towers_room l q gs tp (n k : nat) hT :
    length gs = n → length <$> gs = hT →
    towers l q ((λ g, g ++ tp) <$> (gs ++ replicate k [])) ⊣⊢
    towers l q gs ∗ towers (l >> n) q (replicate k []) ∗
    lifts l q (hT ++ replicate k 0) (hT ++ replicate k 0) tp.
  Proof.
    intros <- <-. rewrite towers_tops towers_app fmap_app fmap_replicate /=.
    iSplit; [iIntros "([$ $] & $)"|iIntros "($ & $ & $)"].
  Qed.

  (** A run of cells cut in two: the cells of a record of [n] cells from
      [l], and [k] cells of padding past it, with the levels on top of the
      whole. It is [owned_variant] with no head. *)
  Lemma owned_room l q (B : list val → vProp) (n k : nat) bs gs hT tp :
    (∀ ws, B ws ⊢ ⌜length ws = n ∧ length bs = n ∧ length <$> gs = hT⌝) →
    length hT = n →
    owned l q (λ ws, ∃ w2 w3, ⌜ws = w2 ++ w3 ∧ length w3 = k⌝ ∗ B w2)%I
      (bs ++ replicate k 1) ((λ g, g ++ tp) <$> (gs ++ replicate k [])) ⊣⊢
    owned l q B bs gs ∗
    owned (l >> n) q (λ ws, ⌜length ws = k⌝)%I (replicate k 1) (replicate k []) ∗
    lifts l q (hT ++ replicate k 0) (hT ++ replicate k 0) tp.
  Proof.
    intros HB HhT. rewrite /owned. iSplit.
    - iIntros "[(%ws & Hl & %w2 & %w3 & [-> %H3] & Hb) [Hf Hg]]".
      iDestruct (HB with "Hb") as %(H2 & Hbs & Hgs).
      have Hgl : length gs = n by rewrite -HhT -Hgs length_fmap.
      iDestruct (cells_app with "Hl") as "[Hl2 Hl3]".
      iDestruct (fills_app with "Hf") as "[Hf2 Hf3]".
      iDestruct (towers_room l q gs tp n k hT Hgl Hgs with "Hg") as "(Hg2 & Hg3 & Hg4)".
      rewrite H2 Hbs. iSplitL "Hl2 Hb Hf2 Hg2"; [iFrame "Hf2 Hg2"; iExists w2; iFrame|].
      iFrame "Hf3 Hg3 Hg4". iExists w3. iFrame "Hl3". by iPureIntro.
    - iIntros "([(%w2 & Hl2 & Hb) [Hf2 Hg2]] & [(%w3 & Hl3 & %H3) [Hf3 Hg3]] & Hg4)".
      iDestruct (HB with "Hb") as %(H2 & Hbs & Hgs).
      have Hgl : length gs = n by rewrite -HhT -Hgs length_fmap.
      rewrite fills_app (towers_room l q gs tp n k hT Hgl Hgs) Hbs.
      iFrame "Hf2 Hf3 Hg2 Hg3 Hg4". iExists (w2 ++ w3). rewrite cells_app H2.
      iFrame "Hl2 Hl3". iExists w2, w3. iFrame "Hb". by iPureIntro.
  Qed.

  Lemma split2_length (B : list val → vProp) (n k : nat) :
    (∀ ws, B ws ⊢ ⌜length ws = n⌝) →
    ∀ ws, (∃ w2 w3, ⌜ws = w2 ++ w3 ∧ length w3 = k⌝ ∗ B w2) ⊢ ⌜length ws = (n + k)%nat⌝.
  Proof.
    iIntros (HB ws) "(%w2 & %w3 & [-> %H3] & Hb)". iDestruct (HB with "Hb") as %H2.
    iPureIntro. rewrite length_app. lia.
  Qed.

  (** * A variant with no tag *)

  (** The level the type with no tag keeps above every cell, where its
      constructor is not fixed: the value as an erased value. *)
  Definition untagged_top R Rs (j : nat) (v : ctors_car R Rs) : list erasure :=
    if untagged_fixed R Rs j then [] else [ctors_code R Rs v].

  Lemma untagged_ghost_top R Rs j (v : ctors_car R Rs) :
    untagged_ghost R Rs j v = (λ g, g ++ untagged_top R Rs j v) <$> untagged_base_ghost R Rs v.
  Proof.
    rewrite /untagged_ghost /untagged_top. destruct (untagged_fixed R Rs j); [|done].
    rewrite -{1}(list_fmap_id (untagged_base_ghost R Rs v)). apply list_fmap_ext.
    intros _ g _. by rewrite app_nil_r.
  Qed.

  Lemma untagged_heights_top R Rs j (v : ctors_car R Rs) :
    untagged_heights R Rs j =
    (λ h, h + length (untagged_top R Rs j v)) <$> untagged_base_heights R Rs j.
  Proof.
    rewrite /untagged_heights /untagged_top. destruct (untagged_fixed R Rs j).
    - rewrite -{1}(list_fmap_id (untagged_base_heights R Rs j)). apply list_fmap_ext.
      intros _ h _. unfold id. simpl. lia.
    - apply list_fmap_ext. intros _ h _. simpl. lia.
  Qed.

  Lemma untagged_fill_chosen R Rs (v : ctors_car R Rs) T (a : ty_car T) :
    chosen R Rs v T a →
    untagged_fill R Rs v = ty_fill T a ++ replicate (untagged_size R Rs - ty_size T) 1.
  Proof. intros Hc. by rewrite /untagged_fill (chosen_fill _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc). Qed.

  Lemma untagged_ghost_chosen R Rs j (v : ctors_car R Rs) T (a : ty_car T) :
    chosen R Rs v T a →
    untagged_ghost R Rs j v =
    (λ g, g ++ untagged_top R Rs j v) <$>
      (ty_ghost T a ++ replicate (untagged_size R Rs - ty_size T) []).
  Proof.
    intros Hc. by rewrite untagged_ghost_top /untagged_base_ghost (chosen_ghost _ _ _ _ _ Hc)
      (chosen_size _ _ _ _ _ Hc).
  Qed.

  (** The cells hold bytes, so what the type says of their words is that
      the constructor is [j], the record, and the padding past it. *)
  Lemma untagged_rep_parts R Rs j (v : ctors_car R Rs) T (a : ty_car T) q ws :
    chosen R Rs v T a → Forall is_byte_val ws →
    untagged_rep R Rs j v q ws ⊣⊢
    ⌜ctors_index R Rs v = j⌝ ∗
    ∃ w2 w3, ⌜ws = w2 ++ w3 ∧ length w3 = untagged_size R Rs - ty_size T⌝ ∗ ty_rep T a q w2.
  Proof.
    intros Hc Hb. rewrite (untagged_rep_chosen _ _ _ _ _ _ _ _ Hc). iSplit.
    - iIntros "[$ (%w2 & %w3 & Hp & H & _)]". iExists w2, w3. iFrame.
    - iIntros "[$ (%w2 & %w3 & Hp & H)]". iExists w2, w3. iFrame. by iPureIntro.
  Qed.

  Lemma access_untagged_owned R Rs j l (v : ctors_car R Rs) q :
    access (untagged R Rs j) l (Init v) q ⊣⊢
    ⌜placed_at (untagged R Rs j) l⌝ ∗
    owned l q (untagged_rep R Rs j v q) (untagged_fill R Rs v) (untagged_ghost R Rs j v).
  Proof. done. Qed.

  (** The record of a constructor is at the address of the cell, which has
      its facts: every alignment of a constructor divides the alignment of
      the type, and the record ends inside the cell ([lang.md] 5). *)
  Lemma untagged_placed R Rs j l T :
    T ∈ R :: Rs → placed_at (untagged R Rs j) l → placed_at T l.
  Proof.
    intros HT Hp. rewrite -(shift_lblock_0 l).
    apply (placed_at_inner T (untagged R Rs j) l 0 Hp).
    - exact (ctors_align_divide R Rs T HT).
    - apply Nat.divide_0_r.
    - change (ty_size (untagged R Rs j)) with (untagged_size R Rs).
      have := untagged_room_ge R Rs T HT. lia.
  Qed.

  (** What is left of the access to a cell of [v] with no tag when the
      access to the record [T] of its constructor is taken: the facts of
      the address of the cell, and that the constructor is the one [j] the
      indices leave; the cells past the record up to the size of the type,
      which are empty; and the levels the type keeps above those of the
      record, which hold the value where the type keeps a level of its own.
      There is no tag, so nothing else is kept. Only the whole changes the
      levels. *)
  Definition untagged_parts R Rs (j : nat) l (v : ctors_car R Rs) T q : vProp :=
    (⌜placed_at (untagged R Rs j) l ∧ ctors_index R Rs v = j⌝ ∗
     owned (l >> ty_size T) q
       (λ ws, ⌜length ws = untagged_size R Rs - ty_size T⌝)%I
       (replicate (untagged_size R Rs - ty_size T) 1)
       (replicate (untagged_size R Rs - ty_size T) []) ∗
     lifts l q (ctor_heights (untagged_size R Rs) T) (ctor_heights (untagged_size R Rs) T)
       (untagged_top R Rs j v))%I.

  Global Instance untagged_parts_timeless R Rs j l (v : ctors_car R Rs) T q :
    Timeless (untagged_parts R Rs j l v T q).
  Proof. rewrite /untagged_parts. apply _. Qed.

  Global Instance untagged_parts_fractional R Rs j l (v : ctors_car R Rs) T :
    Fractional (untagged_parts R Rs j l v T).
  Proof.
    rewrite /untagged_parts. apply fractional_sep; [apply _|].
    apply fractional_sep; [apply owned_len_fractional|apply _].
  Qed.

  (** [Shell(at, content, part)] of a variant with no tag ([lang.md] 2.10):
      the shell of the constructor the content states. An empty cell has
      none. *)
  Definition untagged_shell R Rs (j : nat) l (c : content (untagged R Rs j)) q : vProp :=
    match c with
    | Uninit => False%I
    | Init v => untagged_parts R Rs j l v (ctor_of R Rs v) q
    end.

  Lemma untagged_shell_init R Rs j l (v : ctors_car R Rs) q :
    untagged_shell R Rs j l (Init v) q = untagged_parts R Rs j l v (ctor_of R Rs v) q.
  Proof. done. Qed.

  Global Instance untagged_shell_timeless R Rs j l (c : content (untagged R Rs j)) q :
    Timeless (untagged_shell R Rs j l c q).
  Proof. destruct c as [|v]; cbn [untagged_shell]; apply _. Qed.

  Global Instance untagged_shell_fractional R Rs j l (c : content (untagged R Rs j)) :
    Fractional (untagged_shell R Rs j l c).
  Proof.
    destruct c as [|v]; [|exact (untagged_parts_fractional R Rs j l v (ctor_of R Rs v))].
    intros p q. cbn [untagged_shell]. iSplit; [iIntros "[]"|iIntros "[[] _]"].
  Qed.

  (** The whole shell is given any value of the same constructor: the level
      of the type changes. *)
  Lemma untagged_shell_update R Rs j l (v v' : ctors_car R Rs) :
    ctors_index R Rs v' = ctors_index R Rs v →
    untagged_shell R Rs j l (Init v) 1 ⊢ |==> untagged_shell R Rs j l (Init v') 1.
  Proof.
    intros Hi. rewrite !untagged_shell_init.
    have Hct : ctor_of R Rs v' = ctor_of R Rs v by rewrite /ctor_of Hi.
    have Ht : length (untagged_top R Rs j v) = length (untagged_top R Rs j v').
    { rewrite /untagged_top. by destruct (untagged_fixed R Rs j). }
    rewrite Hct /untagged_parts Hi.
    iIntros "($ & $ & Hl)". iApply (lifts_update _ _ _ _ _ Ht with "Hl").
  Qed.

  (** The cut of a cell with no tag whose content is the constructor [T]
      applied to [a], and its mend at any part: the access to the cell is
      its shell and the access to the record of [T] at the address of the
      cell, at the same part. *)
  Lemma untagged_cut_mend R Rs j l (v : ctors_car R Rs) T (a : ty_car T) q :
    chosen R Rs v T a →
    access (untagged R Rs j) l (Init v) q ⊣⊢
    untagged_shell R Rs j l (Init v) q ∗ access T l (Init a) q.
  Proof.
    intros Hc. have HT := chosen_in _ _ _ _ _ Hc.
    rewrite access_untagged_owned access_init_owned untagged_shell_init
      (chosen_ctor_of _ _ _ _ _ Hc) /untagged_parts /ctor_heights.
    rewrite (owned_proper_bytes l q _ (λ ws, ⌜ctors_index R Rs v = j⌝ ∗ ∃ w2 w3,
      ⌜ws = w2 ++ w3 ∧ length w3 = untagged_size R Rs - ty_size T⌝ ∗ ty_rep T a q w2)%I);
      last first.
    { intros ws Hb. by apply untagged_rep_parts. }
    rewrite owned_pure (untagged_fill_chosen _ _ _ _ _ Hc) (untagged_ghost_chosen _ _ _ _ _ _ Hc).
    rewrite (owned_room l q _ _ _ _ _ _ (untagged_top R Rs j v) (ty_rep_facts T a q)
      (ty_heights_size T)).
    iSplit.
    - iIntros "(%Hp & %Hj & Hr & Hpad & Hl)". iSplitR "Hr".
      + iSplit; [done|]. iFrame.
      + iSplit; [iPureIntro; by apply (untagged_placed R Rs j)|]. iFrame.
    - iIntros "[([%Hp %Hj] & Hpad & Hl) [_ Hr]]". do 2 (iSplit; [done|]). iFrame.
  Qed.

  (** The mend at part 1: the whole shell and the record as it is give the
      access to the constructor applied to the record. *)
  Lemma untagged_mend_whole R Rs j l (v v' : ctors_car R Rs) T (a' : ty_car T) :
    chosen R Rs v' T a' → ctors_index R Rs v' = ctors_index R Rs v →
    untagged_shell R Rs j l (Init v) 1 ∗ access T l (Init a') 1 ⊢
    |==> access (untagged R Rs j) l (Init v') 1.
  Proof.
    iIntros (Hc' Hi) "[Hs Ht]".
    iMod (untagged_shell_update _ _ _ _ v v' Hi with "Hs") as "Hs".
    iModIntro. rewrite (untagged_cut_mend R Rs j l v' T a' 1 Hc'). iFrame.
  Qed.

  (** The same of a record that is empty as a whole: the cell is mended to
      [.Uninit]. *)
  Lemma untagged_uninit_mend_whole R Rs j l (v : ctors_car R Rs) T (a : ty_car T) :
    chosen R Rs v T a →
    untagged_shell R Rs j l (Init v) 1 ∗ access T l Uninit 1 ⊢
    |==> access (untagged R Rs j) l Uninit 1.
  Proof.
    intros Hc. have HT := chosen_in _ _ _ _ _ Hc.
    have HB : ∀ ws, (λ ws, ⌜length ws = ty_size T⌝)%I ws ⊢@{vProp}
      ⌜length ws = ty_size T ∧ length (ty_empty T) = ty_size T ∧
       length <$> ((λ h, replicate h (@blank mem_atom)) <$> ty_heights T) = ty_heights T⌝.
    { iIntros (ws) "%H". iPureIntro. cbv beta.
      split; [done|split; [apply ty_empty_size|apply blanks_heights]]. }
    have HBlen : ∀ ws, (λ ws, ⌜length ws = ty_size T⌝)%I ws ⊢@{vProp} ⌜length ws = ty_size T⌝.
    { iIntros (ws) "%H". by iPureIntro. }
    have Hroom := untagged_room_ge R Rs T HT.
    have Hsize : ty_size T + (untagged_size R Rs - ty_size T) = ty_size (untagged R Rs j).
    { change (ty_size (untagged R Rs j)) with (untagged_size R Rs). lia. }
    have Hb : length (ty_empty T ++ replicate (untagged_size R Rs - ty_size T) 1) =
      ty_size (untagged R Rs j).
    { change (ty_size (untagged R Rs j)) with (untagged_size R Rs).
      rewrite length_app length_replicate ty_empty_size. lia. }
    rewrite untagged_shell_init (chosen_ctor_of _ _ _ _ _ Hc) /untagged_parts /ctor_heights
      (access_uninit_owned T).
    iIntros "[([%Hp %Hj] & Hr & Hl) [_ Ht]]".
    have Hg : length <$> ((λ g, g ++ untagged_top R Rs j v) <$>
        (((λ h, replicate h blank) <$> ty_heights T) ++
          replicate (untagged_size R Rs - ty_size T) [])) = ty_heights (untagged R Rs j).
    { change (ty_heights (untagged R Rs j)) with (untagged_heights R Rs j).
      destruct (untagged_chosen R Rs j v T a Hc Hj) as (_ & Hh & _).
      rewrite (untagged_heights_top R Rs j v) Hh heights_top fmap_app blanks_heights
        fmap_replicate.
      done. }
    iDestruct (bi.equiv_entails_1_2 _ _ (owned_room l 1 _ _ _ _ _ _
      (untagged_top R Rs j v) HB (ty_heights_size T)) with "[$Ht $Hr $Hl]") as "H".
    iApply (owned_uninit (untagged R Rs j) l _ _ _ _ Hp
      (split2_length _ _ (untagged_size R Rs - ty_size T) HBlen) Hsize Hb Hg with "H").
  Qed.

  (** * A variant of the niche shape *)

  (** The levels of a run of cells raised to the heights [hs], cut where a
      record that starts at the run ends. *)
  Lemma towers_raised l q gs hs tp (n k : nat) hT :
    length gs = n → length <$> gs = hT → length hs = n + k →
    towers l q ((λ g, g ++ tp) <$> raise (gs ++ replicate k []) hs) ⊣⊢
    towers l q gs ∗ towers (l >> n) q (replicate k []) ∗
    lifts l q (hT ++ replicate k 0) hs tp.
  Proof.
    intros <- <- Hhs. rewrite towers_raise; last first.
    { rewrite length_app length_replicate. lia. }
    rewrite towers_app fmap_app fmap_replicate /=.
    iSplit; [iIntros "[[$ $] $]"|iIntros "($ & $ & $)"].
  Qed.

  (** A run of cells cut in two, as [owned_room] does, under levels raised
      to the heights of the type. *)
  Lemma owned_raised l q (B : list val → vProp) (n k : nat) bs gs hT hs tp :
    (∀ ws, B ws ⊢ ⌜length ws = n ∧ length bs = n ∧ length <$> gs = hT⌝) →
    length hT = n → length hs = n + k →
    owned l q (λ ws, ∃ w2 w3, ⌜ws = w2 ++ w3 ∧ length w3 = k⌝ ∗ B w2)%I
      (bs ++ replicate k 1) ((λ g, g ++ tp) <$> raise (gs ++ replicate k []) hs) ⊣⊢
    owned l q B bs gs ∗
    owned (l >> n) q (λ ws, ⌜length ws = k⌝)%I (replicate k 1) (replicate k []) ∗
    lifts l q (hT ++ replicate k 0) hs tp.
  Proof.
    intros HB HhT Hhs. rewrite /owned. iSplit.
    - iIntros "[(%ws & Hl & %w2 & %w3 & [-> %H3] & Hb) [Hf Hg]]".
      iDestruct (HB with "Hb") as %(H2 & Hbs & Hgs).
      have Hgl : length gs = n by rewrite -HhT -Hgs length_fmap.
      iDestruct (cells_app with "Hl") as "[Hl2 Hl3]".
      iDestruct (fills_app with "Hf") as "[Hf2 Hf3]".
      iDestruct (towers_raised l q gs hs tp n k hT Hgl Hgs Hhs with "Hg") as "(Hg2 & Hg3 & Hg4)".
      rewrite H2 Hbs. iSplitL "Hl2 Hb Hf2 Hg2"; [iFrame "Hf2 Hg2"; iExists w2; iFrame|].
      iFrame "Hf3 Hg3 Hg4". iExists w3. iFrame "Hl3". by iPureIntro.
    - iIntros "([(%w2 & Hl2 & Hb) [Hf2 Hg2]] & [(%w3 & Hl3 & %H3) [Hf3 Hg3]] & Hg4)".
      iDestruct (HB with "Hb") as %(H2 & Hbs & Hgs).
      have Hgl : length gs = n by rewrite -HhT -Hgs length_fmap.
      rewrite fills_app (towers_raised l q gs hs tp n k hT Hgl Hgs Hhs) Hbs.
      iFrame "Hf2 Hf3 Hg2 Hg3 Hg4". iExists (w2 ++ w3). rewrite cells_app H2.
      iFrame "Hl2 Hl3". iExists w2, w3. iFrame "Hb". by iPureIntro.
  Qed.

  (** The levels of the room of a constructor at offset 0, raised, have the
      heights of the type. *)
  Lemma raise_untagged_heights R Rs T (gs : list (list erasure)) :
    T ∈ R :: Rs → length <$> gs = ty_heights T →
    length <$> raise (gs ++ replicate (untagged_size R Rs - ty_size T) [])
      (max_heights (untagged_size R Rs) (R :: Rs)) =
    max_heights (untagged_size R Rs) (R :: Rs).
  Proof.
    intros HT Hg. apply raise_heights.
    have Hle := max_heights_ge (untagged_size R Rs) (R :: Rs) T (untagged_rooms R Rs) HT.
    rewrite /ctor_heights -Hg in Hle.
    apply Forall2_fmap_l. by rewrite fmap_app fmap_replicate.
  Qed.

  Lemma max_heights_length R Rs T :
    T ∈ R :: Rs →
    length (max_heights (untagged_size R Rs) (R :: Rs)) =
    ty_size T + (untagged_size R Rs - ty_size T).
  Proof.
    intros HT. rewrite length_max_heights; [|apply untagged_rooms].
    have := untagged_room_ge R Rs T HT. lia.
  Qed.

  Section niche_cells.
    Local Set Default Proof Using "All".
    Context (R : type Σ) (Rs : list (type Σ)) (held at' width low : nat).
    Context (Hok : niche_ok R Rs held at' width).

    Local Notation N := (niche R Rs held at' width low Hok).
    Local Notation room := (untagged_size R Rs).

    Lemma niche_ghost_top (v : ctors_car R Rs) :
      niche_ghost R Rs v = (λ g, g ++ variant_top R Rs v) <$> niche_base_ghost R Rs v.
    Proof.
      rewrite /niche_ghost /variant_top. destruct (tagged_fixed R Rs); [|done].
      rewrite -{1}(list_fmap_id (niche_base_ghost R Rs v)). apply list_fmap_ext.
      intros _ g _. by rewrite app_nil_r.
    Qed.

    Lemma niche_heights_top (v : ctors_car R Rs) :
      niche_heights R Rs = (λ h, h + length (variant_top R Rs v)) <$> niche_base_heights R Rs.
    Proof.
      rewrite /niche_heights /variant_top. destruct (tagged_fixed R Rs).
      - rewrite -{1}(list_fmap_id (niche_base_heights R Rs)). apply list_fmap_ext.
        intros _ h _. unfold id. simpl. lia.
      - apply list_fmap_ext. intros _ h _. simpl. lia.
    Qed.

    Lemma niche_fill_chosen (v : ctors_car R Rs) T (a : ty_car T) :
      chosen R Rs v T a → ctors_index R Rs v = held →
      niche_fill R Rs held at' width v = ty_fill T a ++ replicate (room - ty_size T) 1.
    Proof.
      intros Hc Hi. by rewrite /niche_fill decide_True // (chosen_fill _ _ _ _ _ Hc)
        (chosen_size _ _ _ _ _ Hc).
    Qed.

    Lemma niche_ghost_chosen (v : ctors_car R Rs) T (a : ty_car T) :
      chosen R Rs v T a →
      niche_ghost R Rs v =
      (λ g, g ++ variant_top R Rs v) <$>
        raise (ty_ghost T a ++ replicate (room - ty_size T) []) (max_heights room (R :: Rs)).
    Proof.
      intros Hc. by rewrite niche_ghost_top /niche_base_ghost (chosen_ghost _ _ _ _ _ Hc)
        (chosen_size _ _ _ _ _ Hc).
    Qed.

    (** The cells hold bytes, so what the type says of the words of a value
        of [held] is that its record leaves out the numbers taken, the
        record, and the padding past it. *)
    Lemma niche_rep_parts (v : ctors_car R Rs) T (a : ty_car T) q ws :
      chosen R Rs v T a → ctors_index R Rs v = held → Forall is_byte_val ws →
      niche_rep R Rs held at' width low v q ws ⊣⊢
      ⌜niche_free R Rs held at' width low v⌝ ∗
      ∃ w2 w3, ⌜ws = w2 ++ w3 ∧ length w3 = room - ty_size T⌝ ∗ ty_rep T a q w2.
    Proof.
      intros Hc Hi Hb. rewrite (niche_rep_chosen _ _ _ _ _ _ Hok _ _ _ _ _ Hc). iSplit.
      - iIntros "(%w2 & %w3 & [-> [%H3 [%Hf _]]] & H & _)". iSplit; [done|].
        iExists w2, w3. by iFrame.
      - iIntros "[%Hf (%w2 & %w3 & [-> %H3] & H)]". iExists w2, w3. iFrame.
        iPureIntro. split_and!; try done.
    Qed.

    Lemma access_niche_owned l (v : ctors_car R Rs) q :
      access N l (Init v) q ⊣⊢
      ⌜placed_at N l⌝ ∗
      owned l q (niche_rep R Rs held at' width low v q) (niche_fill R Rs held at' width v)
        (niche_ghost R Rs v).
    Proof. done. Qed.

    (** The record of a constructor is at the address of the cell, which has
        its facts: every alignment of a constructor divides the alignment of
        the type, and the record ends inside the cell ([lang.md] 5). *)
    Lemma niche_placed l T : T ∈ R :: Rs → placed_at N l → placed_at T l.
    Proof.
      intros HT Hp. rewrite -(shift_lblock_0 l).
      apply (placed_at_inner T N l 0 Hp).
      - exact (ctors_align_divide R Rs T HT).
      - apply Nat.divide_0_r.
      - change (ty_size N) with room. have := untagged_room_ge R Rs T HT. lia.
    Qed.

    (** What is left of the access to a cell of [v], a value of [held], when
        the access to the record [T] of [held] is taken: the facts of the
        address of the cell, that the constructor is [held] and that its
        record leaves out the numbers taken; the cells past the record up to
        the size of the type, which are empty; and the levels the type keeps
        above those of the record, which hold the value where the type keeps
        a level of its own. Only the whole changes the levels. *)
    Definition niche_parts l (v : ctors_car R Rs) T q : vProp :=
      (⌜placed_at N l ∧ ctors_index R Rs v = held ∧
         niche_free R Rs held at' width low v⌝ ∗
       owned (l >> ty_size T) q (λ ws, ⌜length ws = room - ty_size T⌝)%I
         (replicate (room - ty_size T) 1) (replicate (room - ty_size T) []) ∗
       lifts l q (ctor_heights room T) (max_heights room (R :: Rs)) (variant_top R Rs v))%I.

    Global Instance niche_parts_timeless l (v : ctors_car R Rs) T q :
      Timeless (niche_parts l v T q).
    Proof. rewrite /niche_parts. apply _. Qed.

    Global Instance niche_parts_fractional l (v : ctors_car R Rs) T :
      Fractional (niche_parts l v T).
    Proof.
      rewrite /niche_parts. apply fractional_sep; [apply _|].
      apply fractional_sep; [apply owned_len_fractional|apply _].
    Qed.

    (** [Shell(at, content, part)] of a variant of the niche shape ([lang.md]
        2.10). Only [held] is cut. Another constructor takes no byte, so no
        path reaches a field of it in the cell, and a cell that holds it is
        written whole: it has no shell, as an empty cell has none. *)
    Definition niche_shell l (c : content N) q : vProp :=
      match c with
      | Init v =>
          if decide (ctors_index R Rs v = held) then niche_parts l v (ctor_of R Rs v) q
          else False%I
      | Uninit => False%I
      end.

    Lemma niche_shell_init l (v : ctors_car R Rs) q :
      ctors_index R Rs v = held →
      niche_shell l (Init v) q = niche_parts l v (ctor_of R Rs v) q.
    Proof. intros Hi. by rewrite /niche_shell decide_True. Qed.

    Global Instance niche_shell_timeless l (c : content N) q : Timeless (niche_shell l c q).
    Proof.
      destruct c as [|v]; cbn [niche_shell]; [apply _|].
      destruct (decide (ctors_index R Rs v = held)); apply _.
    Qed.

    Global Instance niche_shell_fractional l (c : content N) : Fractional (niche_shell l c).
    Proof.
      intros p q. destruct c as [|v]; cbn [niche_shell];
        [|destruct (decide (ctors_index R Rs v = held));
          [apply (niche_parts_fractional l v (ctor_of R Rs v))|]];
        (iSplit; [iIntros "[]"|iIntros "[[] _]"]).
    Qed.

    (** The cut of a cell whose content is [held] applied to [a], and its
        mend at any part: the access to the cell is its shell and the access
        to the record of [held] at the address of the cell, at the same
        part. *)
    Lemma niche_cut_mend l (v : ctors_car R Rs) T (a : ty_car T) q :
      chosen R Rs v T a → ctors_index R Rs v = held →
      access N l (Init v) q ⊣⊢ niche_shell l (Init v) q ∗ access T l (Init a) q.
    Proof.
      intros Hc Hi. have HT := chosen_in _ _ _ _ _ Hc.
      rewrite access_niche_owned access_init_owned niche_shell_init //
        (chosen_ctor_of _ _ _ _ _ Hc) /niche_parts /ctor_heights.
      rewrite (owned_proper_bytes l q _ (λ ws, ⌜niche_free R Rs held at' width low v⌝ ∗
        ∃ w2 w3, ⌜ws = w2 ++ w3 ∧ length w3 = room - ty_size T⌝ ∗ ty_rep T a q w2)%I);
        last first.
      { intros ws Hb. by apply niche_rep_parts. }
      rewrite owned_pure (niche_fill_chosen _ _ _ Hc Hi) (niche_ghost_chosen _ _ _ Hc).
      rewrite (owned_raised l q _ _ _ _ _ _ _ (variant_top R Rs v) (ty_rep_facts T a q)
        (ty_heights_size T) (max_heights_length R Rs T HT)).
      iSplit.
      - iIntros "(%Hp & %Hf & Hr & Hpad & Hl)". iSplitR "Hr".
        + iSplit; [done|]. iFrame.
        + iSplit; [iPureIntro; by apply niche_placed|]. iFrame.
      - iIntros "[([%Hp [_ %Hf]] & Hpad & Hl) [_ Hr]]". do 2 (iSplit; [done|]). iFrame.
    Qed.

    (** The mend at part 1: the whole shell and a record [a'] of [held] give
        the access to [held] applied to [a']. The bytes of [a'] must leave
        out the numbers taken, or they would read as another constructor, so
        that is asked. *)
    Lemma niche_mend_whole l (v v' : ctors_car R Rs) T (a' : ty_car T) :
      chosen R Rs v' T a' → ctors_index R Rs v' = ctors_index R Rs v →
      niche_free R Rs held at' width low v' →
      niche_shell l (Init v) 1 ∗ access T l (Init a') 1 ⊢ |==> access N l (Init v') 1.
    Proof.
      iIntros (Hc' Hidx Hf') "[Hs Ht]".
      destruct (decide (ctors_index R Rs v = held)) as [Hi|Hi]; last first.
      { by rewrite /niche_shell decide_False. }
      rewrite (niche_cut_mend l v' T a' 1 Hc'); [|congruence].
      rewrite !niche_shell_init //; [|congruence].
      have Hct : ctor_of R Rs v' = ctor_of R Rs v by rewrite /ctor_of Hidx.
      have Ht : length (variant_top R Rs v) = length (variant_top R Rs v').
      { rewrite /variant_top. by destruct (tagged_fixed R Rs). }
      rewrite Hct /niche_parts. iDestruct "Hs" as "([%Hp _] & Hpad & Hl)".
      iMod (lifts_update _ _ _ _ _ Ht with "Hl") as "Hl". iModIntro. iFrame.
      iPureIntro. split_and!; [done|congruence|done].
    Qed.

    (** The same of a record that is empty as a whole: the cell is mended to
        [.Uninit]. *)
    Lemma niche_uninit_mend_whole l (v : ctors_car R Rs) T (a : ty_car T) :
      chosen R Rs v T a →
      niche_shell l (Init v) 1 ∗ access T l Uninit 1 ⊢ |==> access N l Uninit 1.
    Proof.
      intros Hc. have HT := chosen_in _ _ _ _ _ Hc.
      destruct (decide (ctors_index R Rs v = held)) as [Hi|Hi]; last first.
      { iIntros "[Hs _]". by rewrite /niche_shell decide_False. }
      have HB : ∀ ws, (λ ws, ⌜length ws = ty_size T⌝)%I ws ⊢@{vProp}
        ⌜length ws = ty_size T ∧ length (ty_empty T) = ty_size T ∧
         length <$> ((λ h, replicate h (@blank mem_atom)) <$> ty_heights T) = ty_heights T⌝.
      { iIntros (ws) "%H". iPureIntro. cbv beta.
        split; [done|split; [apply ty_empty_size|apply blanks_heights]]. }
      have HBlen : ∀ ws,
        (λ ws, ⌜length ws = ty_size T⌝)%I ws ⊢@{vProp} ⌜length ws = ty_size T⌝.
      { iIntros (ws) "%H". by iPureIntro. }
      have Hroom := untagged_room_ge R Rs T HT.
      have Hsize : ty_size T + (room - ty_size T) = ty_size N.
      { change (ty_size N) with room. lia. }
      have Hb : length (ty_empty T ++ replicate (room - ty_size T) 1) = ty_size N.
      { change (ty_size N) with room. rewrite length_app length_replicate ty_empty_size. lia. }
      have Hg : length <$> ((λ g, g ++ variant_top R Rs v) <$>
          raise (((λ h, replicate h blank) <$> ty_heights T) ++ replicate (room - ty_size T) [])
            (max_heights room (R :: Rs))) = ty_heights N.
      { change (ty_heights N) with (niche_heights R Rs).
        rewrite (niche_heights_top v) /niche_base_heights heights_top
          (raise_untagged_heights R Rs T _ HT (blanks_heights (ty_heights T))).
        done. }
      rewrite niche_shell_init // (chosen_ctor_of _ _ _ _ _ Hc) /niche_parts /ctor_heights
        (access_uninit_owned T).
      iIntros "[([%Hp _] & Hr & Hl) [_ Ht]]".
      iDestruct (bi.equiv_entails_1_2 _ _ (owned_raised l 1 _ _ _ _ _ _ _
        (variant_top R Rs v) HB (ty_heights_size T) (max_heights_length R Rs T HT))
        with "[$Ht $Hr $Hl]") as "H".
      iApply (owned_uninit N l _ _ _ _ Hp
        (split2_length _ _ (room - ty_size T) HBlen) Hsize Hb Hg with "H").
    Qed.
  End niche_cells.
End variant_cells.

Global Typeclasses Opaque variant_shell untagged_shell niche_shell.
