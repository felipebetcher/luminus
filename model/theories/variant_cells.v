(** A variant in a cell ([lang.md] 2.10, "A variant in a cell"): the cut of
    the access to a type with a tag at the constructor its content states,
    with its shell, and its mend. The cell is laid out as section 5 of
    [lang.md] says: the tag at offset 0, then the record of the constructor
    at [tagged_start]. The cut gives the access to that record at that
    offset, and the shell keeps the rest of the cell. *)

From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Export variants builtin.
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

  Lemma tagged_ghost_top R Rs (v : ctors_car R Rs) :
    tagged_ghost R Rs v = (λ g, g ++ variant_top R Rs v) <$> tagged_base_ghost R Rs v.
  Proof.
    rewrite /tagged_ghost /variant_top. destruct (tagged_fixed R Rs); [|done].
    rewrite -{1}(list_fmap_id (tagged_base_ghost R Rs v)). apply list_fmap_ext.
    intros _ g _. by rewrite app_nil_r.
  Qed.

  Lemma tagged_heights_top R Rs (v : ctors_car R Rs) :
    tagged_heights R Rs = (λ h, h + length (variant_top R Rs v)) <$> tagged_base_heights R Rs.
  Proof.
    rewrite /tagged_heights /variant_top. destruct (tagged_fixed R Rs).
    - rewrite -{1}(list_fmap_id (tagged_base_heights R Rs)). apply list_fmap_ext.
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
  Lemma raise_room_heights R Rs T (gs : list (list erasure)) :
    T ∈ R :: Rs → length <$> gs = ty_heights T →
    length <$> raise (gs ++ replicate (tagged_room R Rs - ty_size T) [])
      (max_heights (tagged_room R Rs) (R :: Rs)) =
    max_heights (tagged_room R Rs) (R :: Rs).
  Proof.
    intros HT Hg. apply raise_heights.
    have Hle := max_heights_ge (tagged_room R Rs) (R :: Rs) T (tagged_rooms R Rs) HT.
    rewrite /ctor_heights -Hg in Hle.
    apply Forall2_fmap_l. by rewrite fmap_app fmap_replicate.
  Qed.

  (** The words of the head of a cell of [v]: the tag of its constructor,
      then any words of padding up to [tagged_start]. *)
  Definition tag_head R Rs (v : ctors_car R Rs) ws : vProp :=
    ⌜∃ wp, ws = tag_words (ctors_index R Rs v) ++ wp ∧ length wp = tagged_start R Rs - 8⌝%I.

  Global Instance tag_head_persistent R Rs (v : ctors_car R Rs) ws :
    Persistent (tag_head R Rs v ws).
  Proof. rewrite /tag_head. apply _. Qed.

  Global Instance tag_head_timeless R Rs (v : ctors_car R Rs) ws :
    Timeless (tag_head R Rs v ws).
  Proof. rewrite /tag_head. apply _. Qed.

  Lemma tag_head_length R Rs (v : ctors_car R Rs) ws :
    tag_head R Rs v ws ⊢ ⌜length ws = tagged_start R Rs⌝.
  Proof.
    rewrite /tag_head. apply bi.pure_mono. intros (wp & -> & Hwp).
    have := tagged_start_ge R Rs. rewrite length_app length_tag_words. lia.
  Qed.

  Lemma head_fill_length R Rs :
    length (replicate 8 0 ++ replicate (tagged_start R Rs - 8) 1) = tagged_start R Rs.
  Proof. rewrite length_app !length_replicate. have := tagged_start_ge R Rs. lia. Qed.

  Lemma room_heights_length R Rs T :
    T ∈ R :: Rs →
    length (max_heights (tagged_room R Rs) (R :: Rs)) =
    ty_size T + (tagged_room R Rs - ty_size T).
  Proof.
    intros HT. rewrite length_max_heights; [|apply tagged_rooms].
    have := tagged_room_ge R Rs T HT. lia.
  Qed.

  (** Each reading of a value of a type with a tag, cut where the record of
      its constructor starts and ends. *)
  Lemma tagged_fill_chosen R Rs (v : ctors_car R Rs) T (a : ty_car T) :
    chosen R Rs v T a →
    tagged_fill R Rs v =
    (replicate 8 0 ++ replicate (tagged_start R Rs - 8) 1) ++ ty_fill T a ++
      replicate (tagged_room R Rs - ty_size T) 1.
  Proof.
    intros Hc. by rewrite /tagged_fill (chosen_fill _ _ _ _ _ Hc) (chosen_size _ _ _ _ _ Hc)
      -app_assoc.
  Qed.

  Lemma tagged_ghost_chosen R Rs (v : ctors_car R Rs) T (a : ty_car T) :
    chosen R Rs v T a →
    tagged_ghost R Rs v =
    replicate (tagged_start R Rs) (variant_top R Rs v) ++
      ((λ g, g ++ variant_top R Rs v) <$>
        raise (ty_ghost T a ++ replicate (tagged_room R Rs - ty_size T) [])
          (max_heights (tagged_room R Rs) (R :: Rs))).
  Proof.
    intros Hc. rewrite tagged_ghost_top /tagged_base_ghost (chosen_ghost _ _ _ _ _ Hc)
      (chosen_size _ _ _ _ _ Hc) fmap_app fmap_replicate.
    done.
  Qed.

  (** The cells hold bytes, so what the type says of their words is the
      head, the record and the room past it. *)
  Lemma tagged_rep_parts R Rs (v : ctors_car R Rs) T (a : ty_car T) q ws :
    chosen R Rs v T a → Forall is_byte_val ws →
    tagged_rep R Rs v q ws ⊣⊢
    ∃ w1 w2 w3, ⌜ws = w1 ++ w2 ++ w3 ∧ length w3 = tagged_room R Rs - ty_size T⌝ ∗
      tag_head R Rs v w1 ∗ ty_rep T a q w2.
  Proof.
    intros Hc Hb. rewrite (tagged_rep_chosen _ _ _ _ _ _ _ Hc) /tag_head. iSplit.
    - iIntros "(%ws1 & %ws2 & %ws3 & [-> [%H1 %H3]] & H & _)".
      iExists (tag_words (ctors_index R Rs v) ++ ws1), ws2, ws3. iFrame "H".
      iPureIntro. split; [split; [by rewrite -app_assoc|done]|by exists ws1].
    - iIntros "(%w1 & %w2 & %w3 & [-> %H3] & %Hh & H)". destruct Hh as (wp & -> & Hwp).
      iExists wp, w2, w3. iFrame "H". iPureIntro.
      split_and!; [by rewrite -app_assoc|done..].
  Qed.

  Lemma access_tagged_owned R Rs Hn l (v : ctors_car R Rs) q :
    access (tagged R Rs Hn) l (Init v) q ⊣⊢
    ⌜placed_at (tagged R Rs Hn) l⌝ ∗
    owned l q (tagged_rep R Rs v q) (tagged_fill R Rs v) (tagged_ghost R Rs v).
  Proof. done. Qed.

  (** The record of a constructor is at an address that has the facts of
      its type, where the cell has those of the type with a tag: every
      alignment of a constructor divides [tagged_start] and the alignment
      of the type, and the record ends inside the cell ([lang.md] 5). *)
  Lemma variant_placed R Rs (Hn : (Z.of_nat (length Rs) < 256 ^ 8)%Z) l T :
    T ∈ R :: Rs → placed_at (tagged R Rs Hn) l → placed_at T (l >> tagged_start R Rs).
  Proof.
    intros HT Hp. apply (placed_at_inner T (tagged R Rs Hn) l (tagged_start R Rs) Hp).
    - change (ty_align (tagged R Rs Hn)) with (tagged_align R Rs).
      apply is_align_divide; [apply ty_align_ok|apply tagged_align_is_align|].
      have := ctors_align_le R Rs T HT. rewrite /tagged_align. lia.
    - eapply Nat.divide_trans; [exact (ctors_align_divide R Rs T HT)|].
      apply round_up_spec, is_align_pos, ctors_align_is_align.
    - change (ty_size (tagged R Rs Hn)) with (tagged_size R Rs).
      have := tagged_room_ge R Rs T HT. have := tagged_size_room R Rs. lia.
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
  Definition variant_parts R Rs (Hn : (Z.of_nat (length Rs) < 256 ^ 8)%Z) l
      (v : ctors_car R Rs) T q : vProp :=
    (⌜placed_at (tagged R Rs Hn) l⌝ ∗
     owned l q (tag_head R Rs v) (replicate 8 0 ++ replicate (tagged_start R Rs - 8) 1)
       (replicate (tagged_start R Rs) (variant_top R Rs v)) ∗
     owned (l >> (tagged_start R Rs + ty_size T)) q
       (λ ws, ⌜length ws = tagged_room R Rs - ty_size T⌝)%I
       (replicate (tagged_room R Rs - ty_size T) 1)
       (replicate (tagged_room R Rs - ty_size T) []) ∗
     lifts (l >> tagged_start R Rs) q (ctor_heights (tagged_room R Rs) T)
       (max_heights (tagged_room R Rs) (R :: Rs)) (variant_top R Rs v))%I.

  Global Instance variant_parts_timeless R Rs Hn l (v : ctors_car R Rs) T q :
    Timeless (variant_parts R Rs Hn l v T q).
  Proof. rewrite /variant_parts. apply _. Qed.

  Global Instance variant_parts_fractional R Rs Hn l (v : ctors_car R Rs) T :
    Fractional (variant_parts R Rs Hn l v T).
  Proof.
    rewrite /variant_parts. apply fractional_sep; [apply _|].
    apply fractional_sep.
    { apply (owned_fractional _ _ (tagged_start R Rs)); [intros ?; apply _|].
      apply tag_head_length. }
    apply fractional_sep; [apply owned_len_fractional|apply _].
  Qed.

  (** [Shell(at, content, part)] of a variant ([lang.md] 2.10): the shell
      of the constructor the content states. An empty cell states none, so
      it is never cut and has no shell. *)
  Definition variant_shell R Rs (Hn : (Z.of_nat (length Rs) < 256 ^ 8)%Z) l
      (c : content (tagged R Rs Hn)) q : vProp :=
    match c with
    | Uninit => False%I
    | Init v => variant_parts R Rs Hn l v (ctor_of R Rs v) q
    end.

  Lemma variant_shell_init R Rs Hn l (v : ctors_car R Rs) q :
    variant_shell R Rs Hn l (Init v) q = variant_parts R Rs Hn l v (ctor_of R Rs v) q.
  Proof. done. Qed.

  Global Instance variant_shell_timeless R Rs Hn l (c : content (tagged R Rs Hn)) q :
    Timeless (variant_shell R Rs Hn l c q).
  Proof. destruct c as [|v]; cbn [variant_shell]; apply _. Qed.

  (** The shell is cut by part, as the shell of a record is. *)
  Global Instance variant_shell_fractional R Rs Hn l (c : content (tagged R Rs Hn)) :
    Fractional (variant_shell R Rs Hn l c).
  Proof.
    destruct c as [|v]; [|exact (variant_parts_fractional R Rs Hn l v (ctor_of R Rs v))].
    intros p q. cbn [variant_shell]. iSplit; [iIntros "[]"|iIntros "[[] _]"].
  Qed.

  (** The whole shell is given any value of the same constructor: the tag
      stays, and the level of the type changes. *)
  Lemma variant_shell_update R Rs Hn l (v v' : ctors_car R Rs) :
    ctors_index R Rs v' = ctors_index R Rs v →
    variant_shell R Rs Hn l (Init v) 1 ⊢ |==> variant_shell R Rs Hn l (Init v') 1.
  Proof.
    intros Hi. rewrite !variant_shell_init.
    have Hct : ctor_of R Rs v' = ctor_of R Rs v by rewrite /ctor_of Hi.
    have Hth : tag_head R Rs v' = tag_head R Rs v by rewrite /tag_head Hi.
    have Ht : length (variant_top R Rs v) = length (variant_top R Rs v').
    { rewrite /variant_top. by destruct (tagged_fixed R Rs). }
    rewrite Hct /variant_parts Hth /owned.
    iIntros "(Hp & (Hw & Hf & Hg) & Hr & Hl)".
    iMod (lifts_update _ _ _ _ (variant_top R Rs v') Ht with "Hl") as "Hl".
    iMod (towers_update _ _ (replicate (tagged_start R Rs) (variant_top R Rs v')) with "Hg")
      as "Hg"; [by rewrite !fmap_replicate Ht|].
    iModIntro. iFrame.
  Qed.

  (** * Cutting the access to a variant at its constructor, and mending it *)

  (** The cut of a cell whose content is the constructor [T] applied to
      [a], and its mend at any part: the access to the cell is its shell
      and the access to the record of [T] at [tagged_start], at the same
      part. Left to right it is the cut. Right to left it is the mend, which
      gives back the content of the shell. *)
  Lemma variant_cut_mend R Rs Hn l (v : ctors_car R Rs) T (a : ty_car T) q :
    chosen R Rs v T a →
    access (tagged R Rs Hn) l (Init v) q ⊣⊢
    variant_shell R Rs Hn l (Init v) q ∗ access T (l >> tagged_start R Rs) (Init a) q.
  Proof.
    intros Hc. have HT := chosen_in _ _ _ _ _ Hc.
    rewrite access_tagged_owned access_init_owned variant_shell_init
      (chosen_ctor_of _ _ _ _ _ Hc) /variant_parts /ctor_heights.
    rewrite (owned_proper_bytes l q _ (λ ws, ∃ w1 w2 w3,
      ⌜ws = w1 ++ w2 ++ w3 ∧ length w3 = tagged_room R Rs - ty_size T⌝ ∗
      tag_head R Rs v w1 ∗ ty_rep T a q w2)%I); last first.
    { intros ws Hb. by apply tagged_rep_parts. }
    rewrite (tagged_fill_chosen _ _ _ _ _ Hc) (tagged_ghost_chosen _ _ _ _ _ Hc).
    rewrite (owned_variant l q _ _ _ _ _ _ _ _ _ _ _ (variant_top R Rs v)
      (tag_head_length R Rs v) (head_fill_length R Rs)
      (length_replicate (tagged_start R Rs) (variant_top R Rs v)) (ty_rep_facts T a q)
      (ty_heights_size T) (room_heights_length R Rs T HT)).
    iSplit.
    - iIntros "(%Hp & Hh & Ht & Hr & Hl)". iSplitR "Ht".
      + iSplit; [done|]. iFrame.
      + iSplit; [iPureIntro; by apply (variant_placed R Rs Hn)|]. iFrame.
    - iIntros "[(%Hp & Hh & Hr & Hl) [_ Ht]]". iSplit; [done|]. iFrame.
  Qed.

  (** The mend at part 1: the whole shell, whatever value of the constructor
      it holds, and the record as it is give the access to the constructor
      applied to the record. The constructor is the one of the shell: a
      type may have two constructors of one record, so the place of the
      constructor is asked, not its record alone. *)
  Lemma variant_mend_whole R Rs Hn l (v v' : ctors_car R Rs) T (a' : ty_car T) :
    chosen R Rs v' T a' → ctors_index R Rs v' = ctors_index R Rs v →
    variant_shell R Rs Hn l (Init v) 1 ∗ access T (l >> tagged_start R Rs) (Init a') 1 ⊢
    |==> access (tagged R Rs Hn) l (Init v') 1.
  Proof.
    iIntros (Hc' Hi) "[Hs Ht]".
    iMod (variant_shell_update _ _ _ _ v v' Hi with "Hs") as "Hs".
    iModIntro. rewrite (variant_cut_mend R Rs Hn l v' T a' 1 Hc'). iFrame.
  Qed.

  (** The same of a record that is empty as a whole: the cell is mended to
      [.Uninit], as a record is. *)
  Lemma variant_uninit_mend_whole R Rs Hn l (v : ctors_car R Rs) T (a : ty_car T) :
    chosen R Rs v T a →
    variant_shell R Rs Hn l (Init v) 1 ∗ access T (l >> tagged_start R Rs) Uninit 1 ⊢
    |==> access (tagged R Rs Hn) l Uninit 1.
  Proof.
    intros Hc. have HT := chosen_in _ _ _ _ _ Hc.
    have HA := tag_head_length R Rs v.
    have HB : ∀ ws, (λ ws, ⌜length ws = ty_size T⌝)%I ws ⊢@{vProp}
      ⌜length ws = ty_size T ∧ length (ty_empty T) = ty_size T ∧
       length <$> ((λ h, replicate h (@blank mem_atom)) <$> ty_heights T) = ty_heights T⌝.
    { iIntros (ws) "%H". iPureIntro. cbv beta.
      split; [done|split; [apply ty_empty_size|apply blanks_heights]]. }
    have HBlen : ∀ ws, (λ ws, ⌜length ws = ty_size T⌝)%I ws ⊢@{vProp} ⌜length ws = ty_size T⌝.
    { iIntros (ws) "%H". by iPureIntro. }
    have Hsize : tagged_start R Rs + ty_size T + (tagged_room R Rs - ty_size T) =
      ty_size (tagged R Rs Hn).
    { change (ty_size (tagged R Rs Hn)) with (tagged_size R Rs). rewrite tagged_size_room.
      have := tagged_room_ge R Rs T HT. lia. }
    have Hb : length ((replicate 8 0 ++ replicate (tagged_start R Rs - 8) 1) ++ ty_empty T ++
        replicate (tagged_room R Rs - ty_size T) 1) = ty_size (tagged R Rs Hn).
    { change (ty_size (tagged R Rs Hn)) with (tagged_size R Rs).
      rewrite !length_app !length_replicate ty_empty_size tagged_size_room.
      have := tagged_start_ge R Rs. have := tagged_room_ge R Rs T HT. lia. }
    have Hg : length <$> (replicate (tagged_start R Rs) (variant_top R Rs v) ++
        ((λ g, g ++ variant_top R Rs v) <$>
          raise (((λ h, replicate h blank) <$> ty_heights T) ++
            replicate (tagged_room R Rs - ty_size T) [])
          (max_heights (tagged_room R Rs) (R :: Rs)))) = ty_heights (tagged R Rs Hn).
    { change (ty_heights (tagged R Rs Hn)) with (tagged_heights R Rs).
      rewrite (tagged_heights_top R Rs v) /tagged_base_heights !fmap_app !fmap_replicate
        heights_top (raise_room_heights R Rs T _ HT (blanks_heights (ty_heights T))).
      done. }
    rewrite variant_shell_init (chosen_ctor_of _ _ _ _ _ Hc) /variant_parts /ctor_heights
      (access_uninit_owned T).
    iIntros "[(%Hp & Hh & Hr & Hl) [_ Ht]]".
    iDestruct (bi.equiv_entails_1_2 _ _ (owned_variant l 1 _ _ _ _ _ _ _ _ _ _ _
      (variant_top R Rs v) HA (head_fill_length R Rs)
      (length_replicate (tagged_start R Rs) (variant_top R Rs v)) HB (ty_heights_size T)
      (room_heights_length R Rs T HT)) with "[$Hh $Ht $Hr $Hl]") as "H".
    iApply (owned_uninit (tagged R Rs Hn) l _ _ _ _ Hp
      (split3_length _ _ _ _ (tagged_room R Rs - ty_size T) HA HBlen) Hsize Hb Hg with "H").
  Qed.
End variant_cells.

Global Typeclasses Opaque variant_shell.
