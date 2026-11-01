(** The three forms of memory that the checkers have built in: the cell of
    a local, the address of a field, and the cut of the access to a record
    by field, with its shell and its mend. *)

From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Export access instructions heap.
From iris.prelude Require Import options.

Section builtin.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (T : type Σ) (Ts : list (type Σ)) (l : loc) (q : Qp).
  Implicit Types (o : nat) (os : list nat).
  Local Typeclasses Transparent access owned alloc.

  (** * The cell of a local *)

  (** The frame mark of a local with an address: the right to end its
      cell. It is made with the cell and used once, where the cell ends. *)
  Definition frame T l : vProp := block l (ty_size T) 1.

  (** The binder gives an address, the whole access to its empty cell, and
      the frame mark. The first value is a write. The cell is at the
      alignment of [T]. *)
  Lemma local_begin T tid E :
    ↑histN ⊆ E →
    {{{ True }}}
      new_at (ty_align T) [ #(ty_size T) ] @ tid; E
    {{{ l, RET #l; access T l Uninit 1 ∗ frame T l }}}.
  Proof.
    iIntros (? Φ) "_ Post". iApply wp_fupd.
    wp_apply (new_at_spec with "[//]"); [done|apply align_range|].
    iIntros (l) "(%Hp & Hl & Hf & Hg & Hb)".
    iMod (cells_poison_access with "[$Hl $Hf $Hg]") as "Hl";
      [by apply placed_at_alloc|].
    iModIntro. iApply "Post". iFrame.
  Qed.

  (** The end of the cell takes the access back, whole, with the frame
      mark. The checker asks a content that may die: empty, or of class
      [*]. The premise is not used: the machine frees the cell whatever it
      holds. *)
  Lemma local_end T tid E l (c : content T) :
    ↑histN ⊆ E → c = Uninit ∨ Copy T →
    {{{ access T l c 1 ∗ frame T l }}}
      delete [ #(ty_size T); #l ] @ tid; E
    {{{ RET #☠; True }}}.
  Proof.
    iIntros (? _ Φ) "[Hl Hb] Post".
    iApply (free_any with "[$Hl Hb]"); [done| |].
    { rewrite /heap /alloc /frame. by iFrame. }
    iIntros "!> _". by iApply "Post".
  Qed.

  (** [alloca]: a local whose length arrives when the program runs, the
      cell of a local of [Array(T, nat(count))] ([lang.md] 4.2). It is
      empty, with its frame mark, and it ends as a local does: at the end
      of its block, or of each turn of a loop. *)
  Lemma alloca T tid E (count : nat) :
    ↑histN ⊆ E →
    {{{ True }}}
      new_at (ty_align T) [ #(count * ty_size T)%nat ] @ tid; E
    {{{ l, RET #l; access (array T count) l Uninit 1 ∗ frame (array T count) l }}}.
  Proof.
    iIntros (? Φ) "_ Post".
    iApply (local_begin (array T count) with "[//]"); [done|].
    iIntros "!>" (l) "[Hl Hb]". iApply "Post". iFrame.
  Qed.

  (** * The address of a field *)

  (** The field at the offset [o] of the record at [l]. *)
  Definition at_field l o : loc := l >> o.

  (** It is an addition and touches no cell. *)
  Lemma field tid E l o :
    ↑histN ⊆ E →
    {{{ True }}} #l +ₗ #o @ tid; E {{{ RET #(at_field l o); True }}}.
  Proof. apply offset_spec. Qed.

  (** * The shell of a record *)

  (** What the shell says of a content: nothing of an empty record, and of
      a full one its fields as erased values. An erased field is there
      whole. A field in the program is there as far as no cell says it. *)
  Definition shell_top Ts (c : content (record Ts)) : erasure :=
    match c with
    | Uninit => blank
    | Init vs => fields_top Ts vs
    end.

  (** The cells of padding of a record from the offset [o], each run of
      them at its offset: the part [q] of them, with any words, the mark
      [b], and no erased part. *)
  Fixpoint pads (A o : nat) (Ts : list (type Σ)) l q (b : nat) : vProp :=
    match Ts with
    | [] => owned (l >> o) q (λ ws, ⌜length ws = pad o A⌝)%I
        (replicate (pad o A) b) (replicate (pad o A) [])
    | T :: Ts =>
      (owned (l >> o) q (λ ws, ⌜length ws = pad o (ty_align T)⌝)%I
        (replicate (pad o (ty_align T)) b) (replicate (pad o (ty_align T)) []) ∗
       pads A (next o T) Ts l q b)%I
    end.

  Global Instance pads_timeless A o Ts l q b : Timeless (pads A o Ts l q b).
  Proof. revert o. induction Ts; intros; simpl; apply _. Qed.

  (** A run of cells of which nothing is known but its length is cut by
      part. *)
  Lemma owned_len_fractional l n bs gs :
    Fractional (λ q, owned l q (λ ws, ⌜length ws = n⌝)%I bs gs).
  Proof.
    intros p q. rewrite /owned. iSplit.
    - iIntros "[(%ws & [H1 H2] & %) [[F1 F2] [G1 G2]]]".
      iSplitL "H1 F1 G1"; iFrame; by iPureIntro.
    - iIntros "[[(%ws1 & H1 & %) [F1 G1]] [(%ws2 & H2 & %) [F2 G2]]]".
      iDestruct (cells_agree with "H1 H2") as %<-; [congruence|].
      iCombine "F1 F2" as "$". iCombine "G1 G2" as "$".
      iExists ws1. iCombine "H1 H2" as "$". done.
  Qed.

  Global Instance pads_fractional A o Ts l b : Fractional (λ q, pads A o Ts l q b).
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; simpl;
      [apply owned_len_fractional|].
    apply fractional_sep; [apply owned_len_fractional|apply IH].
  Qed.

  (** The whole of the padding sets its marks. *)
  Lemma pads_update A o Ts l b b' : pads A o Ts l 1 b ⊢ |==> pads A o Ts l 1 b'.
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o; simpl.
    - rewrite /owned. iIntros "[$ [Hf $]]".
      iApply (fills_update with "Hf"). by rewrite !length_replicate.
    - rewrite /owned. iIntros "[[$ [Hf $]] H]". iSplitL "Hf".
      + iApply (fills_update with "Hf"). by rewrite !length_replicate.
      + by iApply IH.
  Qed.

  (** The level of a record above the levels of its fields, on each of its
      cells, which holds [t]: where the record keeps one. A record whose
      fields of no cell are all fixed keeps none. *)
  Definition record_top Ts l (t : erasure) q : vProp :=
    if record_fixed Ts then True%I
    else ([∗ list] i ↦ h ∈ fields_heights (record_align Ts) 0 Ts,
            tower (l >> i) q h [t])%I.

  Global Instance record_top_timeless Ts l t q : Timeless (record_top Ts l t q).
  Proof. rewrite /record_top. destruct (record_fixed Ts); apply _. Qed.

  Global Instance record_top_fractional Ts l t : Fractional (record_top Ts l t).
  Proof.
    rewrite /record_top. destruct (record_fixed Ts); [|apply _].
    intros p q. iSplit; [by iIntros "_"|by iIntros "_"].
  Qed.

  (** [Shell(at, content, part)]: what is left of the access to a record
      when the accesses to its fields are taken. Where the record keeps a
      level, it is that level on each cell, held at the part [q]: it keeps
      the erased fields, any part of it reads them, and only the whole
      changes them. It owns the cells of padding, which are empty. *)
  Definition shell Ts l (c : content (record Ts)) q : vProp :=
    (⌜placed_at (record Ts) l⌝ ∗
     record_top Ts l (shell_top Ts c) q ∗ pads (record_align Ts) 0 Ts l q 1)%I.

  Global Instance shell_timeless Ts l c q : Timeless (shell Ts l c q).
  Proof. apply _. Qed.

  (** The shell is cut by part, as any erased part is. *)
  Global Instance shell_fractional Ts l c : Fractional (shell Ts l c).
  Proof. apply _. Qed.

  Lemma shell_split Ts l c p q :
    shell Ts l c (p + q) ⊣⊢ shell Ts l c p ∗ shell Ts l c q.
  Proof. apply shell_fractional. Qed.

  (** Two parts of one shell that keeps a level hold one top. So two
      holders of a record that is cut name the same erased fields. *)
  Lemma shell_agree Ts l (c1 c2 : content (record Ts)) q1 q2 :
    record_fixed Ts = false →
    (0 < fields_size (record_align Ts) 0 Ts)%nat →
    shell Ts l c1 q1 -∗ shell Ts l c2 q2 -∗ ⌜shell_top Ts c1 = shell_top Ts c2⌝.
  Proof.
    rewrite /shell /record_top -fields_heights_size. intros -> ?.
    iIntros "[_ [H1 _]] [_ [H2 _]]".
    destruct (fields_heights _ _ Ts) as [|h hs]; [simpl in *; lia|].
    rewrite !big_sepL_cons. iDestruct "H1" as "[H1 _]".
    iDestruct "H2" as "[H2 _]".
    by iDestruct (tower_agree with "H1 H2") as %[= ?].
  Qed.

  (** [Shell(at, content, part, taken)]: [taken] names the tokens the cut
      gave out, for the checker, and the shell holds nothing of it. It is
      erased, so the shell is the same at every [taken], and the mend reads
      it only to know a token by the cut that gave it (lang.md 2.10). *)
  Definition shell_named Ts l (c : content (record Ts)) q {A : Type} (taken : A) : vProp :=
    shell Ts l c q.

  Lemma shell_named_erased Ts l (c : content (record Ts)) q {A B : Type} (a : A) (b : B) :
    shell_named Ts l c q a ⊣⊢ shell_named Ts l c q b.
  Proof. done. Qed.

  (** The whole shell is given any content. *)
  Lemma shell_update Ts l (c c' : content (record Ts)) :
    shell Ts l c 1 ⊢ |==> shell Ts l c' 1.
  Proof.
    rewrite /shell /record_top. iIntros "[$ [H $]]".
    destruct (record_fixed Ts); [done|].
    iApply big_sepL_bupd.
    iApply (big_sepL_impl with "H"). iIntros "!>" (i h _) "H".
    by iApply (tower_update with "H").
  Qed.

  (** A level more on top of each tower is the towers and that level. *)
  Lemma towers_tops l q (t : erasure) gs :
    towers l q (tops t gs) ⊣⊢
    towers l q gs ∗ [∗ list] i ↦ h ∈ length <$> gs, tower (l >> i) q h [t].
  Proof.
    rewrite /towers /tops !big_sepL_fmap -big_sepL_sep.
    apply big_sepL_proper. intros i g _. by rewrite tower_app.
  Qed.

  Lemma blanks_S (hs : list nat) :
    (λ h, replicate h blank) <$> (S <$> hs) =
    tops (@blank mem_atom) ((λ h, replicate h blank) <$> hs).
  Proof.
    rewrite /tops -!list_fmap_compose. apply list_fmap_ext. intros _ h _.
    by rewrite /= replicate_cons_app.
  Qed.

  (** The access to a full record is the facts of its address, its top,
      and its fields with their padding, bare. *)
  Lemma record_tops Ts l (vs : fields Ts) q :
    access (record Ts) l (Init vs) q ⊣⊢
    ⌜placed_at (record Ts) l⌝ ∗ record_top Ts l (fields_top Ts vs) q ∗
    owned l q (fields_rep (record_align Ts) 0 Ts vs q)
      (fields_fill (record_align Ts) 0 Ts vs)
      (fields_ghost (record_align Ts) 0 Ts vs).
  Proof.
    rewrite /access. apply bi.sep_proper; [done|].
    rewrite (owned_proper_bytes l q _ (fields_rep (record_align Ts) 0 Ts vs q));
      last first.
    { intros ws Hb. simpl. iSplit; [iIntros "[$ _]"|iIntros "$"; by iPureIntro]. }
    rewrite /owned /= /record_ghost /record_top.
    destruct (record_fixed Ts).
    { iSplit; [iIntros "$"|iIntros "[_ $]"]. }
    rewrite towers_tops. iSplit.
    - iIntros "[(%ws & Hl & Hc) [Hf [Hg Ht]]]".
      iDestruct (fields_ghost_heights with "Hc") as %->. iFrame.
    - iIntros "[Ht [(%ws & Hl & Hc) [Hf Hg]]]".
      iDestruct (fields_ghost_heights with "Hc") as %->. iFrame.
  Qed.

  Lemma record_uninit_tops Ts l q :
    access (record Ts) l Uninit q ⊣⊢
    ⌜placed_at (record Ts) l⌝ ∗ record_top Ts l blank q ∗
    owned l q (λ ws, ⌜length ws = fields_size (record_align Ts) 0 Ts⌝)%I
      (fields_empty (record_align Ts) 0 Ts)
      ((λ h, replicate h blank) <$> fields_heights (record_align Ts) 0 Ts).
  Proof.
    rewrite /access. apply bi.sep_proper; [done|].
    rewrite /owned /= /record_heights /record_top.
    destruct (record_fixed Ts).
    { iSplit; [iIntros "$"|iIntros "[_ $]"]. }
    rewrite blanks_S towers_tops blanks_heights.
    iSplit.
    - iIntros "[$ [$ [$ $]]]".
    - iIntros "[$ [$ [$ $]]]".
  Qed.

  (** * Cutting the access to a record by field, and mending it *)

  Lemma shift_pad l o a : l >> o >> pad o a = l >> round_up o a.
  Proof. rewrite shift_lblock_assoc /round_up. f_equal; lia. Qed.

  Lemma shift_next l o T :
    l >> round_up o (ty_align T) >> ty_size T = l >> next o T.
  Proof. rewrite shift_lblock_assoc /next. f_equal; lia. Qed.

  (** The facts of the address [l] of a record whose fields [Ts] start
      from the offset [o]: it is above zero, [A] divides it and the
      alignment of each field divides [A], and the record ends below
      [2^64]. *)
  Definition fields_placed (A o : nat) (Ts : list (type Σ)) l : Prop :=
    (0 < addr l)%Z ∧ (Z.of_nat A | addr l)%Z ∧
    Forall (λ T, (ty_align T | A)%nat) Ts ∧
    (addr l + o + fields_size A o Ts < 2 ^ 64)%Z.

  Lemma record_placed Ts l :
    placed_at (record Ts) l → fields_placed (record_align Ts) 0 Ts l.
  Proof.
    intros [Hal Hf]. apply aligned_divide in Hal. destruct Hf as [H0 Hend].
    split; [done|]. split; [done|]. split; [|simpl in *; lia].
    apply Forall_forall. intros T HT.
    apply (struct_align_divide (layout Ts) (ty_size T, ty_align T)).
    - apply Forall_fmap, Forall_forall. intros ? _. apply ty_align_ok.
    - by apply (list_elem_of_fmap_2 (λ T : type Σ, (ty_size T, ty_align T))).
  Qed.

  (** The first field is at an address that has the facts of its type,
      and the rest of the fields start from the offset after it. *)
  Lemma fields_placed_cons A o T Ts l :
    fields_placed A o (T :: Ts) l →
    placed_at T (l >> round_up o (ty_align T)) ∧ fields_placed A (next o T) Ts l.
  Proof.
    intros (H0 & HA & HTs & Hend). apply Forall_cons in HTs as [HT HTs].
    pose proof (round_up_spec o (ty_align T)
      (is_align_pos _ (ty_align_ok T))) as [Hr _].
    simpl in Hend. rewrite /next /round_up in Hend |- *. split.
    - rewrite /placed_at aligned_divide /fits_at addr_shift. split; [|lia].
      apply Z.divide_add_r; [|by apply Nat2Z.divide].
      etrans; [|exact HA]. by apply Nat2Z.divide.
    - split; [done|]. split; [done|]. split; [done|]. lia.
  Qed.

  Lemma fields_cut_from A o Ts l (vs : fields Ts) q :
    fields_placed A o Ts l →
    owned (l >> o) q (fields_rep A o Ts vs q) (fields_fill A o Ts vs)
      (fields_ghost A o Ts vs) ⊣⊢
    pads A o Ts l q 1 ∗
    accesses Ts (struct_offsets o (layout Ts)) l (inits Ts vs) q.
  Proof.
    revert o vs. induction Ts as [|T Ts IH]; intros o vs Hpl; simpl.
    - iSplit; [by iIntros "$"|by iIntros "[$ _]"].
    - destruct vs as [v vs]. simpl.
      destruct (fields_placed_cons _ _ _ _ _ Hpl) as [HT Hrest].
      set (p := pad o (ty_align T)).
      rewrite (owned_proper _ _ _ (λ ws, ∃ ws1 ws2, ⌜ws = ws1 ++ ws2⌝ ∗
        ⌜length ws1 = p⌝ ∗ (∃ ws3 ws4, ⌜ws2 = ws3 ++ ws4⌝ ∗
          ty_rep T v q ws3 ∗ fields_rep A (next o T) Ts vs q ws4))%I);
        last first.
      { intros ws. iSplit.
        - iIntros "(%wp & %ws1 & %ws2 & [-> %Hp] & H1 & H2)".
          iExists wp, (ws1 ++ ws2). iSplit; [done|]. iSplit; [done|].
          iExists ws1, ws2. by iFrame.
        - iIntros "(%wp & %w2 & -> & %Hp & %ws1 & %ws2 & -> & H1 & H2)".
          iExists wp, ws1, ws2. by iFrame. }
      rewrite (owned_split (l >> o) q (λ ws, ⌜length ws = p⌝)%I _ _ _ _ _ p);
        [|by iIntros (??)|iIntros (??); by rewrite length_replicate
         |iIntros (??); by rewrite length_replicate].
      rewrite (owned_split (l >> o >> p) q (ty_rep T v q)
        (fields_rep A (next o T) Ts vs q) _ _ _ _ (ty_size T));
        [|apply ty_rep_size|apply ty_fill_size
         |apply (content_ghost_size T (Init v))].
      fold (next o T) (layout Ts). rewrite shift_pad shift_next (IH _ _ Hrest).
      rewrite /access /=. iSplit.
      + iIntros "[$ [$ [$ $]]]". by iPureIntro.
      + iIntros "[[$ $] [[_ $] $]]".
  Qed.

  Lemma fields_uninit_cut_from A o Ts l q :
    fields_placed A o Ts l →
    owned (l >> o) q (λ ws, ⌜length ws = fields_size A o Ts⌝)%I
      (fields_empty A o Ts)
      ((λ h, replicate h blank) <$> fields_heights A o Ts) ⊣⊢
    pads A o Ts l q 1 ∗
    accesses Ts (struct_offsets o (layout Ts)) l (uninits Ts) q.
  Proof.
    revert o. induction Ts as [|T Ts IH]; intros o Hpl; simpl.
    - rewrite fmap_replicate /=. iSplit; [by iIntros "$"|by iIntros "[$ _]"].
    - destruct (fields_placed_cons _ _ _ _ _ Hpl) as [HT Hrest].
      rewrite !fmap_app fmap_replicate /=.
      set (p := pad o (ty_align T)).
      rewrite -Nat.add_assoc.
      rewrite uninit_split; [|by rewrite length_replicate
        |by rewrite length_replicate].
      rewrite uninit_split; [|apply ty_empty_size
        |by rewrite length_fmap ty_heights_size].
      fold (next o T) (layout Ts). rewrite shift_pad shift_next (IH _ Hrest).
      rewrite /access /=. iSplit.
      + iIntros "[$ [$ [$ $]]]". by iPureIntro.
      + iIntros "[[$ $] [[_ $] $]]".
  Qed.

  (** The cut of a full record, and its mend at any part: the access to a
      record is its shell and one access for each field, at the offset of
      the field and at the same part. Left to right it is the cut. Right
      to left it is the mend, which gives back the content of the shell:
      the fields it takes are the fields of that content. The offsets are
      those of the layout of section 5 of [lang.md], and the shell owns
      the padding between them. *)
  Lemma record_cut_mend Ts os l (vs : fields Ts) q :
    os = record_offsets Ts →
    access (record Ts) l (Init vs) q ⊣⊢
    shell Ts l (Init vs) q ∗ accesses Ts os l (inits Ts vs) q.
  Proof.
    intros ->. rewrite record_tops /shell -!assoc. apply pure_sep_iff.
    intros Hp. have Hc := fields_cut_from (record_align Ts) 0 Ts l vs q.
    rewrite shift_lblock_0 in Hc. rewrite Hc; [|by apply record_placed].
    done.
  Qed.

  (** An empty record is cut into its shell and empty fields, and mended
      from them. *)
  Lemma record_uninit_cut_mend Ts os l q :
    os = record_offsets Ts →
    access (record Ts) l Uninit q ⊣⊢
    shell Ts l Uninit q ∗ accesses Ts os l (uninits Ts) q.
  Proof.
    intros ->. rewrite record_uninit_tops /shell -!assoc. apply pure_sep_iff.
    intros Hp. have Hc := fields_uninit_cut_from (record_align Ts) 0 Ts l q.
    rewrite shift_lblock_0 in Hc. rewrite Hc; [|by apply record_placed].
    done.
  Qed.

  (** The mend at part 1: the whole shell, whatever content it had, and
      the fields as they are, full, give the access to the constructor
      applied to them. A field that is erased has an access that names any
      value, so the erased fields are chosen here. *)
  Lemma record_mend_whole Ts os l (c : content (record Ts)) (vs : fields Ts) :
    os = record_offsets Ts →
    shell Ts l c 1 ∗ accesses Ts os l (inits Ts vs) 1 ⊢
    |==> access (record Ts) l (Init vs) 1.
  Proof.
    iIntros (?) "[Hs Hl]". iMod (shell_update _ _ _ (Init vs) with "Hs") as "Hs".
    iModIntro. rewrite (record_cut_mend Ts os); [|done]. iFrame.
  Qed.

  (** The same of fields that are all empty. *)
  Lemma record_uninit_mend_whole Ts os l (c : content (record Ts)) :
    os = record_offsets Ts →
    shell Ts l c 1 ∗ accesses Ts os l (uninits Ts) 1 ⊢
    |==> access (record Ts) l Uninit 1.
  Proof.
    iIntros (?) "[Hs Hl]". iMod (shell_update _ _ _ Uninit with "Hs") as "Hs".
    iModIntro. rewrite (record_uninit_cut_mend Ts os); [|done]. iFrame.
  Qed.

  (** * What the mend below part 1 must check *)

  (** A whole record is cut, a field is written, and the shell still names
      the content of the cut. That is sound at part 1: the mend there does
      not read the content of the shell. *)
  Lemma shell_stale tid E l :
    ↑histN ⊆ E →
    {{{ access (record [u8]) l (Init (0, ())) 1 }}}
      #l <- #1 @ tid; E
    {{{ RET #☠; shell [u8] l (Init (0, ())) 1 ∗ access u8 l (Init 1) 1 }}}.
  Proof.
    iIntros (? Φ) "H Post".
    rewrite (record_cut_mend [u8] [0%nat]); [|done].
    iDestruct "H" as "[Hs [Hx _]]". rewrite /= shift_lblock_0.
    wp_apply (store_one u8 _ _ _ _ 1 #1 with "[$Hx]"); [done..|].
    iIntros "Hx". iApply "Post". iFrame.
  Qed.

  (** So a mend below part 1 that gave back the content of the shell
      without comparing the fields to it would be false: a stale shell and
      its fields are cut by part, one half is mended to the content of the
      shell, and it disagrees with the other half of the field. *)
  Lemma mend_unchecked_false l :
    (∀ q, shell [u8] l (Init (0, ())) q ∗ access u8 l (Init 1) q ⊢
          access (record [u8]) l (Init (0, ())) q) →
    shell [u8] l (Init (0, ())) 1 ∗ access u8 l (Init 1) 1 ⊢ False.
  Proof.
    iIntros (Hmend) "[Hs Hx]".
    iEval (rewrite -(Qp.div_2 1)) in "Hs Hx".
    iDestruct (shell_split with "Hs") as "[Hs _]".
    iDestruct (split_part with "Hx") as "[Hx Hx']".
    iDestruct (Hmend (1 / 2)%Qp with "[$Hs $Hx]") as "H".
    rewrite (record_cut_mend [u8] [0%nat]); [|done].
    iDestruct "H" as "[_ [Hx _]]". rewrite /= shift_lblock_0.
    iDestruct (agree u8 with "Hx Hx'") as %Heq; [simpl; lia|]. by simplify_eq.
  Qed.

  (** * A token inside a content *)

  (** A field of a token with a part comes out of the cut at its part
      scaled by the part of the cell, at any part of the cell, with the
      facts of the address of the field. [Stake] and [Device] are read as
      such a family, as [Access] and [Alloc] are. *)
  Lemma token_out (P : Qp → vProp) `{!∀ q, Timeless (P q)} `{!Joins P} p l q :
    access (token P p) l (Init ()) q ⊣⊢
    ⌜placed_at (token P p) l⌝ ∗ P (q * p)%Qp.
  Proof.
    rewrite /access. apply bi.sep_proper; [done|].
    rewrite /owned /= fills_nil towers_nil. iSplit.
    - iIntros "[(%ws & _ & _ & $) _]".
    - iIntros "H". iSplit; [|done]. iExists []. rewrite cells_nil. by iFrame.
  Qed.

  (** An [Access] inside a content. *)
  Lemma access_token_out T l' (c : content T) p l q :
    access (access_token T l' c p) l (Init ()) q ⊣⊢
    ⌜placed_at (access_token T l' c p) l⌝ ∗ access T l' c (q * p).
  Proof. apply token_out. Qed.

  (** An [Alloc] inside a content. *)
  Lemma alloc_token_out T l' p l q :
    access (alloc_token T l' p) l (Init ()) q ⊣⊢
    ⌜placed_at (alloc_token T l' p) l⌝ ∗ alloc T l' (q * p).
  Proof. apply token_out. Qed.

  (** A token of an [extern] former has one value, [()]: its type is all
      there is of it. So any token of that type is the one a content names
      at its field, and the mend that takes another gives back the content
      of the shell (lang.md 2.10). *)
  Lemma token_one_value (P : Qp → vProp) `{!∀ q, Timeless (P q)} `{!Joins P} p
      (a b : ty_car (token P p)) :
    a = b.
  Proof. cbn in a, b. by destruct a, b. Qed.

  (** A token with no part comes out as itself, and only when the access
      is whole: below 1 there is no such access. *)
  Lemma whole_token_out (P : vProp) `{!Timeless P} l q :
    access (whole_token P) l (Init ()) q ⊣⊢
    ⌜placed_at (whole_token P) l⌝ ∗ ⌜(1 ≤ q)%Qp⌝ ∗ P.
  Proof.
    rewrite /access. apply bi.sep_proper; [done|].
    rewrite /owned /= fills_nil towers_nil. iSplit.
    - iIntros "[(%ws & _ & _ & $) _]".
    - iIntros "H". iSplit; [|done]. iExists []. rewrite cells_nil. by iFrame.
  Qed.

  (** The same of a token with no part. *)
  Lemma whole_token_one_value (P : vProp) `{!Timeless P} (a b : ty_car (whole_token P)) :
    a = b.
  Proof. cbn in a, b. by destruct a, b. Qed.

  (** The tokens a record holds come out at its cut: the access to a field
      that is a token is the token, with the facts of the address of the
      field, which the facts of the record give. A token with a part comes
      out at its part scaled by the part of the record, at any part. *)
  Lemma accesses_token (P : Qp → vProp) `{!∀ q, Timeless (P q)} `{!Joins P}
      p Ts o os l (cs : contents Ts) q :
    accesses (token P p :: Ts) (o :: os) l
      (@Init _ _ (token P p) (), cs) q ⊣⊢
    (⌜placed_at (token P p) (l >> o)⌝ ∗ P (q * p)%Qp) ∗ accesses Ts os l cs q.
  Proof. by rewrite /= token_out. Qed.

  (** A token with no part comes out as itself, and the record is whole. *)
  Lemma accesses_whole_token (P : vProp) `{!Timeless P}
      Ts o os l (cs : contents Ts) q :
    accesses (whole_token P :: Ts) (o :: os) l
      (@Init _ _ (whole_token P) (), cs) q ⊣⊢
    (⌜placed_at (whole_token P) (l >> o)⌝ ∗ ⌜(1 ≤ q)%Qp⌝ ∗ P) ∗
    accesses Ts os l cs q.
  Proof. by rewrite /= whole_token_out. Qed.

  (** An erased field gives nothing at the cut but the facts of its
      address: the shell keeps it. *)
  Lemma accesses_erased (A : Type) (f : A → erasure) `{!Inj (=) (=) f}
      Ts o os l (a : A) (cs : contents Ts) q :
    accesses (erased A f :: Ts) (o :: os) l
      (@Init _ _ (erased A f) a, cs) q ⊣⊢
    ⌜placed_at (erased A f) (l >> o)⌝ ∗ accesses Ts os l cs q.
  Proof.
    rewrite /=. iSplit; [iIntros "[[$ _] $]"|]. iIntros "[% $]".
    rewrite /access /owned /= fills_nil towers_nil. iSplit; [done|].
    iSplit; [|done]. iExists []. by rewrite cells_nil.
  Qed.

  (** A content that holds a token with no part is in no access below
      part 1, at a type that takes a cell or not. *)
  Lemma whole_token_not_below (P : vProp) `{!Timeless P} l q :
    (q < 1)%Qp → access (whole_token P) l (Init ()) q ⊢ False.
  Proof.
    rewrite whole_token_out. iIntros (Hq) "[_ [%Hle _]]".
    by apply Qp.lt_nge in Hq.
  Qed.

  (** A content that holds an [Access] or an [Alloc] is cut by part. *)
  Global Instance access_token_splits T l (c : content T) p :
    Splits T → Splits (access_token T l c p).
  Proof. intros. apply token_splits, _. Qed.

  Global Instance alloc_token_splits T l p : Splits (alloc_token T l p).
  Proof. apply token_splits, _. Qed.

  (** * What a cell does not keep *)

  (** An erased field is in the content and in no cell. Its own access
      names any value for it, at any part: what keeps the value is the
      shell of the record the field is in. *)
  Lemma erased_any (A : Type) (f : A → erasure) `{!Inj (=) (=) f} l
      (a a' : A) q :
    access (erased A f) l (Init a) q ⊣⊢ access (erased A f) l (Init a') q.
  Proof. done. Qed.
End builtin.

Global Typeclasses Opaque shell.
