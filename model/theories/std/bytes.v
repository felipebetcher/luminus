(** The externs of [std/bytes.lus]: a byte and its number, an address at
    another type, [Unaligned], the facts of a value in hand, and the moves
    between the access to a cell and the access to its bytes, with the
    readings of [Valid], [from_bytes] and [Kept]. [held] of the prelude is
    here too. The bytes of an integer, [low_byte] and [from_numbers], are in
    [widths.v], with the integers.

    A value held by the program is its words with [ty_rep v 1], as in
    [instructions.v], and is filled. A [Byte] in a register is its byte: a number, or a
    piece of an address. A function of the library that gives the bits it
    is given is no step of the machine: its lemma says that the words of
    the value it takes are the words of the value it gives.

    [copy_bytes] and [freeze_bytes] run: [copy_bytes] is [copy] of
    [machine.v], a load and a store for each byte, and [freeze_bytes] is
    [freeze_cells] below, a load, a [FreezeOp] and a store for each byte. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Import wide instructions builtin.
From iris.prelude Require Import options.

(** [value(b)]: the number of a byte. A piece is that byte of the number of
    its address. *)
Definition value_of (b : byte) : Z :=
  match b with Num n => n | Piece l k => byte_of (addr l) k end.

(** [bytes_of(at)] and [value_at(raw)]: the same address, at another type.
    The library defines each as [retype] of its address, which is the same
    location ([std/memory.v]). *)
Definition bytes_of (l : loc) : loc := l.
Definition value_at (l : loc) : loc := l.

(** [address_as(of)]: the same location. A location has no type, and its
    pieces name no type either. *)
Definition address_as (l : loc) : loc := l.

(** [pack(item)] and [unpack(item)]: the same value, at another type. *)
Definition pack {A} (v : A) : A := v.
Definition unpack {A} (v : A) : A := v.

(** [freeze_bytes]: from [l], for each of [n] cells, a load, a [FreezeOp]
    and a store, lowest first. *)
Definition freeze_cells : val :=
  rec: "freeze" ["l"; "n"] :=
    if: "n" ≤ #0 then #☠
    else "l" <- UnOp FreezeOp (!"l");;
         "freeze" ["l" +ₗ #1; "n" - #1].

Section bytes.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (T : type Σ) (l : loc) (q : Qp) (ws : list val).

  (** [number(n)]: the byte of a [u8] is that [u8]. It is no step. *)
  Lemma number n q ws :
    ty_rep u8 n q ws ⊢ ty_rep byte_ty (Num n) q ws.
  Proof.
    iIntros "[%Hn ->]". iPureIntro. rewrite /in_width /= in Hn.
    split; [done|]. rewrite /num_bytes /= /byte_of Z.pow_0_r Z.div_1_r.
    by rewrite Z.mod_small.
  Qed.

  (** [value(b)]: [NumOp] of the byte, the one instruction that reads a
      piece as a number. *)
  Lemma value tid E b q w :
    ↑histN ⊆ E →
    {{{ ty_rep byte_ty b q [w] }}}
      UnOp NumOp w @ tid; E
    {{{ RET #(value_of b); ⌜(0 ≤ value_of b < 256)%Z⌝ }}}.
  Proof.
    iIntros (? Φ) "[%Hb %Hw] Post". simplify_eq/=.
    destruct b as [n|l k]; simpl in *.
    - wp_pure (UnOp _ _). by iApply "Post".
    - wp_pure (UnOp _ _). iApply "Post". iPureIntro. apply byte_of_range.
  Qed.

  (** [value_number]. *)
  Lemma value_number n : value_of (Num n) = n.
  Proof. done. Qed.

  (** [value_piece]: piece [k] of an address is byte [k] of its number,
      the lowest first ([lang.md] 3.5). *)
  Lemma value_piece l (k : nat) :
    (k < 8)%nat → value_of (Piece l k) = (addr l `div` 2 ^ (8 * k)) `mod` 256.
  Proof.
    intros _. rewrite /value_of /byte_of. do 2 f_equal.
    rewrite Z.pow_mul_r; [done|lia|lia].
  Qed.

  (** [address_as_number] and [address_as_pieces]: the address at another
      type has the number and the pieces of the address. *)
  Lemma address_as_number l : addr (address_as l) = addr l.
  Proof. done. Qed.
  Lemma address_as_pieces l : pieces (address_as l) = pieces l.
  Proof. done. Qed.

  (** * A value in hand *)

  (** A value the program holds is its words with [ty_rep v 1], and is
      filled ([lang.md] 2.10). [ty_rep] makes it well formed, so the view of
      the value through the layout of its type is what the model has of
      it. *)

  (** [held] of the prelude: a value in hand is [Filled]. *)
  Lemma held T v ws :
    ty_filled T v → ty_rep T v 1 ws ⊢ ⌜layout.Filled (ty_layout T) (ty_view T) v⌝.
  Proof.
    iIntros (Fv) "Hv". iDestruct (ty_rep_wf with "Hv") as %Wv. iPureIntro.
    by apply ty_view_filled.
  Qed.

  (** [held_bounded]: every address of a value in hand is bounded. That it
      is filled is not used. *)
  Lemma held_bounded T v ws :
    ty_filled T v → ty_rep T v 1 ws ⊢ ⌜layout.Bounded (ty_layout T) (ty_view T) v⌝.
  Proof.
    iIntros (_) "Hv". iDestruct (ty_rep_wf with "Hv") as %Wv. iPureIntro.
    by apply ty_view_bounded.
  Qed.

  (** [layout_apart]: the layout of a whole type lays the parts of a value
      in hand apart. That it is filled is not used. *)
  Lemma layout_apart T v ws :
    ty_filled T v → layout.whole (ty_layout T) = true →
    ty_rep T v 1 ws ⊢ ⌜layout.laid_apart (ty_layout T) (ty_view T v) = true⌝.
  Proof.
    iIntros (_ Hw) "Hv". iDestruct (ty_rep_wf with "Hv") as %Wv. iPureIntro.
    by apply ty_view_apart.
  Qed.

  Local Typeclasses Transparent access owned.

  (** * The access to a cell and to its bytes *)

  (** A content of [Byte] as the model has a byte of a value: [.Uninit]
      where the value defines no byte. [to_bytes(item)] is
      [byte_contents (ty_bytes T item)]. *)
  Definition byte_content (ob : option byte) : content byte_ty :=
    match ob with Some b => Init (T:=byte_ty) b | None => Uninit end.
  Definition byte_contents (obs : list (option byte)) : list (content byte_ty) :=
    byte_content <$> obs.
  Local Arguments byte_contents : simpl never.

  (** The words of a run of bytes: each full byte is in its cell, and an
      empty one is any word. *)
  Definition contents_held (bs : list (content byte_ty)) ws : Prop :=
    Forall2 (λ (c : content byte_ty) (w : val),
      ∀ b : byte, c = Init (T:=byte_ty) b → w = LitV (byte_lit b)) bs ws.

  Lemma byte_contents_rep obs q ws :
    bytes_held obs ws → ⊢ array_rep byte_ty (byte_contents obs) q ws.
  Proof.
    induction 1 as [|ob w obs ws Hw _ IH]; [by iPureIntro|].
    iExists [w], ws. iSplit; [done|]. iSplitR; [|iApply IH].
    destruct ob as [b|]; simpl; [|by iPureIntro].
    destruct (Hw b eq_refl) as [-> Hb]. by iPureIntro.
  Qed.

  Lemma array_rep_held bs q ws :
    array_rep byte_ty bs q ws ⊢ ⌜contents_held bs ws⌝.
  Proof.
    revert ws. induction bs as [|c bs IH]; intros ws; simpl.
    { iIntros (->). iPureIntro. constructor. }
    iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
    iDestruct (IH with "H2") as %H2.
    destruct c as [|b]; simpl.
    - iDestruct "H1" as %Hl. destruct ws1 as [|w [|??]]; simplify_eq/=.
      iPureIntro. constructor; [|done]. by intros ? ?.
    - iDestruct "H1" as %[_ ->]. iPureIntro. constructor; [|done].
      by intros ? [= <-].
  Qed.

  Lemma array_fill_bytes obs :
    array_fill byte_ty (byte_contents obs) = byte_mark <$> obs.
  Proof. induction obs as [|[b|] obs IH]; [done| |]; by rewrite /= IH. Qed.

  Lemma array_ghost_bytes obs :
    array_ghost byte_ty (byte_contents obs) = replicate (length obs) [].
  Proof. induction obs as [|[b|] obs IH]; [done| |]; by rewrite /= IH. Qed.

  Lemma array_fill_length bs :
    length (array_fill byte_ty bs) = length bs.
  Proof. induction bs as [|[|b] bs IH]; [done| |]; by rewrite /= IH. Qed.

  Lemma array_ghost_bare bs :
    array_ghost byte_ty bs = replicate (length bs) [].
  Proof. induction bs as [|[|b] bs IH]; [done| |]; by rewrite /= IH. Qed.

  (** Cells with no level hold no erased part. *)
  Lemma towers_bare l q (n : nat) : ⊢ towers l q (replicate n []).
  Proof.
    revert l. induction n as [|n IH]; intros l; [rewrite towers_nil; by iPureIntro|].
    rewrite /= towers_cons tower_nil. iSplitR; [done|iApply IH].
  Qed.

  (** The bytes of a cell are at its address, and have its facts: a byte
      has the alignment 1. *)
  Lemma placed_at_bytes T l :
    placed_at T l → placed_at (array byte_ty (ty_size T)) l.
  Proof.
    rewrite /placed_at /aligned /fits_at /=. rewrite Nat.mul_1_r.
    intros [_ ?]. by rewrite Z.mod_1_r.
  Qed.

  (** And the other way, where the alignment of [T] divides the number. *)
  Lemma placed_at_value T l :
    aligned T l → placed_at (array byte_ty (ty_size T)) l → placed_at T l.
  Proof.
    rewrite /placed_at /fits_at /=. rewrite Nat.mul_1_r. by intros ? [_ ?].
  Qed.

  (** A type that keeps no level: the erased part of a value is bare. *)
  Lemma ghost_bare T v q ws :
    ty_heights T = replicate (ty_size T) 0%nat →
    ty_rep T v q ws ⊢ ⌜ty_ghost T v = replicate (ty_size T) []⌝.
  Proof.
    iIntros (Hh) "H". iDestruct (ty_ghost_heights with "H") as %Hg.
    iPureIntro. rewrite Hh in Hg. clear Hh. revert Hg.
    generalize (ty_ghost T v) (ty_size T). intros gs n.
    revert n. induction gs as [|g gs IH]; intros [|n] Hg; simplify_eq/=; [done|].
    destruct g; simplify_eq/=. f_equal. by apply IH.
  Qed.

  (** [as_full_bytes]: the access to a cell that holds a filled value is
      the access to its bytes, at the same part. A byte of padding is
      empty in both. The erased part of the value is dropped: the bytes
      have none. *)
  Lemma as_full_bytes T l v q :
    ty_filled T v →
    access T l (Init v) q ⊢
    access (array byte_ty (ty_size T)) (bytes_of l)
      (Init (byte_contents (ty_bytes T v))) q.
  Proof.
    iIntros (Hv) "[%Hp [(%ws & Hl & Hc) [Hf _]]]". rewrite /access /owned /=.
    iSplit; [iPureIntro; by apply placed_at_bytes|].
    iDestruct (ty_bytes_size with "Hc") as %Hlen.
    iDestruct (ty_filled_rep with "Hc") as %Hheld.
    rewrite /bytes_of array_fill_bytes array_ghost_bytes -(ty_filled_fill T v Hv).
    iDestruct (cells_bytes with "Hl") as %Hb.
    iFrame "Hf". iSplitL "Hl".
    - iExists ws. iFrame "Hl". iSplit.
      + iPureIntro. rewrite /byte_contents length_fmap Hlen. simpl. lia.
      + iSplit; [|by iPureIntro]. iApply byte_contents_rep. by apply Hheld.
    - iApply towers_bare.
  Qed.

  (** [Valid(T, bytes)]: [Valid] of [layout.v] at the layout and the view
      of [T], whose value is a value of [T]: well formed. A value the
      library names is a value of its type, and bytes do not say it: an
      integer of the model is a [Z] with a range, and [Reads] holds of the
      bytes of [256] at [u8] as of those of [0]. *)
  Record valid_bytes T (bs : list (option byte)) : Type := ValidBytes {
    valid_layout : layout.Valid (ty_layout T) (ty_view T) bs;
    valid_wf : ty_wf T (layout.valid_value valid_layout);
  }.

  (** [from_bytes(valid)]: the value of the proof. *)
  Definition from_bytes {T bs} (valid : valid_bytes T bs) : ty_car T :=
    layout.valid_value (valid_layout _ _ valid).

  (** [Kept(T, bytes, part)], the type of the library ([lang.md] 3.5): [T]
      keeps every part of a value, and the access is whole ([.Alone]), or
      the bytes are [to_bytes] of a filled value ([.Exact]). That value is a
      value of [T], well formed, as in [Valid]. *)
  Inductive kept_bytes T (bs : list (option byte)) (q : Qp) : Prop :=
    | Alone :
        layout.whole (ty_layout T) = true → q = 1%Qp → kept_bytes T bs q
    | Exact (v : ty_car T) :
        ty_wf T v → layout.whole (ty_layout T) = true →
        layout.Filled (ty_layout T) (ty_view T) v →
        layout.to_bytes (ty_layout T) (ty_view T) v = bs → kept_bytes T bs q.

  (** The words of a run of bytes hold its bytes. *)
  Lemma byte_contents_held obs q ws :
    array_rep byte_ty (byte_contents obs) q ws ⊢ ⌜bytes_held obs ws⌝.
  Proof.
    rewrite /byte_contents. revert ws. induction obs as [|ob obs IH]; intros ws; simpl.
    { iIntros (->). iPureIntro. constructor. }
    iIntros "(%ws1 & %ws2 & -> & H1 & H2)". iDestruct (IH with "H2") as %H2.
    destruct ob as [b|]; simpl.
    - iDestruct "H1" as %[Hb ->]. iPureIntro. constructor; [|done].
      by intros ? [= <-].
    - iDestruct "H1" as %Hl. destruct ws1 as [|w [|??]]; simplify_eq/=.
      iPureIntro. constructor; [|done]. by intros ? [=].
  Qed.

  (** [from_to_bytes]: the bytes of a filled value give that value. The
      value is well formed, as every value of its type is. [Valid] gives
      [whole], so [T] keeps no erased level and is fixed where it takes no
      cell, and each byte that [from_bytes] defines is a byte of [item]:
      the two are one value ([ty_bytes_known]). *)
  Lemma from_to_bytes T (item : ty_car T)
      (valid : valid_bytes T (layout.to_bytes (ty_layout T) (ty_view T) item)) :
    ty_wf T item → ty_filled T item → from_bytes valid = item.
  Proof.
    intros Wi Fi. destruct valid as [valid Wv]. rewrite /from_bytes /=.
    destruct (valid_reads T _ valid Wv) as (Fv & Hb & Hh & Hfx & _).
    set (v := layout.valid_value valid) in *. clearbody v.
    rewrite ty_to_bytes // in Hb. by apply (ty_bytes_known T).
  Qed.

  (** [as_value]: the access to bytes that are a value of [T] is the access
      to a cell of [T] that holds that value, at the same part. At part 1
      the marks of the cells change: an update. Below it [kept] is
      [.Exact]: the bytes are those of a filled value, which [from_to_bytes]
      makes the value of [valid], so they are already its marks. [aligned] gives the
      alignment of [T] to the address of the cell. [Valid] gives [whole],
      so [T] keeps no erased level and the words of the bytes are the
      words of the value ([valid_reads]). *)
  Lemma as_value T l bs q (valid : valid_bytes T bs) :
    kept_bytes T bs q → aligned T l →
    access (array byte_ty (ty_size T)) l (Init (byte_contents bs)) q ⊢
    |==> access T (value_at l) (Init (from_bytes valid)) q.
  Proof.
    intros Hkept Hal.
    have Hk : q = 1%Qp ∨ ty_bytes T (from_bytes valid) = bs.
    { destruct Hkept as [_ ?|v' Wv' _ Fv' Hbs]; [by left|right].
      subst bs. rewrite (from_to_bytes T v' valid Wv' (ty_filled_view T v' Wv' Fv')).
      by rewrite ty_to_bytes. }
    clear Hkept. rewrite /from_bytes in Hk |- *.
    destruct valid as [valid Wv]; simpl in *.
    destruct (valid_reads T bs valid Wv) as (Fv & Hb & Hh & _ & Hrep).
    set (v := layout.valid_value valid) in *.
    iIntros "[%Hp [(%ws & Hl & %Hn & Hc & %Hbyte) [Hf _]]]".
    iDestruct (byte_contents_held with "Hc") as %Hheld.
    iPoseProof (Hrep q ws (bytes_held_below _ _ _ Hb Hheld) Hbyte) as "Hv".
    iDestruct (ghost_bare with "Hv") as %Hg; [done|].
    iDestruct (ty_fill_size with "Hv") as %Hfl.
    rewrite /access /owned /value_at /=.
    iSplitR; [iModIntro; iPureIntro; by apply placed_at_value|].
    iSplitL "Hl Hv"; [by iFrame|].
    rewrite Hg. iSplitL; [|iApply towers_bare].
    destruct Hk as [->|Hk].
    - iApply (fills_update with "Hf"). by rewrite array_fill_length Hn Hfl.
    - rewrite -Hk array_fill_bytes -(ty_filled_fill T v Fv). done.
  Qed.

  (** [content_bytes(content)]: the bytes of a content, [.Uninit] where it
      defines none. *)
  Definition content_byte_contents T (c : content T) : list (content byte_ty) :=
    byte_contents (content_bytes T c).

  (** [as_bytes]: the whole access to a cell is the whole access to its
      bytes, whatever it holds. The words of any value hold the bytes it
      defines ([ty_rep_bytes]). The marks are set to those of the bytes,
      and the erased levels and the tokens of the content are dropped: the
      bytes hold none. *)
  Lemma as_bytes T l (c : content T) :
    access T l c 1 ⊢
    |==> access (array byte_ty (ty_size T)) (bytes_of l)
      (Init (content_byte_contents T c)) 1.
  Proof.
    iIntros "[%Hp [(%ws & Hl & Hc) [Hf _]]]".
    iDestruct (content_bytes_size with "Hc") as %Hlen.
    iDestruct (content_fill_size with "Hc") as %Hfl.
    iAssert ⌜bytes_held (content_bytes T c) ws⌝%I as %Hheld.
    { destruct c as [|v]; simpl.
      - iDestruct "Hc" as %Hw. iPureIntro. by apply bytes_held_none.
      - iApply (ty_rep_bytes with "Hc"). }
    iMod (fills_update _ _ (byte_mark <$> content_bytes T c) with "Hf") as "Hf".
    { by rewrite length_fmap Hlen Hfl. }
    iDestruct (cells_bytes with "Hl") as %Hb.
    iModIntro. rewrite /access /owned /bytes_of /content_byte_contents /=.
    iSplit; [iPureIntro; by apply placed_at_bytes|].
    rewrite array_fill_bytes array_ghost_bytes. iFrame "Hf". iSplitL "Hl".
    - iExists ws. iFrame "Hl". iSplit.
      + iPureIntro. rewrite /byte_contents length_fmap Hlen. lia.
      + iSplit; [by iApply byte_contents_rep|by iPureIntro].
    - iApply towers_bare.
  Qed.

  (** [as_uninit]: bytes that nothing defined are an empty cell of [T]. The
      marks are set to those of an empty cell. [whole] says that [T] keeps
      no erased level, so an empty cell of it has none, and the bytes give
      it ([lang.md] 3.5). [aligned] gives the alignment of [T] to the
      address of the cell. *)
  Lemma as_uninit T l :
    layout.whole (ty_layout T) = true → aligned T l →
    access (array byte_ty (ty_size T)) l
      (Init (replicate (ty_size T) Uninit)) 1 ⊢
    |==> access T (value_at l) Uninit 1.
  Proof.
    iIntros (Hw Hal) "[%Hp [(%ws & Hl & _ & Hc & _) [Hf _]]]".
    have Hh := ty_whole_heights T Hw.
    iDestruct (array_rep_size with "Hc") as %Hlen.
    iMod (fills_update _ _ (ty_empty T) with "Hf") as "Hf".
    { by rewrite array_fill_length length_replicate ty_empty_size. }
    iModIntro. rewrite /access /owned /value_at /=.
    iSplit; [iPureIntro; by apply placed_at_value|]. iFrame "Hf". iSplitL "Hl".
    - iExists ws. iFrame "Hl". iPureIntro.
      rewrite Hlen length_replicate /=. lia.
    - rewrite Hh fmap_replicate /=. iApply towers_bare.
  Qed.

  (** The values of byte cells are pure: the part does not change them. *)
  Lemma array_rep_byte_dup cs q q' ws :
    array_rep byte_ty cs q ws ⊢
    array_rep byte_ty cs q ws ∗ array_rep byte_ty cs q' ws.
  Proof.
    revert ws. induction cs as [|c cs IH]; intros ws; simpl.
    { iIntros "%H". by iSplit. }
    iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
    iDestruct (IH with "H2") as "[H2 H2']".
    iAssert (content_rep byte_ty c q ws1 ∗ content_rep byte_ty c q' ws1)%I
      with "[H1]" as "[H1 H1']".
    { destruct c; simpl; iDestruct "H1" as %H; by iSplit. }
    iSplitL "H1 H2"; iExists ws1, ws2; by iFrame.
  Qed.

  (** [copy_bytes]: [copy], a load and a store for each byte, whatever the
      cells hold, poison and pieces too. The target takes the words of the
      source, and its marks become the source's: the whole target is
      asked. Two runs of bytes have no erased level. *)
  Lemma copy_bytes tid E (n : nat) (count : Z) (cells old : list (content byte_ty))
      q source target :
    ↑histN ⊆ E → in_width false 8 count → Z.to_nat count = n →
    {{{ access (array byte_ty n) source (Init cells) q ∗
        access (array byte_ty n) target (Init old) 1 }}}
      copy [ #target; #source; #count ] @ tid; E
    {{{ RET #☠; access (array byte_ty n) source (Init cells) q ∗
        access (array byte_ty n) target (Init cells) 1 }}}.
  Proof.
    iIntros (? Hw Hn Φ) "[[%Hps [(%ws & Hs & %Hl & Hc & %Hb) [Hfs Hgs]]]
      [%Hpt [(%ws' & Ht & %Hl' & Hc' & _) [Hft Hgt]]]] Post".
    iDestruct (array_rep_size with "Hc") as %Hlen.
    iDestruct (array_rep_size with "Hc'") as %Hlen'.
    iDestruct (array_rep_byte_dup _ _ 1 with "Hc") as "[Hc Hc1]".
    iMod (fills_update _ _ (array_fill byte_ty cells) with "Hft") as "Hft".
    { by rewrite !array_fill_length Hl Hl'. }
    simpl in Hlen, Hlen'. rewrite /in_width in Hw.
    have -> : count = Z.of_nat (length ws) by lia.
    iApply (copy_spec with "[$Hs $Ht]"); [done|lia|].
    iIntros "!> [Hs Ht]". iApply "Post".
    iEval (rewrite /= array_ghost_bare Hl') in "Hgt".
    rewrite /access /owned /= array_ghost_bare Hl. iFrame.
    iPureIntro. split_and!; done.
  Qed.

  (** The loop of [freeze_bytes] over cells, each of which holds a byte.
      Each cell ends with a number below 256, the number of its byte where
      the byte has one ([freeze_spec]). *)
  Lemma freeze_cells_spec tid E l ws :
    ↑histN ⊆ E →
    {{{ cells l 1 ws }}}
      freeze_cells [ #l; #(length ws) ] @ tid; E
    {{{ (zs : list Z), RET #☠;
        ⌜Forall2 (λ w z, (0 ≤ z < 256)%Z ∧
           ∀ b m, w = LitV b → byte_num b = Some m → z = m) ws zs⌝ ∗
        cells l 1 ((λ z : Z, #z) <$> zs) }}}.
  Proof.
    intros ?. revert l. induction ws as [|w ws IH]; intros l Φ; simpl.
    { iIntros "_ Post". wp_rec. wp_op. rewrite bool_decide_true; [|done].
      wp_if. iApply ("Post" $! []). rewrite /= cells_nil. by iSplit. }
    iIntros "H Post". rewrite cells_cons. iDestruct "H" as "[Hc Hs]".
    iDestruct (cell_byte with "Hc") as %Hb.
    destruct w as [b|]; [|by simpl in Hb].
    wp_rec. wp_op. rewrite bool_decide_false; [|lia]. wp_if.
    wp_bind (!_)%E. iApply (load_spec with "Hc"); [done|]. iIntros "!> Hc".
    wp_bind (UnOp _ _). iApply (freeze_spec with "[//]"); [done|].
    iIntros "!>" (z) "%Hz".
    wp_bind (_ <- _)%E.
    iApply (store_spec _ _ _ _ #z with "Hc"); [done|by destruct Hz|].
    iIntros "!> Hc". wp_seq. do 2 wp_op.
    replace (S (length ws) - 1)%Z with (Z.of_nat (length ws)) by lia.
    iApply (IH with "Hs"). iIntros "!>" (zs) "[%Hzs Hs]".
    iApply ("Post" $! (z :: zs)). rewrite /= cells_cons. iFrame "Hc Hs".
    iPureIntro. constructor; [|done]. destruct Hz as [Hz1 Hz2].
    split; [done|]. intros b' m [= <-]. apply Hz2.
  Qed.

  (** [contents(numbers(values))]: a full byte for each number. *)
  Definition number_contents (values : list Z) : list (content byte_ty) :=
    byte_contents (Some <$> (Num <$> values)).

  (** [freeze_bytes]. It gives [values], [long], [stays] and the access to
      [contents(numbers(values))]. The marks become full. Each cell holds
      a byte, an empty one too, so [FreezeOp] has a step on each. [values]
      is no word of the program: it is in the logic only. *)
  Lemma freeze_bytes tid E (n : nat) (count : Z) (cells : list (content byte_ty))
      l :
    ↑histN ⊆ E → in_width false 8 count → Z.to_nat count = n →
    {{{ access (array byte_ty n) l (Init cells) 1 }}}
      freeze_cells [ #l; #count ] @ tid; E
    {{{ (values : list Z), RET #☠;
        ⌜Forall (λ z, 0 ≤ z < 256)%Z values⌝ ∗
        ⌜length values = n⌝ ∗
        ⌜∀ (i : nat) (k : Z), (0 ≤ k < 256)%Z →
           cells !! i = Some (Init (T:=byte_ty) (Num k)) →
           number_contents values !! i = Some (Init (T:=byte_ty) (Num k))⌝ ∗
        ⌜∀ (i : nat) l' k, cells !! i = Some (Init (T:=byte_ty) (Piece l' k)) →
           number_contents values !! i =
             Some (Init (T:=byte_ty) (Num (value_of (Piece l' k))))⌝ ∗
        access (array byte_ty n) l (Init (number_contents values)) 1 }}}.
  Proof.
    iIntros (? Hw Hn Φ) "[%Hp [(%ws & Hl & %Hl & Hc & _) [Hf _]]] Post".
    iDestruct (array_rep_size with "Hc") as %Hlen.
    iDestruct (array_rep_held with "Hc") as %Hheld.
    iDestruct (array_rep_wf with "Hc") as %Hwf.
    simpl in Hlen. rewrite /in_width in Hw.
    have -> : count = Z.of_nat (length ws) by lia.
    iApply wp_fupd.
    iApply (freeze_cells_spec with "Hl"); [done..|]. iIntros "!>" (zs) "[%Hzs Hl]".
    have Hzl := Forall2_length _ _ _ Hzs.
    iMod (fills_update _ _ (replicate n 0%nat) with "Hf") as "Hf".
    { by rewrite array_fill_length length_replicate. }
    have Hok : Forall (λ z, 0 ≤ z < 256)%Z zs.
    { apply Forall_forall. intros z Hz.
      apply list_elem_of_lookup_1 in Hz as [i Hi].
      by destruct (Forall2_lookup_r _ _ _ _ _ Hzs Hi) as (w & _ & ? & _). }
    iModIntro. iApply ("Post" $! zs). iSplit; [done|]. iSplit; [iPureIntro; lia|].
    iSplit; [|iSplit].
    - iPureIntro. intros i k Hk Hi.
      destruct (Forall2_lookup_l _ _ _ _ _ Hheld Hi) as (w & Hw' & Hwk).
      specialize (Hwk _ eq_refl).
      destruct (Forall2_lookup_l _ _ _ _ _ Hzs Hw') as (z & Hz & _ & Hzk).
      rewrite (Hzk (LitInt k) k Hwk (byte_num_int k Hk)) in Hz.
      by rewrite /number_contents /byte_contents !list_lookup_fmap Hz.
    - iPureIntro. intros i l' k Hi.
      have Hk : (k < 8)%nat by apply (Forall_lookup_1 _ _ _ _ Hwf Hi).
      destruct (Forall2_lookup_l _ _ _ _ _ Hheld Hi) as (w & Hw' & Hwk).
      specialize (Hwk _ eq_refl).
      destruct (Forall2_lookup_l _ _ _ _ _ Hzs Hw') as (z & Hz & _ & Hzk).
      rewrite (Hzk (LitPiece l' k) _ Hwk (byte_num_piece l' k Hk)) in Hz.
      by rewrite /number_contents /byte_contents !list_lookup_fmap Hz.
    - rewrite /access /owned /number_contents /=.
      rewrite array_fill_bytes array_ghost_bytes byte_mark_some !length_fmap.
      have -> : length zs = n by lia.
      iSplit; [done|]. iFrame "Hf". iSplitL "Hl"; [|iApply towers_bare].
      iExists _. iFrame "Hl". iSplit; [done|]. iSplit.
      + have -> : (λ z : Z, #z) <$> zs = (λ b, LitV (byte_lit b)) <$> (Num <$> zs)
          by rewrite -list_fmap_compose.
        iApply byte_contents_rep. apply bytes_held_some.
        apply Forall_fmap. eapply Forall_impl; [exact Hok|]. done.
      + iPureIntro. apply Forall_fmap. eapply Forall_impl; [exact Hok|].
        intros z Hz. exact Hz.
  Qed.

  (** [pack] and [unpack]: the words of a value of [T] are the words of
      that value at [Unaligned(T)], and back. *)
  Lemma pack_spec T v q ws : ty_rep T v q ws ⊢ ty_rep (unaligned T) (pack v) q ws.
  Proof. done. Qed.
  Lemma unpack_spec T (v : ty_car (unaligned T)) q ws :
    ty_rep (unaligned T) v q ws ⊢ ty_rep T (unpack v) q ws.
  Proof. done. Qed.

  (** [unpack_pack] and [pack_unpack]. *)
  Lemma unpack_pack T (v : ty_car T) : unpack (pack v) = v.
  Proof. done. Qed.
  Lemma pack_unpack T (v : ty_car (unaligned T)) : pack (unpack v) = v.
  Proof. done. Qed.
End bytes.
