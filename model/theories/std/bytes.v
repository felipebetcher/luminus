(** The externs of [std/bytes.lus]: a byte and its number, the length of
    the bytes of a value, the address of the bytes of a cell, [Unaligned],
    and the moves between the access to a cell and the access to its bytes,
    with the readings of [Valid], [from_bytes] and [Kept].

    A value held by the program is its words with [ty_rep v 1], as in
    [instructions.v]. A [Byte] in a register is its byte: a number, or a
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

(** [bytes_of(at)] and [value_at(raw)]: the same address, at another type. *)
Definition bytes_of (l : loc) : loc := l.
Definition value_at (l : loc) : loc := l.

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

(** A word that is a byte of memory: poison, a number below 256, or a
    piece of an address. *)
Definition byte_word (w : val) : Prop := ∃ b, w = LitV b ∧ is_byte b.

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

  (** [bytes_len]: the bytes of a value are as many as the size of its
      type. The value is any value of the type, an erased one too: a value
      of a type is well formed. *)
  Lemma bytes_len T (v : ty_car T) : ty_wf T v → length (ty_bytes T v) = ty_size T.
  Proof. apply ty_wf_bytes. Qed.

  (** [bytes_of]: a [Ref(T)] is a [Ref(Array(Byte, size(T)))] of the same
      number, and the bound of [T] is the bound of its bytes. *)
  Lemma bytes_of_spec T l q ws :
    ty_rep (ref T) l q ws ⊢
    ty_rep (ref (array byte_ty (ty_size T))) (bytes_of l) q ws.
  Proof. by rewrite /= Nat.mul_1_r. Qed.

  (** [value_at]: the other way. *)
  Lemma value_at_spec T l q ws :
    ty_rep (ref (array byte_ty (ty_size T))) l q ws ⊢
    ty_rep (ref T) (value_at l) q ws.
  Proof. by rewrite /= Nat.mul_1_r. Qed.

  (** [value_at_bytes_of], [bytes_of_value_at] and [bytes_of_address]. *)
  Lemma value_at_bytes_of l : value_at (bytes_of l) = l.
  Proof. done. Qed.
  Lemma bytes_of_value_at l : bytes_of (value_at l) = l.
  Proof. done. Qed.
  Lemma bytes_of_address l : addr (bytes_of l) = addr l.
  Proof. done. Qed.

  (** [unaligned_size] and [unaligned_align]. *)
  Lemma unaligned_size T : ty_size (unaligned T) = ty_size T.
  Proof. done. Qed.
  Lemma unaligned_align T : ty_align (unaligned T) = 1%nat.
  Proof. done. Qed.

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
    iFrame "Hf". iSplitL "Hl".
    - iExists ws. iFrame "Hl". iSplit.
      + iPureIntro. rewrite /byte_contents length_fmap Hlen. simpl. lia.
      + iApply byte_contents_rep. by apply Hheld.
    - iApply towers_bare.
  Qed.

  (** [Valid(T, bytes)]: a value of [T] that the bytes are. It is well
      formed and filled, each byte it defines is in [bytes], a byte it
      leaves free is any content, and any words that hold [bytes] are its
      words. [T] keeps no level, and is fixed where it takes no cell: no
      bytes give an erased field. So the bytes pin the value
      ([ty_bytes_known]). *)
  Definition valid_of T (bs : list (content byte_ty)) (v : ty_car T) : Prop :=
    ty_wf T v ∧ ty_filled T v ∧
    Forall2 (λ (ob : option byte) (c : content byte_ty),
      ∀ b : byte, ob = Some b → c = Init (T:=byte_ty) b) (ty_bytes T v) bs ∧
    (∀ q ws, contents_held bs ws → ⊢ ty_rep T v q ws) ∧
    ty_heights T = replicate (ty_size T) 0%nat ∧
    (ty_size T = O → ty_fixed T = true).

  Definition valid_bytes T (bs : list (content byte_ty)) : Type :=
    { v : ty_car T | valid_of T bs v }.

  (** [from_bytes(valid)]: that value. *)
  Definition from_bytes {T bs} (valid : valid_bytes T bs) : ty_car T :=
    proj1_sig valid.

  (** [Kept(T, bytes, part)]: the part is whole, or the bytes are the bytes
      of the value they make, [.Uninit] where it leaves a byte free. *)
  Definition kept_bytes T (bs : list (content byte_ty)) (q : Qp) : Prop :=
    q = 1%Qp ∨
    ∀ valid : valid_bytes T bs, byte_contents (ty_bytes T (from_bytes valid)) = bs.

  (** [as_value]: the access to bytes that are a value of [T] is the access
      to a cell of [T] that holds that value, at the same part. At part 1
      the marks of the cells change: an update. Below it [kept] says that
      they are already the marks of the value. [aligned] gives the
      alignment of [T] to the address of the cell. *)
  Lemma as_value T l bs q (valid : valid_bytes T bs) :
    kept_bytes T bs q → aligned T l →
    access (array byte_ty (ty_size T)) l (Init bs) q ⊢
    |==> access T (value_at l) (Init (from_bytes valid)) q.
  Proof.
    destruct valid as [v Hval] eqn:Hvalid.
    destruct Hval as (Hw & Hv & Hfit & Hrep & Hh & Hfx).
    iIntros (Hkept Hal) "[%Hp [(%ws & Hl & [%Hn Hc]) [Hf _]]]".
    iDestruct (array_rep_held with "Hc") as %Hheld.
    iPoseProof (Hrep q ws Hheld) as "Hv".
    iDestruct (ghost_bare with "Hv") as %Hg; [done|].
    iDestruct (ty_fill_size with "Hv") as %Hfl.
    rewrite /access /owned /value_at /from_bytes /=.
    iSplitR; [iModIntro; iPureIntro; by apply placed_at_value|].
    iSplitL "Hl Hv"; [by iFrame|].
    rewrite Hg. iSplitL; [|iApply towers_bare].
    destruct Hkept as [->|Hkept].
    - iApply (fills_update with "Hf"). by rewrite array_fill_length Hn Hfl.
    - specialize (Hkept valid). rewrite Hvalid /from_bytes /= in Hkept.
      rewrite -Hkept array_fill_bytes -(ty_filled_fill T v Hv). done.
  Qed.

  (** [from_to_bytes]: the bytes of a filled value give that value. The
      value is well formed, as every value of its type is. Each byte that
      [from_bytes] defines is a byte of [item], so the two are one value. *)
  Lemma from_to_bytes T (item : ty_car T)
      (valid : valid_bytes T (byte_contents (ty_bytes T item))) :
    ty_wf T item → ty_filled T item → from_bytes valid = item.
  Proof.
    destruct valid as [v (Wv & Fv & Hb & Hrep & Hh & Hfx)]. rewrite /from_bytes /=.
    intros Wi Fi. apply (ty_bytes_known T); [done..|].
    rewrite /byte_contents in Hb. apply Forall2_fmap_r in Hb.
    eapply Forall2_impl; [exact Hb|]. intros o1 o2 H b Hb1.
    specialize (H b Hb1). destruct o2; simplify_eq/=; done.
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
    iModIntro. rewrite /access /owned /bytes_of /content_byte_contents /=.
    iSplit; [iPureIntro; by apply placed_at_bytes|].
    rewrite array_fill_bytes array_ghost_bytes. iFrame "Hf". iSplitL "Hl".
    - iExists ws. iFrame "Hl". iSplit.
      + iPureIntro. rewrite /byte_contents length_fmap Hlen. lia.
      + by iApply byte_contents_rep.
    - iApply towers_bare.
  Qed.

  (** [as_uninit], at a type that keeps no level: bytes that nothing
      defined are an empty cell of [T]. The marks are set to those of an
      empty cell. [aligned] gives the alignment of [T] to the address of
      the cell. *)
  Lemma as_uninit T l :
    ty_heights T = replicate (ty_size T) 0%nat → aligned T l →
    access (array byte_ty (ty_size T)) l
      (Init (replicate (ty_size T) Uninit)) 1 ⊢
    |==> access T (value_at l) Uninit 1.
  Proof.
    iIntros (Hh Hal) "[%Hp [(%ws & Hl & [_ Hc]) [Hf _]]]".
    iDestruct (array_rep_size with "Hc") as %Hlen.
    iMod (fills_update _ _ (ty_empty T) with "Hf") as "Hf".
    { by rewrite array_fill_length length_replicate ty_empty_size. }
    iModIntro. rewrite /access /owned /value_at /=.
    iSplit; [iPureIntro; by apply placed_at_value|]. iFrame "Hf". iSplitL "Hl".
    - iExists ws. iFrame "Hl". iPureIntro.
      rewrite Hlen length_replicate /=. lia.
    - rewrite Hh fmap_replicate /=. iApply towers_bare.
  Qed.

  (** [as_uninit] at a type that keeps a level is false in the model. Cut
      an empty record with an erased field and a [u8]: the shell holds the
      whole level of the record on the cell of the [u8]. The [u8] goes to
      its bytes, and [as_uninit] makes of them an empty cell of the record
      again, which holds that whole level a second time. In the library
      the shell and the new cell are at two terms, [at] and
      [value_at(bytes_of(at_field(at, y)))]; here they are one address. *)
  Lemma as_uninit_false l :
    (∀ T l, aligned T l →
      access (array byte_ty (ty_size T)) l
        (Init (replicate (ty_size T) Uninit)) 1 ⊢
      |==> access T (value_at l) Uninit 1) →
    access (record [erased_atom; u8]) l Uninit 1 ⊢ |==> False.
  Proof.
    intros Has. set (Ts := [erased_atom; u8]).
    have Hfx : record_fixed Ts = false by done.
    have Hfh : fields_heights (record_align Ts) 0 Ts = [0%nat] by done.
    iIntros "H". rewrite (record_uninit_cut_mend Ts [0%nat; 0%nat]); [|done].
    rewrite /shell. iDestruct "H" as "[[_ [Ht _]] (_ & Hy & _)]".
    rewrite /= shift_lblock_0.
    iMod (as_bytes u8 with "Hy") as "Hy".
    iMod (Has (record Ts) l with "Hy") as "H".
    { rewrite /aligned. have -> : ty_align (record Ts) = 1%nat by done.
      apply Z.mod_1_r. }
    rewrite /value_at record_uninit_tops. iDestruct "H" as "[_ [Ht' _]]".
    rewrite /record_top Hfx Hfh /= !shift_lblock_0 !tower_cons.
    iDestruct "Ht" as "[[Ht _] _]". iDestruct "Ht'" as "[[Ht' _] _]".
    iDestruct (frame_excl with "Ht Ht'") as %[].
  Qed.

  (** The access to a cell, with the words its cells hold. *)
  Definition access_words T l (c : content T) q ws : vProp :=
    ⌜placed_at T l⌝ ∗
    owned l q (λ ws', ⌜ws' = ws⌝ ∗ content_rep T c q ws')%I
      (content_fill T c) (content_ghost T c).

  Lemma access_words_access T l (c : content T) q :
    access T l c q ⊣⊢ ∃ ws, access_words T l c q ws.
  Proof.
    rewrite /access /access_words /owned. iSplit.
    - iIntros "[$ [(%ws & Hl & Hc) Hr]]". iExists ws. iFrame "Hr".
      iExists ws. by iFrame.
    - iIntros "(%ws & $ & (%ws' & Hl & -> & Hc) & Hr)". iFrame.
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
    iIntros (? Hw Hn Φ) "[[%Hps [(%ws & Hs & %Hl & Hc) [Hfs Hgs]]]
      [%Hpt [(%ws' & Ht & %Hl' & Hc') [Hft Hgt]]]] Post".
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
    iPureIntro. split; split; done.
  Qed.

  (** The loop of [freeze_bytes] over cells that hold bytes. Each cell
      ends with a number below 256, the number of its byte where the byte
      has one ([freeze_spec]). *)
  Lemma freeze_cells_spec tid E l ws :
    ↑histN ⊆ E → Forall byte_word ws →
    {{{ cells l 1 ws }}}
      freeze_cells [ #l; #(length ws) ] @ tid; E
    {{{ (zs : list Z), RET #☠;
        ⌜Forall2 (λ w z, (0 ≤ z < 256)%Z ∧
           ∀ b m, w = LitV b → byte_num b = Some m → z = m) ws zs⌝ ∗
        cells l 1 ((λ z : Z, #z) <$> zs) }}}.
  Proof.
    intros ?. revert l. induction ws as [|w ws IH]; intros l Hws Φ; simpl.
    { iIntros "_ Post". wp_rec. wp_op. rewrite bool_decide_true; [|done].
      wp_if. iApply ("Post" $! []). rewrite /= cells_nil. by iSplit. }
    apply Forall_cons in Hws as [(b & -> & Hb) Hws].
    iIntros "H Post". rewrite cells_cons. iDestruct "H" as "[Hc Hs]".
    wp_rec. wp_op. rewrite bool_decide_false; [|lia]. wp_if.
    wp_bind (!_)%E. iApply (load_spec with "Hc"); [done|]. iIntros "!> Hc".
    wp_bind (UnOp _ _). iApply (freeze_spec with "[//]"); [done|].
    iIntros "!>" (z) "%Hz".
    wp_bind (_ <- _)%E. iApply (store_spec _ _ _ _ #z with "Hc"); [done|].
    iIntros "!> Hc". wp_seq. do 2 wp_op.
    replace (S (length ws) - 1)%Z with (Z.of_nat (length ws)) by lia.
    iApply (IH with "Hs"); [done|]. iIntros "!>" (zs) "[%Hzs Hs]".
    iApply ("Post" $! (z :: zs)). rewrite /= cells_cons. iFrame "Hc Hs".
    iPureIntro. constructor; [|done]. destruct Hz as [Hz1 Hz2].
    split; [done|]. intros b' m [= <-]. apply Hz2.
  Qed.

  (** [contents(numbers(values))]: a full byte for each number. *)
  Definition number_contents (values : list Z) : list (content byte_ty) :=
    byte_contents (Some <$> (Num <$> values)).

  (** [freeze_bytes]. It gives [values], [long], [stays] and the access to
      [contents(numbers(values))]. The marks become full. The cells of the
      machine still hold words, and an empty cell holds a word that its
      access does not name: [FreezeOp] has no step on a word that is no
      byte. So the access is taken with its words, and the lemma asks that
      they are bytes ([byte_word]). [values] is no word of the program:
      it is in the logic only. *)
  Lemma freeze_bytes tid E (n : nat) (count : Z) (cells : list (content byte_ty))
      l ws :
    ↑histN ⊆ E → in_width false 8 count → Z.to_nat count = n →
    Forall byte_word ws →
    {{{ access_words (array byte_ty n) l (Init cells) 1 ws }}}
      freeze_cells [ #l; #count ] @ tid; E
    {{{ (values : list Z), RET #☠;
        ⌜Forall (λ z, 0 ≤ z < 256)%Z values⌝ ∗
        ⌜length values = n⌝ ∗
        ⌜∀ (i : nat) (k : Z), (0 ≤ k < 256)%Z →
           cells !! i = Some (Init (T:=byte_ty) (Num k)) →
           number_contents values !! i = Some (Init (T:=byte_ty) (Num k))⌝ ∗
        access (array byte_ty n) l (Init (number_contents values)) 1 }}}.
  Proof.
    iIntros (? Hw Hn Hws Φ) "[%Hp [(%ws' & Hl & -> & %Hl & Hc) [Hf _]]] Post".
    iDestruct (array_rep_size with "Hc") as %Hlen.
    iDestruct (array_rep_held with "Hc") as %Hheld.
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
    iSplit.
    - iPureIntro. intros i k Hk Hi.
      destruct (Forall2_lookup_l _ _ _ _ _ Hheld Hi) as (w & Hw' & Hwk).
      specialize (Hwk _ eq_refl).
      destruct (Forall2_lookup_l _ _ _ _ _ Hzs Hw') as (z & Hz & _ & Hzk).
      rewrite (Hzk (LitInt k) k Hwk (byte_num_int k Hk)) in Hz.
      by rewrite /number_contents /byte_contents !list_lookup_fmap Hz.
    - rewrite /access /owned /number_contents /=.
      rewrite array_fill_bytes array_ghost_bytes byte_mark_some !length_fmap.
      have -> : length zs = n by lia.
      iSplit; [done|]. iFrame "Hf". iSplitL "Hl"; [|iApply towers_bare].
      iExists _. iFrame "Hl". iSplit.
      + done.
      + have -> : (λ z : Z, #z) <$> zs = (λ b, LitV (byte_lit b)) <$> (Num <$> zs)
          by rewrite -list_fmap_compose.
        iApply byte_contents_rep. apply bytes_held_some.
        apply Forall_fmap. eapply Forall_impl; [exact Hok|]. done.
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
