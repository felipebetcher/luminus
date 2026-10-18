(** The externs of [std/bytes.lus]: a byte and its number, the length of
    the bytes of a value, the address of the bytes of a cell, [Unaligned],
    and the moves between the access to a cell and the access to its bytes,
    with the readings of [Valid], [from_bytes] and [Kept].

    A value held by the program is its words with [ty_rep v 1], as in
    [instructions.v]. A [Byte] in a register is its byte: a number, or a
    piece of an address. A function of the library that gives the bits it
    is given is no step of the machine: its lemma says that the words of
    the value it takes are the words of the value it gives. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Import instructions.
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
    iIntros (Hv) "[(%ws & Hl & Hc) [Hf _]]". rewrite /access /owned /=.
    iDestruct (ty_bytes_size with "Hc") as %Hlen.
    iDestruct (ty_filled_rep with "Hc") as %Hheld.
    rewrite /bytes_of array_fill_bytes array_ghost_bytes -(ty_filled_fill T v Hv).
    iFrame "Hf". iSplitL "Hl".
    - iExists ws. iFrame "Hl". iSplit.
      + iPureIntro. rewrite /byte_contents length_fmap Hlen. simpl. lia.
      + iApply byte_contents_rep. by apply Hheld.
    - iApply towers_bare.
  Qed.

  (** [Valid(T, bytes)]: a value of [T] that the bytes are. It is filled,
      each byte it defines is in [bytes], a byte it leaves free is any
      content, any words that hold [bytes] are its words, and [T] keeps no
      level: no bytes give an erased field. *)
  Definition valid_of T (bs : list (content byte_ty)) (v : ty_car T) : Prop :=
    ty_filled T v ∧
    Forall2 (λ (ob : option byte) (c : content byte_ty),
      ∀ b : byte, ob = Some b → c = Init (T:=byte_ty) b) (ty_bytes T v) bs ∧
    (∀ q ws, contents_held bs ws → ⊢ ty_rep T v q ws) ∧
    ty_heights T = replicate (ty_size T) 0%nat.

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

  (** [Aligned(T, at)]: the alignment of [T] divides the number. *)
  Definition aligned T l : Prop := (addr l `mod` Z.of_nat (ty_align T) = 0)%Z.

  (** [as_value]: the access to bytes that are a value of [T] is the access
      to a cell of [T] that holds that value, at the same part. At part 1
      the marks of the cells change: an update. Below it [kept] says that
      they are already the marks of the value. [aligned] is not used: an
      access carries no alignment yet. *)
  Lemma as_value T l bs q (valid : valid_bytes T bs) :
    kept_bytes T bs q → aligned T l →
    access (array byte_ty (ty_size T)) l (Init bs) q ⊢
    |==> access T (value_at l) (Init (from_bytes valid)) q.
  Proof.
    destruct valid as [v Hval] eqn:Hvalid.
    destruct Hval as (Hv & Hfit & Hrep & Hh).
    iIntros (Hkept _) "[(%ws & Hl & [%Hn Hc]) [Hf _]]".
    iDestruct (array_rep_held with "Hc") as %Hheld.
    iPoseProof (Hrep q ws Hheld) as "Hv".
    iDestruct (ghost_bare with "Hv") as %Hg; [done|].
    iDestruct (ty_fill_size with "Hv") as %Hfl.
    rewrite /access /owned /value_at /from_bytes /=.
    iSplitL "Hl Hv"; [by iFrame|].
    rewrite Hg. iSplitL; [|iApply towers_bare].
    destruct Hkept as [->|Hkept].
    - iApply (fills_update with "Hf"). by rewrite array_fill_length Hn Hfl.
    - specialize (Hkept valid). rewrite Hvalid /from_bytes /= in Hkept.
      rewrite -Hkept array_fill_bytes -(ty_filled_fill T v Hv). done.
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
