(** The externs of [std/bytes.lus] that the bytes of a type reach without
    an access: a byte and its number, the length of the bytes of a value,
    the address of the bytes of a cell, and [Unaligned].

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
      type. The value is one the program holds, with its words. *)
  Lemma bytes_len T v q ws :
    ty_rep T v q ws ⊢ ⌜length (ty_bytes T v) = ty_size T⌝.
  Proof. apply ty_bytes_size. Qed.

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
