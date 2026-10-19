(** [retype] of [std/memory.lus]: the same address at another type, with
    its three laws, and [at_cell], which the library defines with it.

    A [Ref(T)] is [ref T]: the pieces of a location, and a location has no
    type. So [retype] is the identity on locations. It runs and gives the
    word it is given, which is no step of the machine: its lemma says that
    the words of a [Ref(T)] the program holds are the words of a [Ref(U)]
    at the same location. The bound of [T], [fits_at], gives the bound of
    [U], whose cell is no larger. Each law is then an equation of
    locations that holds as it is written. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Import access.
From iris.prelude Require Import options.

(** [retype(at)]: the same location. *)
Definition retype (l : loc) : loc := l.

Section memory.
  Context `{!memG Σ}.
  Implicit Types (T U V : type Σ) (l : loc) (q : Qp) (ws : list val).

  (** [retype]: a held [Ref(T)] is a held [Ref(U)] of the same words, where
      a cell of [U] is no larger than a cell of [T]. A cell of [U] at the
      number then ends below [2^64] too. *)
  Lemma retype_spec T U l q ws :
    (ty_size U ≤ ty_size T)%nat →
    ty_rep (ref T) l q ws ⊢ ty_rep (ref U) (retype l) q ws.
  Proof.
    iIntros (Hfits) "%Hl". iPureIntro. destruct Hl as [[Hlow Hhigh] Hws].
    rewrite /retype /fits_at. split; [lia|done].
  Qed.

  (** [retype_same]: at its own type, the same address. *)
  Lemma retype_same T l : (ty_size T ≤ ty_size T)%nat → retype l = l.
  Proof. done. Qed.

  (** [retype_retype]: two in a row are one. *)
  Lemma retype_retype T U V l :
    (ty_size U ≤ ty_size T)%nat → (ty_size V ≤ ty_size U)%nat →
    (ty_size V ≤ ty_size T)%nat →
    retype (retype l) = retype l.
  Proof. done. Qed.

  (** [address_retype]: the same address at another type has the same
      number. *)
  Lemma address_retype T U l :
    (ty_size U ≤ ty_size T)%nat → addr (retype l) = addr l.
  Proof. done. Qed.

  (** The premise of [retype] in [at_cell] holds: a cell is no larger than
      a range of one. *)
  Lemma cell_fits T : (ty_size T ≤ ty_size (array T 1))%nat.
  Proof. simpl. lia. Qed.

  (** [at_cell(at, i)] is [retype] of the range of one cell at [i]: the
      address that [at_cell T l i] of the model is, [l >> (i * ty_size T)]. *)
  Lemma at_cell_retype T l i : at_cell T l i = retype (at_offset T l i).
  Proof. done. Qed.
End memory.
