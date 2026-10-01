(** The reads and the writes of [std/memory.lus], and the two functions
    that make an address inside an array.

    A read of a type of several cells is its loads, and a write its
    stores. The words a read gives are the value [got]: they come with
    [ty_rep v 1], and the access given back is written with [v], which is
    the equation [same] of the signature. *)

From iris.proofmode Require Import proofmode.
From gpfsl.logic Require Import lifting proofmode.
From luminus Require Export access.
From iris.prelude Require Import options.

Section instructions.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (T : type Σ) (l : loc) (q : Qp) (ws : list val) (n i : nat).
  Local Typeclasses Transparent access.

  (** * A cell *)

  (** [read]: any part, a full content of class [*]. The access stays. *)
  Lemma read T tid E l v q (Φ : list val → vProp) :
    ↑histN ⊆ E → Copy T →
    access T l (Init v) q -∗
    (∀ ws, ty_rep T v 1 ws -∗ access T l (Init v) q -∗ Φ ws) -∗
    loads tid E l (ty_size T) Φ.
  Proof.
    iIntros (??) "(%ws & Hl & #Hv) Post".
    iDestruct (ty_rep_size with "Hv") as %<-.
    iApply (loads_spec with "Hl"); [done|]. iIntros "Hl".
    iApply ("Post" with "[] [Hl]"); [by iApply copy_part|].
    iExists ws. by iFrame.
  Qed.

  (** [take]: the whole access and a full content. The value moves out
      with its tokens, and the cell is left empty. *)
  Lemma take T tid E l v (Φ : list val → vProp) :
    ↑histN ⊆ E →
    access T l (Init v) 1 -∗
    (∀ ws, ty_rep T v 1 ws -∗ access T l Uninit 1 -∗ Φ ws) -∗
    loads tid E l (ty_size T) Φ.
  Proof.
    iIntros (?) "(%ws & Hl & Hv) Post".
    iDestruct (ty_rep_size with "Hv") as %Hlen. rewrite -Hlen.
    iApply (loads_spec with "Hl"); [done|]. iIntros "Hl".
    iApply ("Post" with "Hv"). iExists ws. by iFrame.
  Qed.

  (** A store of a value over any content. What the cell held is
      dropped. *)
  Lemma store T tid E l (c : content T) v ws (Φ : vProp) :
    ↑histN ⊆ E →
    access T l c 1 -∗ ty_rep T v 1 ws -∗
    (access T l (Init v) 1 -∗ Φ) -∗
    stores tid E l ws Φ.
  Proof.
    iIntros (?) "(%ws0 & Hl & Hc) Hv Post".
    iDestruct (content_rep_size with "Hc") as %?.
    iDestruct (ty_rep_size with "Hv") as %?.
    iApply (stores_spec with "Hl"); [done|congruence|]. iIntros "Hl".
    iApply "Post". iExists ws. iFrame.
  Qed.

  (** [write]: the whole access to an empty cell. *)
  Lemma write T tid E l v ws (Φ : vProp) :
    ↑histN ⊆ E →
    access T l Uninit 1 -∗ ty_rep T v 1 ws -∗
    (access T l (Init v) 1 -∗ Φ) -∗
    stores tid E l ws Φ.
  Proof. apply store. Qed.

  (** [set]: the whole access, over any content. *)
  Lemma set T tid E l (c : content T) v ws (Φ : vProp) :
    ↑histN ⊆ E →
    access T l c 1 -∗ ty_rep T v 1 ws -∗
    (access T l (Init v) 1 -∗ Φ) -∗
    stores tid E l ws Φ.
  Proof. apply store. Qed.

  (** With one cell the loads are one load and the stores one store. *)
  Lemma read_one T tid E l v q :
    ↑histN ⊆ E → Copy T → ty_size T = 1%nat →
    {{{ access T l (Init v) q }}}
      !#l @ tid; E
    {{{ w, RET w; ty_rep T v 1 [w] ∗ access T l (Init v) q }}}.
  Proof.
    iIntros (?? HT Φ) "(%ws & Hl & #Hv) Post".
    iDestruct (ty_rep_size with "Hv") as %Hlen. rewrite HT in Hlen.
    destruct ws as [|w [|??]]; simplify_eq/=. rewrite cells_singleton.
    iApply (load_spec with "Hl"); [done|]. iIntros "!> Hl". iApply "Post".
    iSplit; [by iApply copy_part|]. iExists [w]. rewrite cells_singleton.
    by iFrame.
  Qed.

  Lemma store_one T tid E l (c : content T) v w :
    ↑histN ⊆ E →
    {{{ access T l c 1 ∗ ty_rep T v 1 [w] }}}
      #l <- w @ tid; E
    {{{ RET #☠; access T l (Init v) 1 }}}.
  Proof.
    iIntros (? Φ) "[(%ws & Hl & Hc) Hv] Post".
    iDestruct (content_rep_size with "Hc") as %Hlen.
    iDestruct (ty_rep_size with "Hv") as %Hlen'. rewrite -Hlen' in Hlen.
    destruct ws as [|w0 [|??]]; simplify_eq/=. rewrite cells_singleton.
    iApply (store_spec with "Hl"); [done|]. iIntros "!> Hl". iApply "Post".
    iExists [w]. rewrite cells_singleton. iFrame.
  Qed.

  (** * A cell of an array *)

  (** [read_at]. *)
  Lemma read_at T tid E n l (cs : list (content T)) q i v
      (Φ : list val → vProp) :
    ↑histN ⊆ E → Copy T → cs !! i = Some (Init v) →
    access (array T n) l (Init cs) q -∗
    (∀ ws, ty_rep T v 1 ws -∗ access (array T n) l (Init cs) q -∗ Φ ws) -∗
    loads tid E (at_cell T l i) (ty_size T) Φ.
  Proof.
    iIntros (?? Hi) "H Post".
    iDestruct (array_acc with "H") as "[Hi Hclose]"; [done|].
    iApply (read with "Hi"); [done|]. iIntros (ws) "Hv Hi".
    iApply ("Post" with "Hv"). iSpecialize ("Hclose" with "Hi").
    by rewrite list_insert_id.
  Qed.

  (** [take_at]: the cell [i] is left empty. *)
  Lemma take_at T tid E n l (cs : list (content T)) i v
      (Φ : list val → vProp) :
    ↑histN ⊆ E → cs !! i = Some (Init v) →
    access (array T n) l (Init cs) 1 -∗
    (∀ ws, ty_rep T v 1 ws -∗
      access (array T n) l (Init (<[i := Uninit]> cs)) 1 -∗ Φ ws) -∗
    loads tid E (at_cell T l i) (ty_size T) Φ.
  Proof.
    iIntros (? Hi) "H Post".
    iDestruct (array_acc with "H") as "[Hi Hclose]"; [done|].
    iApply (take with "Hi"); [done|]. iIntros (ws) "Hv Hi".
    iApply ("Post" with "Hv"). by iApply "Hclose".
  Qed.

  (** A store at an index, over any content of that cell. *)
  Lemma store_at T tid E n l (cs : list (content T)) i v ws (Φ : vProp) :
    ↑histN ⊆ E → (i < n)%nat →
    access (array T n) l (Init cs) 1 -∗ ty_rep T v 1 ws -∗
    (access (array T n) l (Init (<[i := Init v]> cs)) 1 -∗ Φ) -∗
    stores tid E (at_cell T l i) ws Φ.
  Proof.
    iIntros (? Hi) "H Hv Post". iDestruct (array_len with "H") as %Hn.
    destruct (lookup_lt_is_Some_2 cs i) as [c Hc]; [lia|].
    iDestruct (array_acc with "H") as "[Hi Hclose]"; [done|].
    iApply (store with "Hi Hv"); [done|]. iIntros "Hi".
    iApply "Post". by iApply "Hclose".
  Qed.

  (** [write_at]: the cell [i] is empty. *)
  Lemma write_at T tid E n l (cs : list (content T)) i v ws (Φ : vProp) :
    ↑histN ⊆ E → (i < n)%nat → cs !! i = Some Uninit →
    access (array T n) l (Init cs) 1 -∗ ty_rep T v 1 ws -∗
    (access (array T n) l (Init (<[i := Init v]> cs)) 1 -∗ Φ) -∗
    stores tid E (at_cell T l i) ws Φ.
  Proof. intros ?? _. by apply store_at. Qed.

  (** [set_at]. *)
  Lemma set_at T tid E n l (cs : list (content T)) i v ws (Φ : vProp) :
    ↑histN ⊆ E → (i < n)%nat →
    access (array T n) l (Init cs) 1 -∗ ty_rep T v 1 ws -∗
    (access (array T n) l (Init (<[i := Init v]> cs)) 1 -∗ Φ) -∗
    stores tid E (at_cell T l i) ws Φ.
  Proof. apply store_at. Qed.

  (** * Addresses inside an array *)

  (** [index]: the address of the cell [i]. It is an addition. The bound
      the signature owes is not used: the machine adds any offset. *)
  Lemma index T tid E l i :
    ↑histN ⊆ E →
    {{{ True }}}
      #l +ₗ #(i * ty_size T)%nat @ tid; E
    {{{ RET #(at_cell T l i); True }}}.
  Proof. apply offset_spec. Qed.

  (** [slice]: the address of the range that starts at the cell [from]. *)
  Lemma slice T tid E l from :
    ↑histN ⊆ E →
    {{{ True }}}
      #l +ₗ #(from * ty_size T)%nat @ tid; E
    {{{ RET #(at_offset T l from); True }}}.
  Proof. apply offset_spec. Qed.

  (** The equations of the two. *)
  Lemma at_cell_0 T l : at_cell T l 0 = l.
  Proof. by rewrite /at_cell /= shift_lblock_0. Qed.

  Lemma at_offset_0 T l : at_offset T l 0 = l.
  Proof. by rewrite /at_offset /= shift_lblock_0. Qed.

  Lemma at_cell_at_offset T l from i :
    at_cell T (at_offset T l from) i = at_cell T l (from + i).
  Proof.
    rewrite /at_cell /at_offset shift_lblock_assoc. f_equal. lia.
  Qed.

  Lemma at_offset_at_offset T l from from' :
    at_offset T (at_offset T l from) from' = at_offset T l (from + from').
  Proof. apply at_cell_at_offset. Qed.

  (** The first cell of a range is the cell of the array at its start. *)
  Lemma at_offset_cell T l from : at_offset T l from = at_cell T l from.
  Proof. done. Qed.

  (** An address stays in its allocation. *)
  Lemma at_cell_block T l i : (at_cell T l i).1 = l.1.
  Proof. done. Qed.

  (** Two cells of an array of cells are one address only at one index. *)
  Lemma at_cell_inj T l i j :
    (0 < ty_size T)%nat → at_cell T l i = at_cell T l j → i = j.
  Proof.
    rewrite /at_cell. intros ? Heq%(inj (l >>)). nia.
  Qed.
End instructions.
