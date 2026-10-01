(** The reads and the writes of [std/memory.lus], and the two functions
    that make an address inside an array.

    A read of a type of several cells is its loads, and a write its
    stores. The words a read gives are the value [got]: they come with
    [ty_rep v 1], and the access given back is written with [v], which is
    the equation [same] of the signature.

    A premise of a signature that the machine does not need is in the lemma
    and is not used: the class [*] of a type that is written over, the
    bound of an index. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Export access.
From iris.prelude Require Import options.

Section instructions.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (T : type Σ) (l : loc) (q : Qp) (ws : list val) (n i : nat).
  Local Typeclasses Transparent access owned.

  (** * A cell *)

  (** [read]: any part, a full content of class [*]. The access stays. *)
  Lemma read T tid E l v q (Φ : list val → vProp) :
    ↑histN ⊆ E → Copy T →
    access T l (Init v) q -∗
    (∀ ws, ty_rep T v 1 ws -∗ access T l (Init v) q -∗ Φ ws) -∗
    loads tid E l (ty_size T) Φ.
  Proof.
    iIntros (??) "[(%ws & Hl & #Hv) Hf] Post".
    iDestruct (ty_rep_size with "Hv") as %<-.
    iApply (loads_spec with "Hl"); [done|]. iIntros "Hl !>".
    iApply ("Post" with "[] [Hl Hf]"); [by iApply copy_part|].
    iFrame "Hf". iExists ws. by iFrame.
  Qed.

  (** The whole access to a full cell is its cells and its value. The
      cells come back as an access to an empty cell: the value moved out
      with its tokens, and its erased part goes. *)
  Lemma access_take T l v :
    access T l (Init v) 1 ⊢
    ∃ ws, cells l 1 ws ∗ ty_rep T v 1 ws ∗
      (cells l 1 ws ==∗ access T l Uninit 1).
  Proof.
    iIntros "[(%ws & Hl & Hv) [Hf Hg]]". iExists ws. iFrame "Hl".
    iDestruct (ty_rep_size with "Hv") as %Hlen.
    iDestruct (ty_fill_size with "Hv") as %Hfill.
    iDestruct (ty_ghost_heights with "Hv") as %Hg. iFrame "Hv".
    iIntros "Hl".
    iMod (fills_update _ _ (ty_empty T) with "Hf") as "$".
    { by rewrite ty_empty_size. }
    iMod (towers_update _ _ (content_ghost T Uninit) with "Hg") as "$".
    { by rewrite /= blanks_heights. }
    iModIntro. iExists ws. by iFrame.
  Qed.

  (** The whole access to a cell is its cells, with any content. The cells
      come back with the words of a value as an access to that value: its
      marks and its erased part are set. *)
  Lemma access_put T l (c : content T) :
    access T l c 1 ⊢
    ∃ ws0, cells l 1 ws0 ∗ ⌜length ws0 = ty_size T⌝ ∗
      (∀ ws v, cells l 1 ws -∗ ty_rep T v 1 ws ==∗ access T l (Init v) 1).
  Proof.
    iIntros "[(%ws0 & Hl & Hc) [Hf Hg]]". iExists ws0. iFrame "Hl".
    iDestruct (content_rep_size with "Hc") as %?.
    iDestruct (content_fill_size with "Hc") as %?.
    iDestruct (content_ghost_heights with "Hc") as %?.
    iSplit; [done|]. iIntros (ws v) "Hl Hv".
    iDestruct (ty_fill_size with "Hv") as %?.
    iDestruct (ty_ghost_heights with "Hv") as %?.
    iMod (fills_update _ _ (ty_fill T v) with "Hf") as "$"; [congruence|].
    iMod (towers_update _ _ (ty_ghost T v) with "Hg") as "$"; [congruence|].
    iModIntro. iExists ws. iFrame.
  Qed.

  (** [move_out]: the whole access and a full content. The value moves out
      with its tokens, and the cell is left empty. *)
  Lemma move_out T tid E l v (Φ : list val → vProp) :
    ↑histN ⊆ E →
    access T l (Init v) 1 -∗
    (∀ ws, ty_rep T v 1 ws -∗ access T l Uninit 1 -∗ Φ ws) -∗
    loads tid E l (ty_size T) Φ.
  Proof.
    iIntros (?) "H Post".
    iDestruct (access_take with "H") as (ws) "(Hl & Hv & Hclose)".
    iDestruct (ty_rep_size with "Hv") as %<-.
    iApply (loads_spec with "Hl"); [done|]. iIntros "Hl".
    iMod ("Hclose" with "Hl") as "H". iModIntro.
    iApply ("Post" with "Hv H").
  Qed.

  (** A store of a value over any content. What the cell held is
      dropped. *)
  Lemma store T tid E l (c : content T) v ws (Φ : vProp) :
    ↑histN ⊆ E →
    access T l c 1 -∗ ty_rep T v 1 ws -∗
    (access T l (Init v) 1 -∗ Φ) -∗
    stores tid E l ws Φ.
  Proof.
    iIntros (?) "H Hv Post".
    iDestruct (access_put with "H") as (ws0) "(Hl & % & Hclose)".
    iDestruct (ty_rep_size with "Hv") as %?.
    iApply (stores_spec with "Hl"); [done|congruence|]. iIntros "Hl".
    iMod ("Hclose" with "Hl Hv") as "H". iModIntro. by iApply "Post".
  Qed.

  (** [write]: the whole access to an empty cell. *)
  Lemma write T tid E l v ws (Φ : vProp) :
    ↑histN ⊆ E →
    access T l Uninit 1 -∗ ty_rep T v 1 ws -∗
    (access T l (Init v) 1 -∗ Φ) -∗
    stores tid E l ws Φ.
  Proof. apply store. Qed.

  (** [set]: the whole access, over a content of class [*]. The class is
      not used: the machine stores over any content. *)
  Lemma set T tid E l (c : content T) v ws (Φ : vProp) :
    ↑histN ⊆ E → Copy T →
    access T l c 1 -∗ ty_rep T v 1 ws -∗
    (access T l (Init v) 1 -∗ Φ) -∗
    stores tid E l ws Φ.
  Proof. intros ? _. by apply store. Qed.

  (** With one cell the loads are one load and the stores one store. *)
  Lemma read_one T tid E l v q :
    ↑histN ⊆ E → Copy T → ty_size T = 1%nat →
    {{{ access T l (Init v) q }}}
      !#l @ tid; E
    {{{ w, RET w; ty_rep T v 1 [w] ∗ access T l (Init v) q }}}.
  Proof.
    iIntros (?? HT Φ) "[(%ws & Hl & #Hv) Hf] Post".
    iDestruct (ty_rep_size with "Hv") as %Hlen. rewrite HT in Hlen.
    destruct ws as [|w [|??]]; simplify_eq/=. rewrite cells_singleton.
    iApply (load_spec with "Hl"); [done|]. iIntros "!> Hl". iApply "Post".
    iSplit; [by iApply copy_part|]. iFrame "Hf". iExists [w].
    rewrite cells_singleton. by iFrame.
  Qed.

  Lemma store_one T tid E l (c : content T) v w :
    ↑histN ⊆ E →
    {{{ access T l c 1 ∗ ty_rep T v 1 [w] }}}
      #l <- w @ tid; E
    {{{ RET #☠; access T l (Init v) 1 }}}.
  Proof.
    iIntros (? Φ) "[H Hv] Post".
    iDestruct (access_put with "H") as (ws) "(Hl & %Hlen & Hclose)".
    iDestruct (ty_rep_size with "Hv") as %Hlen'. rewrite -Hlen' in Hlen.
    destruct ws as [|w0 [|??]]; simplify_eq/=. rewrite cells_singleton.
    iApply wp_fupd.
    iApply (store_spec with "Hl"); [done|]. iIntros "!> Hl".
    iMod ("Hclose" $! [w] with "[Hl] Hv") as "H".
    { by rewrite cells_singleton. }
    iModIntro. by iApply "Post".
  Qed.

  (** * A cell of an array *)

  (** [read_at]. *)
  Lemma read_at T tid E n l (cs : list (content T)) q i v
      (Φ : list val → vProp) :
    ↑histN ⊆ E → Copy T → (i < n)%nat → cs !! i = Some (Init v) →
    access (array T n) l (Init cs) q -∗
    (∀ ws, ty_rep T v 1 ws -∗ access (array T n) l (Init cs) q -∗ Φ ws) -∗
    loads tid E (at_cell T l i) (ty_size T) Φ.
  Proof.
    iIntros (?? _ Hi) "H Post".
    iDestruct (array_acc with "H") as "[Hi Hclose]"; [done|].
    iApply (read with "Hi"); [done|]. iIntros (ws) "Hv Hi".
    iApply ("Post" with "Hv"). iSpecialize ("Hclose" with "Hi").
    by rewrite list_insert_id.
  Qed.

  (** [move_out_at]: the cell [i] is left empty. *)
  Lemma move_out_at T tid E n l (cs : list (content T)) i v
      (Φ : list val → vProp) :
    ↑histN ⊆ E → (i < n)%nat → cs !! i = Some (Init v) →
    access (array T n) l (Init cs) 1 -∗
    (∀ ws, ty_rep T v 1 ws -∗
      access (array T n) l (Init (<[i := Uninit]> cs)) 1 -∗ Φ ws) -∗
    loads tid E (at_cell T l i) (ty_size T) Φ.
  Proof.
    iIntros (? _ Hi) "H Post".
    iDestruct (array_acc with "H") as "[Hi Hclose]"; [done|].
    iApply (move_out with "Hi"); [done|]. iIntros (ws) "Hv Hi".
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
    ↑histN ⊆ E → Copy T → (i < n)%nat →
    access (array T n) l (Init cs) 1 -∗ ty_rep T v 1 ws -∗
    (access (array T n) l (Init (<[i := Init v]> cs)) 1 -∗ Φ) -∗
    stores tid E (at_cell T l i) ws Φ.
  Proof. intros ? _. by apply store_at. Qed.

  (** * Addresses inside an array *)

  (** [index]: the address of the cell [i] of an array of [n]. It is an
      addition. The bound is not used: the machine adds any offset. *)
  Lemma index T n tid E l i :
    ↑histN ⊆ E → (i ≤ n)%nat →
    {{{ True }}}
      #l +ₗ #(i * ty_size T)%nat @ tid; E
    {{{ RET #(at_cell T l i); True }}}.
  Proof. intros ? _. by apply offset_spec. Qed.

  (** [slice]: the address of the range of [count] cells that starts at
      the cell [from] of an array of [n]. The bound is not used. *)
  Lemma slice T n tid E l from count :
    ↑histN ⊆ E → (from + count ≤ n)%nat →
    {{{ True }}}
      #l +ₗ #(from * ty_size T)%nat @ tid; E
    {{{ RET #(at_offset T l from); True }}}.
  Proof. intros ? _. by apply offset_spec. Qed.
End instructions.
