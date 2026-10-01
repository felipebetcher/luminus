(** The allocator of [std/memory.lus]: [alloc], [alloc_array],
    [resize_array], [free], [free_array], [move_array] and [leak], and the
    part of an [Alloc].

    An [Option] or a [Result] whose cases hold one address and tokens is
    one word: the zero for the case with no address. *)

From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Export access.
From iris.prelude Require Import options.

Section heap.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (T : type Σ) (l : loc) (q : Qp) (ws : list val) (n i : nat).
  Local Typeclasses Transparent access owned alloc heap.

  (** A new block is an access to an empty cell, whole. *)
  Lemma cells_poison_access T l :
    cells l 1 (replicate (ty_size T) #☠) ∗
    fills l 1 (replicate (ty_size T) false) ⊢ access T l Uninit 1.
  Proof.
    iIntros "[Hl $]". iExists _. iFrame. by rewrite /= length_replicate.
  Qed.

  (** [alloc]: [.None], or an address with the whole access to its empty
      cell and the whole right to free it. *)
  Lemma alloc_spec T tid E :
    ↑histN ⊆ E →
    {{{ heap }}}
      alloc_cells [ #(ty_size T) ] @ tid; E
    {{{ w, RET w; heap ∗
        (⌜w = #0⌝ ∨ ∃ l, ⌜w = #l⌝ ∗ access T l Uninit 1 ∗ alloc T l 1) }}}.
  Proof.
    iIntros (? Φ) "_ Post". wp_apply (alloc_cells_spec with "[//]"); [done|].
    iIntros (w) "[->|(%l & -> & Hl & Hf & Hb)]"; iApply "Post"; iSplit;
      try done.
    - by iLeft.
    - iRight. iExists l.
      iDestruct (cells_poison_access with "[$Hl $Hf]") as "$". by iFrame.
  Qed.

  (** [alloc_array]: the same for [count] empty cells of [T]. *)
  Lemma alloc_array T tid E (count : nat) :
    ↑histN ⊆ E →
    {{{ heap }}}
      alloc_cells [ #(count * ty_size T)%nat ] @ tid; E
    {{{ w, RET w; heap ∗
        (⌜w = #0⌝ ∨ ∃ l, ⌜w = #l⌝ ∗
          access (array T count) l (Init (replicate count Uninit)) 1 ∗
          alloc (array T count) l 1) }}}.
  Proof.
    iIntros (? Φ) "H Post".
    iApply (alloc_spec (array T count) with "H"); [done|].
    iIntros "!>" (w) "[Hh [->|(%l & -> & Hl & Hb)]]"; iApply "Post";
      iFrame "Hh".
    - by iLeft.
    - iRight. iExists l. rewrite spread. by iFrame.
  Qed.

  (** A free of a cell with any content. What the cell held is dropped. *)
  Lemma free_any T tid E l (c : content T) :
    ↑histN ⊆ E →
    {{{ heap ∗ access T l c 1 ∗ alloc T l 1 }}}
      delete [ #(ty_size T); #l ] @ tid; E
    {{{ RET #☠; heap }}}.
  Proof.
    iIntros (? Φ) "(_ & [(%ws & Hl & Hc) _] & Hb) Post".
    iDestruct (content_rep_size with "Hc") as %Hlen. rewrite /alloc -Hlen.
    wp_apply (delete_spec with "[$Hl $Hb]"); [done..|]. iIntros "_".
    by iApply "Post".
  Qed.

  (** [free]: the whole access to an empty cell, and the whole right. *)
  Lemma free T tid E l :
    ↑histN ⊆ E →
    {{{ heap ∗ access T l Uninit 1 ∗ alloc T l 1 }}}
      delete [ #(ty_size T); #l ] @ tid; E
    {{{ RET #☠; heap }}}.
  Proof. apply free_any. Qed.

  (** [free_array]: the same for an array of empty cells. *)
  Lemma free_array T tid E n l :
    ↑histN ⊆ E →
    {{{ heap ∗ access (array T n) l (Init (replicate n Uninit)) 1 ∗
        alloc (array T n) l 1 }}}
      delete [ #(n * ty_size T)%nat; #l ] @ tid; E
    {{{ RET #☠; heap }}}.
  Proof. intros. apply (free_any (array T n)). done. Qed.

  (** [move_array]: [n] elements moved to empty cells. The values go with
      their tokens, and the source is left empty. *)
  Lemma move_array T tid E n src dst (cs : list (content T)) :
    ↑histN ⊆ E →
    {{{ access (array T n) src (Init cs) 1 ∗
        access (array T n) dst (Init (replicate n Uninit)) 1 }}}
      copy [ #dst; #src; #(n * ty_size T)%nat ] @ tid; E
    {{{ RET #☠;
        access (array T n) src (Init (replicate n Uninit)) 1 ∗
        access (array T n) dst (Init cs) 1 }}}.
  Proof.
    iIntros (? Φ) "[[(%ws & Hs & Hc) Hfs] [(%ws' & Hd & Hc') Hfd]] Post".
    iDestruct (ty_rep_size with "Hc") as %Hlen.
    iDestruct (ty_rep_size with "Hc'") as %Hlen'.
    iDestruct (ty_fill_size with "Hc") as %Hfill.
    iDestruct (ty_fill_size with "Hc'") as %Hfill'. simpl in *.
    rewrite -Hlen. iApply wp_fupd.
    wp_apply (copy_spec with "[$Hs $Hd]"); [done|congruence|].
    iIntros "[Hs Hd]".
    iMod (fills_update _ _ (array_fill T cs) with "Hfd") as "Hfd";
      [congruence|].
    iMod (fills_update _ _ (replicate (n * ty_size T) false) with "Hfs")
      as "Hfs"; [by rewrite length_replicate|].
    iModIntro. iApply "Post". iSplitL "Hs Hfs".
    - iApply spread. iFrame "Hfs". iExists ws. by iFrame.
    - iFrame "Hfd". iExists ws. iFrame.
  Qed.

  (** [resize_array]: the array at another count. When the allocator
      refuses, nothing changed. Else the elements that fit are in the new
      block, with their tokens, before empty cells, and the old block is
      freed. What does not fit is dropped. *)
  Lemma resize_array T tid E n l (cs : list (content T)) (count : nat) :
    ↑histN ⊆ E →
    {{{ heap ∗ access (array T n) l (Init cs) 1 ∗ alloc (array T n) l 1 }}}
      resize [ #l; #(n * ty_size T)%nat; #(count * ty_size T)%nat;
               #((n `min` count) * ty_size T)%nat ] @ tid; E
    {{{ w, RET w; heap ∗
        ((⌜w = #0⌝ ∗
          access (array T n) l (Init cs) 1 ∗ alloc (array T n) l 1) ∨
         (∃ to : loc, ⌜w = #to⌝ ∗
          access (array T count) to
            (Init (take count cs ++ replicate (count - n) Uninit)) 1 ∗
          alloc (array T count) to 1)) }}}.
  Proof.
    iIntros (? Φ) "(_ & Hl & Hb) Post". wp_lam. wp_nd_int z. wp_op.
    case_bool_decide; wp_if.
    { iApply "Post". iSplit; [done|]. iLeft. by iFrame. }
    iDestruct (array_len with "Hl") as %Hn.
    wp_apply (new_spec with "[//]"); [done|].
    iIntros (to) "(Hto & Hfto & Hbto)". wp_let.
    iDestruct (cells_poison_access (array T count) with "[$Hto $Hfto]")
      as "Hto".
    set (m := (n `min` count)%nat).
    rewrite spread. iDestruct (cut _ _ _ _ _ m with "Hto") as "[Hto Hrest]";
      [lia|].
    iDestruct (cut _ _ _ _ _ m with "Hl") as "[Hl Hlrest]"; [lia|].
    rewrite !at_offset_0.
    rewrite take_replicate drop_replicate Nat.min_l; [|lia].
    wp_apply (move_array with "[$Hl $Hto]"); [done|]. iIntros "[Hl Hto]".
    wp_seq.
    iDestruct (mend _ n _ _ _ _ m with "[Hl $Hlrest]") as "Hl"; [lia| |].
    { by rewrite at_offset_0. }
    wp_apply (free_any (array T n) with "[$Hl $Hb]"); [done..|].
    iIntros "_". wp_seq. iApply "Post". iSplit; [done|]. iRight.
    iExists to. iSplit; [done|]. iFrame "Hbto".
    iDestruct (mend _ count _ _ _ _ m with "[Hto $Hrest]") as "Hto"; [lia| |].
    { by rewrite at_offset_0. }
    iApply (array_eq with "Hto"); [done|]. f_equal.
    - subst m. destruct (Nat.min_spec n count) as [[? ->]|[? ->]]; [|done].
      rewrite !take_ge //; lia.
    - f_equal. lia.
  Qed.

  (** [leak]: the right to free is given up, and the block stays for
      ever. *)
  Lemma leak T l q : alloc T l q ⊢ True.
  Proof. by iIntros "_". Qed.

  (** The right to free is cut by part, as an access is. Only the whole
      frees. *)
  Global Instance alloc_fractional T l : Fractional (alloc T l).
  Proof. intros p q. apply block_fractional. Qed.

  Lemma alloc_split_join T l p q :
    alloc T l (p + q) ⊣⊢ alloc T l p ∗ alloc T l q.
  Proof. apply alloc_fractional. Qed.

  (** [split_alloc] and [join_alloc]. *)
  Lemma split_alloc T l p q : alloc T l (p + q) ⊢ alloc T l p ∗ alloc T l q.
  Proof. by rewrite alloc_split_join. Qed.

  Lemma join_alloc T l p q : alloc T l p ∗ alloc T l q ⊢ alloc T l (p + q).
  Proof. by rewrite alloc_split_join. Qed.

  (** A part of the right to free is a piece of the whole and nothing
      more: no instruction asks it. What it says is that nobody else holds
      the whole, so the block is not freed while the part is held. *)
  Lemma alloc_bounded T l q :
    (0 < ty_size T)%nat → alloc T l q ⊢ ⌜(q ≤ 1)%Qp⌝.
  Proof. apply block_bounded. Qed.

  Lemma alloc_whole_alone T l q :
    (0 < ty_size T)%nat → alloc T l 1 -∗ alloc T l q -∗ False.
  Proof.
    iIntros (?) "H1 H2". iCombine "H1 H2" as "H".
    iDestruct (alloc_bounded with "H") as %Hle; [done|].
    by apply Qp.not_add_le_l in Hle.
  Qed.
End heap.
