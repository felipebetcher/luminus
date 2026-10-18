(** The allocator of [std/memory.lus]: [alloc], [alloc_array],
    [resize_array], [free], [free_array], [move_array] and [leak], and the
    part of an [Alloc].

    An [Option] or a [Result] whose cases hold one address and tokens is
    one word: the zero for the case with no address. *)

From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Export access instructions.
From iris.prelude Require Import options.

Section heap.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (T : type Σ) (l : loc) (q : Qp) (ws : list val) (n i : nat).
  Local Typeclasses Transparent access owned alloc heap.

  (** The alignment of a type is a number an allocation takes. *)
  Lemma align_range T : (0 < Z.of_nat (ty_align T) < 2 ^ 64)%Z.
  Proof.
    pose proof (is_align_pos _ (ty_align_ok T)).
    pose proof (is_align_bound _ (ty_align_ok T)). lia.
  Qed.

  (** A block made at the alignment of [T], with room for a cell of [T],
      is at an address that has the facts of [T]. *)
  Lemma placed_at_alloc T l :
    (0 < addr l ∧ addr l + ty_size T < 2 ^ 64)%Z ∧
    (Z.of_nat (ty_align T) | addr l)%Z → placed_at T l.
  Proof. intros [? ?%aligned_divide]. by split. Qed.

  (** A new block is an access to an empty cell, whole: its marks are set
      to those of an empty content, and it takes the levels its type
      asks. *)
  Lemma cells_poison_access T l :
    placed_at T l →
    cells l 1 (replicate (ty_size T) #☠) ∗
    fills l 1 (replicate (ty_size T) 0%nat) ∗ rests l (ty_size T) ⊢
    |==> access T l Uninit 1.
  Proof.
    iIntros (?) "(Hl & Hf & Hg)". iSplitR; [done|].
    iMod (fills_update _ _ (ty_empty T) with "Hf") as "$".
    { by rewrite length_replicate ty_empty_size. }
    rewrite -{2}(ty_heights_size T) rests_towers. iFrame "Hg".
    iModIntro. iExists _. iFrame. by rewrite /= length_replicate.
  Qed.

  (** [alloc]: [.None], or an address with the whole access to its empty
      cell and the whole right to free it. The block is at the alignment
      of [T]. *)
  Lemma alloc_spec T tid E :
    ↑histN ⊆ E →
    {{{ heap }}}
      alloc_cells (ty_align T) [ #(ty_size T) ] @ tid; E
    {{{ w, RET w; heap ∗
        (⌜w = #0⌝ ∨ ∃ l, ⌜w = #l⌝ ∗ access T l Uninit 1 ∗ alloc T l 1) }}}.
  Proof.
    iIntros (? Φ) "_ Post". iApply wp_fupd.
    wp_apply (alloc_cells_spec with "[//]"); [done|apply align_range|].
    iIntros (w) "[->|(%l & -> & %Hp & Hl & Hf & Hg & Hb)]".
    - iApply "Post". iSplitR; [done|]. by iLeft.
    - iMod (cells_poison_access with "[$Hl $Hf $Hg]") as "Hl";
        [by apply placed_at_alloc|].
      iModIntro. iApply "Post". iSplitR; [done|]. iRight. iExists l.
      by iFrame.
  Qed.

  (** [alloc_array]: the same for [count] empty cells of [T]. *)
  Lemma alloc_array T tid E (count : nat) :
    ↑histN ⊆ E →
    {{{ heap }}}
      alloc_cells (ty_align T) [ #(count * ty_size T)%nat ] @ tid; E
    {{{ w, RET w; heap ∗
        (⌜w = #0⌝ ∨ ∃ l, ⌜w = #l⌝ ∗
          access (array T count) l (Init (replicate count Uninit)) 1 ∗
          alloc (array T count) l 1) }}}.
  Proof.
    iIntros (? Φ) "H Post". iApply wp_fupd.
    iApply (alloc_spec (array T count) with "H"); [done|].
    iIntros "!>" (w) "[Hh [->|(%l & -> & Hl & Hb)]]".
    - iApply "Post". iFrame "Hh". by iLeft.
    - iMod (spread with "Hl") as "Hl". iModIntro. iApply "Post".
      iFrame "Hh". iRight. iExists l. by iFrame.
  Qed.

  (** A free of a cell with any content. What the cell held is dropped. *)
  Lemma free_any T tid E l (c : content T) :
    ↑histN ⊆ E →
    {{{ heap ∗ access T l c 1 ∗ alloc T l 1 }}}
      delete [ #(ty_size T); #l ] @ tid; E
    {{{ RET #☠; heap }}}.
  Proof.
    iIntros (? Φ) "(_ & [_ [(%ws & Hl & Hc) _]] & Hb) Post".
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

  (** [free_libc]: C's [free], of memory that C gave with an
      [Alloc(at, libc)]. The machine has one allocator, so an [Alloc] of
      [libc] is read as one of [heap], and the step is the step of [free].
      It takes no [Heap]. *)
  Lemma free_libc T tid E l :
    ↑histN ⊆ E →
    {{{ access T l Uninit 1 ∗ alloc T l 1 }}}
      delete [ #(ty_size T); #l ] @ tid; E
    {{{ RET #☠; True }}}.
  Proof.
    iIntros (? Φ) "[Ha Hb] Post".
    iApply (free with "[$Ha $Hb]"); [done|]. iIntros "!> _". by iApply "Post".
  Qed.

  (** [free_array]: the same for an array of empty cells. *)
  Lemma free_array T tid E n l :
    ↑histN ⊆ E →
    {{{ heap ∗ access (array T n) l (Init (replicate n Uninit)) 1 ∗
        alloc (array T n) l 1 }}}
      delete [ #(n * ty_size T)%nat; #l ] @ tid; E
    {{{ RET #☠; heap }}}.
  Proof. intros. apply (free_any (array T n)). done. Qed.

  (** [move_array]: [count] elements, the whole of an array of [n], moved
      to empty cells. The values go with their tokens and their erased
      part, and the source is left empty. *)
  Lemma move_array T tid E n (count : nat) src dst (cs : list (content T)) :
    ↑histN ⊆ E → count = n →
    {{{ access (array T n) src (Init cs) 1 ∗
        access (array T n) dst (Init (replicate n Uninit)) 1 }}}
      copy [ #dst; #src; #(count * ty_size T)%nat ] @ tid; E
    {{{ RET #☠;
        access (array T n) src (Init (replicate n Uninit)) 1 ∗
        access (array T n) dst (Init cs) 1 }}}.
  Proof.
    iIntros (? -> Φ) "[Hs Hd] Post".
    iDestruct (access_take with "Hs") as (ws) "(Hs & Hc & Hsclose)".
    iDestruct (access_put with "Hd") as (ws') "(Hd & %Hlen' & Hdclose)".
    iDestruct (ty_rep_size with "Hc") as %Hlen. simpl in *.
    rewrite -Hlen. iApply wp_fupd.
    wp_apply (copy_spec with "[$Hs $Hd]"); [done|congruence|].
    iIntros "[Hs Hd]".
    iMod ("Hsclose" with "Hs") as "Hs". iMod (spread with "Hs") as "Hs".
    iMod ("Hdclose" with "Hd Hc") as "Hd".
    iModIntro. iApply "Post". iFrame.
  Qed.

  (** [resize_array]: the array at another count. When the allocator
      refuses, nothing changed. Else the elements that fit are in the new
      block, with their tokens, before empty cells, and the old block is
      freed. The signature asks the cells that do not fit empty; the
      premise is not used: the logic may drop what they hold. *)
  Lemma resize_array T tid E n l (cs : list (content T)) (count : nat) :
    ↑histN ⊆ E → drop count cs = replicate (n - count) Uninit →
    {{{ heap ∗ access (array T n) l (Init cs) 1 ∗ alloc (array T n) l 1 }}}
      resize (ty_align T) [ #l; #(n * ty_size T)%nat; #(count * ty_size T)%nat;
               #((n `min` count) * ty_size T)%nat ] @ tid; E
    {{{ w, RET w; heap ∗
        ((⌜w = #0⌝ ∗
          access (array T n) l (Init cs) 1 ∗ alloc (array T n) l 1) ∨
         (∃ to : loc, ⌜w = #to⌝ ∗
          access (array T count) to
            (Init (take count cs ++ replicate (count - n) Uninit)) 1 ∗
          alloc (array T count) to 1)) }}}.
  Proof.
    iIntros (? _ Φ) "(_ & Hl & Hb) Post". wp_lam. wp_nd_int z. wp_op.
    case_bool_decide; wp_if.
    { iApply "Post". iSplit; [done|]. iLeft. by iFrame. }
    iDestruct (access_array_len with "Hl") as %Hn.
    wp_apply (new_at_spec with "[//]"); [done|apply align_range|].
    iIntros (to) "(%Hp & Hto & Hfto & Hgto & Hbto)". wp_let.
    iMod (cells_poison_access (array T count) with "[$Hto $Hfto $Hgto]")
      as "Hto"; [by apply placed_at_alloc|].
    set (m := (n `min` count)%nat).
    iMod (spread with "Hto") as "Hto".
    iDestruct (cut _ _ _ _ _ m with "Hto") as "[Hto Hrest]"; [lia|].
    iDestruct (cut _ _ _ _ _ m with "Hl") as "[Hl Hlrest]"; [lia|].
    rewrite !at_offset_0.
    rewrite take_replicate drop_replicate Nat.min_l; [|lia].
    wp_apply (move_array with "[$Hl $Hto]"); [done..|]. iIntros "[Hl Hto]".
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

  (** [open_heap] and [close_heap] of [effects.lus]: a [Heap] is opened
      from the [Host] and closed into it. The machine has no effect that
      is seen from outside but its prophecies, so the model gives [Host]
      no reading: the two hold whatever it is. *)
  Lemma open_heap (Host : vProp) : Host ⊢ Host ∗ heap.
  Proof. by iIntros "$". Qed.

  Lemma close_heap (Host : vProp) : Host ∗ heap ⊢ Host.
  Proof. by iIntros "[$ _]". Qed.

  (** The right to free is cut by part, as an access is. Only the whole
      frees. *)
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
