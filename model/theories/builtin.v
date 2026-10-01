(** The three forms of memory that the checkers have built in: the cell of
    a local, the address of a field, and the cut of the access to a record
    by field, with its mend. *)

From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Export access heap.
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
      the frame mark. The first value is a write. *)
  Lemma local_begin T tid E :
    ↑histN ⊆ E →
    {{{ True }}}
      new [ #(ty_size T) ] @ tid; E
    {{{ l, RET #l; access T l Uninit 1 ∗ frame T l }}}.
  Proof.
    iIntros (? Φ) "_ Post". wp_apply (new_spec with "[//]"); [done|].
    iIntros (l) "(Hl & Hf & Hb)". iApply "Post".
    iDestruct (cells_poison_access with "[$Hl $Hf]") as "$". iFrame.
  Qed.

  (** The end of the cell takes the access back, whole, with the frame
      mark. The checker asks a content that is empty or of class [*]; the
      machine frees the cell whatever it holds. *)
  Lemma local_end T tid E l (c : content T) :
    ↑histN ⊆ E →
    {{{ access T l c 1 ∗ frame T l }}}
      delete [ #(ty_size T); #l ] @ tid; E
    {{{ RET #☠; True }}}.
  Proof.
    iIntros (? Φ) "[Hl Hb] Post".
    iApply (free_any with "[$Hl Hb]"); [done| |].
    { rewrite /heap /alloc /frame. by iFrame. }
    iIntros "!> _". by iApply "Post".
  Qed.

  (** * The address of a field *)

  (** The field at the offset [o] of the record at [l]. *)
  Definition at_field l o : loc := l >> o.

  (** It is an addition and touches no cell. *)
  Lemma field tid E l o :
    ↑histN ⊆ E →
    {{{ True }}} #l +ₗ #o @ tid; E {{{ RET #(at_field l o); True }}}.
  Proof. apply offset_spec. Qed.

  (** * Cutting the access to a record by field, and mending it *)

  Lemma record_nil l (c : content (record [])) q :
    access (record []) l c q ⊣⊢ True.
  Proof.
    iSplit; [by auto|]. iIntros "_". rewrite /access /owned.
    iSplitL; [|by destruct c; rewrite /= fills_nil].
    iExists []. rewrite cells_nil. by destruct c.
  Qed.

  Lemma record_cons T Ts l v vs q :
    access (record (T :: Ts)) l (Init (v, vs)) q ⊣⊢
    access T l (Init v) q ∗ access (record Ts) (l >> ty_size T) (Init vs) q.
  Proof.
    rewrite /access.
    by rewrite -(owned_split l q (ty_rep T v q) (fields_rep Ts vs q) _ _
      (ty_size T)); [|apply ty_rep_size|apply ty_fill_size].
  Qed.

  Lemma record_uninit_cons T Ts l q :
    access (record (T :: Ts)) l Uninit q ⊣⊢
    access T l Uninit q ∗ access (record Ts) (l >> ty_size T) Uninit q.
  Proof. rewrite /access /=. apply uninit_split. Qed.

  Lemma record_cut_from Ts os o l (vs : fields Ts) q :
    tiles o Ts os →
    access (record Ts) (l >> o) (Init vs) q ⊣⊢
    accesses Ts os l (inits Ts vs) q.
  Proof.
    revert os o vs. induction Ts as [|T Ts IH]; intros [|o' os] o vs; simpl;
      try done.
    - intros _. apply record_nil.
    - intros [-> Hos]. destruct vs as [v vs].
      by rewrite record_cons shift_lblock_assoc IH.
  Qed.

  Lemma record_uninit_cut_from Ts os o l q :
    tiles o Ts os →
    access (record Ts) (l >> o) Uninit q ⊣⊢ accesses Ts os l (uninits Ts) q.
  Proof.
    revert os o. induction Ts as [|T Ts IH]; intros [|o' os] o; simpl;
      try done.
    - intros _. apply record_nil.
    - intros [-> Hos].
      by rewrite record_uninit_cons shift_lblock_assoc IH.
  Qed.

  (** The access to a record is one access for each field, at the offset
      of the field and at the same part. Left to right it is the cut, and
      right to left the mend. The offsets are the layout, and it has to
      tile the record. *)
  Lemma record_cut_mend Ts os l (vs : fields Ts) q :
    tiles 0 Ts os →
    access (record Ts) l (Init vs) q ⊣⊢ accesses Ts os l (inits Ts vs) q.
  Proof.
    intros. by rewrite -(record_cut_from Ts os O) // shift_lblock_0.
  Qed.

  (** An empty record is cut into empty fields and mended from them. *)
  Lemma record_uninit_cut_mend Ts os l q :
    tiles 0 Ts os →
    access (record Ts) l Uninit q ⊣⊢ accesses Ts os l (uninits Ts) q.
  Proof.
    intros. by rewrite -(record_uninit_cut_from Ts os O) // shift_lblock_0.
  Qed.

  (** * A token inside a content *)

  (** A field of a token with a part comes out of the cut at its part
      scaled by the part of the cell, at any part of the cell. *)
  Lemma token_out (P : Qp → vProp) `{!∀ q, Timeless (P q)} p l q :
    access (token P p) l (Init ()) q ⊣⊢ P (q * p)%Qp.
  Proof.
    rewrite /access /owned /= fills_nil. iSplit.
    - iIntros "[(%ws & _ & _ & $) _]".
    - iIntros "H". iSplit; [|done]. iExists []. rewrite cells_nil. by iFrame.
  Qed.

  (** An [Access] inside a content. *)
  Lemma access_token_out T l' (c : content T) p l q :
    access (access_token T l' c p) l (Init ()) q ⊣⊢ access T l' c (q * p).
  Proof. apply token_out. Qed.

  (** An [Alloc] inside a content. *)
  Lemma alloc_token_out T l' p l q :
    access (alloc_token T l' p) l (Init ()) q ⊣⊢ alloc T l' (q * p).
  Proof. apply token_out. Qed.

  (** A token with no part comes out as itself, and only when the access
      is whole: below 1 there is no such access. *)
  Lemma whole_token_out (P : vProp) `{!Timeless P} l q :
    access (whole_token P) l (Init ()) q ⊣⊢ ⌜q = 1%Qp⌝ ∗ P.
  Proof.
    rewrite /access /owned /= fills_nil. iSplit.
    - iIntros "[(%ws & _ & _ & $) _]".
    - iIntros "H". iSplit; [|done]. iExists []. rewrite cells_nil. by iFrame.
  Qed.

  (** An access is cut by part when its content is. So a content that
      holds an [Access] or an [Alloc] is cut by part. *)
  Global Instance access_fractional T l (c : content T) :
    Splits T → Fractional (access T l c).
  Proof. intros ? p q. by apply split_join_part. Qed.

  Global Instance access_token_splits T l (c : content T) p :
    Splits T → Splits (access_token T l c p).
  Proof. intros. apply token_splits, _. Qed.

  Global Instance alloc_token_splits T l p : Splits (alloc_token T l p).
  Proof. apply token_splits, _. Qed.

  (** * What a cell does not keep *)

  (** An erased field is in the content and in no cell. So the mend names
      any value for it, at any part: the cell does not say which. *)
  Lemma erased_any (A : Type) l (a a' : A) q :
    access (erased A) l (Init a) q ⊣⊢ access (erased A) l (Init a') q.
  Proof. done. Qed.
End builtin.
