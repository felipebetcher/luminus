(** The tracked moves and the tracked facts of [std/memory.lus] that speak
    of an access alone. A move is an entailment from the tokens taken to
    the tokens given, or an update of ghost state where the whole access
    changes what it says. A fact is an entailment from the tokens into a
    persistent proposition, so the tokens are kept. *)

From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Export types.
From iris.prelude Require Import options.

Section access.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (T : type Σ) (l : loc) (q : Qp) (ws : list val) (n i : nat).
  Local Typeclasses Transparent access owned.

  (** A fact keeps its tokens. *)
  Lemma fact_keeps (P : vProp) (φ : Prop) : (P ⊢ ⌜φ⌝) → P ⊢ P ∗ ⌜φ⌝.
  Proof. iIntros (HP) "H". iDestruct (HP with "H") as %?. by iFrame. Qed.

  (** Two facts in front of two propositions are one fact. *)
  Lemma sep_pure_2 (φ ψ : Prop) (P Q : vProp) :
    (⌜φ⌝ ∗ P) ∗ (⌜ψ⌝ ∗ Q) ⊣⊢ ⌜φ ∧ ψ⌝ ∗ (P ∗ Q).
  Proof.
    iSplit.
    - iIntros "[[%H1 $] [%H2 $]]". by iPureIntro.
    - iIntros "[[%H1 %H2] [$ $]]". by iSplit.
  Qed.

  (** A fact in front of two propositions that are one where it holds. *)
  Lemma pure_sep_iff (φ : Prop) (P Q : vProp) :
    (φ → P ⊣⊢ Q) → ⌜φ⌝ ∗ P ⊣⊢ ⌜φ⌝ ∗ Q.
  Proof.
    intros HPQ. iSplit; iIntros "[%Hφ H]"; iSplit; [done| |done|];
      by rewrite (HPQ Hφ).
  Qed.

  (** An access is at an address that has the three facts of its type. *)
  Lemma access_placed T l (c : content T) q : access T l c q ⊢ ⌜placed_at T l⌝.
  Proof. by iIntros "[$ _]". Qed.

  (** * Addresses inside an array *)

  (** The laws of [at_cell] and [at_offset]. An address is a block and an
      offset, and each of the two adds to the offset. So the laws are
      equations of sums, and none of them needs a bound. *)
  Lemma at_cell_0 T l : at_cell T l 0 = l.
  Proof. by rewrite /at_cell /= shift_lblock_0. Qed.

  (** The range that starts at the first cell of an array is at the
      address of the array. *)
  Lemma at_offset_0 T l : at_offset T l 0 = l.
  Proof. by rewrite /at_offset /= shift_lblock_0. Qed.

  (** A cell of a range of an array is a cell of the array. *)
  Lemma at_cell_at_offset T l from i :
    at_cell T (at_offset T l from) i = at_cell T l (from + i).
  Proof.
    rewrite /at_cell /at_offset shift_lblock_assoc. f_equal. lia.
  Qed.

  (** A range of a range of an array is a range of the array. *)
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

  (** * Empty cells *)

  Lemma owned_proper l q (A B : list val → vProp) bs gs :
    (∀ ws, A ws ⊣⊢ B ws) → owned l q A bs gs ⊣⊢ owned l q B bs gs.
  Proof. intros HAB. rewrite /owned. by setoid_rewrite HAB. Qed.

  Lemma uninit_split l q (n1 n2 : nat) bs1 bs2 gs1 gs2 :
    length bs1 = n1 → length gs1 = n1 →
    owned l q (λ ws, ⌜length ws = (n1 + n2)%nat⌝)%I
      (bs1 ++ bs2) (gs1 ++ gs2) ⊣⊢
    owned l q (λ ws, ⌜length ws = n1⌝)%I bs1 gs1 ∗
    owned (l >> n1) q (λ ws, ⌜length ws = n2⌝)%I bs2 gs2.
  Proof.
    intros Hb Hg.
    rewrite -(owned_split l q (λ ws, ⌜length ws = n1⌝)%I
          (λ ws, ⌜length ws = n2⌝)%I _ _ _ _ n1); [|done|by auto|by auto].
    apply owned_proper. intros ws. iSplit.
    - iIntros (Hlen). iExists (take n1 ws), (drop n1 ws).
      rewrite take_drop length_take length_drop. iPureIntro.
      split; [done|lia].
    - iIntros "(%ws1 & %ws2 & -> & %H1 & %H2)". iPureIntro.
      rewrite length_app. lia.
  Qed.

  (** An access to no cell is nothing but the facts of its address, so it
      is there at every address that has them and at every part. This is
      why the facts below ask a cell. *)
  Lemma access_empty T l q :
    ty_size T = O → placed_at T l → ⊢ access T l Uninit q.
  Proof.
    intros HT ?. rewrite /access /owned /=.
    pose proof (ty_empty_size T) as He. pose proof (ty_heights_size T) as Hh.
    rewrite HT in He Hh. apply nil_length_inv in He, Hh.
    rewrite He Hh /= fills_nil towers_nil. iSplit; [done|]. iSplit; [|done].
    iExists []. by rewrite cells_nil HT.
  Qed.

  (** * [forget] *)

  (** The whole access goes from any content to any content of the same
      words: the marks and the erased part are its own to change. *)
  Lemma access_update T l (c c' : content T) :
    (∀ ws, Forall is_byte_val ws → content_rep T c 1 ws ⊢ content_rep T c' 1 ws) →
    access T l c 1 ⊢ |==> access T l c' 1.
  Proof.
    iIntros (Hc) "[$ [(%ws & Hl & Hc) [Hf Hg]]]".
    iDestruct (cells_bytes with "Hl") as %Hb.
    iDestruct (content_fill_size with "Hc") as %?.
    iDestruct (content_ghost_heights with "Hc") as %?.
    iDestruct (Hc with "Hc") as "Hc"; [done|].
    iDestruct (content_fill_size with "Hc") as %?.
    iDestruct (content_ghost_heights with "Hc") as %?.
    iMod (fills_update _ _ (content_fill T c') with "Hf") as "$";
      [congruence|].
    iMod (towers_update _ _ (content_ghost T c') with "Hg") as "$";
      [congruence|].
    iModIntro. iExists ws. iFrame.
  Qed.

  (** [forget]: the value goes and the cell stays: its words are still
      there, and it is empty. It asks the whole access, as a write does. A
      part below 1 cannot forget: the other parts still say that the cell
      is full. The class [*] of the type is not used: the logic may drop
      what a content holds. *)
  Lemma forget T l (c : content T) :
    Copy T → access T l c 1 ⊢ |==> access T l Uninit 1.
  Proof. intros _. apply access_update. intros ws _. apply content_rep_size. Qed.

  (** * [split_part] *)

  Lemma content_rep_split T (c : content T) ws p q :
    Splits T →
    content_rep T c (p + q) ws ⊣⊢ content_rep T c p ws ∗ content_rep T c q ws.
  Proof.
    intros HT. destruct c as [|v]; simpl.
    - iSplit; [iIntros "#$"|iIntros "[$ _]"].
    - apply HT.
  Qed.

  (** [split_part]: an access whose content is cut by part is two
      accesses to the same content, whose parts sum to its part. *)
  Lemma split_part T l (c : content T) p q :
    Splits T → access T l c (p + q) ⊢ access T l c p ∗ access T l c q.
  Proof.
    iIntros (HT) "[#Hp [(%ws & [H1 H2] & Hc) [[Hf1 Hf2] [Hg1 Hg2]]]]".
    rewrite (content_rep_split _ _ _ _ _ HT).
    iDestruct "Hc" as "[Hc1 Hc2]".
    iSplitL "H1 Hc1 Hf1 Hg1"; iFrame "#∗".
  Qed.

  Lemma split_join_part T l (c : content T) p q :
    Splits T →
    access T l c (p + q) ⊣⊢ access T l c p ∗ access T l c q.
  Proof. intros. iSplit; [by iApply split_part|iApply join_part]. Qed.

  (** An access is cut by part when its content is. *)
  Global Instance access_fractional T l (c : content T) :
    Splits T → Fractional (access T l c).
  Proof. intros ? p q. by apply split_join_part. Qed.

  (** An empty cell holds no token, so it is cut at every type. *)
  Lemma split_part_uninit T l p q :
    access T l Uninit (p + q) ⊢ access T l Uninit p ∗ access T l Uninit q.
  Proof.
    iIntros "[#Hp [(%ws & [H1 H2] & %) [[Hf1 Hf2] [Hg1 Hg2]]]]".
    iSplitL "H1 Hf1 Hg1"; by iFrame "#∗".
  Qed.

  (** * Arrays *)

  (** The length of the content of an array is the length of the array. *)
  Lemma access_array_len T n l (cs : list (content T)) q :
    access (array T n) l (Init cs) q ⊢ ⌜length cs = n⌝.
  Proof. iIntros "[_ [(%ws & _ & % & _) _]]". done. Qed.

  (** [array_len]: the content of an [Array(T, n)] is [n] cells long. It is
      a fact of the type: a value of it is well formed. *)
  Lemma array_len T n (a : ty_car (array T n)) : ty_wf (array T n) a → length a = n.
  Proof. by intros [? _]. Qed.

  (** An empty array is the facts of its address. *)
  Lemma array_nil T l q :
    access (array T 0) l (Init []) q ⊣⊢ ⌜placed_at (array T 0) l⌝.
  Proof.
    iSplit; [by iIntros "[$ _]"|]. iIntros "%".
    rewrite /access /owned /= fills_nil towers_nil.
    iSplit; [done|]. iSplit; [|done]. iExists []. by rewrite cells_nil.
  Qed.

  (** The facts of an array are those of its first cell and of the rest. *)
  Lemma placed_at_array_cons T n l :
    placed_at (array T (S n)) l ↔
    placed_at T l ∧ placed_at (array T n) (l >> ty_size T).
  Proof.
    pose proof (ty_align_size T) as Hd. split.
    - intros Hp. split.
      + apply (placed_at_inner T (array T (S n)) l 0) in Hp;
          [by rewrite shift_lblock_0 in Hp|done|apply Nat.divide_0_r|simpl; lia].
      + apply (placed_at_inner _ (array T (S n))); [done..|simpl; lia].
    - intros [[Hal Hf] Hp].
      apply (placed_at_outer (array T n) _ l (ty_size T)); [exact Hal|apply Hf|done|].
      simpl. lia.
  Qed.

  (** The facts of an empty array hold at the start of any array of [T],
      and one cell of [T] past a cell of [T]. *)
  Lemma placed_at_array_0 T n l : placed_at (array T n) l → placed_at (array T 0) l.
  Proof. rewrite /placed_at /fits_at /=. intros [? ?]. split; [done|lia]. Qed.

  Lemma placed_at_past T l : placed_at T l → placed_at (array T 0) (l >> ty_size T).
  Proof.
    intros. apply (placed_at_inner _ T); [done|apply Nat.divide_refl|exact (ty_align_size T)|].
    simpl. lia.
  Qed.

  Lemma array_cons T n l (c : content T) cs q :
    access (array T (S n)) l (Init (c :: cs)) q ⊣⊢
    access T l c q ∗ access (array T n) (l >> ty_size T) (Init cs) q.
  Proof.
    rewrite /access sep_pure_2 placed_at_array_cons.
    apply bi.sep_proper; [done|].
    rewrite -(owned_split l q (content_rep T c q)
      (λ ws, ⌜length cs = n⌝ ∗ array_rep T cs q ws ∗ ⌜Forall is_byte_val ws⌝)%I
      _ _ _ _ (ty_size T));
      [|apply content_rep_size|apply content_fill_size
       |apply content_ghost_size].
    apply owned_proper_bytes. intros ws Hb. simpl. iSplit.
    - iIntros "(%Hlen & (%ws1 & %ws2 & -> & H1 & H2) & _)".
      apply Forall_app in Hb as [_ Hb2].
      iExists ws1, ws2. iSplit; [done|]. iFrame "H1".
      iSplit; [iPureIntro; simpl in Hlen; lia|]. iSplitL "H2"; [done|by iPureIntro].
    - iIntros "(%ws1 & %ws2 & -> & H1 & <- & H2 & _)". iSplit; [done|].
      iSplitL; [|by iPureIntro]. iExists ws1, ws2. by iFrame.
  Qed.

  (** [spread]: an array that is empty as a whole is spelled as its cells,
      each empty. The two are two contents, so two parts of one array must
      not spell it two ways: the move asks the whole access. *)
  Lemma spread T n l :
    access (array T n) l Uninit 1 ⊢
    |==> access (array T n) l (Init (replicate n Uninit)) 1.
  Proof.
    apply access_update. intros ws Hb. simpl. iIntros (Hlen).
    rewrite length_replicate. iSplit; [done|]. iSplit; [|done].
    by iApply array_rep_uninit.
  Qed.

  (** [gather]: the other way. *)
  Lemma gather T n l :
    access (array T n) l (Init (replicate n Uninit)) 1 ⊢
    |==> access (array T n) l Uninit 1.
  Proof.
    apply access_update. intros ws _.
    apply (content_rep_size (array T n) (Init (replicate n Uninit))).
  Qed.

  (** [as_cell] and [as_array]: an array of one cell is that cell. *)
  Lemma as_cell_array T l (c : content T) q :
    access (array T 1) l (Init [c]) q ⊣⊢ access T (at_cell T l 0) c q.
  Proof.
    rewrite array_cons array_nil /at_cell /= shift_lblock_0. iSplit.
    - iIntros "[$ _]".
    - iIntros "H". iDestruct (access_placed with "H") as %Hp. iFrame.
      iPureIntro. by apply placed_at_past.
  Qed.

  Lemma as_cell T l (c : content T) q :
    access (array T 1) l (Init [c]) q ⊢ access T (at_cell T l 0) c q.
  Proof. by rewrite as_cell_array. Qed.

  Lemma as_array T l (c : content T) q :
    access T (at_cell T l 0) c q ⊢ access (array T 1) l (Init [c]) q.
  Proof. by rewrite as_cell_array. Qed.

  (** [cut] and [mend]: an array is two ranges side by side. *)
  Lemma array_app T l (cs1 cs2 : list (content T)) q :
    access (array T (length cs1 + length cs2)) l (Init (cs1 ++ cs2)) q ⊣⊢
    access (array T (length cs1)) l (Init cs1) q ∗
    access (array T (length cs2)) (at_offset T l (length cs1)) (Init cs2) q.
  Proof.
    revert l. induction cs1 as [|c cs1 IH]; intros l; simpl.
    - rewrite array_nil /at_offset /= shift_lblock_0. iSplit.
      + iIntros "H". iDestruct (access_placed with "H") as %Hp. iFrame.
        iPureIntro. by eapply placed_at_array_0.
      + iIntros "[_ $]".
    - rewrite !array_cons IH -assoc /at_offset shift_lblock_assoc. done.
  Qed.

  Lemma array_eq T n m l (cs cs' : list (content T)) q :
    n = m → cs = cs' →
    access (array T n) l (Init cs) q ⊢ access (array T m) l (Init cs') q.
  Proof. by intros -> ->. Qed.

  Lemma cut T n l (cs : list (content T)) q k :
    (k ≤ n)%nat →
    access (array T n) l (Init cs) q ⊢
    access (array T k) (at_offset T l 0) (Init (take k cs)) q ∗
    access (array T (n - k)) (at_offset T l k) (Init (drop k cs)) q.
  Proof.
    iIntros (?) "H". iDestruct (access_array_len with "H") as %Hn.
    iDestruct (array_eq _ _ (length (take k cs) + length (drop k cs)) _ _
      (take k cs ++ drop k cs) with "H") as "H".
    { rewrite length_take length_drop. lia. }
    { by rewrite take_drop. }
    assert (length (take k cs) = k) as Hk by (rewrite length_take; lia).
    rewrite array_app Hk /at_offset /= shift_lblock_0.
    iDestruct "H" as "[H1 H2]". iSplitL "H1".
    - by iApply (array_eq with "H1").
    - iApply (array_eq with "H2"); [rewrite length_drop; lia|done].
  Qed.

  Lemma mend T n l (front back : list (content T)) q k :
    (k ≤ n)%nat →
    access (array T k) (at_offset T l 0) (Init front) q ∗
    access (array T (n - k)) (at_offset T l k) (Init back) q ⊢
    access (array T n) l (Init (front ++ back)) q.
  Proof.
    iIntros (?) "[H1 H2]". iDestruct (access_array_len with "H1") as %Hk.
    iDestruct (access_array_len with "H2") as %Hn.
    iApply (array_eq _ (length front + length back)); [lia|done|].
    rewrite array_app Hk Hn /at_offset /= shift_lblock_0. iFrame.
  Qed.

  (** [size(Array(T, n))] is above zero exactly when [n] and [size(T)]
      are. The facts of a cell are stated of an array by this. *)
  Lemma array_sized T n :
    (0 < ty_size (array T n))%nat ↔ (0 < n)%nat ∧ (0 < ty_size T)%nat.
  Proof. simpl. nia. Qed.

  (** A piece of an array is spelled one way whatever cuts made it. The
      piece of [count] cells from [from] is at [at_offset(at, from)] with
      the content [take(count, drop(from, cells))]. Put back with the
      content [r], it gives the array with that range changed. This is
      [cut] twice and [mend] twice, with the law of a range of a range. *)
  Lemma piece T n l (cs : list (content T)) q from count :
    (from + count ≤ n)%nat →
    access (array T n) l (Init cs) q ⊢
    access (array T count) (at_offset T l from)
      (Init (take count (drop from cs))) q ∗
    (∀ r, access (array T count) (at_offset T l from) (Init r) q -∗
      access (array T n) l
        (Init (take from cs ++ r ++ drop (from + count) cs)) q).
  Proof.
    iIntros (?) "H".
    iDestruct (cut _ _ _ _ _ from with "H") as "[Hfront H]"; [lia|].
    iDestruct (cut _ _ _ _ _ count with "H") as "[Hmid Hback]"; [lia|].
    rewrite !at_offset_at_offset Nat.add_0_r drop_drop. iFrame "Hmid".
    iIntros (r) "Hmid". iApply (mend _ n _ _ _ _ from); [lia|].
    iFrame "Hfront". iApply (mend _ (n - from) _ _ _ _ count); [lia|].
    rewrite !at_offset_at_offset Nat.add_0_r. iFrame.
  Qed.

  (** Mended as it was cut, the piece gives the content of the array. *)
  Lemma piece_same {A} (cs : list A) from count :
    take from cs ++ take count (drop from cs) ++ drop (from + count) cs = cs.
  Proof. by rewrite -drop_drop !take_drop. Qed.

  (** One cell [i] of an array is at [at_cell(at, i)] with the content
      [content_at(cells, i)], and put back with the content [c'] it gives
      [update(cells, i, c')]. This is the piece of one cell, [as_cell] and
      [as_array], with the law of a cell of a range. *)
  Lemma cell_piece T n l (cs : list (content T)) q i c :
    (i < n)%nat → cs !! i = Some c →
    access (array T n) l (Init cs) q ⊢
    access T (at_cell T l i) c q ∗
    (∀ c', access T (at_cell T l i) c' q -∗
      access (array T n) l (Init (<[i := c']> cs)) q).
  Proof.
    iIntros (? Hi) "H".
    iDestruct (piece _ _ _ _ _ i 1 with "H") as "[Hi Hclose]"; [lia|].
    rewrite (drop_S _ _ _ Hi) /= take_0 as_cell at_cell_at_offset Nat.add_0_r.
    iFrame "Hi". iIntros (c') "Hi".
    iDestruct ("Hclose" $! [c'] with "[Hi]") as "H".
    { iApply as_array. by rewrite at_cell_at_offset Nat.add_0_r. }
    rewrite insert_take_drop; [|by eapply lookup_lt_Some].
    by rewrite Nat.add_1_r.
  Qed.

  (** One element of an array, taken as a cell and put back with any
      content. The reads and the writes at an index stand on this. *)
  Lemma array_acc T n l (cs : list (content T)) q i c :
    cs !! i = Some c →
    access (array T n) l (Init cs) q ⊢
    access T (at_cell T l i) c q ∗
    (∀ c', access T (at_cell T l i) c' q -∗
      access (array T n) l (Init (<[i := c']> cs)) q).
  Proof.
    iIntros (Hi) "H". iDestruct (access_array_len with "H") as %<-.
    iInduction cs as [|c0 cs IH] forall (l i Hi); [done|].
    rewrite array_cons. iDestruct "H" as "[H0 H]". destruct i as [|i]; simpl.
    - simplify_eq/=. rewrite /at_cell /= shift_lblock_0. iFrame "H0".
      iIntros (c') "H0". rewrite array_cons. iFrame.
    - iDestruct ("IH" with "[//] H") as "[Hi Hclose]".
      rewrite /at_cell shift_lblock_assoc. iFrame "Hi".
      iIntros (c') "Hi". rewrite array_cons. iFrame "H0".
      by iApply "Hclose".
  Qed.

  (** [forget_at]: one element of an array forgotten. *)
  Lemma forget_at T n l (cs : list (content T)) i :
    Copy T → (i < n)%nat →
    access (array T n) l (Init cs) 1 ⊢
    |==> access (array T n) l (Init (<[i := Uninit]> cs)) 1.
  Proof.
    iIntros (? Hi) "H". iDestruct (access_array_len with "H") as %Hn.
    destruct (lookup_lt_is_Some_2 cs i) as [c Hc]; [lia|].
    iDestruct (array_acc with "H") as "[Hi Hclose]"; [done|].
    iMod (forget with "Hi") as "Hi". iModIntro. by iApply "Hclose".
  Qed.

  (** * The facts *)

  (** [bounded]: the part of an access to a cell is at most 1. *)
  Lemma bounded T l (c : content T) q :
    (0 < ty_size T)%nat → access T l c q ⊢ ⌜(q ≤ 1)%Qp⌝.
  Proof.
    iIntros (?) "[_ [(%ws & Hl & Hc) _]]".
    iDestruct (content_rep_size with "Hc") as %?.
    destruct ws as [|w ws]; [simpl in *; lia|].
    rewrite cells_cons. iDestruct "Hl" as "[Hl _]".
    iApply (cell_bounded with "Hl").
  Qed.

  (** No part bounds an access to no cell: an empty array is there at
      every part, at an address that has the facts of its type. So
      [bounded] asks a cell. *)
  Lemma unbounded_empty T l q :
    placed_at (array T 0) l → ⊢ access (array T 0) l (Init []) q.
  Proof. intros. by iApply array_nil. Qed.

  (** Two runs of cells are apart when no cell is in both. *)
  Definition apart_cells l1 (n1 : nat) l2 (n2 : nat) : Prop :=
    ∀ i j : nat, (i < n1)%nat → (j < n2)%nat → l1 >> i ≠ l2 >> j.

  (** Two accesses whose parts sum above 1 share no cell, whatever their
      types. *)
  Lemma apart_any T1 T2 l1 l2 (c1 : content T1) (c2 : content T2) q1 q2 :
    (1 < q1 + q2)%Qp →
    access T1 l1 c1 q1 -∗ access T2 l2 c2 q2 -∗
    ⌜apart_cells l1 (ty_size T1) l2 (ty_size T2)⌝.
  Proof.
    iIntros (Hq) "[_ [(%ws1 & H1 & Hc1) _]] [_ [(%ws2 & H2 & Hc2) _]]".
    iDestruct (content_rep_size with "Hc1") as %Hn1.
    iDestruct (content_rep_size with "Hc2") as %Hn2.
    iIntros (i j Hi Hj Heq).
    destruct (lookup_lt_is_Some_2 ws1 i) as [w1 Hw1]; [lia|].
    destruct (lookup_lt_is_Some_2 ws2 j) as [w2 Hw2]; [lia|].
    rewrite (cells_lookup _ _ ws1 i) // (cells_lookup _ _ ws2 j) // Heq.
    iDestruct (cell_bounded_2 with "H1 H2") as %Hle.
    by apply Qp.lt_nge in Hq.
  Qed.

  (** [apart]: two accesses to cells of one type whose parts sum above 1
      are at two addresses. *)
  Lemma apart T l1 l2 (c1 c2 : content T) q1 q2 :
    (1 < q1 + q2)%Qp → (0 < ty_size T)%nat →
    access T l1 c1 q1 -∗ access T l2 c2 q2 -∗ ⌜l1 ≠ l2⌝.
  Proof.
    iIntros (??) "H1 H2". iDestruct (apart_any with "H1 H2") as %Ha; [done|].
    iPureIntro. intros ->. by apply (Ha O O).
  Qed.

  (** [apart_ranges]: two accesses to two ranges of one array, of [m]
      elements from [i] and of [k] elements from [j], whose parts sum above
      1, are on ranges that do not meet: where the second starts before the
      first ends, it ends where the first starts or before. *)
  Lemma apart_ranges T l i m j k
      (c1 : content (array T m)) (c2 : content (array T k)) q1 q2 :
    (1 < q1 + q2)%Qp → (0 < m)%nat → (0 < k)%nat → (0 < ty_size T)%nat →
    access (array T m) (at_offset T l i) c1 q1 -∗
    access (array T k) (at_offset T l j) c2 q2 -∗
    ⌜(j < i + m)%nat → (j + k ≤ i)%nat⌝.
  Proof.
    iIntros (????) "H1 H2".
    iDestruct (apart_any with "H1 H2") as %Ha; [done|].
    iPureIntro. intros ?.
    destruct (decide (j + k ≤ i)%nat) as [|?]; [done|].
    exfalso. simpl in Ha. rewrite /at_offset in Ha.
    (* The element [e] is in both ranges. *)
    set (e := (i `max` j)%nat).
    apply (Ha ((e - i) * ty_size T) ((e - j) * ty_size T))%nat; [nia..|].
    rewrite !shift_lblock_assoc. f_equal. nia.
  Qed.

  (** [agree]: two accesses at one address hold the same content, at every
      type that takes a cell. The words of the cells say the fields in the
      program, the marks say which cells are full and how an empty array is
      spelled, and the erased part says the erased fields. Each is held by
      part, and two parts of one thing agree. *)
  Lemma agree T l (c1 c2 : content T) q1 q2 :
    (0 < ty_size T)%nat →
    access T l c1 q1 -∗ access T l c2 q2 -∗ ⌜c1 = c2⌝.
  Proof.
    iIntros (?) "[_ [(%ws1 & H1 & Hc1) [Hf1 Hg1]]] [_ [(%ws2 & H2 & Hc2) [Hf2 Hg2]]]".
    iDestruct (content_rep_size with "Hc1") as %?.
    iDestruct (content_rep_size with "Hc2") as %?.
    iDestruct (cells_agree with "H1 H2") as %<-; [congruence|].
    iDestruct (content_fill_size with "Hc1") as %?.
    iDestruct (content_fill_size with "Hc2") as %?.
    iDestruct (fills_agree with "Hf1 Hf2") as %Hf; [congruence|].
    iDestruct (content_ghost_heights with "Hc1") as %?.
    iDestruct (content_ghost_heights with "Hc2") as %?.
    iDestruct (towers_agree with "Hg1 Hg2") as %Hg; [congruence|].
    iDestruct (content_agree with "Hc1 Hc2") as %Ha. iPureIntro.
    apply Ha; [done..|lia].
  Qed.

  (** No access to no cell agrees with another: an erased value alone, in
      a cell of its own, is named at will. So [agree] asks a cell. *)
  Lemma disagree_empty l (a a' : mem_atom) q :
    access erased_atom l (Init a) q ⊢ access erased_atom l (Init a') q.
  Proof. done. Qed.

  (** Each cell of an access is inside an allocation, and the address of
      an access is not the zero. *)
  Lemma access_in_block T l (c : content T) q :
    access T l c q ⊢
    ⌜#l ≠ #0⌝ ∗ [∗ list] k ∈ seq 0 (ty_size T), in_block (l >> k).
  Proof.
    iIntros "[_ [(%ws & Hl & Hc) _]]". iSplit; [done|].
    iDestruct (content_rep_size with "Hc") as %<-.
    iApply big_sepL_forall. iIntros (k ? [-> ?]%lookup_seq).
    by iApply (cells_in_block with "Hl").
  Qed.

  (** An access to a cell holds a part of the first cell, as the machine
      has it: the cell is live. *)
  Lemma access_live T l (c : content T) q :
    (0 < ty_size T)%nat → access T l c q ⊢ l ↦{q} ?.
  Proof.
    iIntros (?) "[_ [(%ws & Hl & Hc) _]]".
    iDestruct (content_rep_size with "Hc") as %Hlen.
    destruct ws as [|w ws]; [simpl in *; lia|]. rewrite cells_cons /cell.
    iDestruct "Hl" as "[Hl _]". iDestruct "Hl" as "[Hl _]".
    by iApply own_loc_na_own_loc.
  Qed.
End access.
