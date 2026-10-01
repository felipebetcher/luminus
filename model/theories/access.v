(** The tracked moves and the tracked facts of [std/memory.lus] that speak
    of an access alone. A move is an entailment from the tokens taken to
    the tokens given. A fact is an entailment from the tokens into a
    persistent proposition, so the tokens are kept. *)

From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From gpfsl.logic Require Import lifting proofmode.
From luminus Require Export types.
From iris.prelude Require Import options.

Section access.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (T : type Σ) (l : loc) (q : Qp) (ws : list val) (n i : nat).
  Local Typeclasses Transparent access.

  (** A fact keeps its tokens. *)
  Lemma fact_keeps (P : vProp) (φ : Prop) : (P ⊢ ⌜φ⌝) → P ⊢ P ∗ ⌜φ⌝.
  Proof. iIntros (HP) "H". iDestruct (HP with "H") as %?. by iFrame. Qed.

  (** * Addresses inside an array *)

  (** The equations of [at_cell] and [at_offset]. *)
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

  (** * Empty cells *)

  Lemma uninit_split l q (n1 n2 : nat) :
    (∃ ws, cells l q ws ∗ ⌜length ws = (n1 + n2)%nat⌝) ⊣⊢
    (∃ ws1, cells l q ws1 ∗ ⌜length ws1 = n1⌝) ∗
    (∃ ws2, cells (l >> n1) q ws2 ∗ ⌜length ws2 = n2⌝).
  Proof.
    rewrite -(cells_split l q (λ ws, ⌜length ws = n1⌝)%I
      (λ ws, ⌜length ws = n2⌝)%I n1); [|done].
    f_equiv. intros ws. f_equiv. iSplit.
    - iIntros (Hlen). iExists (take n1 ws), (drop n1 ws).
      rewrite take_drop length_take length_drop. iPureIntro.
      split; [done|lia].
    - iIntros "(%ws1 & %ws2 & -> & %H1 & %H2)". iPureIntro.
      rewrite length_app. lia.
  Qed.

  (** An access to no cell is nothing, so it is there at every address and
      at every part. This is why the facts below ask a cell. *)
  Lemma access_empty T l q : ty_size T = O → ⊢ access T l Uninit q.
  Proof.
    intros HT. iExists []. rewrite cells_nil /= HT. done.
  Qed.

  (** * [forget] *)

  (** The value goes and the cell stays. The words are still in the cell:
      an empty cell is one whose words nobody knows. The model has it at
      every part; the library asks the whole. *)
  Lemma forget T l (c : content T) q : access T l c q ⊢ access T l Uninit q.
  Proof.
    iIntros "(%ws & Hl & Hc)". iDestruct (content_rep_size with "Hc") as %?.
    iExists ws. by iFrame.
  Qed.

  (** * [split_part] and [join_part] *)

  Lemma content_rep_split T (c : content T) ws p q :
    Splits T →
    content_rep T c (p + q) ws ⊣⊢ content_rep T c p ws ∗ content_rep T c q ws.
  Proof.
    intros HT. destruct c as [|v]; simpl.
    - iSplit; [iIntros "#$"|iIntros "[$ _]"].
    - apply HT.
  Qed.

  Lemma split_join_part T l (c : content T) p q :
    Splits T →
    access T l c (p + q) ⊣⊢ access T l c p ∗ access T l c q.
  Proof.
    intros HT. iSplit.
    - iIntros "(%ws & [H1 H2] & Hc)". rewrite (content_rep_split _ _ _ _ _ HT).
      iDestruct "Hc" as "[Hc1 Hc2]". iSplitL "H1 Hc1"; iExists ws; iFrame.
    - iIntros "[(%ws1 & H1 & Hc1) (%ws2 & H2 & Hc2)]".
      iDestruct (content_rep_size with "Hc1") as %?.
      iDestruct (content_rep_size with "Hc2") as %?.
      iDestruct (cells_agree with "H1 H2") as %<-; [congruence|].
      iExists ws1. rewrite (content_rep_split _ _ _ _ _ HT).
      iCombine "H1 H2" as "$". iFrame.
  Qed.

  Lemma split_part T l (c : content T) p q :
    Splits T → access T l c (p + q) ⊢ access T l c p ∗ access T l c q.
  Proof. intros. by rewrite split_join_part. Qed.

  Lemma join_part T l (c : content T) p q :
    Splits T → access T l c p ∗ access T l c q ⊢ access T l c (p + q).
  Proof. intros. by rewrite split_join_part. Qed.

  (** An empty cell holds no token, so it is cut at every type. *)
  Lemma split_join_part_uninit T l p q :
    access T l Uninit (p + q) ⊣⊢ access T l Uninit p ∗ access T l Uninit q.
  Proof.
    iSplit.
    - iIntros "(%ws & [H1 H2] & %)". iSplitL "H1"; iExists ws; by iFrame.
    - iIntros "[(%ws1 & H1 & %) (%ws2 & H2 & %)]".
      iDestruct (cells_agree with "H1 H2") as %<-; [simpl in *; congruence|].
      iExists ws1. iCombine "H1 H2" as "$". done.
  Qed.

  (** * Arrays *)

  (** The length of the content of an array is the length of the array. *)
  Lemma array_len T n l (cs : list (content T)) q :
    access (array T n) l (Init cs) q ⊢ ⌜length cs = n⌝.
  Proof. iIntros "(%ws & _ & % & _)". done. Qed.

  Lemma array_nil T l q : access (array T 0) l (Init []) q ⊣⊢ True.
  Proof.
    iSplit; [by auto|]. iIntros "_". iExists []. rewrite cells_nil /=. done.
  Qed.

  Lemma array_cons T n l (c : content T) cs q :
    access (array T (S n)) l (Init (c :: cs)) q ⊣⊢
    access T l c q ∗ access (array T n) (l >> ty_size T) (Init cs) q.
  Proof.
    rewrite /access.
    rewrite -(cells_split l q (content_rep T c q)
      (λ ws, ⌜length cs = n⌝ ∗ array_rep T cs q ws)%I (ty_size T));
      [|apply content_rep_size].
    f_equiv. intros ws. f_equiv. simpl. iSplit.
    - iIntros "(% & %ws1 & %ws2 & -> & H1 & H2)". iExists ws1, ws2. iFrame.
      iPureIntro. split; [done|]. lia.
    - iIntros "(%ws1 & %ws2 & -> & H1 & <- & H2)". iSplit; [done|].
      iExists ws1, ws2. by iFrame.
  Qed.

  Lemma array_uninit_cons T n l q :
    access (array T (S n)) l Uninit q ⊣⊢
    access T l Uninit q ∗ access (array T n) (l >> ty_size T) Uninit q.
  Proof. rewrite /access /=. apply uninit_split. Qed.

  (** [spread] and [gather]: an empty array is an array of empty cells. *)
  Lemma spread_gather T n l q :
    access (array T n) l Uninit q ⊣⊢
    access (array T n) l (Init (replicate n Uninit)) q.
  Proof.
    revert l. induction n as [|n IH]; intros l.
    - rewrite array_nil. iSplit; [by auto|]. iIntros "_".
      by iApply access_empty.
    - by rewrite array_uninit_cons /= array_cons IH.
  Qed.

  Lemma spread T n l q :
    access (array T n) l Uninit q ⊢
    access (array T n) l (Init (replicate n Uninit)) q.
  Proof. by rewrite spread_gather. Qed.

  Lemma gather T n l q :
    access (array T n) l (Init (replicate n Uninit)) q ⊢
    access (array T n) l Uninit q.
  Proof. by rewrite spread_gather. Qed.

  (** [as_cell] and [as_array]: an array of one cell is that cell. *)
  Lemma as_cell_array T l (c : content T) q :
    access (array T 1) l (Init [c]) q ⊣⊢ access T (at_cell T l 0) c q.
  Proof.
    by rewrite array_cons array_nil right_id /at_cell /= shift_lblock_0.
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
    - by rewrite array_nil left_id /at_offset /= shift_lblock_0.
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
    iIntros (?) "H". iDestruct (array_len with "H") as %Hn.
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
    iIntros (?) "[H1 H2]". iDestruct (array_len with "H1") as %Hk.
    iDestruct (array_len with "H2") as %Hn.
    iApply (array_eq _ (length front + length back)); [lia|done|].
    rewrite array_app Hk Hn /at_offset /= shift_lblock_0. iFrame.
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
    iIntros (Hi) "H". iDestruct (array_len with "H") as %<-.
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
  Lemma forget_at T n l (cs : list (content T)) q i :
    access (array T n) l (Init cs) q ⊢
    access (array T n) l (Init (<[i := Uninit]> cs)) q.
  Proof.
    iIntros "H". destruct (cs !! i) as [c|] eqn:Hi; last first.
    { by rewrite list_insert_ge; [|by apply lookup_ge_None]. }
    iDestruct (array_acc with "H") as "[Hi Hclose]"; [done|].
    iApply "Hclose". by iApply forget.
  Qed.

  (** * The facts *)

  (** [bounded]: the part of an access to a cell is at most 1. *)
  Lemma bounded T l (c : content T) q :
    (0 < ty_size T)%nat → access T l c q ⊢ ⌜(q ≤ 1)%Qp⌝.
  Proof.
    iIntros (?) "(%ws & Hl & Hc)".
    iDestruct (content_rep_size with "Hc") as %?.
    destruct ws as [|w ws]; [simpl in *; lia|].
    rewrite cells_cons. iDestruct "Hl" as "[Hl _]".
    iApply (cell_bounded with "Hl").
  Qed.

  (** No part bounds an access to no cell: an empty array is there at
      every part. So [bounded] is false of it. *)
  Lemma unbounded_empty T l q : ⊢ access (array T 0) l (Init []) q.
  Proof. by iApply array_nil. Qed.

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
    iIntros (Hq) "(%ws1 & H1 & Hc1) (%ws2 & H2 & Hc2)".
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

  (** Two ranges of one array, of [m1] elements from [o1] and of [m2]
      elements from [o2], do not meet: one is empty, or one ends where the
      other starts or before. *)
  Definition apart_ranges (o1 m1 o2 m2 : nat) : Prop :=
    m1 = O ∨ m2 = O ∨ (o1 + m1 ≤ o2)%nat ∨ (o2 + m2 ≤ o1)%nat.

  (** Two accesses to two ranges of one array whose parts sum above 1 are
      on ranges that do not meet. *)
  Lemma apart_in_array T l o1 m1 o2 m2
      (c1 : content (array T m1)) (c2 : content (array T m2)) q1 q2 :
    (1 < q1 + q2)%Qp → (0 < ty_size T)%nat →
    access (array T m1) (at_offset T l o1) c1 q1 -∗
    access (array T m2) (at_offset T l o2) c2 q2 -∗
    ⌜apart_ranges o1 m1 o2 m2⌝.
  Proof.
    iIntros (??) "H1 H2". iDestruct (apart_any with "H1 H2") as %Ha; [done|].
    iPureIntro. rewrite /apart_ranges.
    destruct (decide (m1 = O)) as [|?]; [by auto|].
    destruct (decide (m2 = O)) as [|?]; [by auto|].
    destruct (decide (o1 + m1 ≤ o2)%nat) as [|?]; [by auto|].
    destruct (decide (o2 + m2 ≤ o1)%nat) as [|?]; [by auto|].
    exfalso. simpl in Ha. rewrite /at_offset in Ha.
    (* The element [e] is in both ranges. *)
    set (e := (o1 `max` o2)%nat).
    apply (Ha ((e - o1) * ty_size T) ((e - o2) * ty_size T))%nat; [nia..|].
    rewrite !shift_lblock_assoc. f_equal. nia.
  Qed.

  (** [agree]: two parts of one address hold the same content. It is said
      of two full contents, at a type whose value is known from its words
      and its tokens. *)
  Lemma agree T l v1 v2 q1 q2 :
    Agrees T →
    access T l (Init v1) q1 -∗ access T l (Init v2) q2 -∗ ⌜v1 = v2⌝.
  Proof.
    iIntros (HT) "(%ws1 & H1 & Hc1) (%ws2 & H2 & Hc2)".
    iDestruct (ty_rep_size with "Hc1") as %?.
    iDestruct (ty_rep_size with "Hc2") as %?.
    iDestruct (cells_agree with "H1 H2") as %<-; [congruence|].
    iApply (HT with "Hc1 Hc2").
  Qed.

  (** The same of two arrays, element by element. *)
  Lemma agree_at T n l (cs1 cs2 : list (content T)) q1 q2 i v1 v2 :
    Agrees T → cs1 !! i = Some (Init v1) → cs2 !! i = Some (Init v2) →
    access (array T n) l (Init cs1) q1 -∗ access (array T n) l (Init cs2) q2 -∗
    ⌜v1 = v2⌝.
  Proof.
    iIntros (???) "H1 H2".
    iDestruct (array_acc with "H1") as "[H1 _]"; [done|].
    iDestruct (array_acc with "H2") as "[H2 _]"; [done|].
    iApply (agree with "H1 H2").
  Qed.

  (** Each cell of an access is inside an allocation, and the address of
      an access is not the zero. *)
  Lemma access_in_block T l (c : content T) q :
    access T l c q ⊢
    ⌜#l ≠ #0⌝ ∗ [∗ list] k ∈ seq 0 (ty_size T), in_block (l >> k).
  Proof.
    iIntros "(%ws & Hl & Hc)". iSplit; [done|].
    iDestruct (content_rep_size with "Hc") as %<-.
    iApply big_sepL_forall. iIntros (k ? [-> ?]%lookup_seq).
    by iApply (cells_in_block with "Hl").
  Qed.
End access.
