(** The machine.

    The memory of the model is the memory of ORC11, as [gpfsl.lang] has it.
    A location is a block and an offset. A block is one allocation. A cell
    holds one byte: a number below 256, a piece of an address, or poison. A
    store has a step only where it writes a byte. A load and a store that
    are not atomic and race are stuck, and stuck is undefined behaviour.

    This file adds to it what the library of Luminus speaks of: a cell that
    knows the allocation it is in, a run of cells, whether a cell is full
    or empty, the loads and the stores of a value of several cells, and the
    right to free a block with a part, and the erased part of what a cell
    holds. *)

From stdpp Require Import namespaces countable.
From iris.algebra Require Import auth frac excl functions.
From iris.algebra.lib Require Import dfrac_agree.
From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From luminus.gpfsl.base_logic Require Import meta_data.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Import pieces.
From iris.prelude Require Import options.

(** One namespace holds everything the model keeps in an invariant or in
    the meta data of a cell. *)
Definition memN : namespace := nroot .@ "luminus" .@ "memory".

(** The ghost state of the right to free. A share is a part and a flag: the
    share whose flag is set keeps the token of the machine. *)
Definition shareUR : ucmra := optionUR (prodR fracR (optionR (exclR unitO))).

(** The ghost state of the erased part of a content. An erased value is a
    tree over the atoms [A], and a cell has one of them at each level: a
    function from the level to a part of a tree. *)
Definition towerUR (A : Type) : ucmra :=
  discrete_funUR (λ _ : nat, optionUR (dfrac_agreeR (leibnizO (gen_tree A)))).

(** [mem_atom] is the type of the erased values that are no tree of other
    erased values. A program fixes it: the sum of the erased types it
    names. The values of an [Algebra(M)] of [std/ghost.lus] are erased
    values, and [mem_piecesG] holds the pieces of every such algebra. *)
Class memG Σ := MemG {
  mem_atom : Type;
  #[global] mem_noprolG :: noprolG Σ;
  #[global] mem_shareG :: inG Σ (authR shareUR);
  #[global] mem_fillG :: ghost_varG Σ nat;
  #[global] mem_towerG :: inG Σ (towerUR mem_atom);
  #[global] mem_piecesG :: inG Σ (piecesUR (gen_tree mem_atom));
}.

(** An erased value, and the one that says nothing. *)
Abbreviation erasure := (gen_tree mem_atom).
Definition blank {A} : gen_tree A := GenNode 0 [].

Definition share_full : shareUR := Some (1%Qp, Some (Excl ())).
Definition share (q : Qp) (b : bool) : shareUR :=
  Some (q, if b then Some (Excl ()) else None).

(** A copy of [n] cells from [src] to [dst], lowest first: each is a load
    and a store. *)
Definition copy : val :=
  rec: "copy" ["dst"; "src"; "n"] :=
    if: "n" ≤ #0 then #☠
    else "dst" <- !"src";;
         "copy" ["dst" +ₗ #1; "src" +ₗ #1; "n" - #1].

(** The allocator of a program, at the alignment [a]. It may refuse: it
    picks any integer, and zero is the refusal, which gives the word of
    zero. *)
Definition alloc_cells (a : Z) : val :=
  λ: ["n"], if: NdInt = #0 then #0 else new_at a ["n"].

(** The allocator asked for another length, at the alignment [a]. It may
    refuse, and then the block stays. Else it makes a new block, copies the
    cells that are kept, and frees the old block. *)
Definition resize (a : Z) : val :=
  λ: ["at"; "old"; "new"; "keep"],
    if: NdInt = #0 then #0
    else let: "to" := new_at a ["new"] in
         copy ["to"; "at"; "keep"];;
         delete ["old"; "at"];;
         "to".

Section cells.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (l c : loc) (q : Qp) (w : val) (ws : list val) (n : nat).

  (** * A cell and its allocation *)

  (** Every cell an allocation makes is marked, for ever, with the first
      cell of the allocation and its length. So a cell says where it is.
      The first cell of an allocation is at offset 0 of its block, and the
      block ends below [2^64]: the machine allocates no other. The mark
      also names the ghost state of the block and of the cell. *)
  Definition in_block c : vProp :=
    ∃ (base : loc) (n : nat) (γ γc γt : gname),
      meta c memN (base, n, γ, γc, γt) ∗
      ⌜c.1 = base.1 ∧ (base.2 ≤ c.2 < base.2 + n)%Z ∧ base.2 = 0%Z ∧
       (addr base + n < 2 ^ 64)%Z⌝.

  (** A marked cell is at an offset that is not negative, so its number is
      the number of the first cell of its block plus its offset, and it is
      not the zero. *)
  Lemma in_block_offset c : in_block c ⊢ ⌜(0 ≤ c.2)%Z⌝.
  Proof. iIntros "(%base & %n & %γ & %γc & %γt & _ & %H)". iPureIntro. lia. Qed.

  (** Its number is above zero and below [2^64], and so is the number of
      the address one past it, but for the zero. *)
  Lemma in_block_number c : in_block c ⊢ ⌜(0 < addr c ∧ addr c + 1 < 2 ^ 64)%Z⌝.
  Proof.
    iIntros "(%base & %n & %γ & %γc & %γt & _ & %H)". iPureIntro.
    destruct H as (Hb & Hin & H0 & Hend). pose proof (place_pos base.1).
    rewrite /addr in Hend. rewrite /addr Hb. lia.
  Qed.

  (** The part [q] of the cell [c], which holds the byte [w]. A cell holds
      a byte from its allocation on, since a store writes only bytes. *)
  Definition cell c q w : vProp := c ↦{q} w ∗ in_block c ∗ ⌜is_byte_val w⌝.

  (** A run of cells from [l], one for each word. *)
  Definition cells l q ws : vProp := [∗ list] i ↦ w ∈ ws, cell (l >> i) q w.

  Global Instance in_block_persistent c : Persistent (in_block c).
  Proof. apply _. Qed.
  Global Instance in_block_timeless c : Timeless (in_block c).
  Proof. apply _. Qed.
  Global Instance cell_timeless c q w : Timeless (cell c q w).
  Proof. apply _. Qed.
  Global Instance cells_timeless l q ws : Timeless (cells l q ws).
  Proof. apply _. Qed.

  Global Instance cell_fractional c w : Fractional (λ q, cell c q w).
  Proof.
    intros p q. rewrite /cell. iSplit.
    - iIntros "[[H1 H2] [#Hb %Hw]]". iSplitL "H1"; iFrame "#∗"; done.
    - iIntros "[(H1 & #Hb & %Hw) [H2 _]]". iCombine "H1 H2" as "H".
      iFrame "H Hb". done.
  Qed.
  Global Instance cell_as_fractional c q w :
    AsFractional (cell c q w) (λ q, cell c q w) q.
  Proof. split; [done|apply _]. Qed.

  Global Instance cells_fractional l ws : Fractional (λ q, cells l q ws).
  Proof. apply _. Qed.
  Global Instance cells_as_fractional l q ws :
    AsFractional (cells l q ws) (λ q, cells l q ws) q.
  Proof. split; [done|apply _]. Qed.

  Lemma cells_nil l q : cells l q [] ⊣⊢ True.
  Proof. by rewrite /cells big_sepL_nil bi.True_emp. Qed.

  Lemma cells_cons l q w ws :
    cells l q (w :: ws) ⊣⊢ cell l q w ∗ cells (l >> 1) q ws.
  Proof.
    rewrite /cells big_sepL_cons shift_lblock_0.
    do 2 f_equiv. intros ?. by rewrite shift_lblock_assoc.
  Qed.

  Lemma cells_singleton l q w : cells l q [w] ⊣⊢ cell l q w.
  Proof. by rewrite cells_cons cells_nil right_id. Qed.

  Lemma cells_app l q ws1 ws2 :
    cells l q (ws1 ++ ws2) ⊣⊢ cells l q ws1 ∗ cells (l >> length ws1) q ws2.
  Proof.
    rewrite /cells big_sepL_app. do 2 f_equiv. intros ?.
    by rewrite shift_lblock_assoc.
  Qed.

  (** Two parts of one cell hold one word. *)
  (** What a cell holds is a byte. *)
  Lemma cell_byte c q w : cell c q w ⊢ ⌜is_byte_val w⌝.
  Proof. by iIntros "(_ & _ & %)". Qed.

  Lemma cells_bytes l q ws : cells l q ws ⊢ ⌜Forall is_byte_val ws⌝.
  Proof.
    rewrite Forall_lookup. iIntros "H" (i w Hw).
    iDestruct (big_sepL_lookup with "H") as "H"; [done|].
    by iApply cell_byte.
  Qed.

  Lemma cell_agree c q1 q2 w1 w2 : cell c q1 w1 -∗ cell c q2 w2 -∗ ⌜w1 = w2⌝.
  Proof.
    iIntros "[H1 _] [H2 _]". iApply (own_loc_na_agree with "H1 H2").
  Qed.

  Lemma cells_agree l q1 q2 ws1 ws2 :
    length ws1 = length ws2 →
    cells l q1 ws1 -∗ cells l q2 ws2 -∗ ⌜ws1 = ws2⌝.
  Proof.
    revert l ws2. induction ws1 as [|w1 ws1 IH]; intros l [|w2 ws2] ?;
      simplify_eq/=; [by auto|].
    rewrite !cells_cons. iIntros "[H1 Hs1] [H2 Hs2]".
    iDestruct (cell_agree with "H1 H2") as %->.
    by iDestruct (IH with "Hs1 Hs2") as %->.
  Qed.

  (** The part of a cell is at most the whole. *)
  Lemma cell_bounded c q w : cell c q w ⊢ ⌜(q ≤ 1)%Qp⌝.
  Proof. iIntros "[H _]". iApply (own_loc_na_frac_1 with "H"). Qed.

  (** Two parts of one cell sum to at most the whole. *)
  Lemma cell_bounded_2 c q1 q2 w1 w2 :
    cell c q1 w1 -∗ cell c q2 w2 -∗ ⌜(q1 + q2 ≤ 1)%Qp⌝.
  Proof.
    iIntros "H1 H2". iDestruct (cell_agree with "H1 H2") as %->.
    iCombine "H1 H2" as "H". iApply (cell_bounded with "H").
  Qed.

  Lemma cells_lookup l q ws (i : nat) w :
    ws !! i = Some w → cells l q ws ⊢ cell (l >> i) q w.
  Proof. intros. by rewrite /cells (big_sepL_lookup _ _ i). Qed.

  Lemma cells_in_block l q ws (i : nat) :
    (i < length ws)%nat → cells l q ws ⊢ in_block (l >> i).
  Proof.
    intros [w ?]%lookup_lt_is_Some_2. rewrite cells_lookup //.
    iIntros "(_ & $ & _)".
  Qed.

  (** A run of cells is a run of points-to and the marks of its cells. The
      marks stay for any bytes of the same length. *)
  Lemma cells_vec_acc l q ws :
    cells l q ws ⊢ l ↦∗{q} ws ∗
      (∀ ws', ⌜length ws' = length ws⌝ -∗ ⌜Forall is_byte_val ws'⌝ -∗
        l ↦∗{q} ws' -∗ cells l q ws').
  Proof.
    rewrite /cells /cell /own_loc_na_vec. iIntros "H".
    iDestruct (big_sepL_sep with "H") as "[$ #Hb]".
    iIntros (ws' Hlen Hws') "Hl". iApply big_sepL_sep. iFrame "Hl".
    iApply big_sepL_forall. iIntros (i w' Hw').
    destruct (lookup_lt_is_Some_2 ws i) as [w Hw].
    { rewrite -Hlen. by eapply lookup_lt_Some. }
    iDestruct (big_sepL_lookup with "Hb") as "[$ _]"; [exact Hw|].
    iPureIntro. by eapply Forall_lookup_1.
  Qed.

  Lemma cells_own l q ws : cells l q ws ⊢ l ↦∗{q} ws.
  Proof.
    rewrite /cells /own_loc_na_vec. apply big_sepL_mono. iIntros (???) "[$ _]".
  Qed.

  (** * Full and empty *)

  (** A cell is full or empty. This is no state of the machine: a value
      that moves out of a cell leaves its word there. It is ghost state,
      one mark for each cell, held by part as the cell is. The whole part
      changes it. The mark is a number: 0 is full, and a number above 0 is
      empty and says how the content spells it: 1 for an empty cell, one
      more for each array that is empty as a whole around it. *)
  Definition fill c q (b : nat) : vProp :=
    ∃ (base : loc) (n : nat) (γ γc γt : gname),
      meta c memN (base, n, γ, γc, γt) ∗ ⎡ghost_var γc (DfracOwn q) b⎤.

  (** The marks of a run of cells from [l]. *)
  Definition fills l q (bs : list nat) : vProp :=
    [∗ list] i ↦ b ∈ bs, fill (l >> i) q b.

  Global Instance fill_timeless c q b : Timeless (fill c q b).
  Proof. apply _. Qed.
  Global Instance fills_timeless l q bs : Timeless (fills l q bs).
  Proof. apply _. Qed.

  Global Instance fill_fractional c b : Fractional (λ q, fill c q b).
  Proof.
    intros p q. rewrite /fill. iSplit.
    - iIntros "(%base & %n & %γ & %γc & %γt & #Hm & [H1 H2])".
      iSplitL "H1"; iExists base, n, γ, γc, γt; by iFrame.
    - iIntros "[(%base & %n & %γ & %γc & %γt & #Hm & H1) H2]".
      iDestruct "H2" as "(% & % & % & % & % & Hm' & H2)".
      iDestruct (meta_agree with "Hm Hm'") as %[= <- <- <- <- <-].
      iExists base, n, γ, γc, γt. iFrame "Hm". iCombine "H1 H2" as "$".
  Qed.
  Global Instance fill_as_fractional c q b :
    AsFractional (fill c q b) (λ q, fill c q b) q.
  Proof. split; [done|apply _]. Qed.
  Global Instance fills_fractional l bs : Fractional (λ q, fills l q bs).
  Proof. apply _. Qed.
  Global Instance fills_as_fractional l q bs :
    AsFractional (fills l q bs) (λ q, fills l q bs) q.
  Proof. split; [done|apply _]. Qed.

  Lemma fills_nil l q : fills l q [] ⊣⊢ True.
  Proof. by rewrite /fills big_sepL_nil bi.True_emp. Qed.

  Lemma fills_cons l q b bs :
    fills l q (b :: bs) ⊣⊢ fill l q b ∗ fills (l >> 1) q bs.
  Proof.
    rewrite /fills big_sepL_cons shift_lblock_0.
    do 2 f_equiv. intros ?. by rewrite shift_lblock_assoc.
  Qed.

  Lemma fills_app l q bs1 bs2 :
    fills l q (bs1 ++ bs2) ⊣⊢ fills l q bs1 ∗ fills (l >> length bs1) q bs2.
  Proof.
    rewrite /fills big_sepL_app. do 2 f_equiv. intros ?.
    by rewrite shift_lblock_assoc.
  Qed.

  (** Two parts of one cell say the same of it. *)
  Lemma fill_agree c q1 q2 b1 b2 : fill c q1 b1 -∗ fill c q2 b2 -∗ ⌜b1 = b2⌝.
  Proof.
    iIntros "(%base & %n & %γ & %γc & %γt & #Hm & H1) H2".
    iDestruct "H2" as "(% & % & % & % & % & Hm' & H2)".
    iDestruct (meta_agree with "Hm Hm'") as %[= <- <- <- <- <-].
    by iCombine "H1 H2" gives %[_ ?].
  Qed.

  Lemma fills_agree l q1 q2 bs1 bs2 :
    length bs1 = length bs2 →
    fills l q1 bs1 -∗ fills l q2 bs2 -∗ ⌜bs1 = bs2⌝.
  Proof.
    revert l bs2. induction bs1 as [|b1 bs1 IH]; intros l [|b2 bs2] ?;
      simplify_eq/=; [by auto|].
    rewrite !fills_cons. iIntros "[H1 Hs1] [H2 Hs2]".
    iDestruct (fill_agree with "H1 H2") as %->.
    by iDestruct (IH with "Hs1 Hs2") as %->.
  Qed.

  (** The whole part of a cell fills it and empties it. *)
  Lemma fill_update c b b' : fill c 1 b ⊢ |==> fill c 1 b'.
  Proof.
    iIntros "(%base & %n & %γ & %γc & %γt & #Hm & H)".
    iExists base, n, γ, γc, γt. iFrame "Hm". iRevert "H".
    iApply bi.entails_wand.
    rewrite -embed_bupd. apply embed_mono, bi.wand_entails, ghost_var_update.
  Qed.

  Lemma fills_update l bs bs' :
    length bs = length bs' → fills l 1 bs ⊢ |==> fills l 1 bs'.
  Proof.
    revert l bs'. induction bs as [|b bs IH]; intros l [|b' bs'] ?;
      simplify_eq/=; [by auto|].
    rewrite !fills_cons. iIntros "[H Hs]".
    iMod (fill_update _ _ b' with "H") as "$". by iApply IH.
  Qed.

  (** * The erased part of what a cell holds *)

  (** A content names more than the words of its cell: an erased field, and
      how an empty array is spelled. No word holds that, so it is ghost
      state, held by part as the cell is: any part reads it, and the whole
      part changes it.

      Cells nest: the first cell of a record is the first cell of its first
      field. So a cell has one erased value at each level, and an access
      holds the levels from 0 up to the height of its type. A record holds
      one level more than its fields do. *)
  Definition level (k : nat) q (x : erasure) : towerUR mem_atom :=
    discrete_fun_singleton k (Some (to_frac_agree (A:=leibnizO erasure) q x)).

  (** The levels from [k] up, whole, each one blank. *)
  Definition rest_ra (k : nat) : towerUR mem_atom :=
    λ j, if decide (k ≤ j)%nat
         then Some (to_frac_agree (A:=leibnizO erasure) 1 blank) else None.

  (** The part [q] of the level [k] of the cell [c], which holds [x]. *)
  Definition frame c (k : nat) q (x : erasure) : vProp :=
    ∃ (base : loc) (n : nat) (γ γc γt : gname),
      meta c memN (base, n, γ, γc, γt) ∗ ⎡own γt (level k q x)⎤.

  (** The levels of [c] from [o], one for each value of [xs]. *)
  Definition tower c q (o : nat) (xs : list erasure) : vProp :=
    [∗ list] j ↦ x ∈ xs, frame c (o + j) q x.

  (** Every level of [c] from [k] up, whole and blank: what a new cell has
      from level 0. *)
  Definition rest c (k : nat) : vProp :=
    ∃ (base : loc) (n : nat) (γ γc γt : gname),
      meta c memN (base, n, γ, γc, γt) ∗ ⎡own γt (rest_ra k)⎤.

  (** The towers of a run of cells from [l], all from level 0. *)
  Definition towers l q (gs : list (list erasure)) : vProp :=
    [∗ list] i ↦ g ∈ gs, tower (l >> i) q 0 g.

  (** The whole of every level of [n] cells from [l]. *)
  Definition rests l (n : nat) : vProp :=
    [∗ list] i ∈ seq 0 n, rest (l >> i) 0.

  Global Instance frame_timeless c k q x : Timeless (frame c k q x).
  Proof. apply _. Qed.
  Global Instance tower_timeless c q o xs : Timeless (tower c q o xs).
  Proof. apply _. Qed.
  Global Instance towers_timeless l q gs : Timeless (towers l q gs).
  Proof. apply _. Qed.
  Global Instance rest_timeless c k : Timeless (rest c k).
  Proof. apply _. Qed.

  Lemma level_op k p q x : level k (p + q) x ≡ level k p x ⋅ level k q x.
  Proof.
    intros j. rewrite discrete_fun_lookup_op /level.
    destruct (decide (j = k)) as [->|].
    - by rewrite !discrete_fun_lookup_singleton -Some_op frac_agree_op.
    - by rewrite !discrete_fun_lookup_singleton_ne.
  Qed.

  Global Instance frame_fractional c k x : Fractional (λ q, frame c k q x).
  Proof.
    intros p q. rewrite /frame. iSplit.
    - iIntros "(%base & %n & %γ & %γc & %γt & #Hm & H)".
      rewrite level_op own_op embed_sep. iDestruct "H" as "[H1 H2]".
      iSplitL "H1"; iExists base, n, γ, γc, γt; by iFrame.
    - iIntros "[(%base & %n & %γ & %γc & %γt & #Hm & H1) H2]".
      iDestruct "H2" as "(% & % & % & % & % & Hm' & H2)".
      iDestruct (meta_agree with "Hm Hm'") as %[= <- <- <- <- <-].
      iExists base, n, γ, γc, γt. iFrame "Hm".
      rewrite level_op own_op embed_sep. iFrame.
  Qed.
  Global Instance frame_as_fractional c k q x :
    AsFractional (frame c k q x) (λ q, frame c k q x) q.
  Proof. split; [done|apply _]. Qed.
  Global Instance tower_fractional c o xs : Fractional (λ q, tower c q o xs).
  Proof. apply _. Qed.
  Global Instance tower_as_fractional c q o xs :
    AsFractional (tower c q o xs) (λ q, tower c q o xs) q.
  Proof. split; [done|apply _]. Qed.
  Global Instance towers_fractional l gs : Fractional (λ q, towers l q gs).
  Proof. apply _. Qed.
  Global Instance towers_as_fractional l q gs :
    AsFractional (towers l q gs) (λ q, towers l q gs) q.
  Proof. split; [done|apply _]. Qed.

  (** Two parts of one level hold one value. *)
  Lemma frame_agree c k q1 q2 x1 x2 :
    frame c k q1 x1 -∗ frame c k q2 x2 -∗ ⌜x1 = x2⌝.
  Proof.
    iIntros "(%base & %n & %γ & %γc & %γt & #Hm & H1) H2".
    iDestruct "H2" as "(% & % & % & % & % & Hm' & H2)".
    iDestruct (meta_agree with "Hm Hm'") as %[= <- <- <- <- <-].
    iCombine "H1 H2" gives %Hv. iPureIntro. revert Hv.
    rewrite /level discrete_fun_singleton_op discrete_fun_singleton_valid
      -Some_op Some_valid.
    by intros [_ ?]%frac_agree_op_valid_L.
  Qed.

  (** The whole of a level changes it. *)
  Lemma frame_update c k x x' : frame c k 1 x ⊢ |==> frame c k 1 x'.
  Proof.
    iIntros "(%base & %n & %γ & %γc & %γt & #Hm & H)".
    iExists base, n, γ, γc, γt. iFrame "Hm". iRevert "H".
    iApply bi.entails_wand. rewrite -embed_bupd.
    apply embed_mono, own_update.
    apply discrete_fun_singleton_update, option_update.
    by apply cmra_update_exclusive.
  Qed.

  (** The whole of a level is held once. *)
  Lemma frame_excl c k x1 x2 : frame c k 1 x1 -∗ frame c k 1 x2 -∗ False.
  Proof.
    iIntros "(%base & %n & %γ & %γc & %γt & #Hm & H1) H2".
    iDestruct "H2" as "(% & % & % & % & % & Hm' & H2)".
    iDestruct (meta_agree with "Hm Hm'") as %[= <- <- <- <- <-].
    iCombine "H1 H2" gives %Hv. iPureIntro. revert Hv.
    rewrite /level discrete_fun_singleton_op discrete_fun_singleton_valid
      -Some_op Some_valid.
    intros [Hq _]%frac_agree_op_valid. by apply (Qp.not_add_le_l 1 1).
  Qed.

  Lemma tower_nil c q o : tower c q o [] ⊣⊢ True.
  Proof. by rewrite /tower big_sepL_nil bi.True_emp. Qed.

  Lemma tower_cons c q o x xs :
    tower c q o (x :: xs) ⊣⊢ frame c o q x ∗ tower c q (S o) xs.
  Proof.
    rewrite /tower big_sepL_cons Nat.add_0_r. do 2 f_equiv. intros ?.
    by rewrite Nat.add_succ_r.
  Qed.

  (** A tower is cut at a level: what is below, and what is above. *)
  Lemma tower_app c q o xs ys :
    tower c q o (xs ++ ys) ⊣⊢ tower c q o xs ∗ tower c q (o + length xs) ys.
  Proof.
    rewrite /tower big_sepL_app. do 2 f_equiv. intros ?.
    by rewrite Nat.add_assoc.
  Qed.

  Lemma tower_agree c q1 q2 o xs1 xs2 :
    length xs1 = length xs2 →
    tower c q1 o xs1 -∗ tower c q2 o xs2 -∗ ⌜xs1 = xs2⌝.
  Proof.
    revert o xs2. induction xs1 as [|x1 xs1 IH]; intros o [|x2 xs2] ?;
      simplify_eq/=; [by auto|].
    rewrite !tower_cons. iIntros "[H1 Hs1] [H2 Hs2]".
    iDestruct (frame_agree with "H1 H2") as %->.
    by iDestruct (IH with "Hs1 Hs2") as %->.
  Qed.

  Lemma tower_update c o xs xs' :
    length xs = length xs' → tower c 1 o xs ⊢ |==> tower c 1 o xs'.
  Proof.
    revert o xs'. induction xs as [|x xs IH]; intros o [|x' xs'] ?;
      simplify_eq/=; [by auto|].
    rewrite !tower_cons. iIntros "[H Hs]".
    iMod (frame_update _ _ _ x' with "H") as "$". by iApply IH.
  Qed.

  (** The levels of a new cell, as many as a type asks. The levels above
      are dropped: nothing holds them. *)
  Lemma rest_tower c k (h : nat) : rest c k ⊢ tower c 1 k (replicate h blank).
  Proof.
    revert k. induction h as [|h IH]; intros k; simpl.
    { rewrite tower_nil. by iIntros "_". }
    rewrite tower_cons.
    iIntros "(%base & %n & %γ & %γc & %γt & #Hm & H)".
    assert (rest_ra k ≡ level k 1 blank ⋅ rest_ra (S k)) as ->.
    { intros j. rewrite discrete_fun_lookup_op /level /rest_ra.
      destruct (decide (j = k)) as [->|].
      - rewrite discrete_fun_lookup_singleton decide_True; [|done].
        by rewrite decide_False; [|lia].
      - rewrite discrete_fun_lookup_singleton_ne; [|done]. rewrite left_id.
        destruct (decide (k ≤ j)%nat), (decide (S k ≤ j)%nat); done || lia. }
    rewrite own_op embed_sep. iDestruct "H" as "[H1 H2]". iSplitL "H1".
    { iExists base, n, γ, γc, γt. by iFrame. }
    iApply IH. iExists base, n, γ, γc, γt. by iFrame.
  Qed.

  Lemma towers_nil l q : towers l q [] ⊣⊢ True.
  Proof. by rewrite /towers big_sepL_nil bi.True_emp. Qed.

  Lemma towers_cons l q g gs :
    towers l q (g :: gs) ⊣⊢ tower l q 0 g ∗ towers (l >> 1) q gs.
  Proof.
    rewrite /towers big_sepL_cons shift_lblock_0.
    do 2 f_equiv. intros ?. by rewrite shift_lblock_assoc.
  Qed.

  Lemma towers_app l q gs1 gs2 :
    towers l q (gs1 ++ gs2) ⊣⊢
    towers l q gs1 ∗ towers (l >> length gs1) q gs2.
  Proof.
    rewrite /towers big_sepL_app. do 2 f_equiv. intros ?.
    by rewrite shift_lblock_assoc.
  Qed.

  (** Two parts of the towers of one run, of the same heights, hold the
      same values. *)
  Lemma towers_agree l q1 q2 gs1 gs2 :
    length <$> gs1 = length <$> gs2 →
    towers l q1 gs1 -∗ towers l q2 gs2 -∗ ⌜gs1 = gs2⌝.
  Proof.
    revert l gs2. induction gs1 as [|g1 gs1 IH]; intros l [|g2 gs2] ?;
      simplify_eq/=; [by auto|].
    rewrite !towers_cons. iIntros "[H1 Hs1] [H2 Hs2]".
    iDestruct (tower_agree with "H1 H2") as %->; [done|].
    by iDestruct (IH with "Hs1 Hs2") as %->.
  Qed.

  (** The whole of the towers of a run changes them, and keeps their
      heights. *)
  Lemma towers_update l gs gs' :
    length <$> gs = length <$> gs' →
    towers l 1 gs ⊢ |==> towers l 1 gs'.
  Proof.
    revert l gs'. induction gs as [|g gs IH]; intros l [|g' gs'] ?;
      simplify_eq/=; [by auto|].
    rewrite !towers_cons. iIntros "[H Hs]".
    iMod (tower_update _ _ _ g' with "H") as "$"; [done|]. by iApply IH.
  Qed.

  (** The levels of new cells, as high as [hs] says. *)
  Lemma rests_towers l (hs : list nat) :
    rests l (length hs) ⊢ towers l 1 ((λ h, replicate h blank) <$> hs).
  Proof.
    rewrite /rests /towers big_sepL_fmap.
    rewrite -(big_sepL_seq (λ i, rest (l >> i) 0)).
    apply big_sepL_mono. intros i h _. apply rest_tower.
  Qed.

  (** * Loads and stores *)

  (** A load asks any part of the cell and leaves it. *)
  Lemma load_spec tid E c q w :
    ↑histN ⊆ E →
    {{{ cell c q w }}} !#c @ tid; E {{{ RET w; cell c q w }}}.
  Proof.
    iIntros (? Φ) "[Hc #Hb] Post". wp_read. iApply "Post". by iFrame.
  Qed.

  (** A store asks the whole cell, and a byte. *)
  Lemma store_spec tid E c w w' :
    ↑histN ⊆ E → is_byte_val w' →
    {{{ cell c 1 w }}} #c <- w' @ tid; E {{{ RET #☠; cell c 1 w' }}}.
  Proof.
    iIntros (? ? Φ) "(Hc & #Hb & _) Post". wp_write. iApply "Post".
    iFrame "Hc Hb". done.
  Qed.

  (** The address [n] cells after [l]. It is an addition and touches no
      cell. *)
  Lemma offset_spec tid E l n :
    ↑histN ⊆ E →
    {{{ True }}} #l +ₗ #n @ tid; E {{{ RET #(l >> n); True }}}.
  Proof.
    iIntros (? Φ) "_ Post". wp_op. rewrite Nat2Z.id. by iApply "Post".
  Qed.

  (** A value of several cells is loaded cell by cell, in order. The
      language of the machine has no tuple, so the loads are not one
      expression: [loads l n Φ] says that the [n] loads from [l], each run
      to its end before the next, give words that satisfy [Φ] after an
      update of ghost state. With one cell it is the load. *)
  Fixpoint loads tid E l n (Φ : list val → vProp) : vProp :=
    match n with
    | O => |={E}=> Φ []
    | S n => WP !#l @ tid; E {{ w, loads tid E (l >> 1) n (λ ws, Φ (w :: ws)) }}
    end.

  (** The stores of the words [ws] from [l], in order. *)
  Fixpoint stores tid E l ws (Φ : vProp) : vProp :=
    match ws with
    | [] => |={E}=> Φ
    | w :: ws => WP #l <- w @ tid; E {{ _, stores tid E (l >> 1) ws Φ }}
    end.

  Lemma loads_spec tid E l q ws Φ :
    ↑histN ⊆ E →
    cells l q ws -∗ (cells l q ws ={E}=∗ Φ ws) -∗
    loads tid E l (length ws) Φ.
  Proof.
    intros ?. revert l Φ. induction ws as [|w ws IH]; intros l Φ; simpl.
    { iIntros "H Post". by iApply "Post". }
    rewrite cells_cons. iIntros "[Hc Hs] Post".
    iApply (load_spec with "Hc"); [done|]. iIntros "!> Hc".
    iApply (IH with "Hs"). iIntros "Hs". iApply "Post". iFrame.
  Qed.

  Lemma stores_spec tid E l ws ws' Φ :
    ↑histN ⊆ E → length ws = length ws' → Forall is_byte_val ws' →
    cells l 1 ws -∗ (cells l 1 ws' ={E}=∗ Φ) -∗ stores tid E l ws' Φ.
  Proof.
    intros ?. revert l ws. induction ws' as [|w' ws' IH]; intros l [|w ws] ? Hb;
      simplify_eq/=.
    { iIntros "H Post". by iApply "Post". }
    apply Forall_cons in Hb as [Hb Hbs].
    rewrite !cells_cons. iIntros "[Hc Hs] Post".
    iApply (store_spec with "Hc"); [done..|]. iIntros "!> Hc".
    iApply (IH with "Hs"); [done..|]. iIntros "Hs". iApply "Post". iFrame.
  Qed.

  (** A copy of [n] cells asks any part of the source and the whole
      destination. *)
  Lemma copy_spec tid E dst src q ws ws' :
    ↑histN ⊆ E → length ws = length ws' →
    {{{ cells src q ws ∗ cells dst 1 ws' }}}
      copy [ #dst; #src; #(length ws) ] @ tid; E
    {{{ RET #☠; cells src q ws ∗ cells dst 1 ws }}}.
  Proof.
    intros ?. revert dst src ws'.
    induction ws as [|w ws IH]; intros dst src [|w' ws'] ? Φ; simplify_eq/=.
    { iIntros "H Post". wp_rec. wp_op. rewrite bool_decide_true; [|done].
      wp_if. by iApply "Post". }
    iIntros "[Hs Hd] Post". wp_rec. wp_op.
    rewrite bool_decide_false; [|lia]. wp_if.
    iDestruct (cells_cons with "Hs") as "[Hs Hss]".
    iDestruct (cells_cons with "Hd") as "[Hd Hds]".
    wp_bind (!_)%E. iApply (load_spec with "Hs"); [done|]. iIntros "!> Hs".
    iDestruct (cell_byte with "Hs") as %Hb.
    wp_bind (_ <- _)%E. iApply (store_spec with "Hd"); [done..|].
    iIntros "!> Hd". wp_seq. do 3 wp_op.
    replace (S (length ws) - 1) with (Z.of_nat (length ws)) by lia.
    iApply (IH with "[$Hss $Hds]"); [done|]. iIntros "!> [Hss Hds]".
    iApply "Post". rewrite 2!cells_cons. iFrame.
  Qed.

  (** * The right to free *)

  (** The part [q] of the right to free the block of [n] cells that starts
      at [l]. The machine has one token for a block and does not cut it, so
      the shares are counted here, and the share with the flag keeps the
      token. A block of no cell is no block of the machine, and its right
      is nothing. *)
  Definition block l n q : vProp :=
    match n with
    | O => True
    | S _ =>
      ∃ γ, (∃ γc γt : gname, meta l memN (l, n, γ, γc, γt)) ∗
        ⎡own γ (●□ share_full)⎤ ∗
        ∃ b : bool, ⎡own γ (◯ share q b)⎤ ∗ if b then ⎡†l…n⎤ else True
    end%I.

  Global Instance block_timeless l n q : Timeless (block l n q).
  Proof.
    destruct n; [apply _|]. rewrite /block.
    repeat (apply bi.exist_timeless; intros) || apply bi.sep_timeless;
      try apply _.
  Qed.

  Lemma share_op q1 q2 b : share (q1 + q2) b ≡ share q1 b ⋅ share q2 false.
  Proof.
    rewrite /share -Some_op -pair_op. do 2 f_equiv. by destruct b.
  Qed.

  Lemma share_valid_2 q1 q2 b1 b2 :
    ✓ (share q1 b1 ⋅ share q2 b2) → ¬ (b1 ∧ b2).
  Proof.
    rewrite /share -Some_op -pair_op Some_valid pair_valid.
    intros [_ Hv] [??]. by destruct b1, b2.
  Qed.

  Lemma share_full_included q : share q false ≼ share_full → (q < 1)%Qp.
  Proof.
    rewrite /share /share_full Some_included.
    intros [[_ Heq]|[Hq _]%pair_included]; simpl in *.
    - by inversion Heq.
    - by apply frac_included in Hq.
  Qed.

  Global Instance block_fractional l n : Fractional (block l n).
  Proof.
    intros p q. destruct n as [|n]; [by rewrite /= left_id|]. rewrite /block.
    iSplit.
    - iIntros "(%γ & #Hm & #Ha & %b & Hs & Hf)".
      rewrite share_op. iDestruct "Hs" as "[Hp Hq]".
      iSplitL "Hp Hf"; iExists γ; iFrame "#"; [iExists b|iExists false];
        iFrame.
    - iIntros "[(%γ & #Hm & #Ha & %b1 & H1 & Hf1) (%γ' & Hm' & _ & %b2 & H2 & Hf2)]".
      iDestruct "Hm" as (γc γt) "Hm0". iDestruct "Hm'" as (γc' γt') "Hm'".
      iDestruct (meta_agree with "Hm0 Hm'") as %[= <- <- <-].
      iCombine "H1 H2" gives %Hv.
      rewrite -auth_frag_op auth_frag_valid in Hv. apply share_valid_2 in Hv.
      iExists γ. iFrame "#". destruct b1, b2; simpl in *.
      + exfalso. by apply Hv.
      + iExists true. rewrite share_op auth_frag_op own_op embed_sep. iFrame.
      + iExists true. rewrite (comm Qp.add) share_op auth_frag_op own_op
          embed_sep. iFrame.
      + iExists false. rewrite share_op auth_frag_op own_op embed_sep. iFrame.
  Qed.
  Global Instance block_as_fractional l n q :
    AsFractional (block l n q) (block l n) q.
  Proof. split; [done|apply _]. Qed.

  (** The whole right is the token of the machine. *)
  Lemma block_whole l n :
    block l n 1 ⊢ ⎡†l…n⎤ ∨ ⌜n = O⌝.
  Proof.
    destruct n as [|n]; [by auto|]. rewrite /block.
    iIntros "(%γ & _ & Ha & %b & Hs & Hf)". destruct b; [by iLeft|].
    iCombine "Ha Hs" gives %(_ & Hi & _)%auth_both_dfrac_valid_discrete.
    apply share_full_included in Hi. by apply Qp.lt_strict in Hi.
  Qed.

  (** A share of the right to free a block is at most the whole. *)
  Lemma block_bounded l n q : (0 < n)%nat → block l n q ⊢ ⌜(q ≤ 1)%Qp⌝.
  Proof.
    destruct n as [|n]; [lia|]. intros _. rewrite /block.
    iIntros "(%γ & _ & Ha & %b & Hs & _)".
    iCombine "Ha Hs" gives %(_ & Hi & _)%auth_both_dfrac_valid_discrete.
    iPureIntro. revert Hi. rewrite /share /share_full Some_included.
    intros [[Hq _]|[Hq _]%pair_included]; simpl in *.
    - by rewrite Hq.
    - by apply Qp.lt_le_incl, frac_included.
  Qed.

  (** An allocation of [n] cells at the alignment [a]. The cells hold
      poison, each is marked with its block, each has a mark that the whole
      part sets, and each has every level of its erased part. The number of
      the address is above zero, [a] divides it, and the block ends below
      [2^64]. *)
  Lemma new_at_spec tid E (a : Z) n :
    ↑histN ⊆ E → (0 < a < 2 ^ 64)%Z →
    {{{ True }}}
      new_at a [ #n ] @ tid; E
    {{{ l, RET #l;
        ⌜(0 < addr l ∧ addr l + n < 2 ^ 64)%Z ∧ (a | addr l)%Z⌝ ∗
        cells l 1 (replicate n #☠) ∗ fills l 1 (replicate n 0%nat) ∗
        rests l n ∗ block l n 1 }}}.
  Proof.
    iIntros (? Ha Φ) "_ Post". iApply wp_fupd.
    wp_apply (wp_new_at_offset with "[//]"); [done|done|lia|].
    iIntros (l) "(%Hnum & Hf & Hl & Hm)". rewrite Nat2Z.id.
    destruct n as [|n].
    { iApply "Post". iModIntro. iSplit; [done|].
      by rewrite /rests /= cells_nil fills_nil. }
    iDestruct "Hf" as "[[Hf %Hl0]|%]"; [|done].
    iMod (own_alloc (●□ share_full ⋅ ◯ share 1 true)) as (γ) "[Ha Hs]".
    { by apply auth_both_dfrac_valid_discrete. }
    iAssert (|==> [∗ list] i ∈ seq 0 (S n),
      (∃ γc γt : gname, meta (l >> i) memN (l, S n, γ, γc, γt)) ∗
      in_block (l >> i) ∗ fill (l >> i) 1 0%nat ∗ rest (l >> i) 0)%I
      with "[Hm]" as ">Hm".
    { iApply big_sepL_bupd. iApply (big_sepL_impl with "Hm").
      iIntros "!>" (i ? [-> ?]%lookup_seq) "Hm".
      iMod (ghost_var_alloc 0%nat) as (γc) "Hc".
      iMod (own_alloc (rest_ra 0)) as (γt) "Ht".
      { intros j. rewrite /rest_ra. by case_decide. }
      iMod (meta_set _ _ (l, S n, γ, γc, γt) memN with "Hm") as "#Hm";
        [done|].
      iModIntro. iSplit; [by iExists γc, γt|]. iSplitR; [|iSplitL "Hc"].
      - iExists l, (S n), γ, γc, γt. iFrame "Hm". iPureIntro. simpl.
        split; [done|]. split; [lia|]. split; [done|]. lia.
      - iExists l, (S n), γ, γc, γt. by iFrame.
      - iExists l, (S n), γ, γc, γt. by iFrame. }
    rewrite !big_sepL_sep. iDestruct "Hm" as "(#Hm & #Hb & Hc & Ht)".
    iApply "Post". iModIntro. iSplit; [done|].
    iSplitL "Hl"; [|iSplitL "Hc"; [|iSplitL "Ht"]].
    - assert (repeat #☠ (S n) = replicate (S n) #☠) as ->.
      { generalize (S n). intros k. induction k; simpl; congruence. }
      iAssert ([∗ list] i ↦ _ ∈ replicate (S n) #☠, in_block (l >> i))%I
        as "Hb'".
      { by rewrite (big_sepL_seq (λ i, in_block (l >> i))) length_replicate. }
      rewrite /cells /own_loc_na_vec.
      iCombine "Hl Hb'" as "H". rewrite -big_sepL_sep.
      iApply (big_sepL_impl with "H").
      by iIntros "!>" (i w [-> _]%lookup_replicate) "[$ $]".
    - iAssert ([∗ list] i ↦ _ ∈ replicate (S n) 0%nat,
        fill (l >> i) 1 0%nat)%I with "[Hc]" as "Hc".
      { by rewrite (big_sepL_seq (λ i, fill (l >> i) 1 0%nat))
          length_replicate. }
      iApply (big_sepL_impl with "Hc").
      by iIntros "!>" (i b [-> _]%lookup_replicate) "$".
    - done.
    - iExists γ. iSplit.
      { iDestruct (big_sepL_lookup _ _ O with "Hm") as "H0"; [done|].
        by rewrite shift_lblock_0. }
      iFrame "Ha". iExists true. iFrame.
  Qed.

  (** An allocation at the alignment 1. *)
  Lemma new_spec tid E n :
    ↑histN ⊆ E →
    {{{ True }}}
      new [ #n ] @ tid; E
    {{{ l, RET #l;
        cells l 1 (replicate n #☠) ∗ fills l 1 (replicate n 0%nat) ∗
        rests l n ∗ block l n 1 }}}.
  Proof.
    iIntros (? Φ) "_ Post". iApply (new_at_spec with "[//]"); [done|lia|].
    iIntros "!>" (l) "[_ H]". by iApply "Post".
  Qed.

  (** A free asks every cell of the block, whole, and the whole right. *)
  Lemma delete_spec tid E l ws :
    ↑histN ⊆ E →
    {{{ cells l 1 ws ∗ block l (length ws) 1 }}}
      delete [ #(length ws); #l ] @ tid; E
    {{{ RET #☠; True }}}.
  Proof.
    iIntros (? Φ) "[Hl Hb] Post".
    iDestruct (block_whole with "Hb") as "Hf". rewrite cells_own.
    wp_apply (wp_delete with "[$Hl Hf]"); [done..| |by iApply "Post"].
    iDestruct "Hf" as "[$|%Hn]". iRight. iPureIntro. lia.
  Qed.

  (** The allocator gives the word of zero and nothing else, or a new
      block at the alignment [a]. *)
  Lemma alloc_cells_spec tid E (a : Z) n :
    ↑histN ⊆ E → (0 < a < 2 ^ 64)%Z →
    {{{ True }}}
      alloc_cells a [ #n ] @ tid; E
    {{{ w, RET w;
        ⌜w = #0⌝ ∨ ∃ l, ⌜w = #l⌝ ∗
          ⌜(0 < addr l ∧ addr l + n < 2 ^ 64)%Z ∧ (a | addr l)%Z⌝ ∗
          cells l 1 (replicate n #☠) ∗
          fills l 1 (replicate n 0%nat) ∗ rests l n ∗ block l n 1 }}}.
  Proof.
    iIntros (?? Φ) "_ Post". wp_lam. wp_nd_int z. wp_op.
    case_bool_decide; wp_if.
    - iApply "Post". by iLeft.
    - wp_apply (new_at_spec with "[//]"); [done..|]. iIntros (l) "H".
      iApply "Post". iRight. iExists l. by iFrame.
  Qed.
End cells.

Global Typeclasses Opaque cell cells fill fills block in_block.
Global Typeclasses Opaque frame tower towers rest rests.
