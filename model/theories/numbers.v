(** The number of an address: [address], [with_address], [expose],
    [from_exposed], [==] on two addresses, and [placed].

    On the machine the blocks are placed at numbers by a function fixed
    once, [place]. The number of an address is the number of the first cell
    of its block plus its offset ([addr]). A number counts cells: a cell is
    one word, so every address is aligned.

    An address keeps its block when it is made from a number: the
    instruction that makes it takes the address it means as an operand,
    which a compiled program does not have. So nothing here depends on
    which addresses were exposed.

    An allocation gives cells whose numbers no live cell has. So two live
    cells have two numbers, and the machine keeps that beside its state
    ([numbers_apart]). *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus.atomics Require Export shared.
From luminus Require Import access instructions builtin.
From luminus.threads Require Import soundness.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.

Section numbers.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (l : loc) (a : Z) (q : Qp).
  Implicit Types (tid : thread_id) (E : coPset) (Φ : val → vProp).

  (** [address]: the number of an address. It asks no token. *)
  Lemma address_spec tid E l Φ :
    ▷ Φ #(addr l) ⊢ vlwp tid E (numberof: #l) Φ.
  Proof.
    iIntros "H". vlwp_pure (UnOp _ _). by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  (** [with_address]: the address of the same allocation whose number is
      [a]. The signature asks that [a] is not zero. The premise is not
      used: the machine gives an address for every number, and an access
      is what says that an address has a cell. *)
  Lemma with_address_spec tid E l a Φ :
    ▷ (∀ l', ⌜l' = with_address l a ∧ addr l' = a ∧ l'.1 = l.1⌝ -∗ Φ #l') ⊢
    vlwp tid E (#l withnumber: #a) Φ.
  Proof.
    iIntros "H".
    vlwp_op. iApply (vlwp_value _ _ _ (LitV _)). iApply "H". iPureIntro.
    split; [done|]. split; [apply with_address_addr|done].
  Qed.

  (** The two laws of [with_address]: the number an address has gives the
      address back, and the last number wins. *)
  Lemma with_address_address l : with_address l (addr l) = l.
  Proof. apply with_address_same. Qed.
  Lemma with_address_with_address l a b :
    with_address (with_address l a) b = with_address l b.
  Proof. apply with_address_twice. Qed.

  (** [Exposed(at)]: the number of the address [l] was given out. On this
      machine an address made from a number keeps its block, so nothing
      depends on what was exposed, and the token says nothing. *)
  Definition exposed l : vProp := True.

  Global Instance exposed_persistent l : Persistent (exposed l).
  Proof. apply _. Qed.
  Global Instance exposed_timeless l : Timeless (exposed l).
  Proof. apply _. Qed.
  Global Instance exposed_objective l : Objective (exposed l).
  Proof. apply _. Qed.

  (** [expose]: the number of the address of an access, of any part. The
      access comes back, and the address is exposed. *)
  Lemma expose_spec T tid E l (c : content T) q Φ :
    access T l c q -∗
    ▷ (access T l c q -∗ exposed l -∗ Φ #(addr l)) -∗
    vlwp tid E (numberof: #l) Φ.
  Proof.
    iIntros "H Post". iApply address_spec. iNext. by iApply ("Post" with "H").
  Qed.

  (** [from_exposed]: the address that a number means. The address is
      erased in the program and is an operand here; its number is the one
      the program gives. *)
  Lemma from_exposed_spec tid E l a Φ :
    a = addr l →
    exposed l -∗ ▷ Φ #l -∗ vlwp tid E (#a ataddress: #l) Φ.
  Proof.
    iIntros (->) "_ H".
    vlwp_op. by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  (** [==] on two addresses compares their numbers. It does not say that
      the two addresses are one. *)
  Lemma eq_ref_spec tid E l1 l2 Φ :
    ▷ Φ #(bool_decide (addr l1 = addr l2)) ⊢ vlwp tid E (#l1 =ₙ #l2) Φ.
  Proof.
    iIntros "H". vlwp_op. by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  (** Inside one allocation the comparison is exact: two addresses of one
      block with one number are one address. *)
  Lemma eq_ref_same_block l1 l2 :
    l1.1 = l2.1 → bool_decide (addr l1 = addr l2) = bool_decide (l1 = l2).
  Proof.
    intros ?. apply bool_decide_ext. split; [by apply addr_inj_block|by intros ->].
  Qed.

  (** Two cells that are both live have two numbers. So where each of the
      two addresses has an access to a cell, of any part, the comparison of
      their numbers says whether the two addresses are one. The machine
      keeps this as a fact of its memory: an allocation gives cells whose
      numbers no live cell has. *)
  Lemma numbers_apart T1 T2 tid E l1 l2 (c1 : content T1) (c2 : content T2)
      q1 q2 Φ :
    ↑histN ⊆ E → (0 < ty_size T1)%nat → (0 < ty_size T2)%nat →
    access T1 l1 c1 q1 -∗ access T2 l2 c2 q2 -∗
    ▷ (access T1 l1 c1 q1 -∗ access T2 l2 c2 q2 -∗
       Φ #(bool_decide (l1 = l2))) -∗
    vlwp tid E (#l1 =ₙ #l2) Φ.
  Proof.
    iIntros (???) "H1 H2 Post". iApply vlwp_base; [done|].
    iApply (wp_eq_addr_live _ _ _ _ q1 q2
      (access T1 l1 c1 q1 ∗ access T2 l2 c2 q2 ∗
       ▷ (access T1 l1 c1 q1 -∗ access T2 l2 c2 q2 -∗
          Φ #(bool_decide (l1 = l2))))%I with "[$H1 $H2 $Post]"); [done|..].
    - iIntros "(H & _ & _) !>". by iApply (access_live with "H").
    - iIntros "(_ & H & _) !>". by iApply (access_live with "H").
    - iIntros "(H1 & H2 & Post) !>". iApply ("Post" with "H1 H2").
  Qed.

  (** [placed]: the address of an access to a cell is not null, the cell
      ends below [2^64], it is inside its allocation, and its number is the
      number of the first cell of its allocation plus its index there. The
      first cell of an allocation is at offset 0 of its block, so its number
      is [place] of the block, and the index of a cell is its offset. The
      address is aligned for every type: a number counts cells. *)
  Lemma placed T l (c : content T) q :
    (0 < ty_size T)%nat →
    access T l c q ⊢
    ⌜(0 < addr l)%Z ∧ (addr l + ty_size T < 2 ^ 64)%Z ∧ (0 ≤ l.2)%Z ∧
     addr l = (place l.1 + l.2)%Z⌝ ∗
    ⌜#l ≠ #0⌝ ∗ [∗ list] k ∈ seq 0 (ty_size T), in_block (l >> k).
  Proof.
    iIntros (?) "H". iDestruct (access_in_block with "H") as "[% #Hb]".
    iDestruct (big_sepL_lookup _ _ O O with "Hb") as "H0".
    { apply lookup_seq. split; [done|lia]. }
    iDestruct (big_sepL_lookup _ _ (ty_size T - 1) (ty_size T - 1)%nat
      with "Hb") as "H1".
    { apply lookup_seq. split; [done|lia]. }
    rewrite shift_lblock_0. iDestruct (in_block_offset with "H0") as %?.
    iDestruct (in_block_number with "H1") as %[_ Hend].
    rewrite addr_shift in Hend.
    iSplit; [|by iSplit]. iPureIntro.
    pose proof (place_pos l.1). rewrite /addr in Hend |- *. lia.
  Qed.

  (** ** A program *)

  (** It allocates a cell, takes the number of its address, makes the
      address again from the number, writes through it and reads back, and
      compares the address with itself. *)
  Definition renumber : expr :=
    let: "c" := new [ #1] in
    let: "a" := numberof: "c" in
    let: "d" := "a" ataddress: "c" in
    "d" <- #7;;
    let: "x" := !"d" in
    let: "e" := "c" =ₙ "d" in
    "x" + "e".

  Lemma renumber_spec tid : ⊢ vlwp tid ⊤ renumber (λ v, ⌜v = #8⌝).
  Proof.
    rewrite /renumber.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (c) "[Hc _]".
    vlwp_let.
    vlwp_bind (UnOp _ _). iApply (expose_spec with "Hc").
    iIntros "!> Hc #He". vlwp_let.
    vlwp_bind (BinOp _ _ _). iApply (from_exposed_spec with "He"); [done|].
    iNext. vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 7%Z #7 with "[$Hc]"); [done..|].
    iIntros "Hc". vlwp_seq.
    vlwp_bind (! _)%E. iApply vlwp_base; [done|].
    wp_apply (read_one int with "Hc"); [done..|].
    iIntros (w) "[%Hw Hc]". simplify_eq/=. vlwp_let.
    vlwp_bind (BinOp EqAddrOp _ _). iApply eq_ref_spec. iNext.
    rewrite bool_decide_true; [|done]. vlwp_let.
    vlwp_op. by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  (** It allocates two cells and compares their addresses. Both cells are
      live, so the two numbers differ. *)
  Definition two_cells : expr :=
    let: "c" := new [ #1] in
    let: "b" := new [ #1] in
    "c" =ₙ "b".

  Lemma two_cells_spec tid : ⊢ vlwp tid ⊤ two_cells (λ v, ⌜v = #false⌝).
  Proof.
    rewrite /two_cells.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (c) "[Hc _]".
    vlwp_let.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (b) "[Hb _]".
    vlwp_let.
    iApply (numbers_apart int int with "Hc Hb"); [done|simpl; lia..|].
    iIntros "!> Hc Hb". destruct (decide (c = b)) as [->|Hne].
    - iDestruct (join_part with "[$Hc $Hb]") as "H".
      iDestruct (bounded with "H") as %Hq; [simpl; lia|].
      by apply Qp.not_add_le_l in Hq.
    - by rewrite bool_decide_false.
  Qed.
End numbers.

Global Typeclasses Opaque exposed.

(** No thread of the program is ever stuck, and it gives 8. *)
Theorem renumber_safe : safe renumber (λ v, v = #8).
Proof.
  apply (soundness_invariants Empty_set). iIntros (Σ Hm Ha Hc Hl _ tid) "_ _".
  iApply renumber_spec.
Qed.

(** No thread of the program is ever stuck, and it gives the word of
    false. *)
Theorem two_cells_safe : safe two_cells (λ v, v = #false).
Proof.
  apply (soundness_invariants Empty_set). iIntros (Σ Hm Ha Hc Hl _ tid) "_ _".
  iApply two_cells_spec.
Qed.
