(** The number of an address: [address], [with_address], [expose],
    [from_exposed], [==] on two addresses, and [placed]; and the size and
    the alignment of a type as words, [size_word] and [align_word].

    On the machine the blocks are placed at numbers by a function fixed
    once, [place]. The number of an address is the number of the first cell
    of its block plus its offset ([addr]). A number counts bytes, as the
    size of a type does. An allocation is made at the alignment of its
    type, so an access is at an aligned address.

    An allocation gives cells whose numbers no live cell has. So two live
    cells have two numbers, and the machine keeps that beside its state
    ([numbers_apart]).

    The machine keeps the addresses it exposed. [expose:] adds one, and
    [fromexposed:] gives, of a number, the exposed address that is live and
    has that number. The compiled program has the same two instructions:
    [ptrtoint] and [inttoptr]. *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus.atomics Require Export shared.
From luminus Require Import access instructions builtin wide.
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

  (** [size_word] and [align_word]: the size and the alignment of [T] as a
      word. The backend writes each as a constant of the instance, read off
      the table of layouts, which is no step of the machine: the word is the
      number. It refuses a type whose size does not fit in 64 bits, so that
      bound is no premise of the program. *)
  Lemma size_word_spec tid E T Φ :
    (Z.of_nat (ty_size T) < 2 ^ 64)%Z →
    Φ #(Z.of_nat (ty_size T)) ⊢ vlwp tid E #(Z.of_nat (ty_size T)) Φ.
  Proof. iIntros (_) "H". iApply (vlwp_value _ _ _ (LitV _)). iExact "H". Qed.

  Lemma align_word_spec tid E T Φ :
    Φ #(Z.of_nat (ty_align T)) ⊢ vlwp tid E #(Z.of_nat (ty_align T)) Φ.
  Proof. iIntros "H". iApply (vlwp_value _ _ _ (LitV _)). iExact "H". Qed.

  (** [address_offset]: the range that starts at the cell [from] of an
      array is [from] cells after the array, at any count. *)
  Lemma address_offset T l from :
    addr (at_offset T l from) = (addr l + Z.of_nat (from * ty_size T))%Z.
  Proof. by rewrite /at_offset addr_shift. Qed.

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

  (** [outer]: the record whose field at the offset [o] is at
      [at_field l o]. The checker writes the call as the form [Outer],
      which is the address of the record by conversion. The backend gives
      the address [o] bytes before the field, in its allocation: the number
      of the address of the field, less [o], as an address of that
      allocation. It asks no token and touches no cell. *)
  Lemma outer_spec tid E l (o : nat) Φ :
    ▷ Φ #l ⊢
      vlwp tid E (#(at_field l o) withnumber: ((numberof: #(at_field l o)) - #(Z.of_nat o))) Φ.
  Proof.
    iIntros "H".
    vlwp_bind (UnOp _ _). iApply address_spec. iNext.
    vlwp_pure (BinOp _ _ _).
    iApply with_address_spec. iIntros "!>" (l' [-> _]).
    assert (with_address (at_field l o) (addr (at_field l o) - Z.of_nat o) = l) as ->;
      [|done].
    rewrite /at_field addr_shift.
    replace (addr l + o - o)%Z with (addr l) by lia.
    destruct l as [b i]. rewrite /with_address /addr /=. f_equal. lia.
  Qed.

  (** [Exposed(T, at)]: the address [l] of a cell of [T], which has a size,
      was exposed. The machine keeps the addresses it exposed, and this is
      the part of that set that holds [l]. It is ghost state, so it holds
      at every view. *)
  Definition exposed T l : vProp := ⌜(0 < ty_size T)%nat⌝ ∗ ⎡ exposed_own l ⎤.

  Global Instance exposed_persistent T l : Persistent (exposed T l).
  Proof. apply _. Qed.
  Global Instance exposed_timeless T l : Timeless (exposed T l).
  Proof. apply _. Qed.
  Global Instance exposed_objective T l : Objective (exposed T l).
  Proof. apply _. Qed.

  (** [expose]: the number of the address of an access, of any part, of a
      type that has a size. The access comes back, and the address is
      exposed. *)
  Lemma expose_spec T tid E l (c : content T) q Φ :
    ↑histN ⊆ E → (0 < ty_size T)%nat →
    access T l c q -∗
    ▷ (access T l c q -∗ exposed T l -∗ Φ #(addr l)) -∗
    vlwp tid E (expose: #l) Φ.
  Proof.
    iIntros (? Hsize) "H Post". iApply vlwp_base; [done|].
    iApply (wp_expose _ _ _ q
      (access T l c q ∗ ▷ (access T l c q -∗ exposed T l -∗ Φ #(addr l)))%I
      with "[$H $Post]"); [done|..].
    - iIntros "(H & _)". by iApply (access_live with "H").
    - iIntros "(H & Post) !> #He". iApply ("Post" with "H"). by iSplit.
  Qed.

  (** [from_exposed]: the address that a number means. It is the exposed
      address of that number whose cell is there, and the access says that
      the cell of [l] is there: two live cells have two numbers. The
      access comes back. *)
  Lemma from_exposed_spec T tid E l (c : content T) q a Φ :
    ↑histN ⊆ E → a = addr l →
    exposed T l -∗ access T l c q -∗ ▷ (access T l c q -∗ Φ #l) -∗
    vlwp tid E (fromexposed: #a) Φ.
  Proof.
    iIntros (? ->) "[%Hsize #He] H Post". iApply vlwp_base; [done|].
    iApply (wp_from_exposed _ _ _ q
      (access T l c q ∗ ▷ (access T l c q -∗ Φ #l))%I with "[$He $H $Post]");
      [done|..].
    - iIntros "(H & _)". by iApply (access_live with "H").
    - iIntros "(H & Post) !>". by iApply ("Post" with "H").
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

  (** [placed]: the address of an access of any type is aligned for its
      type ([aligned]), its number is not zero, and the cell ends below
      [2^64]. These are the facts the access carries: they come from the
      allocation, which is at the alignment of the type and ends below
      [2^64], and a cell of no size has them too. Each cell of the access
      is inside its allocation. *)
  Lemma placed T l (c : content T) q :
    access T l c q ⊢
    ⌜aligned T l ∧ (0 < addr l)%Z ∧ (addr l + ty_size T < 2 ^ 64)%Z⌝ ∗
    ⌜#l ≠ #0⌝ ∗ [∗ list] k ∈ seq 0 (ty_size T), in_block (l >> k).
  Proof.
    iIntros "H". iDestruct (access_placed with "H") as %[? [? ?]].
    iDestruct (access_in_block with "H") as "[$ $]". by iPureIntro.
  Qed.

  (** ** A program *)

  (** It allocates a cell, exposes its address, makes the address again from
      the number, writes through it and reads back, and compares the address
      with itself. *)
  Definition renumber : expr :=
    let: "c" := new_at 8 [ #8] in
    let: "a" := expose: "c" in
    let: "d" := fromexposed: "a" in
    store_word ["d"; #8; #7];;
    let: "x" := load_int ["d"; #8; #0] in
    let: "e" := "c" =ₙ "d" in
    "x" + "e".

  Lemma renumber_spec tid : ⊢ vlwp tid ⊤ renumber (λ v, ⌜v = #8⌝).
  Proof.
    rewrite /renumber.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin u64 with "[//]"); [done|]. iIntros (c) "[Hc _]".
    vlwp_let.
    vlwp_bind (UnOp _ _). iApply (expose_spec with "Hc"); [done|simpl; lia|].
    iIntros "!> Hc #He". vlwp_let.
    vlwp_bind (UnOp _ _). iApply (from_exposed_spec with "He Hc"); [done..|].
    iIntros "!> Hc". vlwp_let.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer false 8 is_align_8 _ _ _ _ 7%Z with "Hc");
      [done|by apply in_width_u64, u64_byte|].
    iIntros "Hc". vlwp_seq.
    vlwp_bind (load_int _). iApply vlwp_base; [done|].
    wp_apply (read_u64 with "Hc"); [done|]. iIntros "Hc". vlwp_let.
    vlwp_bind (BinOp EqAddrOp _ _). iApply eq_ref_spec. iNext.
    rewrite bool_decide_true; [|done]. vlwp_let.
    vlwp_op. by iApply (vlwp_value _ _ _ (LitV _)).
  Qed.

  (** It allocates two cells and compares their addresses. Both cells are
      live, so the two numbers differ. *)
  Definition two_cells : expr :=
    let: "c" := new_at 8 [ #8] in
    let: "b" := new_at 8 [ #8] in
    "c" =ₙ "b".

  Lemma two_cells_spec tid : ⊢ vlwp tid ⊤ two_cells (λ v, ⌜v = #false⌝).
  Proof.
    rewrite /two_cells.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin u64 with "[//]"); [done|]. iIntros (c) "[Hc _]".
    vlwp_let.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin u64 with "[//]"); [done|]. iIntros (b) "[Hb _]".
    vlwp_let.
    iApply (numbers_apart u64 u64 with "Hc Hb"); [done|simpl; lia..|].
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
