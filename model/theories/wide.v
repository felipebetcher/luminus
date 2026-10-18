(** A load and a store of several bytes that are not atomic.

    The bytes of an integer are in memory lowest first. A load of [k] bytes
    is [k] loads of one byte and the join of what they give, highest first.
    A byte that is a piece of an address is read as that byte of the number
    of the address. A byte that is poison has no join: the load is stuck.

    A store of [k] bytes takes byte [j] of the word, for each [j] below
    [k], and stores it. The bytes of an address are its eight pieces. A
    load of an address joins eight pieces of one address, or eight zeros,
    and is stuck on anything else. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Import machine.
From luminus Require bytes.
From iris.prelude Require Import options.

(** The number that bytes are, lowest first. *)
Fixpoint le_num (ns : list Z) : Z :=
  match ns with
  | [] => 0
  | n :: ns => n + 256 * le_num ns
  end.

Lemma le_num_app ns n :
  le_num (ns ++ [n]) = (le_num ns + 256 ^ length ns * n)%Z.
Proof.
  induction ns as [|m ns IH]; simpl; [lia|].
  rewrite IH Nat2Z.inj_succ Z.pow_succ_r; lia.
Qed.

(** The number of [k] bytes from [l], under the number [acc]. *)
Definition load_int : val :=
  rec: "load" ["l"; "k"; "acc"] :=
    if: "k" ≤ #0 then "acc"
    else let: "j" := "k" - #1 in
         let: "b" := !("l" +ₗ "j") in
         let: "a" := BinOp JoinIntOp "acc" "b" in
         "load" ["l"; "j"; "a"].

Section wide.
  Context `{!noprolG Σ}.

  (** The load reads any part of the bytes, and gives the number they are. *)
  Lemma load_int_spec tid E l q (bs : list lit) (ns : list Z) (acc : Z) :
    ↑histN ⊆ E → Forall2 (λ b n, byte_num b = Some n) bs ns →
    {{{ l ↦∗{q} (LitV <$> bs) }}}
      load_int [ #l; #(length bs); #acc] @ tid; E
    {{{ RET #(acc * 256 ^ length bs + le_num ns);
        l ↦∗{q} (LitV <$> bs) }}}.
  Proof.
    intros ? Hbs. revert ns Hbs acc.
    induction bs as [|b bs IH] using rev_ind; intros ns Hbs acc Φ.
    - destruct ns as [|??]; [|by apply Forall2_length in Hbs].
      have -> : (acc * 256 ^ length (@nil lit) + le_num [] = acc)%Z
        by (simpl; lia).
      iIntros "H Post". wp_rec. wp_op.
      rewrite bool_decide_true; [|done]. wp_if. by iApply "Post".
    - apply Forall2_app_inv_l in Hbs as (ns' & ms & Hns & Hb & ->).
      destruct ms as [|n [|??]]; try by apply Forall2_length in Hb.
      apply Forall2_cons in Hb as [Hn _].
      iIntros "H Post". rewrite fmap_app own_loc_na_vec_app /=.
      rewrite own_loc_na_vec_singleton length_fmap length_app /=.
      iDestruct "H" as "[H Hb]".
      wp_rec. wp_op. rewrite bool_decide_false; [|lia]. wp_if.
      wp_op. wp_let. wp_op.
      have -> : (Z.of_nat (length bs + 1) - 1 = length bs)%Z by lia.
      rewrite Nat2Z.id. wp_read. wp_let.
      wp_bind (BinOp _ _ _).
      iAssert (WP BinOp JoinIntOp #acc #b @ tid; E
        {{ v, ⌜v = #(acc * 256 + n)⌝ }})%I as "W".
      { destruct b as [| |m|l' k| |]; simplify_eq/=.
        - case_decide; simplify_eq. wp_op. done.
        - case_decide; simplify_eq. wp_op. done. }
      iApply (wp_wand with "W"). iIntros (v) "->". wp_let.
      iApply (IH _ Hns with "H"). iIntros "!> H".
      iSpecialize ("Post" with "[$H $Hb]").
      rewrite le_num_app (Forall2_length _ _ _ Hns).
      have -> : (acc * 256 ^ (length ns' + 1)%nat +
          (le_num ns' + 256 ^ length ns' * n) =
          (acc * 256 + n) * 256 ^ length ns' + le_num ns')%Z; [|done].
      rewrite Nat2Z.inj_add Z.pow_add_r; lia.
  Qed.
End wide.

(** * A store of several bytes *)

(** The bytes of a number in memory, lowest first, and the pieces of an
    address. *)
Definition mem_int (z : Z) (k : nat) : list lit :=
  (λ j, LitInt (byte_of z j)) <$> seq 0 k.
Definition mem_loc (l : loc) (k : nat) : list lit := LitPiece l <$> seq 0 k.

Lemma mem_int_length z k : length (mem_int z k) = k.
Proof. by rewrite /mem_int length_fmap length_seq. Qed.
Lemma mem_loc_length l k : length (mem_loc l k) = k.
Proof. by rewrite /mem_loc length_fmap length_seq. Qed.

(** The numbers of the bytes of a number are its bytes, and those of the
    pieces of an address are the bytes of its number. *)
Lemma mem_int_nums z k :
  Forall2 (λ b n, byte_num b = Some n) (mem_int z k)
    ((λ j, byte_of z j) <$> seq 0 k).
Proof.
  rewrite /mem_int. apply Forall2_fmap, Forall_Forall2_diag, Forall_forall.
  intros j _. apply byte_num_int, byte_of_range.
Qed.

Lemma mem_loc_nums l k :
  (k ≤ 8)%nat →
  Forall2 (λ b n, byte_num b = Some n) (mem_loc l k)
    ((λ j, byte_of (addr l) j) <$> seq 0 k).
Proof.
  intros Hk. rewrite /mem_loc.
  apply Forall2_fmap, Forall_Forall2_diag, Forall_forall.
  intros j [_ Hj]%elem_of_seq. apply byte_num_piece. lia.
Qed.

(** The bytes of a number and the pieces of an address are bytes. *)
Lemma mem_int_bytes z k : Forall is_byte_val (LitV <$> mem_int z k).
Proof.
  rewrite /mem_int -list_fmap_compose. apply Forall_fmap, Forall_forall.
  intros j _. exact (byte_of_range z j).
Qed.

Lemma mem_loc_bytes l k : (k ≤ 8)%nat → Forall is_byte_val (LitV <$> mem_loc l k).
Proof.
  intros Hk. rewrite /mem_loc -list_fmap_compose. apply Forall_fmap, Forall_forall.
  intros j [_ Hj]%elem_of_seq. cbn. lia.
Qed.

(** The [k] low bytes of the word [w], stored from [l], highest first. The
    word is a number, or an address, whose bytes are its pieces. *)
Definition store_word : val :=
  rec: "store" ["l"; "k"; "w"] :=
    if: "k" ≤ #0 then #☠
    else let: "j" := "k" - #1 in
         let: "b" := BinOp ByteOp "w" "j" in
         ("l" +ₗ "j") <- "b";;
         "store" ["l"; "j"; "w"].

(** The first [k] bytes of an address, joined under [acc], highest first. *)
Definition load_ref_rest : val :=
  rec: "load" ["l"; "k"; "acc"] :=
    if: "k" ≤ #0 then "acc"
    else let: "j" := "k" - #1 in
         let: "b" := !("l" +ₗ "j") in
         let: "a" := BinOp JoinRefOp "acc" "b" in
         "load" ["l"; "j"; "a"].

(** The address that the eight bytes from [l] are. *)
Definition load_ref : val :=
  λ: ["l"],
    let: "b" := !("l" +ₗ #7) in
    let: "h" := UnOp HighOp "b" in
    load_ref_rest ["l"; #7; "h"].

Global Arguments mem_int : simpl never.
Global Arguments mem_loc : simpl never.

Section stores.
  Context `{!noprolG Σ}.

  (** A run of pieces, and a run of zeros, with one cell more. *)
  Lemma mem_loc_S l q (l' : loc) (k : nat) :
    l ↦∗{q} (LitV <$> mem_loc l' (S k)) ⊣⊢
    l ↦∗{q} (LitV <$> mem_loc l' k) ∗ (l >> k) ↦{q} #(LitPiece l' k).
  Proof.
    rewrite /mem_loc seq_S !fmap_app own_loc_na_vec_app.
    by rewrite !length_fmap length_seq own_loc_na_vec_singleton.
  Qed.

  Lemma zeros_S l q (k : nat) :
    l ↦∗{q} replicate (S k) #0 ⊣⊢ l ↦∗{q} replicate k #0 ∗ (l >> k) ↦{q} #0.
  Proof.
    rewrite replicate_S_end own_loc_na_vec_app.
    by rewrite length_replicate own_loc_na_vec_singleton.
  Qed.

  (** A store of a number over [k] cells leaves its [k] low bytes, lowest
      first. It takes the whole of the cells, whatever they hold. *)
  Lemma store_int_spec tid E l (vs : list val) (z : Z) :
    ↑histN ⊆ E →
    {{{ l ↦∗ vs }}}
      store_word [ #l; #(length vs); #z] @ tid; E
    {{{ RET #☠; l ↦∗ (LitV <$> mem_int z (length vs)) }}}.
  Proof.
    intros ?. induction vs as [|v vs IH] using rev_ind; intros Φ.
    - iIntros "H Post". wp_rec. wp_op.
      rewrite bool_decide_true; [|done]. wp_if. by iApply "Post".
    - iIntros "H Post". rewrite own_loc_na_vec_app own_loc_na_vec_singleton.
      rewrite length_app /=. iDestruct "H" as "[H Hb]".
      wp_rec. wp_op. rewrite bool_decide_false; [|lia]. wp_if.
      wp_op. wp_let.
      have -> : (Z.of_nat (length vs + 1) - 1 = length vs)%Z by lia.
      wp_op; [lia|]. wp_let. wp_op. rewrite !Nat2Z.id.
      have ? := byte_of_range z (length vs). wp_write.
      iApply (IH with "H"). iIntros "!> H". iApply "Post".
      rewrite Nat.add_1_r /mem_int seq_S !fmap_app own_loc_na_vec_app.
      rewrite !length_fmap length_seq own_loc_na_vec_singleton /=.
      iFrame.
  Qed.

  (** A store of an address over its eight cells leaves its pieces. *)
  Lemma store_ref_prefix tid E l (vs : list val) (l' : loc) :
    ↑histN ⊆ E → (length vs ≤ 8)%nat →
    {{{ l ↦∗ vs }}}
      store_word [ #l; #(length vs); #l'] @ tid; E
    {{{ RET #☠; l ↦∗ (LitV <$> mem_loc l' (length vs)) }}}.
  Proof.
    intros ?. induction vs as [|v vs IH] using rev_ind; intros Hlen Φ.
    - iIntros "H Post". wp_rec. wp_op.
      rewrite bool_decide_true; [|done]. wp_if. by iApply "Post".
    - rewrite length_app /= in Hlen.
      iIntros "H Post". rewrite own_loc_na_vec_app own_loc_na_vec_singleton.
      rewrite length_app /=. iDestruct "H" as "[H Hb]".
      wp_rec. wp_op. rewrite bool_decide_false; [|lia]. wp_if.
      wp_op. wp_let.
      have -> : (Z.of_nat (length vs + 1) - 1 = length vs)%Z by lia.
      wp_op; [lia|]. wp_let. wp_op. rewrite !Nat2Z.id. wp_write.
      iApply (IH with "H"); [lia|]. iIntros "!> H". iApply "Post".
      rewrite Nat.add_1_r /mem_loc seq_S !fmap_app own_loc_na_vec_app.
      rewrite !length_fmap length_seq own_loc_na_vec_singleton /=.
      iFrame.
  Qed.

  Lemma store_ref_spec tid E l (vs : list val) (l' : loc) :
    ↑histN ⊆ E → length vs = 8%nat →
    {{{ l ↦∗ vs }}}
      store_word [ #l; #8; #l'] @ tid; E
    {{{ RET #☠; l ↦∗ (LitV <$> mem_loc l' 8) }}}.
  Proof.
    intros ? Hlen Φ. iIntros "H Post".
    have -> : (8 = Z.of_nat (length vs))%Z by lia.
    iApply (store_ref_prefix with "H"); [done|lia|]. by rewrite Hlen.
  Qed.

  (** What is joined of an address so far, with [k] pieces still to
      join. *)
  Definition ref_part (l : loc) (k : nat) : lit :=
    match k with O => LitLoc l | S _ => LitPart l k end.

  Lemma load_ref_rest_spec tid E l q (l' : loc) (k : nat) :
    ↑histN ⊆ E →
    {{{ l ↦∗{q} (LitV <$> mem_loc l' k) }}}
      load_ref_rest [ #l; #k; #(ref_part l' k)] @ tid; E
    {{{ RET #l'; l ↦∗{q} (LitV <$> mem_loc l' k) }}}.
  Proof.
    intros ?. induction k as [|k IH]; intros Φ.
    - iIntros "H Post". wp_rec. wp_op.
      rewrite bool_decide_true; [|done]. wp_if. by iApply "Post".
    - iIntros "H Post". iDestruct (mem_loc_S with "H") as "[H Hb]".
      wp_rec. wp_op. rewrite bool_decide_false; [|lia]. wp_if.
      wp_op. wp_let. wp_op.
      have -> : (Z.of_nat (S k) - 1 = k)%Z by lia.
      rewrite Nat2Z.id. wp_read. wp_let.
      wp_bind (BinOp _ _ _).
      iAssert (WP BinOp JoinRefOp #(LitPart l' (S k)) #(LitPiece l' k)
        @ tid; E {{ v, ⌜v = #(ref_part l' k)⌝ }})%I as "W".
      { destruct k as [|k]; wp_op; done. }
      iApply (wp_wand with "W"). iIntros (v) "->". wp_let.
      iApply (IH with "H"). iIntros "!> H". iApply "Post".
      iApply mem_loc_S. iFrame.
  Qed.

  (** The load of an address reads any part of its eight pieces, and gives
      the address. *)
  Lemma load_ref_spec tid E l q (l' : loc) :
    ↑histN ⊆ E →
    {{{ l ↦∗{q} (LitV <$> mem_loc l' 8) }}}
      load_ref [ #l] @ tid; E
    {{{ RET #l'; l ↦∗{q} (LitV <$> mem_loc l' 8) }}}.
  Proof.
    intros ? Φ. iIntros "H Post".
    iDestruct (mem_loc_S with "H") as "[H Hb]". wp_lam. wp_op. wp_read. wp_let.
    wp_pure (UnOp _ _). wp_let.
    iApply (load_ref_rest_spec _ _ _ _ l' 7 with "H"); [done|].
    iIntros "!> H". iApply "Post". iApply (mem_loc_S _ _ _ 7). iFrame.
  Qed.

  (** Eight zero bytes are no address: the load gives the zero, the word
      of the constructor with no address of the one-word shape. *)
  Lemma load_ref_rest_zero tid E l q (k : nat) :
    ↑histN ⊆ E →
    {{{ l ↦∗{q} replicate k #0 }}}
      load_ref_rest [ #l; #k; #0] @ tid; E
    {{{ RET #0; l ↦∗{q} replicate k #0 }}}.
  Proof.
    intros ?. induction k as [|k IH]; intros Φ.
    - iIntros "H Post". wp_rec. wp_op.
      rewrite bool_decide_true; [|done]. wp_if. by iApply "Post".
    - iIntros "H Post". iDestruct (zeros_S with "H") as "[H Hb]".
      wp_rec. wp_op. rewrite bool_decide_false; [|lia]. wp_if.
      wp_op. wp_let. wp_op.
      have -> : (Z.of_nat (S k) - 1 = k)%Z by lia.
      rewrite Nat2Z.id. wp_read. wp_let. wp_op. wp_let.
      iApply (IH with "H"). iIntros "!> H". iApply "Post".
      iApply zeros_S. iFrame.
  Qed.

  Lemma load_ref_zero tid E l q :
    ↑histN ⊆ E →
    {{{ l ↦∗{q} replicate 8 #0 }}}
      load_ref [ #l] @ tid; E
    {{{ RET #0; l ↦∗{q} replicate 8 #0 }}}.
  Proof.
    intros ? Φ. iIntros "H Post".
    iDestruct (zeros_S _ _ 7 with "H") as "[H Hb]". wp_lam. wp_op. wp_read. wp_let.
    wp_pure (UnOp _ _). wp_let.
    iApply (load_ref_rest_zero _ _ _ _ 7 with "H"); [done|].
    iIntros "!> H". iApply "Post". iApply (zeros_S _ _ 7). iFrame.
  Qed.

  (** * [freeze] *)

  (** [FreezeOp] makes a number of any byte. The number of a byte that has
      one stays, and poison, or the name of a prophecy, gives some number
      below 256. *)
  Lemma freeze_spec tid E (b : lit) :
    is_byte b →
    {{{ True }}}
      UnOp FreezeOp #b @ tid; E
    {{{ (n : Z), RET #n;
        ⌜(0 ≤ n < 256)%Z ∧ ∀ m, byte_num b = Some m → n = m⌝ }}}.
  Proof.
    iIntros (Hb Φ) "_ Post". destruct b as [|?|n|l' k|??|p]; simpl in Hb; [|done|..|done|].
    - iApply (wp_freeze_poison with "[//]"). iIntros "!>" (n) "%".
      iApply "Post". iPureIntro. split; [done|]. by intros m [=].
    - wp_pure (UnOp _ _). iApply ("Post" $! n). iPureIntro. split; [done|].
      intros m. rewrite /= decide_True; [|done]. by intros [= <-].
    - wp_pure (UnOp _ _). iApply ("Post" $! (byte_of (addr l') k)).
      iPureIntro. split; [apply byte_of_range|].
      intros m. rewrite /= decide_True; [|done]. by intros [= <-].
    - iApply (wp_freeze_proph with "[//]"). iIntros "!>" (n) "%".
      iApply "Post". iPureIntro. split; [done|]. by intros m [=].
  Qed.

  (** What a store of a number leaves, a load of an integer reads back,
      modulo [256 ^ k]. *)
  Lemma le_num_bytes z (k : nat) :
    le_num ((λ j, byte_of z j) <$> seq 0 k) = (z `mod` 256 ^ k)%Z.
  Proof.
    induction k as [|k IH]; [by rewrite /= Z.mod_1_r|].
    rewrite seq_S fmap_app /= le_num_app IH length_fmap length_seq.
    rewrite bytes.byte_of_low. lia.
  Qed.
End stores.

Print Assumptions load_int_spec.
Print Assumptions store_int_spec.
Print Assumptions store_ref_spec.
Print Assumptions load_ref_spec.
Print Assumptions load_ref_zero.
Print Assumptions le_num_bytes.
Print Assumptions freeze_spec.
