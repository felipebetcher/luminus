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
From luminus Require Import wide.
From iris.prelude Require Import options.

Section instructions.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (T : type Σ) (l : loc) (q : Qp) (ws : list val) (n i : nat).
  Local Typeclasses Transparent access owned.

  (** * A cell *)

  (** [read]: any part, a full content of class [*]. [Full(content)] is
      [Init v] with [v] filled. That the value is filled is not used: the
      words of an empty cell inside it are words too. The access stays. *)
  Lemma read T tid E l v q (Φ : list val → vProp) :
    ↑histN ⊆ E → Copy T → ty_filled T v →
    access T l (Init v) q -∗
    (∀ ws, ty_rep T v 1 ws -∗ access T l (Init v) q -∗ Φ ws) -∗
    loads tid E l (ty_size T) Φ.
  Proof.
    iIntros (?? _) "[#Hp [(%ws & Hl & #Hv) Hf]] Post".
    iDestruct (ty_rep_size with "Hv") as %<-.
    iApply (loads_spec with "Hl"); [done|]. iIntros "Hl !>".
    iApply ("Post" with "[] [Hl Hf]"); [by iApply copy_part|].
    iFrame "Hp Hf". iExists ws. by iFrame.
  Qed.

  (** The whole access to a full cell is its cells and its value. The
      cells come back as an access to an empty cell: the value moved out
      with its tokens, and its erased part goes. *)
  Lemma access_take T l v :
    access T l (Init v) 1 ⊢
    ∃ ws, cells l 1 ws ∗ ty_rep T v 1 ws ∗
      (cells l 1 ws ==∗ access T l Uninit 1).
  Proof.
    iIntros "[#Hp [(%ws & Hl & Hv) [Hf Hg]]]". iExists ws. iFrame "Hl".
    iDestruct (ty_rep_size with "Hv") as %Hlen.
    iDestruct (ty_fill_size with "Hv") as %Hfill.
    iDestruct (ty_ghost_heights with "Hv") as %Hg. iFrame "Hv".
    iIntros "Hl".
    iMod (fills_update _ _ (ty_empty T) with "Hf") as "$".
    { by rewrite ty_empty_size. }
    iMod (towers_update _ _ (content_ghost T Uninit) with "Hg") as "$".
    { by rewrite /= blanks_heights. }
    iModIntro. iFrame "Hp". iExists ws. by iFrame.
  Qed.

  (** The whole access to a cell is its cells, with any content. The cells
      come back with the words of a value as an access to that value: its
      marks and its erased part are set. *)
  Lemma access_put T l (c : content T) :
    access T l c 1 ⊢
    ∃ ws0, cells l 1 ws0 ∗ ⌜length ws0 = ty_size T⌝ ∗
      (∀ ws v, cells l 1 ws -∗ ty_rep T v 1 ws ==∗ access T l (Init v) 1).
  Proof.
    iIntros "[#Hp [(%ws0 & Hl & Hc) [Hf Hg]]]". iExists ws0. iFrame "Hl".
    iDestruct (content_rep_size with "Hc") as %?.
    iDestruct (content_fill_size with "Hc") as %?.
    iDestruct (content_ghost_heights with "Hc") as %?.
    iSplit; [done|]. iIntros (ws v) "Hl Hv".
    iDestruct (ty_fill_size with "Hv") as %?.
    iDestruct (ty_ghost_heights with "Hv") as %?.
    iMod (fills_update _ _ (ty_fill T v) with "Hf") as "$"; [congruence|].
    iMod (towers_update _ _ (ty_ghost T v) with "Hg") as "$"; [congruence|].
    iModIntro. iFrame "Hp". iExists ws. iFrame.
  Qed.

  (** [move_out]: the whole access and a full content. The value moves out
      with its tokens, and the cell is left empty. That it is filled is not
      used. *)
  Lemma move_out T tid E l v (Φ : list val → vProp) :
    ↑histN ⊆ E → ty_filled T v →
    access T l (Init v) 1 -∗
    (∀ ws, ty_rep T v 1 ws -∗ access T l Uninit 1 -∗ Φ ws) -∗
    loads tid E l (ty_size T) Φ.
  Proof.
    iIntros (? _) "H Post".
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
    iDestruct (ty_rep_byte with "Hv") as %?.
    iApply (stores_spec with "Hl"); [done|congruence|done|]. iIntros "Hl".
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
    iIntros (?? HT Φ) "[#Hp [(%ws & Hl & #Hv) Hf]] Post".
    iDestruct (ty_rep_size with "Hv") as %Hlen. rewrite HT in Hlen.
    destruct ws as [|w [|??]]; simplify_eq/=. rewrite cells_singleton.
    iApply (load_spec with "Hl"); [done|]. iIntros "!> Hl". iApply "Post".
    iSplit; [by iApply copy_part|]. iFrame "Hp Hf". iExists [w].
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
    iDestruct (ty_rep_byte with "Hv") as %Hw. rewrite Forall_singleton in Hw.
    iApply wp_fupd.
    iApply (store_spec _ _ _ _ w with "Hl"); [done|exact Hw|]. iIntros "!> Hl".
    iMod ("Hclose" $! [w] with "[Hl] Hv") as "H".
    { by rewrite cells_singleton. }
    iModIntro. by iApply "Post".
  Qed.

  (** * A cell of an array *)

  (** [read_at]. *)
  Lemma read_at T tid E n l (cs : list (content T)) q i v
      (Φ : list val → vProp) :
    ↑histN ⊆ E → Copy T → (i < n)%nat → cs !! i = Some (Init v) →
    ty_filled T v →
    access (array T n) l (Init cs) q -∗
    (∀ ws, ty_rep T v 1 ws -∗ access (array T n) l (Init cs) q -∗ Φ ws) -∗
    loads tid E (at_cell T l i) (ty_size T) Φ.
  Proof.
    iIntros (?? _ Hi Hv) "H Post".
    iDestruct (array_acc with "H") as "[Hi Hclose]"; [done|].
    iApply (read with "Hi"); [done..|]. iIntros (ws) "Hv Hi".
    iApply ("Post" with "Hv"). iSpecialize ("Hclose" with "Hi").
    by rewrite list_insert_id.
  Qed.

  (** [move_out_at]: the cell [i] is left empty. *)
  Lemma move_out_at T tid E n l (cs : list (content T)) i v
      (Φ : list val → vProp) :
    ↑histN ⊆ E → (i < n)%nat → cs !! i = Some (Init v) → ty_filled T v →
    access (array T n) l (Init cs) 1 -∗
    (∀ ws, ty_rep T v 1 ws -∗
      access (array T n) l (Init (<[i := Uninit]> cs)) 1 -∗ Φ ws) -∗
    loads tid E (at_cell T l i) (ty_size T) Φ.
  Proof.
    iIntros (? _ Hi Hv) "H Post".
    iDestruct (array_acc with "H") as "[Hi Hclose]"; [done|].
    iApply (move_out with "Hi"); [done..|]. iIntros (ws) "Hv Hi".
    iApply ("Post" with "Hv"). by iApply "Hclose".
  Qed.

  (** A store at an index, over any content of that cell. *)
  Lemma store_at T tid E n l (cs : list (content T)) i v ws (Φ : vProp) :
    ↑histN ⊆ E → (i < n)%nat →
    access (array T n) l (Init cs) 1 -∗ ty_rep T v 1 ws -∗
    (access (array T n) l (Init (<[i := Init v]> cs)) 1 -∗ Φ) -∗
    stores tid E (at_cell T l i) ws Φ.
  Proof.
    iIntros (? Hi) "H Hv Post". iDestruct (access_array_len with "H") as %Hn.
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

  (** * A value of several bytes *)

  Lemma bytes_vals (bs : list byte) :
    (λ b, LitV (byte_lit b)) <$> bs = LitV <$> (byte_lit <$> bs).
  Proof. by rewrite -list_fmap_compose. Qed.

  (** A load of an integer is [load_int] over its bytes, and gives the
      pattern of its value: the value itself where it is unsigned. Any part
      reads. *)
  Lemma read_integer s k Hk tid E l z q :
    ↑histN ⊆ E →
    {{{ access (integer s k Hk) l (Init z) q }}}
      load_int [ #l; #k; #0] @ tid; E
    {{{ RET #(z `mod` 256 ^ k); access (integer s k Hk) l (Init z) q }}}.
  Proof.
    iIntros (? Φ) "[#Hp [(%ws & Hl & %Hz) Hf]] Post". destruct Hz as [Hr ->].
    iEval (rewrite bytes_vals num_bytes_lit) in "Hl".
    iDestruct (cells_bytes with "Hl") as %Hbs.
    iDestruct (cells_vec_acc with "Hl") as "[Hl Hclose]".
    have Hk' : Z.of_nat k = Z.of_nat (length (mem_int z k))
      by rewrite mem_int_length.
    rewrite Hk'.
    iApply (load_int_spec with "Hl"); [done|apply mem_int_nums|].
    iIntros "!> Hl". rewrite mem_int_length le_num_bytes Z.mul_0_l Z.add_0_l.
    iApply "Post". iFrame "Hp Hf". iExists _. iSplitL.
    - iApply ("Hclose" with "[] [//] Hl"). by rewrite !length_fmap.
    - iPureIntro. split; [done|]. by rewrite bytes_vals num_bytes_lit.
  Qed.

  (** A [u64] is a number below [2 ^ 64]. *)
  Lemma u64_byte (z : Z) : (0 ≤ z < 256)%Z → (0 ≤ z < 2 ^ 64)%Z.
  Proof. rewrite (_ : (2 ^ 64 = 18446744073709551616)%Z); [lia|done]. Qed.
  Lemma in_width_u64 (z : Z) : (0 ≤ z < 2 ^ 64)%Z → in_width false 8 z.
  Proof. by rewrite /in_width (_ : (256 ^ 8 = 2 ^ 64)%Z). Qed.

  (** A load of a [u64] gives its value. *)
  Lemma read_u64 tid E l z q :
    ↑histN ⊆ E →
    {{{ access u64 l (Init z) q }}}
      load_int [ #l; #8; #0] @ tid; E
    {{{ RET #z; access u64 l (Init z) q }}}.
  Proof.
    iIntros (? Φ) "H Post".
    iAssert (⌜in_width false 8 z⌝ ∗ access u64 l (Init z) q)%I with "[H]"
      as "[%Hz H]".
    { iDestruct "H" as "[#Hp [(%ws & Hl & %Hw) Hf]]". destruct Hw as [Hz Hws].
      iSplit; [done|]. iFrame "Hp Hf". iExists ws. by iFrame. }
    iApply (read_integer with "H"); [done|]. iIntros "!> H".
    rewrite Z.mod_small; [by iApply "Post"|done].
  Qed.

  (** A store of an integer is [store_word] of its [k] bytes, over any
      content. *)
  Lemma write_integer s k Hk tid E l (c : content (integer s k Hk)) z :
    ↑histN ⊆ E → in_width s k z →
    {{{ access (integer s k Hk) l c 1 }}}
      store_word [ #l; #k; #z] @ tid; E
    {{{ RET #☠; access (integer s k Hk) l (Init z) 1 }}}.
  Proof.
    iIntros (? Hz Φ) "H Post".
    iDestruct (access_put with "H") as (ws0) "(Hl & %Hlen & Hclose)".
    simpl in Hlen. iDestruct (cells_vec_acc with "Hl") as "[Hl Hcells]".
    iApply wp_fupd.
    have Hk' : Z.of_nat k = Z.of_nat (length ws0) by rewrite Hlen.
    rewrite Hk'.
    iApply (store_int_spec with "Hl"); [done|]. iIntros "!> Hl".
    iMod ("Hclose" $! (LitV <$> mem_int z (length ws0)) z
      with "[Hl Hcells] []") as "H".
    { iApply ("Hcells" with "[] [] Hl");
        [by rewrite length_fmap mem_int_length|iPureIntro; apply mem_int_bytes]. }
    { iPureIntro. split; [done|]. by rewrite Hlen bytes_vals num_bytes_lit. }
    iModIntro. by iApply "Post".
  Qed.

  (** Byte [j] of a number below [k] bytes is that byte of its low [k]
      bytes. *)
  Lemma byte_of_mod_pow z (k j : nat) :
    (j < k)%nat → byte_of (z `mod` 256 ^ k) j = byte_of z j.
  Proof.
    intros Hj. rewrite /byte_of.
    have E : (256 ^ k = 256 ^ j * 256 ^ (k - j))%Z.
    { rewrite -Z.pow_add_r; [|lia|lia]. by rewrite (_ : (j + (k - j))%Z = k); [|lia]. }
    have Hb : (0 < 256 ^ j)%Z by apply Z.pow_pos_nonneg; lia.
    have Hc : (0 < 256 ^ (k - j))%Z by apply Z.pow_pos_nonneg; lia.
    rewrite E Z.rem_mul_r; [|lia|lia].
    rewrite (Z.mul_comm (256 ^ j)) Z.div_add; [|lia].
    rewrite (Z.div_small (z `mod` 256 ^ j)); [|by apply Z.mod_pos_bound].
    rewrite Z.add_0_l. apply Z.mod_mod_divide.
    rewrite (_ : (k - j = 1 + (k - j - 1))%Z); [|lia]. rewrite Z.pow_add_r; [|lia|lia].
    apply Z.divide_factor_l.
  Qed.

  Lemma mem_int_mod z (k : nat) : mem_int (z `mod` 256 ^ k) k = mem_int z k.
  Proof.
    rewrite /mem_int. apply list_fmap_ext. intros i j Hj.
    apply lookup_seq in Hj as [-> Hj]. by rewrite byte_of_mod_pow.
  Qed.

  (** A store of any number in an unsigned integer of [k] bytes writes its
      [k] low bytes: the integer is the number modulo [256 ^ k]. *)
  Lemma write_integer_mod k Hk tid E l (c : content (integer false k Hk)) z :
    ↑histN ⊆ E →
    {{{ access (integer false k Hk) l c 1 }}}
      store_word [ #l; #k; #z] @ tid; E
    {{{ RET #☠; access (integer false k Hk) l (Init (z `mod` 256 ^ k)) 1 }}}.
  Proof.
    iIntros (? Φ) "H Post".
    iDestruct (access_put with "H") as (ws0) "(Hl & %Hlen & Hclose)".
    simpl in Hlen. iDestruct (cells_vec_acc with "Hl") as "[Hl Hcells]".
    iApply wp_fupd. subst k.
    iApply (store_int_spec with "Hl"); [done|]. iIntros "!> Hl".
    iMod ("Hclose" $! (LitV <$> mem_int z (length ws0)) (z `mod` 256 ^ length ws0)
      with "[Hl Hcells] []") as "H".
    { iApply ("Hcells" with "[] [] Hl");
        [by rewrite length_fmap mem_int_length|iPureIntro; apply mem_int_bytes]. }
    { iPureIntro. split.
      - rewrite /in_width. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
      - by rewrite bytes_vals num_bytes_lit mem_int_mod. }
    iModIntro. by iApply "Post".
  Qed.

  (** A load of an address is [load_ref] over its eight pieces. *)
  Lemma read_ref T tid E l l' q :
    ↑histN ⊆ E →
    {{{ access (ref T) l (Init l') q }}}
      load_ref [ #l] @ tid; E
    {{{ RET #l'; access (ref T) l (Init l') q }}}.
  Proof.
    iIntros (? Φ) "[#Hp [(%ws & Hl & %Hz) Hf]] Post". destruct Hz as [Hr ->].
    iEval (rewrite bytes_vals pieces_lit) in "Hl".
    iDestruct (cells_bytes with "Hl") as %Hbs.
    iDestruct (cells_vec_acc with "Hl") as "[Hl Hclose]".
    iApply (load_ref_spec with "Hl"); [done|].
    iIntros "!> Hl". iApply "Post". iFrame "Hp Hf". iExists _. iSplitL.
    - iApply ("Hclose" with "[] [//] Hl"). by rewrite !length_fmap.
    - iPureIntro. split; [done|]. by rewrite bytes_vals pieces_lit.
  Qed.

  (** A store of an address is [store_word] of its eight pieces. The
      address has the bound of [T]. *)
  Lemma write_ref T tid E l (c : content (ref T)) l' :
    ↑histN ⊆ E → fits_at (ty_size T) l' →
    {{{ access (ref T) l c 1 }}}
      store_word [ #l; #8; #l'] @ tid; E
    {{{ RET #☠; access (ref T) l (Init l') 1 }}}.
  Proof.
    iIntros (? Hz Φ) "H Post".
    iDestruct (access_put with "H") as (ws0) "(Hl & %Hlen & Hclose)".
    simpl in Hlen. iDestruct (cells_vec_acc with "Hl") as "[Hl Hcells]".
    iApply wp_fupd.
    iApply (store_ref_spec with "Hl"); [done..|]. iIntros "!> Hl".
    iMod ("Hclose" $! (LitV <$> mem_loc l' 8) l' with "[Hl Hcells] []") as "H".
    { iApply ("Hcells" with "[] [] Hl");
        [by rewrite length_fmap mem_loc_length|iPureIntro; by apply mem_loc_bytes]. }
    { iPureIntro. split; [done|]. by rewrite bytes_vals pieces_lit. }
    iModIntro. by iApply "Post".
  Qed.

  (** Eight zero bytes, as the machine writes them. *)
  Lemma zeros_lit : byte_lit <$> replicate 8 (Num 0) = mem_int 0 8.
  Proof. done. Qed.

  (** A load of the one-word shape gives the address, or the zero. *)
  Lemma read_option_ref T tid E l o q :
    ↑histN ⊆ E →
    {{{ access (option_ref T) l (Init o) q }}}
      load_ref [ #l] @ tid; E
    {{{ RET (match o with None => #0 | Some l' => #l' end);
        access (option_ref T) l (Init o) q }}}.
  Proof.
    iIntros (? Φ) "[#Hp [(%ws & Hl & %Hz) Hf]] Post". destruct Hz as [Hr ->].
    iEval (rewrite bytes_vals) in "Hl".
    iDestruct (cells_bytes with "Hl") as %Hbs.
    iDestruct (cells_vec_acc with "Hl") as "[Hl Hclose]".
    destruct o as [l'|].
    - iEval (change (opt_bytes (Some l')) with (pieces l'); rewrite pieces_lit)
        in "Hl". iApply (load_ref_spec with "Hl"); [done|].
      iIntros "!> Hl". iApply "Post". iFrame "Hp Hf". iExists _. iSplitL.
      + iApply ("Hclose" with "[] [//] Hl"). by rewrite !length_fmap.
      + iPureIntro. split; [done|]. by rewrite bytes_vals /opt_bytes pieces_lit.
    - iApply (load_ref_zero with "Hl"); [done|].
      iIntros "!> Hl". iApply "Post". iFrame "Hp Hf". iExists _. iSplitL.
      + iApply ("Hclose" with "[] [//] Hl"). done.
      + iPureIntro. split; [done|]. done.
  Qed.

  (** A store of the one-word shape: the pieces of the address, or eight
      zeros. *)
  Lemma write_option_ref T tid E l (c : content (option_ref T)) o :
    ↑histN ⊆ E → opt_ok (ty_size T) o →
    {{{ access (option_ref T) l c 1 }}}
      store_word [ #l; #8; match o with None => #0 | Some l' => #l' end]
        @ tid; E
    {{{ RET #☠; access (option_ref T) l (Init o) 1 }}}.
  Proof.
    iIntros (? Hz Φ) "H Post".
    iDestruct (access_put with "H") as (ws0) "(Hl & %Hlen & Hclose)".
    simpl in Hlen. iDestruct (cells_vec_acc with "Hl") as "[Hl Hcells]".
    iApply wp_fupd. destruct o as [l'|].
    - iApply (store_ref_spec with "Hl"); [done..|]. iIntros "!> Hl".
      iMod ("Hclose" $! (LitV <$> mem_loc l' 8) (Some l')
        with "[Hl Hcells] []") as "H".
      { iApply ("Hcells" with "[] [] Hl");
        [by rewrite length_fmap mem_loc_length|iPureIntro; by apply mem_loc_bytes]. }
      { iPureIntro. split; [done|]. by rewrite bytes_vals /opt_bytes pieces_lit. }
      iModIntro. by iApply "Post".
    - have H8 : 8%Z = Z.of_nat (length ws0) by rewrite Hlen.
      rewrite H8. iApply (store_int_spec with "Hl"); [done|].
      iIntros "!> Hl".
      iMod ("Hclose" $! (LitV <$> mem_int 0 (length ws0)) None
        with "[Hl Hcells] []") as "H".
      { iApply ("Hcells" with "[] [] Hl");
        [by rewrite length_fmap mem_int_length|iPureIntro; apply mem_int_bytes]. }
      { iPureIntro. split; [done|]. by rewrite Hlen bytes_vals /opt_bytes zeros_lit. }
      iModIntro. by iApply "Post".
  Qed.

  (** * Addresses inside an array *)

  (** [index]: the address of the cell [i] of an array of [n]. It is an
      addition. The bound is not used: the machine adds any offset. *)
  Lemma index T n tid E l i :
    ↑histN ⊆ E → (i < n)%nat →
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
