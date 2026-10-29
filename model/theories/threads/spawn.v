(** [spawn] and [join] of [std/threads.lus].

    The library assumes them. Here they are two programs over [Fork] and an
    atomic cell that the two threads share, and their two signatures are
    two lemmas.

    The machine has no tuple, and a function gives one word. So a state and
    a result of several words go through memory, as the C ABI passes a
    large struct. The caller writes the state in cells it holds and gives
    their address, as C passes a struct by value. The caller of [join]
    gives the address of the place of the result, as C does with [sret].
    The backend lowers [spawn] and [join] per state and result, so each is
    a program for [ns] words of state and [nr] words of result. A word of
    the state or of the result is any byte, [any]. The tokens of the state
    are any proposition [P], which the fork moves to the new thread. The
    tokens of the result are a code [Q rs] over its words [rs], since they
    go through the invariant of the thread.

    [spawn] asks the allocator for one block of [8 + ns + nr] cells, at an
    address that 8 divides: a flag, which is a [u64] of eight bytes, the
    state, and the place of the result ([lang.md] section 5). The
    allocator may refuse: then [spawn] gives the zero, and the state is
    where the caller wrote it, with its tokens. That is [.Error] with
    [same]. The machine always forks, so the allocator is the only one that
    refuses. Else [spawn] stores 0 in the flag, copies the state into the
    block, and forks a thread. That thread runs the function on the address
    of the state and the address of the result, and then stores 1 in the
    flag at [.Release]. [spawn] gives the address of the block: the handle.

    [join] loads the flag at [.Acquire] until it reads 1, copies the result
    to the address it is given, and frees the block.

    The function takes the identity of its thread, its [Mask] at the top
    and its [Host], and gives the two back. [spawn] makes that [Host] from nothing,
    as the signature of the library does. [Host] has no reading in the
    model, so the lemma holds for any reading that holds with no premise:
    [⊢ Host]. [True] is one.

    The flag is a cell of [atomics/shared.v]. Its rule: 0 is [Held], by
    the new thread, which holds the [Turn]; 1 is [Final]. So the load that
    reads 1 has read the last write, and takes what that write published:
    the access to the state and to the result, what the function gave, and
    the half of the stake and of the [Seen] that the new thread held. With
    the two halves [join] cancels the invariant, the flag is a cell that is
    not atomic again, and the block is freed.

    The handle, [Thread(R)], holds a token that is held once. [join] puts
    it in the invariant in the place of what it takes. So a handle is
    joined once ([thread_once]). *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.base_logic.lib Require Import ghost_var.
From luminus.atomics Require Export shared.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Import builtin wide.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

Definition spawn (ns nr : nat) : val :=
  λ: ["run"; "state"],
    let: "h" := alloc_cells 8 [ #(8 + ns + nr)%nat ] in
    if: "h" = #0 then #0
    else
      store_word ["h"; #8; #0];;
      copy ["h" +ₗ #8; "state"; #ns];;
      Fork ("run" ["h" +ₗ #8; "h" +ₗ #(8 + ns)%nat];; StoreN 8 AcqRel "h" #1);;
      "h".

Definition join (ns nr : nat) : val :=
  rec: "join" ["h"; "result"] :=
    if: LoadN 8 AcqRel "h" then
      copy ["result"; "h" +ₗ #(8 + ns)%nat; #nr];;
      delete [ #(8 + ns + nr)%nat; "h"]
    else "join" ["h"; "result"].

(** A word of the state or of the result is any byte. *)
Lemma any_inj : Inj (=) (=) (λ v : val, v).
Proof. by intros ??. Qed.
Definition CAny {A} : tcode A val := CWord val (λ v, v) any_inj.

(** The rule of the flag. *)
Definition join_rule (z : Z) : phase :=
  match z with 0%Z => Held | _ => Final end.

Section spawn.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (h : loc) (γ : cell_name) (γj : gname) (Q : list val → code).
  Implicit Types (n : name) (tid : thread_id) (l : nat) (Φ : val → vProp).
  Implicit Types (P : vProp) (run w : val) (ws rs : list val).
  Local Typeclasses Transparent access owned.

  Definition any : type Σ := word val (λ v, v) (Inj0:=any_inj).

  (** The cells of an array of words, each full with its word. *)
  Definition words ws : list (content any) :=
    (λ w : val, Init (T:=any) w) <$> ws.

  Global Instance once_objective γj : Objective (once γj : vProp).
  Proof. rewrite /once. apply _. Qed.

  (** ** Runs of words *)

  Lemma words_rep ws q ws0 :
    array_rep any (words ws) q ws0 ⊣⊢ ⌜ws0 = ws ∧ Forall is_byte_val ws⌝.
  Proof.
    revert ws0. induction ws as [|w ws IH]; intros ws0; simpl.
    { iSplit; [iIntros (->); iPureIntro; split; [done|constructor]|by iIntros ([-> _])]. }
    setoid_rewrite IH. iSplit.
    - iIntros "(%ws1 & %ws2 & -> & [-> %Hw] & [-> %Hws])". iPureIntro.
      split; [done|]. by constructor.
    - iIntros ([-> Hb]). apply Forall_cons in Hb as [Hw Hws]. iExists [w], ws.
      iPureIntro. split_and!; done.
  Qed.

  (** An access to full words is the cells of the machine that hold
      them, with the marks and the erased part that stay. *)
  Lemma words_cells k (a : loc) ws q :
    access (array any k) a (Init (words ws)) q ⊢
    cells a q ws ∗
    (cells a q ws -∗ access (array any k) a (Init (words ws)) q).
  Proof.
    iIntros "[#Hp [(%ws0 & Hl & %Hk & Hr & _) Hf]]". rewrite words_rep.
    iDestruct "Hr" as %[-> Hb]. iFrame "Hl". iIntros "Hl". iFrame "Hp Hf".
    iExists ws. iFrame "Hl". rewrite /= words_rep. iPureIntro. split_and!; done.
  Qed.

  (** The copy of [k] words, from any part of a source of full words to
      the whole of a place of any content. *)
  Lemma copy_words tid E dst src (k : nat) ws q (c : content (array any k)) :
    ↑histN ⊆ E → length ws = k →
    {{{ access (array any k) src (Init (words ws)) q ∗
        access (array any k) dst c 1 }}}
      copy [ #dst; #src; #k ] @ tid; E
    {{{ RET #☠; access (array any k) src (Init (words ws)) q ∗
        access (array any k) dst (Init (words ws)) 1 }}}.
  Proof.
    iIntros (? <- Φ) "[Hs Hd] Post".
    iDestruct (words_cells with "Hs") as "[Hs Hsc]".
    iDestruct (cells_bytes with "Hs") as %Hb.
    iDestruct (access_put with "Hd") as (ws0) "(Hd & %Hlen & Hdc)".
    iApply wp_fupd.
    wp_apply (copy_spec with "[$Hs $Hd]"); [done|simpl in Hlen; lia|].
    iIntros "[Hs Hd]". iMod ("Hdc" $! ws (words ws) with "Hd [] ") as "Hd".
    { rewrite /= words_rep. iPureIntro. split_and!; [by rewrite length_fmap|done..]. }
    iModIntro. iApply "Post". iFrame "Hd". by iApply "Hsc".
  Qed.

  (** A state of one address: its eight pieces, stored and loaded as the
      eight bytes of a [Ref]. *)
  Lemma store_state tid E s (a : loc) :
    ↑histN ⊆ E →
    {{{ access (array any 8) s Uninit 1 }}}
      store_word [ #s; #8; #a] @ tid; E
    {{{ RET #☠; access (array any 8) s (Init (words (LitV <$> mem_loc a 8))) 1 }}}.
  Proof.
    iIntros (? Φ) "H Post".
    iDestruct (access_put with "H") as (ws0) "(Hl & %Hlen & Hclose)".
    simpl in Hlen. iDestruct (cells_vec_acc with "Hl") as "[Hl Hcells]".
    iApply wp_fupd.
    iApply (store_ref_spec with "Hl"); [done|lia|]. iIntros "!> Hl".
    iMod ("Hclose" $! (LitV <$> mem_loc a 8) (words (LitV <$> mem_loc a 8))
      with "[Hl Hcells] []") as "H".
    { iApply ("Hcells" with "[] [] Hl").
      - by rewrite length_fmap mem_loc_length.
      - iPureIntro. by apply mem_loc_bytes. }
    { remember (LitV <$> mem_loc a 8) as pw eqn:Hpw.
      rewrite /= words_rep. iPureIntro. subst pw.
      split_and!; first [done|by apply mem_loc_bytes]. }
    iModIntro. by iApply "Post".
  Qed.

  Lemma load_state tid E s (a : loc) q :
    ↑histN ⊆ E →
    {{{ access (array any 8) s (Init (words (LitV <$> mem_loc a 8))) q }}}
      load_ref [ #s] @ tid; E
    {{{ RET #a; access (array any 8) s (Init (words (LitV <$> mem_loc a 8))) q }}}.
  Proof.
    iIntros (? Φ) "H Post".
    iDestruct (words_cells with "H") as "[Hl Hclose]".
    iDestruct (cells_vec_acc with "Hl") as "[Hl Hcells]".
    iApply (load_ref_spec with "Hl"); [done|]. iIntros "!> Hl".
    iApply "Post". iApply "Hclose". iApply ("Hcells" with "[] [] Hl"); [done|].
    iPureIntro. by apply mem_loc_bytes.
  Qed.

  Lemma rests_app (a : loc) (k m : nat) :
    rests a (k + m) ⊣⊢ rests a k ∗ rests (a >> k) m.
  Proof.
    rewrite /rests seq_app big_sepL_app. f_equiv.
    rewrite (_ : seq (0 + k) m = Nat.add k <$> seq 0 m);
      [|by rewrite fmap_add_seq Nat.add_0_r].
    rewrite big_sepL_fmap. apply big_sepL_proper.
    intros i j _. by rewrite shift_lblock_assoc.
  Qed.

  (** A new block is a flag, the state and the place of the result, each
      empty. The flag is a cell of [u64], at an address that 8 divides. The
      block has the room the allocator gave it. *)
  Lemma block_parts h ns nr :
    (0 < addr h ∧ addr h + (8 + ns + nr)%nat < 2 ^ 64)%Z → (8 | addr h)%Z →
    cells h 1 (replicate (8 + ns + nr) #☠) ∗
    fills h 1 (replicate (8 + ns + nr) 0%nat) ∗ rests h (8 + ns + nr) ⊢ |==>
    access u64 h Uninit 1 ∗
    access (array any ns) (h >> 8) (Init (replicate ns Uninit)) 1 ∗
    access (array any nr) (h >> (8 + ns)) Uninit 1.
  Proof.
    iIntros (Hn Ha) "(Hc & Hf & Hr)".
    rewrite -!Nat.add_assoc !(replicate_add 8 (ns + nr)) cells_app fills_app
      (rests_app h 8 (ns + nr)) !length_replicate.
    iDestruct "Hc" as "[Hc Hc']". iDestruct "Hf" as "[Hf Hf']".
    iDestruct "Hr" as "[Hr Hr']".
    iMod (cells_poison_access u64 h with "[$Hc $Hf $Hr]") as "$".
    { apply placed_at_alloc. split; [simpl; lia|done]. }
    assert (ty_size (array any (ns + nr)) = ns + nr) as HN.
    { simpl. lia. }
    rewrite -HN. iMod (cells_poison_access with "[$Hc' $Hf' $Hr']") as "H".
    { rewrite /placed_at /aligned /fits_at HN addr_shift /=.
      split; [apply Z.mod_1_r|lia]. }
    iMod (spread with "H") as "H".
    iDestruct (array_eq _ _ (length (replicate ns (Uninit (T:=any))) +
      length (replicate nr (Uninit (T:=any))))
      _ _ (replicate ns Uninit ++ replicate nr Uninit) with "H")
      as "H".
    { rewrite !length_replicate. simpl. lia. }
    { by rewrite /= replicate_add. }
    rewrite array_app. iDestruct "H" as "(Hs & Hr)".
    rewrite !length_replicate /at_offset /= shift_lblock_assoc.
    iMod (gather with "Hr") as "Hr". iModIntro.
    rewrite (Nat.mul_1_r ns). iFrame "Hs Hr".
  Qed.

  (** ** What the invariant holds *)

  (** The state's cells, with any content. *)
  Definition state_code ns h : code :=
    PExist (λ c : option (list (option val)),
      PAtom (TAccess (CArray CAny ns) (h >> 8) c 1)).

  (** The result's cells, full with the words [rs], and what the family
      [Q] says comes with them. *)
  Definition result ns nr h Q : code :=
    PExist (λ rs : list val, PSep
      (PAtom (TAccess (CArray CAny nr) (h >> (8 + ns)) (Some (Some <$> rs)) 1))
      (Q rs)).

  Lemma words_code k (a : loc) rs :
    interp mask (PAtom (TAccess (CArray CAny k) a (Some (Some <$> rs)) 1)) ⊣⊢
    access (array any k) a (Init (words rs)) 1.
  Proof. rewrite access_code /tcontent tval_array /words -list_fmap_compose. done. Qed.

  Lemma words_code_in k (a : loc) rs :
    access (array any k) a (Init (words rs)) 1 ⊢
    interp mask (PAtom (TAccess (CArray CAny k) a (Some (Some <$> rs)) 1)).
  Proof. by rewrite words_code. Qed.

  Lemma words_code_out k (a : loc) rs :
    interp mask (PAtom (TAccess (CArray CAny k) a (Some (Some <$> rs)) 1)) ⊢
    access (array any k) a (Init (words rs)) 1.
  Proof. by rewrite words_code. Qed.

  (** Every content of the state's cells is the meaning of a code. *)
  Lemma state_content ns (c : content (array any ns)) :
    ∃ c', tcontent (CArray CAny ns) c' = c.
  Proof.
    destruct c as [|cs]; [by exists None|].
    exists (Some ((λ c : content any,
      match c with Uninit => None | Init v => Some v end) <$> cs)).
    rewrite /tcontent tval_array -list_fmap_compose. f_equal.
    rewrite -{2}(list_fmap_id cs). apply list_fmap_ext. by intros ? [|].
  Qed.

  (** What the new thread gives up with its last write: its half of the
      stake, its half of the [Seen], the state's cells, and the result. *)
  Definition given ns nr h γ Q n : code :=
    PSep (PStake n (DfracOwn (1/2)))
      (PSep (PAtom (TShare h γ (1/2))) (PSep (state_code ns h) (result ns nr h Q))).

  (** What each value of the flag guards. The flag holds 1 once the thread
      has ended, and then what the thread gave, or the token of the handle
      that took it. It holds no other value. *)
  Definition join_res ns nr h γ γj Q n (z : Z) : code :=
    match z with
    | 0%Z => PPure True
    | 1%Z => POr (POnce γj) (given ns nr h γ Q n)
    | _ => PPure False
    end.

  Definition join_inside ns nr h γ γj Q n : code :=
    shared_inside h γ join_rule (join_res ns nr h γ γj Q n).

  Lemma join_res_below ns nr h γ γj Q n l z :
    (∀ rs, below (Q rs) l) → below (join_res ns nr h γ γj Q n z) l.
  Proof.
    intros HQ. destruct z as [|[| |]|]; try done.
    split; [done|]. split; [done|]. split; [done|]. split; [done|].
    intros rs. split; [done|]. apply HQ.
  Qed.

  (** [Thread(R)]: the handle of a thread that gives a result with [Q]. It
      is no fact: it holds a token that is held once, a half of the stake
      and of the [Seen] of the flag, and the right to free the block. *)
  Definition thread ns nr h Q : vProp :=
    ∃ n γ γj, ⌜fam n = Shared⌝ ∗ invariant n (join_inside ns nr h γ γj Q n) ∗
      stake n (DfracOwn (1/2)) ∗ aseen h γ (1/2) ∗ once γj ∗
      block h (8 + ns + nr) 1.

  (** A handle is used once: two handles of one thread are not held. *)
  Lemma thread_once ns nr h Q : thread ns nr h Q -∗ thread ns nr h Q -∗ False.
  Proof.
    iIntros "(%n1 & %γ1 & %γj1 & _ & _ & _ & _ & _ & H1)
             (%n2 & %γ2 & %γj2 & _ & _ & _ & _ & _ & H2)".
    iCombine "H1 H2" as "H".
    iDestruct (block_bounded with "H") as %Hq; [lia|].
    by apply Qp.not_add_le_l in Hq.
  Qed.

  (** ** [spawn] *)

  (** The state is the words [ws] at [src], at any part, and [P], every
      token of it, which goes in by move. The function runs in a new
      thread, on the address of a copy of the state and the address of the
      empty place of the result. It has a [Mask] at the top, a [Host] and a
      [Blocking] of its own, which it gives back, and the state's cells with any content. It
      gives the words [rs] of the result in their place, with [Q rs].
      [spawn] gives the zero and [P] back, or the handle. The words at
      [src] are as they were in both cases. The level is any level above
      the depth of [Q]. *)
  Lemma spawn_spec (Host Blocking : vProp) ns nr P Q run src ws q l tid Φ :
    (⊢ Host) → (⊢ Blocking) → (∀ rs, below (Q rs) l) →
    access (array any ns) src (Init (words ws)) q -∗ P -∗
    (∀ tid' k ls lr, P -∗ closed (Thread k) -∗ Host -∗ Blocking -∗
      access (array any ns) ls (Init (words ws)) 1 -∗
      access (array any nr) lr Uninit 1 -∗
      vlwp tid' ⊤ (run [ #ls; #lr])%E (λ _,
        closed (Thread k) ∗ Host ∗ Blocking ∗ (∃ c, access (array any ns) ls c 1) ∗
        ∃ rs, access (array any nr) lr (Init (words rs)) 1 ∗
          interp mask (Q rs))) -∗
    (∀ w, access (array any ns) src (Init (words ws)) q -∗
      (⌜w = #0⌝ ∗ P ∨ ∃ h, ⌜w = #h⌝ ∗ thread ns nr h Q) -∗ Φ w) -∗
    vlwp tid ⊤ (spawn ns nr [of_val run; #src])%E Φ.
  Proof.
    iIntros (HHost HBlocking HQ) "Hsrc HP Hrun HΦ".
    iDestruct (access_array_len with "Hsrc") as %Hws.
    rewrite /words length_fmap in Hws. vlwp_rec.
    vlwp_bind (alloc_cells _ _). iApply vlwp_base; [done|].
    wp_apply (alloc_cells_spec with "[//]"); [done|lia|].
    iIntros (w) "[->|(%h & -> & [%Hroom %Hal] & Hc & Hf & Hr & Hb)]".
    { (* The allocator refused: the state is the caller's again. *)
      vlwp_let. vlwp_op. vlwp_if. iApply vlwp_value_into.
      iApply ("HΦ" with "Hsrc"). iLeft. by iFrame. }
    vlwp_let. vlwp_bind (BinOp _ _ _). iApply vlwp_base; [done|]. wp_op.
    vlwp_if.
    iMod (block_parts with "[$Hc $Hf $Hr]") as "(Hflag & Hs & Hres)"; [done|done|].
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer false 8 is_align_8 _ _ _ _ 0%Z with "Hflag");
      [done|by apply in_width_u64|].
    iIntros "Hflag". vlwp_seq. vlwp_op.
    vlwp_bind (copy _). iApply vlwp_base; [done|].
    wp_apply (copy_words with "[$Hsrc $Hs]"); [done..|].
    iIntros "[Hsrc Hs]". vlwp_seq.
    (* The flag becomes an atomic cell, and the invariant is made. *)
    iApply (vlwp_tracked _ _ _ _ (S l)); [done|]. iIntros "Hm".
    iMod (once_new (PROP:=vPropI Σ)) as (γj) "Hj".
    iMod (shared_create h join_rule (λ n γ, join_res ns nr h γ γj Q n) True%I
            (λ n _, stake n (DfracOwn 1)) 0%Z l (S l) with "Hflag [//] Hm")
      as (n γ) "([%Hn _] & #Hi & Hst & Hsh & [%t Ht] & $)".
    { intros. by apply join_res_below. }
    { lia. }
    { iIntros (n γ) "[_ $]". done. }
    iEval (rewrite -(Qp.div_2 1)) in "Hst".
    iDestruct (stake_split with "Hst") as "[Hst1 Hst2]".
    iDestruct (aseen_cut _ _ (1/2) (1/2) with "[Hsh]") as "[Hsh1 Hsh2]".
    { by rewrite Qp.div_2. }
    iModIntro.
    vlwp_bind (Fork _).
    iApply (vlwp_fork with "[HP Hrun Hs Hres Hst2 Hsh2 Ht]"); [done| |].
    { iIntros "!>" (tid' k) "Hroot". vlwp_op. vlwp_op. rewrite Nat2Z.id.
      vlwp_bind (App (of_val run) _).
      iApply (vlwp_wand with "[HP Hrun Hroot Hs Hres]").
      { iApply ("Hrun" with "HP Hroot [] [] Hs Hres"); [iApply HHost|iApply HBlocking]. }
      iIntros (w) "(_ & _ & _ & [%c Hs] & %rs & Hres & HQ)". vlwp_seq.
      destruct (state_content ns c) as [c' <-].
      (* The write of 1 publishes the state's cells, the result, and the
         half of the stake and of the [Seen] of this thread. *)
      iApply (shared_store _ _ _ _ _ _ _ AcqRel 1%Z _ _
                (access (array any ns) (h >> 8) (tcontent (CArray CAny ns) c') 1 ∗
                 access (array any nr) (h >> (8 + ns)) (Init (words rs)) 1 ∗
                 interp mask (Q rs))%I True%I
                with "Hi Hst2 Hsh2 Ht [$Hs $Hres $HQ]");
        [done|done|apply u64_byte; lia| |].
      { simpl. iIntros "((Hs & Hres & HQ) & Hst & Hsh) !>". iSplitL; [|done].
        iRight. iFrame "Hst Hsh". iSplitL "Hs"; [by iExists c'|].
        iExists rs. iFrame "HQ". by iApply words_code_in. }
      by iIntros "_ _ _". }
    iIntros "!>". vlwp_seq. iApply vlwp_value_into. iApply ("HΦ" with "Hsrc").
    iRight. iExists h. iSplit; [done|].
    iExists n, γ, γj. iFrame "Hi Hst1 Hsh1 Hj Hb". done.
  Qed.

  (** ** [join] *)

  (** [join] takes the handle, a [Blocking], and the whole access to the
      place of the result, with any content. It gives the [Blocking] back,
      writes the result there, and gives [Q] of it: what the function gave
      in its thread. The handle is not given back, and the block of the
      thread is freed. *)
  Lemma join_spec (Blocking : vProp) ns nr h Q dst (c : content (array any nr)) tid Φ :
    thread ns nr h Q -∗ Blocking -∗ access (array any nr) dst c 1 -∗
    (∀ rs, Blocking -∗ access (array any nr) dst (Init (words rs)) 1 -∗
      interp mask (Q rs) -∗ Φ #☠) -∗
    vlwp tid ⊤ (join ns nr [ #h; #dst])%E Φ.
  Proof.
    iIntros "(%n & %γ & %γj & %Hn & #Hi & Hst & Hsh & Hj & Hb) HB Hd HΦ".
    (* The loop does not touch the [Blocking]: it goes back with the result. *)
    iAssert (∀ rs, access (array any nr) dst (Init (words rs)) 1 -∗
               interp mask (Q rs) -∗ Φ #☠)%I with "[HB HΦ]" as "HΦ".
    { iIntros (rs) "Hd HQ". iApply ("HΦ" with "HB Hd HQ"). }
    iLöb as "IH". vlwp_rec. vlwp_bind (Wide _ _ _ _ _).
    iApply (shared_load _ _ _ _ _ _ _ AcqRel _ (once γj)
              (λ z, ⌜z = 1%Z⌝ ∗ interp mask (given ns nr h γ Q n))%I
              with "Hi Hst Hsh Hj"); [done|done| |].
    { intros z Hz. destruct z as [|[| |]|]; try done;
        try (by iIntros "[[] _]").
      iIntros "[[Hj'|Hg] Hj]".
      - iDestruct (once_exclusive with "Hj Hj'") as %[].
      - iModIntro. iSplitL "Hj"; [by iLeft|]. by iFrame. }
    iIntros (z t' V') "Hst Hsh _ _ _ Hcase".
    destruct (decide (join_rule z = Final)) as [Hf|Hf].
    - (* It read the write of 1 at [.Acquire]: that write is the last, and
         the thread has seen it. *)
      simpl. iDestruct "Hcase" as "(-> & Hst' & Hsh' & [%cs Hs] & %rs & Hres & HQ)".
      iDestruct (words_code_out with "Hres") as "Hres".
      iDestruct (access_array_len with "Hres") as %Hrs.
      rewrite /words length_fmap in Hrs.
      vlwp_pure (Case _ _). vlwp_op. rewrite Nat2Z.id.
      vlwp_bind (copy _). iApply vlwp_base; [done|].
      wp_apply (copy_words with "[$Hres $Hd]"); [done..|].
      iIntros "[Hres Hd]". vlwp_seq.
      (* The two halves of the stake and of the [Seen] end the invariant,
         and the flag is a cell that is not atomic again. *)
      iApply vlwp_hist_inv; [done|]. iIntros "#Hinv".
      iApply (vlwp_tracked _ _ _ _ (S (level n))); [done|]. iIntros "Hm".
      iAssert (stake n (DfracOwn 1)) with "[Hst Hst']" as "Hst".
      { rewrite -(Qp.div_2 1) stake_split Qp.div_2. iFrame. }
      iDestruct (aseen_join _ _ (1/2) (1/2) with "[$Hsh $Hsh']") as "Hsh".
      rewrite Qp.div_2.
      iMod (shared_cancel with "Hinv Hi Hst Hsh Hm") as (z) "(Hf & _ & $)";
        [done|lia|done|].
      iModIntro.
      iDestruct (access_u64_split with "Hf") as "(_ & Hf & _)".
      iDestruct (access_put with "Hs") as (ws1) "(Hs & %Hs & _)".
      iDestruct (access_put with "Hres") as (ws2) "(Hres & %Hr & _)".
      simpl in Hs, Hr.
      assert (length ((LitV <$> mem_int z 8) ++ ws1 ++ ws2) = 8 + (ns + nr)) as Hlen.
      { rewrite !length_app length_fmap mem_int_length. lia. }
      change (S (S (S (S (S (S (S (S (ns + nr))))))))) with (8 + (ns + nr)).
      rewrite -Hlen. iApply vlwp_base; [done|].
      wp_apply (delete_spec _ _ h ((LitV <$> mem_int z 8) ++ ws1 ++ ws2)
                  with "[Hf Hs Hres Hb]"); [done| |].
      { rewrite !cells_app shift_lblock_assoc length_fmap mem_int_length Hlen.
        replace (8 + length ws1) with (8 + ns) by lia.
        rewrite (_ : 8 + (ns + nr) = 8 + ns + nr); [|lia]. iFrame. }
      iIntros "_". iApply ("HΦ" with "Hd HQ").
    - (* The thread has not ended: the loop goes on. *)
      assert (z = 0%Z) as -> by by destruct z.
      vlwp_pure (Case _ _). iApply ("IH" with "Hst Hsh Hcase Hb Hd HΦ").
  Qed.
End spawn.

(** * A program *)

(** The state is the address of a cell. Adds one to the cell, and writes
    what the cell holds as the result. *)
Definition incr : val :=
  λ: ["s"; "r"],
    let: "d" := load_ref ["s"] in
    "d" <- !"d" + #1;;
    "r" <- !"d".

(** The access to the cell goes to the thread with the state, and comes
    back with the result. Where [spawn] refuses, the state comes back and
    the first thread runs [incr] itself. The last loads are not atomic:
    they are safe because [join] gave the access back. *)
Definition par_client : expr :=
  let: "d" := new [ #1] in
  "d" <- #0;;
  let: "s" := new [ #8] in
  store_word ["s"; #8; "d"];;
  let: "r" := new [ #1] in
  let: "h" := spawn 8 1 [incr; "s"] in
  (if: "h" = #0 then incr ["s"; "r"] else join 8 1 ["h"; "r"]);;
  !"d" + !"r".

Section client.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Implicit Types (data : loc) (tid : thread_id).

  (** The family of the result over the state [data]: the result is 1, and
      the access to the cell comes back, with 1 in it. *)
  Definition incr_result data (rs : list val) : code :=
    PSep (PPure (rs = [ #1])) (PAtom (TAccess CU8 data (Some 1%Z) 1)).

  Lemma incr_spec data ls lr tid Φ :
    access u8 data (Init 0%Z) 1 -∗
    access (array any 8) ls (Init (words (LitV <$> mem_loc data 8))) 1 -∗
    access (array any 1) lr Uninit 1 -∗
    (access u8 data (Init 1%Z) 1 -∗
      access (array any 8) ls (Init (words (LitV <$> mem_loc data 8))) 1 -∗
      access (array any 1) lr (Init (words [ #1])) 1 -∗ Φ #☠) -∗
    vlwp tid ⊤ (incr [ #ls; #lr])%E Φ.
  Proof.
    iIntros "Hd Hs Hr HΦ". iApply vlwp_base; [done|]. wp_rec.
    wp_apply (load_state with "Hs"); [done|]. iIntros "Hs". wp_let.
    wp_bind (!_)%E. wp_apply (read_one u8 with "Hd"); [done..|].
    iIntros (w) "[[_ %Hw] Hd]". simplify_eq/=. wp_op.
    wp_apply (store_one u8 _ _ _ _ 1%Z #1 with "[$Hd]"); [done..|].
    iIntros "Hd". wp_seq.
    wp_apply (read_one u8 with "Hd"); [done..|].
    iIntros (w) "[[_ %Hw] Hd]". simplify_eq/=.
    iMod (spread with "Hr") as "Hr". iDestruct (as_cell with "Hr") as "Hr".
    rewrite at_cell_0.
    wp_apply (store_one any _ _ _ _ #1 #1 with "[$Hr]"); [done..|].
    iIntros "Hr". iApply ("HΦ" with "Hd Hs [Hr]").
    iApply as_array. by rewrite at_cell_0.
  Qed.

  Lemma par_client_spec tid : ⊢ vlwp tid ⊤ par_client (λ v, ⌜v = #2⌝).
  Proof.
    rewrite /par_client.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin u8 with "[//]"); [done|]. iIntros (data) "[Hd _]".
    vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one u8 _ _ _ _ 0%Z #0 with "[$Hd]"); [done..|].
    iIntros "Hd". vlwp_seq.
    (* The state: eight words, the pieces of the address of the cell. *)
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin (array any 8) with "[//]"); [done|].
    iIntros (s) "[Hs _]". vlwp_let.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (store_state with "Hs"); [done|]. iIntros "Hs". vlwp_seq.
    (* The place of the result. *)
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin (array any 1) with "[//]"); [done|].
    iIntros (r) "[Hr _]". vlwp_let.
    vlwp_bind (spawn _ _ _).
    iApply (spawn_spec True True 8 1 (access u8 data (Init 0%Z) 1)
              (incr_result data) incr s (LitV <$> mem_loc data 8) 1 0 with "Hs Hd");
      [by iPureIntro|by iPureIntro|intros rs; by split| |].
    { iIntros (tid' k ls lr) "Hd Hroot _ _ Hs Hr".
      iApply (incr_spec with "Hd Hs Hr").
      iIntros "Hd Hs Hr". iFrame "Hroot". iSplit; [done|]. iSplit; [done|].
      iSplitL "Hs"; [by iExists _|]. iExists [ #1]. iFrame "Hr".
      iSplit; [done|]. iExact "Hd". }
    iIntros (w) "Hs [[-> Hd]|(%h & -> & Hh)]"; vlwp_let.
    - (* [spawn] refused: the state is back, and this thread runs. *)
      vlwp_op. vlwp_if.
      vlwp_bind (incr _). iApply (incr_spec with "Hd Hs Hr").
      iIntros "Hd _ Hr". vlwp_seq.
      iApply vlwp_base; [done|].
      rewrite /words /=. iDestruct (as_cell with "Hr") as "Hr".
      rewrite at_cell_0.
      wp_bind (!_)%E. wp_apply (read_one u8 with "Hd"); [done..|].
      iIntros (w) "[[_ %Hw] _]". simplify_eq/=.
      wp_apply (read_one any with "Hr"); [done..|].
      iIntros (w) "[[%Hw _] _]". simplify_eq/=. wp_op. done.
    - vlwp_bind (BinOp _ _ _). iApply vlwp_base; [done|]. wp_op. vlwp_if.
      vlwp_bind (join _ _ _). iApply (join_spec True with "Hh [//] Hr").
      iIntros (rs) "_ Hr [-> Hd]". vlwp_seq.
      iApply vlwp_base; [done|].
      rewrite /words /=. iDestruct (as_cell with "Hr") as "Hr".
      rewrite at_cell_0.
      wp_bind (!_)%E. wp_apply (read_one u8 with "Hd"); [done..|].
      iIntros (w) "[[_ %Hw] _]". simplify_eq/=.
      wp_apply (read_one any with "Hr"); [done..|].
      iIntros (w) "[[%Hw _] _]". simplify_eq/=. wp_op. done.
  Qed.
End client.

(** No thread of the program is ever stuck, and its result is 2. *)
Theorem par_client_safe : safe par_client (λ v, v = #2).
Proof.
  apply (soundness_invariants Empty_set). iIntros (Σ Hm Ha Hc Hl _ tid) "_ _".
  iApply par_client_spec.
Qed.
