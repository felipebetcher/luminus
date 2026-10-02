(** [spawn] and [join] of [std/threads.lus].

    The library assumes them. Here they are two programs over [Fork] and an
    atomic cell that the two threads share, and their two signatures are
    two lemmas.

    [spawn] makes a block of two cells, a flag and a place for the result,
    and forks a thread that runs the function on the state, stores the
    result, and then stores 1 in the flag at [.Release]. [join] loads the
    flag at [.Acquire] until it reads 1, loads the result, and frees the
    block.

    The flag is a cell of [atomics/shared.v]. Its rule: 0 is [Held], by
    the new thread, which holds the [Turn]; 1 is [Final]. So the load that
    reads 1 has read the last write, and takes what that write published:
    the access to the result, what the function gave, and the half of the
    stake and of the [Seen] that the new thread held. With the two halves
    [join] cancels the invariant, the flag is a cell that is not atomic
    again, and the block is freed.

    The handle, [Thread(R)], holds a token that is held once. [join] puts
    it in the invariant in the place of what it takes. So a handle is
    joined once ([thread_once]). *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.base_logic.lib Require Import ghost_var.
From luminus.atomics Require Export shared.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Import builtin.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

Definition spawn : val :=
  λ: ["run"; "state"],
    let: "h" := new [ #2] in
    "h" <- #0;;
    Fork (("h" +ₗ #1) <- "run" ["state"];; "h" <-ʳᵉˡ #1);;
    "h".

Definition join : val :=
  rec: "join" ["h"] :=
    if: !ᵃᶜ"h" then
      let: "r" := !("h" +ₗ #1) in
      delete [ #2; "h"];;
      "r"
    else "join" ["h"].

(** A result is one word, of any kind. *)
Lemma any_inj : Inj (=) (=) (λ v : val, v).
Proof. by intros ??. Qed.
Definition CAny : tcode := CWord val (λ v, v) any_inj.

(** The rule of the flag. *)
Definition join_rule (z : Z) : phase :=
  match z with 0%Z => Held | _ => Final end.

Section spawn.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (h : loc) (γ : cell_name) (γj : gname) (Q : val → code).
  Implicit Types (n : name) (tid : thread_id) (l : nat) (Φ : val → vProp).
  Implicit Types (P : vProp) (run s w : val).

  Definition any : type Σ := word val (λ v, v) (Inj0:=any_inj).

  Global Instance once_objective γj : Objective (once γj : vProp).
  Proof. rewrite /once. apply _. Qed.

  (** ** What the invariant holds *)

  (** What the write of 1 published: the access to the result, and what the
      family [Q] says comes with the result. *)
  Definition result h Q : code :=
    PExist (λ w : val, PSep (PAtom (TAccess CAny (h >> 1) (Some w) 1)) (Q w)).

  (** What the new thread gives up with its last write: its half of the
      stake, its half of the [Seen], and the result. *)
  Definition given h γ Q n : code :=
    PSep (PStake n (DfracOwn (1/2)))
      (PSep (PAtom (TShare h γ (1/2))) (result h Q)).

  (** What each value of the flag guards. The flag holds 1 once the thread
      has ended, and then what the thread gave, or the token of the handle
      that took it. It holds no other value. *)
  Definition join_res h γ γj Q n (z : Z) : code :=
    match z with
    | 0%Z => PPure True
    | 1%Z => POr (POnce γj) (given h γ Q n)
    | _ => PPure False
    end.

  Definition join_inside h γ γj Q n : code :=
    shared_inside h γ join_rule (join_res h γ γj Q n).

  Lemma join_res_below h γ γj Q n l z :
    (∀ w, below (Q w) l) → below (join_res h γ γj Q n z) l.
  Proof.
    intros HQ. destruct z as [|[| |]|]; try done.
    split; [done|]. split; [done|]. split; [done|]. intros w.
    split; [done|]. apply HQ.
  Qed.

  (** [Thread(R)]: the handle of a thread that gives a result with [Q]. It
      is no fact: it holds a token that is held once, a half of the stake
      and of the [Seen] of the flag, and the right to free the block. *)
  Definition thread h Q : vProp :=
    ∃ n γ γj, ⌜fam n = Shared⌝ ∗ invariant n (join_inside h γ γj Q n) ∗
      stake n (DfracOwn (1/2)) ∗ aseen h γ (1/2) ∗ once γj ∗ block h 2 1.

  (** A handle is used once: two handles of one thread are not held. *)
  Lemma thread_once h Q : thread h Q -∗ thread h Q -∗ False.
  Proof.
    iIntros "(%n1 & %γ1 & %γj1 & _ & _ & _ & _ & _ & H1)
             (%n2 & %γ2 & %γj2 & _ & _ & _ & _ & _ & H2)".
    iCombine "H1 H2" as "H".
    iDestruct (block_bounded with "H") as %Hq; [lia|].
    by apply Qp.not_add_le_l in Hq.
  Qed.

  (** ** [spawn] *)

  (** The state goes in by move: [P] is every token of it. The function
      runs in a new thread, with a [RootMask] of its own that it gives
      back, and what it gives is [Q] of its result. [spawn] gives the
      handle. The level is any level above the depth of [Q]. *)
  Lemma spawn_spec P Q run s l tid Φ :
    (∀ w, below (Q w) l) →
    P -∗
    (∀ tid' k, P -∗ closed (Thread k) -∗
      vlwp tid' ⊤ (run [of_val s])%E
        (λ w, interp mask (Q w) ∗ closed (Thread k))) -∗
    (∀ h, thread h Q -∗ Φ #h) -∗
    vlwp tid ⊤ (spawn [of_val run; of_val s])%E Φ.
  Proof.
    iIntros (HQ) "HP Hrun HΦ". vlwp_rec.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin (record [int; any]) with "[//]"); [done|].
    iIntros (h) "[Hh Hb]".
    rewrite (record_uninit_cut_mend [int; any] [0; 1]%nat); [|done].
    iDestruct "Hh" as "(_ & Hf & Hr & _)". rewrite shift_lblock_0. vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 0%Z #0 with "[$Hf]"); [done..|].
    iIntros "Hf". vlwp_seq.
    (* The flag becomes an atomic cell, and the invariant is made. *)
    iApply (vlwp_tracked _ _ _ _ (S l)); [done|]. iIntros "Hm".
    iMod (once_new (PROP:=vPropI Σ)) as (γj) "Hj".
    iMod (shared_create h join_rule (λ n γ, join_res h γ γj Q n) True%I
            (λ n _, stake n (DfracOwn 1)) 0%Z l (S l) with "Hf [//] Hm")
      as (n γ) "([%Hn _] & #Hi & Hs & Hsh & [%t Ht] & $)".
    { intros. by apply join_res_below. }
    { lia. }
    { iIntros (n γ) "[_ $]". done. }
    rewrite -{2}(Qp.div_2 1). iDestruct (stake_split with "Hs") as "[Hs1 Hs2]".
    iDestruct (aseen_cut _ _ (1/2) (1/2) with "[Hsh]") as "[Hsh1 Hsh2]".
    { by rewrite Qp.div_2. }
    iModIntro.
    vlwp_bind (Fork _).
    iApply (vlwp_fork with "[HP Hrun Hr Hs2 Hsh2 Ht]"); [done| |].
    { iIntros "!>" (tid' k) "Hroot". vlwp_op.
      vlwp_bind (App (of_val run) _).
      iApply (vlwp_wand with "[HP Hrun Hroot]");
        [iApply ("Hrun" with "HP Hroot")|].
      iIntros (w) "[HQ _]".
      vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
      wp_apply (store_one any _ _ _ _ w w with "[$Hr]"); [done..|].
      iIntros "Hr". vlwp_seq.
      (* The write of 1 publishes the result, and the half of the stake
         and of the [Seen] of this thread. *)
      iApply (shared_store _ _ _ _ _ _ _ AcqRel 1%Z _ _
                (access any (h >> 1) (Init w) 1 ∗ interp mask (Q w))%I True%I
                with "Hi Hs2 Hsh2 Ht [$Hr $HQ]"); [done|done| |].
      { simpl. iIntros "((Hr & HQ) & Hs & Hsh) !>". iSplitL; [|done].
        iRight. iFrame "Hs Hsh". iExists w. iFrame. }
      by iIntros "_ _ _". }
    iIntros "!>". vlwp_seq. iApply vlwp_value_into. iApply "HΦ".
    iExists n, γ, γj. iFrame "Hi Hs1 Hsh1 Hj". iSplit; [done|].
    by rewrite /frame.
  Qed.

  (** ** [join] *)

  (** [join] takes the handle and gives the result with [Q] of it: what
      the function gave in its thread. The handle is not given back, and
      the block of the thread is freed. *)
  Lemma join_spec h Q tid Φ :
    thread h Q -∗ (∀ w, interp mask (Q w) -∗ Φ w) -∗
    vlwp tid ⊤ (join [ #h])%E Φ.
  Proof.
    iIntros "(%n & %γ & %γj & %Hn & #Hi & Hs & Hsh & Hj & Hb) HΦ".
    iLöb as "IH". vlwp_rec. vlwp_bind (!ᵃᶜ _)%E.
    iApply (shared_load _ _ _ _ _ _ _ AcqRel _ (once γj)
              (λ z, ⌜z = 1%Z⌝ ∗ interp mask (given h γ Q n))%I
              with "Hi Hs Hsh Hj"); [done|done| |].
    { intros z Hz. destruct z as [|[| |]|]; try done;
        try (by iIntros "[[] _]").
      iIntros "[[Hj'|Hg] Hj]".
      - iDestruct (once_exclusive with "Hj Hj'") as %[].
      - iModIntro. iSplitL "Hj"; [by iLeft|]. by iFrame. }
    iIntros (z t' V') "Hs Hsh _ _ Hcase".
    destruct (decide (join_rule z = Final)) as [Hf|Hf].
    - (* It read the write of 1 at [.Acquire]: that write is the last, and
         the thread has seen it. *)
      simpl. iDestruct "Hcase" as "(-> & Hs' & Hsh' & %w & Hr & HQ)".
      vlwp_pure (Case _ _). vlwp_op.
      vlwp_bind (!_)%E. iApply vlwp_base; [done|].
      wp_apply (read_one any with "Hr"); [done..|].
      iIntros (w') "[%Hw Hr]". simpl in Hw. simplify_eq. vlwp_let.
      (* The two halves of the stake and of the [Seen] end the invariant,
         and the flag is a cell that is not atomic again. *)
      iApply vlwp_hist_inv; [done|]. iIntros "#Hinv".
      iApply (vlwp_tracked _ _ _ _ (S (level n))); [done|]. iIntros "Hm".
      iAssert (stake n (DfracOwn 1)) with "[Hs Hs']" as "Hs".
      { rewrite -(Qp.div_2 1) stake_split Qp.div_2. iFrame. }
      iDestruct (aseen_join _ _ (1/2) (1/2) with "[$Hsh $Hsh']") as "Hsh".
      rewrite Qp.div_2.
      iMod (shared_cancel with "Hinv Hi Hs Hsh Hm") as (z) "(Hf & _ & $)";
        [done|lia|done|].
      iModIntro.
      vlwp_bind (delete _). iApply vlwp_base; [done|].
      iDestruct (access_word_cell with "Hf") as "Hf".
      iDestruct (access_word_cell with "Hr") as "Hr".
      wp_apply (delete_spec _ _ h [ #z; w] with "[Hf Hr Hb]"); [done| |].
      { rewrite cells_cons cells_singleton. iFrame. }
      iIntros "_". vlwp_seq. iApply vlwp_value_into. by iApply "HΦ".
    - (* The thread has not ended: the loop goes on. *)
      assert (z = 0%Z) as -> by by destruct z.
      vlwp_pure (Case _ _). iApply ("IH" with "Hs Hsh Hcase Hb HΦ").
  Qed.
End spawn.

(** * A program *)

(** Adds one to the cell it is given, and gives what the cell holds. *)
Definition incr : val :=
  λ: ["d"], "d" <- !"d" + #1;; !"d".

(** The access to the cell goes to the thread with the state, and comes
    back with the result. The last load is not atomic: it is safe because
    [join] gave the access back. *)
Definition par_client : expr :=
  let: "d" := new [ #1] in
  "d" <- #0;;
  let: "h" := spawn [incr; "d"] in
  let: "r" := join ["h"] in
  !"d" + "r".

Section client.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Implicit Types (data : loc) (tid : thread_id).

  (** The family of the result over the state [data]: the result is 1, and
      the access to the cell comes back, with 1 in it. *)
  Definition incr_result data (w : val) : code :=
    PSep (PPure (w = #1)) (PAtom (TAccess CInt data (Some 1%Z) 1)).

  Lemma incr_spec data tid Φ :
    access int data (Init 0%Z) 1 -∗
    (access int data (Init 1%Z) 1 -∗ Φ #1) -∗
    vlwp tid ⊤ (incr [ #data])%E Φ.
  Proof.
    iIntros "Hd HΦ". iApply vlwp_base; [done|]. wp_rec.
    wp_bind (!_)%E. wp_apply (read_one int with "Hd"); [done..|].
    iIntros (w) "[%Hw Hd]". simpl in Hw. simplify_eq. wp_op.
    wp_apply (store_one int _ _ _ _ 1%Z #1 with "[$Hd]"); [done..|].
    iIntros "Hd". wp_seq.
    wp_apply (read_one int with "Hd"); [done..|].
    iIntros (w) "[%Hw Hd]". simpl in Hw. simplify_eq. by iApply "HΦ".
  Qed.

  Lemma par_client_spec tid : ⊢ vlwp tid ⊤ par_client (λ v, ⌜v = #2⌝).
  Proof.
    rewrite /par_client.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (data) "[Hd _]".
    vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 0%Z #0 with "[$Hd]"); [done..|].
    iIntros "Hd". vlwp_seq.
    vlwp_bind (spawn _).
    iApply (spawn_spec (access int data (Init 0%Z) 1) (incr_result data)
              incr #data 0 with "Hd"); [done| |].
    { iIntros (tid' k) "Hd Hroot". iApply (incr_spec with "Hd").
      iIntros "Hd". iFrame "Hroot". iSplit; [done|]. iExact "Hd". }
    iIntros (h) "Hh". vlwp_let.
    vlwp_bind (join _). iApply (join_spec with "Hh").
    iIntros (w) "[-> Hd]". vlwp_let.
    iApply vlwp_base; [done|].
    wp_apply (read_one int with "Hd"); [done..|].
    iIntros (w) "[%Hw _]". simpl in Hw. simplify_eq. wp_op. done.
  Qed.
End client.

(** No thread of the program is ever stuck, and its result is 2. *)
Theorem par_client_safe : safe par_client (λ v, v = #2).
Proof.
  apply (soundness_invariants Empty_set). iIntros (Σ Hm Ha Hc Hl _ tid) "_ _".
  iApply par_client_spec.
Qed.
