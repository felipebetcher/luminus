(** Invariants of the kind [.Local(thread)].

    An invariant of this kind is in the family of one thread. Its masks are
    held by that thread and by no other: they are cut from the [RootMask]
    of the thread, which is the whole family of its key. So the invariant
    opens only with the [Mask] of its thread.

    Nothing of it is beside the state of the machine, so no step has to
    find it closed: it stays open across any number of instructions. And
    its content is kept as it is, at the view of its thread: it need not be
    objective. The access to a cell goes in with no stamp.

    A key is the family of one thread. The first thread has the key [0],
    and [fork] takes a fresh key out of the pool for the new thread
    ([vlwp_fork], in [weak.v]). *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.base_logic.lib Require Import ghost_var.
From luminus.invariants Require Export soundness.
From luminus.invariants Require Export tokens.
From gpfsl.logic Require Import lifting proofmode new_delete.
From luminus Require Import builtin.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

Section local.
  Context `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (k b l : nat) (c : code) (n : name).

  (** [RootMask(thread)]: every level of the family of the thread, with
      every invariant closed. *)
  Definition root_mask k : vProp := closed (Thread k).

  (** [Mask(thread, bound)], for the invariants of the thread. *)
  Definition local_mask k b : vProp := mask (Thread k) b.

  (** A [Mask] of any bound is taken from the [RootMask], and is owed
      back. *)
  Lemma root_mask_mask k b :
    root_mask k ⊢ local_mask k b ∗ (local_mask k b -∗ root_mask k).
  Proof. apply closed_mask. Qed.

  (** A key is the key of one thread: its [RootMask] is held once. *)
  Lemma root_mask_once k : root_mask k -∗ root_mask k -∗ False.
  Proof. apply closed_exclusive. Qed.

  (** [create] of the kind [.Local(thread)]: any content. *)
  Lemma create_local c k l b :
    below c l → l < b →
    interp mask c -∗ local_mask k b ==∗
    ∃ n, ⌜fam n = Thread k ∧ level n = l⌝ ∗ invariant n c ∗
         stake n (DfracOwn 1) ∗ local_mask k b.
  Proof. iIntros (??) "Hc Hm". by iApply (create with "[Hc] Hm"). Qed.

  (** [open]: with the [Mask] of the thread of the invariant. It is no
      step, and what it gives is held until [close]. *)
  Lemma open_local n c k b dq :
    fam n = Thread k → level n < b →
    invariant n c -∗ stake n dq -∗ local_mask k b -∗
    interp mask c ∗ opened n c b ∗ stake n dq ∗ local_mask k (level n).
  Proof.
    iIntros (Hn ?) "Hi Hs Hm". rewrite /local_mask -Hn.
    iDestruct (open with "Hi Hs Hm") as "(Hc & $ & $ & $)"; [done|].
    by rewrite Hn.
  Qed.

  Lemma close_local n c k b :
    fam n = Thread k →
    interp mask c -∗ opened n c b -∗ local_mask k (level n) -∗ local_mask k b.
  Proof.
    iIntros (Hn) "Hc Ho Hm". rewrite /local_mask -Hn.
    iApply (close with "[Hc] Ho Hm"). by rewrite Hn.
  Qed.

  Lemma cancel_local n c k b :
    fam n = Thread k → level n < b →
    invariant n c -∗ stake n (DfracOwn 1) -∗ local_mask k b -∗
    interp mask c ∗ local_mask k b.
  Proof.
    iIntros (Hn ?) "Hi Hs Hm". rewrite /local_mask -Hn.
    iDestruct (cancel with "Hi Hs Hm") as "[Hc $]"; [done|].
    by rewrite Hn.
  Qed.

  (** The fact of the invariant does not depend on the thread: any thread
      may hold it. Only the thread of the key opens. *)
  Global Instance invariant_objective n c : Objective (invariant n c : vProp).
  Proof. rewrite /invariant. apply _. Qed.
End local.

(** * A program *)

(** Adds one to a cell, by a load and a store that are not atomic. *)
Definition bump : val :=
  λ: ["d"], "d" <- !"d" + #1.

(** One thread keeps the access to its cell in an invariant of its own,
    and opens it across the instructions of [bump]. *)
Definition local_client : expr :=
  let: "d" := new [ #1] in
  "d" <- #0;;
  Fork #☠;;
  bump ["d"];;
  bump ["d"];;
  !"d".

Section client.
  Context `{!memG Σ, !atomicG Σ, !levGS Σ code}.
  Implicit Types (data : loc) (n : name) (tid : thread_id) (k : nat).

  (** The whole access to a cell of an integer, with no stamp: a content
      that depends on what the thread has seen. *)
  Definition cell_of data : code :=
    PExist (λ z : Z, PAtom (TAccess CInt data (Some z) 1)).

  Lemma cell_of_interp data :
    interp mask (cell_of data) ⊣⊢ ∃ z : Z, access int data (Init z) 1.
  Proof. done. Qed.

  (** The invariant is open from the first instruction of [bump] to its
      last. *)
  Lemma bump_spec n data k b tid Φ :
    fam n = Thread k → level n < b →
    invariant n (cell_of data) -∗ stake n DfracDiscarded -∗ local_mask k b -∗
    (local_mask k b -∗ Φ #☠) -∗
    vlwp tid ⊤ (bump [ #data])%E Φ.
  Proof.
    iIntros (??) "#Hi #Hs Hm HΦ". vlwp_rec.
    iDestruct (open_local with "Hi Hs Hm") as "(Hc & Ho & _ & Hm)"; [done..|].
    iDestruct (cell_of_interp with "Hc") as (z) "Hd".
    iApply vlwp_base; [done|].
    wp_bind (!_)%E. wp_apply (read_one int with "Hd"); [done..|].
    iIntros (w) "[%Hw Hd]". simpl in Hw. simplify_eq. wp_op.
    wp_apply (store_one int _ _ _ _ (z + 1)%Z #(z + 1) with "[$Hd]"); [done..|].
    iIntros "Hd". iApply "HΦ".
    iApply (close_local with "[Hd] Ho Hm"); [done|].
    iApply cell_of_interp. by iExists _.
  Qed.

  Lemma local_client_spec tid :
    root_mask 0 -∗ vlwp tid ⊤ local_client (λ _, True).
  Proof.
    iIntros "Hroot". rewrite /local_client.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (data) "[Hd _]".
    vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 0%Z #0 with "[$Hd]"); [done..|].
    iIntros "Hd". vlwp_seq.
    (* The invariant is made with the mask of the thread: no step. *)
    iDestruct (root_mask_mask 0 1 with "Hroot") as "[Hm Hroot]".
    iMod (create_local (cell_of data) 0 0 1 with "[Hd] Hm")
      as (n) "([%Hn %Hl] & #Hi & Hs & Hm)"; [done|lia| |].
    { iApply cell_of_interp. by iExists _. }
    iMod (make_permanent with "Hs") as "#Hs".
    (* A second thread holds the fact, and has no mask to open it with. *)
    vlwp_bind (Fork _). iApply (vlwp_fork with "[]"); [done| |].
    { iIntros "!>" (tid' k) "_". iApply vlwp_value_into.
      iAssert (invariant n (cell_of data)) as "_"; [iExact "Hi"|]. done. }
    iIntros "!>". vlwp_seq.
    vlwp_bind (bump _). iApply (bump_spec with "Hi Hs Hm"); [done|lia|].
    iIntros "Hm". vlwp_seq.
    vlwp_bind (bump _). iApply (bump_spec with "Hi Hs Hm"); [done|lia|].
    iIntros "Hm". vlwp_seq.
    iDestruct (open_local with "Hi Hs Hm") as "(Hc & Ho & _ & Hm)"; [done|lia|].
    iDestruct (cell_of_interp with "Hc") as (z) "Hd".
    iApply vlwp_base; [done|].
    wp_apply (read_one int with "Hd"); [done..|]. by iIntros (w) "_".
  Qed.
End client.

Definition localΣ : gFunctors :=
  #[noprolΣ; atomicΣ; GFunctor (authR shareUR); ghost_varΣ bool; levΣ code].

Local Instance local_shareG : inG localΣ (authR shareUR).
Proof. apply (subG_inG _ (GFunctor (authR shareUR))). apply _. Qed.

Definition local_universe `{!noprolG localΣ, !levGS localΣ code} :
    Universe (vPropI localΣ) code :=
  weak_universe (memG0:=MemG localΣ _ _ _).

Theorem local_client_safe t2 σ2 e2 :
  rtc erased_step ([(local_client at init_tview)%E], mkGB ∅ ∅ ∅) (t2, σ2) →
  e2 ∈ t2 → not_stuck e2 σ2.
Proof.
  apply (vlwp_safe_start localΣ code (@local_universe)).
  iIntros (HN HL tid) "_ Hroot".
  iApply (local_client_spec (memG0:=MemG localΣ _ _ _) with "Hroot").
Qed.
