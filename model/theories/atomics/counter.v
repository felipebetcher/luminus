(** A counter that threads add to, at [.Relaxed].

    The smallest cell of [shared.v]: every value is [Open], the only write
    is [fetch_add], and the state guards a fact, that the count is not
    below zero. The cell holds a [u64]: [fetch_add] writes the sum modulo
    [2 ^ 64]. It gives the count that was there with that fact,
    at [.Relaxed]: a fact does not depend on what a thread has seen, so no
    order above [.Relaxed] is needed to move it. A load gives the value of
    some write. *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.atomics Require Export shared.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete relacq.
From luminus Require Import builtin wide.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

Definition bump : val :=
  λ: ["c"], fetch_add Relaxed Relaxed "c" #1.

Definition peek : val :=
  λ: ["c"], LoadN 8 Relaxed "c".

Definition counter_rule (z : Z) : phase := Open.

(** Three threads on one counter. *)
Definition counter_client : expr :=
  let: "c" := new_at 8 [ #8] in
  store_word ["c"; #8; #0];;
  Fork (bump ["c"]);;
  Fork (bump ["c"]);;
  peek ["c"].

Section counter.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (c : loc) (γ : cell_name) (n : name) (tid : thread_id).
  Implicit Types (Φ : val → vProp).

  Definition counter_res (z : Z) : code := PPure (0 ≤ z)%Z.

  Definition counter_inside c γ : code :=
    shared_inside c γ counter_rule counter_res.

  (** [bump] gives the count that was there, which is not below zero. *)
  Lemma bump_spec n c γ dq q tid Φ :
    fam n = Shared →
    invariant n (counter_inside c γ) -∗ stake n dq -∗ aseen c γ q -∗
    (∀ z : Z, ⌜(0 ≤ z)%Z⌝ -∗ stake n dq -∗ aseen c γ q -∗ Φ #z) -∗
    vlwp tid ⊤ (bump [ #c])%E Φ.
  Proof.
    iIntros (?) "#Hi Hs Hsh HΦ". rewrite /bump. vlwp_rec.
    iMod (rel_True_intro tid) as "Hrel".
    iApply (fetch_add_spec _ _ _ _ _ _ _ Relaxed Relaxed 1%Z tid True%I
              (λ z, ⌜(0 ≤ z)%Z⌝ ∗ stake n dq)%I with "Hi Hs Hsh Hrel");
      [done..| |].
    { intros z. simpl. iIntros "(%Hz & _ & $ & _) !>". iPureIntro.
      split; [|done]. by apply (Z.mod_pos_bound (z + 1) (2 ^ 64)). }
    simpl. iIntros (z) "Hget Hsh".
    iDestruct (pending_objective with "Hget") as "[%Hz Hs]".
    iApply ("HΦ" with "[//] Hs Hsh").
  Qed.

  (** [peek] gives the value of some write of the counter. *)
  Lemma peek_spec n c γ dq q tid Φ :
    fam n = Shared →
    invariant n (counter_inside c γ) -∗ stake n dq -∗ aseen c γ q -∗
    (∀ z : Z, stake n dq -∗ aseen c γ q -∗ Φ #z) -∗
    vlwp tid ⊤ (peek [ #c])%E Φ.
  Proof.
    iIntros (?) "#Hi Hs Hsh HΦ". rewrite /peek. vlwp_rec.
    iApply (shared_load _ _ _ _ _ _ _ Relaxed _ True%I (λ _, True%I)
              with "Hi Hs Hsh [//]"); [done|done|done|].
    iIntros (z t' V') "Hs Hsh _ _ _ _". iApply ("HΦ" with "Hs Hsh").
  Qed.

  Lemma counter_client_spec tid : ⊢ vlwp tid ⊤ counter_client (λ _, True).
  Proof.
    rewrite /counter_client.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin u64 with "[//]"); [done|]. iIntros (c) "[Hc _]".
    vlwp_let.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer false 8 is_align_8 _ _ _ _ 0%Z with "Hc");
      [done|by apply in_width_u64|].
    iIntros "Hc". vlwp_seq.
    iApply (vlwp_tracked _ _ _ _ 1); [done|]. iIntros "Hm".
    iMod (shared_create c counter_rule (λ _ _, counter_res) True%I
            (λ n _, stake n (DfracOwn 1)) 0%Z 0 1 with "Hc [//] Hm")
      as (n γ) "([%Hn _] & #Hi & Hs & Hsh & _ & $)"; [done|lia| |].
    { iIntros (n γ) "[_ $] !>". done. }
    iMod (make_permanent with "Hs") as "#Hs".
    iDestruct (aseen_cut _ _ (1/2) (1/2) with "[Hsh]") as "[Hsh1 Hsh]".
    { by rewrite Qp.div_2. }
    iDestruct (aseen_cut _ _ (1/4) (1/4) with "[Hsh]") as "[Hsh2 Hsh3]".
    { by rewrite Qp.quarter_quarter. }
    iModIntro.
    vlwp_bind (Fork _). iApply (vlwp_fork with "[Hsh1]"); [done| |].
    { iIntros "!>" (tid' k) "_".
      iApply (bump_spec with "Hi Hs Hsh1"); [done|]. by iIntros (z) "_ _ _". }
    iIntros "!>". vlwp_seq.
    vlwp_bind (Fork _). iApply (vlwp_fork with "[Hsh2]"); [done| |].
    { iIntros "!>" (tid' k) "_".
      iApply (bump_spec with "Hi Hs Hsh2"); [done|]. by iIntros (z) "_ _ _". }
    iIntros "!>". vlwp_seq.
    iApply (peek_spec with "Hi Hs Hsh3"); [done|]. by iIntros (z) "_ _".
  Qed.
End counter.

(** No thread of the program is ever stuck. *)
Theorem counter_client_safe : safe counter_client (λ _, True).
Proof.
  apply (soundness_invariants Empty_set). iIntros (Σ Hm Ha Hc Hl _ tid) "_ _".
  iApply vlwp_wand; [iApply counter_client_spec|]. by iIntros (v) "_".
Qed.
