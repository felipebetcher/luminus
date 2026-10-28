(** The mutex of [std/mutex.lus], with one state and its tickets.

    The flag is a cell of [shared.v]. Its rule: 0 is [Open], and any other
    value is [Held]. So the flag has a state, the value of its last write,
    and the content of the invariant is that of the library:

      [(state: 0 u64, w: 0 Write, flag: Cell(flag, id, rule, state, w),
        held: At(match is_zero(state) { .Yes { the data } .No { a ticket } },
                 view(w)))]

    The flag is a [u64]: eight bytes that every access to it takes at
    once. [lock] is a loop on one compare-and-exchange from 0 to 1, at
    [.Acquire]. It takes a ticket. Where it succeeds it read the last
    write, so it takes the data, and it gets the [Turn] of the flag: the
    guard of the mutex. The ticket stays in the content. [unlock] is one
    store of 0 at [.Release], by the holder of the [Turn], which gives the
    data and the [Turn] back, and takes the ticket out.

    The tickets are ghost state of [std/ghost.lus]: a count, joined by
    [add], valid at or below the number [make] fixes. The holder of every
    ticket ends the mutex by [cancel], with the whole stake and the whole
    [Seen] of the flag. A taken state would hold one ticket more, which is
    not valid: so the flag holds 0, and the data comes back.

    [threads/mutex.v] has the two programs on a flag of one cell, with no
    [Turn]: there any thread that holds the data may store 0, the last
    write is not the state, and the content speaks of each write of 0. *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.threads Require Export spawn.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete relacq.
From luminus Require Import builtin wide pieces.
From luminus.std Require ghost.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** Takes the mutex: tries until the flag goes from 0 to 1. *)
Definition lock : val :=
  rec: "lock" ["m"] :=
    if: CasN 8 "m" #0 #1 Relaxed AcqRel Relaxed = #0 then #☠ else "lock" ["m"].

(** Gives the mutex back. *)
Definition unlock : val :=
  λ: ["m"], StoreN 8 AcqRel "m" #0.

Local Abbreviation join := luminus.threads.spawn.join.

(** The rule of the flag. *)
Definition mutex_rule (z : Z) : phase :=
  match z with 0%Z => Open | _ => Held end.

(** * The tickets *)

(** A count of tickets is an erased value, the tree [tick n]. A tree that
    is no count joins to itself, and two of them join to [no_count]: no
    such tree is valid, and each law holds of them too. *)
Definition tick {A} (n : nat) : gen_tree A := GenNode n [].
Definition no_count {A} : gen_tree A := GenNode 0 [GenNode 0 []].

Definition count_of {A} (x : gen_tree A) : option nat :=
  match x with GenNode n [] => Some n | _ => None end.

Definition tick_join {A} (x y : gen_tree A) : gen_tree A :=
  match count_of x, count_of y with
  | Some n, Some m => tick (n + m)
  | Some _, None => y
  | None, Some _ => x
  | None, None => no_count
  end.

Definition tick_valid {A} (total : nat) (x : gen_tree A) : Prop :=
  match count_of x with Some n => n ≤ total | None => False end.

Lemma count_of_some {A} (x : gen_tree A) n : count_of x = Some n → x = tick n.
Proof. destruct x as [a|m [|]]; simpl; [done| |done]. by intros [= ->]. Qed.

Lemma tick_join_assoc {A} (x y z : gen_tree A) :
  tick_join (tick_join x y) z = tick_join x (tick_join y z).
Proof.
  rewrite /tick_join.
  destruct (count_of x) as [n|] eqn:Hx, (count_of y) as [m|] eqn:Hy,
    (count_of z) as [k|] eqn:Hz; simpl; rewrite ?Hx ?Hy ?Hz; simpl;
    rewrite ?Hx ?Hy ?Hz; try done.
  by rewrite Nat.add_assoc.
Qed.

Lemma tick_join_comm {A} (x y : gen_tree A) : tick_join x y = tick_join y x.
Proof.
  rewrite /tick_join. destruct (count_of x), (count_of y); try done.
  by rewrite Nat.add_comm.
Qed.

Lemma tick_valid_part {A} total (x y : gen_tree A) :
  tick_valid total (tick_join x y) → tick_valid total x.
Proof.
  rewrite /tick_valid /tick_join.
  destruct (count_of x) as [n|] eqn:Hx, (count_of y) as [m|] eqn:Hy; simpl;
    rewrite ?Hx ?Hy; simpl; lia.
Qed.

Lemma tick_join_zero {A} (x : gen_tree A) : tick_join (tick 0) x = x.
Proof.
  rewrite /tick_join /=. destruct (count_of x) as [n|] eqn:Hx; [|done].
  by rewrite (count_of_some x n Hx).
Qed.

(** The [Law] [issued(total)] of [mutex.lus]: a counter at or below
    [total], with no step. Its core is no ticket. *)
Definition tickets {A} (total : nat) : algebra (gen_tree A) := {|
  alg_join := tick_join;
  alg_valid := tick_valid total;
  alg_core _ := tick 0;
  alg_core_more _ _ := tick 0;
  alg_assoc := tick_join_assoc;
  alg_comm := tick_join_comm;
  alg_valid_part := tick_valid_part total;
  alg_core_left := tick_join_zero;
  alg_core_twice _ := eq_refl;
  alg_core_grows _ _ := eq_refl;
|}.

Section mutex.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (flag data : loc) (γ : cell_name) (Rd : code) (n : name).
  Implicit Types (tid : thread_id) (b l total : nat) (Φ : val → vProp) (q : Qp).
  Implicit Types (γt : gname).

  (** [Tickets(book, total, count)]. *)
  Definition tickets_own γt total (k : nat) : vProp :=
    ghost.Own (tickets total) γt (tick k).

  (** The code of one ticket, as the content holds it. *)
  Definition ticket_code γt total : code :=
    PAtom (TOwn (tickets total) γt (tick 1)).

  Lemma ticket_code_interp γt total :
    interp mask (ticket_code γt total) ⊣⊢ tickets_own γt total 1.
  Proof. done. Qed.

  (** Two counts join to their sum. *)
  Lemma tickets_join γt total k m :
    tickets_own γt total (k + m) ⊣⊢ tickets_own γt total k ∗ tickets_own γt total m.
  Proof. rewrite /tickets_own -ghost.cut_join. done. Qed.

  (** Every ticket and one more are not valid. *)
  Lemma tickets_too_many γt total :
    tickets_own γt total total -∗ tickets_own γt total 1 -∗ False.
  Proof.
    iIntros "Hall Hone".
    iDestruct (ghost.valid_both with "Hall Hone") as %Hv.
    rewrite /= /tick_valid /= in Hv. lia.
  Qed.

  (** What each value of the flag guards: 0 guards what the mutex
      protects, and any other value one ticket. *)
  Definition mutex_res Rd γt total (z : Z) : code :=
    match z with 0%Z => Rd | _ => ticket_code γt total end.

  Lemma mutex_res_held Rd γt total z :
    mutex_rule z = Held → mutex_res Rd γt total z = ticket_code γt total.
  Proof. by destruct z. Qed.

  Definition mutex_inside flag γ γt total Rd : code :=
    shared_inside flag γ mutex_rule (mutex_res Rd γt total).

  (** The guard of the mutex: the [Turn] of its flag. *)
  Definition guard flag γ : vProp := ∃ t, turn flag γ t.

  (** A mutex is made from the access to its flag, which holds 0, and what
      it protects. It gives every ticket. *)
  Lemma mutex_make flag Rd l b total :
    below Rd l → l < b →
    access u64 flag (Init 0%Z) 1 -∗ interp mask Rd -∗ mask Shared b ==∗
    ∃ n γ γt, ⌜fam n = Shared ∧ level n = l⌝ ∗
      invariant n (mutex_inside flag γ γt total Rd) ∗ stake n (DfracOwn 1) ∗
      aseen flag γ 1 ∗ tickets_own γt total total ∗ mask Shared b.
  Proof.
    iIntros (HRd Hl) "Hf HR Hm".
    iMod (ghost.make (tickets total) (tick total)) as (γt) "Ht".
    { rewrite /= /tick_valid /=. lia. }
    iMod (shared_create flag mutex_rule (λ _ _, mutex_res Rd γt total)
            (interp mask Rd) (λ n _, stake n (DfracOwn 1)) 0%Z l b
            with "Hf HR Hm") as (n γ) "(% & Hi & Hs & Hsh & _ & Hm)".
    { intros _ _ z. by destruct z. }
    { done. }
    { iIntros (n γ) "[$ $]". done. }
    iModIntro. iExists n, γ, γt. by iFrame.
  Qed.

  (** [lock] takes a ticket, and gives what the mutex protects, and the
      guard. Any part of the stake will do, and so will [Permanent]. *)
  Lemma mutex_lock n flag γ γt total Rd dq q tid Φ :
    fam n = Shared →
    invariant n (mutex_inside flag γ γt total Rd) -∗ stake n dq -∗
    aseen flag γ q -∗ tickets_own γt total 1 -∗
    (interp mask Rd -∗ guard flag γ -∗ stake n dq -∗ aseen flag γ q -∗
      Φ #☠) -∗
    vlwp tid ⊤ (lock [ #flag])%E Φ.
  Proof.
    iIntros (Hn) "#Hi Hs Hsh Ht HΦ". iLöb as "IH".
    rewrite /lock. vlwp_rec. vlwp_bind (Wide _ _ _ _ _).
    iMod (rel_objectively_intro (tickets_own γt total 1) tid with "[Ht]") as "Hrel".
    { iApply objective_objectively. iExact "Ht". }
    iApply (shared_cas _ _ _ _ _ _ _ Relaxed AcqRel Relaxed 0%Z 1%Z tid
              (tickets_own γt total 1) (interp mask Rd ∗ stake n dq)%I
              with "Hi Hs Hsh Hrel");
      [done|done|done|done|done|apply u64_byte; lia| |].
    { simpl. iIntros "(HR & Ht & Hs & _) !>". iFrame. }
    iIntros (z') "H". vlwp_op. destruct (decide (z' = 0%Z)) as [->|Hne]; simpl.
    - iDestruct "H" as "([HR Hs] & Hsh & Ht)".
      vlwp_if.
      iApply vlwp_value_into. iApply ("HΦ" with "HR Ht Hs Hsh").
    - iDestruct "H" as "(Hs & Hsh & Ht & _)".
      iDestruct (rel_mono _ (<obj> tickets_own γt total 1)%I with "Ht") as "Ht".
      { apply objective_objectively. apply _. }
      iDestruct (rel_objectively_elim with "Ht") as "Ht".
      iDestruct (monPred_objectively_elim with "Ht") as "Ht".
      rewrite bool_decide_false; [|done]. vlwp_if.
      iApply ("IH" with "Hs Hsh Ht HΦ").
  Qed.

  (** [unlock] takes the guard and what the mutex protects, and gives the
      ticket back. *)
  Lemma mutex_unlock n flag γ γt total Rd dq q tid Φ :
    fam n = Shared →
    invariant n (mutex_inside flag γ γt total Rd) -∗ stake n dq -∗
    aseen flag γ q -∗ guard flag γ -∗ interp mask Rd -∗
    (stake n dq -∗ aseen flag γ q -∗ tickets_own γt total 1 -∗ Φ #☠) -∗
    vlwp tid ⊤ (unlock [ #flag])%E Φ.
  Proof.
    iIntros (Hn) "#Hi Hs Hsh [%t Ht] HR HΦ". rewrite /unlock.
    vlwp_rec.
    iApply (shared_store_held _ _ _ _ _ _ _ AcqRel 0%Z _ _ (interp mask Rd)
              (stake n dq ∗ aseen flag γ q)%I with "Hi Hs Hsh Ht [HR]");
      [done|done|apply u64_byte; lia| | |].
    { simpl. iIntros "($ & $ & $) !>". done. }
    { simpl. iExact "HR". }
    iIntros "[Hs Hsh] _ _ (%z & %V & %Hheld & Hold)".
    iEval (rewrite (mutex_res_held _ _ _ _ Hheld)) in "Hold".
    iEval (rewrite ticket_code_interp view_at_objective_iff) in "Hold".
    iApply ("HΦ" with "Hs Hsh Hold").
  Qed.

  (** [cancel]: the whole stake, the whole [Seen] of the flag and every
      ticket end the mutex. No thread holds it: a taken state holds a
      ticket, one more than every ticket. So the flag holds 0, and what
      the mutex protected comes back. *)
  Lemma mutex_cancel n flag γ γt total Rd b E :
    fam n = Shared → level n < b → ↑histN ⊆ E →
    ⎡hist_inv⎤ -∗ invariant n (mutex_inside flag γ γt total Rd) -∗
    stake n (DfracOwn 1) -∗ aseen flag γ 1 -∗ tickets_own γt total total -∗
    mask Shared b ={E}=∗
    access u64 flag (Init 0%Z) 1 ∗ interp mask Rd ∗ mask Shared b.
  Proof.
    iIntros (???) "Hinv Hi Hs Hsh Hall Hm".
    iMod (shared_cancel with "Hinv Hi Hs Hsh Hm") as (z) "(Hf & HR & Hm)";
      [done..|].
    destruct (decide (mutex_rule z = Held)) as [Hheld|Hopen].
    - iEval (rewrite (mutex_res_held _ _ _ _ Hheld)) in "HR".
      iEval (rewrite ticket_code_interp) in "HR".
      iDestruct (tickets_too_many with "Hall HR") as %[].
    - destruct z; [|done..]. iModIntro. iFrame "Hf Hm". iExact "HR".
  Qed.

  (** * A program *)

  (** The mutex protects the whole access to a cell of a [u64]. *)
  Definition cell_ok data : code :=
    PExist (λ z : Z, PAtom (TAccess CU64 data (Some z) 1)).

  Lemma cell_ok_interp data :
    interp mask (cell_ok data) ⊣⊢ ∃ z : Z, access u64 data (Init z) 1.
  Proof. done. Qed.
End mutex.

(** Adds one, modulo [2 ^ 64], to the second [u64] of a block, under the
    mutex whose flag is the first. *)
Definition add_under : val :=
  λ: ["b"],
    lock ["b"];;
    let: "d" := "b" +ₗ #8 in
    store_word ["d"; #8; load_int ["d"; #8; #0] + #1];;
    unlock ["b"];;
    #0.

(** The function of the second thread: its state is the address of the
    block, in eight bytes, and its result has no word. *)
Definition add_state : val :=
  λ: ["s"; "r"], let: "b" := load_ref ["s"] in add_under ["b"];; #☠.

(** Two threads add under the mutex, with a ticket each. The first joins
    the second, which gives its ticket back, and ends the mutex with both:
    no test of the flag. It loads the cell with a load that is not atomic,
    and frees the block of the flag and the cell. Where [spawn] refuses,
    the first thread adds twice. *)
Definition mutex_client : expr :=
  let: "b" := new_at 8 [ #16] in
  store_word ["b"; #8; #0];;
  store_word ["b" +ₗ #8; #8; #0];;
  let: "s" := new [ #8] in
  store_word ["s"; #8; "b"];;
  let: "h" := spawn 8 0 [add_state; "s"] in
  add_under ["b"];;
  (if: "h" = #0 then add_under ["b"] else join 8 0 ["h"; "s"]);;
  let: "x" := load_int ["b" +ₗ #8; #8; #0] in
  delete [ #16; "b"];;
  "x".

Section client.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Implicit Types (blk : loc) (γ : cell_name) (n : name) (tid : thread_id).
  Implicit Types (γt : gname).

  Lemma add_under_spec n blk γ γt q tid Φ :
    fam n = Shared →
    invariant n (mutex_inside blk γ γt 2 (cell_ok (blk >> 8))) -∗
    stake n (DfracOwn q) -∗ aseen blk γ q -∗ tickets_own γt 2 1 -∗
    (stake n (DfracOwn q) -∗ aseen blk γ q -∗ tickets_own γt 2 1 -∗ Φ #0) -∗
    vlwp tid ⊤ (add_under [ #blk])%E Φ.
  Proof.
    iIntros (?) "#Hi Hs Hsh Ht HΦ". rewrite /add_under. vlwp_rec.
    vlwp_bind (lock _).
    iApply (mutex_lock with "Hi Hs Hsh Ht"); [done|]. iIntros "HR Hg Hs Hsh".
    iDestruct (cell_ok_interp with "HR") as (z) "Hd". vlwp_seq.
    vlwp_op. vlwp_let.
    vlwp_bind (load_int _). iApply vlwp_base; [done|].
    wp_apply (read_integer with "Hd"); [done|]. iIntros "Hd". vlwp_op.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer_mod with "Hd"); [done|].
    iIntros "Hd". vlwp_seq.
    vlwp_bind (unlock _).
    iApply (mutex_unlock with "Hi Hs Hsh Hg [Hd]"); [done| |].
    { iApply cell_ok_interp. by iExists _. }
    iIntros "Hs Hsh Ht". vlwp_seq. iApply vlwp_value_into.
    iApply ("HΦ" with "Hs Hsh Ht").
  Qed.

  (** What the thread gives back with its result: its half of the stake and
      of the [Seen] of the flag, and its ticket. *)
  Definition add_result n blk γ γt (rs : list val) : code :=
    PSep (PStake n (DfracOwn (1/2)))
      (PSep (PAtom (TShare blk γ (1/2))) (ticket_code γt 2)).

  Lemma add_state_spec n blk γ γt ls lr tid Φ :
    fam n = Shared →
    invariant n (mutex_inside blk γ γt 2 (cell_ok (blk >> 8))) -∗
    stake n (DfracOwn (1/2)) -∗ aseen blk γ (1/2) -∗ tickets_own γt 2 1 -∗
    access (array any 8) ls (Init (words (LitV <$> mem_loc blk 8))) 1 -∗
    (stake n (DfracOwn (1/2)) -∗ aseen blk γ (1/2) -∗ tickets_own γt 2 1 -∗
      access (array any 8) ls (Init (words (LitV <$> mem_loc blk 8))) 1 -∗ Φ #☠) -∗
    vlwp tid ⊤ (add_state [ #ls; #lr])%E Φ.
  Proof.
    iIntros (?) "#Hi Hs Hsh Ht Hl HΦ". rewrite /add_state. vlwp_rec.
    vlwp_bind (load_ref _). iApply vlwp_base; [done|].
    wp_apply (load_state with "Hl"); [done|]. iIntros "Hl". vlwp_let.
    vlwp_bind (add_under _).
    iApply (add_under_spec with "Hi Hs Hsh Ht"); [done|].
    iIntros "Hs Hsh Ht". vlwp_seq. iApply vlwp_value_into.
    iApply ("HΦ" with "Hs Hsh Ht Hl").
  Qed.

  Lemma mutex_client_spec tid : ⊢ vlwp tid ⊤ mutex_client (λ _, True).
  Proof.
    rewrite /mutex_client.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin (record [u64; u64]) with "[//]"); [done|].
    iIntros (blk) "[Hb Hfr]".
    rewrite (record_uninit_cut_mend [u64; u64] [0; 8]%nat); [|done].
    iDestruct "Hb" as "(_ & Hf & Hd & _)". rewrite shift_lblock_0. vlwp_let.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer false 8 is_align_8 _ _ _ _ 0%Z with "Hf");
      [done|by apply in_width_u64|].
    iIntros "Hf". vlwp_seq. vlwp_op.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer false 8 is_align_8 _ _ _ _ 0%Z with "Hd");
      [done|by apply in_width_u64|].
    iIntros "Hd". vlwp_seq.
    (* The mutex is made before the next step, at level 0. *)
    iApply (vlwp_tracked _ _ _ _ 1); [done|]. iIntros "Hm".
    iMod (mutex_make blk (cell_ok (blk >> 8)) 0 1 2 with "Hf [Hd] Hm")
      as (n γ γt) "([%Hn %Hl] & #Hi & Hs & Hsh & Ht & $)"; [done|lia| |].
    { iApply cell_ok_interp. by iExists _. }
    iDestruct (tickets_join γt 2 1 1 with "Ht") as "[Ht1 Ht2]".
    iAssert (stake n (DfracOwn (1/2)) ∗ stake n (DfracOwn (1/2)))%I
      with "[Hs]" as "[Hs1 Hs2]".
    { rewrite -stake_split Qp.div_2. iFrame. }
    iDestruct (aseen_cut _ _ (1/2) (1/2) with "[Hsh]") as "[Hsh1 Hsh2]".
    { by rewrite Qp.div_2. }
    iModIntro.
    (* The state: eight words, the pieces of the address of the block. *)
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin (array any 8) with "[//]"); [done|].
    iIntros (s) "[Hl _]". vlwp_let.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (store_state with "Hl"); [done|]. iIntros "Hl". vlwp_seq.
    vlwp_bind (spawn _ _ _).
    iApply (spawn_spec True True 8 0
              (stake n (DfracOwn (1/2)) ∗ aseen blk γ (1/2) ∗ tickets_own γt 2 1)%I
              (add_result n blk γ γt) add_state s (LitV <$> mem_loc blk 8) 1 0
              with "Hl [$Hs2 $Hsh2 $Ht2]"); [by iPureIntro|by iPureIntro|done| |].
    { iIntros (tid' k ls lr) "(Hs & Hsh & Ht) Hroot _ _ Hl Hr".
      iDestruct (access_placed with "Hr") as %Hpr.
      iApply (add_state_spec with "Hi Hs Hsh Ht Hl"); [done|].
      iIntros "Hs Hsh Ht Hl". iFrame "Hroot". iSplit; [done|]. iSplit; [done|].
      iSplitL "Hl"; [by iExists _|]. iExists []. iFrame.
      rewrite /words /= array_nil. by iPureIntro. }
    iIntros (w) "Hl Hw". iDestruct (access_placed with "Hl") as %Hps. vlwp_let.
    vlwp_bind (add_under _).
    iApply (add_under_spec with "Hi Hs1 Hsh1 Ht1"); [done|].
    iIntros "Hs1 Hsh1 Ht1". vlwp_seq.
    iAssert (vlwp tid ⊤
      (if: w = #0 then add_under [ #blk] else join 8 0 [of_val w; #s])%E
      (λ _, stake n (DfracOwn (1/2)) ∗ aseen blk γ (1/2) ∗ tickets_own γt 2 1)%I)
      with "[Hw]" as "Hw".
    { iDestruct "Hw" as "[[-> (Hs2 & Hsh2 & Ht2)]|(%h & -> & Hh)]".
      - vlwp_op. vlwp_if.
        iApply (add_under_spec with "Hi Hs2 Hsh2 Ht2"); [done|].
        iIntros "Hs2 Hsh2 Ht2". iFrame.
      - vlwp_bind (BinOp _ _ _). iApply vlwp_base; [done|]. wp_op. vlwp_if.
        iApply (join_spec True with "Hh [//] []").
        { iApply access_empty; [done|]. by eapply placed_at_array_0. }
        iIntros (rs) "_ _ (Hs2 & Hsh2 & Ht2)". iFrame. }
    vlwp_bind (If _ _ _). iApply (vlwp_wand with "Hw").
    iIntros (v) "(Hs2 & Hsh2 & Ht2)". vlwp_seq.
    iAssert (stake n (DfracOwn 1)) with "[Hs1 Hs2]" as "Hs".
    { rewrite -(Qp.div_2 1) stake_split Qp.div_2. iFrame. }
    iDestruct (aseen_join _ _ (1/2) (1/2) with "[$Hsh1 $Hsh2]") as "Hsh".
    rewrite Qp.div_2.
    iAssert (tickets_own γt 2 2) with "[Ht1 Ht2]" as "Ht".
    { iApply (tickets_join γt 2 1 1). iFrame. }
    (* The first thread holds every ticket: it ends the mutex, and takes
       the data, with no test of the flag. *)
    iApply vlwp_hist_inv; [done|]. iIntros "#Hinv".
    iApply (vlwp_tracked _ _ _ _ 1); [done|]. iIntros "Hm".
    iMod (mutex_cancel with "Hinv Hi Hs Hsh Ht Hm") as "(Hf & HR & $)";
      [done|lia|done|].
    iDestruct (cell_ok_interp with "HR") as (z) "Hd".
    iModIntro. vlwp_op.
    vlwp_bind (load_int _). iApply vlwp_base; [done|].
    wp_apply (read_integer with "Hd"); [done|]. iIntros "Hd". vlwp_let.
    vlwp_bind (delete _). iApply vlwp_base; [done|].
    iDestruct (access_u64_split with "Hf") as "(_ & Hf & _)".
    iDestruct (access_u64_split with "Hd") as "(_ & Hd & _)".
    wp_apply (delete_spec _ _ blk ((LitV <$> mem_int 0 8) ++ (LitV <$> mem_int z 8))
                with "[Hf Hd Hfr]"); [done| |].
    { rewrite cells_app length_fmap mem_int_length. iFrame. }
    iIntros "_". vlwp_seq. by iApply vlwp_value_into.
  Qed.
End client.

(** No thread of the program is ever stuck: the two adds never race on the
    cell, the last load, which is not atomic, races with no write, and the
    block is freed once, after its last use. *)
Theorem mutex_client_safe : safe mutex_client (λ _, True).
Proof.
  apply (soundness_invariants Empty_set). iIntros (Σ Hm Ha Hc Hl _ tid) "_ _".
  iApply vlwp_wand; [iApply mutex_client_spec|]. by iIntros (v) "_".
Qed.
