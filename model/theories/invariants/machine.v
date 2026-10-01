(** A small machine to test the invariants on.

    Cells that hold a number, read, written and compared-and-exchanged in
    one step each, threads, and a loop. It is the least that the mutex of
    the library needs: a flag cell and an atomic compare-and-exchange. Its
    memory is sequential and its propositions are those of Iris, so it
    shows the rules with nothing else in the way. [threads/mutex.v] is the
    same mutex on the machine of the model. Nothing in [world.v] or
    [logic.v] knows of either.

    A program has no variable. The cells it uses are numbers written in
    it, and what Rocq binds stands for what the language would bind. *)

From stdpp Require Import gmap.
From iris.algebra Require Import dfrac.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Export gen_heap.
From iris.program_logic Require Export language ectx_language ectxi_language.
From iris.program_logic Require Import ectx_lifting lifting.
From luminus.invariants Require Export plain.
From iris.prelude Require Import options.

Module cell_lang.
  Inductive expr :=
    | Val (n : nat)
    | Load (e : expr)
    | Store (e1 e2 : expr)
    (* Compare-and-exchange: the cell, what is expected, what is wanted.
       Its value is what the cell held. *)
    | Cas (e0 e1 e2 : expr)
    | BinOp (f : nat → nat → nat) (e1 e2 : expr)
    (* The first branch runs when the test is not zero. *)
    | If (e0 e1 e2 : expr)
    | Seq (e1 e2 : expr)
    (* Runs the body again while its value is not zero. *)
    | Loop (e : expr)
    (* Stuck when its value is zero. *)
    | Assert (e : expr)
    | Fork (e : expr).

  Definition val := nat.
  Definition state := gmap nat nat.
  Definition observation := Empty_set.

  Definition of_val : val → expr := Val.
  Definition to_val (e : expr) : option val :=
    match e with Val n => Some n | _ => None end.

  Inductive ectx_item :=
    | LoadCtx
    | StoreLCtx (e2 : expr)
    | StoreRCtx (v1 : val)
    | CasLCtx (e1 e2 : expr)
    | CasMCtx (v0 : val) (e2 : expr)
    | CasRCtx (v0 v1 : val)
    | OpLCtx (f : nat → nat → nat) (e2 : expr)
    | OpRCtx (f : nat → nat → nat) (v1 : val)
    | IfCtx (e1 e2 : expr)
    | SeqCtx (e2 : expr)
    | AssertCtx.

  Definition fill_item (Ki : ectx_item) (e : expr) : expr :=
    match Ki with
    | LoadCtx => Load e
    | StoreLCtx e2 => Store e e2
    | StoreRCtx v1 => Store (Val v1) e
    | CasLCtx e1 e2 => Cas e e1 e2
    | CasMCtx v0 e2 => Cas (Val v0) e e2
    | CasRCtx v0 v1 => Cas (Val v0) (Val v1) e
    | OpLCtx f e2 => BinOp f e e2
    | OpRCtx f v1 => BinOp f (Val v1) e
    | IfCtx e1 e2 => If e e1 e2
    | SeqCtx e2 => Seq e e2
    | AssertCtx => Assert e
    end.

  Inductive base_step :
      expr → state → list observation → expr → state → list expr → Prop :=
    | LoadS l n σ :
        σ !! l = Some n → base_step (Load (Val l)) σ [] (Val n) σ []
    | StoreS l n σ :
        is_Some (σ !! l) →
        base_step (Store (Val l) (Val n)) σ [] (Val 0) (<[l:=n]> σ) []
    | CasS l a b n σ :
        σ !! l = Some n →
        base_step (Cas (Val l) (Val a) (Val b)) σ []
          (Val n) (if decide (n = a) then <[l:=b]> σ else σ) []
    | OpS f a b σ : base_step (BinOp f (Val a) (Val b)) σ [] (Val (f a b)) σ []
    | IfS n e1 e2 σ :
        base_step (If (Val n) e1 e2) σ [] (if decide (n = 0) then e2 else e1) σ []
    | SeqS n e σ : base_step (Seq (Val n) e) σ [] e σ []
    | LoopS e σ : base_step (Loop e) σ [] (If e (Loop e) (Val 0)) σ []
    | AssertS n σ : n ≠ 0 → base_step (Assert (Val n)) σ [] (Val 0) σ []
    | ForkS e σ : base_step (Fork e) σ [] (Val 0) σ [e].

  Lemma cell_lang_mixin : EctxiLanguageMixin of_val to_val fill_item base_step.
  Proof.
    split.
    - done.
    - by intros [] ? [= <-].
    - by destruct 1.
    - intros [] e [v ?]; simplify_eq/=.
    - intros [] ???; by simplify_eq/=.
    - intros [] [] ?? ?? ?; by simplify_eq/=.
    - intros [] ?????? Hs; inversion Hs; simplify_eq/=; eauto.
  Qed.
End cell_lang.

Canonical Structure cell_ectxi_lang := EctxiLanguage cell_lang.cell_lang_mixin.
Canonical Structure cell_ectx_lang := EctxLanguageOfEctxi cell_ectxi_lang.
Canonical Structure cell_lang := LanguageOfEctx cell_ectx_lang.
Export cell_lang.

Global Instance cell_state_inhabited : Inhabited (language.state cell_lang) :=
  populate ∅.

(** * The logic of the machine *)

Class cellGS (Σ : gFunctors) := CellGS {
  #[global] cell_invGS :: invGS Σ;
  #[global] cell_heapGS :: gen_heapGS nat nat Σ;
}.

Global Instance cell_irisGS `{!cellGS Σ} : irisGS cell_lang Σ := {
  iris_invGS := cell_invGS;
  state_interp σ _ _ _ := gen_heap_interp σ;
  fork_post _ := True%I;
  num_laters_per_step _ := 0;
  state_interp_mono _ _ _ _ := fupd_intro _ _
}.

Notation "l ↦{ dq } n" := (pointsto (L:=nat) (V:=nat) l dq n)
  (at level 20, format "l  ↦{ dq }  n") : bi_scope.
Notation "l ↦ n" := (pointsto (L:=nat) (V:=nat) l (DfracOwn 1) n)
  (at level 20, format "l  ↦  n") : bi_scope.

Local Ltac solve_atomic :=
  apply strongly_atomic_atomic, ectx_language_atomic;
    [inversion 1; naive_solver
    |apply ectxi_language_sub_redexes_are_values; intros [] **; naive_solver].

Global Instance load_atomic a l : Atomic a (Load (Val l)).
Proof. solve_atomic. Qed.
Global Instance store_atomic a l n : Atomic a (Store (Val l) (Val n)).
Proof. solve_atomic. Qed.
Global Instance cas_atomic a l n m : Atomic a (Cas (Val l) (Val n) (Val m)).
Proof. solve_atomic. Qed.

Local Ltac solve_pure :=
  intros ?; apply nsteps_once, pure_base_step_pure_step; constructor;
    [intros σ; eexists _, _, _; by constructor
    |intros ????? Hs; by inversion Hs; simplify_eq].

Global Instance pure_op f a b : PureExec True 1 (BinOp f (Val a) (Val b)) (Val (f a b)).
Proof. solve_pure. Qed.
Global Instance pure_if n e1 e2 :
  PureExec True 1 (If (Val n) e1 e2) (if decide (n = 0) then e2 else e1).
Proof. solve_pure. Qed.
Global Instance pure_seq n e : PureExec True 1 (Seq (Val n) e) e.
Proof. solve_pure. Qed.
Global Instance pure_loop e : PureExec True 1 (Loop e) (If e (Loop e) (Val 0)).
Proof. solve_pure. Qed.
Global Instance pure_assert n : PureExec (n ≠ 0) 1 (Assert (Val n)) (Val 0).
Proof. solve_pure. Qed.

(* Two readings of one cell are the same number. *)
Local Ltac same_cell :=
  match goal with
  | H1 : ?σ !! ?l = Some ?a, H2 : ?σ !! ?l = Some ?b |- _ =>
      assert (a = b) as <- by
        (apply (inj Some); etrans; [symmetry; exact H1|exact H2]);
      clear H1
  end.

Section rules.
  Context `{!cellGS Σ}.
  Implicit Types (l n : nat) (E : coPset).

  (** The three instructions on a cell. Each is one step, so each may run
      inside an open invariant. *)
  Lemma wp_load E l dq n :
    l ↦{dq} n -∗ WP Load (Val l) @ E {{ v, ⌜v = n⌝ ∗ l ↦{dq} n }}.
  Proof.
    iIntros "Hl". iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "Hσ !>".
    iDestruct (gen_heap_valid with "Hσ Hl") as %?.
    iSplit. { iPureIntro. eexists _, _, _, _. by constructor. }
    iIntros "!>" (e2 σ2 efs Hstep) "_". inversion Hstep; simplify_eq.
    same_cell.
    iModIntro. iSplit; [done|]. iSplitL "Hσ"; [iExact "Hσ"|]. simpl.
    iSplit; [done|]. iExact "Hl".
  Qed.

  Lemma wp_store E l m n :
    l ↦ m -∗ WP Store (Val l) (Val n) @ E {{ _, l ↦ n }}.
  Proof.
    iIntros "Hl". iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "Hσ !>".
    iDestruct (gen_heap_valid with "Hσ Hl") as %?.
    iSplit. { iPureIntro. eexists _, _, _, _. by constructor. }
    iIntros "!>" (e2 σ2 efs Hstep) "_". inversion Hstep; simplify_eq.
    iMod (gen_heap_update with "Hσ Hl") as "[Hσ Hl]".
    iModIntro. iSplit; [done|]. iSplitL "Hσ"; [iExact "Hσ"|]. iExact "Hl".
  Qed.

  Lemma wp_cas E l n a b :
    l ↦ n -∗
    WP Cas (Val l) (Val a) (Val b) @ E
      {{ v, ⌜v = n⌝ ∗ l ↦ (if decide (n = a) then b else n) }}.
  Proof.
    iIntros "Hl". iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "Hσ !>".
    iDestruct (gen_heap_valid with "Hσ Hl") as %?.
    iSplit. { iPureIntro. eexists _, _, _, _. by constructor. }
    iIntros "!>" (e2 σ2 efs Hstep) "_". inversion Hstep; simplify_eq.
    same_cell.
    iAssert (|==> gen_heap_interp (if decide (n = a) then <[l:=b]> σ1 else σ1) ∗
                  l ↦ (if decide (n = a) then b else n))%I
      with "[Hσ Hl]" as ">[Hσ Hl]".
    { destruct (decide (n = a)); [|by iFrame].
      by iMod (gen_heap_update with "Hσ Hl") as "[$ $]". }
    iModIntro. iSplit; [done|]. iSplitL "Hσ"; [iExact "Hσ"|]. simpl.
    iSplit; [done|]. iExact "Hl".
  Qed.
End rules.

(** * The same machine with invariants by level *)

Section lev_rules.
  Context `{!cellGS Σ, !levGS Σ code, !Universe (iPropI Σ) code}.
  Implicit Types (l n : nat) (E : coPset) (e : expr) (Φ : nat → iProp Σ).

  Lemma lwp_load E l dq n Φ :
    l ↦{dq} n -∗ (l ↦{dq} n -∗ Φ n) -∗ lwp NotStuck E (Load (Val l)) Φ.
  Proof.
    iIntros "Hl HΦ". iApply (lwp_wand with "[Hl]").
    { iApply lwp_base. by iApply wp_load. }
    iIntros (v) "[-> Hl]". by iApply "HΦ".
  Qed.

  Lemma lwp_store E l m n Φ :
    l ↦ m -∗ (∀ v, l ↦ n -∗ Φ v) -∗ lwp NotStuck E (Store (Val l) (Val n)) Φ.
  Proof.
    iIntros "Hl HΦ". iApply (lwp_wand with "[Hl]").
    { iApply lwp_base. by iApply wp_store. }
    iIntros (v) "Hl". by iApply "HΦ".
  Qed.

  (** A new thread has the logic with invariants too. *)
  Lemma lwp_fork E e Φ :
    ▷ lwp NotStuck ⊤ e (λ _, True) -∗ ▷ Φ 0 -∗ lwp NotStuck E (Fork e) Φ.
  Proof.
    iIntros "He HΦ". rewrite /lwp.
    iApply (wp_lift_atomic_base_step (irisGS_gen0:=lev_irisGS)); [done|].
    iIntros (σ1 ns κ κs nt) "Hσ !>".
    iSplit. { iPureIntro. eexists _, _, _, _. by constructor. }
    iIntros "!>" (e2 σ2 efs Hstep) "_". inversion Hstep; simplify_eq.
    iModIntro. by iFrame.
  Qed.

  Lemma lwp_pure E e1 e2 φ Φ :
    PureExec φ 1 e1 e2 → φ → ▷ lwp NotStuck E e2 Φ -∗ lwp NotStuck E e1 Φ.
  Proof. iIntros (??) "H". by iApply (lwp_pure_step _ _ e1 e2 φ 1). Qed.

  Lemma lwp_bind_item Ki E e Φ :
    lwp NotStuck E e (λ v, lwp NotStuck E (fill_item Ki (Val v)) Φ) -∗
    lwp NotStuck E (fill_item Ki e) Φ.
  Proof. iApply (lwp_bind (fill_item Ki)). Qed.

  Lemma lwp_seq E e1 e2 Φ :
    lwp NotStuck E e1 (λ _, ▷ lwp NotStuck E e2 Φ) -∗
    lwp NotStuck E (Seq e1 e2) Φ.
  Proof.
    iIntros "H". iApply (lwp_bind_item (SeqCtx e2)).
    iApply (lwp_wand with "H"). iIntros (v) "H". by iApply lwp_pure.
  Qed.

  (** One is added to a cell, by a read and then a write: two steps. *)
  Lemma lwp_add_one E l n Φ :
    l ↦ n -∗ (∀ v, l ↦ (n + 1) -∗ Φ v) -∗
    lwp NotStuck E (Store (Val l) (BinOp Nat.add (Load (Val l)) (Val 1))) Φ.
  Proof.
    iIntros "Hl HΦ". iApply (lwp_bind_item (StoreRCtx l)).
    iApply (lwp_bind_item (OpLCtx Nat.add (Val 1))).
    iApply (lwp_load with "Hl"). iIntros "Hl /=".
    iApply lwp_pure; [done|]. iNext. iApply lwp_value. simpl.
    iApply (lwp_store with "Hl HΦ").
  Qed.
End lev_rules.
