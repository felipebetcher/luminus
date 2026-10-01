(** Soundness: a program proved with the lemmas of the model has no
    undefined behaviour.

    The lemmas of the model are statements of the logic iRC11. This file
    ties them to the machine: it gives the ghost state the model needs, and
    reads the adequacy theorem of gpfsl for it.

    Undefined behaviour is a thread that is stuck: its expression is no
    value and the machine has no step for it. On this machine that is:

    - a load, a store or a free of a cell that no allocation made, or of a
      cell of a block that was freed: use after free, and double free. The
      step of a load asks a cell that is allocated ([read_step], [ALLOC]),
      and the steps of a store and of a free ask the same;
    - a load that is not atomic and races with a store, and a store or a
      free that races with any access: the step asks that every access the
      thread has not seen is no race ([drf_pre]);
    - an operator, a branch, an address or a call on poison, which is what
      a cell holds before its first store: the word of a cell that was
      never written is used;
    - an operator on words it is not defined on.

    A cell that a value moved out of still holds its word, so the machine
    does not see that it is empty. That a program never reads such a cell
    is what the logic says before the machine does: [read] and [move_out]
    ask a full content, and no lemma gives one for a cell that is empty. *)

From iris.algebra Require Import auth.
From iris.program_logic Require Import adequacy.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From gpfsl.base_logic Require Import adequacy.
From gpfsl.logic Require Import lifting proofmode.
From luminus Require Import types.
From iris.prelude Require Import options.

(** The ghost state of the model, over the erased atoms [A]: that of the
    machine, the shares of the right to free, the marks of the cells, and
    the erased part of what the cells hold. *)
Definition memΣ (A : Type) : gFunctors :=
  #[noprolΣ; GFunctor (authR shareUR); ghost_varΣ nat; GFunctor (towerUR A)].

Class memGpreS (A : Type) Σ := MemGpreS {
  #[global] mem_pre_noprolG :: noprolGpreS Σ;
  #[global] mem_pre_shareG :: inG Σ (authR shareUR);
  #[global] mem_pre_fillG :: ghost_varG Σ nat;
  #[global] mem_pre_towerG :: inG Σ (towerUR A);
}.

Global Instance subG_memGpreS A Σ : subG (memΣ A) Σ → memGpreS A Σ.
Proof. solve_inG. Qed.

(** The model over a signature that has its ghost state. Nothing is
    allocated before the program runs: every name of ghost state is kept
    in the mark of a cell, which an allocation sets. *)
Definition memG_of A Σ `{!memGpreS A Σ} (Hn : noprolG Σ) : memG Σ :=
  {| mem_atom := A; mem_noprolG := Hn |}.

(** The machine starts with one thread, which has seen nothing, and with a
    memory that holds no cell. *)
Definition start (e : expr) : nopro_lang.expr := (e at init_tview)%E.
Definition empty_memory : language.state nopro_lang := mkGB ∅ ∅ ∅.

(** A thread is not stuck: it is a value, or the machine has a step for
    it. *)
Definition not_stuck_thread (e : nopro_lang.expr) (σ : language.state nopro_lang) :
    Prop :=
  is_Some (nopro_lang.to_val e) ∨ reducible e σ.

(** A program [e] is safe, with the result [φ]: from the empty memory,
    after any number of steps of any of its threads, in any order, no
    thread is stuck, and where the first thread has ended, its value
    satisfies [φ]. *)
Definition safe (e : expr) (φ : val → Prop) : Prop :=
  ∀ threads σ,
    rtc erased_step ([start e], empty_memory) (threads, σ) →
    (∀ e', e' ∈ threads → not_stuck_thread e' σ) ∧
    (∀ (v : nopro_lang.val) rest,
      threads = nopro_lang.of_val v :: rest → φ v).

(** The soundness of the model. A program is proved when, for every
    signature with the model, where the erased atoms are [A], the program
    has a weakest precondition from the [Heap] alone: the proof has the
    lemmas of the model and the rules of the logic, and nothing of the
    state of the machine. Such a program is safe: no use after free, no
    double free, no race on a cell that is not atomic, no use of a word
    that was never written. *)
Theorem soundness (A : Type) (e : expr) (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ), @mem_atom Σ Hm = A →
    ∀ tid, heap -∗ WP e @ tid; ⊤ {{ v, ⌜φ v⌝ }}) →
  safe e φ.
Proof.
  intros Hwp.
  assert (adequate NotStuck (start e) empty_memory (λ v _, φ v)) as Had.
  { apply (noprol_adequacy_no_time' (memΣ A)). intros Hn tid.
    iApply (Hwp (memΣ A) (memG_of A (memΣ A) Hn) eq_refl tid). by rewrite /heap. }
  intros threads σ Hsteps. split.
  - intros e' He'. by eapply (adequate_not_stuck _ _ _ _ Had).
  - intros v rest ->. by eapply (adequate_result _ _ _ _ Had).
Qed.
