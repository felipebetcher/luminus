(** Soundness of the model: memory, invariants and threads together.

    [adequacy.v] says that a program proved with the lemmas of memory is
    safe. This file says the same of a program proved with them and with
    the invariants by level: [soundness_invariants] has the form of
    [soundness] there, with [vlwp] in the place of the weakest precondition
    of the machine, and the [Mask] at the top of the first thread beside
    the [Heap].

    A proof with no invariant is a proof here ([vlwp_base]). So
    [soundness_memory] gives the theorem of [adequacy.v] back from this
    one: one statement covers both. *)

From iris.algebra Require Import auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.program_logic Require Import adequacy.
From luminus.invariants Require Export soundness.
From luminus.invariants Require Export tokens.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Export adequacy.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.

(** The ghost state of the model with invariants, over the erased atoms
    [A]: that of memory, that of the atomic cells of the machine, that of
    the cells of the library, and the registry of the invariants. *)
Definition modelΣ (A : Type) : gFunctors :=
  #[memΣ A; atomicΣ; cellΣ; levΣ (codes A)].

(** What the codes mean, once the ghost state of the machine is there. *)
Definition model_universe (A : Type)
    `{!noprolG (modelΣ A), !levGS (modelΣ A) (codes A)} :
    Universe (vPropI (modelΣ A)) (codes A) :=
  weak_universe (memG0:=memG_of A (modelΣ A) _).

(** A program is proved when, for every signature with the model, it has a
    weakest precondition of the logic of invariants from the [Heap] and the
    [Mask] at the top of the first thread. Such a program is safe, as [safe] says
    in [adequacy.v]: after any number of steps of any of its threads, in
    any order, no thread is stuck. *)
Theorem soundness_invariants (A : Type) (e : expr) (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ) (Ha : atomicG Σ) (Hc : cellG Σ) (Hl : levGS Σ code),
    @mem_atom Σ Hm = A →
    ∀ tid, heap -∗ closed (Thread 0) -∗ vlwp tid ⊤ e (λ v, ⌜φ v⌝)) →
  safe e φ.
Proof.
  intros Hwp.
  assert (adequate NotStuck (start e) empty_memory (λ v _, φ v)) as Had.
  { apply (vlwp_adequacy_start (modelΣ A) (codes A) (@model_universe A)).
    iIntros (Hn Hl tid) "_ Hroot".
    iApply (Hwp (modelΣ A) (memG_of A (modelΣ A) Hn) _ _ Hl eq_refl tid
              with "[] Hroot").
    by rewrite /heap. }
  intros threads σ Hsteps. split.
  - intros e' He'. by eapply (adequate_not_stuck _ _ _ _ Had).
  - intros v rest ->. by eapply (adequate_result _ _ _ _ Had).
Qed.

(** The signature of a program: that of the model, and [G], the cameras
    of the ghost state the program makes, one for each algebra of
    [ghost.lus] it uses ([algebraΣ] of [std/ghost.v]). *)
Definition programΣ (A : Type) (G : gFunctors) : gFunctors :=
  #[modelΣ A; G].

Definition program_universe (A : Type) (G : gFunctors)
    `{!noprolG (programΣ A G), !levGS (programΣ A G) (codes A)} :
    Universe (vPropI (programΣ A G)) (codes A) :=
  weak_universe (memG0:=memG_of A (programΣ A G) _).

(** [soundness_invariants] for a program with ghost state of its own: the
    proof holds in every signature that has the model and [G]. *)
Theorem soundness_program (A : Type) (G : gFunctors) (e : expr)
    (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ) (Ha : atomicG Σ) (Hc : cellG Σ) (Hl : levGS Σ code),
    subG G Σ → @mem_atom Σ Hm = A →
    ∀ tid, heap -∗ closed (Thread 0) -∗ vlwp tid ⊤ e (λ v, ⌜φ v⌝)) →
  safe e φ.
Proof.
  intros Hwp.
  assert (adequate NotStuck (start e) empty_memory (λ v _, φ v)) as Had.
  { apply (vlwp_adequacy_start (programΣ A G) (codes A) (@program_universe A G)).
    iIntros (Hn Hl tid) "_ Hroot".
    iApply (Hwp (programΣ A G) (memG_of A (programΣ A G) Hn) _ _ Hl _ eq_refl
              tid with "[] Hroot").
    by rewrite /heap. }
  intros threads σ Hsteps. split.
  - intros e' He'. by eapply (adequate_not_stuck _ _ _ _ Had).
  - intros v rest ->. by eapply (adequate_result _ _ _ _ Had).
Qed.

(** The soundness of memory is the case with no invariant. *)
Corollary soundness_memory (A : Type) (e : expr) (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ), @mem_atom Σ Hm = A →
    ∀ tid, heap -∗ WP e @ tid; ⊤ {{ v, ⌜φ v⌝ }}) →
  safe e φ.
Proof.
  intros Hwp. apply (soundness_invariants A). iIntros (Σ Hm Ha Hc Hl HA tid) "Hh _".
  iApply vlwp_base; [done|]. by iApply (Hwp Σ Hm HA tid with "Hh").
Qed.
