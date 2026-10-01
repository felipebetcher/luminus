(** The same logic over the machine of weak memory.

    [logic.v] asks nothing of the machine but a weakest precondition of
    Iris. The machine of gpfsl, with its memory orders, has one. So its
    rules hold under [lwp], and an invariant by level opens across one of
    its atomic instructions.

    This is the logic of gpfsl over [iProp]. Its propositions that depend on
    what a thread has seen are built on top of this one, and are not lifted
    here. *)

From iris.proofmode Require Import proofmode.
From gpfsl.base_logic Require Import history iwp.
From luminus.invariants Require Import logic.
From iris.prelude Require Import options.

Section weak.
  Context `{!noprolG Σ, !levGS Σ code, !Universe Σ code}.
  Implicit Types (e : language.expr nopro_lang).
  Implicit Types (Φ : language.val nopro_lang → iProp Σ).

  Lemma lwp_weak_base E e Φ : WP e @ E {{ Φ }} ⊢ lwp NotStuck E e Φ.
  Proof. apply lwp_base. Qed.

  Lemma lwp_weak_atomic E e Φ b `{!Atomic WeaklyAtomic e} :
    language.to_val e = None →
    (mask b ={E}=∗ WP e @ E {{ v, |={E}=> mask b ∗ Φ v }}) ⊢
    lwp NotStuck E e Φ.
  Proof. intros. by apply lwp_atomic. Qed.
End weak.
