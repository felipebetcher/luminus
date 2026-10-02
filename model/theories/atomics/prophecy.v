(** Prophecies: [prophecy.lus].

    A prophecy is a name and the values it will be resolved with, in order.
    [prophecy.new] makes one. An atomic instruction under [Resolve] resolves
    the first of those values to the value the instruction gives.

    On the machine the two are steps. [NewProph] gives a name the machine
    has not given. [Resolve e p w] runs the one step of the instruction
    [e], and is seen from outside as the name [p] with the value [e] gave
    and with [w]. The logic keeps, beside the state of the machine, what
    the steps to come resolve each name with. So the values a prophecy
    holds are those of the run, and a proof may read them before the
    instruction that gives them. *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.gpfsl.logic Require Import lifting proofmode new_delete.
From luminus.atomics Require Export shared.
From luminus Require Import builtin.
From luminus.threads Require Import soundness.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.

(** The instructions of memory that are one step: what a [Resolve] takes. *)
Lemma read_instr o (l : loc) : Relaxed ⊑ o → atomic_instr (Read o #l).
Proof. destruct o; [done|..]; rewrite /=; eauto. Qed.
Lemma write_instr o (l : loc) (z : Z) : Relaxed ⊑ o → atomic_instr (Write o #l #z).
Proof. destruct o; [done|..]; rewrite /=; eauto. Qed.
Lemma cas_instr (l : loc) (e d : Z) orf or ow :
  atomic_instr (CAS #l #e #d orf or ow).
Proof. rewrite /=. eauto. Qed.
Lemma rmw_instr op (l : loc) (k : Z) or ow : atomic_instr (Rmw op #l #k or ow).
Proof. rewrite /=. eauto. Qed.

(** An instruction of memory under a [Resolve] is one step. *)
Lemma resolve_atomic e (p : proph_id) (w : val) :
  atomic_instr e → Atomic (Resolve e #(Z.pos p) w).
Proof.
  intros. rewrite /Atomic /=. split; [done|]. split; [by eexists|].
  by rewrite to_of_val.
Qed.

Section prophecy.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (p : proph_id) (pvs : list (val * val)) (w : val).
  Implicit Types (tid : thread_id) (E : coPset) (Φ : val → vProp).

  (** [Prophecy(name, values)]: the prophecy [p] will be resolved with
      [pvs], in order. Each is the value an instruction gave, with the
      value its [Resolve] carried. It does not depend on what a thread has
      seen. *)
  Definition prophecy p pvs : vProp := ⎡proph p pvs⎤.

  Global Instance prophecy_objective p pvs : Objective (prophecy p pvs).
  Proof. apply _. Qed.

  (** A prophecy is held once. *)
  Lemma prophecy_once p pvs1 pvs2 : prophecy p pvs1 -∗ prophecy p pvs2 -∗ False.
  Proof.
    rewrite /prophecy. iIntros "H1 H2". iCombine "H1 H2" as "H".
    iDestruct (embed_mono _ False%I with "H") as "H"; [|by rewrite embed_pure].
    iIntros "[H1 H2]". iApply (proph_exclusive with "H1 H2").
  Qed.

  (** [prophecy.new]: a new name, and the values it will be resolved with. *)
  Lemma prophecy_new tid E Φ :
    ↑histN ⊆ E →
    (∀ p pvs, prophecy p pvs -∗ Φ #(Z.pos p)) -∗ vlwp tid E NewProph Φ.
  Proof.
    iIntros (?) "HΦ". iApply vlwp_base; [done|].
    iApply wp_new_proph; [done|]. iIntros "!>" (p pvs) "Hp". by iApply "HΦ".
  Qed.

  (** An atomic instruction under [Resolve]: the rule of the instruction,
      and the first value of the prophecy is the value the instruction
      gave, with [w]. *)
  Lemma prophecy_resolve tid E e Φ p w pvs :
    atomic_instr e → to_val e = None → ↑histN ⊆ E →
    prophecy p pvs -∗
    WP e @ tid; E {{ r, ∀ pvs', ⌜pvs = (r, w) :: pvs'⌝ -∗
                      prophecy p pvs' -∗ Φ r }} -∗
    vlwp tid E (Resolve e #(Z.pos p) w) Φ.
  Proof.
    iIntros (???) "Hp WP". iApply vlwp_base; [done|].
    by iApply (wp_resolve with "Hp WP").
  Qed.

  (** The same where invariants of the kind [.Atomic] are open across the
      instruction: the prophecy is resolved before they close. *)
  Lemma prophecy_resolve_atomic tid E e Φ b p w pvs :
    atomic_instr e → to_val e = None → ↑histN ⊆ E →
    prophecy p pvs -∗
    (mask Shared b ={E}=∗
      WP e @ tid; E {{ r, ∀ pvs', ⌜pvs = (r, w) :: pvs'⌝ -∗
                        prophecy p pvs' ={E}=∗ mask Shared b ∗ Φ r }}) -∗
    vlwp tid E (Resolve e #(Z.pos p) w) Φ.
  Proof.
    iIntros (Hi He ?) "Hp H". pose proof (resolve_atomic e p w Hi).
    iApply (vlwp_atomic _ _ _ _ b); [done|done|]. iIntros "Hm".
    iMod ("H" with "Hm") as "WP". iModIntro.
    iApply (wp_resolve with "Hp"); [done..|].
    iApply (base_logic.weakestpre.wp_wand with "WP"). iIntros (r) "H".
    iIntros (pvs' ->) "Hp".
    by iApply "H".
  Qed.

  (** ** [resolve], standing alone *)

  (** In the library [resolve] is a call of its own, with the value the
      program computed. The machine resolves a prophecy at a step of
      memory, so the call is a fence that releases nothing, under a
      [Resolve] that carries the value. *)
  Definition resolve (p : proph_id) (w : val) : expr :=
    Resolve FenceRel #(Z.pos p) w.

  (** [Prophecy(name, values)], where a value is one word: the values the
      calls of [resolve] to come carry, in order. *)
  Definition Prophecy p (vs : list val) : vProp :=
    ∃ pvs, prophecy p pvs ∗ ⌜vs = pvs.*2⌝.

  (** A [Prophecy] is objective. *)
  Global Instance Prophecy_objective p vs : Objective (Prophecy p vs).
  Proof. apply _. Qed.

  (** [prophecy.new], with the list of its values. *)
  Lemma new_spec tid E Φ :
    ↑histN ⊆ E →
    (∀ p vs, Prophecy p vs -∗ Φ #(Z.pos p)) -∗ vlwp tid E NewProph Φ.
  Proof.
    iIntros (?) "HΦ". iApply prophecy_new; [done|]. iIntros (p pvs) "Hp".
    iApply ("HΦ" $! p (pvs.*2)). iExists pvs. by iFrame.
  Qed.

  (** [prophecy.resolve]: the list starts with the value, and the
      [Prophecy] is that of the rest. *)
  Lemma resolve_spec tid E Φ p w vs :
    ↑histN ⊆ E →
    Prophecy p vs -∗
    (∀ rest, ⌜vs = w :: rest⌝ -∗ Prophecy p rest -∗ Φ #☠) -∗
    vlwp tid E (resolve p w) Φ.
  Proof.
    iIntros (?) "(%pvs & Hp & ->) HΦ". rewrite /resolve.
    iApply (prophecy_resolve with "Hp"); [done..|].
    iApply (wp_rel_fence True%I with "[//]"); [done|].
    iIntros "!> _" (pvs' ->) "Hp". iApply ("HΦ" $! (pvs'.*2) with "[//]").
    iExists pvs'. by iFrame.
  Qed.

  (** [prophecy.end]: a prophecy may be dropped, whatever its list still
      holds. *)
  Lemma prophecy_end p vs E : Prophecy p vs ={E}=∗ True.
  Proof. by iIntros "_". Qed.

  (** ** A program *)

  (** It makes a prophecy, and resolves it with the value a load gives. The
      proof holds, before the load, the value the load will give. *)
  Definition foresee : expr :=
    let: "c" := new [ #1] in
    "c" <- #7;;
    let: "p" := NewProph in
    Resolve (!ʳˡˣ"c") "p" #☠.

  Lemma foresee_spec tid : ⊢ vlwp tid ⊤ foresee (λ v, ⌜v = #7⌝).
  Proof.
    rewrite /foresee.
    vlwp_bind (new _). iApply vlwp_base; [done|].
    wp_apply (local_begin int with "[//]"); [done|]. iIntros (c) "[Hc _]".
    vlwp_let.
    vlwp_bind (_ <- _)%E. iApply vlwp_base; [done|].
    wp_apply (store_one int _ _ _ _ 7%Z #7 with "[$Hc]"); [done..|].
    iIntros "Hc". vlwp_seq.
    vlwp_bind NewProph. iApply prophecy_new; [done|]. iIntros (p pvs) "Hp".
    vlwp_let.
    iMod (cell_make c (λ _, Final) 7 True%I with "[//] Hc")
      as (γ t V) "(Hcell & Hsh & #HV & _ & _ & _)".
    iApply (prophecy_resolve _ _ _ _ _ (LitV LitPoison) with "Hp");
      [by apply read_instr|done|done|].
    iApply (cell_load with "[$Hcell $Hsh $HV]"); [done..|].
    iIntros "!>" (z' t' V' V'') "(Hcell & _ & _ & _ & #Hw' & _)".
    iDestruct (cell_wrote with "Hcell Hw'") as %(_ & Heq & Hfin).
    destruct (Heq (Hfin eq_refl)) as [-> _].
    (* The prophecy held the value of the load from the start. *)
    by iIntros (pvs' ->) "Hp".
  Qed.
End prophecy.

Global Typeclasses Opaque prophecy Prophecy.

(** No thread of the program is ever stuck, and it gives 7. *)
Theorem foresee_safe : safe foresee (λ v, v = #7).
Proof.
  apply (soundness_invariants Empty_set). iIntros (Σ Hm Ha Hc Hl _ tid) "_ _".
  iApply foresee_spec.
Qed.
