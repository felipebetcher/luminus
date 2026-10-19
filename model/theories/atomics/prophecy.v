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
From luminus Require Import builtin wide.
From luminus.threads Require Import soundness.
From luminus.invariants Require Import world.
From luminus.std Require Import bytes.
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
Lemma load_instr o (l : loc) : atomic_instr (LoadN 8 o #l).
Proof. rewrite /=. eauto. Qed.

(** An instruction of memory under a [Resolve] is one step. *)
Lemma resolve_atomic e (p : proph_id) (w : val) :
  atomic_instr e → Atomic (Resolve e #(LitProph p) w).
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
    (∀ p pvs, prophecy p pvs -∗ Φ #(LitProph p)) -∗ vlwp tid E NewProph Φ.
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
    vlwp tid E (Resolve e #(LitProph p) w) Φ.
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
    vlwp tid E (Resolve e #(LitProph p) w) Φ.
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
      program computed, and the backend emits nothing for it. The machine
      resolves a prophecy at a step, so the call is [NdInt] under a
      [Resolve] that carries a word: a step that touches neither the memory
      nor a view, and whose number nothing reads. A run of the compiled
      program is a run of the model with those steps taken out.

      A value is its words, [ty_size T] of them, so it is resolved by one
      such step for each word, after one that carries [#0] and marks where
      the value starts: a value of no word is seen so too. *)
  Fixpoint resolve_words (p : proph_id) (ws : list val) : expr :=
    match ws with
    | [] => #☠
    | w :: ws => (Resolve NdInt #(LitProph p) w ;; resolve_words p ws)%E
    end.

  Definition resolve (p : proph_id) (ws : list val) : expr :=
    resolve_words p (#0 :: ws).

  Global Instance resolve_words_closed X p ws : Closed X (resolve_words p ws).
  Proof.
    revert X. induction ws as [|w ws IH]; intros X; [done|].
    rewrite /Closed /= !andb_True. split_and!; [apply IH|apply is_closed_of_val|done].
  Qed.

  (** The values of [T] that words are: a mark, then the words of a value.
      The list stops at the first words that are no value. [fuel] bounds
      the count of values: each takes one word at least. *)
  Fixpoint values_of (T : type Σ) (fuel : nat) (ws : list val) : list (ty_car T) :=
    match fuel, ws with
    | S fuel, _ :: ws =>
      match ty_decode T (take (ty_size T) ws) with
      | Some v => v :: values_of T fuel (drop (ty_size T) ws)
      | None => []
      end
    | _, _ => []
    end.

  Lemma values_of_fuel T f1 f2 ws :
    (length ws ≤ f1)%nat → (length ws ≤ f2)%nat → values_of T f1 ws = values_of T f2 ws.
  Proof.
    revert f2 ws. induction f1 as [|f1 IH]; intros [|f2] [|w ws] H1 H2;
      simpl in *; try done; try lia.
    destruct (ty_decode T _); [|done]. f_equal. apply IH; rewrite length_drop; lia.
  Qed.

  Definition values (T : type Σ) (ws : list val) : list (ty_car T) :=
    values_of T (length ws) ws.

  Lemma values_cons T w ws rest v :
    ty_decode T ws = Some v → length ws = ty_size T →
    values T (w :: ws ++ rest) = v :: values T rest.
  Proof.
    intros Hd Hl. rewrite /values /= take_app_length' // Hd drop_app_length' //.
    f_equal. apply values_of_fuel; rewrite ?length_app; lia.
  Qed.

  (** [Prophecy(name, values)]: the values of [T] that the calls of
      [resolve] to come carry, in order. *)
  Definition Prophecy (T : type Σ) p (vs : list (ty_car T)) : vProp :=
    ∃ pvs, prophecy p pvs ∗ ⌜vs = values T (pvs.*2)⌝.

  (** A [Prophecy] is objective. *)
  Global Instance Prophecy_objective T p vs : Objective (Prophecy T p vs).
  Proof. apply _. Qed.

  (** [prophecy.new], with the list of its values. The machine makes the
      name: the step [NewProph]. *)
  Lemma new_spec T tid E Φ :
    ↑histN ⊆ E →
    (∀ p vs, Prophecy T p vs -∗ Φ #(LitProph p)) -∗ vlwp tid E NewProph Φ.
  Proof.
    iIntros (?) "HΦ". iApply prophecy_new; [done|]. iIntros (p pvs) "Hp".
    iApply ("HΦ" $! p (values T pvs.*2)). iExists pvs. by iFrame.
  Qed.

  (** The steps of [resolve_words]: the prophecy is resolved with each word,
      in order. *)
  Lemma resolve_words_spec tid E Φ p ws pvs :
    ↑histN ⊆ E →
    prophecy p pvs -∗
    (∀ pvs', ⌜pvs.*2 = ws ++ pvs'.*2⌝ -∗ prophecy p pvs' -∗ Φ #☠) -∗
    vlwp tid E (resolve_words p ws) Φ.
  Proof.
    iIntros (?) "Hp HΦ". iInduction ws as [|w ws IH] forall (pvs); simpl.
    { iApply vlwp_value_into. by iApply ("HΦ" with "[//] Hp"). }
    vlwp_bind (Resolve _ _ _).
    iApply (prophecy_resolve with "Hp"); [done..|].
    iApply (wp_nd_int with "[//]").
    iIntros "!>" (z) "_". iIntros (pvs1 ->) "Hp". vlwp_seq.
    iApply ("IH" with "Hp"). iIntros (pvs' Heq) "Hp".
    iApply ("HΦ" with "[%] Hp"). simpl. f_equal. apply Heq.
  Qed.

  (** [prophecy.resolve]: the list starts with the value, and the
      [Prophecy] is that of the rest. The value is one the program holds,
      with its words; it is filled, and its type keeps no erased level and,
      where it has no word, is fixed: its words are all of it. *)
  Lemma resolve_spec T tid E Φ p vs v ws :
    ↑histN ⊆ E →
    ty_filled T v → Forall (λ h, h = O) (ty_heights T) →
    (ty_size T = O → ty_fixed T = true) →
    Prophecy T p vs -∗ ty_rep T v 1 ws -∗
    (∀ rest, ⌜vs = v :: rest⌝ -∗ Prophecy T p rest -∗ ty_rep T v 1 ws -∗ Φ #☠) -∗
    vlwp tid E (resolve p ws) Φ.
  Proof.
    iIntros (? Hf Hh Hfx) "(%pvs & Hp & ->) Hv HΦ".
    iDestruct (ty_decode_rep with "Hv") as %Hd.
    iDestruct (ty_rep_size with "Hv") as %Hl.
    iApply (resolve_words_spec with "Hp"); [done|].
    iIntros (pvs' Heq) "Hp". iApply ("HΦ" with "[%] [Hp] Hv").
    - rewrite Heq /=. by apply values_cons; [apply Hd|].
    - iExists pvs'. by iFrame.
  Qed.

  (** [prophecy.resolve], with the premises of the library: [filled] is
      [Filled(value)], and [valid] is [Valid(V, to_bytes(value))]. [Valid]
      gives [whole], so the type keeps no erased level and is fixed where
      it has no cell. *)
  Lemma resolve_valid T tid E Φ p vs v ws
      (valid : valid_bytes T (layout.to_bytes (ty_layout T) (ty_view T) v)) :
    ↑histN ⊆ E → ty_filled T v →
    Prophecy T p vs -∗ ty_rep T v 1 ws -∗
    (∀ rest, ⌜vs = v :: rest⌝ -∗ Prophecy T p rest -∗ ty_rep T v 1 ws -∗ Φ #☠) -∗
    vlwp tid E (resolve p ws) Φ.
  Proof.
    have Hw := layout.valid_whole (valid_layout _ _ valid).
    iIntros (? Hf) "Hp Hv HΦ".
    iApply (resolve_spec with "Hp Hv HΦ"); [done|done| |].
    - rewrite ty_whole_heights //. by apply Forall_replicate.
    - intros _. by apply ty_whole_fixed.
  Qed.

  (** [prophecy.end]: a prophecy may be dropped, whatever its list still
      holds. *)
  Lemma prophecy_end T p vs E : Prophecy T p vs ={E}=∗ True.
  Proof. by iIntros "_". Qed.

  (** ** A program *)

  (** It makes a prophecy, and resolves it with the value a load gives. The
      proof holds, before the load, the value the load will give. *)
  Definition foresee : expr :=
    let: "c" := new_at 8 [ #8] in
    store_word ["c"; #8; #7];;
    let: "p" := NewProph in
    Resolve (LoadN 8 Relaxed "c") "p" #☠.

  Lemma foresee_spec tid : ⊢ vlwp tid ⊤ foresee (λ v, ⌜v = #7⌝).
  Proof.
    rewrite /foresee.
    vlwp_bind (new_at _ _). iApply vlwp_base; [done|].
    wp_apply (local_begin u64 with "[//]"); [done|]. iIntros (c) "[Hc _]".
    vlwp_let.
    vlwp_bind (store_word _). iApply vlwp_base; [done|].
    wp_apply (write_integer false 8 is_align_8 _ _ _ _ 7%Z with "Hc");
      [done|apply in_width_u64, u64_byte; lia|].
    iIntros "Hc". vlwp_seq.
    vlwp_bind NewProph. iApply prophecy_new; [done|]. iIntros (p pvs) "Hp".
    vlwp_let.
    iMod (cell_make c (λ _, Final) 7 True%I with "[//] Hc")
      as (γ t V) "(Hcell & Hsh & #HV & _ & _ & _)".
    iApply (prophecy_resolve _ _ _ _ _ (LitV LitPoison) with "Hp");
      [by apply load_instr|done|done|].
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
