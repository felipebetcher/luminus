(** Prophecies cost nothing.

    [prophecy.new] is a tracked function and [prophecy.resolve] emits no
    code (lang.md 5). The machine of the model has them as steps: [NewProph]
    gives a name, and [Resolve e0 p w] takes the one step of the instruction
    [e0]. This file proves that the two are erased: a program that is safe
    is safe with its prophecies taken out, and each result of the program
    without them is the erasure of a result of the program with them.

    The erasure makes a name poison, [NewProph] the step [Skip] that gives
    poison, and [Resolve e0 _ _] its instruction [e0]. Every step treats a
    name as it treats poison, and no part of a [Resolve] is evaluated in a
    context, so the two programs step in lock step. The proof is that of
    Jung et al., "The Future is Ours: Prophecy Variables in Separation
    Logic" (POPL 2020): every run of the program without its prophecies is
    the erasure of a run of the program, and a thread of the erasure that
    has a step is the erasure of a thread that is not stuck, which has the
    step it is the erasure of. *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.program_logic Require Import language ectx_language ectxi_language.
From luminus.gpfsl.lang Require Import notation.
From luminus Require Import memory_map adequacy.
From luminus.threads Require Import soundness.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.

(* The lemmas below compute substitutions. *)
Local Arguments base.subst : clear simpl.
Local Arguments base.subst _ _ !_ /.

(** * The erasure of a program *)

Definition erase_lit (l : lit) : lit :=
  match l with LitProph _ => LitPoison | l => l end.

Fixpoint erase_expr (e : expr) : expr :=
  match e with
  | Var x => Var x
  | Rec f xl e => Rec f xl (erase_expr e)
  | App e el => App (erase_expr e) (map erase_expr el)
  | Lit l => Lit (erase_lit l)
  | UnOp op e => UnOp op (erase_expr e)
  | BinOp op e1 e2 => BinOp op (erase_expr e1) (erase_expr e2)
  | NdInt => NdInt
  | Case e el => Case (erase_expr e) (map erase_expr el)
  | Fork e => Fork (erase_expr e)
  | Read o e => Read o (erase_expr e)
  | Write o e1 e2 => Write o (erase_expr e1) (erase_expr e2)
  | CAS e0 e1 e2 orf or ow =>
      CAS (erase_expr e0) (erase_expr e1) (erase_expr e2) orf or ow
  | FenceAcq => FenceAcq
  | FenceRel => FenceRel
  | FenceSC => FenceSC
  | Alloc a e => Alloc a (erase_expr e)
  | Free e1 e2 => Free (erase_expr e1) (erase_expr e2)
  | RmwAt w op e1 e2 or ow => RmwAt w op (erase_expr e1) (erase_expr e2) or ow
  | Wide k w e0 e1 e2 => Wide k w (erase_expr e0) (erase_expr e1) (erase_expr e2)
  | NewProph => Skip
  | Resolve e0 _ _ => erase_expr e0
  end.

Lemma erase_expr_closed X e : is_closed X e → is_closed X (erase_expr e).
Proof.
  revert e X. fix FIX 1.
  intros [x|f xl e|e el|l|op e|op e1 e2| |e el|e|o e|o e1 e2|e0 e1 e2 orf or ow
         | | | |a e|e1 e2|w op e1 e2 or ow|k w e0 e1 e2| |e0 e1 e2] X; simpl;
    rewrite ?andb_True.
  - done.
  - apply FIX.
  - intros [He Hel]. split; [by apply FIX|]. clear He.
    induction el as [|e' el IH]; [done|]. simpl in *. rewrite andb_True in Hel.
    rewrite andb_True. destruct Hel as [He' Hel]. split; [by apply FIX|by apply IH].
  - done.
  - apply FIX.
  - intros [??]. split; by apply FIX.
  - done.
  - intros [He Hel]. split; [by apply FIX|]. clear He.
    induction el as [|e' el IH]; [done|]. simpl in *. rewrite andb_True in Hel.
    rewrite andb_True. destruct Hel as [He' Hel]. split; [by apply FIX|by apply IH].
  - apply FIX.
  - apply FIX.
  - intros [??]. split; by apply FIX.
  - intros [[??]?]. split_and!; by apply FIX.
  - done.
  - done.
  - done.
  - apply FIX.
  - intros [??]. split; by apply FIX.
  - intros [??]. split; by apply FIX.
  - intros [[??]?]. split_and!; by apply FIX.
  - done.
  - intros [[??]?]. by apply FIX.
Qed.

Definition erase_val (v : val) : val :=
  match v with
  | LitV l => LitV (erase_lit l)
  | @RecV f xl e H => @RecV f xl (erase_expr e) (erase_expr_closed _ _ H)
  end.

(** A thread: an expression with the view of its thread. *)
Definition erase_thread (e : nopro_lang.expr) : nopro_lang.expr :=
  mkExpr (erase_expr e.(nopro_lang.expr_expr)) e.(nopro_lang.expr_view).

(** The memory with each word of a message erased, no name of a prophecy:
    the erasure makes none, and the addresses exposed as they are. The two
    operators on them are their own erasure, and read and write them alike
    in both programs. *)
Definition erase_global (σ : state) : state := map_global erase_val σ.
Definition erase_pstate (ρ : pstate) : pstate :=
  mkPState (erase_global ρ) ∅ ρ.(exposed).

(** ** The erasure commutes with the syntax *)

Lemma list_map_fmap {A B} (f : A → B) (l : list A) : map f l = f <$> l.
Proof. induction l as [|x l IH]; [done|]. by rewrite /= IH. Qed.

Lemma erase_of_val v : erase_expr (of_val v) = of_val (erase_val v).
Proof. by destruct v. Qed.

Lemma erase_of_vals vl : map erase_expr (of_val <$> vl) = of_val <$> (erase_val <$> vl).
Proof. induction vl as [|v vl IH]; [done|]. by rewrite /= erase_of_val IH. Qed.

Lemma erase_to_val e v : to_val e = Some v → to_val (erase_expr e) = Some (erase_val v).
Proof. intros <-%of_to_val. by rewrite erase_of_val to_of_val. Qed.

Lemma erase_subst x es e :
  erase_expr (subst x es e) = subst x (erase_expr es) (erase_expr e).
Proof.
  revert e. fix FIX 1.
  intros [y|f xl e|e el|l|op e|op e1 e2| |e el|e|o e|o e1 e2|e0 e1 e2 orf or ow
         | | | |a e|e1 e2|w op e1 e2 or ow|k w e0 e1 e2| |e0 e1 e2]; simpl.
  - by repeat case_bool_decide.
  - case_bool_decide; by rewrite ?FIX.
  - rewrite FIX. f_equal. induction el as [|e' el IH]; [done|]. simpl. by rewrite FIX IH.
  - done.
  - by rewrite FIX.
  - by rewrite !FIX.
  - done.
  - rewrite FIX. f_equal. induction el as [|e' el IH]; [done|]. simpl. by rewrite FIX IH.
  - by rewrite FIX.
  - by rewrite FIX.
  - by rewrite !FIX.
  - by rewrite !FIX.
  - done.
  - done.
  - done.
  - by rewrite FIX.
  - by rewrite !FIX.
  - by rewrite !FIX.
  - by rewrite !FIX.
  - by repeat case_bool_decide.
  - apply FIX.
Qed.

Lemma erase_subst' b es e :
  erase_expr (subst' b es e) = subst' b (erase_expr es) (erase_expr e).
Proof. destruct b; [done|apply erase_subst]. Qed.

Lemma erase_subst_l xl esl e :
  erase_expr <$> subst_l xl esl e = subst_l xl (map erase_expr esl) (erase_expr e).
Proof.
  revert esl. induction xl as [|x xl IH]; intros [|es esl]; simpl; try done.
  rewrite -IH. destruct (subst_l xl esl e); simpl; [|done]. by rewrite erase_subst'.
Qed.

Definition erase_ectx_item (Ki : ectx_item) : ectx_item :=
  match Ki with
  | UnOpCtx op => UnOpCtx op
  | BinOpLCtx op e2 => BinOpLCtx op (erase_expr e2)
  | BinOpRCtx op v1 => BinOpRCtx op (erase_val v1)
  | AppLCtx e2 => AppLCtx (map erase_expr e2)
  | AppRCtx v vl el => AppRCtx (erase_val v) (erase_val <$> vl) (map erase_expr el)
  | ReadCtx o => ReadCtx o
  | WriteLCtx o e2 => WriteLCtx o (erase_expr e2)
  | WriteRCtx o v1 => WriteRCtx o (erase_val v1)
  | CasLCtx orf or ow e1 e2 => CasLCtx orf or ow (erase_expr e1) (erase_expr e2)
  | CasMCtx orf or ow v0 e2 => CasMCtx orf or ow (erase_val v0) (erase_expr e2)
  | CasRCtx orf or ow v0 v1 => CasRCtx orf or ow (erase_val v0) (erase_val v1)
  | AllocCtx a => AllocCtx a
  | FreeLCtx e2 => FreeLCtx (erase_expr e2)
  | FreeRCtx v1 => FreeRCtx (erase_val v1)
  | CaseCtx el => CaseCtx (map erase_expr el)
  | RmwLCtx w op or ow e2 => RmwLCtx w op or ow (erase_expr e2)
  | RmwRCtx w op or ow v1 => RmwRCtx w op or ow (erase_val v1)
  end.

Lemma erase_fill_item Ki e :
  erase_expr (fill_item Ki e) = fill_item (erase_ectx_item Ki) (erase_expr e).
Proof.
  destruct Ki; simpl; rewrite ?erase_of_val; try done.
  by rewrite map_app erase_of_vals.
Qed.

Lemma erase_thread_fill (K : list ectx_item) (e : nopro_lang.expr) :
  erase_thread (ectxi_language.fill (Λ := nopro_ectxi_lang) K e) =
  ectxi_language.fill (Λ := nopro_ectxi_lang) (erase_ectx_item <$> K) (erase_thread e).
Proof.
  revert e. induction K as [|Ki K IH]; intros e; [done|].
  change (ectxi_language.fill (Λ := nopro_ectxi_lang) (Ki :: K) e)
    with (ectxi_language.fill (Λ := nopro_ectxi_lang) K (nopro_lang.fill_item Ki e)).
  rewrite IH. simpl. f_equal. rewrite /erase_thread /nopro_lang.fill_item /=.
  by rewrite erase_fill_item.
Qed.

(** ** Literals *)

(** A word is a byte where its erasure is: a name is a byte as poison is. *)
Lemma is_byte_val_erase v : is_byte_val (erase_val v) ↔ is_byte_val v.
Proof. by destruct v as [[]|]. Qed.

Lemma erase_lit_inv l l' : erase_lit l = l' → l' ≠ LitPoison → l = l'.
Proof. destruct l; naive_solver. Qed.

Lemma erase_val_lit v l' : erase_val v = LitV l' → ∃ l, v = LitV l ∧ erase_lit l = l'.
Proof. destruct v; naive_solver. Qed.

Lemma lit_comparable_erase l1 l2 :
  lit_comparable l1 l2 → erase_lit l1 = l1 ∧ erase_lit l2 = l2.
Proof. by destruct 1. Qed.

Lemma lit_comparable_unerase l1 l2 :
  lit_comparable (erase_lit l1) (erase_lit l2) → lit_comparable l1 l2.
Proof. by destruct l1, l2; inversion 1; constructor. Qed.

Lemma lit_eq_erase M l1 l2 : lit_eq M l1 l2 → erase_lit l1 = l1 ∧ erase_lit l2 = l2.
Proof. by destruct 1. Qed.

Lemma lit_eq_unerase M l1 l2 : lit_eq M (erase_lit l1) (erase_lit l2) → lit_eq M l1 l2.
Proof. by destruct l1, l2; inversion 1; subst; econstructor. Qed.

Lemma lit_neq_erase l1 l2 : lit_neq l1 l2 → erase_lit l1 = l1 ∧ erase_lit l2 = l2.
Proof. by destruct 1. Qed.

Lemma lit_neq_unerase l1 l2 : lit_neq (erase_lit l1) (erase_lit l2) → lit_neq l1 l2.
Proof. by destruct l1, l2; inversion 1; constructor. Qed.

Lemma un_op_eval_result op l l' : un_op_eval op l l' → erase_lit l' = l'.
Proof. by destruct 1. Qed.

Lemma un_op_eval_erase op l l' :
  un_op_eval op l l' → un_op_eval op (erase_lit l) (erase_lit l').
Proof.
  destruct 1 as [z|z|l|b n Hb|l| |b n Hb|n Hn|p n Hn]; simpl;
    first [by constructor|by apply UnOpFreezePoison|destruct b; try done; by constructor].
Qed.

Lemma un_op_eval_unerase op l l'' :
  un_op_eval op (erase_lit l) l'' → ∃ l', un_op_eval op l l' ∧ erase_lit l' = l''.
Proof.
  destruct l as [| | | | |p]; simpl; intros H;
    try (exists l''; split; [done|by eapply un_op_eval_result]).
  inversion H; subst; simplify_eq/=. eexists. split; [by apply UnOpFreezeProph|done].
Qed.

Lemma bin_op_eval_lits M op l1 l2 l' :
  bin_op_eval M op l1 l2 l' →
  l1 ≠ LitPoison ∧ l2 ≠ LitPoison ∧
  erase_lit l1 = l1 ∧ erase_lit l2 = l2 ∧ erase_lit l' = l'.
Proof.
  destruct 1;
    try match goal with H : lit_eq _ _ _ |- _ => destruct H end;
    try match goal with H : lit_neq _ _ |- _ => destruct H end;
    try match goal with H : byte_num ?b = _ |- _ => destruct b; simpl in H end;
    naive_solver.
Qed.

Lemma bin_op_eval_erase M op l1 l2 l' :
  bin_op_eval M op l1 l2 l' →
  bin_op_eval (map_mem erase_val M) op (erase_lit l1) (erase_lit l2) (erase_lit l').
Proof.
  intros H. destruct (bin_op_eval_lits _ _ _ _ _ H) as (_ & _ & -> & -> & ->).
  by apply bin_op_eval_map.
Qed.

Lemma bin_op_eval_unerase M op l1 l2 l'' :
  bin_op_eval (map_mem erase_val M) op (erase_lit l1) (erase_lit l2) l'' →
  bin_op_eval M op l1 l2 l'' ∧ erase_lit l'' = l''.
Proof.
  intros H. destruct (bin_op_eval_lits _ _ _ _ _ H) as (N1 & N2 & _ & _ & E).
  rewrite -(erase_lit_inv l1 _ eq_refl N1) -(erase_lit_inv l2 _ eq_refl N2) in H.
  split; [|done]. by apply bin_op_eval_map in H.
Qed.

(** ** What a step reads of a cell *)

Lemma comparable_mval_erase lit1 (mv : value.val (VAL:=val)) :
  (∃ v, memval_val_rel mv (LitV v) ∧ lit_comparable lit1 v) ↔
  (∃ v, memval_val_rel (map_mval erase_val mv) (LitV v) ∧
        lit_comparable (erase_lit lit1) v).
Proof.
  split.
  - intros (v & Hrel & Hc). destruct (lit_comparable_erase _ _ Hc) as [E1 E2].
    exists v. rewrite E1. split; [|done].
    inversion Hrel; subst; simpl; [|by inversion Hc].
    rewrite E2. constructor.
  - intros (v & Hrel & Hc). destruct mv as [| |w]; simpl in Hrel.
    + inversion Hrel; subst. by inversion Hc.
    + inversion Hrel.
    + inversion Hrel as [? Hw|]; subst.
      destruct (erase_val_lit w v) as (x & -> & <-); [done|].
      exists x. split; [constructor|]. by apply lit_comparable_unerase.
Qed.

Lemma ints_mval_erase w (mv : value.val (VAL:=val)) :
  (∃ z : Z, memval_val_rel mv (LitV $ LitInt z) ∧ rmw_reads w z) ↔
  (∃ z : Z, memval_val_rel (map_mval erase_val mv) (LitV $ LitInt z) ∧ rmw_reads w z).
Proof.
  split.
  - intros (z & Hrel & Hz). exists z. split; [|done].
    inversion Hrel; subst; simpl. constructor.
  - intros (z & Hrel & Hz). destruct mv as [| |v]; simpl in Hrel.
    + inversion Hrel.
    + inversion Hrel.
    + inversion Hrel as [? Hw|]; subst.
      destruct (erase_val_lit v (LitInt z)) as (x & -> & Hx); [done|].
      apply erase_lit_inv in Hx as ->; [|done].
      exists z. split; [constructor|done].
Qed.

Lemma readable_comparable_erase (M : memory) (l : loc) (bound : option time) lit1 :
  (∀ t m, M !! (l, t) = Some m → bound ⊑ Some t →
     ∃ v, memval_val_rel m.(mval) (LitV v) ∧ lit_comparable lit1 v) ↔
  (∀ t m, map_mem erase_val M !! (l, t) = Some m → bound ⊑ Some t →
     ∃ v, memval_val_rel m.(mval) (LitV v) ∧ lit_comparable (erase_lit lit1) v).
Proof.
  split.
  - intros H t m' (m & Hm & <-)%map_mem_lookup_Some Ht.
    apply (comparable_mval_erase lit1 (mval m)). by eapply H.
  - intros H t m Hm Ht. apply (comparable_mval_erase lit1 (mval m)).
    apply (H t (map_bmsg erase_val m)); [|done]. by rewrite map_mem_lookup Hm.
Qed.

Lemma readable_ints_erase (M : memory) (l : loc) (bound : option time) w :
  (∀ t m, M !! (l, t) = Some m → bound ⊑ Some t →
     ∃ z : Z, memval_val_rel m.(mval) (LitV $ LitInt z) ∧ rmw_reads w z) ↔
  (∀ t m, map_mem erase_val M !! (l, t) = Some m → bound ⊑ Some t →
     ∃ z : Z, memval_val_rel m.(mval) (LitV $ LitInt z) ∧ rmw_reads w z).
Proof.
  split.
  - intros H t m' (m & Hm & <-)%map_mem_lookup_Some Ht.
    apply (ints_mval_erase w (mval m)). by eapply H.
  - intros H t m Hm Ht. apply (ints_mval_erase w (mval m)).
    apply (H t (map_bmsg erase_val m)); [|done]. by rewrite map_mem_lookup Hm.
Qed.

(** ** A step of an expression *)

(** A step of an expression, erased, is a step of its erasure. *)
Lemma base_step_erase M 𝓥 e evo e2 efs :
  base.base_step M 𝓥 e evo e2 efs →
  base.base_step (map_mem erase_val M) 𝓥 (erase_expr e)
    (map_event erase_val <$> evo) (erase_expr e2) (erase_expr <$> efs).
Proof.
  destruct 1 as [f xl e e' el Hel Hc Hs|op l l' Hop|op l1 l2 l' Hop|z|i el e Hi Hl|e
    |a n l Ha Hn Hfits|a n Ha Hn|n l Hn|l v vr o Hrel|l e v o Hv Hb
    |l e1 lit1 e2 v2 lito orf or ow Horf Hor How Hv1 Hv2 Hneq Hread
    |l e1 lit1 e2 v2 lito orf or ow Horf Hor How Hv1 Hv2 Hb Heq Hread
    |l w op e2 z2 zo zn or ow Hor How Hv2 Hzn Hb Hread| | |]; simpl.
  - apply BetaS.
    + rewrite list_map_fmap. apply Forall_fmap. eapply Forall_impl; [exact Hel|].
      intros ei [v Hv]. eexists. by apply erase_to_val.
    + by apply erase_expr_closed.
    + change (Rec f xl (erase_expr e) :: map erase_expr el)
        with (map erase_expr (Rec f xl e :: el)).
      by rewrite -erase_subst_l Hs.
  - constructor. by apply un_op_eval_erase.
  - constructor. by apply bin_op_eval_erase.
  - constructor.
  - econstructor; [done|]. by rewrite list_map_fmap list_lookup_fmap Hl.
  - constructor.
  - constructor; [done..|]. by apply alloc_fits_map.
  - by constructor.
  - by constructor.
  - rewrite erase_of_val. constructor. destruct Hrel; constructor.
  - constructor; [by apply erase_to_val|by apply is_byte_val_erase].
  - destruct (lit_neq_erase _ _ Hneq) as [E1 E2].
    eapply (CasFailS _ _ l _ (erase_lit lit1)); [done..| |by apply erase_to_val| | ].
    + by rewrite (erase_to_val _ _ Hv1).
    + by rewrite E1 E2.
    + exact (proj1 (readable_comparable_erase _ _ _ _) Hread).
  - destruct (lit_eq_erase _ _ _ Heq) as [E1 E2].
    eapply (CasSucS _ _ l _ (erase_lit lit1)); [done..| |by apply erase_to_val
      |by apply is_byte_val_erase| | ].
    + by rewrite (erase_to_val _ _ Hv1).
    + rewrite E1 E2. by apply lit_eq_map.
    + exact (proj1 (readable_comparable_erase _ _ _ _) Hread).
  - eapply RmwS; [done|done| |done|done|].
    + by rewrite (erase_to_val _ _ Hv2).
    + exact (proj1 (readable_ints_erase _ _ _ _) Hread).
  - constructor.
  - constructor.
  - constructor.
Qed.

(** Back: a step of the erasure of an expression that has a step is the
    erasure of a step of the expression. The step of the expression fixes
    the form of the redex, and the erasure has the same form. Where the
    step reads, the expression reads the word whose erasure the step of the
    erasure read; where it writes, it writes its own word. This lemma is
    for a step that touches no memory. *)
Lemma base_step_unerase_pure M 𝓥 e evo0 e20 efs0 e2' efs' :
  base.base_step M 𝓥 e evo0 e20 efs0 →
  base.base_step (map_mem erase_val M) 𝓥 (erase_expr e) None e2' efs' →
  ∃ e2 efs, base.base_step M 𝓥 e None e2 efs ∧
    erase_expr e2 = e2' ∧ erase_expr <$> efs = efs'.
Proof.
  intros W S. inversion W; subst; simpl in S; inversion S; subst.
  - exists e20, []. split; [done|]. split; [|done].
    match goal with
    | H1 : subst_l _ _ ?b = Some e20, H2 : subst_l _ _ (erase_expr ?b) = Some e2' |- _ =>
        rename H1 into Hs; rename H2 into Hs'; rename b into body
    end.
    change (subst_l (f :: xl) (map erase_expr (Rec f xl body :: el)) (erase_expr body)
            = Some e2') in Hs'.
    rewrite -erase_subst_l Hs in Hs'. by simplify_eq/=.
  - match goal with H : un_op_eval _ (erase_lit _) _ |- _ =>
      apply un_op_eval_unerase in H as (lr & Hop' & <-) end.
    exists (Lit lr), []. split; [by constructor|done].
  - match goal with H : bin_op_eval _ _ (erase_lit _) (erase_lit _) _ |- _ =>
      apply bin_op_eval_unerase in H as [Hop' <-] end.
    eexists (Lit _), []. split; [by constructor|done].
  - eexists (Lit _), []. split; [by constructor|done].
  - match goal with
    | H1 : ?el !! ?i = Some ?e, H2 : map erase_expr ?el !! ?i = Some e2' |- _ =>
        rewrite list_map_fmap list_lookup_fmap H1 in H2
    end.
    simplify_eq/=. eexists _, []. split; [by econstructor|done].
  - eexists _, [_]. split; [by constructor|done].
  - eexists (Lit _), []. split; [by constructor|done].
  - eexists (Lit _), []. split; [by constructor|done].
Qed.

(** The same for a step that touches the memory. *)
Lemma base_step_unerase_mem M 𝓥 𝓢 e evo0 e20 efs0 evt' e2' efs' ot 𝑚s' 𝓥' M'' 𝓢' :
  base.base_step M 𝓥 e evo0 e20 efs0 →
  base.base_step (map_mem erase_val M) 𝓥 (erase_expr e) (Some evt') e2' efs' →
  lbl_machine_step 𝓥 (map_mem erase_val M) 𝓢 evt' ot 𝑚s' 𝓥' M'' 𝓢' →
  ∃ evt e2 efs 𝑚s M',
    map_event erase_val evt = evt' ∧
    base.base_step M 𝓥 e (Some evt) e2 efs ∧
    erase_expr e2 = e2' ∧ erase_expr <$> efs = efs' ∧
    map_msg erase_val <$> 𝑚s = 𝑚s' ∧ map_mem erase_val M' = M'' ∧
    lbl_machine_step 𝓥 M 𝓢 evt ot 𝑚s 𝓥' M' 𝓢'.
Proof.
  intros W S P.
  (* The step of memory, with the word [w] written. *)
  have UNMAP : ∀ w, (∀ v', written evt' = Some v' → v' = erase_val w) →
    ∃ evt 𝑚s M', map_event erase_val evt = evt' ∧
      (∀ v, written evt = Some v → v = w) ∧
      map_msg erase_val <$> 𝑚s = 𝑚s' ∧ map_mem erase_val M' = M'' ∧
      lbl_machine_step 𝓥 M 𝓢 evt ot 𝑚s 𝓥' M' 𝓢'.
  { intros w Hw. by eapply machine_step_unmap. }
  inversion W; subst; simpl in S; inversion S; subst.
  - (* An allocation. *)
    destruct (UNMAP (LitV LitPoison)) as (evt & 𝑚s & M' & Hevt & _ & H𝑚s & HM & P');
      [by intros ? [=]|].
    destruct evt; simplify_eq/=.
    eexists _, _, [], 𝑚s, M'. split_and!; [..|exact P'];
      [done|constructor; [done..|]; by eapply alloc_fits_map|done..].
  - (* The same, of one that gave no block. *)
    destruct (UNMAP (LitV LitPoison)) as (evt & 𝑚s & M' & Hevt & _ & H𝑚s & HM & P');
      [by intros ? [=]|].
    destruct evt; simplify_eq/=.
    eexists _, _, [], 𝑚s, M'. split_and!; [..|exact P'];
      [done|constructor; [done..|]; by eapply alloc_fits_map|done..].
  - (* A free. *)
    destruct (UNMAP (LitV LitPoison)) as (evt & 𝑚s & M' & Hevt & _ & H𝑚s & HM & P');
      [by intros ? [=]|].
    destruct evt; simplify_eq/=.
    eexists _, _, [], 𝑚s, M'. split_and!; [..|exact P']; [done|by constructor|done..].
  - (* A load. *)
    destruct (UNMAP (LitV LitPoison)) as (evt & 𝑚s & M' & Hevt & _ & H𝑚s & HM & P');
      [by intros ? [=]|].
    destruct evt as [| | |l' mv o'| | | |]; simplify_eq/=.
    match goal with H : memval_val_rel (map_mval _ mv) _ |- _ => rename H into Hrel end.
    destruct mv as [| |vm]; simpl in Hrel; inversion Hrel; subst.
    + eexists _, (of_val (LitV LitPoison)), [], 𝑚s, M'.
      split_and!; [..|exact P']; [done|by constructor; constructor|done..].
    + eexists _, (of_val vm), [], 𝑚s, M'.
      split_and!; [..|exact P'];
        [done|by constructor; constructor|by rewrite erase_of_val|done..].
  - (* A store. *)
    repeat match goal with
    | H1 : to_val ?e = Some ?v, H2 : to_val (erase_expr ?e) = Some ?v' |- _ =>
        rewrite (erase_to_val _ _ H1) in H2; simplify_eq/=
    end.
    match goal with
    | H : to_val _ = Some ?v |- _ =>
        destruct (UNMAP v) as (evt & 𝑚s & M' & Hevt & Hw & H𝑚s & HM & P');
          [by intros ? [= <-]|]
    end.
    destruct evt as [| | | |l' v' o'| | |]; simplify_eq/=.
    rewrite (Hw v' eq_refl) in P' |- *.
    eexists _, _, [], 𝑚s, M'. split_and!; [..|exact P']; [done|by constructor|done..].
  - (* A compare and swap, which fails, of one that fails. *)
    repeat match goal with
    | H1 : to_val ?e = Some ?v, H2 : to_val (erase_expr ?e) = Some ?v' |- _ =>
        rewrite (erase_to_val _ _ H1) in H2; simplify_eq/=
    end.
    destruct (UNMAP (LitV LitPoison)) as (evt & 𝑚s & M' & Hevt & _ & H𝑚s & HM & P');
      [by intros ? [=]|].
    destruct evt as [| | |l' mv o'| | | |]; simplify_eq/=.
    match goal with H : map_mval _ mv = _ |- _ =>
      apply map_mval_VVal in H as (vr & -> & Hvr) end.
    apply erase_val_lit in Hvr as (lr & -> & <-).
    eexists _, (Lit lr), [], 𝑚s, M'. split_and!; [..|exact P']; [done| |done..].
    eapply CasFailS; [done..| |].
    + by apply lit_neq_unerase.
    + match goal with H : ∀ t m, _ → _ → ∃ v, _ |- _ =>
        exact (proj2 (readable_comparable_erase _ _ _ _) H) end.
  - (* A compare and swap, which succeeds, of one that fails. *)
    repeat match goal with
    | H1 : to_val ?e = Some ?v, H2 : to_val (erase_expr ?e) = Some ?v' |- _ =>
        rewrite (erase_to_val _ _ H1) in H2; simplify_eq/=
    end.
    match goal with
    | H : to_val _ = Some ?v2 |- _ =>
        destruct (UNMAP v2) as (evt & 𝑚s & M' & Hevt & Hw & H𝑚s & HM & P');
          [by intros ? [= <-]|]
    end.
    destruct evt as [| | | | |l' vr vw or' ow'| |]; simplify_eq/=.
    match goal with H : erase_val vr = _ |- _ =>
      apply erase_val_lit in H as (lr & -> & <-) end.
    rewrite (Hw vw eq_refl) in P' |- *.
    eexists _, (Lit lr), [], 𝑚s, M'. split_and!; [..|exact P']; [done| |done..].
    eapply CasSucS; first
      [ done | by apply is_byte_val_erase
      | apply lit_eq_unerase; by eapply lit_eq_map
      | match goal with H : ∀ t m, _ → _ → ∃ v, _ |- _ =>
          exact (proj2 (readable_comparable_erase _ _ _ _) H) end ].
  - (* The two, of one that succeeds. *)
    repeat match goal with
    | H1 : to_val ?e = Some ?v, H2 : to_val (erase_expr ?e) = Some ?v' |- _ =>
        rewrite (erase_to_val _ _ H1) in H2; simplify_eq/=
    end.
    destruct (UNMAP (LitV LitPoison)) as (evt & 𝑚s & M' & Hevt & _ & H𝑚s & HM & P');
      [by intros ? [=]|].
    destruct evt as [| | |l' mv o'| | | |]; simplify_eq/=.
    match goal with H : map_mval _ mv = _ |- _ =>
      apply map_mval_VVal in H as (vr & -> & Hvr) end.
    apply erase_val_lit in Hvr as (lr & -> & <-).
    eexists _, (Lit lr), [], 𝑚s, M'. split_and!; [..|exact P']; [done| |done..].
    eapply CasFailS; [done..| |].
    + by apply lit_neq_unerase.
    + match goal with H : ∀ t m, _ → _ → ∃ v, _ |- _ =>
        exact (proj2 (readable_comparable_erase _ _ _ _) H) end.
  - repeat match goal with
    | H1 : to_val ?e = Some ?v, H2 : to_val (erase_expr ?e) = Some ?v' |- _ =>
        rewrite (erase_to_val _ _ H1) in H2; simplify_eq/=
    end.
    match goal with
    | H : to_val _ = Some ?v2 |- _ =>
        destruct (UNMAP v2) as (evt & 𝑚s & M' & Hevt & Hw & H𝑚s & HM & P');
          [by intros ? [= <-]|]
    end.
    destruct evt as [| | | | |l' vr vw or' ow'| |]; simplify_eq/=.
    match goal with H : erase_val vr = _ |- _ =>
      apply erase_val_lit in H as (lr & -> & <-) end.
    rewrite (Hw vw eq_refl) in P' |- *.
    eexists _, (Lit lr), [], 𝑚s, M'. split_and!; [..|exact P']; [done| |done..].
    eapply CasSucS; first
      [ done | by apply is_byte_val_erase
      | apply lit_eq_unerase; by eapply lit_eq_map
      | match goal with H : ∀ t m, _ → _ → ∃ v, _ |- _ =>
          exact (proj2 (readable_comparable_erase _ _ _ _) H) end ].
  - (* An update in place. *)
    repeat match goal with
    | H1 : to_val ?e = Some ?v, H2 : to_val (erase_expr ?e) = Some ?v' |- _ =>
        rewrite (erase_to_val _ _ H1) in H2; simplify_eq/=
    end.
    match goal with H : rmw_at_eval _ _ _ _ = Some ?zn |- _ =>
      destruct (UNMAP (LitV (LitInt zn))) as (evt & 𝑚s & M' & Hevt & Hw & H𝑚s & HM & P');
        [by intros ? [= <-]|]
    end.
    destruct evt as [| | | | |l' vr vw or' ow'| |]; simplify_eq/=.
    match goal with H : erase_val vr = _ |- _ =>
      apply erase_val_lit in H as (x & -> & Hx) end.
    apply erase_lit_inv in Hx as ->; [|done].
    rewrite (Hw vw eq_refl) in P' |- *.
    eexists _, (Lit (LitInt _)), [], 𝑚s, M'. split_and!; [..|exact P']; [done| |done..].
    eapply RmwS; [done..|].
    match goal with H : ∀ t m, _ → _ → ∃ z : Z, _ |- _ =>
      exact (proj2 (readable_ints_erase _ _ _ _) H) end.
  - (* A fence. *)
    destruct (UNMAP (LitV LitPoison)) as (evt & 𝑚s & M' & Hevt & _ & H𝑚s & HM & P');
      [by intros ? [=]|].
    destruct evt; simplify_eq/=.
    eexists _, _, [], 𝑚s, M'. split_and!; [..|exact P']; [done|by constructor|done..].
  - destruct (UNMAP (LitV LitPoison)) as (evt & 𝑚s & M' & Hevt & _ & H𝑚s & HM & P');
      [by intros ? [=]|].
    destruct evt; simplify_eq/=.
    eexists _, _, [], 𝑚s, M'. split_and!; [..|exact P']; [done|by constructor|done..].
  - destruct (UNMAP (LitV LitPoison)) as (evt & 𝑚s & M' & Hevt & _ & H𝑚s & HM & P');
      [by intros ? [=]|].
    destruct evt; simplify_eq/=.
    eexists _, _, [], 𝑚s, M'. split_and!; [..|exact P']; [done|by constructor|done..].
Qed.

(** Of two steps of one expression, where one gives a value, the other
    gives a value too: a call and a branch have one step each, and every
    other step gives a value. *)
Lemma base_step_val M 𝓥 e evo v efs M2 𝓥2 evo2 e2 efs2 :
  base.base_step M 𝓥 e evo (of_val v) efs →
  base.base_step M2 𝓥2 e evo2 e2 efs2 →
  is_Some (to_val e2).
Proof.
  intros S1 S2. inversion S2; subst; try by rewrite /= ?to_of_val; eauto.
  - inversion S1; subst.
    match goal with
    | H1 : subst_l ?a ?b ?c = Some e2, H2 : subst_l ?a ?b ?c = Some (of_val v) |- _ =>
        rewrite H1 in H2; simplify_eq
    end.
    by rewrite to_of_val.
  - inversion S1; subst. simplify_eq. by rewrite to_of_val.
Qed.

(** * A step of a thread *)

Lemma expr_exprs_mk 𝓥 (es : list expr) :
  nopro_lang.expr_expr <$> ((λ e, mkExpr e 𝓥) <$> es) = es.
Proof. induction es as [|e es IH]; [done|]. simpl. f_equal. exact IH. Qed.

Lemma threads_mk 𝓥 (ts : list nopro_lang.expr) :
  Forall (eq 𝓥) (nopro_lang.expr_view <$> ts) →
  ts = (λ e, mkExpr e 𝓥) <$> (nopro_lang.expr_expr <$> ts).
Proof.
  induction ts as [|[e 𝓥e] ts IH]; [done|]. intros [H1 H2]%Forall_cons.
  simpl in H1. subst. simpl. f_equal. by apply IH.
Qed.

(** * An access of several cells

    Its bytes are numbers or the pieces of an address, never a name: it
    has no step on poison, and so none on a name, which the erasure makes
    poison. What it writes is bytes of that kind, its own erasure. *)

Lemma bytes_number_shape bs z :
  bytes_number bs = Some z → Forall (λ b, ∃ n, b = LitInt n) bs.
Proof.
  revert z. induction bs as [|b bs IH]; intros z; [constructor|].
  destruct b; simpl; try (intros ?; discriminate).
  case_decide; [|intros ?; discriminate].
  destruct (bytes_number bs) eqn:E; [|intros ?; discriminate].
  intros _. constructor; [by eexists|]. by eapply IH.
Qed.

(** The bytes a load joins into a word, and the word, are their own
    erasure, and none is poison. *)
Lemma bytes_word_shape bs w :
  bytes_word bs = Some w →
  Forall (λ b, b ≠ LitPoison ∧ erase_lit b = b) bs ∧ erase_lit w = w.
Proof.
  rewrite /bytes_word. destruct (bytes_number bs) as [z|] eqn:E.
  - intros [= <-]. split; [|done].
    eapply Forall_impl; [by eapply bytes_number_shape|]. by intros b [n ->].
  - destruct bs as [|[] bs]; try (intros ?; discriminate).
    case_decide as H; [|intros ?; discriminate]. intros [= <-]. split; [|done].
    rewrite H. repeat constructor; discriminate.
Qed.

Lemma bytes_erase_id bs :
  Forall (λ b, b ≠ LitPoison ∧ erase_lit b = b) (erase_lit <$> bs) →
  erase_lit <$> bs = bs.
Proof.
  induction bs as [|b bs IH]; [done|]. intros [[Hb _] Hbs]%Forall_cons.
  rewrite fmap_cons IH //. f_equal. symmetry. by eapply erase_lit_inv.
Qed.

Lemma lits_erase_id bs : Forall (λ b, erase_lit b = b) bs → erase_lit <$> bs = bs.
Proof. induction 1; simpl; by f_equal. Qed.

Lemma word_bytes_shape k w ds :
  word_bytes k w = Some ds → Forall (λ d, erase_lit d = d) ds ∧ erase_lit w = w.
Proof.
  destruct w; simpl; try (intros ?; discriminate).
  - case_decide; [|intros ?; discriminate]. intros [= <-]. subst. repeat constructor.
  - intros [= <-]. split; [|done]. apply Forall_fmap, Forall_true. done.
Qed.

Lemma word_bytes_length k w ds : word_bytes k w = Some ds → length ds = k.
Proof.
  destruct w; simpl; try case_decide; intros; simplify_eq; subst;
    [done|by rewrite length_fmap length_seq].
Qed.

(** The erasure of no step of an expression is an access of several cells:
    such an access has no step but its own, and a [Resolve] has none. *)
Lemma erase_wide_no_step M 𝓥 e k w e0 e1 e2 evo e' efs :
  erase_expr e = Wide k w e0 e1 e2 → base.base_step M 𝓥 e evo e' efs → False.
Proof. destruct e; simpl; intros Ee S; try discriminate; inversion S. Qed.

Lemma read_events_erase l o bs :
  map_event erase_val <$> read_events l o bs = read_events l o (erase_lit <$> bs).
Proof. revert l. induction bs as [|b bs IH]; intros l; [done|].
  cbn [read_events write_events]. by rewrite fmap_cons IH.
Qed.

Lemma write_events_erase l o ds :
  map_event erase_val <$> write_events l o ds = write_events l o (erase_lit <$> ds).
Proof. revert l. induction ds as [|d ds IH]; intros l; [done|].
  cbn [read_events write_events]. by rewrite fmap_cons IH.
Qed.

Lemma update_events_erase l or ow bs ds :
  map_event erase_val <$> update_events l or ow bs ds =
  update_events l or ow (erase_lit <$> bs) (erase_lit <$> ds).
Proof.
  revert l ds. induction bs as [|b bs IH]; intros l [|d ds]; [done..|].
  cbn [update_events fmap list_fmap]. by rewrite -IH.
Qed.

Lemma read_events_unerase evts l o bs' :
  map_event erase_val <$> evts = read_events l o bs' →
  ∃ bs, evts = read_events l o bs ∧ erase_lit <$> bs = bs'.
Proof.
  revert evts l. induction bs' as [|b' bs' IH]; intros evts l.
  { intros ->%fmap_nil_inv. by exists []. }
  destruct evts as [|evt evts]; [done|]. intros H. rewrite fmap_cons in H.
  cbn [read_events] in H. injection H as He Hs.
  destruct evt as [| | |l1 mv o1| | | |]; simplify_eq/=.
  destruct mv as [| |v]; simplify_eq/=.
  match goal with He : erase_val _ = _ |- _ =>
    apply erase_val_lit in He as (b & -> & <-) end.
  destruct (IH _ _ Hs) as (bs & -> & <-). by exists (b :: bs).
Qed.

Lemma write_events_unerase evts l o ds :
  map_event erase_val <$> evts = write_events l o ds →
  Forall2 (λ e e', written e = written e') evts (write_events l o ds) →
  evts = write_events l o ds.
Proof.
  revert evts l. induction ds as [|d ds IH]; intros evts l.
  { by intros ->%fmap_nil_inv. }
  destruct evts as [|evt evts]; [done|]. intros H. rewrite fmap_cons in H.
  cbn [write_events] in H |- *. injection H as He Hs. intros [Hw Hws]%Forall2_cons.
  destruct evt as [| | | |l1 v o1| | |]; simplify_eq/=. f_equal. by apply IH.
Qed.

Lemma update_events_unerase evts l or ow bs' ds :
  length bs' = length ds →
  map_event erase_val <$> evts = update_events l or ow bs' ds →
  Forall2 (λ e e', written e = written e') evts (update_events l or ow bs' ds) →
  ∃ bs, evts = update_events l or ow bs ds ∧ erase_lit <$> bs = bs'.
Proof.
  revert evts l ds. induction bs' as [|b' bs' IH]; intros evts l [|d ds] Hl;
    simplify_eq/=.
  { intros ->%fmap_nil_inv. by exists []. }
  destruct evts as [|evt evts]; [done|]. intros H. rewrite fmap_cons in H.
  cbn [update_events] in H |- *. injection H as He Hs. intros [Hw Hws]%Forall2_cons.
  destruct evt as [| | | | |l1 vr vw or1 ow1| |]; simplify_eq/=.
  match goal with He : erase_val _ = _ |- _ =>
    apply erase_val_lit in He as (b & -> & <-) end.
  destruct (IH _ _ _ Hl Hs Hws) as (bs & -> & <-). by exists (b :: bs).
Qed.

Lemma written_reads l o bs :
  Forall (λ e', ∀ v', written e' = Some v' → erase_val v' = v') (read_events l o bs).
Proof. revert l. induction bs; intros l; constructor; [done|apply IHbs]. Qed.

Lemma written_writes l o ds :
  Forall (λ d, erase_lit d = d) ds →
  Forall (λ e', ∀ v', written e' = Some v' → erase_val v' = v') (write_events l o ds).
Proof.
  revert l. induction ds as [|d ds IH]; intros l; [constructor|].
  intros [Hd Hds]%Forall_cons. constructor; [|by apply IH].
  intros v' [= <-]. by rewrite /= Hd.
Qed.

Lemma written_updates l or ow bs ds :
  Forall (λ d, erase_lit d = d) ds →
  Forall (λ e', ∀ v', written e' = Some v' → erase_val v' = v')
    (update_events l or ow bs ds).
Proof.
  revert l ds. induction bs as [|b bs IH]; intros l [|d ds]; [intros; constructor..|].
  intros [Hd Hds]%Forall_cons. constructor; [|by apply IH].
  intros v' [= <-]. by rewrite /= Hd.
Qed.

Lemma written_eq_refl evts : Forall2 (λ e e', written e = written e') evts evts.
Proof. induction evts; by constructor. Qed.

(** An access of several cells, erased, is a step of the erasure. *)
Lemma wide_step_erase σ 𝓥 k w l0 l1 l2 v σ' 𝓥' :
  wide_step σ 𝓥 k w l0 l1 l2 v σ' 𝓥' →
  wide_step (erase_global σ) 𝓥 k w (erase_lit l0) (erase_lit l1) (erase_lit l2)
    (erase_lit v) (erase_global σ') 𝓥'.
Proof.
  destruct 1 as [k o l bs w tms r ts σ' 𝓥' Hk Ho Hl Hag Hs Hts Hw
    |k o l w bs tms r ts σ' 𝓥' Hk Ho Hb Hag Hs Hts
    |k orf or ow l e d bs ds w tms r ts σ' 𝓥' Hk Hf Hr Hw' Hl Hd Hdrf Hag Hs Hts Hw Hne
    |k orf or ow l e d bs ds w tms r ts σ' 𝓥' Hk Hf Hr Hw' Hl Hd Hag Hs Hts Hw Heq
    |k op or ow l z2 bs ds zo zn tms r ts σ' 𝓥' Hk Hr Hw' Hl Hz Hop Hd Hag Hs Hts];
    simpl.
  - destruct (bytes_word_shape _ _ Hw) as [Hbs Ew].
    eapply (WideLoadS _ _ _ _ _ bs); [done..|by apply (cells_agree_map erase_val)| |done|].
    + apply (mem_steps_map erase_val) in Hs. rewrite read_events_erase in Hs.
      rewrite lits_erase_id in Hs; [done|].
      eapply Forall_impl; [exact Hbs|]. by intros b [_ ?].
    + by rewrite Ew.
  - destruct (word_bytes_shape _ _ _ Hb) as [Hds Ew]. rewrite Ew.
    eapply WideStoreS; [done|done|exact Hb|by apply (cells_agree_map erase_val)| |done].
    apply (mem_steps_map erase_val) in Hs. rewrite write_events_erase in Hs.
    by rewrite lits_erase_id in Hs.
  - destruct (bytes_word_shape _ _ Hw) as [Hbs Ew].
    destruct (word_bytes_shape _ _ _ Hd) as [Hds Ed].
    destruct (lit_neq_erase _ _ Hne) as [Ee _]. rewrite Ee Ed Ew.
    eapply (WideCasFailS _ _ _ _ _ _ _ _ _ bs ds); [done..| | | |done|done|done].
    + intros i Hi. by apply (drf_pre_write_map erase_val), Hdrf.
    + by apply (cells_agree_map erase_val).
    + apply (mem_steps_map erase_val) in Hs. rewrite read_events_erase in Hs.
      rewrite lits_erase_id in Hs; [done|].
      eapply Forall_impl; [exact Hbs|]. by intros b [_ ?].
  - destruct (bytes_word_shape _ _ Hw) as [Hbs Ew].
    destruct (word_bytes_shape _ _ _ Hd) as [Hds Ed].
    destruct (lit_eq_erase _ _ _ Heq) as [Ee _]. rewrite Ee Ed Ew.
    eapply (WideCasSucS _ _ _ _ _ _ _ _ _ bs ds); [done..|by apply (cells_agree_map erase_val)| |done|done|].
    + apply (mem_steps_map erase_val) in Hs. rewrite update_events_erase in Hs.
      rewrite (lits_erase_id ds) // lits_erase_id in Hs; [done|].
      eapply Forall_impl; [exact Hbs|]. by intros b [_ ?].
    + by apply (lit_eq_map erase_val).
  - destruct (word_bytes_shape _ _ _ Hd) as [Hds _].
    have Hbs := bytes_number_shape _ _ Hz.
    eapply (WideRmwS _ _ _ _ _ _ _ _ bs ds); [done..|by apply (cells_agree_map erase_val)| |done].
    apply (mem_steps_map erase_val) in Hs. rewrite update_events_erase in Hs.
    rewrite (lits_erase_id ds) // lits_erase_id in Hs; [done|].
    eapply Forall_impl; [exact Hbs|]. by intros b [n ->].
Qed.

(** Back: an access of several cells of the erasure, where the original
    has one, is the erasure of an access of the original. The original fixes
    the operands, which are their own erasure. *)
Lemma wide_step_unerase σ 𝓥 k w l0 l1 l2 v0 σ0 𝓥0 v' σ2' 𝓥2 :
  wide_step σ 𝓥 k w l0 l1 l2 v0 σ0 𝓥0 →
  wide_step (erase_global σ) 𝓥 k w (erase_lit l0) (erase_lit l1) (erase_lit l2)
    v' σ2' 𝓥2 →
  ∃ v σ2, wide_step σ 𝓥 k w l0 l1 l2 v σ2 𝓥2 ∧ erase_lit v = v' ∧
    erase_global σ2 = σ2'.
Proof.
  intros W S.
  (* The operands of the original are their own erasure. *)
  have [E0 [E1 E2]] : erase_lit l0 = l0 ∧ erase_lit l1 = l1 ∧ erase_lit l2 = l2.
  { destruct W.
    all: repeat match goal with
      | H : word_bytes _ _ = Some _ |- _ =>
          destruct (word_bytes_shape _ _ _ H) as [_ ?]; clear H
      | H : lit_neq _ _ |- _ => destruct (lit_neq_erase _ _ H) as [? _]; clear H
      | H : lit_eq _ _ _ |- _ => destruct (lit_eq_erase _ _ _ H) as [? _]; clear H
      end.
    all: by split_and!. }
  rewrite E0 E1 E2 in S. clear W.
  destruct S as [k o l bs' w' tms r ts σ' 𝓥' Hk Ho Hl Hag Hs Hts Hw
    |k o l w' ds tms r ts σ' 𝓥' Hk Ho Hb Hag Hs Hts
    |k orf or ow l e d bs' ds w' tms r ts σ' 𝓥' Hk Hf Hr Hw' Hl Hd Hdrf Hag Hs Hts Hw Hne
    |k orf or ow l e d bs' ds w' tms r ts σ' 𝓥' Hk Hf Hr Hw' Hl Hd Hag Hs Hts Hw Heq
    |k op or ow l z2 bs' ds zo zn tms r ts σ' 𝓥' Hk Hr Hw' Hl Hz Hop Hd Hag Hs Hts].
  - destruct (mem_steps_unmap erase_val _ _ _ _ _ _ _ Hs (written_reads _ _ _))
      as (evts & σ2 & Hev & _ & <- & Hs').
    destruct (read_events_unerase _ _ _ _ Hev) as (bs & -> & <-).
    destruct (bytes_word_shape _ _ Hw) as [Hbs Ew].
    have Ebs := bytes_erase_id bs Hbs. rewrite Ebs in Hw Hl.
    exists w', σ2. split_and!; [|done|done].
    eapply WideLoadS; [done|done|exact Hl|by apply (cells_agree_map erase_val)
      |exact Hs'|done|done].
  - destruct (word_bytes_shape _ _ _ Hb) as [Hds _].
    destruct (mem_steps_unmap erase_val _ _ _ _ _ _ _ Hs (written_writes _ _ _ Hds))
      as (evts & σ2 & Hev & Hws & <- & Hs').
    rewrite (write_events_unerase _ _ _ _ Hev Hws) in Hs'.
    exists LitPoison, σ2. split_and!; [|done|done].
    eapply WideStoreS; [done|done|exact Hb|by apply (cells_agree_map erase_val)|exact Hs'|done].
  - destruct (mem_steps_unmap erase_val _ _ _ _ _ _ _ Hs (written_reads _ _ _))
      as (evts & σ2 & Hev & _ & <- & Hs').
    destruct (read_events_unerase _ _ _ _ Hev) as (bs & -> & <-).
    destruct (bytes_word_shape _ _ Hw) as [Hbs Ew].
    have Ebs := bytes_erase_id bs Hbs. rewrite Ebs in Hw Hl.
    exists w', σ2. split_and!; [|done|done].
    eapply WideCasFailS; [done..|exact Hl|exact Hd| | |exact Hs'
      |done|done|done].
    + intros i Hi. by apply (drf_pre_write_map erase_val), Hdrf.
    + by apply (cells_agree_map erase_val).
  - destruct (word_bytes_shape _ _ _ Hd) as [Hds _].
    destruct (mem_steps_unmap erase_val _ _ _ _ _ _ _ Hs (written_updates _ _ _ _ _ Hds))
      as (evts & σ2 & Hev & Hws & <- & Hs').
    have Hlen : length bs' = length ds.
    { apply word_bytes_length in Hd. lia. }
    destruct (update_events_unerase _ _ _ _ _ _ Hlen Hev Hws) as (bs & -> & <-).
    destruct (bytes_word_shape _ _ Hw) as [Hbs Ew].
    have Ebs := bytes_erase_id bs Hbs. rewrite Ebs in Hw Hl.
    exists w', σ2. split_and!; [|done|done].
    eapply WideCasSucS; [done..|exact Hl|exact Hd
      |by apply (cells_agree_map erase_val)|exact Hs'|done|done|].
    by apply (lit_eq_map erase_val).
  - destruct (word_bytes_shape _ _ _ Hd) as [Hds _].
    destruct (mem_steps_unmap erase_val _ _ _ _ _ _ _ Hs (written_updates _ _ _ _ _ Hds))
      as (evts & σ2 & Hev & Hws & <- & Hs').
    have Hlen : length bs' = length ds.
    { apply word_bytes_length in Hd. lia. }
    destruct (update_events_unerase _ _ _ _ _ _ Hlen Hev Hws) as (bs & -> & <-).
    have Ebs : erase_lit <$> bs = bs.
    { apply bytes_erase_id. eapply Forall_impl; [by eapply bytes_number_shape|].
      by intros b [n ->]. }
    rewrite Ebs in Hz Hl.
    exists (LitInt zo), σ2. split_and!; [|done|done].
    eapply WideRmwS; [done|done|done|exact Hl|exact Hz|exact Hop|exact Hd
      |by apply (cells_agree_map erase_val)|exact Hs'|done].
Qed.

(** A step of memory of a thread, erased, is a step of its erasure. *)
Lemma nopro_step_erase e1 σ κ e2 σ2 efs :
  nopro_lang.base_step e1 σ κ e2 σ2 efs →
  nopro_lang.base_step (erase_thread e1) (erase_global σ) [] (erase_thread e2)
    (erase_global σ2) (erase_thread <$> efs).
Proof.
  destruct 1 as [σ 𝓥 e e' efs BaseStep ForkViews
    |σ 𝓥 𝓝' 𝓥' M' 𝓢' ot 𝑚s e evt e' efs NoFork ExprStep PStep SCPre DRFPost DRFPre
    |σ 𝓥 k w l0 l1 l2 v σ' 𝓥' WideStep].
  - apply base_step_erase in BaseStep. simpl in BaseStep.
    apply nopro_lang.pure_step.
    + rewrite -list_fmap_compose. rewrite -list_fmap_compose in BaseStep.
      exact BaseStep.
    + rewrite -list_fmap_compose. exact ForkViews.
  - subst efs. simpl. rewrite /erase_global /map_global /=.
    rewrite -(sc_post_map erase_val 𝓢' evt 𝑚s).
    apply (nopro_lang.impure_step _ 𝓥 𝓝' 𝓥' (map_mem erase_val M') 𝓢' ot
             (map_msg erase_val <$> 𝑚s) _ (map_event erase_val evt)); [done|..].
    + by apply base_step_erase in ExprStep.
    + by apply machine_step_map.
    + by apply sc_pre_map.
    + by apply drf_post_map.
    + intros evt2' e2' efs2' ot2 𝑚s2' 𝓥2 M2' 𝓢2 S2 P2.
      destruct (base_step_unerase_mem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ExprStep S2 P2)
        as (evt2 & e2 & efs2 & 𝑚s2 & M2 & <- & S2o & _ & _ & _ & _ & P2o).
      apply drf_pre_map. eapply (DRFPre evt2 e2 ((λ e, mkExpr e 𝓥) <$> efs2));
        [|exact P2o].
      by rewrite expr_exprs_mk.
  - apply nopro_lang.wide_base_step. by apply wide_step_erase.
Qed.

(** A step of memory of the erasure of a thread that has a step of memory
    is the erasure of a step of the thread. *)
Lemma nopro_step_unerase e1 σ κ0 e20 σ20 efs0 κ' e2' σ2' efs' :
  nopro_lang.base_step e1 σ κ0 e20 σ20 efs0 →
  nopro_lang.base_step (erase_thread e1) (erase_global σ) κ' e2' σ2' efs' →
  ∃ e2 σ2 efs, nopro_lang.base_step e1 σ [] e2 σ2 efs ∧
    erase_thread e2 = e2' ∧ erase_global σ2 = σ2' ∧ erase_thread <$> efs = efs'.
Proof.
  intros W S. destruct e1 as [e 𝓥].
  assert ((∃ evo e2 efs, base.base_step σ.(mem) 𝓥 e evo e2 efs) ∨
    (∃ k w l0 l1 l2, e = Wide k w (Lit l0) (Lit l1) (Lit l2) ∧
      ∃ v σ0 𝓥0, wide_step σ 𝓥 k w l0 l1 l2 v σ0 𝓥0))
    as [(evo0 & e20' & efs0' & W')|(k & w & l0 & l1 & l2 & -> & v0 & σ0 & 𝓥0 & WS)].
  { inversion W; subst; [(left; eauto)..|right; eauto 10]. }
  2:{ simpl in S.
    inversion S as [????? BaseStep|????????????? ExprStep
      |σ' 𝓥' k' w' l0' l1' l2' v' σ'' 𝓥'' WS']; subst.
    - inversion BaseStep.
    - inversion ExprStep.
    - destruct (wide_step_unerase _ _ _ _ _ _ _ _ _ _ _ _ _ WS WS')
        as (v & σ2 & WS2 & <- & <-).
      exists (mkExpr (Lit v) 𝓥''), σ2, [].
      split_and!; [by apply nopro_lang.wide_base_step|done|done|done]. }
  inversion S as [σ' 𝓥' e' e'' efs'' BaseStep ForkViews
    |σ' 𝓥' 𝓝' 𝓥'' M'' 𝓢' ot 𝑚s' e' evt' e'' efs'' NoFork ExprStep PStep SCPre
      DRFPost DRFPre
    |σ' 𝓥' k w l0 l1 l2 v σ'' 𝓥'' WS']; subst.
  3:{ exfalso. match goal with
      | H : erase_expr e = _ |- _ => exact (erase_wide_no_step _ _ _ _ _ _ _ _ _ _ _ H W')
      | H : _ = erase_expr e |- _ =>
          exact (erase_wide_no_step _ _ _ _ _ _ _ _ _ _ _ (eq_sym H) W')
      end. }
  - destruct (base_step_unerase_pure _ _ _ _ _ _ _ _ W' BaseStep)
      as (e2 & efs & Sb & <- & Hefs).
    exists (mkExpr e2 𝓥), σ, ((λ e, mkExpr e (nopro_lang.forkView 𝓥)) <$> efs).
    split_and!.
    + apply nopro_lang.pure_step; [by rewrite expr_exprs_mk|].
      rewrite -list_fmap_compose. by apply Forall_fmap, Forall_true.
    + done.
    + done.
    + rewrite (threads_mk _ efs' ForkViews) -Hefs -!list_fmap_compose.
      done.
  - simpl in ExprStep.
    destruct (base_step_unerase_mem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W' ExprStep PStep)
      as (evt & e2 & efs & 𝑚s & M2 & <- & Sb & <- & Hefs & <- & <- & P').
    apply fmap_nil_inv in Hefs as ->.
    exists (mkExpr e2 𝓥''), (mkGB (sc_post 𝓢' evt 𝑚s) 𝓝' M2), [].
    split_and!.
    + apply (nopro_lang.impure_step _ 𝓥 𝓝' 𝓥'' M2 𝓢' ot 𝑚s _ evt); [done|done|done|..].
      * by apply sc_pre_map in SCPre.
      * by apply drf_post_map in DRFPost.
      * intros evt2 e2' efs2 ot2 𝑚s2 𝓥2 M2' 𝓢2 S2 P2.
        apply (drf_pre_map erase_val).
        eapply (DRFPre _ _ (erase_thread <$> efs2)); [|by apply machine_step_map].
        apply base_step_erase in S2. simpl in S2.
        rewrite -list_fmap_compose. rewrite -list_fmap_compose in S2. exact S2.
    + done.
    + rewrite /erase_global /map_global /=. by rewrite sc_post_map.
    + done.
Qed.

(** A step of the machine, erased, is a step of the erasure. *)
Lemma proph_step_erase e1 ρ κ e2 ρ2 efs :
  nopro_lang.proph_step e1 ρ κ e2 ρ2 efs →
  nopro_lang.proph_step (erase_thread e1) (erase_pstate ρ) [] (erase_thread e2)
    (erase_pstate ρ2) (erase_thread <$> efs).
Proof.
  destruct 1 as [e σ κ e' σ' efs ps xs MemStep|𝓥 σ ps xs p Fresh
    |e0 p w v 𝓥 𝓥' σ σ' κ ps xs efs MemStep|𝓥 σ ps xs l InDom
    |𝓥 σ ps xs l Exp Live].
  - apply (nopro_lang.mem_step _ _ []). by apply nopro_step_erase in MemStep.
  - (* [Skip] steps to poison. *)
    apply (nopro_lang.mem_step _ _ []). apply nopro_lang.pure_step; [|done].
    eapply BetaS; [by repeat constructor; eexists|done|done].
  - apply (nopro_lang.mem_step _ _ []). apply nopro_step_erase in MemStep.
    rewrite /erase_thread /= in MemStep |- *. by rewrite erase_of_val in MemStep |- *.
  - rewrite /erase_thread /erase_pstate /=. apply nopro_lang.expose_step.
    by rewrite /erase_global /map_global /= map_mem_elem_of_dom.
  - rewrite /erase_thread /erase_pstate /=. apply nopro_lang.from_exposed_step;
      [done|by rewrite /erase_global /map_global /= live_map].
Qed.

(* The erasure keeps the head of an expression whose steps are steps of
   memory. *)
Lemma erase_mem_expr e 𝓥 𝓥' :
  nopro_lang.MemExpr (mkExpr e 𝓥) → nopro_lang.MemExpr (mkExpr (erase_expr e) 𝓥').
Proof. rewrite /nopro_lang.MemExpr /=. intros H. destruct e; simpl in *; tauto. Qed.

(** A step of the machine of the erasure of a thread that has a step is the
    erasure of a step of the thread. *)
Lemma proph_step_unerase e1 ρ κ0 e20 ρ20 efs0 κ' e2' ρ2' efs' :
  nopro_lang.proph_step e1 ρ κ0 e20 ρ20 efs0 →
  nopro_lang.proph_step (erase_thread e1) (erase_pstate ρ) κ' e2' ρ2' efs' →
  ∃ κ e2 ρ2 efs, nopro_lang.proph_step e1 ρ κ e2 ρ2 efs ∧
    erase_thread e2 = e2' ∧ erase_pstate ρ2 = ρ2' ∧ erase_thread <$> efs = efs'.
Proof.
  (* Where the thread steps by memory, so does its erasure. *)
  have MEM : ∀ e 𝓥 σ xs κ' e2' ρ2' efs',
    nopro_lang.MemExpr (mkExpr (erase_expr e) 𝓥) →
    nopro_lang.proph_step (mkExpr (erase_expr e) 𝓥) (mkPState σ ∅ xs) κ' e2' ρ2' efs' →
    ∃ σ2', ρ2' = mkPState σ2' ∅ xs ∧
      nopro_lang.base_step (mkExpr (erase_expr e) 𝓥) σ [] e2' σ2' efs'.
  { intros e 𝓥 σ xs κ'' e2'' [σ2'' ps2 xs2] efs'' ME S.
    apply nopro_lang.mem_expr_step in S as (_ & Hu & Hx & S); [|done].
    simpl in *. subst. by eexists. }
  intros W S. destruct ρ as [σ ps xs].
  inversion W as [e σ0 κ e' σ' efs ps0 xs0 MemStep|𝓥 σ0 ps0 xs0 p Fresh
    |e0 p w v 𝓥 𝓥' σ0 σ' κ ps0 xs0 efs MemStep|𝓥 σ0 ps0 xs0 l InDom
    |𝓥 σ0 ps0 xs0 l Exp Live]; subst.
  - destruct e1 as [e 𝓥]. apply MEM in S as (σ2' & -> & S);
      [|by eapply erase_mem_expr, nopro_lang.base_step_mem_expr].
    destruct (nopro_step_unerase _ _ _ _ _ _ _ _ _ _ MemStep S)
      as (e2 & σ2 & efs & S' & <- & <- & <-).
    exists [], e2, (mkPState σ2 ps xs), efs. split; [|done].
    by apply (nopro_lang.mem_step _ _ [] _ _ _ ps xs S').
  - apply (MEM NewProph) in S as (σ2' & -> & S); [|done].
    inversion S as [????? BaseStep ForkViews|????????????? ExprStep|]; subst.
    + inversion BaseStep; subst. simplify_eq/=.
      destruct efs'; [|done].
      exists [], (mkExpr (Lit (LitProph p)) 𝓥), (mkPState σ ({[p]} ∪ ps) xs), [].
      split; [by constructor|done].
    + inversion ExprStep.
  - apply (MEM e0) in S as (σ2' & -> & S);
      [|by eapply erase_mem_expr, nopro_lang.base_step_mem_expr].
    destruct (nopro_step_unerase _ _ _ _ _ _ _ _ _ _ MemStep S)
      as ([e2 𝓥2] & σ2 & efs2 & S' & <- & <- & <-).
    have [v2 Hv2] : is_Some (to_val e2).
    { inversion S'; subst; [| |by eexists]; inversion MemStep; subst;
        try by eapply base_step_val.
      all: match goal with H : base.base_step _ _ (Wide _ _ _ _ _) _ _ _ |- _ =>
        inversion H end. }
    apply of_to_val in Hv2 as <-.
    exists [(p, (v2, w))], (mkExpr (of_val v2) 𝓥2), (mkPState σ2 ps xs), efs2.
    split; [by apply (nopro_lang.resolve_step _ _ _ _ _ _ _ _ [])|done].
  - (* The erasure exposes the same address. *)
    rewrite /erase_thread /erase_pstate /= in S.
    inversion S as [???????? MemStep| | | |]; subst.
    + exfalso. exact (nopro_lang.base_step_mem_expr _ _ _ _ _ _ MemStep).
    + exists [], (mkExpr (Lit (LitInt (addr l))) 𝓥), (mkPState σ ps ({[l]} ∪ xs)), [].
      split; [by constructor|done].
  - (* The erasure gives an address that is exposed and live in the erased
       memory, so in the memory. *)
    rewrite /erase_thread /erase_pstate /= in S.
    inversion S as [???????? MemStep| | | |???? l' Exp' Live']; subst.
    + exfalso. exact (nopro_lang.base_step_mem_expr _ _ _ _ _ _ MemStep).
    + exists [], (mkExpr (Lit (LitLoc l')) 𝓥), (mkPState σ ps xs), [].
      split; [|done]. apply nopro_lang.from_exposed_step; [done|].
      by rewrite /erase_global /map_global /= live_map in Live'.
Qed.

(** * A run of the program *)

Lemma erase_thread_of_val (v : nopro_lang.val) :
  erase_thread (nopro_lang.of_val v) =
  nopro_lang.of_val (mkVal (erase_val v) v.(nopro_lang.val_view)).
Proof. by rewrite /erase_thread /= erase_of_val. Qed.

Lemma erase_thread_to_val e v :
  nopro_lang.to_val e = Some v →
  nopro_lang.to_val (erase_thread e) =
  Some (mkVal (erase_val v) v.(nopro_lang.val_view)).
Proof.
  destruct e as [e 𝓥]. rewrite /nopro_lang.to_val /=.
  destruct (to_val e) as [v'|] eqn:E; [|done]. intros [= <-].
  by rewrite (erase_to_val _ _ E).
Qed.

Lemma prim_step_erase e ρ κ e' ρ' efs :
  prim_step e ρ κ e' ρ' efs →
  prim_step (erase_thread e) (erase_pstate ρ) [] (erase_thread e') (erase_pstate ρ')
    (erase_thread <$> efs).
Proof.
  destruct 1 as [K e1 e2 -> -> S]. rewrite !erase_thread_fill.
  econstructor; [done|done|]. exact (proph_step_erase _ _ _ _ _ _ S).
Qed.

Lemma reducible_erase e ρ : reducible e ρ → reducible (erase_thread e) (erase_pstate ρ).
Proof. intros (κ & e' & ρ' & efs & S). apply prim_step_erase in S. by do 4 eexists. Qed.

Lemma prim_step_unerase e ρ κ' e2' ρ2' efs' :
  reducible e ρ →
  prim_step (erase_thread e) (erase_pstate ρ) κ' e2' ρ2' efs' →
  ∃ κ e2 ρ2 efs, prim_step e ρ κ e2 ρ2 efs ∧
    erase_thread e2 = e2' ∧ erase_pstate ρ2 = ρ2' ∧ erase_thread <$> efs = efs'.
Proof.
  intros (κ0 & e20 & ρ20 & efs0 & S0) S.
  destruct S0 as [K e1 e1' -> -> W].
  destruct S as [K' e1'' e2'' Hfill -> W'].
  rewrite erase_thread_fill in Hfill.
  have W1 := proph_step_erase _ _ _ _ _ _ W.
  destruct (base_redex_unique (erase_ectx_item <$> K) K' (erase_thread e1) e1''
              (erase_pstate ρ)) as [HK <-]; [done|by do 4 eexists|by do 4 eexists|].
  simpl in HK. subst K'.
  destruct (proph_step_unerase _ _ _ _ _ _ _ _ _ _ W W')
    as (κ & e2 & ρ2 & efs & S & <- & <- & <-).
  exists κ, (ectxi_language.fill K e2), ρ2, efs. split; [by econstructor|].
  by rewrite erase_thread_fill.
Qed.

Lemma erase_threads_app (t1 t2 efs : list nopro_lang.expr) e :
  erase_thread <$> (t1 ++ e :: t2 ++ efs) =
  (erase_thread <$> t1) ++ erase_thread e :: (erase_thread <$> t2) ++ (erase_thread <$> efs).
Proof.
  rewrite fmap_app. f_equal.
  change (erase_thread e :: (erase_thread <$> (t2 ++ efs)) =
          erase_thread e :: (erase_thread <$> t2) ++ (erase_thread <$> efs)).
  by rewrite fmap_app.
Qed.

(** Every run of the erasure of a safe program is the erasure of a run of
    the program. *)
Lemma erased_steps_unerase e φ c' :
  safe e φ →
  rtc erased_step ([start (erase_expr e)], empty_memory) c' →
  ∃ ts ρ, rtc erased_step ([start e], empty_memory) (ts, ρ) ∧
    c' = (erase_thread <$> ts, erase_pstate ρ).
Proof.
  intros Hsafe. revert c'. apply rtc_ind_r.
  - exists [start e], empty_memory. split; [done|].
    rewrite /erase_pstate /erase_global /map_global /map_mem /=.
    by rewrite fmap_empty.
  - intros c1 c2 _ [κ Hstep] IH. destruct IH as (ts1 & ρ1 & Hrun & ->).
    destruct Hstep as [e1' σ1 e2' σ2 efs' t1' t2' Hc1 -> S].
    injection Hc1 as Hts1 <-.
    apply fmap_app_inv in Hts1 as (t1 & rest & -> & Hrest & ->).
    apply eq_sym, fmap_cons_inv in Hrest as (e1 & t2 & -> & -> & ->).
    destruct (Hsafe _ _ Hrun) as [Hns _].
    destruct (Hns e1) as [[v Hv]|Hred]; [set_solver| |].
    { apply nopro_lang.of_to_val in Hv as <-. rewrite erase_thread_of_val in S.
      apply language.val_stuck in S. by rewrite language.to_of_val in S. }
    destruct (prim_step_unerase _ _ _ _ _ _ Hred S)
      as (κ0 & e2 & ρ2 & efs & S0 & <- & <- & <-).
    exists (t1 ++ e2 :: t2 ++ efs), ρ2. split.
    + eapply rtc_r; [exact Hrun|]. exists κ0. by econstructor.
    + f_equal. symmetry. apply erase_threads_app.
Qed.

(** * The erasure theorem *)

(** A program that is safe is safe with its prophecies erased, and a result
    of the erasure is the erasure of a result of the program. *)
Theorem prophecy_erasure (e : expr) (φ : val → Prop) :
  safe e φ → safe (erase_expr e) (λ v, ∃ v0, v = erase_val v0 ∧ φ v0).
Proof.
  intros Hsafe ts' ρ' Hsteps.
  destruct (erased_steps_unerase _ _ _ Hsafe Hsteps) as (ts & ρ & Hrun & [= -> ->]).
  destruct (Hsafe _ _ Hrun) as [Hns Hres]. split.
  - intros e' (e0 & -> & IN)%list_elem_of_fmap.
    destruct (Hns e0 IN) as [[v Hv]|Hred].
    + left. eexists. by apply erase_thread_to_val.
    + right. by apply reducible_erase.
  - intros v rest Heq. destruct ts as [|e0 ts]; [done|]. simpl in Heq.
    apply (inj2 cons) in Heq as [He0 _].
    destruct (Hns e0) as [[v0 Hv0]|Hred]; [set_solver| |].
    + have Ee0 := nopro_lang.of_to_val _ _ Hv0.
      apply erase_thread_to_val in Hv0. rewrite He0 nopro_lang.to_of_val in Hv0.
      apply (inj Some) in Hv0. subst v. exists v0. split; [done|].
      apply (Hres v0 ts). by rewrite Ee0.
    + exfalso. apply reducible_erase, reducible_not_val in Hred.
      by rewrite He0 language.to_of_val in Hred.
Qed.

(** A program proved with the lemmas of the model has a safe erasure: the
    program the compiler emits, with no step for a prophecy, is safe. *)
Theorem soundness_erased (A : Type) (e : expr) (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ) (Ha : atomicG Σ) (Hc : cellG Σ) (Hl : levGS Σ code),
    @mem_atom Σ Hm = A →
    ∀ tid, heap -∗ closed (Thread 0) -∗ vlwp tid ⊤ e (λ v, ⌜φ v⌝)) →
  safe (erase_expr e) (λ v, ∃ v0, v = erase_val v0 ∧ φ v0).
Proof. intros Hwp. apply prophecy_erasure. by apply (soundness_invariants A). Qed.
