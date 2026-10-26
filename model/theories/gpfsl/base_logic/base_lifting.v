(* This file is part of the copy of gpfsl that the model keeps. It was taken
   from gpfsl at the commit 48b7183f, and it is distributed under the BSD
   licence of gpfsl, in theories/gpfsl/LICENSE. The section "The machine" of
   model/README.md says what the model changed. *)
From iris.program_logic Require Import weakestpre.
From iris.program_logic Require Import ectx_lifting.
From iris.proofmode Require Import proofmode.

From luminus.gpfsl.lang Require Export notation tactics.
From luminus.gpfsl.base_logic Require Export history vprop na meta_data.

Require Import iris.prelude.options.

Local Hint Constructors base_step bin_op_eval un_op_eval lit_eq lit_neq : core.

Class AsRec (e : expr) (f : binder) (xl : list binder) (erec : expr) :=
  as_rec : e = Rec f xl erec.
Global Instance AsRec_rec f xl e : AsRec (Rec f xl e) f xl e := eq_refl.
Global Instance AsRec_rec_locked_val v f xl e :
  AsRec (of_val v) f xl e → AsRec (of_val (locked v)) f xl e.
Proof. by unlock. Qed.

Class DoSubst (x : binder) (es : expr) (e er : expr) :=
  do_subst : subst' x es e = er.
Global Hint Extern 0 (DoSubst _ _ _ _) =>
  rewrite /DoSubst; simpl_subst; reflexivity : typeclass_instances.

Class DoSubstL (xl : list binder) (esl : list expr) (e er : expr) :=
  do_subst_l : subst_l xl esl e = Some er.
Global Instance do_subst_l_nil e : DoSubstL [] [] e e.
Proof. done. Qed.
Global Instance do_subst_l_cons x xl es esl e er er' :
  DoSubstL xl esl e er' → DoSubst x es er' er →
  DoSubstL (x :: xl) (es :: esl) e er.
Proof. rewrite /DoSubstL /DoSubst /= => -> <- //. Qed.
Global Instance do_subst_vec xl (vsl : vec val (length xl)) e :
  DoSubstL xl (of_val <$> vec_to_list vsl) e (subst_v xl vsl e).
Proof. by rewrite /DoSubstL subst_v_eq. Qed.

Section base_lifting.

Context `{!noprolG Σ}.

(** * Lifting from the steps of memory *)
(** An expression that is neither a new prophecy nor a [Resolve] takes the
    steps of memory, which nobody sees from outside and which leave the
    prophecies as they are. So its rule is proved over the state of the
    memory alone. These are the lifting lemmas of Iris, stated so. *)
Local Notation base_reducible := nopro_lang.mem_reducible.

(* The rule of a step may read that two live cells have two numbers. Every
   step of memory keeps that, so no rule has to give it back. *)
Lemma wp_lift_atomic_mem_step_fupd_numbers {s E1 E2}
    {Φ : nopro_lang.val → iProp Σ} (e1 : nopro_lang.expr)
    `{!nopro_lang.MemExpr e1} :
  language.to_val e1 = None →
  (∀ (σ1 : state) ns (κ : list Empty_set) (κs : list observation) (nt : nat),
    hist_interp σ1 ∗ time_interp ns ∗ ⌜numbers_inv σ1.(mem)⌝ ={E1}=∗
    ⌜base_reducible e1 σ1⌝ ∗
    ∀ e2 σ2 efs, ⌜nopro_lang.base_step e1 σ1 κ e2 σ2 efs⌝ -∗ £ 1 ={E1}[E2]▷=∗
      (hist_interp σ2 ∗ time_interp (S ns)) ∗
      from_option Φ False (language.to_val e2) ∗
      [∗ list] ef ∈ efs, WP ef @ s; ⊤ {{ fork_post }})
  ⊢ WP e1 @ s; E1 {{ Φ }}.
Proof.
  iIntros (?) "H". iApply wp_lift_atomic_base_step_fupd; [done|].
  iIntros ([σ1 ps xs] ns κ κs nt) "(Hσ & Ht & Hp & Hx & %NUM)".
  iMod ("H" $! σ1 ns [] κs nt with "[$Hσ $Ht //]") as "[%Hred H]". iModIntro.
  iSplit. { iPureIntro. by apply nopro_lang.mem_reducible_reducible. }
  iIntros (e2 [σ2 ps2 xs2] efs Hstep) "Hcred".
  apply nopro_lang.mem_expr_step in Hstep as (-> & Hu & Hxs & Hstep); [|done].
  simpl in *. subst ps2 xs2.
  iMod ("H" $! e2 σ2 efs with "[//] Hcred") as "H".
  iIntros "!> !>". iMod "H" as "([$ $] & $ & $)". iFrame. iPureIntro.
  by eapply base_step_numbers_inv.
Qed.

Lemma wp_lift_atomic_mem_step_fupd {s E1 E2}
    {Φ : nopro_lang.val → iProp Σ} (e1 : nopro_lang.expr)
    `{!nopro_lang.MemExpr e1} :
  language.to_val e1 = None →
  (∀ (σ1 : state) ns (κ : list Empty_set) (κs : list observation) (nt : nat),
    hist_interp σ1 ∗ time_interp ns ={E1}=∗
    ⌜base_reducible e1 σ1⌝ ∗
    ∀ e2 σ2 efs, ⌜nopro_lang.base_step e1 σ1 κ e2 σ2 efs⌝ -∗ £ 1 ={E1}[E2]▷=∗
      (hist_interp σ2 ∗ time_interp (S ns)) ∗
      from_option Φ False (language.to_val e2) ∗
      [∗ list] ef ∈ efs, WP ef @ s; ⊤ {{ fork_post }})
  ⊢ WP e1 @ s; E1 {{ Φ }}.
Proof.
  iIntros (?) "H". iApply wp_lift_atomic_mem_step_fupd_numbers; [done|].
  iIntros (σ1 ns κ κs nt) "(Hσ & Ht & _)". iApply ("H" $! σ1 ns κ κs nt). iFrame.
Qed.

Lemma wp_lift_atomic_mem_step {s E}
    {Φ : nopro_lang.val → iProp Σ} (e1 : nopro_lang.expr)
    `{!nopro_lang.MemExpr e1} :
  language.to_val e1 = None →
  (∀ (σ1 : state) ns (κ : list Empty_set) (κs : list observation) (nt : nat),
    hist_interp σ1 ∗ time_interp ns ={E}=∗
    ⌜base_reducible e1 σ1⌝ ∗
    ▷ ∀ e2 σ2 efs, ⌜nopro_lang.base_step e1 σ1 κ e2 σ2 efs⌝ -∗ £ 1 ={E}=∗
      (hist_interp σ2 ∗ time_interp (S ns)) ∗
      from_option Φ False (language.to_val e2) ∗
      [∗ list] ef ∈ efs, WP ef @ s; ⊤ {{ fork_post }})
  ⊢ WP e1 @ s; E {{ Φ }}.
Proof.
  iIntros (?) "H". iApply wp_lift_atomic_mem_step_fupd; [done|].
  iIntros (σ1 ns κ κs nt) "Hσ1". iMod ("H" $! σ1 ns κ κs nt with "Hσ1") as "[$ H]".
  iModIntro. iIntros (e2 σ2 efs Hstep) "Hcred". iModIntro. iNext.
  by iApply ("H" with "[//] Hcred").
Qed.

Lemma wp_lift_atomic_mem_step_no_fork_fupd {s E1 E2}
    {Φ : nopro_lang.val → iProp Σ} (e1 : nopro_lang.expr)
    `{!nopro_lang.MemExpr e1} :
  language.to_val e1 = None →
  (∀ (σ1 : state) ns (κ : list Empty_set) (κs : list observation) (nt : nat),
    hist_interp σ1 ∗ time_interp ns ={E1}=∗
    ⌜base_reducible e1 σ1⌝ ∗
    ∀ e2 σ2 efs, ⌜nopro_lang.base_step e1 σ1 κ e2 σ2 efs⌝ -∗ £ 1 ={E1}[E2]▷=∗
      ⌜efs = []⌝ ∗ (hist_interp σ2 ∗ time_interp (S ns)) ∗
      from_option Φ False (language.to_val e2))
  ⊢ WP e1 @ s; E1 {{ Φ }}.
Proof.
  iIntros (?) "H". iApply wp_lift_atomic_mem_step_fupd; [done|].
  iIntros (σ1 ns κ κs nt) "Hσ1". iMod ("H" $! σ1 ns κ κs nt with "Hσ1") as "[$ H]".
  iModIntro. iIntros (v2 σ2 efs Hstep) "Hcred".
  iMod ("H" $! v2 σ2 efs with "[# //] Hcred") as "H".
  iIntros "!> !>". iMod "H" as "(-> & ? & ?) /=". by iFrame.
Qed.

Lemma wp_lift_atomic_mem_step_no_fork {s E}
    {Φ : nopro_lang.val → iProp Σ} (e1 : nopro_lang.expr)
    `{!nopro_lang.MemExpr e1} :
  language.to_val e1 = None →
  (∀ (σ1 : state) ns (κ : list Empty_set) (κs : list observation) (nt : nat),
    hist_interp σ1 ∗ time_interp ns ={E}=∗
    ⌜base_reducible e1 σ1⌝ ∗
    ▷ ∀ e2 σ2 efs, ⌜nopro_lang.base_step e1 σ1 κ e2 σ2 efs⌝ -∗ £ 1 ={E}=∗
      ⌜efs = []⌝ ∗ (hist_interp σ2 ∗ time_interp (S ns)) ∗
      from_option Φ False (language.to_val e2))
  ⊢ WP e1 @ s; E {{ Φ }}.
Proof.
  iIntros (?) "H". iApply wp_lift_atomic_mem_step; [done|].
  iIntros (σ1 ns κ κs nt) "Hσ1". iMod ("H" $! σ1 ns κ κs nt with "Hσ1") as "[$ H]".
  iModIntro. iNext. iIntros (v2 σ2 efs Hstep) "Hcred".
  iMod ("H" $! v2 σ2 efs with "[//] Hcred") as "(-> & ? & ?) /=". by iFrame.
Qed.

Lemma wp_lift_pure_det_mem_step_no_fork' {s E}
    {Φ : nopro_lang.val → iProp Σ} (e1 e2 : nopro_lang.expr)
    `{!nopro_lang.MemExpr e1} :
  language.to_val e1 = None →
  (∀ σ1, base_reducible e1 σ1) →
  (∀ σ1 κ e2' σ2 efs',
    nopro_lang.base_step e1 σ1 κ e2' σ2 efs' →
    κ = [] ∧ σ2 = σ1 ∧ e2' = e2 ∧ efs' = []) →
  ▷ (£ 1 -∗ WP e2 @ s; E {{ Φ }}) ⊢ WP e1 @ s; E {{ Φ }}.
Proof.
  intros ? Hred Hdet. apply wp_lift_pure_det_base_step_no_fork'; [done|..].
  - intros [σ1 ps xs]. by apply nopro_lang.mem_reducible_reducible.
  - intros [σ1 ps xs] κ e2' [σ2 ps2 xs2] efs' Hstep.
    apply nopro_lang.mem_expr_step in Hstep as (-> & Hu & Hxs & Hstep); [|done].
    simpl in *. subst ps2 xs2.
    by destruct (Hdet _ _ _ _ _ Hstep) as (_ & -> & -> & ->).
Qed.

(** * Accesses at [SeqCst] *)
(* The view of all the threads is the same after the step of the memory:
   an access changes it after that step, and only a fence in it. *)
Local Ltac sc_same :=
  lazymatch goal with
  | H : lbl_machine_step _ _ ?S0 _ _ _ _ _ ?S |- _ =>
      assert (S = S0) as -> by (by inversion H)
  end.

(* What a thread knows of the view of all the threads is below it. *)
Lemma hist_ctx_sc_view_below (sco : bool) 𝓢0 σ :
  hist_ctx σ -∗ (if sco then sc_view 𝓢0 else True) -∗ ⌜sco → 𝓢0 ⊑ σ.(sc)⌝.
Proof.
  iIntros "Hσ SC". destruct sco; [|by iIntros "!%" ([])].
  iDestruct (hist_ctx_sc_view_included with "Hσ SC") as %?. by iIntros "!%" (_).
Qed.

(* After the step of the memory of a store or an update that wrote at the
   stamp [t], the view of all the threads moves, and holds [t] where the
   write is at [SeqCst]. *)
Lemma hist_ctx_sc_post_write (sco : bool) 𝓢 𝓝 M evt l (𝑚 : message) ow 𝓥' :
  (sco → ow = SeqCst) →
  Some 𝑚.(mto) ⊑ 𝓥'.(cur) !!w l →
  sc_post 𝓢 evt [𝑚] =
    (if decide (ow = SeqCst)
     then 𝓢 ⊔ {[l := [{ 𝑚.(mto), ∅, ∅, ∅ }] ]} else 𝓢) →
  hist_ctx (mkGB 𝓢 𝓝 M) -∗ seen 𝓥' ==∗
  hist_ctx (mkGB (sc_post 𝓢 evt [𝑚]) 𝓝 M) ∗
  (if sco then ∃ 𝓢', sc_view 𝓢' ∗ ⌜Some 𝑚.(mto) ⊑ 𝓢' !!w l⌝ else True).
Proof.
  iIntros (SCO SEEN EQ) "Hσ seen".
  iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).
  iMod (hist_ctx_sc_post _ _ _ evt [𝑚] with "Hσ") as "[$ SC]".
  { rewrite EQ. case_decide; [|apply WF].
    apply (sc_write_view_closed _ 𝓥'.(cur)); [apply WF|apply HC|done]. }
  iModIntro. destruct sco; [|done]. iExists _. iFrame "SC". iPureIntro.
  rewrite EQ decide_True; [|by apply SCO]. apply sc_write_view_lookup.
Qed.

(* Pure steps *)

Local Ltac solve_exec_safe :=
  intros; destruct_and?; subst;
  lazymatch goal with |- base_reducible_no_obs _ ?ρ => destruct ρ end;
  eexists _, _, []; do 3 econstructor;
  simpl; eauto with lia.
Local Ltac solve_exec_puredet :=
  simpl; intros; destruct_and?; inv_base_step; inv_bin_op_eval;
  inv_un_op_eval; inv_lit; done.
Local Ltac solve_pure_exec :=
  intros ?; apply nsteps_once, pure_base_step_pure_step;
    constructor; [ solve_exec_safe | solve_exec_puredet ].

Global Instance pure_rec e f xl erec erec' el 𝓥 :
  AsRec e f xl erec →
  TCForall AsVal el →
  Closed (f :b: xl +b+ []) erec →
  DoSubstL (f :: xl) (e :: el) erec erec' →
  PureExec True 1 (App e el at 𝓥) (erec' at 𝓥).
Proof.
  rewrite /AsRec /DoSubstL=> -> /TCForall_Forall ???. solve_pure_exec.
  eapply Forall_impl; [done|]. intros e' [v <-]. rewrite to_of_val; eauto.
Qed.

Global Instance pure_le (n1 n2 : Z) 𝓥 :
  PureExec True 1 (#n1 ≤ #n2 at 𝓥) (#(bool_decide (n1 ≤ n2)) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_lt (n1 n2 : Z) 𝓥 :
  PureExec True 1 (#n1 < #n2 at 𝓥) (#(bool_decide (n1 < n2)) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_eq_int (n1 n2 : Z) 𝓥 :
  PureExec True 1 (#n1 = #n2 at 𝓥) (#(bool_decide (n1 = n2)) at 𝓥).
Proof. case_bool_decide; solve_pure_exec. Qed.

Global Instance pure_eq_loc_0_r (l : loc) 𝓥 :
  PureExec True 1 (#l = #0 at 𝓥) (#false at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_eq_loc_0_l (l : loc) 𝓥 :
  PureExec True 1 (#0 = #l at 𝓥) (#false at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_plus (z1 z2 : Z) 𝓥 :
  PureExec True 1 (#z1 + #z2 at 𝓥) (#(z1 + z2) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_minus (z1 z2 : Z) 𝓥 :
  PureExec True 1 (#z1 - #z2 at 𝓥) (#(z1 - z2) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_mult (z1 z2 : Z) 𝓥 :
  PureExec True 1 (#z1 * #z2 at 𝓥) (#(z1 * z2) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_mod (z1 z2 : Z) 𝓥 :
  PureExec True 1 (#z1 `mod` #z2 at 𝓥) (#(z1 `mod` z2) at 𝓥).
Proof. solve_pure_exec. Qed.

(* The operations on bits, and the two shifts. *)
Global Instance pure_and (z1 z2 : Z) 𝓥 :
  PureExec True 1 (BinOp AndOp #z1 #z2 at 𝓥) (#(Z.land z1 z2) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_or (z1 z2 : Z) 𝓥 :
  PureExec True 1 (BinOp OrOp #z1 #z2 at 𝓥) (#(Z.lor z1 z2) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_xor (z1 z2 : Z) 𝓥 :
  PureExec True 1 (BinOp XorOp #z1 #z2 at 𝓥) (#(Z.lxor z1 z2) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_shl (z k : Z) 𝓥 :
  PureExec (0 ≤ k) 1 (BinOp ShlOp #z #k at 𝓥) (#(Z.shiftl z k) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_shr (z k : Z) 𝓥 :
  PureExec (0 ≤ k) 1 (BinOp ShrOp #z #k at 𝓥) (#(Z.shiftr z k) at 𝓥).
Proof. solve_pure_exec. Qed.

(* The counts of bits and the orders of bytes and of bits, at a width. *)
Global Instance pure_ctpop (z n : Z) 𝓥 :
  PureExec (0 ≤ n) 1 (BinOp CtpopOp #z #n at 𝓥) (#(ctpop_z (Z.to_nat n) z) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_ctlz (z n : Z) 𝓥 :
  PureExec (0 ≤ n) 1 (BinOp CtlzOp #z #n at 𝓥) (#(ctlz_z (Z.to_nat n) z) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_cttz (z n : Z) 𝓥 :
  PureExec (0 ≤ n) 1 (BinOp CttzOp #z #n at 𝓥) (#(cttz_z (Z.to_nat n) z) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_bswap (z n : Z) 𝓥 :
  PureExec (0 ≤ n) 1 (BinOp BswapOp #z #n at 𝓥)
    (#(reverse_z 8 (Z.to_nat (n `div` 8)) z) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_bitrev (z n : Z) 𝓥 :
  PureExec (0 ≤ n) 1 (BinOp BitrevOp #z #n at 𝓥) (#(reverse_z 1 (Z.to_nat n) z) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_offset (l : loc) (z : Z) 𝓥 :
  PureExec True 1 (#l +ₗ #z at 𝓥) (#(l >> Z.to_nat z) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_case (i : Z) e el 𝓥 :
  PureExec (0 ≤ i ∧ el !! (Z.to_nat i) = Some e) 1
           (case: #i of el at 𝓥) (e at 𝓥) | 10.
Proof. solve_pure_exec. Qed.

Global Instance pure_if (b : bool) e1 e2 𝓥 :
  PureExec True 1 (If #b e1 e2 at 𝓥) ((if b then e1 else e2) at 𝓥) | 1.
Proof. destruct b; solve_pure_exec. Qed.

Global Instance pure_neg (z : Z) 𝓥 :
  PureExec True 1 (UnOp NegOp #z at 𝓥) (#(bool_decide (z = 0)) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_uminus (z : Z) 𝓥 :
  PureExec True 1 (UnOp MinusUnOp #z at 𝓥) (#(-z) at 𝓥).
Proof. solve_pure_exec. Qed.

(* The number of an address, and the address of a number. *)
Global Instance pure_addr (l : loc) 𝓥 :
  PureExec True 1 (UnOp AddrOp #l at 𝓥) (#(addr l) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_with_addr (l : loc) (a : Z) 𝓥 :
  PureExec True 1 (BinOp WithAddrOp #l #a at 𝓥) (#(with_address l a) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_eq_addr (l1 l2 : loc) 𝓥 :
  PureExec True 1 (BinOp EqAddrOp #l1 #l2 at 𝓥)
           (#(bool_decide (addr l1 = addr l2)) at 𝓥).
Proof. solve_pure_exec. Qed.

(* The bytes of a word, and the word of its bytes. *)
Local Hint Resolve byte_num_int byte_num_piece : core.

Global Instance pure_byte_int (z k : Z) 𝓥 :
  PureExec (0 ≤ k) 1 (BinOp ByteOp #z #k at 𝓥)
           (#(byte_of z (Z.to_nat k)) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_byte_loc (l : loc) (k : Z) 𝓥 :
  PureExec (0 ≤ k < 8) 1 (BinOp ByteOp #l #k at 𝓥)
           (#(LitPiece l (Z.to_nat k)) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_num_int (n : Z) 𝓥 :
  PureExec (0 ≤ n < 256) 1 (UnOp NumOp #n at 𝓥) (#n at 𝓥).
Proof.
  intros ?; apply nsteps_once, pure_base_step_pure_step;
    constructor; [solve_exec_safe|].
  simpl; intros; inv_base_step; inv_un_op_eval.
  repeat case_decide; by simplify_eq.
Qed.

Global Instance pure_num_piece (l : loc) (k : nat) 𝓥 :
  PureExec (k < 8)%nat 1 (UnOp NumOp #(LitPiece l k) at 𝓥)
           (#(byte_of (addr l) k) at 𝓥).
Proof.
  intros ?; apply nsteps_once, pure_base_step_pure_step;
    constructor; [solve_exec_safe|].
  simpl; intros; inv_base_step; inv_un_op_eval.
  repeat case_decide; by simplify_eq.
Qed.

Global Instance pure_join_int_int (z n : Z) 𝓥 :
  PureExec (0 ≤ n < 256) 1 (BinOp JoinIntOp #z #n at 𝓥)
           (#(z * 256 + n) at 𝓥).
Proof.
  intros ?; apply nsteps_once, pure_base_step_pure_step;
    constructor; [solve_exec_safe|].
  simpl; intros; inv_base_step; inv_bin_op_eval.
  repeat case_decide; by simplify_eq.
Qed.

Global Instance pure_join_int_piece (z : Z) (l : loc) (k : nat) 𝓥 :
  PureExec (k < 8)%nat 1 (BinOp JoinIntOp #z #(LitPiece l k) at 𝓥)
           (#(z * 256 + byte_of (addr l) k) at 𝓥).
Proof.
  intros ?; apply nsteps_once, pure_base_step_pure_step;
    constructor; [solve_exec_safe|].
  simpl; intros; inv_base_step; inv_bin_op_eval.
  repeat case_decide; by simplify_eq.
Qed.

Global Instance pure_high_piece (l : loc) 𝓥 :
  PureExec True 1 (UnOp HighOp #(LitPiece l 7) at 𝓥)
           (#(LitPart l 7) at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_high_zero 𝓥 :
  PureExec True 1 (UnOp HighOp #0 at 𝓥) (#0 at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_join_ref_piece (l : loc) (k : nat) 𝓥 :
  PureExec True 1
           (BinOp JoinRefOp #(LitPart l (S (S k))) #(LitPiece l (S k)) at 𝓥)
           (#(LitPart l (S k)) at 𝓥).
Proof.
  intros ?; apply nsteps_once, pure_base_step_pure_step;
    constructor; [solve_exec_safe; apply BinOpJoinPiece|solve_exec_puredet].
Qed.

Global Instance pure_join_ref_last (l : loc) 𝓥 :
  PureExec True 1
           (BinOp JoinRefOp #(LitPart l 1) #(LitPiece l 0) at 𝓥)
           (#l at 𝓥).
Proof. solve_pure_exec. Qed.

Global Instance pure_join_ref_zero 𝓥 :
  PureExec True 1 (BinOp JoinRefOp #0 #0 at 𝓥) (#0 at 𝓥).
Proof. solve_pure_exec. Qed.

(* A piece is equal to itself. A comparison has no other step on a piece. *)
Global Instance pure_eq_piece (l : loc) (k : nat) 𝓥 :
  PureExec True 1 (BinOp EqOp #(LitPiece l k) #(LitPiece l k) at 𝓥)
           (#true at 𝓥).
Proof. solve_pure_exec. Qed.

(* [FreezeOp] on a byte that has a number gives that number. *)
Global Instance pure_freeze_int (n : Z) 𝓥 :
  PureExec (0 ≤ n < 256) 1 (UnOp FreezeOp #n at 𝓥) (#n at 𝓥).
Proof.
  intros ?; apply nsteps_once, pure_base_step_pure_step;
    constructor; [solve_exec_safe|].
  simpl; intros; inv_base_step; inv_un_op_eval.
  repeat case_decide; by simplify_eq.
Qed.

Global Instance pure_freeze_piece (l : loc) (k : nat) 𝓥 :
  PureExec (k < 8)%nat 1 (UnOp FreezeOp #(LitPiece l k) at 𝓥)
           (#(byte_of (addr l) k) at 𝓥).
Proof.
  intros ?; apply nsteps_once, pure_base_step_pure_step;
    constructor; [solve_exec_safe|].
  simpl; intros; inv_base_step; inv_un_op_eval.
  repeat case_decide; by simplify_eq.
Qed.

(* Stateful reductions *)

(* [FreezeOp] on poison gives some number below 256. It is not a function
   of its operand, so it has a rule and no [PureExec]. *)
Lemma iwp_freeze_poison E 𝓥 :
  {{{ ▷ seen 𝓥 }}}
    UnOp FreezeOp #☠ at 𝓥 @ E
  {{{ (n : Z), RET #n at 𝓥; ⌜0 ≤ n < 256⌝ ∗ seen 𝓥 }}}.
Proof.
  iIntros (Φ) ">seen HΦ". iApply wp_lift_atomic_mem_step_no_fork; auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime] !>". iSplit.
  - iPureIntro. eexists [], (#0 at 𝓥)%E, σ1, [].
    econstructor; [apply UnOpS, (UnOpFreezePoison 0); lia|constructor].
  - iNext. iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
    iMod (time_interp_step with "Htime") as "Htime".
    iModIntro. iSplit; [done|]. iFrame.
    rename select (un_op_eval _ _ _) into Hop.
    inversion Hop; simplify_eq/=. iApply "HΦ". by iFrame.
Qed.

(* [FreezeOp] on the name of a prophecy gives some number below 256, as
   on poison. *)
Lemma iwp_freeze_proph E 𝓥 p :
  {{{ ▷ seen 𝓥 }}}
    UnOp FreezeOp #(LitProph p) at 𝓥 @ E
  {{{ (n : Z), RET #n at 𝓥; ⌜0 ≤ n < 256⌝ ∗ seen 𝓥 }}}.
Proof.
  iIntros (Φ) ">seen HΦ". iApply wp_lift_atomic_mem_step_no_fork; auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime] !>". iSplit.
  - iPureIntro. eexists [], (#0 at 𝓥)%E, σ1, [].
    econstructor; [apply UnOpS, (UnOpFreezeProph p 0); lia|constructor].
  - iNext. iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
    iMod (time_interp_step with "Htime") as "Htime".
    iModIntro. iSplit; [done|]. iFrame.
    rename select (un_op_eval _ _ _) into Hop.
    inversion Hop; simplify_eq/=. iApply "HΦ". by iFrame.
Qed.

Lemma iwp_nd_int E 𝓥 :
  {{{ ▷ seen 𝓥 }}}
    NdInt at 𝓥 @ E
  {{{ (z : Z), RET #z at 𝓥; seen 𝓥 }}}.
Proof.
  iIntros (Φ) ">seen HΦ". iApply wp_lift_atomic_mem_step_no_fork; auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime] !>". iSplit.
  - iPureIntro. eexists [], (#0 at 𝓥)%E, σ1, [].
    econstructor; [apply NdIntS|constructor].
  - iNext. iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
    iMod (time_interp_step with "Htime") as "Htime".
    iModIntro. iSplit; [done|]. iFrame.
    by iApply "HΦ".
Qed.

Lemma iwp_alloc E a n 𝓥:
  ↑histN ⊆ E → 0 < a → 0 < n →
  {{{ ▷ seen 𝓥 }}} Alloc a #n at 𝓥 @ E
  {{{ (v : lit) 𝓥', RET #v at 𝓥';
        ⌜𝓥 ⊑ 𝓥'⌝ ∗ seen 𝓥'
      ∗ (⌜v = LitInt 0⌝ ∨ ∃ l : loc,
          ⌜v = LitLoc l ∧ l.2 = 0 ∧ (a | addr l) ∧
           addr l + Z.to_nat n < 2 ^ 64⌝
        ∗ †l…(Z.to_nat n)
        ∗ (l ↦∗ repeat #☠ (Z.to_nat n)
        ∗ [∗ list] i ∈ seq 0 (Z.to_nat n), meta_token (l >> i) ⊤) 𝓥'.(cur)) }}}.
Proof.
  iIntros (SUB ?? Φ) ">#Seen HΦ". iApply wp_lift_atomic_mem_step_no_fork; auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime]".
  iMod (hist_interp_seen_wf _ _ _ SUB with "Hσ Seen") as "[Hσ [%WF %HC]]".
  iModIntro. iSplit; [iPureIntro|iNext].
  - eexists [], _, _, []. by apply alloc_fail_base_step.
  - iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
    { (* No block. *)
      iMod (time_interp_step with "Htime") as "Htime".
      iModIntro. iSplit; [done|]. iFrame "Hσ Htime".
      iApply ("HΦ" $! (LitInt 0)). iFrame "Seen". iSplit; [done|]. by iLeft. }
    rename select (alloc_fits _ _ _ _) into FITS.
    destruct FITS as (Hl0 & Hal & Hend & _).
    (* accessing hist_ctx *)
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    rename select (drf_post _ _ _ _ _) into DRFPost.
    rename select (lbl_machine_step _ _ _ _ _ _ _ _ _) into PStep.
    rename select (option positive) into ot.
    have ?: ot = None by inversion DRFPost. subst ot.
    iMod (hist_ctx_alloc _ (mkGB _ _ _) _ _ _ _ _ PStep with "Hσ")
      as "(Hσ' & hF & Hists & Hars & Haws & Hnas & Seen' & Ext)";
      eauto; first by apply WF.
    iMod ("HClose" with "Hσ'") as "Hσ".
    iMod (time_interp_step with "Htime") as "Htime".
    (* done accessing hist_ctx *)
    iModIntro; iSplit; [done|]. iFrame "Hσ Htime".
    iApply ("HΦ" $! (LitLoc _)).
    have Eqn: Pos.to_nat (Z.to_pos n) = Z.to_nat n
      by rewrite -Z2Nat.inj_pos Z2Pos.id.
    rewrite Eqn. iFrame "Seen' Ext". iRight. iExists _. iSplit; [done|].
    iFrame "hF".
    inversion_clear PStep.
    rename select (alloc_step _ _ _ _ _ _ _) into ALLOC.
    rewrite Eqn /= in ALLOC.
    rewrite cell_list_fmap big_sepL_fmap /=.
    rewrite (_:∀ n l, (l ↦∗{1} repeat #☠ n) ⊣⊢
       [∗ list] k↦_ ∈ seq 0 n, ((l >> k) ↦ #☠)); last first.
    { clear. intros n. induction n as [|n IHn]=>/= l.
      - rewrite own_loc_na_vec_nil. iSplit; auto.
      - rewrite own_loc_na_vec_cons shift_0 IHn. f_equiv.
        rewrite -!(big_sepL_fmap (λ _ : nat, tt) (λ _ _, (_ ↦ #☠)%I)). f_equiv.
        + intros ? []. by rewrite (shift_nat_assoc _ 1).
        + apply list_eq=>i. rewrite !list_lookup_fmap.
          destruct (decide (i < n)%nat).
          * rewrite !lookup_seq_lt //. * rewrite !lookup_seq_ge //; lia. }
    iCombine "Hists Hars Haws Hnas" as "Hists".
    rewrite -4!big_sepL_sep monPred_at_big_sepL.
    iApply (big_sepL_mono with "Hists").
    move => n1 n2 /lookup_seq [/= -> Lt].
    rename select (list message) into 𝑚s.
    destruct (lookup_lt_is_Some_2 𝑚s n1) as [𝑚 Eq𝑚];
      first by rewrite (alloc_step_length _ _ _ _ _ _ _ ALLOC).
    rewrite -(alloc_step_loc_eq _ _ _ _ _ _ _ ALLOC _ _ Eq𝑚)
            (alloc_step_mem_lookup _ _ _ _ _ _ _ ALLOC 𝑚
                                   (list_elem_of_lookup_2 _ _ _ Eq𝑚)).
    have EqVal := alloc_step_AVal _ _ _ _ _ _ _ ALLOC _ _ Eq𝑚.
    iIntros "((Hist & Meta & %) & ar & aw & na)".
    rewrite meta_token_eq. iFrame "Meta".
    iExists _, _. iSplitL "Hist ar aw na".
    + iExists ∅,∅,∅. iFrame. iPureIntro.
      split; last split; [done| |split]; last split.
      * eexists (mto 𝑚), (mbase 𝑚). split; [by rewrite lookup_insert_eq|].
        rewrite EqVal. split; [done|]. inversion ALLOC as [?? MEMALL VALL].
        apply (alloc_helper_cur_sqsubseteq _ _ _ VALL), list_elem_of_lookup.
        by eexists.
      * eapply alloc_helper_aread_ids; [by inversion ALLOC|].
        by eapply list_elem_of_lookup_2.
      * eapply alloc_helper_awrite_ids; [by inversion ALLOC|].
        by eapply list_elem_of_lookup_2.
      * eexists (cur _); split; [|done].
        eapply alloc_helper_nread_ids; [by inversion ALLOC|].
        by eapply list_elem_of_lookup_2.
    + iPureIntro. rewrite EqVal. split; [constructor|].
      by rewrite (alloc_step_view_None  _ _ _ _ _ _ _ ALLOC _ _ Eq𝑚).
Qed.

Lemma iwp_free E (n : Z) (l: loc) 𝓥 :
  ↑histN ⊆ E → 0 ≤ n →
  {{{ ▷ seen 𝓥 ∗ ▷ own_loc_vec l 1 (Z.to_nat n) 𝓥.(cur) ∗ ▷ †l…(Z.to_nat n)  }}}
    Free #n #l at 𝓥 @ E
  {{{ 𝓥', RET #☠ at 𝓥'; ⌜𝓥 ⊑ 𝓥'⌝ ∗ seen 𝓥' }}}.
Proof.
  iIntros (SUB ? Φ) "(>Seen & >Hmt & >Hf) HΦ".
  iApply wp_lift_atomic_mem_step_no_fork; auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime]".
  (* accessing hist_ctx *)
  iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
  iDestruct (hist_ctx_hist_freeable_blk with "Hσ Hf") as %[Hn EQD].
  iDestruct (hist_ctx_seen_wf with "Hσ Seen") as %(WF & HC).
  iDestruct (hist_ctx_hists_free with "Hσ [Hmt]") as %PRE.
  { rewrite /own_loc_vec monPred_at_big_sepL. iApply (big_sepL_mono with "Hmt").
    move=>??? /=. rewrite own_loc_eq.
    iDestruct 1 as (?????????(?&?&?)) "(? &?&?&?)".
    iExists _,_,_,_,_. iFrame. iPureIntro. do 3 (split; [done|]).
    by eapply na_local_mono; eauto. }
  iMod ("HClose" with "Hσ") as "Hσ".
  (* done accessing hist_ctx *)
  iModIntro. iSplit.
  - iPureIntro.
    destruct (dealloc_base_step (Z.to_nat n) l σ1 𝓥) as [σ2 [𝓥2 STEP]];
      [| | |exact EQD| |apply WF|exact HC|done|..
       |econstructor; eexists; exists σ2, []; rewrite Z2Nat.id // in STEP;
          exact STEP]; move => ??; by apply PRE.
  - iNext. iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
    (* accessing hist_ctx *)
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    rename select (drf_post _ _ _ _ _) into DRFPost.
    lazymatch goal with [ X : context[drf_pre _ _ _ _] |- _] => rename X into DRFPre end.
    rename select (lbl_machine_step _ _ _ _ _ _ _ _ _) into PStep.
    rename select (option positive) into ot.
    have ?: ot = None by inversion DRFPost. subst ot.
    iMod (hist_ctx_dealloc _ (mkGB _ _ _) _ _ _ _ _ PStep with "[$Hσ Hmt]")
      as "(Hσ' & seen' & Ext)"; [|done|done|apply WF|..|done| |].
    { eapply (DRFPre _ _ []); eauto. }
    { rewrite /own_loc_vec monPred_at_big_sepL. iApply (big_sepL_mono with "Hmt").
      move => ??? /=. iDestruct 1 as (?????) "(_&_&_&_&_&?)".
      iExists _,_,_,_. by iFrame. }
    iMod ("HClose" with "Hσ'") as "Hσ".
    iMod (time_interp_step with "Htime") as "Htime".
    (* done accessing hist_ctx *)
    iModIntro; iSplit; [done|]. iFrame "Hσ Htime". iApply "HΦ". iFrame.
Qed.

Lemma read_base_reducible σ l q C o 𝓥:
  alloc_local l C 𝓥.(cur) →
  (o = NonAtomic → σ.(na) !!aw l ⊑ 𝓥.(cur) !!aw l ∧ ∃ t m, C = {[t := m]}) →
  seen 𝓥 -∗ hist_ctx σ -∗ hist l q%Qp C -∗ ⌜base_reducible (Read o #l at 𝓥)%E σ⌝.
Proof.
  iIntros (ALLOC NASGL) "seen Hσ hist".
  iDestruct (hist_ctx_hist_allocated with "Hσ hist") as %MALLOC.
  iDestruct (hist_ctx_hist_cut with "Hσ hist") as %(Vc&LE&ta&Eqta&EqC&?&?&?&?).
  iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC). subst C.
  destruct (read_base_step l o _ _ HC) as [σ2 [𝓥2 [v' STEP]]];
    [apply WF|apply WF|apply WF|exact MALLOC|done|..].
  - specialize (LE l). apply view_sqsubseteq in LE as [LE1 LE2].
      rewrite LE1 Eqta. by eapply alloc_local_cut.
  - move => /NASGL [? [to [mo EqCo]]]. split; [|done].
    by eapply (alloc_local_cut_singleton _ _ _  _ _ _ _ Vc ALLOC).
  - iPureIntro. econstructor. do 3 eexists. exact STEP.
Qed.

(* The rule of a load. With [sco] the load is at [SeqCst], the thread knows
   [𝓢0] of the view of all the threads, and the write it reads is not below
   what [𝓢0] holds of the cell. *)
Lemma iwp_read_sc (sco : bool) 𝓢0 l q C rs ws o E Va 𝓥 :
  alloc_local l C 𝓥.(cur) →
  (if decide (Relaxed ⊑ o) then atr_local l rs Va else True) →
  (o = NonAtomic → ∃ t m, C = {[t := m]}) →
  (sco → o = SeqCst) →
  ↑histN ⊆ E →
  {{{ ▷ seen 𝓥 ∗ ▷ hist l q C ∗
      (if decide (Relaxed ⊑ o) then atread l q rs else naread l q rs) ∗
      (if decide (Relaxed ⊑ o) then True
       else atwrite l q ws ∗ ⌜atw_local l ws 𝓥.(cur)⌝) ∗
      (if sco then sc_view 𝓢0 else True) }}}
    Read o #l at 𝓥 @ E
  {{{ 𝓥' v tr, RET v at 𝓥'; seen 𝓥'
        ∗ hist l q C
        ∗ (if decide (Relaxed ⊑ o)
           then atread l q (rs ∪ {[tr]}) else naread l q (rs ∪ {[tr]}))
        ∗ (if decide (Relaxed ⊑ o)
           then True else atwrite l q ws)
        ∗ ⌜𝓥 ⊑ 𝓥' ∧ good_hist C
          ∧ ∃ t m, C !! t = Some m
          ∧ memval_val_rel m.(mval) v
          ∧ read_helper 𝓥 o l t tr (default ∅ m.(mrel)) 𝓥'
          ∧ (if decide (Relaxed ⊑ o)
              then atr_local l (rs ∪ {[tr]}) (Va ⊔ 𝓥'.(cur))
              else ∀ Vna, na_local l rs Vna → na_local l (rs ∪ {[tr]}) (join Vna 𝓥'.(cur)))
          ∧ (sco → 𝓢0 !!w l ⊑ Some t)⌝ }}}.
Proof.
  iIntros (ALLOC DRF NASGL SCO SUB Φ) "(>seen & >hist & ana & Haw & SC) HΦ".
  iApply wp_lift_atomic_mem_step_no_fork; first auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime]".
  (* accessing hist_ctx *)
  iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
  iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).
  iDestruct (hist_ctx_sc_view_below with "Hσ SC") as %SCI.
  iAssert (⌜o = NonAtomic → atw_local l ws 𝓥.(cur) ∧ σ1.(na) !!aw l = Some ws⌝)%I
    with "[Hσ Haw]" as %NA.
  { iIntros (?). subst o. simpl. iDestruct "Haw" as "(Haw & %)".
    by iDestruct (hist_ctx_atwrite_eq with "Hσ Haw") as %?. }
  iDestruct (read_base_reducible _ _ _ _ o with "seen Hσ hist") as %?; [done|..].
  { move => ISNA. specialize (NASGL ISNA). destruct (NA ISNA) as [ATL Eqws].
    split; [|done]. by rewrite Eqws. }
  iMod ("HClose" with "Hσ") as "Hσ".
  (* done accessing hist_ctx *)
  iModIntro; iSplit; [done|].
  iNext. iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
  (* accessing hist_ctx *)
  iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
  iDestruct (hist_ctx_read with "Hσ hist") as "#VS".
  rename select (drf_post _ _ _ _ _) into DRFPost.
  rename select (option positive) into ot.
  rename select (list message) into 𝑚s.

  rename select (sc_pre _ _ _ _) into SCPre.
  assert (∃ tr, ot = Some tr ∧ 𝑚s = []) as [tr [? ?]].
  { inversion_clear DRFPost. by eexists. } subst ot 𝑚s.
  sc_same.
  iDestruct ("VS" $! (mkGB _ _ _) with "[%] ana") as "{VS} [FACTS VS]"; [done|].
  iMod ("VS" with "Hσ") as "(Hσ' & seen' & ana')".
  iMod ("HClose" with "Hσ'") as "Hσ".
  iMod (time_interp_step with "Htime") as "Htime".
  iModIntro; iSplit; [done|]. iFrame "Hσ Htime".
  iDestruct "FACTS" as %(LEV&?&t&m&?&Eqv&RH&?).
  rewrite /= /nopro_lang.to_val to_of_val /=. iApply "HΦ"; iFrame.
  iSplitL "Haw". { case_decide; [done|]. by iDestruct "Haw" as "($&?)". }
  iPureIntro; (do 2 (split; [done|])). exists t, m. rewrite Eqv.
  do 3 (split; [done|]). split; [case decide => EQP|].
  - rewrite (decide_True _ _ EQP) in DRF.
    have ATL:= read_helper_atr_local _ _ _ _ _ _ _ _ _ RH DRF.
    by rewrite decide_True in ATL.
  - intros Vna NAL.
    have NAL':= read_helper_na_local _ _ _ _ _ _ _ _ _ RH NAL.
    by rewrite decide_False in NAL'.
  - (* The load is at [SeqCst]. *)
    intros Hs. have ? := SCO Hs. subst o.
    rewrite -(read_helper_cur_write _ SeqCst _ _ _ _ _ ltac:(done) RH).
    etrans; [apply view_sqsubseteq_write, (SCI Hs)|]. by apply SCPre.
Qed.

Lemma iwp_read l q C rs ws o E Va 𝓥 :
  alloc_local l C 𝓥.(cur) →
  (if decide (Relaxed ⊑ o) then atr_local l rs Va else True) →
  (o = NonAtomic → ∃ t m, C = {[t := m]}) →
  ↑histN ⊆ E →
  {{{ ▷ seen 𝓥 ∗ ▷ hist l q C ∗
      (if decide (Relaxed ⊑ o) then atread l q rs else naread l q rs) ∗
      (if decide (Relaxed ⊑ o) then True
       else atwrite l q ws ∗ ⌜atw_local l ws 𝓥.(cur)⌝) }}}
    Read o #l at 𝓥 @ E
  {{{ 𝓥' v tr, RET v at 𝓥'; seen 𝓥'
        ∗ hist l q C
        ∗ (if decide (Relaxed ⊑ o)
           then atread l q (rs ∪ {[tr]}) else naread l q (rs ∪ {[tr]}))
        ∗ (if decide (Relaxed ⊑ o)
           then True else atwrite l q ws)
        ∗ ⌜𝓥 ⊑ 𝓥' ∧ good_hist C
          ∧ ∃ t m, C !! t = Some m
          ∧ memval_val_rel m.(mval) v
          ∧ read_helper 𝓥 o l t tr (default ∅ m.(mrel)) 𝓥'
          ∧ (if decide (Relaxed ⊑ o)
              then atr_local l (rs ∪ {[tr]}) (Va ⊔ 𝓥'.(cur))
              else ∀ Vna, na_local l rs Vna → na_local l (rs ∪ {[tr]}) (join Vna 𝓥'.(cur)))⌝ }}}.
Proof.
  iIntros (ALLOC DRF NASGL SUB Φ) "(seen & hist & ana & Haw) HΦ".
  iApply (iwp_read_sc false ∅ with "[$seen $hist $ana $Haw //]");
    [done|done|done|by intros []|done|].
  iIntros "!>" (𝓥' v tr) "(s & h & a & w & %F)". iApply "HΦ". iFrame.
  iPureIntro. destruct F as (?&?&t&m&?&?&?&?&_).
  do 2 (split; [done|]). by exists t, m.
Qed.

Lemma iwp_read_non_atomic l q v E 𝓥:
  ↑histN ⊆ E →
  {{{ ▷ seen 𝓥 ∗ (▷ l ↦{q} v) 𝓥.(cur) }}}
    !(#l) at 𝓥 @ E
  {{{ 𝓥', RET v at 𝓥'; ⌜𝓥 ⊑ 𝓥'⌝ ∗ seen 𝓥' ∗ (l ↦{q} v) 𝓥'.(cur) }}}.
Proof.
  iIntros (? Φ) "(>seen & >Hp) HΦ". rewrite own_loc_na_eq.
  iDestruct "Hp" as (t m) "[hist [%Hv %Hrel]]".
  iDestruct "hist" as (rsa rsn ws GH ALLOC AR AW (Vna & NA & LeVna))
                      "(hist & ar & aw & na)".
  iApply (iwp_read _ _ {[t := m]} rsn ws NonAtomic _ 𝓥.(cur)
          with "[$seen $hist na aw]"); [done|done|by eauto|done|by iFrame|].
  iNext. iIntros (𝓥' v' tr) "(seen' & hist & na & aw & HL)".
  iDestruct "HL" as %(Ext & ? & t' & m' & [??]%lookup_singleton_Some
                      & Hv' & READ & NA').
  subst t' m'. assert (v = v') as <- by by destruct Hv; inversion Hv'.
  iApply "HΦ". iFrame (Ext) "seen'".
  iExists t, m. rewrite -> Ext in Hrel. iSplit; [|done]. iExists _,_,_.
  iFrame "hist ar aw na". iPureIntro. simpl in NA'.
  split; last split; last split; last split; [done|..|].
  - eapply alloc_local_mono; [done|apply Ext|eauto].
  - by eapply atr_local_mono; [|apply Ext|eauto].
  - by eapply atw_local_mono; [|apply Ext|eauto].
  - eexists. split; first apply (NA' _ NA).
    clear -Ext LeVna. apply cur_mono in Ext. solve_lat.
Qed.

Lemma iwp_read_atomic l q C rs o E Va 𝓥 :
  Relaxed ⊑ o → alloc_local l C 𝓥.(cur) →
  atr_local l rs Va → ↑histN ⊆ E →
  {{{ ▷ seen 𝓥 ∗ ▷ hist l q C ∗ atread l q rs }}}
    Read o #l at 𝓥 @ E
  {{{ 𝓥' v tr, RET v at 𝓥'; seen 𝓥'
        ∗ hist l q C ∗ atread l q (rs ∪ {[tr]})
        ∗ ⌜𝓥 ⊑ 𝓥' ∧ good_hist C
          ∧ ∃ t m, C !! t = Some m
          ∧ memval_val_rel m.(mval) v
          ∧ read_helper 𝓥 o l t tr (default ∅ m.(mrel)) 𝓥'
          ∧ atr_local l (rs ∪ {[tr]}) (Va ⊔ 𝓥'.(cur))⌝ }}}.
Proof.
  iIntros (RLX ALL ATR SUB Φ) "(s & hist & at) Post".
  iApply (iwp_read _ _ _ _ ∅ with "[$s $hist at]");
    [done|by rewrite decide_True|move => ?; by subst o|done|..].
  { rewrite 2!(decide_True _ _ RLX). by iFrame. }
  iIntros "!>" (???) "(s' & hist & at & _ & FACT)".
  rewrite 2!(decide_True _ _ RLX).
  by iApply ("Post" with "[$s' $hist $at $FACT]").
Qed.

Lemma iwp_read_atomic_sc (sco : bool) 𝓢0 l q C rs o E Va 𝓥 :
  Relaxed ⊑ o → alloc_local l C 𝓥.(cur) →
  atr_local l rs Va → (sco → o = SeqCst) → ↑histN ⊆ E →
  {{{ ▷ seen 𝓥 ∗ ▷ hist l q C ∗ atread l q rs ∗
      (if sco then sc_view 𝓢0 else True) }}}
    Read o #l at 𝓥 @ E
  {{{ 𝓥' v tr, RET v at 𝓥'; seen 𝓥'
        ∗ hist l q C ∗ atread l q (rs ∪ {[tr]})
        ∗ ⌜𝓥 ⊑ 𝓥' ∧ good_hist C
          ∧ ∃ t m, C !! t = Some m
          ∧ memval_val_rel m.(mval) v
          ∧ read_helper 𝓥 o l t tr (default ∅ m.(mrel)) 𝓥'
          ∧ atr_local l (rs ∪ {[tr]}) (Va ⊔ 𝓥'.(cur))
          ∧ (sco → 𝓢0 !!w l ⊑ Some t)⌝ }}}.
Proof.
  iIntros (RLX ALL ATR SCO SUB Φ) "(s & hist & at & SC) Post".
  iApply (iwp_read_sc sco 𝓢0 _ _ _ _ ∅ with "[$s $hist at $SC]");
    [done|by rewrite decide_True|move => ?; by subst o|done|done|..].
  { rewrite 2!(decide_True _ _ RLX). by iFrame. }
  iIntros "!>" (???) "(s' & hist & at & _ & FACT)".
  rewrite 2!(decide_True _ _ RLX).
  by iApply ("Post" with "[$s' $hist $at $FACT]").
Qed.

Lemma write_base_reducible l (v : val) o C rs ws σ 𝓥:
  is_byte_val v →
  alloc_local l C 𝓥.(cur) →
  na_local l rs 𝓥.(cur) →
  (o = NonAtomic → ∃ t m, C = {[t := m]}) →
  seen 𝓥 -∗ hist_ctx σ -∗ hist l 1 C -∗ naread l 1 rs -∗ atwrite l 1 ws -∗
  (if decide (Relaxed ⊑ o) then True
   else ∃ rsa, atread l 1 rsa ∗
        ⌜atr_local l rsa 𝓥.(cur) ∧ atw_local l ws 𝓥.(cur)⌝) -∗
  ⌜base_reducible (Write o #l v at 𝓥)%E σ⌝.
Proof.
  iIntros (BYTE ALLOC NA NASGL) "seen Hσ hist na ag at".
  iDestruct (hist_ctx_hist_allocated with "Hσ hist") as %MALLOC.
  iDestruct (hist_ctx_hist_cut with "Hσ hist") as %[Vc [LE [ta [Eqta [? _]]]]].
  iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).
  iDestruct (hist_ctx_naread_eq with "Hσ na") as %Eqna.
  iAssert (⌜o = NonAtomic → ∃ rsa, σ.(na) !!ar l = Some rsa ∧
            σ.(na) !!aw l = Some ws ∧ atr_local l rsa 𝓥.(cur) ∧
            atw_local l ws 𝓥.(cur)⌝)%I as %AT.
  { iIntros (?). subst o. iDestruct "at" as (rst) "(ar & % & %)".
    iDestruct (hist_ctx_atread_eq with "Hσ ar") as %?.
    iDestruct (hist_ctx_atwrite_eq with "Hσ ag") as %?.
    iPureIntro. by do 2 eexists. }
  iPureIntro. subst C. have ALLOC2 := ALLOC.
  destruct ALLOC as [t' [m' [[Eqm' Le']%cell_cut_lookup_Some [_ SEEN]]]].
  destruct (write_base_step l v v o σ 𝓥) as [σ2 [𝓥2 STEP]];
    [done|apply WF|apply WF|exact MALLOC| |by rewrite to_of_val|done|..].
  - do 2 eexists. by rewrite memory_lookup_cell.
  - by rewrite Eqna.
  - specialize (LE l). apply view_sqsubseteq in LE as [LE1 LE2].
    rewrite LE1 Eqta. by etrans; last apply SEEN.
  - move => ISNA. destruct (NASGL ISNA) as [to [mo EqCo]]. split.
    * by eapply (alloc_local_cut_singleton _ _ _  _ _ _ _ Vc ALLOC2).
    * move : ISNA => /AT [? [-> [-> [//]]]].
  - econstructor. do 3 eexists. exact STEP.
Qed.

(* The rule of a store. With [sco] the store is at [SeqCst], its write is
   above what [𝓢0] holds of the cell, and the view of all the threads holds
   the write. *)
Lemma iwp_write_sc (sco : bool) 𝓢0 l (v: val) C Va rs ws o E 𝓥:
  is_byte_val v →
  alloc_local l C 𝓥.(cur) → na_local l rs 𝓥.(cur) →
  (if decide (Relaxed ⊑ o) then atw_local l ws Va else atw_local l ws 𝓥.(cur)) →
  (o = NonAtomic → ∃ t m, C = {[t := m]}) →
  (sco → o = SeqCst) → ↑histN ⊆ E →
  {{{ ▷ seen 𝓥 ∗ ▷ hist l 1 C ∗ naread l 1 rs ∗ atwrite l 1 ws ∗
      (if decide (Relaxed ⊑ o) then True
        else ∃ rsa, atread l 1 rsa ∗ ⌜atr_local l rsa 𝓥.(cur)⌝) ∗
      (if sco then sc_view 𝓢0 else True) }}}
    Write o #l v at 𝓥 @ E
  {{{ 𝓥' C' t, RET #☠ at 𝓥'; seen 𝓥'
        ∗ hist l 1 C' ∗ naread l 1 rs
        ∗ (if decide (Relaxed ⊑ o)
           then atwrite l 1 (ws ∪ {[t]}) ∗
                ⌜atw_local l (ws ∪ {[t]}) (Va ⊔ 𝓥'.(cur))⌝
           else atwrite l 1 ws ∗
                ∃ rsa, atread l 1 rsa ∗ ⌜atr_local l rsa 𝓥'.(cur)⌝)
        ∗ (if sco then ∃ 𝓢', sc_view 𝓢' ∗ ⌜Some t ⊑ 𝓢' !!w l⌝ else True)
        ∗ ⌜𝓥 ⊑ 𝓥' ∧ good_hist C ∧ good_hist C'
            ∧ (sco → 𝓢0 !!w l ⊏ Some t)
            ∧ ∃ m, C' = <[t:= m]> (if (decide (Relaxed ⊑ o)) then C else ∅)
            ∧ C !! t = None ∧ m.(mval) = VVal v
            ∧ (if (decide (Relaxed ⊑ o)) then cell_addins t m C C' else True)
            ∧ 𝓥.(cur) ≠ 𝓥'.(cur)
            ∧ write_helper 𝓥 o l t ∅ m.(mrel) 𝓥'⌝ }}}.
Proof.
  iIntros (BYTE ALLOC NA AT NASGL SCO SUB Φ) "(>seen & >hist & na & aw & ar & SC) HΦ".
  iApply wp_lift_atomic_mem_step_no_fork; first auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime]".
  (* accessing hist_ctx *)
  iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
  iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).
  iDestruct (hist_ctx_sc_view_below with "Hσ SC") as %SCI.
  iDestruct (hist_ctx_hist_good with "Hσ hist") as %WFC.
  iDestruct (hist_ctx_write with "Hσ hist") as "#VS".
  iDestruct (write_base_reducible with "seen Hσ hist na aw [ar]") as %?; [done..| |].
  { case_decide; [done|]. iDestruct "ar" as (rsa) "[? %]". iExists rsa. by iFrame. }
  iMod ("HClose" with "Hσ") as "Hσ".
  (* done accessing hist_ctx *)
  iModIntro. iSplit; [done|].
  iIntros (v2 σ2 efs Hstep) "!> _"; inv_base_step.

  rename select (drf_post _ _ _ _ _) into DRFPost.
  rename select (option positive) into ot.
  rename select (list message) into 𝑚s.
  lazymatch goal with [ X : context[drf_pre _ _ _ _] |- _] => rename X into DRFPre end.

  rename select (sc_pre _ _ _ _) into SCPre.
  rename select (lbl_machine_step _ _ _ _ _ _ _ _ _) into PStep.
  assert (∃ 𝑚, ot = None ∧ 𝑚s = [𝑚]) as [𝑚 [? ?]].
  { inversion_clear DRFPost. by eexists. } subst ot 𝑚s.
  sc_same.
  iDestruct ("VS" $! (mkGB _ _ _) with "[%] aw") as (C' t' [Ext1 Ext2]) "{VS} VS".
  { split; [done|]. split; last split; last split;
        [..|done|split]; [..|by inversion DRFPost|by inversion DRFPost|done].
    assert (DRF: drf_pre σ1.(na) 𝓥 σ1.(mem) (event.Write l v o)).
    { eapply (DRFPre _ _ []); eauto. constructor; [by apply to_of_val|done]. }
    by inversion DRF. }
  (* The stamp of the write is that of the message of the step. *)
  have Eqt' : 𝑚.(mto) = t'.
  { destruct Ext2 as (?&?&?&?&?&?&WH).
    have Eq1 := write_helper_cur_write _ _ _ _ _ _ _ WH.
    inversion PStep. subst.
    rename select (write_step _ _ _ _ _ _ _) into WRITE.
    destruct WRITE as [_ WH2].
    have Eq2 := write_helper_cur_write _ _ _ _ _ _ _ WH2.
    rewrite Eq1 in Eq2. by injection Eq2. }
  (* accessing hist_ctx *)
  iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
  iMod ("VS" with "Hσ hist") as "(Hσ' & hist' & aw & #seen')".
  iDestruct (hist_ctx_hist_good with "Hσ' hist'") as %WFC'.
  iMod (hist_ctx_sc_post_write sco _ _ _ (event.Write l v o) l 𝑚 o 𝓥'
          with "Hσ' seen'") as "[Hσ' SC']"; [done| |done|].
  { destruct Ext2 as (?&?&?&?&?&?&WH).
    by rewrite Eqt' (write_helper_cur_write _ _ _ _ _ _ _ WH). }
  iMod ("HClose" with "Hσ'") as "Hσ".
  iMod (time_interp_step with "Htime") as "Htime".
  (* done accessing hist_ctx *)
  iModIntro. iSplit; [done|]. iFrame "Hσ Htime".
  rewrite Eqt'.
  iApply "HΦ". iFrame "seen' hist' na SC'". iSplitL; last first.
  { iPureIntro. do 3 (split; [done|]). split; [|done].
    intros Hs. eapply strict_trans_r;
      [apply view_sqsubseteq_write, (SCI Hs)|].
    rewrite -Eqt'. apply SCPre; [by apply SCO|]. by apply list_elem_of_singleton. }
  case_decide; iFrame "aw".
  - iPureIntro. destruct Ext2 as (?&?&?&?&?&?&?).
    eapply write_helper_atw_local; eauto.
  - iDestruct "ar" as (?) "[? %]". iExists _. iFrame. iPureIntro.
    by eapply atr_local_mono; [..|apply Ext1|done].
Qed.

Lemma iwp_write l (v: val) C Va rs ws o E 𝓥:
  is_byte_val v →
  alloc_local l C 𝓥.(cur) → na_local l rs 𝓥.(cur) →
  (if decide (Relaxed ⊑ o) then atw_local l ws Va else atw_local l ws 𝓥.(cur)) →
  (o = NonAtomic → ∃ t m, C = {[t := m]}) → ↑histN ⊆ E →
  {{{ ▷ seen 𝓥 ∗ ▷ hist l 1 C ∗ naread l 1 rs ∗ atwrite l 1 ws ∗
      (if decide (Relaxed ⊑ o) then True
        else ∃ rsa, atread l 1 rsa ∗ ⌜atr_local l rsa 𝓥.(cur)⌝) }}}
    Write o #l v at 𝓥 @ E
  {{{ 𝓥' C' t, RET #☠ at 𝓥'; seen 𝓥'
        ∗ hist l 1 C' ∗ naread l 1 rs
        ∗ (if decide (Relaxed ⊑ o)
           then atwrite l 1 (ws ∪ {[t]}) ∗
                ⌜atw_local l (ws ∪ {[t]}) (Va ⊔ 𝓥'.(cur))⌝
           else atwrite l 1 ws ∗
                ∃ rsa, atread l 1 rsa ∗ ⌜atr_local l rsa 𝓥'.(cur)⌝)
        ∗ ⌜𝓥 ⊑ 𝓥' ∧ good_hist C ∧ good_hist C'
            ∧ ∃ m, C' = <[t:= m]> (if (decide (Relaxed ⊑ o)) then C else ∅)
            ∧ C !! t = None ∧ m.(mval) = VVal v
            ∧ (if (decide (Relaxed ⊑ o)) then cell_addins t m C C' else True)
            ∧ 𝓥.(cur) ≠ 𝓥'.(cur)
            ∧ write_helper 𝓥 o l t ∅ m.(mrel) 𝓥'⌝ }}}.
Proof.
  iIntros (BYTE ALLOC NA AT NASGL SUB Φ) "(seen & hist & na & aw & ar) HΦ".
  iApply (iwp_write_sc false ∅ with "[$seen $hist $na $aw $ar //]");
    [done|done|done|done|done|by intros []|done|].
  iIntros "!>" (𝓥' C' t) "(s & h & n & a & _ & %F)". iApply "HΦ". iFrame.
  iPureIntro. destruct F as (?&?&?&_&?). done.
Qed.

Lemma iwp_write_non_atomic l v E 𝓥 :
  is_byte_val v → ↑histN ⊆ E →
  {{{ ▷ seen 𝓥 ∗ (▷ l ↦ ?) 𝓥.(cur) }}} #l <- v at 𝓥 @ E
  {{{ 𝓥', RET #☠ at 𝓥'; ⌜𝓥 ⊑ 𝓥'⌝ ∗ seen 𝓥' ∗ (l ↦ v) 𝓥'.(cur) }}}.
Proof.
  iIntros (? ? Φ) "[>seen >hist] HΦ". rewrite own_loc_eq.
  iDestruct "hist" as (t ?? rsn ws GH AL ARL AWL (Vna & NAL & LeVna)) "(hist & at & aw & na)".
  iApply (iwp_write _ _ _ ∅ with "[$seen $hist $na $aw at]");
    [done|done|by eapply na_local_mono|done..
    |move => _; by do 2 eexists|done|iExists _;by iFrame|].
  iIntros "!>" (𝓥' C' t') "(seen' & hist' & na & [aw ar] & %F)".
  destruct F as (Ext & WF & WF' & m & -> & FRESH & Eqv & ? & ? & WH).
  iDestruct "ar" as (rsa') "(at & %)".
  iApply "HΦ". iFrame (Ext) "seen'". rewrite own_loc_na_eq.
  iExists t', m. iSplit.
  - iExists _,_,_. iFrame.
    iPureIntro; split; last split; last split; last split; [done| |done..| |].
    + exists t', m. rewrite lookup_insert_eq Eqv. do 2 (split; [done|]).
      by eapply write_helper_seen_local.
    + eapply (atw_local_mono _ ws ws); [done|apply Ext|done].
    + eexists; split; [exact NAL|].
      clear -LeVna Ext. apply cur_mono in Ext. solve_lat.
  - rewrite Eqv. iPureIntro. split; [by constructor|by inversion WH].
Qed.

Lemma iwp_write_atomic l (v: val) C Va rs ws o E 𝓥:
  is_byte_val v → Relaxed ⊑ o → alloc_local l C 𝓥.(cur) → na_local l rs 𝓥.(cur) →
  atw_local l ws Va → ↑histN ⊆ E →
  {{{ ▷ seen 𝓥 ∗ ▷ hist l 1 C ∗ naread l 1 rs ∗ atwrite l 1 ws }}}
    Write o #l v at 𝓥 @ E
  {{{ 𝓥' C' t, RET #☠ at 𝓥'; seen 𝓥'
        ∗ hist l 1 C' ∗ naread l 1 rs
        ∗ atwrite l 1 (ws ∪ {[t]})
        ∗ ⌜𝓥 ⊑ 𝓥' ∧ good_hist C ∧ good_hist C'
            ∧ atw_local l (ws ∪ {[t]}) (Va ⊔ 𝓥'.(cur))
            ∧ ∃ m, C' = <[t:= m]> C
            ∧ C !! t = None ∧ m.(mval) = VVal v
            ∧ cell_addins t m C C'
            ∧ 𝓥.(cur) ≠ 𝓥'.(cur)
            ∧ (¬ default ∅ m.(mrel) ⊑ 𝓥.(cur))
            ∧ write_helper 𝓥 o l t ∅ m.(mrel) 𝓥'⌝ }}}.
Proof.
  iIntros (BYTE RLX ALL NA AW SUB Φ) "(>s & >hist & na & aw) Post".
  iApply (iwp_write with "[$s $hist $na $aw]");
    [done|done|done|by rewrite decide_True|by move => ?; subst o|
    done|by rewrite decide_True|..].
  iIntros (𝓥' C' t). rewrite !(decide_True _ _ RLX).
  iIntros "!> (s & hist & na & [aw %] & %F)". iApply "Post". iFrame.
  iPureIntro.
  destruct F as (Ext & WF & WF' & m & EqC & FRESH & Eqv & ADD & NEQ & WH).
  rewrite (decide_True _ _ RLX) in ADD.
  do 4 (split; [done|]). exists m. do 5 (split; [done|]). split; [|done].
  clear -WH RLX. intros LE.
  assert (SL:= write_helper_seen_local_write RLX WH). rewrite /seen_local in SL.
  assert (FR := write_helper_fresh WH).
  apply : (irreflexivity (⊏) (Some t)). eapply strict_trans_r; [|exact FR].
  etrans; [exact SL|]. apply view_sqsubseteq, LE.
Qed.

Lemma iwp_write_atomic_sc (sco : bool) 𝓢0 l (v: val) C Va rs ws o E 𝓥:
  is_byte_val v → Relaxed ⊑ o → alloc_local l C 𝓥.(cur) → na_local l rs 𝓥.(cur) →
  atw_local l ws Va → (sco → o = SeqCst) → ↑histN ⊆ E →
  {{{ ▷ seen 𝓥 ∗ ▷ hist l 1 C ∗ naread l 1 rs ∗ atwrite l 1 ws ∗
      (if sco then sc_view 𝓢0 else True) }}}
    Write o #l v at 𝓥 @ E
  {{{ 𝓥' C' t, RET #☠ at 𝓥'; seen 𝓥'
        ∗ hist l 1 C' ∗ naread l 1 rs
        ∗ atwrite l 1 (ws ∪ {[t]})
        ∗ (if sco then ∃ 𝓢', sc_view 𝓢' ∗ ⌜Some t ⊑ 𝓢' !!w l⌝ else True)
        ∗ ⌜𝓥 ⊑ 𝓥' ∧ good_hist C ∧ good_hist C'
            ∧ atw_local l (ws ∪ {[t]}) (Va ⊔ 𝓥'.(cur))
            ∧ (sco → 𝓢0 !!w l ⊏ Some t)
            ∧ ∃ m, C' = <[t:= m]> C
            ∧ C !! t = None ∧ m.(mval) = VVal v
            ∧ cell_addins t m C C'
            ∧ 𝓥.(cur) ≠ 𝓥'.(cur)
            ∧ (¬ default ∅ m.(mrel) ⊑ 𝓥.(cur))
            ∧ write_helper 𝓥 o l t ∅ m.(mrel) 𝓥'⌝ }}}.
Proof.
  iIntros (BYTE RLX ALL NA AW SCO SUB Φ) "(>s & >hist & na & aw & SC) Post".
  iApply (iwp_write_sc sco 𝓢0 with "[$s $hist $na $aw $SC]");
    [done|done|done|by rewrite decide_True|by move => ?; subst o|done|
    done|by rewrite decide_True|..].
  iIntros (𝓥' C' t). rewrite !(decide_True _ _ RLX).
  iIntros "!> (s & hist & na & [aw %] & SC' & %F)". iApply "Post". iFrame.
  iPureIntro.
  destruct F as (Ext & WF & WF' & SCF & m & EqC & FRESH & Eqv & ADD & NEQ & WH).
  rewrite (decide_True _ _ RLX) in ADD.
  do 5 (split; [done|]). exists m. do 5 (split; [done|]). split; [|done].
  clear -WH RLX. intros LE.
  assert (SL:= write_helper_seen_local_write RLX WH). rewrite /seen_local in SL.
  assert (FR := write_helper_fresh WH).
  apply : (irreflexivity (⊏) (Some t)). eapply strict_trans_r; [|exact FR].
  etrans; [exact SL|]. apply view_sqsubseteq, LE.
Qed.

Lemma cas_base_reducible σ l q C rs vr (vw: val) orf or ow 𝓥
  (BYTE: is_byte_val vw)
  (ORF: Relaxed ⊑ orf) (OR: Relaxed ⊑ or) (OW: Relaxed ⊑ ow)
  (ALLOC: alloc_local l C 𝓥.(cur))
  (NA: na_local l rs 𝓥.(cur))
  (COMP: ∀ t m v, C !! t = Some m → 𝓥.(cur) !!w l ⊑ Some t →
                memval_val_rel m.(mval) v → ∃ vl, v = #vl ∧ lit_comparable vr vl) :
  seen 𝓥 -∗ hist_ctx σ -∗ hist l q C -∗ naread l 1 rs
  -∗ ⌜base_reducible (CAS #l #vr vw orf or ow at 𝓥)%E σ⌝.
Proof.
  iIntros "seen Hσ hist na".
  iDestruct (hist_ctx_hist_allocated with "Hσ hist") as %MALLOC.
  iDestruct (hist_ctx_hist_cut with "Hσ hist") as %(?&LE&ta&Eqta&EqC&?&?&?&?).
  iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).
  iDestruct (hist_ctx_hist_good with "Hσ hist") as %GOOD.
  iDestruct (hist_ctx_naread_eq with "Hσ na") as %Eqna.
  destruct (update_base_step l #vr vw vr vw orf or ow _ _ (global_wf_mem _ WF) HC)
    as [σ2 [𝓥2 [b STEP]]]; [apply WF|apply WF|exact MALLOC| | |by apply to_of_val|..];
    [done..|by rewrite Eqna| | | |].
  - specialize (LE l). apply view_sqsubseteq in LE as [LE1 LE2].
    rewrite LE1 Eqta. subst C. by eapply alloc_local_cut.
  - subst C. destruct ALLOC as (t & m & [? _]%cell_cut_lookup_Some & _).
    eexists _, _. by rewrite memory_lookup_cell.
  - move => t m Eqm LEt.
    destruct ALLOC as [ti [mi [Eqi [Eqvi SLi]]]].
    have LEta: ta ⊑ t.
    { change (Some ta ⊑ Some t). etrans; [|apply LEt]. etrans; [|apply SLi].
      subst C. by apply cell_cut_lookup_Some in Eqi as [_ ?]. }
    have CE: C !! t = Some m.
    { rewrite EqC. apply cell_cut_lookup_Some.
      split; [by rewrite -memory_lookup_cell|done]. }
    destruct m.(mval) as [| |v] eqn:Eqv.
    + destruct (COMP t m #☠ CE LEt) as [vl [[=<-] ?]]; [by rewrite Eqv; constructor|].
      eexists _. split; [|done]. econstructor.
    + exfalso. apply (good_alloc _ GOOD).
      have EqM: cell_max C = Some (t, m) by apply GOOD.
      by rewrite /cell_deallocated EqM.
    + destruct (COMP t m v CE LEt) as [vl [[=->] ?]]; [by rewrite Eqv; constructor|].
      eexists _. split; [|done]. econstructor.
  - iPureIntro. econstructor. do 3 eexists. exact STEP.
Qed.

(* FIXME : this specification is slightly weaker than the best we
   could. Only a fraction of [hist] is needed in the case [vr ≠ v']. *)
(* The rule of a compare-and-exchange. With [sco] its three orders are
   [SeqCst]. Where it fails, the write it reads is not below what [𝓢0] holds
   of the cell. Where it succeeds, its write is above that, and the view of
   all the threads holds the write. *)
Lemma iwp_cas_sc (sco : bool) 𝓢0 l vr vw orf or ow C q
  rsa rsn ws Va Vw E E' Er (El: loc → coPset) 𝓥 Φ
  (BYTE: is_byte_val vw)
  (ORF: Relaxed ⊑ orf) (OR: Relaxed ⊑ or) (OW: Relaxed ⊑ ow)
  (SCO: sco → orf = SeqCst ∧ or = SeqCst ∧ ow = SeqCst)
  (ALL: alloc_local l C 𝓥.(cur))
  (ATR: atr_local l rsa Va)
  (ATW: atw_local l ws Vw)
  (NA: na_local l rsn 𝓥.(cur))
  (COMP: ∀ t m v, C !! t = Some m → 𝓥.(cur) !!w l ⊑ Some t →
                memval_val_rel m.(mval) v → ∃ vl, v = #vl ∧ lit_comparable vr vl)
  (SUB: ↑histN ⊆ E) (SUBr: ↑histN ⊆ Er)  (SUBl: ∀ l', ↑histN ⊆ El l') :
  ▷ seen 𝓥 -∗ ▷ hist l 1 C -∗ atread l q rsa -∗ naread l 1 rsn -∗ atwrite l 1 ws -∗
  (if sco then sc_view 𝓢0 else True) -∗
  (∀ (b: bool) tr v' 𝓥' C' t',
    let t := (t'+1)%positive in
    ⌜good_hist C
        ∧ (sco → if b then 𝓢0 !!w l ⊏ Some t else 𝓢0 !!w l ⊑ Some t')
        ∧ ∃ m' 𝓥x, C !! t' = Some m' ∧ m'.(mval) = VVal #v'
        ∧ 𝓥 ⊑ 𝓥x ∧ 𝓥x ⊑ 𝓥'
        ∧ atr_local l (rsa ∪ {[tr]}) (Va ⊔ 𝓥'.(cur))
        ∧ (  b = false ∧ C' = C ∧ lit_neq vr v'
             ∧ atw_local l ws (Vw ⊔ 𝓥'.(cur))
             ∧ read_helper 𝓥 orf l t' tr (default ∅ m'.(mrel)) 𝓥x
           ∨ b = true
             ∧ read_helper 𝓥 or l t' tr (default ∅ m'.(mrel)) 𝓥x
             ∧ ∃ (m: baseMessage), C' = <[t:= m]> C
             ∧ C !! t = None ∧ m.(mval) = VVal vw
             ∧ m'.(mrel) ⊏ m.(mrel)
             ∧ 𝓥.(cur) !!w l ⊏ Some t ∧ Some t ⊑ 𝓥'.(cur) !!w l
             ∧ default ∅ m'.(mrel) !!w l ⊏ Some t
             ∧ (¬ 𝓥'.(cur) ⊑ default ∅ m'.(mrel))
             ∧ cell_addins t m C C'
             ∧ (if decide (Relaxed = or) then m.(mrel) ⊑ Some 𝓥'.(acq) else True)
             ∧ (if decide (AcqRel = or) then m.(mrel) ⊑ Some 𝓥'.(cur) else True)
             ∧ atw_local l (ws ∪ {[t]}) (Vw ⊔ 𝓥'.(cur))
             ∧ write_helper 𝓥x ow l t (default ∅ m'.(mrel)) m.(mrel) 𝓥')⌝
    -∗ ∃ P, P ∗ (* << support for pointer comparison *)
        (□ match vr , b with
           | LitLoc lr, true =>
             ((P ={E, Er}=∗ (∃ q Cr, hist lr q Cr)) ∧
                    (∀ (l' : loc), ⌜v' = LitLoc l' ∧ l' ≠ lr⌝ -∗ P
                        ={E,E'}=∗ ▷|={E', (El l')}=> ∃ q C', hist l' q C'))
           | _, _ => emp
          end) ∗
    ( ⌜if b then v' = vr else true⌝ -∗
      P -∗
      seen 𝓥' -∗
      hist l 1 C' -∗ atread l q (rsa ∪ {[tr]}) -∗ naread l 1 rsn -∗
      (if b then atwrite l 1 (ws ∪ {[t]}) else atwrite l 1 ws) -∗
      (if sco && b then ∃ 𝓢', sc_view 𝓢' ∗ ⌜Some t ⊑ 𝓢' !!w l⌝ else True) -∗
      ⌜good_hist C'⌝ ={E}[E']▷=∗
      Φ (mkVal #v' 𝓥')))
  -∗ WP CAS #l #vr vw orf or ow at 𝓥 @ E {{ Φ }}.
Proof.
  iIntros ">seen >hist ar na aw SC HΦ".
  iApply wp_lift_atomic_mem_step_no_fork_fupd; first auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime]".
  (* accessing hist_ctx *)
  iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
  iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).
  iDestruct (hist_ctx_sc_view_below with "Hσ SC") as %SCI.
  iDestruct (cas_base_reducible _ _ _ _ _ _ vw orf or
                with "seen Hσ hist na") as %?; [done..|].
  iDestruct (hist_ctx_read with "Hσ hist") as "#VSR".
  iDestruct (hist_ctx_cas with "Hσ hist") as "#VSC".
  iMod ("HClose" with "Hσ") as "Hσ".
  (* done accessing hist_ctx *)
  iModIntro. iSplit; [done|]. iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
  - iClear "VSC".
    rename select (drf_post _ _ _ _ _) into DRFPost.
    rename select (option positive) into ot.
    rename select (list message) into 𝑚s.

    rename select (sc_pre _ _ _ _) into SCPre.
    assert (∃ tr, ot = Some tr ∧ 𝑚s = []) as [tr [? ?]].
    { inversion_clear DRFPost. by eexists. } subst ot 𝑚s.
    sc_same.
    iDestruct ("VSR" $! (mkGB _ _ _) with "[%] [ar]") as "[FACTS VS] {VSR}";
      [done|by rewrite decide_True|..].
    iDestruct "FACTS" as %(Ext & ? & t & m & Eqm & Eqvo & RH & ?).
    iSpecialize ("HΦ" $! false _ _ _ C with "[%]").
    { split; [done|]. split.
      { intros Hs. destruct (SCO Hs) as (-> & _ & _).
        etrans; [apply view_sqsubseteq_write, (SCI Hs)|].
        etrans; [by apply SCPre|].
        by rewrite (read_helper_cur_write _ SeqCst _ _ _ _ _ ltac:(done) RH). }
      do 2 eexists. do 4 (split; [done|]). split; [|left].
      - have ATL:= read_helper_atr_local _ _ _ _ _ _ _ _ _ RH ATR.
        by rewrite decide_True in ATL.
      - repeat split; auto.
        eapply (atw_local_mono _ ws ws); [done| |apply ATW]. by solve_lat. }
    iDestruct "HΦ" as (P) "(P & _ & HΦ)".
    (* accessing hist_ctx *)
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    iMod ("VS" with "Hσ") as "[Hσ' [seen' ar]]". rewrite decide_True; [|done].
    iMod ("HClose" with "Hσ'") as "Hσ".
    iMod (time_interp_step with "Htime") as "Htime".
    iFrame "Hσ Htime".
    (* done accessing hist_ctx *)
    iMod ("HΦ" with "[%//] P seen' hist ar na aw [] [%//]") as "HΦ".
    { by rewrite andb_false_r. }
    iIntros "!> !>". by iMod "HΦ" as "$".
  - iClear "VSR".
    rename select (drf_post _ _ _ _ _) into DRFPost.
    rename select (option positive) into ot.
    rename select (list message) into 𝑚s.
    lazymatch goal with [ X : context[drf_pre _ _ _ _] |- _] => rename X into DRFPre end.

    rename select (sc_pre _ _ _ _) into SCPre.
    assert (∃ tr 𝑚, ot = Some tr ∧ 𝑚s = [𝑚]) as [tr [𝑚 [? ?]]].
    { inversion_clear DRFPost. by do 2 eexists. } subst ot 𝑚s.
    sc_same.
    iDestruct ("VSC" $! (mkGB _ _ _) with "[%] ar aw") as (C') "[FACTS VS] {VSC}".
    { split; [done|]. split; last split; last split;
        [..|done|done|split]; [..|by inversion DRFPost|done].
      eapply (DRFPre _ _ []); eauto. eapply CasSucS; eauto. by apply to_of_val. }
    iDestruct "FACTS" as
      %(GH&t'&m'&𝓥x&Eqm&?&?&Extx&RH&m&?&EQT&?&?&?&SEENt&?&?&?&?&RLX&ACQ&WH).

    lazymatch goal with [ X : context[𝓥x ⊑ ?V] |- _] => rename V into 𝓥' end.

    have ?: atw_local l (ws ∪ {[𝑚.(mto)]}) (Vw ⊔ 𝓥'.(cur)).
    { by eapply write_helper_atw_local; eauto. }
    iSpecialize ("HΦ" with "[%]").
    { split; [done|]. split; last first.
      { do 2 eexists. do 4 (split; [done|]). split; [|right].
        - have ATL:= read_helper_atr_local _ _ _ _ _ _ _ _ _ RH ATR.
          rewrite decide_True in ATL; [|done].
          eapply atr_local_mono; [done|..|apply ATL]. by rewrite Extx.
        - do 2 (split; [done|]). rewrite -EQT. by eexists. }
      intros Hs. destruct (SCO Hs) as (_ & _ & ->).
      eapply strict_trans_r; [apply view_sqsubseteq_write, (SCI Hs)|].
      rewrite -EQT. apply SCPre; [by right|]. by apply list_elem_of_singleton. }
    iDestruct "HΦ" as (P) "(P & HP & HΦ)".
    match goal with
    | H : lit_eq _ _ _ |- _ => inversion H as [| | |lr|lr l2]; clear H
    end.
    1-3: (iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]";
      iMod ("VS" with "Hσ hist") as "(Hσ' & hist' & at' & aw' & #seen')";
      iDestruct (hist_ctx_hist_good with "Hσ' hist'") as %WFC';
      lazymatch type of SCPre with sc_pre _ ?evt _ _ =>
        iMod (hist_ctx_sc_post_write sco _ _ _ evt l 𝑚 ow 𝓥'
                with "Hσ' seen'") as "[Hσ' SC']"; [naive_solver|done|done|]
      end;
      iMod ("HClose" with "Hσ'") as "Hσ";
      iMod (time_interp_step with "Htime") as "Htime";
      iFrame "Hσ Htime"; rewrite EQT;
      iMod ("HΦ" with "[%//] P seen' hist' at' na aw' [SC'] [%//]") as "HΦ";
        [by rewrite andb_true_r|];
      iIntros "!> !>"; by iMod "HΦ" as "$").
    + subst. iClear "HΦ seen".
      rewrite bi.and_elim_l.
      iMod ("HP" with "P") as "Hl". iDestruct "Hl" as (??) "Hl".
      iMod (hist_interp_open _ _ SUBr with "Hσ") as "[Hσ _]".
      match goal with | H : context[cell_deallocated _] |- _ => clear -H end.
      iDestruct (hist_ctx_hist_cut with "Hσ Hl") as %(?&_&?&_&_&_&NDA&NEM&_).
      exfalso. simpl in *. intuition.
    + iClear "HΦ seen".
      case (decide (l2 = lr)) => ?.
      * subst l2.
        rewrite bi.and_elim_l.
        iMod ("HP" with "P") as "Hl". iDestruct "Hl" as (??) "Hl".
        iMod (hist_interp_open _ _ SUBr with "Hσ") as "[Hσ _]".
        match goal with | H : context[cell_deallocated _] |- _ => clear -H end.
        iDestruct (hist_ctx_hist_cut with "Hσ Hl") as %(?&_&?&_&_&_&NDA&NEM&_).
        exfalso. simpl in *. intuition.
      * rewrite bi.and_elim_r.
        iMod ("HP" $! l2 with "[%] P") as "Hl"; [done|].
        iIntros "!> !>". iMod "Hl" as (??) "Hl".
        iMod (hist_interp_open _ _ (SUBl l2) with "Hσ") as "[Hσ _]".
        match goal with | H : context[cell_deallocated _] |- _ => clear -H end.
        iDestruct (hist_ctx_hist_cut with "Hσ Hl") as %(?&_&?&_&_&_&NDA&NEM&_).
        exfalso. intuition.
Qed.

(* FIXME : this specification is slightly weaker than the best we
   could. Only a fraction of [hist] is needed in the case [vr ≠ v']. *)
Lemma iwp_cas l vr vw orf or ow C q
  rsa rsn ws Va Vw E E' Er (El: loc → coPset) 𝓥 Φ
  (BYTE: is_byte_val vw)
  (ORF: Relaxed ⊑ orf) (OR: Relaxed ⊑ or) (OW: Relaxed ⊑ ow)
  (ALL: alloc_local l C 𝓥.(cur))
  (ATR: atr_local l rsa Va)
  (ATW: atw_local l ws Vw)
  (NA: na_local l rsn 𝓥.(cur))
  (COMP: ∀ t m v, C !! t = Some m → 𝓥.(cur) !!w l ⊑ Some t →
                memval_val_rel m.(mval) v → ∃ vl, v = #vl ∧ lit_comparable vr vl)
  (SUB: ↑histN ⊆ E) (SUBr: ↑histN ⊆ Er)  (SUBl: ∀ l', ↑histN ⊆ El l') :
  ▷ seen 𝓥 -∗ ▷ hist l 1 C -∗ atread l q rsa -∗ naread l 1 rsn -∗ atwrite l 1 ws -∗
  (∀ (b: bool) tr v' 𝓥' C' t',
    let t := (t'+1)%positive in
    ⌜good_hist C
        ∧ ∃ m' 𝓥x, C !! t' = Some m' ∧ m'.(mval) = VVal #v'
        ∧ 𝓥 ⊑ 𝓥x ∧ 𝓥x ⊑ 𝓥'
        ∧ atr_local l (rsa ∪ {[tr]}) (Va ⊔ 𝓥'.(cur))
        ∧ (  b = false ∧ C' = C ∧ lit_neq vr v'
             ∧ atw_local l ws (Vw ⊔ 𝓥'.(cur))
             ∧ read_helper 𝓥 orf l t' tr (default ∅ m'.(mrel)) 𝓥x
           ∨ b = true
             ∧ read_helper 𝓥 or l t' tr (default ∅ m'.(mrel)) 𝓥x
             ∧ ∃ (m: baseMessage), C' = <[t:= m]> C
             ∧ C !! t = None ∧ m.(mval) = VVal vw
             ∧ m'.(mrel) ⊏ m.(mrel)
             ∧ 𝓥.(cur) !!w l ⊏ Some t ∧ Some t ⊑ 𝓥'.(cur) !!w l
             ∧ default ∅ m'.(mrel) !!w l ⊏ Some t
             ∧ (¬ 𝓥'.(cur) ⊑ default ∅ m'.(mrel))
             ∧ cell_addins t m C C'
             ∧ (if decide (Relaxed = or) then m.(mrel) ⊑ Some 𝓥'.(acq) else True)
             ∧ (if decide (AcqRel = or) then m.(mrel) ⊑ Some 𝓥'.(cur) else True)
             ∧ atw_local l (ws ∪ {[t]}) (Vw ⊔ 𝓥'.(cur))
             ∧ write_helper 𝓥x ow l t (default ∅ m'.(mrel)) m.(mrel) 𝓥')⌝
    -∗ ∃ P, P ∗ (* << support for pointer comparison *)
        (□ match vr , b with
           | LitLoc lr, true =>
             ((P ={E, Er}=∗ (∃ q Cr, hist lr q Cr)) ∧
                    (∀ (l' : loc), ⌜v' = LitLoc l' ∧ l' ≠ lr⌝ -∗ P
                        ={E,E'}=∗ ▷|={E', (El l')}=> ∃ q C', hist l' q C'))
           | _, _ => emp
          end) ∗
    ( ⌜if b then v' = vr else true⌝ -∗
      P -∗
      seen 𝓥' -∗
      hist l 1 C' -∗ atread l q (rsa ∪ {[tr]}) -∗ naread l 1 rsn -∗
      (if b then atwrite l 1 (ws ∪ {[t]}) else atwrite l 1 ws) -∗
      ⌜good_hist C'⌝ ={E}[E']▷=∗
      Φ (mkVal #v' 𝓥')))
  -∗ WP CAS #l #vr vw orf or ow at 𝓥 @ E {{ Φ }}.
Proof.
  iIntros "seen hist ar na aw HΦ".
  iApply (iwp_cas_sc false ∅ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E' with "seen hist ar na aw [//]");
    [done|done|done|done|by intros []|done..|].
  iIntros (b tr v' 𝓥' C' t' F).
  iDestruct ("HΦ" $! b tr v' 𝓥' C' t' with "[%]") as (P) "(P & HP & HΦ)".
  { destruct F as (?&_&?). done. }
  iExists P. iFrame "P HP". iIntros "H1 P s h ar na aw _ H2".
  iApply ("HΦ" with "H1 P s h ar na aw H2").
Qed.

(** An update in place. It is the case of the CAS that succeeds, with no
    value expected: it reads a write, puts its own right after it, and gives
    the value it read. *)
Lemma rmw_base_reducible σ l q C rs w op (zw : Z) or ow 𝓥
  (OR: Relaxed ⊑ or) (OW: Relaxed ⊑ ow)
  (ALLOC: alloc_local l C 𝓥.(cur))
  (NA: na_local l rs 𝓥.(cur))
  (OP: ∀ z, is_Some (rmw_eval op z zw))
  (BYTE: ∀ zo zn, rmw_reads w zo → rmw_at_eval w op zo zw = Some zn →
     is_byte (LitInt zn))
  (INT: ∀ t m v, C !! t = Some m → 𝓥.(cur) !!w l ⊑ Some t →
                memval_val_rel m.(mval) v → ∃ z : Z, v = #z ∧ rmw_reads w z) :
  seen 𝓥 -∗ hist_ctx σ -∗ hist l q C -∗ naread l 1 rs
  -∗ ⌜base_reducible (RmwAt w op #l #zw or ow at 𝓥)%E σ⌝.
Proof.
  iIntros "seen Hσ hist na".
  iDestruct (hist_ctx_hist_allocated with "Hσ hist") as %MALLOC.
  iDestruct (hist_ctx_hist_cut with "Hσ hist") as %(?&LE&ta&Eqta&EqC&?&?&?&?).
  iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).
  iDestruct (hist_ctx_hist_good with "Hσ hist") as %GOOD.
  iDestruct (hist_ctx_naread_eq with "Hσ na") as %Eqna.
  destruct (rmw_base_step l w op #zw zw or ow σ 𝓥 (global_wf_mem _ WF) HC)
    as [σ2 [𝓥2 [z STEP]]];
    [apply WF|apply WF|exact MALLOC|done|done|done|done|done|done|..].
  - by rewrite Eqna.
  - specialize (LE l). apply view_sqsubseteq in LE as [LE1 LE2].
    rewrite LE1 Eqta. subst C. by eapply alloc_local_cut.
  - subst C. destruct ALLOC as (t & m & [? _]%cell_cut_lookup_Some & _).
    eexists _, _. by rewrite memory_lookup_cell.
  - move => t m Eqm LEt.
    destruct ALLOC as [ti [mi [Eqi [Eqvi SLi]]]].
    have LEta: ta ⊑ t.
    { change (Some ta ⊑ Some t). etrans; [|apply LEt]. etrans; [|apply SLi].
      subst C. by apply cell_cut_lookup_Some in Eqi as [_ ?]. }
    have CE: C !! t = Some m.
    { rewrite EqC. apply cell_cut_lookup_Some.
      split; [by rewrite -memory_lookup_cell|done]. }
    destruct m.(mval) as [| |v] eqn:Eqv.
    + by destruct (INT t m #☠ CE LEt) as [z' [? _]]; [by rewrite Eqv; constructor|].
    + exfalso. apply (good_alloc _ GOOD).
      have EqM: cell_max C = Some (t, m) by apply GOOD.
      by rewrite /cell_deallocated EqM.
    + destruct (INT t m v CE LEt) as [z' [-> ?]]; [by rewrite Eqv; constructor|].
      exists z'. split; [constructor|done].
  - iPureIntro. econstructor. do 3 eexists. exact STEP.
Qed.

(* The rule of an update in place, in either form. With [sco] its two orders
   are [SeqCst], its write is above what [𝓢0] holds of the cell, and the view
   of all the threads holds the write. *)
Lemma iwp_rmw_at_sc (sco : bool) 𝓢0 l w op (zw : Z) or ow C q
  rsa rsn ws Va Vw E E' 𝓥 Φ
  (OR: Relaxed ⊑ or) (OW: Relaxed ⊑ ow)
  (SCO: sco → or = SeqCst ∧ ow = SeqCst)
  (ALL: alloc_local l C 𝓥.(cur))
  (ATR: atr_local l rsa Va)
  (ATW: atw_local l ws Vw)
  (NA: na_local l rsn 𝓥.(cur))
  (OP: ∀ z, is_Some (rmw_eval op z zw))
  (BYTE: ∀ zo zn, rmw_reads w zo → rmw_at_eval w op zo zw = Some zn →
     is_byte (LitInt zn))
  (INT: ∀ t m v, C !! t = Some m → 𝓥.(cur) !!w l ⊑ Some t →
                memval_val_rel m.(mval) v → ∃ z : Z, v = #z ∧ rmw_reads w z)
  (SUB: ↑histN ⊆ E) :
  ▷ seen 𝓥 -∗ ▷ hist l 1 C -∗ atread l q rsa -∗ naread l 1 rsn -∗ atwrite l 1 ws -∗
  (if sco then sc_view 𝓢0 else True) -∗
  (∀ tr (zo zn : Z) 𝓥' C' t',
    let t := (t'+1)%positive in
    ⌜good_hist C ∧ (sco → 𝓢0 !!w l ⊏ Some t)
        ∧ rmw_at_eval w op zo zw = Some zn ∧ rmw_reads w zo
        ∧ ∃ m' 𝓥x, C !! t' = Some m' ∧ m'.(mval) = VVal #zo
        ∧ 𝓥 ⊑ 𝓥x ∧ 𝓥x ⊑ 𝓥'
        ∧ atr_local l (rsa ∪ {[tr]}) (Va ⊔ 𝓥'.(cur))
        ∧ read_helper 𝓥 or l t' tr (default ∅ m'.(mrel)) 𝓥x
        ∧ ∃ (m: baseMessage), C' = <[t:= m]> C
        ∧ C !! t = None ∧ m.(mval) = VVal #zn
        ∧ m'.(mrel) ⊏ m.(mrel)
        ∧ 𝓥.(cur) !!w l ⊏ Some t ∧ Some t ⊑ 𝓥'.(cur) !!w l
        ∧ default ∅ m'.(mrel) !!w l ⊏ Some t
        ∧ (¬ 𝓥'.(cur) ⊑ default ∅ m'.(mrel))
        ∧ cell_addins t m C C'
        ∧ (if decide (Relaxed = or) then m.(mrel) ⊑ Some 𝓥'.(acq) else True)
        ∧ (if decide (AcqRel = or) then m.(mrel) ⊑ Some 𝓥'.(cur) else True)
        ∧ atw_local l (ws ∪ {[t]}) (Vw ⊔ 𝓥'.(cur))
        ∧ write_helper 𝓥x ow l t (default ∅ m'.(mrel)) m.(mrel) 𝓥'⌝ -∗
      seen 𝓥' -∗
      hist l 1 C' -∗ atread l q (rsa ∪ {[tr]}) -∗ naread l 1 rsn -∗
      atwrite l 1 (ws ∪ {[t]}) -∗
      (if sco then ∃ 𝓢', sc_view 𝓢' ∗ ⌜Some t ⊑ 𝓢' !!w l⌝ else True) -∗
      ⌜good_hist C'⌝ ={E}[E']▷=∗
      Φ (mkVal #zo 𝓥'))
  -∗ WP RmwAt w op #l #zw or ow at 𝓥 @ E {{ Φ }}.
Proof.
  iIntros ">seen >hist ar na aw SC HΦ".
  iApply wp_lift_atomic_mem_step_no_fork_fupd; first auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime]".
  (* accessing hist_ctx *)
  iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
  iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).
  iDestruct (hist_ctx_sc_view_below with "Hσ SC") as %SCI.
  iDestruct (rmw_base_reducible _ _ _ _ _ w op zw or ow
                with "seen Hσ hist na") as %?; [done..|].
  iDestruct (hist_ctx_cas with "Hσ hist") as "#VSC".
  iMod ("HClose" with "Hσ") as "Hσ".
  (* done accessing hist_ctx *)
  iModIntro. iSplit; [done|]. iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
  rename select (drf_post _ _ _ _ _) into DRFPost.
  rename select (option positive) into ot.
  rename select (list message) into 𝑚s.
  lazymatch goal with [ X : context[drf_pre _ _ _ _] |- _] => rename X into DRFPre end.

  rename select (sc_pre _ _ _ _) into SCPre.
  assert (∃ tr 𝑚, ot = Some tr ∧ 𝑚s = [𝑚]) as [tr [𝑚 [? ?]]].
  { inversion_clear DRFPost. by do 2 eexists. } subst ot 𝑚s.
  sc_same.
  iDestruct ("VSC" $! (mkGB _ _ _) with "[%] ar aw") as (C') "[FACTS VS] {VSC}".
  { split; [done|]. split; last split; last split;
      [..|done|done|split]; [..|by inversion DRFPost|done].
    eapply (DRFPre _ _ []); eauto. }
  iDestruct "FACTS" as
    %(GH&t'&m'&𝓥x&Eqm&Eqv'&?&Extx&RH&m&?&EQT&?&?&?&SEENt&?&?&?&?&RLX&ACQ&WH).

  lazymatch goal with [ X : context[𝓥x ⊑ ?V] |- _] => rename V into 𝓥' end.

  have ?: atw_local l (ws ∪ {[𝑚.(mto)]}) (Vw ⊔ 𝓥'.(cur)).
  { by eapply write_helper_atw_local; eauto. }
  iSpecialize ("HΦ" with "[%]").
  { split; [done|]. split; last first.
    { split; [done|]. split.
      { have PLN : 𝓥.(cur) !!w l ⊑ Some t' by inversion RH.
        move: (INT t' m') => INT'. rewrite Eqv' in INT'.
        destruct (INT' _ Eqm PLN (memval_val_VVal _)) as (z & Hz & Hr).
        by simplify_eq. }
      do 2 eexists. do 4 (split; [done|]). split.
      - have ATL:= read_helper_atr_local _ _ _ _ _ _ _ _ _ RH ATR.
        rewrite decide_True in ATL; [|done].
        eapply atr_local_mono; [done|..|apply ATL]. by rewrite Extx.
      - split; [done|]. rewrite -EQT. by eexists. }
    intros Hs. destruct (SCO Hs) as (_ & ->).
    eapply strict_trans_r; [apply view_sqsubseteq_write, (SCI Hs)|].
    rewrite -EQT. apply SCPre; [by right|]. by apply list_elem_of_singleton. }
  (* accessing hist_ctx *)
  iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
  iMod ("VS" with "Hσ hist") as "(Hσ' & hist' & at' & aw' & #seen')".
  iDestruct (hist_ctx_hist_good with "Hσ' hist'") as %WFC'.
  lazymatch type of SCPre with sc_pre _ ?evt _ _ =>
    iMod (hist_ctx_sc_post_write sco _ _ _ evt l 𝑚 ow 𝓥'
            with "Hσ' seen'") as "[Hσ' SC']"; [naive_solver|done|done|]
  end.
  iMod ("HClose" with "Hσ'") as "Hσ".
  iMod (time_interp_step with "Htime") as "Htime".
  iFrame "Hσ Htime". rewrite EQT.
  (* done accessing hist_ctx *)
  iMod ("HΦ" with "seen' hist' at' na aw' SC' [%//]") as "HΦ".
  iIntros "!> !>". by iMod "HΦ" as "$".
Qed.

(* The rule of an update in place of a word. *)
Lemma iwp_rmw_sc (sco : bool) 𝓢0 l op (zw : Z) or ow C q
  rsa rsn ws Va Vw E E' 𝓥 Φ
  (OR: Relaxed ⊑ or) (OW: Relaxed ⊑ ow)
  (SCO: sco → or = SeqCst ∧ ow = SeqCst)
  (ALL: alloc_local l C 𝓥.(cur))
  (ATR: atr_local l rsa Va)
  (ATW: atw_local l ws Vw)
  (NA: na_local l rsn 𝓥.(cur))
  (OP: ∀ z, is_Some (rmw_eval op z zw))
  (BYTE: ∀ zo zn, rmw_eval op zo zw = Some zn → 0 ≤ zn < 256)
  (INT: ∀ t m v, C !! t = Some m → 𝓥.(cur) !!w l ⊑ Some t →
                memval_val_rel m.(mval) v → ∃ z : Z, v = #z)
  (SUB: ↑histN ⊆ E) :
  ▷ seen 𝓥 -∗ ▷ hist l 1 C -∗ atread l q rsa -∗ naread l 1 rsn -∗ atwrite l 1 ws -∗
  (if sco then sc_view 𝓢0 else True) -∗
  (∀ tr (zo zn : Z) 𝓥' C' t',
    let t := (t'+1)%positive in
    ⌜good_hist C ∧ (sco → 𝓢0 !!w l ⊏ Some t) ∧ rmw_eval op zo zw = Some zn
        ∧ ∃ m' 𝓥x, C !! t' = Some m' ∧ m'.(mval) = VVal #zo
        ∧ 𝓥 ⊑ 𝓥x ∧ 𝓥x ⊑ 𝓥'
        ∧ atr_local l (rsa ∪ {[tr]}) (Va ⊔ 𝓥'.(cur))
        ∧ read_helper 𝓥 or l t' tr (default ∅ m'.(mrel)) 𝓥x
        ∧ ∃ (m: baseMessage), C' = <[t:= m]> C
        ∧ C !! t = None ∧ m.(mval) = VVal #zn
        ∧ m'.(mrel) ⊏ m.(mrel)
        ∧ 𝓥.(cur) !!w l ⊏ Some t ∧ Some t ⊑ 𝓥'.(cur) !!w l
        ∧ default ∅ m'.(mrel) !!w l ⊏ Some t
        ∧ (¬ 𝓥'.(cur) ⊑ default ∅ m'.(mrel))
        ∧ cell_addins t m C C'
        ∧ (if decide (Relaxed = or) then m.(mrel) ⊑ Some 𝓥'.(acq) else True)
        ∧ (if decide (AcqRel = or) then m.(mrel) ⊑ Some 𝓥'.(cur) else True)
        ∧ atw_local l (ws ∪ {[t]}) (Vw ⊔ 𝓥'.(cur))
        ∧ write_helper 𝓥x ow l t (default ∅ m'.(mrel)) m.(mrel) 𝓥'⌝ -∗
      seen 𝓥' -∗
      hist l 1 C' -∗ atread l q (rsa ∪ {[tr]}) -∗ naread l 1 rsn -∗
      atwrite l 1 (ws ∪ {[t]}) -∗
      (if sco then ∃ 𝓢', sc_view 𝓢' ∗ ⌜Some t ⊑ 𝓢' !!w l⌝ else True) -∗
      ⌜good_hist C'⌝ ={E}[E']▷=∗
      Φ (mkVal #zo 𝓥'))
  -∗ WP Rmw op #l #zw or ow at 𝓥 @ E {{ Φ }}.
Proof.
  iIntros "seen hist ar na aw SC HΦ".
  iApply (iwp_rmw_at_sc sco 𝓢0 _ RmwWord _ _ _ _ _ _ _ _ _ _ _ _ E'
            with "seen hist ar na aw SC"); [done..| | |done|].
  { intros zo zn _ ?. by apply (BYTE zo). }
  { intros t m v ???. destruct (INT t m v) as [z ->]; [done..|]. by exists z. }
  iIntros (tr zo zn 𝓥' C' t' F) "s h ar na aw SC H2".
  iApply ("HΦ" $! tr zo zn 𝓥' C' t' with "[%] s h ar na aw SC H2").
  destruct F as (?&?&?&_&?). done.
Qed.

(* The rule of an update in place of a byte. Every value it may read is a
   number below 256: not a piece, and not poison. It writes the result modulo
   256, and gives the byte it read. *)
Lemma iwp_rmw_byte_sc (sco : bool) 𝓢0 l op (zw : Z) or ow C q
  rsa rsn ws Va Vw E E' 𝓥 Φ
  (OR: Relaxed ⊑ or) (OW: Relaxed ⊑ ow)
  (SCO: sco → or = SeqCst ∧ ow = SeqCst)
  (ALL: alloc_local l C 𝓥.(cur))
  (ATR: atr_local l rsa Va)
  (ATW: atw_local l ws Vw)
  (NA: na_local l rsn 𝓥.(cur))
  (OP: ∀ z, is_Some (rmw_eval op z zw))
  (INT: ∀ t m v, C !! t = Some m → 𝓥.(cur) !!w l ⊑ Some t →
                memval_val_rel m.(mval) v → ∃ z : Z, v = #z ∧ 0 ≤ z < 256)
  (SUB: ↑histN ⊆ E) :
  ▷ seen 𝓥 -∗ ▷ hist l 1 C -∗ atread l q rsa -∗ naread l 1 rsn -∗ atwrite l 1 ws -∗
  (if sco then sc_view 𝓢0 else True) -∗
  (∀ tr (zo zn : Z) 𝓥' C' t',
    let t := (t'+1)%positive in
    ⌜good_hist C ∧ (sco → 𝓢0 !!w l ⊏ Some t)
        ∧ rmw_eval op zo zw = Some zn ∧ 0 ≤ zo < 256
        ∧ ∃ m' 𝓥x, C !! t' = Some m' ∧ m'.(mval) = VVal #zo
        ∧ 𝓥 ⊑ 𝓥x ∧ 𝓥x ⊑ 𝓥'
        ∧ atr_local l (rsa ∪ {[tr]}) (Va ⊔ 𝓥'.(cur))
        ∧ read_helper 𝓥 or l t' tr (default ∅ m'.(mrel)) 𝓥x
        ∧ ∃ (m: baseMessage), C' = <[t:= m]> C
        ∧ C !! t = None ∧ m.(mval) = VVal #(zn `mod` 256)
        ∧ m'.(mrel) ⊏ m.(mrel)
        ∧ 𝓥.(cur) !!w l ⊏ Some t ∧ Some t ⊑ 𝓥'.(cur) !!w l
        ∧ default ∅ m'.(mrel) !!w l ⊏ Some t
        ∧ (¬ 𝓥'.(cur) ⊑ default ∅ m'.(mrel))
        ∧ cell_addins t m C C'
        ∧ (if decide (Relaxed = or) then m.(mrel) ⊑ Some 𝓥'.(acq) else True)
        ∧ (if decide (AcqRel = or) then m.(mrel) ⊑ Some 𝓥'.(cur) else True)
        ∧ atw_local l (ws ∪ {[t]}) (Vw ⊔ 𝓥'.(cur))
        ∧ write_helper 𝓥x ow l t (default ∅ m'.(mrel)) m.(mrel) 𝓥'⌝ -∗
      seen 𝓥' -∗
      hist l 1 C' -∗ atread l q (rsa ∪ {[tr]}) -∗ naread l 1 rsn -∗
      atwrite l 1 (ws ∪ {[t]}) -∗
      (if sco then ∃ 𝓢', sc_view 𝓢' ∗ ⌜Some t ⊑ 𝓢' !!w l⌝ else True) -∗
      ⌜good_hist C'⌝ ={E}[E']▷=∗
      Φ (mkVal #zo 𝓥'))
  -∗ WP RmwB op #l #zw or ow at 𝓥 @ E {{ Φ }}.
Proof.
  iIntros "seen hist ar na aw SC HΦ".
  iApply (iwp_rmw_at_sc sco 𝓢0 _ RmwByte _ _ _ _ _ _ _ _ _ _ _ _ E'
            with "seen hist ar na aw SC"); [done..| |done|done|].
  { intros zo zn _ (z & _ & ->)%rmw_at_eval_byte. apply Z.mod_pos_bound. lia. }
  iIntros (tr zo zn' 𝓥' C' t' F) "s h ar na aw SC H2".
  destruct F as (?&?&(zn & ? & ->)%rmw_at_eval_byte&?&?).
  iApply ("HΦ" $! tr zo zn 𝓥' C' t' with "[%] s h ar na aw SC H2"). done.
Qed.

Lemma iwp_rmw l op (zw : Z) or ow C q
  rsa rsn ws Va Vw E E' 𝓥 Φ
  (OR: Relaxed ⊑ or) (OW: Relaxed ⊑ ow)
  (ALL: alloc_local l C 𝓥.(cur))
  (ATR: atr_local l rsa Va)
  (ATW: atw_local l ws Vw)
  (NA: na_local l rsn 𝓥.(cur))
  (OP: ∀ z, is_Some (rmw_eval op z zw))
  (BYTE: ∀ zo zn, rmw_eval op zo zw = Some zn → 0 ≤ zn < 256)
  (INT: ∀ t m v, C !! t = Some m → 𝓥.(cur) !!w l ⊑ Some t →
                memval_val_rel m.(mval) v → ∃ z : Z, v = #z)
  (SUB: ↑histN ⊆ E) :
  ▷ seen 𝓥 -∗ ▷ hist l 1 C -∗ atread l q rsa -∗ naread l 1 rsn -∗ atwrite l 1 ws -∗
  (∀ tr (zo zn : Z) 𝓥' C' t',
    let t := (t'+1)%positive in
    ⌜good_hist C ∧ rmw_eval op zo zw = Some zn
        ∧ ∃ m' 𝓥x, C !! t' = Some m' ∧ m'.(mval) = VVal #zo
        ∧ 𝓥 ⊑ 𝓥x ∧ 𝓥x ⊑ 𝓥'
        ∧ atr_local l (rsa ∪ {[tr]}) (Va ⊔ 𝓥'.(cur))
        ∧ read_helper 𝓥 or l t' tr (default ∅ m'.(mrel)) 𝓥x
        ∧ ∃ (m: baseMessage), C' = <[t:= m]> C
        ∧ C !! t = None ∧ m.(mval) = VVal #zn
        ∧ m'.(mrel) ⊏ m.(mrel)
        ∧ 𝓥.(cur) !!w l ⊏ Some t ∧ Some t ⊑ 𝓥'.(cur) !!w l
        ∧ default ∅ m'.(mrel) !!w l ⊏ Some t
        ∧ (¬ 𝓥'.(cur) ⊑ default ∅ m'.(mrel))
        ∧ cell_addins t m C C'
        ∧ (if decide (Relaxed = or) then m.(mrel) ⊑ Some 𝓥'.(acq) else True)
        ∧ (if decide (AcqRel = or) then m.(mrel) ⊑ Some 𝓥'.(cur) else True)
        ∧ atw_local l (ws ∪ {[t]}) (Vw ⊔ 𝓥'.(cur))
        ∧ write_helper 𝓥x ow l t (default ∅ m'.(mrel)) m.(mrel) 𝓥'⌝ -∗
      seen 𝓥' -∗
      hist l 1 C' -∗ atread l q (rsa ∪ {[tr]}) -∗ naread l 1 rsn -∗
      atwrite l 1 (ws ∪ {[t]}) -∗
      ⌜good_hist C'⌝ ={E}[E']▷=∗
      Φ (mkVal #zo 𝓥'))
  -∗ WP Rmw op #l #zw or ow at 𝓥 @ E {{ Φ }}.
Proof.
  iIntros "seen hist ar na aw HΦ".
  iApply (iwp_rmw_sc false ∅ _ _ _ _ _ _ _ _ _ _ _ _ _ E' with "seen hist ar na aw [//]");
    [done|done|by intros []|done..|].
  iIntros (tr zo zn 𝓥' C' t' F) "s h ar na aw _ H2".
  iApply ("HΦ" $! tr zo zn 𝓥' C' t' with "[%] s h ar na aw H2").
  destruct F as (?&_&?). done.
Qed.

Lemma iwp_acq_fence E 𝓥 (SUB: ↑histN ⊆ E) :
  {{{ ▷ seen 𝓥 }}}
    FenceAcq at 𝓥 @ E
  {{{ 𝓥', RET #☠ at 𝓥'; seen 𝓥' ∗ ⌜𝓥 ⊑ 𝓥' ∧ 𝓥'.(cur) = 𝓥'.(acq)⌝ }}}.
Proof.
  iIntros (Φ) ">seen HΦ". iApply wp_lift_atomic_mem_step_no_fork; auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime] !>". iSplit.
  - iPureIntro. destruct (acq_fence_base_step σ1 𝓥) as [σ2 [𝓥2 STEP]].
    econstructor. do 3 eexists. exact STEP.
  - iNext. iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
    (* accessing hist_ctx *)
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).

    rename select (drf_post _ _ _ _ _) into DRFPost.
    rename select (lbl_machine_step _ _ _ _ _ _ _ _ _) into PStep.
    rename select (option positive) into ot.
    rename select (list message) into 𝑚s.
    lazymatch goal with [ X : drf_post _ _ _ _ ?V |- _] => rename V into 𝓝' end.
    lazymatch goal with [ X : lbl_machine_step _ _ _ _ _ _ _ ?M ?Ss |- _] =>
      rename M into M'; rename Ss into 𝓢' end.

    assert (ot = None ∧ 𝑚s = [] ∧ 𝓝' = σ1.(na)) as [?[??]].
    { by inversion DRFPost. } subst ot 𝑚s 𝓝'.
    assert (M' = σ1.(mem) ∧ 𝓢' = σ1.(sc)) as []. { by inversion PStep. }
    subst M' 𝓢'.
    iMod (hist_ctx_acq_fence _ _ _ PStep HC with "Hσ") as "(Hσ & ? & ?)".
    rewrite (_: (mkGB σ1.(sc) σ1.(na) σ1.(mem)) = σ1); [|by destruct σ1].
    iMod ("HClose" with "Hσ") as "Hσ".
    iMod (time_interp_step with "Htime") as "Htime".
    (* done accessing hist_ctx *)
    iModIntro; iSplit; [done|]. iFrame "Hσ Htime". iApply "HΦ". by iFrame.
Qed.

Lemma iwp_rel_fence E 𝓥 (SUB: ↑histN ⊆ E) :
  {{{ ▷ seen 𝓥 }}}
    FenceRel at 𝓥 @ E
  {{{ 𝓥', RET #☠ at 𝓥'; seen 𝓥' ∗ ⌜𝓥 ⊑ 𝓥' ∧ 𝓥'.(rel) = 𝓥'.(cur)⌝}}}.
Proof.
  iIntros (Φ) "seen HΦ". iApply wp_lift_atomic_mem_step_no_fork; auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime] !>". iSplit.
  - iPureIntro. destruct (rel_fence_base_step σ1 𝓥) as [σ2 [𝓥2 STEP]].
    econstructor. do 3 eexists. exact STEP.
  - iNext. iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
    (* accessing hist_ctx *)
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).

    rename select (drf_post _ _ _ _ _) into DRFPost.
    rename select (lbl_machine_step _ _ _ _ _ _ _ _ _) into PStep.
    rename select (option positive) into ot.
    rename select (list message) into 𝑚s.
    lazymatch goal with [ X : drf_post _ _ _ _ ?V |- _] => rename V into 𝓝' end.
    lazymatch goal with [ X : lbl_machine_step _ _ _ _ _ _ _ ?M ?Ss |- _] =>
      rename M into M'; rename Ss into 𝓢' end.

    assert (ot = None ∧ 𝑚s = [] ∧ 𝓝' = σ1.(na)) as [?[??]].
    { by inversion DRFPost. } subst ot 𝑚s 𝓝'.
    assert (M' = σ1.(mem)). { by inversion PStep. } subst M'.
    assert (𝓢' = σ1.(sc)). { by inversion PStep. } subst 𝓢'.
    iMod (hist_ctx_rel_fence _ _ _ PStep HC with "Hσ") as "(Hσ & ? & ?)".
    rewrite (_: (mkGB σ1.(sc) σ1.(na) σ1.(mem)) = σ1); [|by destruct σ1].
    iMod ("HClose" with "Hσ") as "Hσ".
    iMod (time_interp_step with "Htime") as "Htime".
    iModIntro; iSplit; [done|]. iFrame "Hσ Htime". iApply "HΦ". by iFrame.
Qed.

Lemma iwp_sc_fence E 𝓥 𝓢 (SUB: ↑histN ⊆ E) :
  {{{ ▷ seen 𝓥 ∗ ▷ sc_view 𝓢 }}}
    FenceSC at 𝓥 @ E
  {{{ 𝓢' 𝓥', RET #☠ at 𝓥';
    seen 𝓥' ∗ sc_view 𝓢' ∗ ⌜𝓥 ⊑ 𝓥' ∧ ∃ 𝓢0, 𝓢 ⊑ 𝓢0 ∧ sc_fence_helper 𝓥 𝓢0 𝓥' 𝓢'⌝}}}.
Proof.
  iIntros (Φ) "[>seen >SC] HΦ". iApply wp_lift_atomic_mem_step_no_fork; auto.
  iIntros (σ1 ? κ κs ?) "[Hσ Htime] !>". iSplit.
  - iPureIntro. destruct (sc_fence_base_step σ1 𝓥) as [σ2 [𝓥2 STEP]].
    econstructor. do 3 eexists. exact STEP.
  - iNext. iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
    (* accessing hist_ctx *)
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).

    rename select (drf_post _ _ _ _ _) into DRFPost.
    rename select (lbl_machine_step _ _ _ _ _ _ _ _ _) into PStep.
    rename select (option positive) into ot.
    rename select (list message) into 𝑚s.
    lazymatch goal with [ X : drf_post _ _ _ _ ?V |- _] => rename V into 𝓝' end.
    lazymatch goal with [ X : lbl_machine_step _ _ _ _ _ _ _ ?M ?Ss |- _] =>
      rename M into M'; rename Ss into 𝓢' end.

    assert (ot = None ∧ 𝑚s = [] ∧ 𝓝' = σ1.(na)) as [?[??]].
    { by inversion DRFPost. } subst ot 𝑚s 𝓝'.
    assert (M' = σ1.(mem)). { by inversion PStep. } subst M'.
    iDestruct (hist_ctx_sc_view_included with "Hσ SC") as %?.
    iMod (hist_ctx_sc_fence _ (mkGB 𝓢' σ1.(na) σ1.(mem)) _ _ _ PStep HC with "[$Hσ $SC]")
      as "(Hσ&?&?&%&_)"; [done|].
    iMod ("HClose" with "Hσ") as "Hσ".
    iMod (time_interp_step with "Htime") as "Htime".
    (* done accessing hist_ctx *)
    iModIntro; iSplit; [done|]. iFrame "Hσ Htime".
    iApply "HΦ". iFrame. iPureIntro. split; [done|]. eexists. split; [done|].
    inversion PStep.
    destruct select (sc_fence_step _ _ _ _).
    by subst.
Qed.

Lemma iwp_sc_fence' E 𝓥 (SUB: ↑histN ⊆ E) :
  {{{ ▷ seen 𝓥 }}}
    FenceSC at 𝓥 @ E
  {{{ 𝓢' 𝓥', RET #☠ at 𝓥';
    seen 𝓥' ∗ sc_view 𝓢' ∗ ⌜𝓥 ⊑ 𝓥' ∧ ∃ 𝓢0, sc_fence_helper 𝓥 𝓢0 𝓥' 𝓢'⌝}}}.
Proof.
  iIntros (Φ) "seen HΦ". iApply wp_lift_atomic_mem_step_no_fork; auto.
  iIntros (σ1 ? κ κs n) "[Hσ Htime] !>". iSplit.
  - iPureIntro. destruct (sc_fence_base_step σ1 𝓥) as [σ2 [𝓥2 STEP]].
    econstructor. do 3 eexists. exact STEP.
  - iNext. iIntros (v2 σ2 efs Hstep) "_"; inv_base_step.
    (* accessing hist_ctx *)
    iMod (hist_interp_open _ _ SUB with "Hσ") as "[Hσ HClose]".
    iDestruct (hist_ctx_seen_wf with "Hσ seen") as %(WF & HC).

    rename select (drf_post _ _ _ _ _) into DRFPost.
    rename select (lbl_machine_step _ _ _ _ _ _ _ _ _) into PStep.
    rename select (option positive) into ot.
    rename select (list message) into 𝑚s.
    lazymatch goal with [ X : drf_post _ _ _ _ ?V |- _] => rename V into 𝓝' end.
    lazymatch goal with [ X : lbl_machine_step _ _ _ _ _ _ _ ?M ?Ss |- _] =>
      rename M into M'; rename Ss into 𝓢' end.

    assert (ot = None ∧ 𝑚s = [] ∧ 𝓝' = σ1.(na)) as [?[??]].
    { by inversion DRFPost. } subst ot 𝑚s 𝓝'.
    assert (M' = σ1.(mem)). { by inversion PStep. } subst M'.
    iMod (hist_ctx_sc_fence' _ (mkGB 𝓢' σ1.(na) σ1.(mem)) _ _ PStep HC with "Hσ")
      as "(Hσ&?&?&%)"; [done|].
    iMod ("HClose" with "Hσ") as "Hσ".
    iMod (time_interp_step with "Htime") as "Htime".
    (* done accessing hist_ctx *)
    iModIntro; iSplit; [done|]. iFrame "Hσ Htime".
    iApply "HΦ". iFrame. iPureIntro. split; [done|]. eexists.
    inversion PStep.
    destruct select (sc_fence_step _ _ _ _).
    by subst.
Qed.

(* TODO: add syscall to the language *)

(** * Prophecies *)

(** A new prophecy: the machine gives a name it has not given, and the logic
    gives the values that the steps to come resolve that name with. *)
Lemma iwp_new_proph E 𝓥 :
  {{{ True }}}
    NewProph at 𝓥 @ E
  {{{ (p : proph_id) pvs, RET #(LitProph p) at 𝓥; proph p pvs }}}.
Proof.
  iIntros (Φ) "_ HΦ". iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros ([σ1 ps xs] ns κ κs nt) "(Hσ & Ht & Hp & Hx & %NUM) !>". iSplit.
  - iPureIntro. destruct (exist_fresh ps) as [p Hp].
    eexists [], _, _, []. by apply (nopro_lang.new_proph_step _ _ _ _ p).
  - iNext. iIntros (e2 σ2 efs Hstep) "_". inv_base_step.
    iMod (proph_map_new_proph with "Hp") as "[Hp Hpr]"; [done|].
    iMod (time_interp_step with "Ht") as "Ht".
    iModIntro. iSplit; [done|]. iFrame (NUM) "Hσ Ht Hp Hx". by iApply "HΦ".
Qed.

(** An instruction of memory under a [Resolve] takes its one step, and the
    prophecy is resolved with the value the instruction gave and with [w]:
    that pair was the first of the values the prophecy held. *)
Lemma iwp_resolve E e (Φ : nopro_lang.val → iProp Σ) (p : proph_id) (w : val)
    pvs 𝓥 :
  atomic_instr e → to_val e = None →
  proph p pvs -∗
  WP e at 𝓥 @ E {{ r, ∀ pvs', ⌜pvs = (nopro_lang.val_val r, w) :: pvs'⌝ -∗
                      proph p pvs' -∗ Φ r }} -∗
  WP Resolve e #(LitProph p) w at 𝓥 @ E {{ Φ }}.
Proof.
  iIntros (Hi He) "Hp WPe".
  rewrite !wp_unfold /wp_pre /= /nopro_lang.to_val /= He /=.
  iIntros (ρ1 ns κ κs nt) "Hσ".
  iMod ("WPe" $! ρ1 ns [] (κ ++ κs) nt with "Hσ") as "[%Hred WPe]". iModIntro.
  iSplit. { iPureIntro. by apply resolve_reducible. }
  iIntros (e2 ρ2 efs Hstep) "Hcred".
  apply resolve_prim_step in Hstep as (v & 𝓥' & -> & -> & Hstep).
  iMod ("WPe" $! _ ρ2 efs with "[//] Hcred") as "WPe".
  iIntros "!> !>". iMod "WPe". iModIntro.
  iApply (step_fupdN_wand with "WPe").
  iIntros ">((Hσ & Ht & Hκ & Hx & %NUM) & WPe & $)".
  iMod (proph_map_resolve_proph p (v, w) κs with "[$Hκ $Hp]")
    as (pvs' ->) "[Hκ Hp]".
  iFrame (NUM) "Hσ Ht Hκ Hx".
  rewrite !wp_unfold /wp_pre /= /nopro_lang.to_val /= to_of_val /=.
  iMod "WPe". iModIntro. by iApply ("WPe" with "[//] Hp").
Qed.

End base_lifting.
