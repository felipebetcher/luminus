(* This file is part of the copy of gpfsl that the model keeps. It was taken
   from gpfsl at the commit 48b7183f, and it is distributed under the BSD
   licence of gpfsl, in theories/gpfsl/LICENSE. The section "The machine" of
   model/README.md says what the model changed. *)
From stdpp Require Export binders strings.
From iris.program_logic Require Export language ectx_language ectxi_language.
From iris.algebra Require Import ofe.

From gpfsl.orc11 Require Export progress.

Require Import iris.prelude.options.

(* Note: We consider that reading uninitialized memory can return poison.
   This is not what Rust does, but LLVM considers that reading
   from undefined memory returns the undef value.

   https://doc.rust-lang.org/std/mem/fn.uninitialized.html#undefined-behavior
*)

(** Locations **)
Notation loc := lblock.

Declare Scope loc_scope.
Bind Scope loc_scope with loc.
Delimit Scope loc_scope with L.
Open Scope loc_scope.

Open Scope Z_scope.

(** The number of an address. The blocks are placed at numbers by a function
    fixed once. A number counts bytes: a cell of this machine is a byte, and
    an allocation is made at the alignment it names. [place b] is the number
    of the cell of block [b] at offset 0. *)
Definition place (b : location.block) : Z := Z.pos b.
Definition addr (l : loc) : Z := place l.1 + l.2.
(* The address of the block of [l] whose number is [a]. *)
Definition with_address (l : loc) (a : Z) : loc := (l.1, a - place l.1).

Lemma place_pos b : 0 < place b.
Proof. rewrite /place. lia. Qed.

Lemma addr_shift l (n : nat) : addr (l >> n) = addr l + n.
Proof. rewrite /addr /shift /=. lia. Qed.

(* Inside one block, two addresses with one number are one address. *)
Lemma addr_inj_block l1 l2 : l1.1 = l2.1 → addr l1 = addr l2 → l1 = l2.
Proof.
  destruct l1 as [b1 o1], l2 as [b2 o2]. rewrite /addr /=.
  intros -> ?. f_equal. lia.
Qed.

Lemma with_address_addr l a : addr (with_address l a) = a.
Proof. rewrite /addr /with_address /=. lia. Qed.

Lemma with_address_block l a : (with_address l a).1 = l.1.
Proof. done. Qed.

Lemma with_address_same l : with_address l (addr l) = l.
Proof. destruct l as [b o]. rewrite /with_address /addr /=. f_equal. lia. Qed.

Lemma with_address_twice l a b :
  with_address (with_address l a) b = with_address l b.
Proof. done. Qed.

(** The name of a prophecy. *)
Definition proph_id := positive.

(** Literals **)
(* [LitPiece l k] is byte [k] of the address [l], lowest first: a byte that
   keeps the block of the address it is a piece of. It is a byte for [k]
   below 8, and no operator gives one with another [k].
   [LitPart l k] is the pieces from 7 down to [k] of [l], joined: what the
   making of an address from its pieces holds between two steps. It is not a
   byte.
   [LitProph p] is the name of the prophecy [p]. It is no number: every step
   treats it as it treats poison, so a program cannot tell a name from
   poison, and a run with its names made poison is a run. *)
Inductive lit :=
  | LitPoison | LitLoc (l : loc) | LitInt (n : Z) | LitPiece (l : loc) (k : nat)
  | LitPart (l : loc) (k : nat) | LitProph (p : proph_id).

Global Instance lit_inhabited : Inhabited lit := populate LitPoison.

(** A byte: a number below 256, a piece of an address, or poison, the byte
    that nothing defined. The name of a prophecy is a byte as poison is:
    every step treats it as poison, so that the name erases to poison. *)
Definition is_byte (b : lit) : Prop :=
  match b with
  | LitPoison | LitProph _ => True
  | LitInt n => 0 ≤ n < 256
  | LitPiece _ k => (k < 8)%nat
  | LitLoc _ | LitPart _ _ => False
  end.

Global Instance is_byte_dec b : Decision (is_byte b).
Proof. destruct b; simpl; apply _. Defined.

(* Byte [k] of a number, lowest first. *)
Definition byte_of (z : Z) (k : nat) : Z := (z `div` 256 ^ k) `mod` 256.

Lemma byte_of_range z k : 0 ≤ byte_of z k < 256.
Proof. rewrite /byte_of. by apply Z.mod_pos_bound. Qed.

(* The number that a byte is: its number, and for a piece that byte of the
   number of its address. Poison is no number. *)
Definition byte_num (b : lit) : option Z :=
  match b with
  | LitInt n => if decide (0 ≤ n < 256) then Some n else None
  | LitPiece l k => if decide (k < 8)%nat then Some (byte_of (addr l) k) else None
  | _ => None
  end.

Lemma byte_num_int n : 0 ≤ n < 256 → byte_num (LitInt n) = Some n.
Proof. intros. by rewrite /= decide_True. Qed.

Lemma byte_num_piece l k :
  (k < 8)%nat → byte_num (LitPiece l k) = Some (byte_of (addr l) k).
Proof. intros. by rewrite /= decide_True. Qed.

Lemma byte_num_is_byte b n : byte_num b = Some n → is_byte b.
Proof. destruct b; simpl; try done; by case_decide. Qed.

Lemma byte_num_range b n : byte_num b = Some n → 0 ≤ n < 256.
Proof.
  destruct b; simpl; try done; case_decide; try done; intros [= <-]; [done|].
  apply byte_of_range.
Qed.

(** Expressions and values. *)

(* [AddrOp] gives the number of an address, and exposes nothing. [NumOp]
   gives the number of a byte. [HighOp] starts the making of an address from
   its bytes, with the highest: of piece 7 of an address it gives the part
   from 7 down to 7, and of the number zero it gives zero. [FreezeOp] gives a
   number for any byte, poison too. [ExposeOp] gives the number of an address
   and exposes it, and [FromExposedOp] gives the exposed address of a number:
   the two read and write the addresses exposed, which the machine keeps
   beside the memory, so their steps are steps of the machine and not of
   memory ([proph_step]). *)
Inductive un_op :=
  | NegOp | MinusUnOp | AddrOp | NumOp | HighOp | FreezeOp
  | ExposeOp | FromExposedOp.

(* [WithAddrOp] gives the address of the same block that has a given number.
   [EqAddrOp] compares the numbers of two addresses.
   [ByteOp] gives byte [k] of a word: of a number, or of an address.
   [JoinIntOp] puts the number of one byte more under a number: it makes a
   number of its bytes, highest first. [JoinRefOp] puts the next piece under
   the part already joined: the pieces from 7 down to 0 of one address make
   that address, and zeros make the zero. It has no step on the bytes of two
   addresses, on a piece out of its place, or on a number that is not zero. *)
Inductive bin_op :=
  | PlusOp | MinusOp | MultOp | ModOp | LeOp | LtOp | EqOp | OffsetOp
  | WithAddrOp | EqAddrOp
  | ByteOp | JoinIntOp | JoinRefOp
  | AndOp | OrOp | XorOp | ShlOp | ShrOp
  | CtpopOp | CtlzOp | CttzOp | BswapOp | BitrevOp.

(* The two forms of an update in place: on a word, and on a byte. *)
Inductive rmw_form := RmwWord | RmwByte.
Global Instance rmw_form_dec_eq : EqDecision rmw_form.
Proof. solve_decision. Defined.

(* The four atomic accesses of several cells at once. *)
Inductive wide_op :=
  | WideLoad (o : memOrder)
  | WideStore (o : memOrder)
  | WideCas (orf or ow : memOrder)
  | WideRmw (op : bin_op) (or ow : memOrder).

Module base.
  (** Base expression language without views *)
  #[warning="-register-all"]
  Inductive expr :=
  (* Basic lambda calculus *)
  | Var (x : string)
  | Rec (f : binder) (xl : list binder) (e : expr)
  | App (e : expr) (el : list expr)
  (* Basic operations *)
  | Lit (l : lit)
  | UnOp (op : un_op) (e: expr)
  | BinOp (op : bin_op) (e1 e2 : expr)
  | NdInt
  | Case (e : expr) (el : list expr)
  (* Concurrency *)
  | Fork (e : expr)
  (* Memory *)
  | Read (o : memOrder) (e : expr)
  | Write (o : memOrder) (e1 e2: expr)
  | CAS (e0 e1 e2 : expr) (orf or ow: memOrder)
  | FenceAcq
  | FenceRel
  | FenceSC
  | Alloc (a : Z) (e : expr)
  | Free (e1 e2 : expr)
  (* An update in place: it reads the cell, writes the result of [op] on what
     it read and [e2], and gives what it read.
     [Rmw] is the form on a word, and [RmwB] the form on a byte. *)
  | RmwAt (w : rmw_form) (op : bin_op) (e1 e2 : expr) (or ow : memOrder)
  (* An atomic access of [k] cells at once from the address [e0]: a load, a
     store of [e1], a compare-and-exchange of [e1] for [e2], or an update in
     place by [e1]. Its operands are values: it is not evaluated in a
     context. *)
  | Wide (k : nat) (w : wide_op) (e0 e1 e2 : expr)
  (* Prophecies. [NewProph] gives the name of a new prophecy. [Resolve e0 e1
     e2] runs the one step of the instruction [e0], and resolves the prophecy
     whose name is [e1] with the value [e0] gives and with [e2]. *)
  | NewProph
  | Resolve (e0 e1 e2 : expr).

  Notation Rmw := (RmwAt RmwWord).
  Notation RmwB := (RmwAt RmwByte).
  Notation LoadN k o e := (Wide k (WideLoad o) e (Lit LitPoison) (Lit LitPoison)).
  Notation StoreN k o e1 e2 := (Wide k (WideStore o) e1 e2 (Lit LitPoison)).
  Notation CasN k e0 e1 e2 orf or ow := (Wide k (WideCas orf or ow) e0 e1 e2).
  Notation RmwN k op e1 e2 or ow := (Wide k (WideRmw op or ow) e1 e2 (Lit LitPoison)).

  Bind Scope expr_scope with expr.
  Delimit Scope expr_scope with E.

  #[global] Arguments Rec _ _ _%_E.
  #[global] Arguments App _%_E _%_E.
  #[global] Arguments UnOp _ _%_E.
  #[global] Arguments BinOp _ _%_E _%_E.
  #[global] Arguments Case _%_E _%_E.
  #[global] Arguments Fork _%_E.
  #[global] Arguments Read _ _%_E.
  #[global] Arguments Write _ _%_E _%_E.
  #[global] Arguments CAS _%_E _%_E _%_E _ _.
  #[global] Arguments Alloc _%_Z _%_E.
  #[global] Arguments Free _%_E _%_E.
  #[global] Arguments RmwAt _ _ _%_E _%_E _ _.
  #[global] Arguments Wide _ _ _%_E _%_E _%_E.
  #[global] Arguments Resolve _%_E _%_E _%_E.

  Fixpoint is_closed (X : list string) (e : expr) : bool :=
    match e with
    | Var x => bool_decide (x ∈ X)
    | Lit _ | NdInt | FenceAcq | FenceRel | FenceSC | NewProph => true
    | Rec f xl e => is_closed (f :b: xl +b+ X) e
    | BinOp _ e1 e2 | Write _ e1 e2 | Free e1 e2 | RmwAt _ _ e1 e2 _ _ =>
      is_closed X e1 && is_closed X e2
    | App e el | Case e el => is_closed X e && forallb (is_closed X) el
    | UnOp _ e | Read _ e | Fork e | Alloc _ e => is_closed X e
    | CAS e0 e1 e2 _ _ _ | Resolve e0 e1 e2 | Wide _ _ e0 e1 e2 =>
      is_closed X e0 && is_closed X e1 && is_closed X e2
    end.

  Class Closed (X : list string) (e : expr) := closed : is_closed X e.
  Global Instance closed_proof_irrel env e : ProofIrrel (Closed env e).
  Proof. rewrite /Closed. apply _. Qed.
  Global Instance closed_decision env e : Decision (Closed env e).
  Proof. rewrite /Closed. apply _. Qed.

  Inductive val :=
  | LitV (l : lit)
  | RecV (f : binder) (xl : list binder) (e : expr) `{Closed (f :b: xl +b+ []) e}.

  Bind Scope val_scope with val.
  Delimit Scope val_scope with V.

  (* A value that a cell holds: a byte. *)
  Definition is_byte_val (v : val) : Prop :=
    match v with LitV b => is_byte b | RecV _ _ _ => False end.

  Definition of_val (v : val) : expr :=
    match v with
    | RecV f x e => Rec f x e
    | LitV l => Lit l
    end.

  Definition to_val (e : expr) : option val :=
    match e with
    | Rec f xl e =>
      if decide (Closed (f :b: xl +b+ []) e) then Some (RecV f xl e) else None
    | Lit l => Some (LitV l)
    | _ => None
    end.

  (** Evaluation contexts *)
  Inductive ectx_item :=
  | UnOpCtx (op : un_op)
  | BinOpLCtx (op : bin_op) (e2 : expr)
  | BinOpRCtx (op : bin_op) (v1 : val)
  | AppLCtx (e2 : list expr)
  | AppRCtx (v : val) (vl : list val) (el : list expr)
  | ReadCtx (o : memOrder)
  | WriteLCtx (o : memOrder) (e2 : expr)
  | WriteRCtx (o : memOrder) (v1 : val)
  | CasLCtx (orf or ow : memOrder) (e1 e2: expr)
  | CasMCtx (orf or ow : memOrder) (v0 : val) (e2 : expr)
  | CasRCtx (orf or ow : memOrder) (v0 : val) (v1 : val)
  | AllocCtx (a : Z)
  | FreeLCtx (e2 : expr)
  | FreeRCtx (v1 : val)
  | CaseCtx (el : list expr)
  | RmwLCtx (w : rmw_form) (op : bin_op) (or ow : memOrder) (e2 : expr)
  | RmwRCtx (w : rmw_form) (op : bin_op) (or ow : memOrder) (v1 : val).
  (* No part of a [Resolve] is evaluated in a context. The instruction under
     it is an instruction already, and takes its one step with the
     [Resolve]; the name and the value it carries are values already. So a
     [Resolve] with its prophecy taken out is its instruction, step for
     step. *)

  Definition fill_item (Ki : ectx_item) (e : expr) : expr :=
    match Ki with
    | UnOpCtx op => UnOp op e
    | BinOpLCtx op e2 => BinOp op e e2
    | BinOpRCtx op v1 => BinOp op (of_val v1) e
    | AppLCtx e2 => App e e2
    | AppRCtx v vl el => App (of_val v) ((of_val <$> vl) ++ e :: el)
    | ReadCtx o => Read o e
    | WriteLCtx o e2 => Write o e e2
    | WriteRCtx o v1 => Write o (of_val v1) e
    | CasLCtx orf or ow e1 e2 => CAS e e1 e2 orf or ow
    | CasMCtx orf or ow v0 e2 => CAS (of_val v0) e e2 orf or ow
    | CasRCtx orf or ow v0 v1 => CAS (of_val v0) (of_val v1) e orf or ow
    | AllocCtx a => Alloc a e
    | FreeLCtx e2 => Free e e2
    | FreeRCtx v1 => Free (of_val v1) e
    | CaseCtx el => Case e el
    | RmwLCtx w op or ow e2 => RmwAt w op e e2 or ow
    | RmwRCtx w op or ow v1 => RmwAt w op (of_val v1) e or ow
    end.

  Definition fill (K : list ectx_item) (e : expr) : expr := foldl (flip fill_item) e K.

  (** Substitution *)
  Fixpoint subst (x : string) (es : expr) (e : expr) : expr :=
    match e with
    | Var y => if bool_decide (y = x) then es else Var y
    | Lit l => Lit l
    | Rec f xl e =>
      Rec f xl $ if bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) then subst x es e else e
    | UnOp op e => UnOp op (subst x es e)
    | BinOp op e1 e2 => BinOp op (subst x es e1) (subst x es e2)
    | NdInt => NdInt
    | App e el => App (subst x es e) (map (subst x es) el)
    | Read o e => Read o (subst x es e)
    | Write o e1 e2 => Write o (subst x es e1) (subst x es e2)
    | CAS e0 e1 e2 orf or ow => CAS (subst x es e0) (subst x es e1) (subst x es e2) orf or ow
    | Case e el => Case (subst x es e) (map (subst x es) el)
    | Fork e => Fork (subst x es e)
    | Alloc a e => Alloc a (subst x es e)
    | Free e1 e2 => Free (subst x es e1) (subst x es e2)
    | RmwAt w op e1 e2 or ow => RmwAt w op (subst x es e1) (subst x es e2) or ow
    | Wide k w e0 e1 e2 => Wide k w (subst x es e0) (subst x es e1) (subst x es e2)
    | NewProph => NewProph
    | Resolve e0 e1 e2 => Resolve (subst x es e0) (subst x es e1) (subst x es e2)
    | FenceAcq => FenceAcq
    | FenceRel => FenceRel
    | FenceSC => FenceSC
    end.

  Definition subst' (mx : binder) (es : expr) : expr → expr :=
    match mx with BNamed x => subst x es | BAnon => id end.

  Fixpoint subst_l (xl : list binder) (esl : list expr) (e : expr) : option expr :=
    match xl, esl with
    | [], [] => Some e
    | x::xl, es::esl => subst' x es <$> subst_l xl esl e
    | _, _ => None
    end.

  Arguments subst_l _%_binder _ _%_E.

  Definition subst_v (xl : list binder) (vsl : vec val (length xl))
                     (e : expr) : expr :=
    Vector.fold_right2 (λ b, subst' b ∘ of_val) e _ (list_to_vec xl) vsl.
  Arguments subst_v _%_binder _ _%_E.

  Lemma subst_v_eq (xl : list binder) (vsl : vec val (length xl)) e :
    Some $ subst_v xl vsl e = subst_l xl (of_val <$> vec_to_list vsl) e.
  Proof.
    revert vsl. induction xl as [|?? IH]=>/= vsl; inv_vec vsl=>//=v vsl. by rewrite -IH.
  Qed.

  (** The stepping relation *)
  (* Be careful to make sure that poison is always stuck when used for anything
     except for reading from or writing to memory! *)

  Definition Z_of_bool (b : bool) : Z :=
    if b then 1 else 0.

  Definition lit_of_bool (b : bool) : lit :=
    LitInt $ Z_of_bool b.

  (* What the operations on the low [n] bits of a word give: how many are
     ones; how many zeros stand above the highest one, and below the lowest
     one, [n] where there is no one; and the digits of [d] bits in the other
     order, of [k] digits. *)
  Fixpoint ctpop_z (n : nat) (z : Z) : Z :=
    match n with
    | O => 0
    | S m => Z.b2z (Z.testbit z 0) + ctpop_z m (Z.shiftr z 1)
    end.

  Fixpoint ctlz_z (n : nat) (z : Z) : Z :=
    match n with
    | O => 0
    | S m => if Z.testbit z (Z.of_nat m) then 0 else 1 + ctlz_z m z
    end.

  Fixpoint cttz_z (n : nat) (z : Z) : Z :=
    match n with
    | O => 0
    | S m => if Z.testbit z 0 then 0 else 1 + cttz_z m (Z.shiftr z 1)
    end.

  Fixpoint reverse_z (d : Z) (k : nat) (z : Z) : Z :=
    match k with
    | O => 0
    | S m =>
        Z.shiftl (Z.land z (Z.ones d)) (d * Z.of_nat m) +
        reverse_z d m (Z.shiftr z d)
    end.

  Inductive un_op_eval : un_op → lit → lit → Prop :=
  | UnOpNeg z :
      un_op_eval NegOp (LitInt z) (lit_of_bool $ bool_decide (z = 0))
  | UnOpMinus z :
      un_op_eval MinusUnOp (LitInt z) (LitInt (-z))
  | UnOpAddr l :
      un_op_eval AddrOp (LitLoc l) (LitInt (addr l))
  | UnOpNum b n :
      byte_num b = Some n → un_op_eval NumOp b (LitInt n)
  | UnOpHighPiece l :
      un_op_eval HighOp (LitPiece l 7) (LitPart l 7)
  | UnOpHighZero :
      un_op_eval HighOp (LitInt 0) (LitInt 0)
  (* [FreezeOp] makes a number of a byte. A number stays, and a piece gives
     that byte of the number of its address. Poison gives any number below
     256: the operator is not a function of its operand. *)
  | UnOpFreezeNum b n :
      byte_num b = Some n → un_op_eval FreezeOp b (LitInt n)
  | UnOpFreezePoison n :
      0 ≤ n < 256 → un_op_eval FreezeOp LitPoison (LitInt n)
  (* The name of a prophecy is frozen as poison is. *)
  | UnOpFreezeProph p n :
      0 ≤ n < 256 → un_op_eval FreezeOp (LitProph p) (LitInt n).

  Notation memory := (@memory loc lblock_loc val).
  Notation event := (@event loc val).

  Implicit Type (M: memory).

  (* Two numbers compare as numbers. A piece is equal to itself: the same
     byte of the same address. A piece against a number or another piece, and
     poison against anything, is not compared: that would take the number of
     an address, which [NumOp] gives and a comparison does not. *)
  Inductive lit_eq M : lit → lit → Prop :=
  (* No refl case for poison *)
  | IntRefl z : lit_eq M (LitInt z) (LitInt z)
  | LocRefl l : lit_eq M (LitLoc l) (LitLoc l)
  | PieceRefl l k : lit_eq M (LitPiece l k) (LitPiece l k)
  (* Comparing unallocated pointers can non-deterministically say they are equal
     even if they are not.  This is the most
     conservative choice that avoids UB (and we cannot use UB as this operation is
     possible in safe Rust).  See
     <https://internals.rust-lang.org/t/comparing-dangling-pointers/3019> for some
     more background. *)
  | LocUnallocL l1 l2 :
      (M !!c l1 = ∅ ∨ cell_deallocated (M !!c l1)) →
      lit_eq M (LitLoc l1) (LitLoc l2)
  | LocUnallocR l1 l2 :
      (M !!c l2 = ∅ ∨ cell_deallocated (M !!c l2)) →
      lit_eq M (LitLoc l1) (LitLoc l2).

  Inductive lit_neq : lit → lit → Prop :=
  | IntNeq z1 z2 :
      z1 ≠ z2 → lit_neq (LitInt z1) (LitInt z2)
  | LocNeq l1 l2 :
      l1 ≠ l2 → lit_neq (LitLoc l1) (LitLoc l2)
  | LocNeqNullR l :
      lit_neq (LitLoc l) (LitInt 0)
  | LocNeqNullL l :
      lit_neq (LitInt 0) (LitLoc l).

  (* Condition for non-UB comparison *)
  Inductive lit_comparable : lit → lit → Prop :=
  | IntComp z1 z2 : lit_comparable (LitInt z1) (LitInt z2)
  | LocComp l1 l2 : lit_comparable (LitLoc l1) (LitLoc l2)
  | LocIntComp l  : lit_comparable (LitLoc l) (LitInt 0)
  | IntLocComp l  : lit_comparable (LitInt 0) (LitLoc l)
  | PieceComp l k : lit_comparable (LitPiece l k) (LitPiece l k).

  Lemma lit_int_comparable M z1 z2 :
    lit_eq M (LitInt z1) (LitInt z2) ∨ lit_neq (LitInt z1) (LitInt z2).
  Proof. destruct (decide (z1 = z2)) as [->|]; [left|right]; by constructor. Qed.
  Lemma lit_loc_comparable M l1 l2 :
    lit_eq M (LitLoc l1) (LitLoc l2) ∨ lit_neq (LitLoc l1) (LitLoc l2).
  Proof. destruct (decide (l1 = l2)) as [->|]; [left|right]; by constructor. Qed.

  Lemma lit_comparable_spec M l1 l2 :
    lit_comparable l1 l2 ↔ lit_eq M l1 l2 ∨ lit_neq l1 l2.
  Proof.
    intros. split=>[|[]]; inversion 1; subst; try by constructor.
    - apply lit_int_comparable.
    - apply lit_loc_comparable.
    - right. constructor.
    - right. constructor.
    - left. constructor.
  Qed.

  (* No reduction for poison *)
  Inductive bin_op_eval M : bin_op → lit → lit → lit → Prop :=
  | BinOpPlus z1 z2 :
      bin_op_eval M PlusOp (LitInt z1) (LitInt z2) (LitInt (z1 + z2))
  | BinOpMinus z1 z2 :
      bin_op_eval M MinusOp (LitInt z1) (LitInt z2) (LitInt (z1 - z2))
  | BinOpMult z1 z2 :
      bin_op_eval M MultOp (LitInt z1) (LitInt z2) (LitInt (z1 * z2))
  | BinOpMod z1 z2 :
      bin_op_eval M ModOp (LitInt z1) (LitInt z2) (LitInt (z1 `mod` z2))
  | BinOpLe z1 z2 :
      bin_op_eval M LeOp (LitInt z1) (LitInt z2) (lit_of_bool $ bool_decide (z1 ≤ z2))
  | BinOpLt z1 z2 :
      bin_op_eval M LtOp (LitInt z1) (LitInt z2) (lit_of_bool $ bool_decide (z1 < z2))
  | BinOpEqTrue l1 l2 :
      lit_eq M l1 l2 → bin_op_eval M EqOp l1 l2 (lit_of_bool true)
  | BinOpEqFalse l1 l2 :
      lit_neq l1 l2 → bin_op_eval M EqOp l1 l2 (lit_of_bool false)
  | BinOpOffset l z :
      bin_op_eval M OffsetOp (LitLoc l) (LitInt z) (LitLoc $ l >> Z.to_nat z)
  | BinOpWithAddr l a :
      bin_op_eval M WithAddrOp (LitLoc l) (LitInt a) (LitLoc $ with_address l a)
  (* The comparison of two addresses is that of their numbers. It does not
     read the memory. *)
  | BinOpEqAddr l1 l2 :
      bin_op_eval M EqAddrOp (LitLoc l1) (LitLoc l2)
                  (lit_of_bool $ bool_decide (addr l1 = addr l2))
  | BinOpByteInt z k :
      0 ≤ k →
      bin_op_eval M ByteOp (LitInt z) (LitInt k)
                  (LitInt (byte_of z (Z.to_nat k)))
  | BinOpByteLoc l k :
      0 ≤ k < 8 →
      bin_op_eval M ByteOp (LitLoc l) (LitInt k) (LitPiece l (Z.to_nat k))
  | BinOpJoinInt z b n :
      byte_num b = Some n →
      bin_op_eval M JoinIntOp (LitInt z) b (LitInt (z * 256 + n))
  | BinOpJoinPiece l k :
      bin_op_eval M JoinRefOp (LitPart l (S (S k))) (LitPiece l (S k))
                  (LitPart l (S k))
  | BinOpJoinLast l :
      bin_op_eval M JoinRefOp (LitPart l 1) (LitPiece l 0) (LitLoc l)
  | BinOpJoinZero :
      bin_op_eval M JoinRefOp (LitInt 0) (LitInt 0) (LitInt 0)
  (* The operations on bits read a word in two's complement, with no
     width: a word below zero has ones all the way up. *)
  | BinOpAnd z1 z2 :
      bin_op_eval M AndOp (LitInt z1) (LitInt z2) (LitInt (Z.land z1 z2))
  | BinOpOr z1 z2 :
      bin_op_eval M OrOp (LitInt z1) (LitInt z2) (LitInt (Z.lor z1 z2))
  | BinOpXor z1 z2 :
      bin_op_eval M XorOp (LitInt z1) (LitInt z2) (LitInt (Z.lxor z1 z2))
  (* A shift has no step by a count below zero. A shift right rounds down,
     so it keeps the sign. *)
  | BinOpShl z k :
      0 ≤ k →
      bin_op_eval M ShlOp (LitInt z) (LitInt k) (LitInt (Z.shiftl z k))
  | BinOpShr z k :
      0 ≤ k →
      bin_op_eval M ShrOp (LitInt z) (LitInt k) (LitInt (Z.shiftr z k))
  (* The counts of the bits of a word and the orders of its bytes and of its
     bits read its low [n] bits, [n] the second operand: LLVM's [ctpop],
     [ctlz] and [cttz] told that zero is no poison, [bswap] and
     [bitreverse], at a width of [n] bits. *)
  | BinOpCtpop z n :
      0 ≤ n →
      bin_op_eval M CtpopOp (LitInt z) (LitInt n) (LitInt (ctpop_z (Z.to_nat n) z))
  | BinOpCtlz z n :
      0 ≤ n →
      bin_op_eval M CtlzOp (LitInt z) (LitInt n) (LitInt (ctlz_z (Z.to_nat n) z))
  | BinOpCttz z n :
      0 ≤ n →
      bin_op_eval M CttzOp (LitInt z) (LitInt n) (LitInt (cttz_z (Z.to_nat n) z))
  | BinOpBswap z n :
      0 ≤ n →
      bin_op_eval M BswapOp (LitInt z) (LitInt n)
                  (LitInt (reverse_z 8 (Z.to_nat (n `div` 8)) z))
  | BinOpBitrev z n :
      0 ≤ n →
      bin_op_eval M BitrevOp (LitInt z) (LitInt n) (LitInt (reverse_z 1 (Z.to_nat n) z)).

  (* What an allocation asks of the address it gives: it is the first cell of
     its block, the alignment [a] divides its number, the block ends below
     [2^64], and no cell that is live has the number of one of its cells. The
     address one past the end of the block is then a number of 64 bits, and
     is not the zero. *)
  Definition alloc_fits M (l : loc) (a : Z) (n : nat) : Prop :=
    l.2 = 0 ∧ (a | addr l) ∧ addr l + n < 2 ^ 64 ∧
    ∀ l', l' ∈ dom M → ¬ cell_deallocated (M !!c l') →
      ∀ i : nat, (i < n)%nat → addr l' ≠ addr (l >> i).

  (* What an update in place writes. It adds, subtracts, or takes the
     bitwise or or and: the four that a processor updates in place (x86's
     [lock xadd], [lock or], [lock and]; Arm's [ldadd], [ldset], [ldclr]).
     No other operator is an instruction here. *)
  Definition rmw_eval (op : bin_op) (z1 z2 : Z) : option Z :=
    match op with
    | PlusOp => Some (z1 + z2)
    | MinusOp => Some (z1 - z2)
    | OrOp => Some (Z.lor z1 z2)
    | AndOp => Some (Z.land z1 z2)
    | _ => None
    end.

  (* What the form of an update reads, and what it writes. On a word it
     reads any number and writes the result, and has a step only where the
     result is a byte. On a byte it reads a number below 256 and writes the
     result modulo 256: it has no step on a piece or on poison, as it has
     none on an address. *)
  Definition rmw_reads (w : rmw_form) (z : Z) : Prop :=
    match w with RmwWord => True | RmwByte => 0 ≤ z < 256 end.

  Definition rmw_at_eval (w : rmw_form) (op : bin_op) (z1 z2 : Z) : option Z :=
    match w with
    | RmwWord => rmw_eval op z1 z2
    | RmwByte => (λ z, z `mod` 256) <$> rmw_eval op z1 z2
    end.

  Lemma rmw_at_eval_byte op z1 z2 zn :
    rmw_at_eval RmwByte op z1 z2 = Some zn ↔
    ∃ z, rmw_eval op z1 z2 = Some z ∧ zn = z `mod` 256.
  Proof.
    rewrite /rmw_at_eval. destruct (rmw_eval op z1 z2) as [z|]; simpl.
    - split; [intros [= <-]; by eexists|by intros (? & [= <-] & ->)].
    - split; [done|by intros (? & ? & _)].
  Qed.

  (* turn AVal to poison *)
  Inductive memval_val_rel : value.val → val → Prop :=
  | memval_val_VVal v : memval_val_rel (VVal v) v
  | memval_val_AVal : memval_val_rel AVal (LitV LitPoison).

  Inductive base_step M 𝓥 : expr → option event → expr → list expr → Prop :=
  | BetaS f xl e e' el:
      Forall (λ ei, is_Some (to_val ei)) el →
      Closed (f :b: xl +b+ []) e →
      subst_l (f::xl) (Rec f xl e :: el) e = Some e' →
      base_step M 𝓥 (App (Rec f xl e) el)
                  None
                  e'
                  []
  | UnOpS op l l' :
      un_op_eval op l l' →
      base_step M 𝓥 (UnOp op (Lit l))
                  None
                  (Lit l')
                  []
  | BinOpS op l1 l2 l' :
      bin_op_eval M op l1 l2 l' →
      base_step M 𝓥 (BinOp op (Lit l1) (Lit l2))
                  None
                  (Lit l')
                  []
  | NdIntS z :
      base_step M 𝓥 NdInt
                  None
                  (Lit (LitInt z))
                  []
  | CaseS i el e :
      0 ≤ i →
      el !! (Z.to_nat i) = Some e →
      base_step M 𝓥 (Case (Lit $ LitInt i) el)
                  None
                  e
                  []
  | ForkS e :
      base_step M 𝓥 (Fork e)
                  None
                  (Lit LitPoison)
                  [e]
  (* An allocation names its alignment, a constant of the instruction, as
     the order of a load is. *)
  | AllocS a n l:
      0 < a → 0 < n →
      alloc_fits M l a (Z.to_nat n) →
      base_step M 𝓥 (Alloc a $ Lit $ LitInt n)
                  (Some $ event.Alloc l (Z.to_pos n))
                  (Lit $ LitLoc l)
                  []
  (* An allocation may give no block, and gives the zero then. It is the
     only step where no block fits. *)
  | AllocFailS a n :
      0 < a → 0 < n →
      base_step M 𝓥 (Alloc a $ Lit $ LitInt n)
                  None
                  (Lit $ LitInt 0)
                  []
  | FreeS n (l : loc) :
      0 < n →
      base_step M 𝓥 (Free (Lit $ LitInt n) (Lit $ LitLoc l))
                  (Some $ Dealloc l (Z.to_pos n))
                  (Lit LitPoison)
                  []
  | ReadS (l : loc) (v: value.val) vr o :
      memval_val_rel v vr →
      base_step M 𝓥 (Read o (Lit $ LitLoc l))
                  (Some $ event.Read l v o)
                  (of_val vr)
                  []
  (* A cell holds a byte: a store, a compare-and-exchange and an update in
     place have a step only where what they write is one. *)
  | WriteS (l : loc) e v o :
      to_val e = Some v → is_byte_val v →
      base_step M 𝓥 (Write o (Lit $ LitLoc l) e)
                  (Some $ event.Write l v o)
                  (Lit LitPoison)
                  []
  | CasFailS (l : loc) e1 lit1 e2 v2 lito orf or ow:
      (* no plain CASes allowed *)
      (* C/Rust CAS takes a pair of success/failure modes, which effectively
        mean 3 access modes:
         - orf for reading in the failure case
         - or and ow for reading and writing, respectively, in the success case
         C11 maintains that orf ⊑ or, but this is dropped in C17. *)
      (* The CAS gives the value it read, in both cases. It succeeded where
         that value is the one expected. *)
      Relaxed ⊑ orf → Relaxed ⊑ or → Relaxed ⊑ ow →
      to_val e1 = Some $ LitV lit1 → to_val e2 = Some $ v2 →
      lit_neq lit1 lito →
      (* all readable values must be comparable *)
      (∀ t m, M !! (l,t) = Some m → 𝓥.(cur) !!w l ⊑ Some t
          → ∃ v, memval_val_rel m.(mval) (LitV v) ∧ lit_comparable lit1 v) →
      base_step M 𝓥 (CAS (Lit $ LitLoc l) e1 e2 orf or ow)
                  (Some $ event.Read l (VVal $ LitV lito) orf)
                  (Lit lito)
                  []
  | CasSucS (l : loc) e1 lit1 e2 v2 lito orf or ow:
      Relaxed ⊑ orf → Relaxed ⊑ or → Relaxed ⊑ ow →
      to_val e1 = Some $ LitV lit1 → to_val e2 = Some v2 → is_byte_val v2 →
      lit_eq M lit1 lito →
      (* all readable values must be comparable *)
      (∀ t m, M !! (l,t) = Some m → 𝓥.(cur) !!w l ⊑ Some t
          → ∃ v, memval_val_rel m.(mval) (LitV v) ∧ lit_comparable lit1 v) →
      base_step M 𝓥 (CAS (Lit $ LitLoc l) e1 e2 orf or ow)
                  (Some $ event.Update l (LitV lito) v2 or ow)
                  (Lit lito)
                  []
  | RmwS (l : loc) w op e2 (z2 zo zn : Z) or ow :
      Relaxed ⊑ or → Relaxed ⊑ ow →
      to_val e2 = Some $ LitV $ LitInt z2 →
      rmw_at_eval w op zo z2 = Some zn → is_byte (LitInt zn) →
      (* all readable values must be integers, of the form of the update *)
      (∀ t m, M !! (l,t) = Some m → 𝓥.(cur) !!w l ⊑ Some t
          → ∃ z : Z, memval_val_rel m.(mval) (LitV $ LitInt z) ∧ rmw_reads w z) →
      base_step M 𝓥 (RmwAt w op (Lit $ LitLoc l) e2 or ow)
                  (Some $ event.Update l (LitV $ LitInt zo) (LitV $ LitInt zn) or ow)
                  (Lit $ LitInt zo)
                  []
  | FAcqS :
      base_step M 𝓥 (FenceAcq)
                  (Some $ Fence AcqRel Relaxed)
                  (Lit LitPoison)
                  []
  | FRelS :
      base_step M 𝓥 (FenceRel)
                  (Some $ Fence Relaxed AcqRel)
                  (Lit LitPoison)
                  []
  | FSCS :
      base_step M 𝓥 (FenceSC)
                  (Some $ Fence SeqCst SeqCst)
                  (Lit LitPoison)
                  []
  .

  (** Basic properties about the language *)

  Lemma to_of_val v : to_val (of_val v) = Some v.
  Proof.
    by induction v; simplify_option_eq; repeat f_equal; try apply (proof_irrel _).
  Qed.

  Lemma of_to_val e v : to_val e = Some v → of_val v = e.
  Proof.
    revert v; induction e; intros v ?; simplify_option_eq; auto with f_equal.
  Qed.

  Global Instance of_val_inj : Inj (=) (=) of_val.
  Proof. by intros ?? Hv; apply (inj Some); rewrite -!to_of_val Hv. Qed.

  Global Instance fill_item_inj Ki : Inj (=) (=) (fill_item Ki).
  Proof. destruct Ki; intros ???; simplify_eq/=; auto with f_equal. Qed.

  Lemma fill_item_val Ki e :
    is_Some (to_val (fill_item Ki e)) → is_Some (to_val e).
  Proof. intros [v ?]. destruct Ki; simplify_option_eq; eauto. Qed.

  Lemma val_stuck M 𝓥 e1 evt e2 efs :
    base_step M 𝓥 e1 evt e2 efs → to_val e1 = None.
  Proof. destruct 1; naive_solver. Qed.

  Lemma base_ctx_step_val M 𝓥 Ki e evt e2 efs :
    base_step M 𝓥 (fill_item Ki e) evt e2 efs → is_Some (to_val e).
  Proof.
    destruct Ki; inversion_clear 1; decompose_Forall_hyps;
    simplify_option_eq; by eauto.
  Qed.

  Lemma list_expr_val_eq_inv vl1 vl2 e1 e2 el1 el2 :
    to_val e1 = None → to_val e2 = None →
    map of_val vl1 ++ e1 :: el1 = map of_val vl2 ++ e2 :: el2 →
    vl1 = vl2 ∧ el1 = el2.
  Proof.
    revert vl2; induction vl1 as [|?? IH1]; intros [|? vl2]; intros H1 H2; inversion 1.
    - done.
    - subst. by rewrite to_of_val in H1.
    - subst. by rewrite to_of_val in H2.
    - destruct (IH1 vl2); auto. split; f_equal; auto. by apply (inj of_val).
  Qed.

  Lemma fill_item_no_val_inj Ki1 Ki2 e1 e2 :
    to_val e1 = None → to_val e2 = None →
    fill_item Ki1 e1 = fill_item Ki2 e2 → Ki1 = Ki2.
  Proof.
    destruct Ki1 as [| | | |v1 vl1 el1| | | | | | | | | | | |],
             Ki2 as [| | | |v2 vl2 el2| | | | | | | | | | | |];
    intros He1 He2 EQ; try discriminate; simplify_eq/=;
      repeat match goal with
      | H : to_val (of_val _) = None |- _ => by rewrite to_of_val in H
      end; auto.
    destruct (list_expr_val_eq_inv vl1 vl2 e1 e2 el1 el2); auto. congruence.
  Qed.

  (* Lemmas we don't get for free because we are not an Iris language. *)
  Lemma as_val_is_Some e :
    (∃ v : base.val, base.of_val v = e) → is_Some (base.to_val e).
  Proof. intros [v <-]. rewrite base.to_of_val. eauto. Qed.

  (** Closed expressions *)
  Lemma is_closed_weaken X Y e : is_closed X e → X ⊆ Y → is_closed Y e.
  Proof.
    revert e X Y. fix FIX 1; intros [] X Y; try naive_solver.
    - naive_solver set_solver.
    - rename select (list expr) into el.
      rewrite !andb_True. intros [He Hel] HXY. split; first by eauto.
      induction el=>/=; naive_solver.
    - rename select (list expr) into el. 
      rewrite !andb_True. intros [He Hel] HXY. split; first by eauto.
      induction el=>/=; naive_solver.
  Qed.

  Lemma is_closed_weaken_nil X e : is_closed [] e → is_closed X e.
  Proof. intros. by apply is_closed_weaken with [], list_subseteq_nil. Qed.

  Lemma is_closed_subst X e x es : is_closed X e → x ∉ X → subst x es e = e.
  Proof.
    revert e X. fix FIX 1; intros [] X; rewrite /= ?bool_decide_spec ?andb_True=> He ?;
      repeat case_bool_decide; simplify_eq/=; f_equal;
      try by intuition eauto with set_solver.
    - rename select (list expr) into el. 
      case He=> _. clear He. induction el=>//=. rewrite andb_True=>?.
      f_equal; intuition eauto with set_solver.
    - rename select (list expr) into el. 
      case He=> _. clear He. induction el=>//=. rewrite andb_True=>?.
      f_equal; intuition eauto with set_solver.
  Qed.

  Lemma is_closed_nil_subst e x es : is_closed [] e → subst x es e = e.
  Proof. intros. apply is_closed_subst with []; set_solver. Qed.

  Lemma is_closed_of_val X v : is_closed X (of_val v).
  Proof. apply is_closed_weaken_nil. induction v; simpl; auto. Qed.

  Lemma subst_is_closed X x es e :
    is_closed X es → is_closed (x::X) e → is_closed X (subst x es e).
  Proof.
    revert e X. fix FIX 1; intros []=>X //=; repeat (case_bool_decide=>//=);
      try naive_solver; rewrite ?andb_True; intros.
    - set_solver.
    - eauto using is_closed_weaken with set_solver.
    - rename select (binder) into f. rename select (list binder) into xl.
      eapply is_closed_weaken; first done.
      destruct (decide (BNamed x = f)), (decide (BNamed x ∈ xl)); set_solver.
    - rename select (list expr) into el. 
      split; first naive_solver. induction el; naive_solver.
    - rename select (list expr) into el. 
      split; first naive_solver. induction el; naive_solver.
  Qed.

  Lemma subst'_is_closed X b es e :
    is_closed X es → is_closed (b:b:X) e → is_closed X (subst' b es e).
  Proof. destruct b; first done. apply subst_is_closed. Qed.

  (** Equality and other typeclass stuff *)
  Global Instance bin_op_dec_eq : EqDecision bin_op.
  Proof. solve_decision. Defined.
  Global Instance bin_op_countable : Countable bin_op.
  Proof.
    refine (inj_countable'
      (λ o, match o with PlusOp => 0 | MinusOp => 1 | MultOp => 2 |
                    LeOp => 3 | LtOp => 4 | EqOp => 5 | OffsetOp => 6 |
                    ModOp => 7 | WithAddrOp => 8 |
                    EqAddrOp => 9 | ByteOp => 10 | JoinIntOp => 11 |
                    JoinRefOp => 12 | AndOp => 13 | OrOp => 14 |
                    XorOp => 15 | ShlOp => 16 | ShrOp => 17 |
                    CtpopOp => 18 | CtlzOp => 19 | CttzOp => 20 |
                    BswapOp => 21 | BitrevOp => 22 end)
      (λ x, match x with 0 => PlusOp | 1 => MinusOp | 2 => MultOp |
                    3 => LeOp | 4 => LtOp | 5 => EqOp | 6 => OffsetOp |
                    7 => ModOp | 8 => WithAddrOp |
                    9 => EqAddrOp | 10 => ByteOp | 11 => JoinIntOp |
                    12 => JoinRefOp | 13 => AndOp | 14 => OrOp |
                    15 => XorOp | 16 => ShlOp | 17 => ShrOp |
                    18 => CtpopOp | 19 => CtlzOp | 20 => CttzOp |
                    21 => BswapOp | _ => BitrevOp end) _);
    by intros [].
  Qed.
  Global Instance wide_op_dec_eq : EqDecision wide_op.
  Proof. solve_decision. Defined.
  Global Instance un_op_dec_eq : EqDecision un_op.
  Proof. solve_decision. Defined.
  Global Instance un_op_countable : Countable un_op.
  Proof.
    refine (inj_countable'
      (λ o, match o with NegOp => 0 | MinusUnOp => 1 | AddrOp => 2 |
                    NumOp => 3 | HighOp => 4 | FreezeOp => 5 |
                    ExposeOp => 6 | FromExposedOp => 7 end)
      (λ x, match x with 0 => NegOp | 1 => MinusUnOp | 2 => AddrOp |
                    3 => NumOp | 4 => HighOp | 5 => FreezeOp |
                    6 => ExposeOp | _ => FromExposedOp end) _);
    by intros [].
  Qed.

  Global Instance lit_dec_eq : EqDecision lit.
  Proof. solve_decision. Defined.
  Global Instance lit_countable : Countable lit.
  Proof.
    refine (inj_countable
      (λ v, match v with
          | LitPoison => inl ()
          | LitLoc l => inr (inl l)
          | LitInt n => inr (inr (inl n))
          | LitPiece l k => inr (inr (inr (inl (l, k))))
          | LitPart l k => inr (inr (inr (inr (inl (l, k)))))
          | LitProph p => inr (inr (inr (inr (inr p))))
          end)
      (λ s, match s with
          | inl () => Some LitPoison
          | inr (inl l) => Some $ LitLoc l
          | inr (inr (inl n)) => Some $ LitInt n
          | inr (inr (inr (inl (l, k)))) => Some $ LitPiece l k
          | inr (inr (inr (inr (inl (l, k))))) => Some $ LitPart l k
          | inr (inr (inr (inr (inr p)))) => Some $ LitProph p
          end) _); by intros [].
  Qed.

  Fixpoint expr_beq (e : expr) (e' : expr) : bool :=
    let fix expr_list_beq el el' :=
      match el, el' with
      | [], [] => true
      | eh::eq, eh'::eq' => expr_beq eh eh' && expr_list_beq eq eq'
      | _, _ => false
      end
    in
    match e, e' with
    | Var x, Var x' => bool_decide (x = x')
    | Lit l, Lit l' => bool_decide (l = l')
    | Rec f xl e, Rec f' xl' e' =>
      bool_decide (f = f') && bool_decide (xl = xl') && expr_beq e e'
    | UnOp op e, UnOp op' e' =>
      bool_decide (op = op') && expr_beq e e'
    | BinOp op e1 e2, BinOp op' e1' e2' =>
      bool_decide (op = op') && expr_beq e1 e1' && expr_beq e2 e2'
    | NdInt, NdInt => true
    | App e el, App e' el' | Case e el, Case e' el' =>
      expr_beq e e' && expr_list_beq el el'
    | Read o e, Read o' e' => bool_decide (o = o') && expr_beq e e'
    | Write o e1 e2, Write o' e1' e2' =>
      bool_decide (o = o') && expr_beq e1 e1' && expr_beq e2 e2'
    | CAS e0 e1 e2 orf or ow, CAS e0' e1' e2' orf' or' ow' =>
      bool_decide (orf = orf') && bool_decide (or = or') && bool_decide (ow = ow') &&
      expr_beq e0 e0' && expr_beq e1 e1' && expr_beq e2 e2'
    | Fork e, Fork e' => expr_beq e e'
    | Alloc a e, Alloc a' e' => bool_decide (a = a') && expr_beq e e'
    | Free e1 e2, Free e1' e2' => expr_beq e1 e1' && expr_beq e2 e2'
    | RmwAt w op e1 e2 or ow, RmwAt w' op' e1' e2' or' ow' =>
      bool_decide (w = w') && bool_decide (op = op') && bool_decide (or = or') && bool_decide (ow = ow') &&
      expr_beq e1 e1' && expr_beq e2 e2'
    | Wide k w e0 e1 e2, Wide k' w' e0' e1' e2' =>
      bool_decide (k = k') && bool_decide (w = w') &&
      expr_beq e0 e0' && expr_beq e1 e1' && expr_beq e2 e2'
    | NewProph, NewProph => true
    | Resolve e0 e1 e2, Resolve e0' e1' e2' =>
      expr_beq e0 e0' && expr_beq e1 e1' && expr_beq e2 e2'
    | FenceAcq, FenceAcq | FenceRel, FenceRel | FenceSC, FenceSC => true
    | _, _ => false
    end.

  Lemma expr_beq_correct (e1 e2 : expr) : expr_beq e1 e2 ↔ e1 = e2.
  Proof.
    revert e1 e2; fix FIX 1;
      intros  [| |? el1| | | | |? el1| | | | | | | | | | | | |]
              [| |? el2| | | | |? el2| | | | | | | | | | | | |]; simpl; try done;
    rewrite ?andb_True ?bool_decide_spec ?FIX;
    try (split; intro; [destruct_and?|split_and?]; congruence).
    - match goal with |- context [?F el1 el2] => assert (F el1 el2 ↔ el1 = el2) end.
      { revert el2. induction el1 as [|el1h el1q]; intros []; try done.
        specialize (FIX el1h). naive_solver. }
      clear FIX. naive_solver.
    - match goal with |- context [?F el1 el2] => assert (F el1 el2 ↔ el1 = el2) end.
      { revert el2. induction el1 as [|el1h el1q]; intros []; try done.
        specialize (FIX el1h). naive_solver. }
      clear FIX. naive_solver.
  Qed.

  Global Instance expr_inhabited : Inhabited expr := populate (Lit LitPoison).
  Global Instance expr_dec_eq : EqDecision expr.
  Proof.
    refine (λ e1 e2, cast_if (decide (expr_beq e1 e2))); by rewrite -expr_beq_correct.
  Defined.

  Global Instance expr_countable : Countable expr.
  Proof.
    refine (inj_countable'
      (fix go e := match e with
       | Var x => GenNode 0 [GenLeaf $ inl $ inl $ inl x]
       | Rec f xl e => GenNode 1 [GenLeaf $ inl $ inl $ inr f;
                                  GenLeaf $ inl $ inr $ inl xl; go e]
       | App e el => GenNode 2 (go e :: (go <$> el))
       | Lit l => GenNode 3 [GenLeaf $ inl $ inr $ inr l]
       | UnOp op e => GenNode 4 [GenLeaf $ inr $ inl $ inl op; go e]
       | BinOp op e1 e2 => GenNode 5 [GenLeaf $ inr $ inl $ inr op; go e1; go e2]
       | Case e el => GenNode 6 (go e :: (go <$> el))
       | Fork e => GenNode 7 [go e]
       | Read o e => GenNode 8 [GenLeaf $ inr $ inr o; go e]
       | Write o e1 e2 => GenNode 9 [GenLeaf $ inr $ inr o; go e1; go e2]
       | CAS e0 e1 e2 orf or ow =>
         GenNode 10 [go e0; go e1; go e2; GenLeaf $ inr $ inr orf;
                                          GenLeaf $ inr $ inr or;
                                          GenLeaf $ inr $ inr ow]
       | FenceAcq => GenNode 11 []
       | FenceRel => GenNode 12 []
       | FenceSC => GenNode 13 []
       | Alloc a e => GenNode 14 [GenLeaf $ inl $ inr $ inr (LitInt a); go e]
       | Free e1 e2 => GenNode 15 [go e1; go e2]
       | NdInt => GenNode 16 []
       | RmwAt w op e1 e2 or ow =>
         GenNode (match w with RmwWord => 17 | RmwByte => 20 end)
                    [GenLeaf $ inr $ inl $ inr op; go e1; go e2;
                     GenLeaf $ inr $ inr or; GenLeaf $ inr $ inr ow]
       | NewProph => GenNode 18 []
       | Resolve e0 e1 e2 => GenNode 19 [go e0; go e1; go e2]
       | Wide k (WideLoad o) e0 e1 e2 =>
         GenNode 21 [GenLeaf $ inl $ inr $ inr (LitInt (Z.of_nat k));
                     GenLeaf $ inr $ inr o; go e0; go e1; go e2]
       | Wide k (WideStore o) e0 e1 e2 =>
         GenNode 22 [GenLeaf $ inl $ inr $ inr (LitInt (Z.of_nat k));
                     GenLeaf $ inr $ inr o; go e0; go e1; go e2]
       | Wide k (WideCas orf or ow) e0 e1 e2 =>
         GenNode 23 [GenLeaf $ inl $ inr $ inr (LitInt (Z.of_nat k));
                     GenLeaf $ inr $ inr orf; GenLeaf $ inr $ inr or;
                     GenLeaf $ inr $ inr ow; go e0; go e1; go e2]
       | Wide k (WideRmw op or ow) e0 e1 e2 =>
         GenNode 24 [GenLeaf $ inl $ inr $ inr (LitInt (Z.of_nat k));
                     GenLeaf $ inr $ inl $ inr op; GenLeaf $ inr $ inr or;
                     GenLeaf $ inr $ inr ow; go e0; go e1; go e2]
       end)
      (fix go t := match t with
       | GenNode 0 [GenLeaf (inl (inl (inl x)))] => Var x
       | GenNode 1 [GenLeaf (inl (inl (inr f)));
                    GenLeaf (inl (inr (inl xl))); e] => Rec f xl (go e)
       | GenNode 2 (e :: el) => App (go e) (go <$> el)
       | GenNode 3 [GenLeaf (inl (inr (inr l)))] => Lit l
       | GenNode 4 [GenLeaf (inr (inl (inl op))); e] => UnOp op (go e)
       | GenNode 5 [GenLeaf (inr (inl (inr op))); e1; e2] => BinOp op (go e1) (go e2)
       | GenNode 6 (e :: el) => Case (go e) (go <$> el)
       | GenNode 7 [e] => Fork (go e)
       | GenNode 8 [GenLeaf (inr (inr o)); e] => Read o (go e)
       | GenNode 9 [GenLeaf (inr (inr o)); e1; e2] => Write o (go e1) (go e2)
       | GenNode 10 [e0; e1; e2; GenLeaf (inr (inr orf));
                     GenLeaf (inr (inr or)); GenLeaf (inr (inr ow))] =>
         CAS (go e0) (go e1) (go e2) orf or ow
       | GenNode 11 [] => FenceAcq
       | GenNode 12 [] => FenceRel
       | GenNode 13 [] => FenceSC
       | GenNode 14 [GenLeaf (inl (inr (inr (LitInt a)))); e] => Alloc a (go e)
       | GenNode 15 [e1; e2] => Free (go e1) (go e2)
       | GenNode 16 [] => NdInt
       | GenNode 17 [GenLeaf (inr (inl (inr op))); e1; e2;
                     GenLeaf (inr (inr or)); GenLeaf (inr (inr ow))] =>
         Rmw op (go e1) (go e2) or ow
       | GenNode 20 [GenLeaf (inr (inl (inr op))); e1; e2;
                     GenLeaf (inr (inr or)); GenLeaf (inr (inr ow))] =>
         RmwB op (go e1) (go e2) or ow
       | GenNode 18 [] => NewProph
       | GenNode 19 [e0; e1; e2] => Resolve (go e0) (go e1) (go e2)
       | GenNode 21 [GenLeaf (inl (inr (inr (LitInt k)))); GenLeaf (inr (inr o));
                     e0; e1; e2] =>
         Wide (Z.to_nat k) (WideLoad o) (go e0) (go e1) (go e2)
       | GenNode 22 [GenLeaf (inl (inr (inr (LitInt k)))); GenLeaf (inr (inr o));
                     e0; e1; e2] =>
         Wide (Z.to_nat k) (WideStore o) (go e0) (go e1) (go e2)
       | GenNode 23 [GenLeaf (inl (inr (inr (LitInt k)))); GenLeaf (inr (inr orf));
                     GenLeaf (inr (inr or)); GenLeaf (inr (inr ow)); e0; e1; e2] =>
         Wide (Z.to_nat k) (WideCas orf or ow) (go e0) (go e1) (go e2)
       | GenNode 24 [GenLeaf (inl (inr (inr (LitInt k)))); GenLeaf (inr (inl (inr op)));
                     GenLeaf (inr (inr or)); GenLeaf (inr (inr ow)); e0; e1; e2] =>
         Wide (Z.to_nat k) (WideRmw op or ow) (go e0) (go e1) (go e2)
       | _ => Lit LitPoison
       end) _).
    fix FIX 1. intros []; try (rename select rmw_form into w; destruct w);
      try (rename select wide_op into w; destruct w);
      f_equal=>//; try apply Nat2Z.id; revert select (list expr); clear -FIX.
    - fix FIX_INNER 1. intros []; [done|]. by f_equal/=.
    - fix FIX_INNER 1. intros []; [done|]. by f_equal/=.
  Qed.

  Global Instance val_inhabited : Inhabited val := populate (LitV LitPoison).
  Global Instance val_dec_eq : EqDecision val.
  Proof.
    refine (λ v1 v2, cast_if (decide (of_val v1 = of_val v2))); abstract naive_solver.
  Defined.
  Global Instance val_countable : Countable val.
  Proof.
    refine (inj_countable
      (λ v, match v with LitV l => inl l | RecV f xl e => inr (f, xl, e) end)
      (λ x, match x with inl l => Some $ LitV l | inr (f, xl, e) =>
            match decide _ with left C => Some $ @RecV f xl e C | _ => None end end) _).
    intros [] =>//. by rewrite decide_True_pi.
  Qed.

  Canonical Structure valO := leibnizO val.
  Canonical Structure exprO := leibnizO expr.

  Class IntoVal (e : expr) (v : val) :=
    into_val : of_val v = e.
  Class AsVal (e : expr) := as_val : ∃ v, of_val v = e.
  Global Instance as_vals_of_val vs : TCForall AsVal (of_val <$> vs).
  Proof.
    apply TCForall_Forall, Forall_fmap, Forall_true=> v.
    rewrite /AsVal /=; eauto.
  Qed.

  (* An instruction of memory that is one step. *)
  Definition atomic_instr (e : expr) : Prop :=
    match e with
    | Read NonAtomic _ | Write NonAtomic _ _  => False
    | Read _ e | Alloc _ e => is_Some (to_val e)
    | Write _ e1 e2 | Free e1 e2 | RmwAt _ _ e1 e2 _ _ =>
      is_Some (to_val e1) ∧ is_Some (to_val e2)
    | CAS e0 e1 e2 _ _ _ | Wide _ _ e0 e1 e2 =>
      is_Some (to_val e0) ∧ is_Some (to_val e1) ∧ is_Some (to_val e2)
    | Fork _ | FenceRel | FenceAcq | FenceSC => True
    (* A step that touches neither the memory nor a view: the step that a
       [Resolve] of a value the program computed stands on. *)
    | NdInt => True
    | _ => False
    end.

  (* One step: an instruction of memory, a new prophecy, an instruction of
     memory under a [Resolve], or an operator on the addresses exposed. *)
  Class Atomic (e : expr) := atomic :
    match e with
    | NewProph => True
    | UnOp ExposeOp e | UnOp FromExposedOp e => is_Some (to_val e)
    | Resolve e0 e1 e2 =>
      atomic_instr e0 ∧ is_Some (to_val e1) ∧ is_Some (to_val e2)
    | _ => atomic_instr e
    end.

End base.

Export base.

#[global] Instance atomic_read_atomic o l :
  TCOr (TCEq o Relaxed) (TCEq o AcqRel) ->
  Atomic (Read o (Lit (LitLoc l))).
Proof. intros [->| ->]; simpl; by eauto. Qed.

#[global] Instance atomic_write_atomic o l v :
  TCOr (TCEq o Relaxed) (TCEq o AcqRel) ->
  Atomic (Write o (Lit (LitLoc l)) (of_val v)).
Proof. intros [->| ->]; split; eauto using to_of_val. Qed.

(* Some coercions for expresions *)
Coercion lit_of_bool : bool >-> lit.
Coercion LitInt : Z >-> lit.
Coercion LitLoc : loc >-> lit.

(** The state *)
Notation baseMessage := (@baseMessage loc lblock_loc val).
Notation cell := (gmap time baseMessage).
Notation message := (@message loc lblock_loc val).
Notation view := (@view loc lblock_loc).
Notation threadView := (@threadView loc lblock_loc).
Notation view_Lat := (@view_Lat loc lblock_loc).
Notation tview_Lat := (@tview_Lat loc lblock_loc).

Definition state := @global loc lblock_loc val.

(** Prophecies. The program holds the name of a prophecy as the literal
    [LitProph]. A step that resolves one is seen from outside as the name
    with the two values it was resolved with. The machine keeps the names it
    gave. *)
Definition observation : Type := proph_id * (val * val).
(* The coercion goes to the record of ORC11 and not to its name [state]: a
   coercion is found by the head of the type that is expected. The machine
   also keeps the addresses it exposed: [ExposeOp] adds one, and
   [FromExposedOp] reads them. *)
Record pstate := mkPState {
  pst :> @global loc lblock_loc val;
  used_proph : gset proph_id;
  exposed : gset loc
}.

Implicit Type (σ : state) (M: memory) (C: cell).

Global Instance state_Inhabited : Inhabited state.
Proof. do 2!econstructor; exact: inhabitant. Qed.
Global Instance pstate_Inhabited : Inhabited pstate.
Proof. econstructor. exact (mkPState inhabitant ∅ ∅). Qed.

Canonical Structure stateO := leibnizO state.

(** A cell is live where it was allocated and not freed. A freed cell stays
    in the memory, and its number may be given again to a later
    allocation. *)
Definition live (M : memory) (l : loc) : Prop :=
  M !!c l ≠ ∅ ∧ ¬ cell_deallocated (M !!c l).

(** Accesses at [SeqCst]. The memory keeps one view for all the threads,
    [sc]. A store or an update whose write is at [SeqCst] puts the stamp of
    its write there. A load at [SeqCst] reads no write below what that view
    holds of the cell, and a store or an update at [SeqCst] writes above it.
    So a load at [SeqCst] reads the last write at [SeqCst] of the cell, or a
    write after it. *)
Definition sc_write_view (l : loc) (𝑚s : list message) (𝓢 : view) : view :=
  foldr (λ 𝑚 V, V ⊔ {[l := [{ 𝑚.(mto), ∅, ∅, ∅ }] ]}) 𝓢 𝑚s.

(* What the step asks of an access at [SeqCst]. [𝓥'] is the view of the
   thread after the access and [𝑚s] the writes of the access. *)
Definition sc_pre (𝓢 : view) (evt : event) (𝓥' : threadView)
    (𝑚s : list message) : Prop :=
  match evt with
  | event.Read l _ o => o = SeqCst → 𝓢 !!w l ⊑ 𝓥'.(cur) !!w l
  | event.Write l _ o =>
      o = SeqCst → ∀ 𝑚, 𝑚 ∈ 𝑚s → 𝓢 !!w l ⊏ Some 𝑚.(mto)
  | event.Update l _ _ or ow =>
      or = SeqCst ∨ ow = SeqCst → ∀ 𝑚, 𝑚 ∈ 𝑚s → 𝓢 !!w l ⊏ Some 𝑚.(mto)
  | _ => True
  end.

(* The view of all the threads after an access. *)
Definition sc_post (𝓢 : view) (evt : event) (𝑚s : list message) : view :=
  match evt with
  | event.Write l _ o | event.Update l _ _ _ o =>
      if decide (o = SeqCst) then sc_write_view l 𝑚s 𝓢 else 𝓢
  | _ => 𝓢
  end.
Global Arguments sc_pre : simpl never.
Global Arguments sc_post : simpl never.

Lemma view_sqsubseteq_write (V1 V2 : view) l :
  V1 ⊑ V2 → V1 !!w l ⊑ V2 !!w l.
Proof. intros LE. by apply view_sqsubseteq, LE. Qed.

(* A write leaves its stamp as what the thread has seen of the cell. *)
Lemma write_helper_cur_write 𝓥 o l t Rr Rw 𝓥' :
  write_helper 𝓥 o l t Rr Rw 𝓥' → 𝓥'.(cur) !!w l = Some t.
Proof.
  intros WH. inversion WH as [RLX]. subst. rewrite /write_tview /=.
  apply : (anti_symm (⊑)).
  - case_decide; rewrite view_lookup_w_join view_lookup_w_insert /=;
      (apply lat_join_lub; [by apply strict_include|done]).
  - case_decide; rewrite view_lookup_w_join view_lookup_w_insert /=; solve_lat.
Qed.

(* The view of all the threads with one write more is closed in a memory
   where a thread has seen that write. *)
Lemma sc_write_view_closed (𝓢 V : view) M l (t : time) :
  𝓢 ∈ M → V ∈ M → Some t ⊑ V !!w l →
  𝓢 ⊔ {[l := [{ t, ∅, ∅, ∅ }] ]} ∈ M.
Proof.
  intros HS HV Le. apply join_closed_view; [done|].
  intros l' t' [-> ->]%view_lookup_w_singleton_Some. simpl.
  destruct (V !!w l) as [tV|] eqn:EqV; [|done].
  destruct (HV _ _ EqV) as (m & t'' & Le' & Eqm).
  exists m, t''. split; [|done]. etrans; [exact Le|done].
Qed.

Lemma sc_write_view_lookup (𝓢 : view) l (t : time) :
  Some t ⊑ (𝓢 ⊔ {[l := [{ t, ∅, ∅, ∅ }] ]}) !!w l.
Proof. rewrite view_lookup_w_join view_lookup_w_insert /=. solve_lat. Qed.

Lemma sc_post_sqsubseteq 𝓢 evt 𝑚s : 𝓢 ⊑ sc_post 𝓢 evt 𝑚s.
Proof.
  have Hw : ∀ l, 𝓢 ⊑ sc_write_view l 𝑚s 𝓢.
  { intros l. induction 𝑚s as [|𝑚 𝑚s IH]; [done|]. simpl. solve_lat. }
  destruct evt; rewrite /sc_post; try done; case_decide; done.
Qed.

(* An atomic read leaves the stamp it read as what the thread has seen of
   the cell. *)
Lemma read_helper_cur_write 𝓥 o l t tr R 𝓥' :
  Relaxed ⊑ o → read_helper 𝓥 o l t tr R 𝓥' → 𝓥'.(cur) !!w l = Some t.
Proof.
  intros RLX READ. inversion READ as [PLN PLN2 V cur' acq']. subst. simpl.
  have EqV : V !!w l = Some t.
  { rewrite /V decide_True; [|done]. by rewrite view_lookup_w_insert. }
  apply : (anti_symm (⊑)).
  - case_decide; rewrite !view_lookup_w_join EqV; solve_lat.
  - case_decide; rewrite !view_lookup_w_join EqV; solve_lat.
Qed.

(* A view that is closed in the memory is not above the last write of a
   cell. *)
Lemma closed_view_max_write (V : view) M l (t : time) :
  V ∈ M → (∀ t' : time, is_Some (M !! (l, t')) → t' ⊑ t) →
  V !!w l ⊑ Some t.
Proof.
  intros CLOSED MAX. destruct (V !!w l) as [tv|] eqn:Eqtv; [|done].
  apply CLOSED in Eqtv as (m & t' & Le & Eqt').
  change (tv ≤ t)%positive. etrans; [exact Le|]. apply MAX. by eexists.
Qed.

Lemma closed_view_max_write_lt (V : view) M l (t : time) :
  V ∈ M → (∀ t' : time, is_Some (M !! (l, t')) → t' ⊑ t) →
  V !!w l ⊏ Some (t + 1)%positive.
Proof.
  intros CLOSED MAX. eapply strict_trans_r.
  - by eapply closed_view_max_write.
  - apply total_not_strict, Pos.lt_nle. lia.
Qed.

(** Atomic accesses of several cells. An access of [k] cells at once is one
    step of the machine made of [k] steps of ORC11, one for each cell, from
    the lowest. Their writes go together: in each cell the access reads or
    writes the write that is the same number of stamps from the last write of
    the cell. A non-atomic store of [k] bytes leaves [k] stamps that need not
    be equal, so the stamps are counted from the last write of each cell and
    not from zero. Between the write read and the last write the cells agree:
    where they do not, they were written at another width, and the access has
    no step. *)

(* The [k] bytes that a store of [k] cells writes of a word, lowest first:
   the [k] low bytes of a number, or the eight pieces of an address. *)
Definition word_bytes (k : nat) (w : lit) : option (list lit) :=
  match w with
  | LitInt z => Some ((λ j, LitInt (byte_of z j)) <$> seq 0 k)
  | LitLoc l => if decide (k = 8%nat) then Some (LitPiece l <$> seq 0 8) else None
  | _ => None
  end.

(* The number that bytes are, lowest first, where each is a number below
   256. *)
Fixpoint bytes_number (bs : list lit) : option Z :=
  match bs with
  | [] => Some 0
  | LitInt n :: bs =>
      if decide (0 ≤ n < 256) then (λ m, n + 256 * m) <$> bytes_number bs
      else None
  | _ => None
  end.

(* The word that a load of several cells gives of their bytes: the number
   they are, or the address they are the eight pieces of, in order. On any
   other bytes, poison among them, it has no step. *)
Definition bytes_word (bs : list lit) : option lit :=
  match bytes_number bs with
  | Some z => Some (LitInt z)
  | None =>
      match bs with
      | LitPiece l _ :: _ =>
          if decide (bs = LitPiece l <$> seq 0 8) then Some (LitLoc l) else None
      | _ => None
      end
  end.

(* [t] is the stamp of the last write of the cell [C]. *)
Definition last_stamp (C : cell) (t : time) : Prop :=
  is_Some (C !! t) ∧ ∀ t', is_Some (C !! t') → (t' ≤ t)%positive.

(* The cell [C] has a write at the stamp [z]. *)
Definition has_write (C : cell) (z : Z) : Prop :=
  ∃ t, Z.pos t = z ∧ is_Some (C !! t).

(* The cells from [l], whose last writes are at the stamps [tms], agree from
   [r] stamps after their last writes up to them: each has a write where the
   first one has. *)
Definition cells_agree (M : memory) (l : loc) (tms : list time) (r : Z) : Prop :=
  ∀ i tm, tms !! i = Some tm →
    last_stamp (M !!c (l >> i)) tm ∧
    ∀ tm0 d, tms !! 0%nat = Some tm0 → r ≤ d ≤ 0 →
      has_write (M !!c l) (Z.pos tm0 + d) ↔ has_write (M !!c (l >> i)) (Z.pos tm + d).

(* One step of ORC11 for the event [evt], with what the step of the language
   asks of an access: the view of all the threads at [SeqCst], and the
   detection of races. *)
Inductive mem_event_step (σ : state) (𝓥 : threadView) (evt : event) :
    state → threadView → Prop :=
  | MemEventStep ot 𝑚s 𝓥' M' 𝓢' 𝓝'
      (PStep : lbl_machine_step 𝓥 σ.(mem) σ.(sc) evt ot 𝑚s 𝓥' M' 𝓢')
      (SCPre : sc_pre 𝓢' evt 𝓥' 𝑚s)
      (DRFPost : drf_post σ.(na) evt ot 𝑚s 𝓝')
      (DRFPre : drf_pre σ.(na) 𝓥 σ.(mem) evt)
    : mem_event_step σ 𝓥 evt (mkGB (sc_post 𝓢' evt 𝑚s) 𝓝' M') 𝓥'.

(* The steps of the events [evts] one after the other. Event [i] is an access
   to the cell [l >> i], and [ts !! i] is the stamp of the write it reads or
   writes there, which the thread has seen after it. *)
Inductive mem_steps : loc → state → threadView → list event → list time →
    state → threadView → Prop :=
  | MemStepsNil l σ 𝓥 : mem_steps l σ 𝓥 [] [] σ 𝓥
  | MemStepsCons l σ 𝓥 evt evts t ts σ1 𝓥1 σ2 𝓥2 :
      mem_event_step σ 𝓥 evt σ1 𝓥1 →
      𝓥1.(cur) !!w l = Some t →
      mem_steps (l >> 1) σ1 𝓥1 evts ts σ2 𝓥2 →
      mem_steps l σ 𝓥 (evt :: evts) (t :: ts) σ2 𝓥2.

Fixpoint read_events (l : loc) (o : memOrder) (bs : list lit) : list event :=
  match bs with
  | [] => []
  | b :: bs => event.Read l (VVal (LitV b)) o :: read_events (l >> 1) o bs
  end.
Fixpoint write_events (l : loc) (o : memOrder) (bs : list lit) : list event :=
  match bs with
  | [] => []
  | b :: bs => event.Write l (LitV b) o :: write_events (l >> 1) o bs
  end.
Fixpoint update_events (l : loc) (or ow : memOrder) (bs ds : list lit) :
    list event :=
  match bs, ds with
  | b :: bs, d :: ds =>
      event.Update l (LitV b) (LitV d) or ow :: update_events (l >> 1) or ow bs ds
  | _, _ => []
  end.

(* The step of an access of [k] cells, from the cell [l] on, in the state
   [σ]. It reads or writes at [r] stamps from the last write of each cell,
   whose stamps are [tms], and an update writes right after what it read. A
   compare-and-exchange joins the bytes it read and compares them as one
   word. Where it fails, it races as its write would. *)
Inductive wide_step (σ : state) (𝓥 : threadView) :
    nat → wide_op → lit → lit → lit → lit → state → threadView → Prop :=
  | WideLoadS k o l bs w tms r ts σ' 𝓥' :
      (0 < k)%nat → Relaxed ⊑ o → length bs = k →
      cells_agree σ.(mem) l tms r →
      mem_steps l σ 𝓥 (read_events l o bs) ts σ' 𝓥' →
      Forall2 (λ tm t, Z.pos t = Z.pos tm + r) tms ts →
      bytes_word bs = Some w →
      wide_step σ 𝓥 k (WideLoad o) (LitLoc l) LitPoison LitPoison w σ' 𝓥'
  | WideStoreS k o l w bs tms r ts σ' 𝓥' :
      (0 < k)%nat → Relaxed ⊑ o → word_bytes k w = Some bs →
      cells_agree σ.(mem) l tms r →
      mem_steps l σ 𝓥 (write_events l o bs) ts σ' 𝓥' →
      Forall2 (λ tm t, Z.pos t = Z.pos tm + r) tms ts →
      wide_step σ 𝓥 k (WideStore o) (LitLoc l) w LitPoison LitPoison σ' 𝓥'
  | WideCasFailS k orf or ow l e d bs ds w tms r ts σ' 𝓥' :
      (0 < k)%nat → Relaxed ⊑ orf → Relaxed ⊑ or → Relaxed ⊑ ow →
      length bs = k → word_bytes k d = Some ds →
      (∀ i, (i < k)%nat → drf_pre_write (l >> i) σ.(na) 𝓥 σ.(mem) ow) →
      cells_agree σ.(mem) l tms r →
      mem_steps l σ 𝓥 (read_events l orf bs) ts σ' 𝓥' →
      Forall2 (λ tm t, Z.pos t = Z.pos tm + r) tms ts →
      bytes_word bs = Some w → lit_neq e w →
      wide_step σ 𝓥 k (WideCas orf or ow) (LitLoc l) e d w σ' 𝓥'
  | WideCasSucS k orf or ow l e d bs ds w tms r ts σ' 𝓥' :
      (0 < k)%nat → Relaxed ⊑ orf → Relaxed ⊑ or → Relaxed ⊑ ow →
      length bs = k → word_bytes k d = Some ds →
      cells_agree σ.(mem) l tms r →
      mem_steps l σ 𝓥 (update_events l or ow bs ds) ts σ' 𝓥' →
      Forall2 (λ tm t, Z.pos t = Z.pos tm + r + 1) tms ts →
      bytes_word bs = Some w → lit_eq σ.(mem) e w →
      wide_step σ 𝓥 k (WideCas orf or ow) (LitLoc l) e d w σ' 𝓥'
  | WideRmwS k op or ow l z2 bs ds zo zn tms r ts σ' 𝓥' :
      (0 < k)%nat → Relaxed ⊑ or → Relaxed ⊑ ow → length bs = k →
      bytes_number bs = Some zo → rmw_eval op zo z2 = Some zn →
      word_bytes k (LitInt zn) = Some ds →
      cells_agree σ.(mem) l tms r →
      mem_steps l σ 𝓥 (update_events l or ow bs ds) ts σ' 𝓥' →
      Forall2 (λ tm t, Z.pos t = Z.pos tm + r + 1) tms ts →
      wide_step σ 𝓥 k (WideRmw op or ow) (LitLoc l) (LitInt z2) LitPoison
                (LitInt zo) σ' 𝓥'.

Lemma mem_steps_tview_sqsubseteq l σ 𝓥 evts ts σ' 𝓥' :
  mem_steps l σ 𝓥 evts ts σ' 𝓥' → 𝓥 ⊑ 𝓥'.
Proof.
  induction 1 as [|??????????? STEP _ _ IH]; [done|]. etrans; [|exact IH].
  destruct STEP. by eapply machine_step_tview_sqsubseteq.
Qed.

Lemma wide_step_tview_sqsubseteq σ 𝓥 k w l0 l1 l2 v σ' 𝓥' :
  wide_step σ 𝓥 k w l0 l1 l2 v σ' 𝓥' → 𝓥 ⊑ 𝓥'.
Proof. destruct 1; by eapply mem_steps_tview_sqsubseteq. Qed.

(* A step of an event keeps the state well formed and the view of the thread
   closed in the memory. *)
Lemma mem_event_step_wf σ 𝓥 evt σ' 𝓥' :
  mem_event_step σ 𝓥 evt σ' 𝓥' → Wf σ → 𝓥 ∈ σ.(mem) →
  Wf σ' ∧ 𝓥' ∈ σ'.(mem).
Proof.
  destruct 1 as [ot 𝑚s 𝓥' M' 𝓢' 𝓝' PStep SCPre DRFPost DRFPre]. intros WF IN.
  have WF' := machine_step_global_wf 𝓥 σ evt ot 𝑚s 𝓥' (mkGB 𝓢' 𝓝' M')
                PStep DRFPre DRFPost WF IN.
  have IN' := machine_step_closed_tview _ _ _ _ _ _ _ _ _ PStep
                (global_wf_mem _ WF) IN (global_wf_sc _ WF).
  split; [|done]. destruct WF' as [WFM AINV DNA SC NA]. simpl in *.
  constructor; simpl; [done..| |done].
  have WR : ∀ (𝑚 : message) o, Some 𝑚.(mto) ⊑ 𝓥'.(cur) !!w 𝑚.(mloc) →
    (if decide (o = SeqCst) then sc_write_view 𝑚.(mloc) [𝑚] 𝓢' else 𝓢') ∈ M'.
  { intros 𝑚 o LE. case_decide; [|done].
    apply (sc_write_view_closed _ 𝓥'.(cur)); [done|apply IN'|done]. }
  inversion PStep; subst; rewrite /sc_post; try done.
  - apply WR. rename select (write_step _ _ _ _ _ _ _) into WRITE.
    destruct WRITE as [_ WH]. by rewrite (write_helper_cur_write _ _ _ _ _ _ _ WH).
  - rename select (mloc _ = mloc _) into SAME. rewrite SAME. apply WR.
    rename select (write_step _ _ _ _ _ _ _) into WRITE.
    destruct WRITE as [_ WH]. by rewrite (write_helper_cur_write _ _ _ _ _ _ _ WH).
Qed.

Lemma mem_steps_wf l σ 𝓥 evts ts σ' 𝓥' :
  mem_steps l σ 𝓥 evts ts σ' 𝓥' → Wf σ → 𝓥 ∈ σ.(mem) →
  Wf σ' ∧ 𝓥' ∈ σ'.(mem).
Proof.
  induction 1 as [|??????????? STEP _ _ IH]; [done|]. intros WF IN.
  destruct (mem_event_step_wf _ _ _ _ _ STEP WF IN). by apply IH.
Qed.

Lemma wide_step_wf σ 𝓥 k w l0 l1 l2 v σ' 𝓥' :
  wide_step σ 𝓥 k w l0 l1 l2 v σ' 𝓥' → Wf σ → 𝓥 ∈ σ.(mem) →
  Wf σ' ∧ 𝓥' ∈ σ'.(mem).
Proof. destruct 1; by eapply mem_steps_wf. Qed.

Module nopro_lang.
    (** The actual language has views *)
  Record expr : Type :=
    mkExpr { expr_expr :> base.expr; expr_view : threadView }.
  Record val : Type :=
    mkVal { val_val :> base.val; val_view : threadView }.
  Definition ectx_item := ectx_item.
  Definition fill_item (Ki : ectx_item) (e : expr) : expr :=
    mkExpr (fill_item Ki e) e.(expr_view).
  Definition of_val (v : val) : expr :=
    mkExpr (of_val v) v.(val_view).
  Definition to_val (e : expr) : option val :=
    (λ v, mkVal v e.(expr_view)) <$> to_val e.

  Definition subst x es (e : expr) : expr :=
    mkExpr (subst x es e) (expr_view e).


  Program Definition forkView (𝓥 : threadView) : threadView
    := mkTView ∅ 𝓥.(cur) 𝓥.(cur) _ _.
  Solve Obligations with (intros; by eapply bool_decide_pack).

  Lemma forkView_subseteq 𝓥: forkView 𝓥 ⊑ 𝓥.
  Proof. rewrite /forkView; split; simpl; [done..|apply cur_acq]. Qed.

  Inductive base_step :
    expr → state → list Empty_set → expr → state → list expr → Prop :=
  | pure_step σ 𝓥 e e' efs
      (BaseStep : base.base_step σ.(mem) 𝓥 e None e' (expr_expr <$> efs))
      (ForkViews : Forall (eq (forkView 𝓥)) (expr_view <$> efs))
    : base_step (mkExpr e 𝓥) σ [] (mkExpr e' 𝓥) σ efs
  | impure_step σ 𝓥  𝓝' 𝓥' M' 𝓢' ot 𝑚s e evt e' efs
      (NoFork : efs = [])
      (ExprStep : base.base_step σ.(mem) 𝓥 e (Some evt) e' (expr_expr <$> efs))
      (PStep : lbl_machine_step 𝓥 σ.(mem) σ.(sc) evt ot 𝑚s 𝓥' M' 𝓢')
      (SCPre : sc_pre 𝓢' evt 𝓥' 𝑚s)
      (DRFPost: drf_post σ.(na) evt ot 𝑚s 𝓝')
      (DRFPre: ∀ evt2 e2 efs2 ot2 𝑚s2 𝓥2 M2 𝓢2,
          base.base_step σ.(mem) 𝓥 e (Some evt2) e2 (expr_expr <$> efs2) →
          lbl_machine_step 𝓥 σ.(mem) σ.(sc) evt2 ot2 𝑚s2 𝓥2 M2 𝓢2 →
          drf_pre σ.(na) 𝓥 σ.(mem) evt2)
    : base_step (mkExpr e 𝓥) σ [] (mkExpr e' 𝓥')
                (mkGB (sc_post 𝓢' evt 𝑚s) 𝓝' M') efs
  (* An access of several cells: several steps of ORC11 in one. *)
  | wide_base_step σ 𝓥 k w l0 l1 l2 v σ' 𝓥'
      (WideStep : wide_step σ 𝓥 k w l0 l1 l2 v σ' 𝓥')
    : base_step (mkExpr (Wide k w (Lit l0) (Lit l1) (Lit l2)) 𝓥) σ []
                (mkExpr (Lit v) 𝓥') σ' [].
  Arguments base_step _%_E _ _ _%_E _ _%_E.

  Lemma base_step_tview_sqsubseteq e 𝓥 σ κs e' 𝓥' σ' ef
    (STEP: base_step (mkExpr e 𝓥) σ κs (mkExpr e' 𝓥') σ' ef) :
    𝓥 ⊑ 𝓥'.
  Proof.
    inversion STEP; [done| |].
    - subst. by eapply machine_step_tview_sqsubseteq.
    - subst. by eapply wide_step_tview_sqsubseteq.
  Qed.

  (* Some properties of the language *)
  Lemma to_of_val v : to_val (of_val v) = Some v.
  Proof. destruct v. cbv -[base.to_val base.of_val]. by rewrite base.to_of_val. Qed.

  Lemma of_to_val e v : to_val e = Some v → of_val v = e.
  Proof.
    destruct e as [e ?], v. cbv -[base.to_val base.of_val].
    case C : (base.to_val e) => //. move => [<- <-]. f_equal. exact: of_to_val.
  Qed.

  Lemma to_base_val e v:
    to_val e = Some v → base.to_val e = Some v.(val_val).
  Proof. destruct e, v. cbv -[base.to_val]. case_match; naive_solver. Qed.

  Lemma to_base_val_inv e v π:
    base.to_val e = Some v → to_val (mkExpr e π) = Some (mkVal v π).
  Proof. cbv -[base.to_val]. by move => ->. Qed.

  Lemma of_base_val e v:
    of_val v = e → base.of_val v = e.
  Proof. destruct e,v. by inversion 1. Qed.

  Global Instance of_val_inj : Inj (=) (=) of_val.
  Proof.
    intros [][]. cbv -[of_val]. move => [? <-]. f_equal. by eapply of_val_inj.
  Qed.

  Global Instance fill_item_inj Ki : Inj (=) (=) (fill_item Ki).
  Proof.
    intros [][]. cbv -[fill_item]. move => [? <-]. f_equal.
    by eapply fill_item_inj.
  Qed.

  Lemma fill_item_val Ki e :
    is_Some (to_val (fill_item Ki e)) → is_Some (to_val e).
  Proof. move/fmap_is_Some/fill_item_val => H. exact/fmap_is_Some. Qed.

  Lemma val_stuck σ1 e1 κs σ2 e2 ef :
    base_step e1 σ1 κs e2 σ2 ef → to_val e1 = None.
  Proof.
    inversion 1; subst; [| |reflexivity];
      cbv -[base.to_val]; by erewrite val_stuck; last eassumption.
  Qed.

  Lemma base_ctx_step_val Ki e σ κs e2 σ2 ef :
    base_step (fill_item Ki e) σ κs e2 σ2 ef → is_Some (to_val e).
  Proof.
    inversion 1; subst; [..|by destruct Ki];
      apply fmap_is_Some; exact: base_ctx_step_val.
  Qed.

  Lemma fill_item_no_val_inj Ki1 Ki2 e1 e2 :
    to_val e1 = None → to_val e2 = None → fill_item Ki1 e1 = fill_item Ki2 e2
    → Ki1 = Ki2.
  Proof.
    move => /fmap_None H1 /fmap_None H2 [] H3 ?.
    exact: fill_item_no_val_inj H1 H2 H3.
  Qed.

  (** Closed expressions *)

  Lemma nopro_mem_ectxi_lang_mixin :
    EctxiLanguageMixin of_val to_val fill_item base_step.
  Proof.
    split; eauto using to_of_val, of_to_val, val_stuck, fill_item_val,
      fill_item_no_val_inj, base_ctx_step_val with typeclass_instances.
  Qed.

  (** The step of the machine: a step of memory, which no one sees from
      outside, a new prophecy, a step of memory under a [Resolve], or one of
      the two steps that read and write the addresses exposed. *)
  Inductive proph_step :
    expr → pstate → list observation → expr → pstate → list expr → Prop :=
  | mem_step e σ κ e' σ' efs ps xs
      (MemStep : base_step e σ κ e' σ' efs)
    : proph_step e (mkPState σ ps xs) [] e' (mkPState σ' ps xs) efs
  | new_proph_step 𝓥 σ ps xs (p : proph_id)
      (Fresh : p ∉ ps)
    : proph_step (mkExpr NewProph 𝓥) (mkPState σ ps xs) []
                 (mkExpr (Lit $ LitProph p) 𝓥) (mkPState σ ({[p]} ∪ ps) xs) []
  | resolve_step e0 (p : proph_id) w v 𝓥 𝓥' σ σ' κ ps xs efs
      (MemStep : base_step (mkExpr e0 𝓥) σ κ (mkExpr (base.of_val v) 𝓥') σ' efs)
    : proph_step
        (mkExpr (Resolve e0 (Lit $ LitProph p) (base.of_val w)) 𝓥)
        (mkPState σ ps xs) [(p, (v, w))]
        (mkExpr (base.of_val v) 𝓥') (mkPState σ' ps xs) efs
  (* [ExposeOp] gives the number of an address of the memory, and adds the
     address to those exposed. It reads no cell and no view: it is
     [ptrtoint]. *)
  | expose_step 𝓥 σ ps xs (l : loc)
      (InDom : l ∈ dom σ.(mem))
    : proph_step (mkExpr (UnOp ExposeOp (Lit $ LitLoc l)) 𝓥) (mkPState σ ps xs) []
                 (mkExpr (Lit $ LitInt (addr l)) 𝓥) (mkPState σ ps ({[l]} ∪ xs)) []
  (* [FromExposedOp] gives, of a number, an address that was exposed, is
     live, and has that number: it is [inttoptr]. Two live cells have two
     numbers ([numbers_inv]), so there is one such address. Where there is
     none, the step does not exist: a freed cell may share its number with
     a later one, and its number names no address. *)
  | from_exposed_step 𝓥 σ ps xs (l : loc)
      (Exposed : l ∈ xs) (Live : live σ.(mem) l)
    : proph_step (mkExpr (UnOp FromExposedOp (Lit $ LitInt (addr l))) 𝓥)
                 (mkPState σ ps xs) []
                 (mkExpr (Lit $ LitLoc l) 𝓥) (mkPState σ ps xs) [].

  Lemma proph_step_tview_sqsubseteq e 𝓥 (σ : pstate) κs e' 𝓥' (σ' : pstate) ef
    (STEP: proph_step (mkExpr e 𝓥) σ κs (mkExpr e' 𝓥') σ' ef) :
    𝓥 ⊑ 𝓥'.
  Proof.
    inversion STEP; subst; [|done| |done|done];
      by eapply base_step_tview_sqsubseteq.
  Qed.

  Lemma proph_val_stuck (σ1 : pstate) e1 κs (σ2 : pstate) e2 ef :
    proph_step e1 σ1 κs e2 σ2 ef → to_val e1 = None.
  Proof. inversion 1; subst; [by eapply val_stuck|done..]. Qed.

  Lemma proph_base_ctx_step_val Ki e (σ : pstate) κs e2 (σ2 : pstate) ef :
    proph_step (fill_item Ki e) σ κs e2 σ2 ef → is_Some (to_val e).
  Proof.
    destruct e as [e 𝓥e].
    inversion 1 as [| |e0 p w v 𝓥 𝓥' ?????? MemStep EqE| |]; subst.
    - by eapply (base_ctx_step_val Ki (mkExpr e 𝓥e)).
    - destruct Ki; done.
    - destruct Ki; done.
    - destruct Ki; simplify_eq/=. by eexists.
    - destruct Ki; simplify_eq/=. by eexists.
  Qed.

  Lemma nopro_ectxi_lang_mixin :
    EctxiLanguageMixin of_val to_val fill_item proph_step.
  Proof.
    split; eauto using to_of_val, of_to_val, proph_val_stuck, fill_item_val,
      fill_item_no_val_inj, proph_base_ctx_step_val with typeclass_instances.
  Qed.

  (** An expression has a step of memory. *)
  Definition mem_reducible (e : expr) (σ : state) : Prop :=
    ∃ κ e' σ' efs, base_step e σ κ e' σ' efs.

  (** An expression that is neither a new prophecy, a [Resolve], nor an
      operator on the addresses exposed: its steps are steps of memory. *)
  Definition mem_un_op (op : un_op) : Prop :=
    match op with ExposeOp | FromExposedOp => False | _ => True end.
  Class MemExpr (e : expr) := mem_expr :
    match expr_expr e with
    | NewProph | Resolve _ _ _ => False
    | UnOp op _ => mem_un_op op
    | _ => True
    end.

  Lemma mem_reducible_reducible e σ ps xs :
    mem_reducible e σ →
    ∃ κ e' (ρ : pstate) efs, proph_step e (mkPState σ ps xs) κ e' ρ efs.
  Proof.
    intros (κ & e' & σ' & efs & STEP). exists [], e', (mkPState σ' ps xs), efs.
    by econstructor.
  Qed.

  Lemma mem_expr_step e `{!MemExpr e} (σ : pstate) κ e' (σ' : pstate) efs :
    proph_step e σ κ e' σ' efs →
    κ = [] ∧ used_proph σ' = used_proph σ ∧ exposed σ' = exposed σ ∧
    base_step e σ [] e' σ' efs.
  Proof.
    inversion 1 as [?? κ0| | | |]; subst; [|done..].
    by destruct κ0 as [|[]].
  Qed.

  (* An expression that has a step of memory is none of the others. *)
  Lemma base_step_mem_expr e σ κ e' σ' efs :
    base_step e σ κ e' σ' efs → MemExpr e.
  Proof.
    have UN : ∀ op l l', un_op_eval op l l' → mem_un_op op by destruct 1.
    rewrite /MemExpr. inversion 1; subst; simpl; [..|done];
      lazymatch goal with H : base.base_step _ _ _ _ _ _ |- _ => inversion H end;
      subst; try done; by eapply UN.
  Qed.
End nopro_lang.

Notation mkExpr := nopro_lang.mkExpr.
Notation mkVal := nopro_lang.mkVal.
Coercion nopro_lang.expr_expr : nopro_lang.expr >-> expr.
Coercion nopro_lang.val_val : nopro_lang.val >-> val.

(* The language whose steps are the steps of memory alone. It is not the
   machine: it is what the ghost state of the memory is stated over. *)
Definition nopro_mem_ectxi_lang :=
  EctxiLanguage nopro_lang.nopro_mem_ectxi_lang_mixin.
Definition nopro_mem_lang : language :=
  LanguageOfEctx (EctxLanguageOfEctxi nopro_mem_ectxi_lang).

Canonical Structure nopro_ectxi_lang := EctxiLanguage nopro_lang.nopro_ectxi_lang_mixin.
Canonical Structure nopro_ectx_lang := EctxLanguageOfEctxi nopro_ectxi_lang.
Canonical Structure nopro_lang := LanguageOfEctx nopro_ectx_lang.

(* Lemmas about the language. *)
Lemma atomic_instr_mem_step e 𝓥 σ κs e' 𝓥' σ' ef :
  atomic_instr e →
  nopro_lang.base_step (mkExpr e 𝓥) σ κs (mkExpr e' 𝓥') σ' ef →
  is_Some (to_val e').
Proof.
  intros He STEP.
  destruct e=>//=; repeat (case_match; try done);
  inversion STEP;
    try lazymatch goal with [ X : base_step _ _ _ _ _ _ |- _] => inversion X end;
    rewrite ?to_of_val; eauto.
Qed.

Lemma base_atomic_strongly_atomic e 𝓥 :
  Atomic e → language.Atomic StronglyAtomic (nopro_lang.mkExpr e 𝓥).
Proof.
  intros He. apply ectx_language_atomic.
  - intros σ κs [e' 𝓥'] σ' ef. cbn. move => STEP. apply/fmap_is_Some.
    inversion STEP; subst.
    + assert (atomic_instr e) as Hi.
      { have ME := nopro_lang.base_step_mem_expr _ _ _ _ _ _ MemStep.
        rewrite /nopro_lang.MemExpr /= in ME.
        destruct e; try exact He;
          try (destruct op; first [exact He|destruct ME]); exfalso; inversion MemStep;
          lazymatch goal with [ X : base_step _ _ _ _ _ _ |- _] =>
            inversion X end. }
      exact (atomic_instr_mem_step _ _ _ _ _ _ _ _ Hi MemStep).
    + by eexists.
    + by rewrite to_of_val.
    + by eexists.
    + by eexists.
  - apply ectxi_language_sub_redexes_are_values=> /= Ki [e' ?] Hfill.
    apply/fmap_is_Some. revert He. inversion Hfill as [Hfill']; subst; clear Hfill.
    destruct Ki, e'=>//=; try case_match; naive_solver.
Qed.

Global Instance base_atomic_atomic e 𝓥 :
  Atomic e → language.Atomic WeaklyAtomic (nopro_lang.mkExpr e 𝓥).
Proof. intros. by apply strongly_atomic_atomic, base_atomic_strongly_atomic. Qed.

(** An instruction of memory under a [Resolve] takes its step there, and the
    step is seen as the value it gave and the value of the [Resolve]. *)
Lemma atomic_instr_sub_redexes e 𝓥 :
  atomic_instr e → sub_redexes_are_values (mkExpr e 𝓥).
Proof.
  intros He.
  apply ectxi_language_sub_redexes_are_values=> /= Ki [e' ?] Hfill.
  apply/fmap_is_Some. revert He. inversion Hfill as [Hfill']; subst; clear Hfill.
  destruct Ki, e'=>//=; try case_match; naive_solver.
Qed.

Lemma atomic_instr_proph_step e 𝓥 (ρ : pstate) κ e2 (ρ2 : pstate) efs :
  atomic_instr e →
  nopro_lang.proph_step (mkExpr e 𝓥) ρ κ e2 ρ2 efs →
  ∃ σ σ' ps xs v 𝓥' κ0, ρ = mkPState σ ps xs ∧ ρ2 = mkPState σ' ps xs ∧ κ = [] ∧
    e2 = mkExpr (of_val v) 𝓥' ∧
    nopro_lang.base_step (mkExpr e 𝓥) σ κ0 (mkExpr (of_val v) 𝓥') σ' efs.
Proof.
  intros He STEP. inversion STEP as [?? κ0 [e' 𝓥'] ???? MemStep| | | |]; subst.
  - destruct (atomic_instr_mem_step _ _ _ _ _ _ _ _ He MemStep) as [v Hv].
    apply of_to_val in Hv as <-. by eexists _, _, _, _, v, 𝓥', κ0.
  - done.
  - done.
  - done.
  - done.
Qed.

Lemma resolve_reducible e (p : proph_id) w 𝓥 (ρ : pstate) :
  atomic_instr e →
  language.reducible (mkExpr e 𝓥) ρ →
  language.reducible
    (mkExpr (Resolve e (Lit $ LitProph p) (of_val w)) 𝓥) ρ.
Proof.
  intros He Hred.
  apply (prim_base_reducible (mkExpr e 𝓥)) in Hred;
    [|by apply atomic_instr_sub_redexes].
  destruct Hred as (κ & e2 & ρ2 & efs & STEP).
  apply atomic_instr_proph_step in STEP
    as (σ & σ' & ps & xs & v & 𝓥' & κ0 & -> & -> & -> & -> & MemStep); [|done].
  eexists [(p, (v, w))], (mkExpr (of_val v) 𝓥'), (mkPState σ' ps xs), efs.
  apply (base_prim_step
    (mkExpr (Resolve e (Lit $ LitProph p) (of_val w)) 𝓥)).
  by econstructor.
Qed.

Lemma resolve_prim_step e (p : proph_id) w 𝓥 (ρ : pstate) κ e2 (ρ2 : pstate) efs :
  language.prim_step
    (mkExpr (Resolve e (Lit $ LitProph p) (of_val w)) 𝓥) ρ κ e2 ρ2 efs →
  ∃ v 𝓥', κ = [(p, (v, w))] ∧ e2 = mkExpr (of_val v) 𝓥' ∧
    language.prim_step (mkExpr e 𝓥) ρ [] (mkExpr (of_val v) 𝓥') ρ2 efs.
Proof.
  intros [K e1' e2' Heq1 Heq2 STEP].
  assert (K = []) as ->.
  { eapply (ectxi_language_sub_redexes_are_values
      (mkExpr (Resolve e (Lit $ LitProph p) (of_val w)) 𝓥)); [|done|].
    - intros Ki [e' ?] Hfill. apply/fmap_is_Some.
      inversion Hfill as [Hfill']; subst; clear Hfill.
      by destruct Ki.
    - by eapply (val_base_stuck e1'). }
  simpl in *. subst e1' e2.
  inversion STEP as [?? κ0 ????? MemStep| |???? 𝓥0 𝓥' ?????? MemStep| |]; subst.
  - exfalso. inversion MemStep;
      lazymatch goal with [ X : base_step _ _ _ _ _ _ |- _] => inversion X end.
  - repeat match goal with
      | H : of_val _ = of_val _ |- _ => apply (inj of_val) in H; subst
      end.
    eexists _, 𝓥'. do 2 (split; [done|]).
    apply (base_prim_step (mkExpr e 𝓥)).
    by econstructor.
Qed.

(** An allocation gives the zero, or the first cell of a block that ends
    below [2^64]. *)
Lemma alloc_prim_step (a n : Z) 𝓥 (ρ : pstate) κ e2 (ρ2 : pstate) efs :
  language.prim_step (mkExpr (Alloc a (Lit (LitInt n))) 𝓥) ρ κ e2 ρ2 efs →
  ∃ 𝓥', e2 = mkExpr (Lit (LitInt 0)) 𝓥' ∨
    ∃ l : loc, e2 = mkExpr (Lit (LitLoc l)) 𝓥' ∧ l.2 = 0 ∧
      (a | addr l) ∧ addr l + Z.to_nat n < 2 ^ 64.
Proof.
  intros [K e1' e2' Heq1 Heq2 STEP].
  assert (K = []) as ->.
  { eapply (atomic_instr_sub_redexes (Alloc a (Lit (LitInt n))) 𝓥);
      [by eexists|done|].
    by eapply (val_base_stuck e1'). }
  simpl in *. subst e1' e2.
  inversion STEP as [?? κ0 ????? MemStep| | | |]; subst.
  inversion MemStep; subst;
    lazymatch goal with [ X : base_step _ _ _ _ _ _ |- _] => inversion X end;
    subst.
  - by eexists; left.
  - lazymatch goal with [ X : alloc_fits _ _ _ _ |- _] => destruct X as (?&?&?&?) end.
    eexists. right. by eexists.
Qed.

(** The step of [ExposeOp] on an address: it gives the number, and adds the
    address to those exposed. *)
Lemma expose_proph_step l 𝓥 (ρ : pstate) κ e2 (ρ2 : pstate) efs :
  nopro_lang.proph_step (mkExpr (UnOp ExposeOp (Lit (LitLoc l))) 𝓥) ρ κ e2 ρ2 efs →
  κ = [] ∧ efs = [] ∧ e2 = mkExpr (Lit (LitInt (addr l))) 𝓥 ∧
  ρ2 = mkPState ρ.(pst) ρ.(used_proph) ({[l]} ∪ ρ.(exposed)).
Proof.
  inversion 1 as [???????? MemStep| | | |]; subst.
  - exfalso. exact (nopro_lang.base_step_mem_expr _ _ _ _ _ _ MemStep).
  - done.
Qed.

(** A step of [FromExposedOp] on a number gives an address that is exposed,
    live, and has that number. *)
Lemma from_exposed_proph_step a 𝓥 (ρ : pstate) κ e2 (ρ2 : pstate) efs :
  nopro_lang.proph_step (mkExpr (UnOp FromExposedOp (Lit (LitInt a))) 𝓥) ρ κ e2 ρ2 efs →
  ∃ l, κ = [] ∧ efs = [] ∧ e2 = mkExpr (Lit (LitLoc l)) 𝓥 ∧ ρ2 = ρ ∧
    addr l = a ∧ l ∈ ρ.(exposed) ∧ live ρ.(pst).(mem) l.
Proof.
  inversion 1 as [???????? MemStep| | | |]; subst.
  - exfalso. exact (nopro_lang.base_step_mem_expr _ _ _ _ _ _ MemStep).
  - by eexists.
Qed.

(** Two live cells have two numbers. An allocation adds the cells it gives
    and no other step adds a cell, so every step keeps this. *)
Definition numbers_inv (M : memory) : Prop :=
  ∀ l1 l2, live M l1 → live M l2 → addr l1 = addr l2 → l1 = l2.

Lemma numbers_inv_empty : numbers_inv ∅.
Proof. intros l1 l2 [NE _]. by destruct NE. Qed.

(* A cell that is live after a step was live before it, or the step is the
   allocation that gave it. *)
Lemma machine_step_live 𝓥 (M : memory) 𝓢 evt ot 𝑚s 𝓥' (M' : memory) 𝓢' l :
  lbl_machine_step 𝓥 M 𝓢 evt ot 𝑚s 𝓥' M' 𝓢' →
  live M' l →
  live M l ∨
  ∃ (l0 : loc) (n : positive) (i : nat),
    evt = event.Alloc l0 n ∧ l = l0 >> i ∧ (i < Pos.to_nat n)%nat.
Proof.
  have WRITE : ∀ 𝑚 M2, memory_write M 𝑚 M2 → live M2 l → live M l.
  { intros 𝑚 M2 [MEM _ _ _ ALLOC [t' [IS _]]] LIVE.
    destruct (decide (l = mloc 𝑚)) as [->|NEq].
    - split.
      + intros EqE. rewrite memory_lookup_cell EqE lookup_empty in IS.
        by destruct IS.
      + intros (t & m & Eqm & EqD & _)%cell_deallocated_correct1.
        rewrite -memory_lookup_cell in Eqm. by apply (ALLOC _ _ Eqm).
    - by rewrite /live (lookup_mem_addins_old_first_eq _ _ _ _ MEM NEq). }
  intros STEP LIVE. inversion STEP; subst; try by left.
  - (* An allocation. *)
    rename select (alloc_step _ _ _ _ _ _ _) into ALLOC.
    inversion ALLOC. subst.
    rename select (memory_alloc _ _ _ _ _) into MEMALL.
    inversion MEMALL as [LEN AMES ADD _].
    destruct (decide (l ∈ (mloc <$> 𝑚s))) as [IN|NIN].
    + right. apply list_elem_of_fmap in IN as (𝑚 & -> & IN).
      apply list_elem_of_lookup in IN as [i Eqi].
      destruct (AMES _ _ Eqi) as [Eql _].
      eexists _, _, i. split; [done|]. split; [done|].
      rewrite -LEN. by eapply lookup_lt_Some.
    + left. rewrite /live (mem_list_addins_old _ _ _ l ADD); [done|].
      intros 𝑚 IN ->. apply NIN, list_elem_of_fmap. by eexists.
  - (* A free. *)
    rename select (dealloc_step _ _ _ _ _ _ _) into DEALLOC.
    inversion DEALLOC. subst.
    rename select (memory_dealloc _ _ _ _ _) into MEMALL.
    inversion MEMALL as [LEN DMES ADD _].
    left. destruct (decide (l ∈ (mloc <$> 𝑚s))) as [IN|NIN].
    + apply list_elem_of_fmap in IN as (𝑚 & -> & IN).
      apply list_elem_of_lookup in IN as [i Eqi].
      destruct (DMES _ _ Eqi) as (_ & _ & _ & ND & t' & IS). split.
      * intros EqE. rewrite memory_lookup_cell EqE lookup_empty in IS.
        by destruct IS.
      * intros (t & m & Eqm & EqD & _)%cell_deallocated_correct1.
        rewrite -memory_lookup_cell in Eqm. by destruct (ND _ _ Eqm).
    + rewrite /live (mem_list_addins_old _ _ _ l ADD); [done|].
      intros 𝑚 IN ->. apply NIN, list_elem_of_fmap. by eexists.
  - (* A store. *)
    rename select (write_step _ _ _ _ _ _ _) into WSTEP.
    left. destruct WSTEP as [W _]. by eapply WRITE.
  - (* An update. *)
    rename select (write_step _ _ _ _ _ _ _) into WSTEP.
    left. destruct WSTEP as [W _]. by eapply WRITE.
Qed.

(* The steps of an access of several cells allocate nothing, so a cell live
   after them was live before. *)
Lemma mem_steps_live l0 σ 𝓥 evts ts σ' 𝓥' l :
  mem_steps l0 σ 𝓥 evts ts σ' 𝓥' →
  (∀ evt l1 n, evt ∈ evts → evt ≠ event.Alloc l1 n) →
  live σ'.(mem) l → live σ.(mem) l.
Proof.
  induction 1 as [|l1 σ0 𝓥0 evt evts t ts σ1 𝓥1 σ2 𝓥2 STEP _ _ IH];
    intros NA LIVE; [done|].
  have LIVE1 : live σ1.(mem) l.
  { apply IH; [|done]. intros ??? In. apply NA. rewrite elem_of_cons. by right. }
  destruct STEP as [?????? PStep]. simpl in *.
  destruct (machine_step_live _ _ _ _ _ _ _ _ _ _ PStep LIVE1)
    as [?|(? & ? & ? & -> & _)]; [done|].
  exfalso. eapply NA; [|done]. rewrite elem_of_cons. by left.
Qed.

Lemma wide_step_live σ 𝓥 k w l0 l1 l2 v σ' 𝓥' l :
  wide_step σ 𝓥 k w l0 l1 l2 v σ' 𝓥' → live σ'.(mem) l → live σ.(mem) l.
Proof.
  have RD : ∀ la o bs evt l1 n, evt ∈ read_events la o bs → evt ≠ event.Alloc l1 n.
  { intros la o bs. revert la. induction bs as [|b bs IH]; intros ????; simpl;
      [by intros ?%elem_of_nil|].
    intros [->|?]%elem_of_cons; [done|by eapply IH]. }
  have WR : ∀ la o bs evt l1 n, evt ∈ write_events la o bs → evt ≠ event.Alloc l1 n.
  { intros la o bs. revert la. induction bs as [|b bs IH]; intros ????; simpl;
      [by intros ?%elem_of_nil|].
    intros [->|?]%elem_of_cons; [done|by eapply IH]. }
  have UP : ∀ la or ow bs ds evt l1 n,
    evt ∈ update_events la or ow bs ds → evt ≠ event.Alloc l1 n.
  { intros la or ow bs. revert la. induction bs as [|b bs IH]; intros ? [|d ds] ???;
      simpl; try by intros ?%elem_of_nil.
    intros [->|?]%elem_of_cons; [done|by eapply IH]. }
  destruct 1; eapply mem_steps_live; eauto.
Qed.

Lemma base_step_numbers_inv e σ κ e' σ' efs :
  nopro_lang.base_step e σ κ e' σ' efs →
  numbers_inv σ.(mem) → numbers_inv σ'.(mem).
Proof.
  intros STEP INV. inversion STEP; subst; [done| |]; last first.
  { intros la lb La Lb EqA. apply INV; [by eapply wide_step_live..|done]. }
  simpl.
  have OLD := machine_step_live _ _ _ _ _ _ _ _ _ _ PStep.
  have LEN : ∀ n : Z, 0 < n → Pos.to_nat (Z.to_pos n) = Z.to_nat n.
  { intros n ?. by rewrite -Z2Nat.inj_pos Z2Pos.id. }
  intros l1 l2 L1 L2 EqA.
  destruct (OLD _ L1) as [O1|(l0 & n & i1 & -> & -> & Lt1)].
  - destruct (OLD _ L2) as [O2|(l0 & n & i2 & -> & -> & Lt2)]; [by apply INV|].
    exfalso. inversion ExprStep as [| | | | | |a' n' ??? [_ [_ [_ FITS]]]| | | | | | | | | |].
    subst. destruct O1 as [NE ND].
    apply (FITS l1) with (i := i2);
      [by apply memory_loc_elem_of_dom|done| |done].
    rewrite LEN in Lt2; done.
  - inversion ExprStep as [| | | | | |a' n' ??? [_ [_ [_ FITS]]]| | | | | | | | | |]. subst.
    destruct (OLD _ L2) as [[NE ND]|(l0' & n0 & i2 & [= <- <-] & -> & Lt2)].
    + exfalso.
      apply (FITS l2) with (i := i1);
        [by apply memory_loc_elem_of_dom|done| |done].
      rewrite LEN in Lt1; done.
    + by apply addr_inj_block.
Qed.

Lemma fill_base_nopro (K : list nopro_lang.ectx_item) e 𝓥 :
  mkExpr (fill K e) 𝓥 = ectxi_language.fill K (mkExpr e 𝓥).
Proof.
  revert e. induction K as [|?? IHK]; intros ?; [done|apply IHK].
Qed.

Section Progress.
  (** Lemmas for progress *)
  (* A number that no address of the memory is above, and no block of it. *)
  Definition number_bound (M : memory) : Z :=
    foldr (λ (l : loc) z, z `max` (place l.1 `max` addr l)) 0 (elements (dom M)).
  (* A block that has no cell in the memory, whose cells from offset 0 on
     have numbers that no cell of the memory has, and whose number the
     alignment [a] divides: the first multiple of [a] above the bound. *)
  Definition fresh_number (M : memory) (a : Z) : Z :=
    a * (number_bound M `div` a + 1).
  Definition fresh_number_block (M : memory) (a : Z) : location.block :=
    Z.to_pos (fresh_number M a).

  Lemma fresh_number_above (M : memory) (a : Z) :
    0 < a → number_bound M < fresh_number M a.
  Proof.
    intros Ha. rewrite /fresh_number.
    pose proof (Z.mod_pos_bound (number_bound M) a Ha).
    pose proof (Z.div_mod (number_bound M) a). lia.
  Qed.

  Lemma number_bound_spec (M : memory) :
    0 ≤ number_bound M ∧
    ∀ l : loc, l ∈ dom M → place l.1 ≤ number_bound M ∧ addr l ≤ number_bound M.
  Proof.
    rewrite /number_bound. setoid_rewrite <-elem_of_elements.
    induction (elements (dom M)) as [|l' ls [IH0 IH]]; simpl.
    - split; [done|]. by intros ? ?%elem_of_nil.
    - split; [lia|]. intros l [->|IN%IH]%elem_of_cons; lia.
  Qed.

  Lemma fresh_number_block_fresh (M : memory) a i :
    0 < a → (fresh_number_block M a, i) ∉ dom M.
  Proof.
    intros Ha. destruct (number_bound_spec M) as [Ge0 Le].
    pose proof (fresh_number_above M a Ha).
    intros [Lt _]%Le. revert Lt.
    rewrite /fresh_number_block /place /=. lia.
  Qed.

  Lemma fresh_number_block_fits (M : memory) a (n : nat) :
    0 < a → fresh_number M a + n < 2 ^ 64 →
    alloc_fits M (fresh_number_block M a, 0) a n.
  Proof.
    intros Ha Room. destruct (number_bound_spec M) as [Ge0 Le].
    pose proof (fresh_number_above M a Ha).
    have EqA : addr (fresh_number_block M a, 0) = fresh_number M a.
    { rewrite /addr /fresh_number_block /place /=. lia. }
    split; [done|]. split; [rewrite EqA; by eexists; rewrite /fresh_number Z.mul_comm|].
    split; [by rewrite EqA|]. intros l' [_ Lt]%Le _ i _.
    rewrite addr_shift EqA. lia.
  Qed.

  (* An allocation always has a step: the one that gives no block. *)
  Lemma alloc_fail_base_step a n σ 𝓥 :
    0 < a → 0 < n →
    nopro_lang.base_step (mkExpr (Alloc a $ Lit n) 𝓥) σ []
                         (mkExpr (Lit $ LitInt 0) 𝓥) σ [].
  Proof. intros Ha Hn. constructor; [by constructor|constructor]. Qed.

  (* Where the numbers above every address of the memory have room for it,
     the machine allocates: there is a block that is new and that is placed
     there. *)
  Lemma alloc_fresh_base_step a n σ 𝓥
    (CLOSED: 𝓥 ∈ σ.(mem)):
    let l := (fresh_number_block σ.(mem) a, 0) in
    0 < a → 0 < n → fresh_number σ.(mem) a + n < 2 ^ 64 →
    ∃ σ' 𝓥', nopro_lang.base_step (mkExpr (Alloc a $ Lit n) 𝓥) σ []
                                  (mkExpr (Lit $ LitLoc l) 𝓥') σ' [].
  Proof.
    intros l Ha Hn Room.
    have ALLOC : alloc σ.(mem) (Pos.to_nat $ Z.to_pos n) l.
    { constructor; [lia|]. intros i. by apply fresh_number_block_fresh. }
    have STEP := (alloc_progress 𝓥 σ.(mem) σ.(sc) l (Z.to_pos n) CLOSED ALLOC).
    have FITS : alloc_fits σ.(mem) (fresh_number_block σ.(mem) a, 0) a (Z.to_nat n).
    { apply fresh_number_block_fits; [done|]. lia. }
    eexists _, _. econstructor 2; [by econstructor..|done|done|constructor|].
    move => evt2 e2 efs2 ots 𝑚s2 𝓥2 M2 𝓢2 STEP' MSTEP'.
    inversion STEP'. constructor.
  Qed.

  Lemma dealloc_base_step (n: nat) (l: loc) σ 𝓥
    (NEMP: ∀ n', (n' < n)%nat → σ.(mem) !!c (l >> n') ≠ ∅)
    (NAR: ∀ n', (n' < n)%nat
            → σ.(na) !! (l >> n') ⊑ 𝓥.(cur) !! (l >> n'))
    (NAW: ∀ n', (n' < n)%nat →
            ∀ 𝑚', 𝑚' ∈ σ.(mem) → mloc 𝑚' = l >> n' →
              Some (mto 𝑚') ⊑ 𝓥.(cur) !!w (l >> n'))
    (BLK: ∀ n' : nat, l >> n' ∈ dom σ.(mem) ↔ (n' < n)%nat)
    (ALLOC: ∀ n', (n' < n)%nat → ¬ cell_deallocated (σ.(mem) !!c (l >> n')))
    (AINV: alloc_inv σ.(mem)) (CLOSED: 𝓥 ∈ σ.(mem)) :
    (0 < n)%nat →
    ∃ σ' 𝓥',
    nopro_lang.base_step (mkExpr (Free (Lit n) (Lit l)) 𝓥) σ []
                         (mkExpr (Lit LitPoison) 𝓥') σ' [].
  Proof.
    move => /Nat.neq_0_lt_0 Lt0.
    have DEALLOC : dealloc σ.(mem) n l.
    { constructor; [lia|..|done]=> ? Lt. specialize (ALLOC _ Lt). apply BLK in Lt.
      apply elem_of_difference. split; first done.
      move => ?. by apply ALLOC, mem_deallocated_correct1. }
    destruct (dealloc_progress 𝓥 σ.(mem) σ.(sc) σ.(na) l (Pos.of_nat n))
      as [PRE STEP]; rewrite ?Nat2Pos.id //; [].
    have Eqn: Z.to_pos n = Pos.of_nat n.
    { destruct n=>//=. by rewrite Pos.of_nat_succ. }
    eexists _, _. econstructor 2;
        [econstructor; lia|econstructor; lia|by rewrite Eqn|done|constructor|].
    move => evt2 e2 efs2 ots 𝑚s2 𝓥2 M2 𝓢2 STEP' MSTEP'.
    inversion STEP'. subst. rewrite Eqn. by constructor.
  Qed.

  (* Reading doesn't need initialization, thus can return poison *)
  Lemma read_base_step l o σ 𝓥
    (CLOSED: 𝓥 ∈ σ.(mem)) (WFM: Wf σ.(mem)) (SC: σ.(sc) ∈ σ.(mem))
    (AINV: alloc_inv σ.(mem)) (ALLOC: allocated l σ.(mem))
    (NE: σ.(mem) !!c l ≠ ∅) :
    let ot :=  𝓥.(cur) in
    (* basic na safe *)
    (σ.(na) !!w l ⊑ ot !!w l) →
    (o = NonAtomic →
      (∀ 𝑚', 𝑚' ∈ σ.(mem) → mloc 𝑚' = l → Some (mto 𝑚') ⊑ ot !!w l) ∧
      σ.(na) !!aw l ⊑ 𝓥.(cur) !!aw l) →
    ∃ σ' 𝓥' v,
      nopro_lang.base_step (mkExpr (Read o (Lit $ LitLoc l)) 𝓥) σ []
                           (nopro_lang.of_val (mkVal v 𝓥')) σ' [].
  Proof.
    move => otl NA RNA.
    destruct (read_step_progress l o σ.(mem) 𝓥 σ.(na)
                CLOSED WFM AINV ALLOC NE NA RNA)
      as [DRFR [𝑚 [tr [𝓝' [EQL [_ [MAX [RS [DRF _]]]]]]]]].
    eexists _, _.
    exists (match 𝑚.(mbase).(mval) with
            | VVal v' => v' | _ => LitV LitPoison end).
    eapply (nopro_lang.impure_step σ 𝓥 𝓝' _ σ.(mem) σ.(sc) (Some tr) []
              _ (event.Read l 𝑚.(mbase).(mval) o)); [done| | | | |].
    - constructor.
      destruct (mval (mbase 𝑚)) eqn:Eqv;
        [apply memval_val_AVal| |apply memval_val_VVal].
      destruct RS as [? IN]. subst l. by specialize (ALLOC _ _ IN).
    - subst l. by eapply (PStepR _ _ _ 𝑚).
    - (* The read is of the last write of the cell. *)
      rewrite /sc_pre. intros ->. destruct RS as [READ _ _]. subst l.
      rewrite (read_helper_cur_write _ _ _ _ _ _ _ _ READ); [|done].
      by apply (closed_view_max_write _ σ.(mem)).
    - by constructor.
    - clear DRF RS. move => evt2 e2 efs2 ots 𝑚s2 𝓥2 M2 𝓢2 STEP' MSTEP'.
      inversion STEP'. by constructor.
  Qed.

  Lemma write_base_step l e v o σ 𝓥
    (CLOSED: 𝓥 ∈ σ.(mem)) (SC: σ.(sc) ∈ σ.(mem))
    (AINV: alloc_inv σ.(mem))
    (ALLOC: allocated l σ.(mem))
    (NEMP: ∃ t, is_Some (σ.(mem) !! (l,t)))
    (TOVAL: to_val e = Some v) (BYTE: is_byte_val v) :
    let ot :=  𝓥.(cur) in
    σ.(na) !!nr l ⊑ ot !!nr l →
    (* basic na safe *)
    (σ.(na) !!w l ⊑ ot !!w l) →
    (o = NonAtomic →
      (∀ 𝑚', 𝑚' ∈ σ.(mem) → mloc 𝑚' = l → Some (mto 𝑚') ⊑ ot !!w l) ∧
       σ.(na) !!aw l ⊑ ot !!aw l ∧
       σ.(na) !!ar l ⊑ ot !!ar l) →
    ∃ σ' 𝓥',
      nopro_lang.base_step (mkExpr (Write o (base .Lit $ LitLoc l) e) 𝓥) σ []
                           (mkExpr (Lit LitPoison) 𝓥') σ' [].
  Proof.
    move => otl NAR NA NAW.
    (* The write goes right after the last write of the cell. *)
    destruct NEMP as [ts [ms Eqms]]. rewrite memory_lookup_cell in Eqms.
    destruct (gmap_top_nonempty_2 (flip (⊑)) _ _ _ Eqms) as [t [m Eqm]].
    assert (EqL := gmap_top_lookup _ _ _ _ Eqm).
    rewrite -memory_lookup_cell in EqL.
    have MAX : ∀ t' : time, is_Some (σ.(mem) !! (l, t')) → t' ⊑ t.
    { move => t' [m' Eqt'].
      apply (gmap_top_top _ _ _ _ Eqm), (elem_of_dom (M:=gmap time)).
      rewrite -memory_lookup_cell. by eexists. }
    destruct (write_step_addins_progress l o v t m ∅ σ.(mem) 𝓥 σ.(na)
                CLOSED AINV ALLOC EqL MAX)
      as [DRFR [𝓥' [M' [WRITE [_ DRF]]]]]; [done..|].
    eexists _, _.
    eapply (nopro_lang.impure_step σ 𝓥 _ 𝓥' M' σ.(sc) None
              [mkMsg l (t + 1) (mkBMes (VVal v) (write_new_mview o l (t + 1) ∅ 𝓥))]
              _ (event.Write l v o)); [done|by constructor| | | |].
    - by eapply (PStepW _ _ _ (mkMsg l _ (mkBMes (VVal v) _))).
    - rewrite /sc_pre. intros _ 𝑚 ->%list_elem_of_singleton. simpl.
      by apply (closed_view_max_write_lt _ σ.(mem)).
    - by eapply (DRFPostW _ (mkMsg l _ (mkBMes (VVal v) _))).
    - clear DRF WRITE. move => evt2 e2 efs2 ots 𝑚s2 𝓥2 M2 𝓢2 STEP' MSTEP'.
      inversion STEP'. by constructor.
  Qed.

  (* Update requires allocated and non-UB for all possible comparisons *)
  Lemma update_base_step l er ew vr (vw: val) orf or ow σ 𝓥
    (WFM: Wf σ.(mem)) (CLOSED: 𝓥 ∈ σ.(mem)) (SC: σ.(sc) ∈ σ.(mem))
    (AINV: alloc_inv σ.(mem))
    (ALLOC: allocated l σ.(mem)) (NE: σ.(mem) !!c l ≠ ∅)
    (TVR: to_val er = Some $ LitV vr)
    (TVW: to_val ew = Some $ vw) (BYTE: is_byte_val vw)
    (RLXR: Relaxed ⊑ orf) (RLXR2: Relaxed ⊑ or)
    (RLXW: Relaxed ⊑ ow) :
    (* basic na safe *)
    σ.(na) !!nr l ⊑ 𝓥.(cur) !!nr l →
    let ot :=  𝓥.(cur) in
    (σ.(na) !!w l ⊑ ot !!w l) →
    (* allocated *)
    (∃ t m, σ.(mem) !! (l,t) = Some m) →
    (* non-UB for all possible comparisons, i.e. all readable values *)
    (∀ (t: time) (m: baseMessage), σ.(mem) !! (l,t) = Some m → ot !!w l ⊑ Some t
      → ∃ v, memval_val_rel m.(mval) (LitV v) ∧ lit_comparable vr v) →
    ∃ σ' 𝓥' (v : lit),
      nopro_lang.base_step (mkExpr (CAS (Lit $ LitLoc l) er ew orf or ow) 𝓥) σ []
                           (mkExpr (Lit v) 𝓥') σ' [].
  Proof.
    move => NAR ot NA INIT NUB.
    have DRFRf : drf_pre_read l σ.(na) 𝓥 σ.(mem) orf.
    { constructor; [done|by rewrite (decide_True _ _ RLXR)]. }
    have DRFR : drf_pre_read l σ.(na) 𝓥 σ.(mem) or.
    { constructor; [done|by rewrite (decide_True _ _ RLXR2)]. }
    have DRFW : drf_pre_write l σ.(na) 𝓥 σ.(mem) ow.
    { constructor; [done..|by rewrite (decide_True _ _ RLXW)]. }
    have DRFPRE : ∀ evt2 e2 efs2 ot2 𝑚s2 𝓥2 M2 𝓢2,
      base.base_step σ.(mem) 𝓥 (CAS (Lit $ LitLoc l) er ew orf or ow)
        (Some evt2) e2 (nopro_lang.expr_expr <$> efs2) →
      lbl_machine_step 𝓥 σ.(mem) σ.(sc) evt2 ot2 𝑚s2 𝓥2 M2 𝓢2 →
      drf_pre σ.(na) 𝓥 σ.(mem) evt2.
    { move => evt2 e2 efs2 ots 𝑚s2 𝓥2 M2 𝓢2 STEP' MSTEP'. inversion STEP'.
      - subst. simplify_eq. by constructor.
      - subst. simplify_eq. by constructor. }
    (* The access reads the last write of the cell, and a write goes right
       after it. *)
    destruct (read_step_progress l orf σ.(mem) 𝓥 σ.(na)
                CLOSED WFM AINV ALLOC NE NA)
      as [_ [𝑚 [tr [𝓝2 [EQL [WFm [MAx [RS [DRFPS _]]]]]]]]];
      [move => ?; by subst orf|].
    have IN: 𝑚 ∈ σ.(mem) by destruct RS.
    have PLN: ot !!w l ⊑ Some 𝑚.(mto).
    { destruct RS as [[PLN] _]. by rewrite -EQL. }
    destruct (NUB 𝑚.(mto) 𝑚.(mbase)) as [vo [REL COMP]];
      [rewrite -EQL; exact IN|done|].
    have Eqvm: 𝑚.(mbase).(mval) = VVal (LitV vo).
    { inversion REL as [? EqV'|]; subst; [done|by inversion COMP]. }
    case (decide (vo = vr)) => Eqvo.
    - (* The value is the one expected. *)
      subst vo l.
      have RS':= read_step_stronger_read _ _ _ _ _ or RLXR RS.
      have LE':= read_step_tview_sqsubseteq _ _ _ _ _ _ RS'.
      have ?: 𝓝2 = add_aread_id σ.(na) 𝑚.(mloc) tr. {
        clear - DRFPS RLXR. inversion DRFPS as [? POST]. subst.
        rewrite decide_True in POST; [apply POST|done]. } subst 𝓝2.
      destruct (write_step_addins_progress 𝑚.(mloc) ow vw 𝑚.(mto)
                   𝑚.(mbase) (default ∅ 𝑚.(mbase).(mrel)) σ.(mem)
                   (read_new_tview or 𝑚.(mloc) 𝑚.(mto) tr
                      (default ∅ 𝑚.(mbase).(mrel)) 𝓥)
                   (add_aread_id σ.(na) 𝑚.(mloc) tr))
        as [DRFWP [𝓥3 [M2 [WRITE [_ DRFPW]]]]]; auto.
      + by apply (read_step_closed_tview _ _ _ _ _ _ RS').
      + have ?:= mem_wf_closed _ WFM _ _ _ IN.
        by destruct 𝑚.(mbase).(mrel).
      + rewrite add_aread_id_eqnr NAR. by apply view_sqsubseteq, LE'.
      + rewrite add_aread_id_eqw NA. by apply view_sqsubseteq, LE'.
      + move => ?. by subst.
      + eexists _, 𝓥3, vr.
        econstructor 2; [done| | | | |done].
        * eapply CasSucS; [eauto..|inversion COMP; constructor|done].
        * eapply (PStepU _ _ _ 𝑚 (mkMsg _ (𝑚.(mto) + 1) (mkBMes _ _))); eauto.
        * rewrite /sc_pre. intros _ 𝑚' ->%list_elem_of_singleton. simpl.
          by apply (closed_view_max_write_lt _ σ.(mem)).
        * eapply (DRFPostU _ (mkMsg 𝑚.(mloc) (𝑚.(mto) + 1) (mkBMes _ _))).
          inversion DRFPW. subst. constructor. split; [done|].
          clear - DRFPS RLXR. inversion DRFPS as [? POST]. subst.
          rewrite decide_True in POST; [apply POST|done].
    - (* The value is another one. *)
      eexists _, _, vo.
      eapply (nopro_lang.impure_step σ 𝓥 𝓝2 _ σ.(mem) σ.(sc) (Some tr) []
                _ (event.Read l (VVal (LitV vo)) orf)); [done| | | | |done].
      + eapply CasFailS; eauto.
        inversion COMP; subst; try done; constructor; clear -Eqvo; naive_solver.
      + subst l. rewrite -Eqvm. by eapply (PStepR _ _ _ 𝑚).
      + rewrite /sc_pre. intros ->. destruct RS as [READ _ _]. subst l.
        rewrite (read_helper_cur_write _ _ _ _ _ _ _ _ READ); [|done].
        by apply (closed_view_max_write _ σ.(mem)).
      + by constructor.
  Qed.

  (* An update in place requires allocated, and that every readable value is
     an integer that the form of the update reads. It reads the latest write,
     and puts its own right after. *)
  Lemma rmw_base_step l w op ew (zw : Z) or ow σ 𝓥
    (WFM: Wf σ.(mem)) (CLOSED: 𝓥 ∈ σ.(mem)) (SC: σ.(sc) ∈ σ.(mem))
    (AINV: alloc_inv σ.(mem))
    (ALLOC: allocated l σ.(mem)) (NE: σ.(mem) !!c l ≠ ∅)
    (TVW: to_val ew = Some $ LitV $ LitInt zw)
    (OP: ∀ z, is_Some (rmw_eval op z zw))
    (BYTE: ∀ zo zn, rmw_reads w zo → rmw_at_eval w op zo zw = Some zn →
       is_byte (LitInt zn))
    (RLXR: Relaxed ⊑ or) (RLXW: Relaxed ⊑ ow) :
    σ.(na) !!nr l ⊑ 𝓥.(cur) !!nr l →
    let ot :=  𝓥.(cur) in
    (σ.(na) !!w l ⊑ ot !!w l) →
    (∃ t m, σ.(mem) !! (l,t) = Some m) →
    (∀ (t: time) (m: baseMessage), σ.(mem) !! (l,t) = Some m → ot !!w l ⊑ Some t
      → ∃ z : Z, memval_val_rel m.(mval) (LitV $ LitInt z) ∧ rmw_reads w z) →
    ∃ σ' 𝓥' (z : Z),
      nopro_lang.base_step (mkExpr (RmwAt w op (Lit $ LitLoc l) ew or ow) 𝓥) σ []
                           (mkExpr (Lit $ LitInt z) 𝓥') σ' [].
  Proof.
    move => NAR ot NA INIT NUB.
    have DRFR : drf_pre_read l σ.(na) 𝓥 σ.(mem) or.
    { constructor; [done|by rewrite (decide_True _ _ RLXR)]. }
    have DRFW : drf_pre_write l σ.(na) 𝓥 σ.(mem) ow.
    { constructor; [done..|by rewrite (decide_True _ _ RLXW)]. }
    destruct (read_step_progress l or σ.(mem) 𝓥 σ.(na) CLOSED WFM AINV ALLOC NE NA)
      as [_ [𝑚 [tr [𝓝2 [EQL [WFm [MAx [RS [DRFPS _]]]]]]]]];
      [move => ?; by subst or|].
    have IN: 𝑚 ∈ σ.(mem) by inversion RS as [READ]; inversion READ.
    have PLN: ot !!w l ⊑ Some 𝑚.(mto).
    { destruct RS as [[PLN] _]. by rewrite -EQL. }
    destruct (NUB 𝑚.(mto) 𝑚.(mbase)) as [zo [REL RD]]; [by rewrite -EQL|done|].
    have Eqvm: 𝑚.(mbase).(mval) = VVal (LitV (LitInt zo)) by inversion REL.
    have [zn Eqzn] : is_Some (rmw_at_eval w op zo zw).
    { destruct (OP zo) as [z Eqz]. rewrite /rmw_at_eval Eqz. by destruct w. }
    have LE':= read_step_tview_sqsubseteq _ _ _ _ _ _ RS.
    have ?: 𝓝2 = add_aread_id σ.(na) l tr. {
      clear - DRFPS RLXR. inversion DRFPS as [? POST]. subst.
      rewrite decide_True in POST; [apply POST|done]. } subst 𝓝2.
    subst l.
    destruct (write_step_addins_progress 𝑚.(mloc) ow (LitV (LitInt zn)) 𝑚.(mto)
                 𝑚.(mbase) (default ∅ 𝑚.(mbase).(mrel)) σ.(mem)
                 (read_new_tview or 𝑚.(mloc) 𝑚.(mto) tr
                    (default ∅ 𝑚.(mbase).(mrel)) 𝓥)
                 (add_aread_id σ.(na) 𝑚.(mloc) tr))
      as [DRFWP [𝓥3 [M2 [WRITE [_ DRFPW]]]]]; auto.
    - by apply (read_step_closed_tview _ _ _ _ _ _ RS).
    - have ?:= mem_wf_closed _ WFM _ _ _ IN.
      by destruct 𝑚.(mbase).(mrel).
    - rewrite add_aread_id_eqnr NAR. by apply view_sqsubseteq, LE'.
    - rewrite add_aread_id_eqw NA. by apply view_sqsubseteq, LE'.
    - move => ?. by subst.
    - eexists _, 𝓥3, zo.
      econstructor 2; [done| |..].
      + eapply RmwS; eauto.
      + eapply (PStepU _ _ _ 𝑚 (mkMsg _ (𝑚.(mto) + 1) (mkBMes _ _))); eauto.
      + rewrite /sc_pre. intros _ 𝑚' ->%list_elem_of_singleton. simpl.
        by apply (closed_view_max_write_lt _ σ.(mem)).
      + eapply (DRFPostU _ (mkMsg 𝑚.(mloc) (𝑚.(mto) + 1) (mkBMes _ _))).
        inversion DRFPW. subst. constructor. split; [done|].
        clear - DRFPS RLXR. inversion DRFPS as [? POST]. subst.
        rewrite decide_True in POST; [apply POST|done].
      + move => evt2 e2 efs2 ots 𝑚s2 𝓥2 M2' 𝓢2 STEP' MSTEP'. inversion STEP'.
        subst. simplify_eq. by constructor.
  Qed.

  Lemma acq_fence_base_step σ 𝓥 :
    ∃ σ' 𝓥', nopro_lang.base_step (mkExpr FenceAcq 𝓥) σ []
                                  (mkExpr (Lit LitPoison) 𝓥') σ' [].
  Proof.
    do 2 eexists. econstructor 2;
      [econstructor|econstructor|by repeat econstructor|done|econstructor|..].
    move => ???????? STEP _. inversion STEP. constructor.
  Qed.

  Lemma rel_fence_base_step σ 𝓥 :
    ∃ σ' 𝓥', nopro_lang.base_step (mkExpr FenceRel 𝓥) σ []
                                  (mkExpr (Lit LitPoison) 𝓥') σ' [].
  Proof.
    do 2 eexists. econstructor 2;
      [econstructor|econstructor|by repeat econstructor|done|econstructor|..].
    move => ???????? STEP _. inversion STEP. constructor.
  Qed.

  Lemma sc_fence_base_step σ 𝓥 :
    ∃ σ' 𝓥', nopro_lang.base_step (mkExpr FenceSC 𝓥) σ []
                                  (mkExpr (Lit LitPoison) 𝓥') σ' [].
  Proof.
    do 2 eexists. econstructor 2;
      [econstructor|econstructor|by repeat econstructor|done|econstructor|..].
    move => ???????? STEP _. inversion STEP. constructor.
  Qed.

  Lemma fork_base_step e σ 𝓥:
    ∃ σ' 𝓥', nopro_lang.base_step (mkExpr (Fork e) 𝓥) σ []
                                  (mkExpr (Lit LitPoison) 𝓥) σ' [mkExpr e 𝓥'].
  Proof. by repeat econstructor. Qed.
End Progress.
