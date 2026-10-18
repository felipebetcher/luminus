(** The codes of the machine of weak memory.

    The content of an invariant is a code, and a code is fixed before the
    logic is. So the tokens of memory enter a content as syntax: an access
    names its type by a code of a type, and its content by a value of that
    code. This file gives the tokens, the two stamps, and what a content
    has to be to enter an invariant every thread opens.

    A token of memory depends on what a thread has seen: an access to a
    cell is no fact of the whole machine. So it enters the family [Shared]
    under a stamp. [At V] is "published at the view [V]": the view of the
    write that hands the token over. A thread that reads that write with
    [.Acquire] has seen [V], and takes the token out of the stamp. [Obj] is
    "at every view". *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.invariants Require Export weak props.
From luminus.atomics Require Export cell.
From luminus.gpfsl.logic Require Export atomics.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Export instructions heap.
From luminus.invariants Require Import world.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** * Codes of types *)

(** The types whose access a content may hold: a word, an integer of [k]
    bytes, and an array. A value of the type is a value of [tcar], which no
    logic is in. *)
Inductive tcode : Type :=
  | CWord (A : Type) (f : A → val) (Hf : Inj (=) (=) f)
  | CInteger (signed : bool) (k : nat) (Hk : is_align k)
  | CArray (T : tcode) (n : nat).

Fixpoint tcar (T : tcode) : Type :=
  match T with
  | CWord A _ _ => A
  | CInteger _ _ _ => Z
  | CArray T _ => list (option (tcar T))
  end.

Definition CInt : tcode := CWord Z (λ z, #z) int_inj.
Definition CRef : tcode := CWord loc (λ l, #l) ref_inj.
Definition CU64 : tcode := CInteger false 8 is_align_8.

(** * Tokens and stamps *)

Inductive token : Type :=
  (** [Access(at, content, part)]; the content is [.Uninit] or a value. *)
  | TAccess (T : tcode) (l : loc) (c : option (tcar T)) (q : Qp)
  (** [Alloc(at, part)]. *)
  | TAlloc (T : tcode) (l : loc) (q : Qp)
  (** The whole of an atomic cell: every write it ever had. *)
  | TAtomic (l : loc) (γ : gname) (ζ : absHist) (m : AtomicMode)
  (** Writes of an atomic cell that the thread has seen. *)
  | TSeen (l : loc) (γ : gname) (ζ : absHist)
  (** The thread has seen the view [V]. *)
  | TIn (V : view)
  (** [Cell(at, id, rule, value, w)]: an atomic cell with its state. *)
  | TCell (l : loc) (γ : cell_name) (rule : Z → phase) (z : Z) (t : time)
      (V : view)
  (** An atomic cell whose every access is at [SeqCst], with its value. *)
  | TSeqCell (l : loc) (γ : cell_name) (z : Z)
  (** [Seen(at, id, part)]. *)
  | TShare (l : loc) (γ : cell_name) (q : Qp)
  (** [Turn(at, id, w)]. *)
  | TTurn (l : loc) (γ : cell_name) (t : time)
  (** [Wrote(id, w, value)]. *)
  | TWrote (l : loc) (γ : cell_name) (t : time) (z : Z) (V : view)
  (** A count of handles, and one handle. *)
  | TCount (γ : gname) (o : option (Qp * positive))
  | THandle (γ : gname) (q : Qp).

(** The tokens that do not depend on what a thread has seen. *)
Definition token_objective (a : token) : Prop :=
  match a with
  | TAlloc _ _ _ | TCell _ _ _ _ _ _ | TSeqCell _ _ _ | TWrote _ _ _ _ _
  | TCount _ _
  | THandle _ _ => True
  | _ => False
  end.

Inductive stamp : Type :=
  | At (V : view)
  | Obj.

Definition code : Type := prop token stamp.

Section tokens.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Local Typeclasses Transparent access owned cell.
  Implicit Types (p : code) (V : view) (P : vProp) (q : Qp).

  Fixpoint tinterp (T : tcode) : type Σ :=
    match T with
    | CWord A f Hf => word A f (Inj0:=Hf)
    | CInteger s k Hk => integer s k Hk
    | CArray T n => array (tinterp T) n
    end.

  Fixpoint tval (T : tcode) : tcar T → ty_car (tinterp T) :=
    match T return tcar T → ty_car (tinterp T) with
    | CWord _ _ _ => λ a, a
    | CInteger _ _ _ => λ z, z
    | CArray T _ => λ cs,
        (λ c, match c with None => Uninit | Some v => Init (tval T v) end) <$> cs
    end.

  Definition tcontent (T : tcode) (c : option (tcar T)) : content (tinterp T) :=
    match c with None => Uninit | Some v => Init (tval T v) end.

  Definition token_interp (a : token) : vProp :=
    match a with
    | TAccess T l c q => access (tinterp T) l (tcontent T c) q
    | TAlloc T l q => alloc (tinterp T) l q
    | TAtomic l γ ζ m => AtomicPtsTo l γ ζ m
    | TSeen l γ ζ => AtomicSeen l γ ζ
    | TIn V => ⊒V
    | TCell l γ rule z t V => acell l γ rule z t V
    | TSeqCell l γ z => seqcell l γ z
    | TShare l γ q => aseen l γ q
    | TTurn l γ t => turn l γ t
    | TWrote l γ t z V => wrote l γ t z V
    | TCount γ o => count_auth γ o
    | THandle γ q => count_frag γ q
    end.

  Definition stamp_interp (s : stamp) (P : vProp) : vProp :=
    match s with
    | At V => @{V} P
    | Obj => <obj> P
    end.

  Global Instance stamp_interp_proper s :
    Proper ((⊣⊢) ==> (⊣⊢)) (stamp_interp s).
  Proof. destruct s; solve_proper. Qed.

  (** The universe of the codes of this machine. *)
  Global Instance weak_universe : Universe (vPropI Σ) code :=
    prop_universe token_interp stamp_interp.

  (** * What a content has to be *)

  (** The right to free does not depend on what a thread has seen. What
      does is the access to the cells, which a free asks too. *)
  Global Instance block_objective l n q : Objective (block l n q).
  Proof.
    rewrite /block. destruct n; [apply _|].
    apply exists_objective=> γ. apply sep_objective; [apply _|].
    apply sep_objective; [apply _|]. apply exists_objective=> b.
    destruct b; apply _.
  Qed.

  (** A code is objective when every token of it that depends on what a
      thread has seen is under a stamp, and it reaches no mask of one
      thread. *)
  Fixpoint objective (p : code) : Prop :=
    match p with
    | PPure _ | PInv _ _ | PStake _ _ | POnce _ | PMod _ _ => True
    | PAtom a => token_objective a
    | PSep p p' | POr p p' | PWand p p' => objective p ∧ objective p'
    | PExist f | PForall f => ∀ a, objective (f a)
    | PPers p | PUpd p => objective p
    | PMask f _ => f = Shared
    end.

  (** The meaning of an objective code does not depend on the thread: it
      is a content of an invariant of the kind [.Atomic]. *)
  Lemma objective_sound p : objective p → Objective (interp mask p).
  Proof.
    induction p as [| |p IHp q IHq|p IHp q IHq|A f IH|A f IH|p IHp q IHq
                    |p IH|p IH|m p IH|f b|n p IH|n dq|γ]; simpl; intros Hp.
    - apply _.
    - destruct a; try done; rewrite /= /alloc /count_auth /count_frag; apply _.
    - destruct Hp as [?%IHp ?%IHq]. apply _.
    - destruct Hp as [?%IHp ?%IHq]. apply _.
    - apply exists_objective=> a. by apply IH.
    - apply forall_objective=> a. by apply IH.
    - destruct Hp as [?%IHp ?%IHq]. apply _.
    - apply IH in Hp. apply _.
    - apply IH in Hp. apply _.
    - destruct m; apply _.
    - subst f. apply _.
    - rewrite /invariant. apply _.
    - rewrite /stake. apply _.
    - rewrite /once. apply _.
  Qed.

  Lemma all_objective (ps : list code) : Forall objective ps → objective (PAll ps).
  Proof. induction 1; simpl; auto. Qed.

  (** A token under no stamp is not objective. This is the smallest content
      that the family [Shared] refuses: "the thread has seen [V]" holds of
      the thread that closes, and not of the thread that opens next. *)
  Lemma seen_not_objective V : Objective (interp mask (PAtom (TIn V))) → V ⊑ ∅.
  Proof.
    intros H. apply (pure_soundness (PROP:=iPropI Σ)).
    iPoseProof (H V ∅) as "H". rewrite /= !monPred_at_in. by iApply "H".
  Qed.

  (** ** The stamps *)

  (** A content is stamped with a view the thread has seen. *)
  Lemma at_intro p : interp mask p ⊢ ∃ V, ⊒V ∗ interp mask (PMod (At V) p).
  Proof. iIntros "H". iDestruct (view_at_intro with "H") as (V) "[#? ?]". eauto. Qed.

  (** A thread that has seen the view takes the content out. *)
  Lemma at_elim p V : ⊒V -∗ interp mask (PMod (At V) p) -∗ interp mask p.
  Proof. iIntros "HV H". iApply (view_at_elim with "HV H"). Qed.

  (** A stamp moves to a later view. *)
  Lemma at_mono p V1 V2 :
    V1 ⊑ V2 → interp mask (PMod (At V1) p) ⊢ interp mask (PMod (At V2) p).
  Proof. intros. by apply view_at_mono_2. Qed.

  (** ** The access of a cell, as the memory states it *)

  Lemma access_code T l c q :
    interp mask (PAtom (TAccess T l c q)) ⊣⊢ access (tinterp T) l (tcontent T c) q.
  Proof. done. Qed.

  Lemma access_int_code l (z : Z) q :
    interp mask (PAtom (TAccess CInt l (Some z) q)) ⊣⊢ access int l (Init z) q.
  Proof. done. Qed.

  Lemma access_u64_code l (z : Z) q :
    interp mask (PAtom (TAccess CU64 l (Some z) q)) ⊣⊢ access u64 l (Init z) q.
  Proof. done. Qed.

  (** The whole access to a cell of an integer is the cell of the machine.
      This is where a cell becomes an atomic cell: the mark of its block
      and its flag are dropped, and it is not freed after. *)
  Lemma access_int_own l (z : Z) : access int l (Init z) 1 ⊢ l ↦ #z.
  Proof.
    iIntros "[_ [(%ws & Hl & %Hw) _]]". simplify_eq/=. rewrite cells_singleton.
    iDestruct "Hl" as "[$ _]".
  Qed.
End tokens.
