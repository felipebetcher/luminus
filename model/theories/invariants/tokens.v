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

From iris.bi Require Import monpred fractional.
From iris.proofmode Require Import proofmode monpred.
From luminus.invariants Require Export weak props.
From luminus.atomics Require Export cell.
From luminus.gpfsl.logic Require Export atomics.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Export instructions heap variants.
From luminus.invariants Require Import world.
From luminus Require Import layout pieces.
From luminus.std Require ghost.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** * The stamps *)

Inductive stamp : Type :=
  | At (V : view)
  | Obj.

(** * Codes of types, and the tokens *)

(** The types whose access a content may hold, the tokens of memory, and
    what a field of no bits holds. An access names the code of its type,
    and a field of a record may be a token, so the four are defined
    together.

    A code of a type is indexed by the type of its values, [B], which no
    logic is in: a content of [T : tcode A B] is an [option B]. [A] is the
    type of the erased atoms of the program, so an erased value is a tree
    over them, as the model has it. *)
Inductive tcode (A : Type) : Type → Type :=
  | CWord (B : Type) (f : B → val) (Hf : Inj (=) (=) f) : tcode A B
  (** A run of bytes: a type with a tag whose values are plain bytes, and
      the scalars built on it. *)
  | CRun (B : Type) (P : B → Prop) (k a : nat) (f : B → list byte)
      (Hf : ∀ x y, P x → P y → f x = f y → x = y)
      (Hk : ∀ x, length (f x) = k) (Ha : is_align a) (Hak : (a | k)%nat)
      (Hok : ∀ x, P x → Forall byte_ok (f x))
      (g : list byte → option B) (Hg : ∀ x, P x → g (f x) = Some x)
      (L : Layout) (view : B → Rep L) (HL : run_layout P k a f L view) :
      tcode A B
  | CInteger (signed : bool) (k : nat) (Hk : is_align k) : tcode A Z
  | CByte : tcode A byte
  | CRef {B} (T : tcode A B) : tcode A loc
  | COptionRef {B} (T : tcode A B) : tcode A (option loc)
  | CUnaligned {B} (T : tcode A B) : tcode A B
  | CArray {B} (T : tcode A B) (n : nat) : tcode A (list (option B))
  | CRecord {Bs} (Ts : tcodes A Bs) : tcode A Bs
  | CErased (B : Type) (f : B → gen_tree A) (Hf : Inj (=) (=) f) : tcode A B
  (** A type of several constructors: the tag shape, with a tag of [w]
      bytes; with no tag at the instance where the constructor is [j]; and
      the niche shape, where the constructor at [held] has bytes and the
      [j]-th other is the number [low + j] in the [width] bytes at [at']. *)
  | CTagged {B} (Ts : tcases A B) (w : nat) (Hw : is_align w) : tcode A B
  | CUntagged {B} (Ts : tcases A B) (j : nat) : tcode A B
  | CNiche {B} (Ts : tcases A B) (held at' width low : nat) : tcode A B
  (** A field that holds a token with a part: at the part [q] of the
      cell, the token at the part [q * p]. *)
  | CToken (t : ftoken A) (p : Qp) : tcode A unit
  (** A field that holds a token with no part. *)
  | CWhole (t : ftoken A) : tcode A unit
(** The records of the constructors of a type, in the order they are
    declared. *)
with tcases (A : Type) : Type → Type :=
  | CLast {B} (T : tcode A B) : tcases A B
  | CMore {B Bs} (T : tcode A B) (Ts : tcases A Bs) : tcases A (B + Bs)
(** The fields of a record, in the order they are declared. *)
with tcodes (A : Type) : Type → Type :=
  | CNil : tcodes A unit
  | CCons {B Bs} (T : tcode A B) (Ts : tcodes A Bs) : tcodes A (B * Bs)
with token (A : Type) : Type :=
  (** [Access(at, content, part)]; the content is [.Uninit] or a value. *)
  | TAccess {B} (T : tcode A B) (l : loc) (c : option B) (q : Qp)
  (** [Alloc(at, part)]. *)
  | TAlloc {B} (T : tcode A B) (l : loc) (q : Qp)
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
  (** [RiseCell(at, id, value, w)]: a rising cell with its state. *)
  | TRiseCell (l : loc) (γ : cell_name) (z : Z) (t : time) (V : view)
  (** [Seen(at, id, part)]. *)
  | TShare (l : loc) (γ : cell_name) (q : Qp)
  (** [Turn(at, id, w)]. *)
  | TTurn (l : loc) (γ : cell_name) (t : time)
  (** [Wrote(id, w, value)]. *)
  | TWrote (l : loc) (γ : cell_name) (t : time) (z : Z) (V : view)
  (** A count of handles, and one handle. *)
  | TCount (γ : gname) (o : option (Qp * positive))
  | THandle (γ : gname) (q : Qp)
  (** [Own(algebra, name, value)] of [std/ghost.lus]: an algebra over the
      erased values, and a value of it. *)
  | TOwn (L : algebra (gen_tree A)) (γ : gname) (a : gen_tree A)
(** What a field of no bits holds: a token of memory, a [Stake] or a
    [Permanent], the fact of an invariant, or a fact of logic. Each is
    the code of [props.v] that a content holds ([ftoken_code]). *)
with ftoken (A : Type) : Type :=
  | FToken (a : token A)
  | FStake (n : name) (dq : dfrac)
  | FInv (n : name) (c : prop (token A) stamp)
  | FPure (φ : Prop).

Global Arguments CWord {_} _ _ _.
Global Arguments CRun {_} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Global Arguments CInteger {_} _ _ _.
Global Arguments CByte {_}.
Global Arguments CRef {_ _} _.
Global Arguments COptionRef {_ _} _.
Global Arguments CUnaligned {_ _} _.
Global Arguments CArray {_ _} _ _.
Global Arguments CRecord {_ _} _.
Global Arguments CErased {_} _ _ _.
Global Arguments CTagged {_ _} _ _ _.
Global Arguments CUntagged {_ _} _ _.
Global Arguments CNiche {_ _} _ _ _ _ _.
Global Arguments CLast {_ _} _.
Global Arguments CMore {_ _ _} _ _.
Global Arguments CToken {_} _ _.
Global Arguments CWhole {_} _.
Global Arguments CNil {_}.
Global Arguments CCons {_ _ _} _ _.
Global Arguments TAccess {_ _} _ _ _ _.
Global Arguments TAlloc {_ _} _ _ _.
Global Arguments TAtomic {_} _ _ _ _.
Global Arguments TSeen {_} _ _ _.
Global Arguments TIn {_} _.
Global Arguments TCell {_} _ _ _ _ _ _.
Global Arguments TSeqCell {_} _ _ _.
Global Arguments TRiseCell {_} _ _ _ _ _.
Global Arguments TShare {_} _ _ _.
Global Arguments TTurn {_} _ _ _.
Global Arguments TWrote {_} _ _ _ _ _.
Global Arguments TCount {_} _ _.
Global Arguments THandle {_} _ _.
Global Arguments TOwn {_} _ _ _.
Global Arguments FToken {_} _.
Global Arguments FStake {_} _ _.
Global Arguments FInv {_} _ _.
Global Arguments FPure {_} _.

Definition CU8 {A} : tcode A Z := CInteger false 1 is_align_1.
Definition CU64 {A} : tcode A Z := CInteger false 8 is_align_8.

(** The part of a token, and the token at another part. A token with no
    part is the same at every part: [Count], a handle, an [Own], and a
    fact. *)
Definition token_part {A} (a : token A) : Qp :=
  match a with
  | TAccess _ _ _ q | TAlloc _ _ q | TShare _ _ q => q
  | _ => 1%Qp
  end.

Definition token_at {A} (a : token A) (q : Qp) : token A :=
  match a with
  | TAccess T l c _ => TAccess T l c q
  | TAlloc T l _ => TAlloc T l q
  | TShare l γ _ => TShare l γ q
  | a => a
  end.

Definition ftoken_part {A} (t : ftoken A) : Qp :=
  match t with
  | FToken a => token_part a
  | FStake _ (DfracOwn q) => q
  | _ => 1%Qp
  end.

Definition ftoken_at {A} (t : ftoken A) (q : Qp) : ftoken A :=
  match t with
  | FToken a => FToken (token_at a q)
  | FStake n (DfracOwn _) => FStake n (DfracOwn q)
  | t => t
  end.

(** The tokens that do not depend on what a thread has seen. *)
Definition token_objective {A} (a : token A) : Prop :=
  match a with
  | TAlloc _ _ _ | TCell _ _ _ _ _ _ | TSeqCell _ _ _ | TRiseCell _ _ _ _ _
  | TWrote _ _ _ _ _
  | TCount _ _
  | THandle _ _ | TOwn _ _ _ => True
  | _ => False
  end.

(** The codes over the erased atoms [A], and the codes of a program: over
    its own atoms, [mem_atom] of the model. *)
Definition codes (A : Type) : Type := prop (token A) stamp.
Abbreviation code := (codes mem_atom).

(** No code of a type has codes as its values: its index is a type smaller
    than the type of codes, as the type bound by [PExist] is. A field
    holds a code only as [FInv] does, as data whose meaning reaches no
    mask. *)
Fail Definition erases_a_code (A : Type) (f : codes A → gen_tree A)
    (Hf : Inj (=) (=) f) : tcode A (codes A) :=
  CErased (codes A) f Hf.
Fail Definition accesses_a_code (A : Type) (T : tcode A (codes A)) : Type := unit.

Section tokens.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ, !levGS Σ code}.
  Local Abbreviation vProp := (vProp Σ).
  Local Typeclasses Transparent access owned cell.
  Implicit Types (p : code) (V : view) (P : vProp) (q : Qp).

  (** ** What a code of a type means *)

  (** A token read at each part of the cell that holds it, as the former
      [token] of [types.v] asks: every part is timeless, and two parts
      join. *)
  Record partwise := Partwise {
    partwise_at :> Qp → vProp;
    #[global] partwise_timeless q :: Timeless (partwise_at q);
    #[global] partwise_joins :: Joins partwise_at;
  }.
  Global Arguments Partwise _ {_ _}.

  (** A token with no part, or a fact: the same at every part. *)
  Definition fixed P `{!Timeless P} : partwise := Partwise (λ _, P).

  (** Every token is timeless: a field of a type holds only such a
      token. *)
  Global Instance acell_timeless l γ rule z t V : Timeless (acell l γ rule z t V).
  Proof. rewrite /acell /wbody. apply _. Qed.
  Global Instance seqcell_timeless l γ z : Timeless (seqcell l γ z).
  Proof. rewrite /seqcell /wbody. apply _. Qed.
  Global Instance rcell_timeless l γ z t V : Timeless (rcell l γ z t V).
  Proof. rewrite /rcell /wbody. apply _. Qed.
  Global Instance aseen_timeless l γ q : Timeless (aseen l γ q).
  Proof. rewrite /aseen. apply _. Qed.
  Global Instance turn_timeless l γ t : Timeless (turn l γ t).
  Proof. rewrite /turn. apply _. Qed.
  Global Instance wrote_timeless l γ t z V : Timeless (wrote l γ t z V).
  Proof. rewrite /wrote. apply _. Qed.
  Global Instance count_auth_timeless γ o : Timeless (count_auth γ o).
  Proof. rewrite /count_auth. apply _. Qed.
  Global Instance count_frag_timeless γ q : Timeless (count_frag γ q).
  Proof. rewrite /count_frag. apply _. Qed.
  Global Instance stake_timeless n dq : Timeless (stake n dq : vProp).
  Proof. rewrite /stake. apply _. Qed.
  Global Instance invariant_timeless n c : Timeless (invariant n c : vProp).
  Proof. rewrite /invariant. apply _. Qed.

  Global Instance aseen_fractional l γ : Fractional (aseen l γ).
  Proof. intros p q. apply aseen_split. Qed.

  Global Instance stake_fractional n : Fractional (λ q, stake n (DfracOwn q) : vProp).
  Proof. intros p q. by rewrite /stake -embed_sep -own_op dfrac_op_own. Qed.

  (** [tsem T] is the type that [T] codes, with the map from the values
      of the code to the values of the type. *)
  Fixpoint tsem {B} (T : tcode mem_atom B) : { X : type Σ & B → ty_car X } :=
    match T in tcode _ B return { X : type Σ & B → ty_car X } with
    | CWord B f Hf => existT (word B f (Inj0:=Hf)) (λ b, b)
    | CRun B P k a f Hf Hk Ha Hak Hok g Hg L view HL =>
        existT (run B P k a f Hf Hk Ha Hak Hok g Hg L view HL) (λ b, b)
    | CInteger s k Hk => existT (integer s k Hk) (λ z, z)
    | CByte => existT byte_ty (λ b, b)
    | CRef T => existT (ref (projT1 (tsem T))) (λ l, l)
    | COptionRef T => existT (option_ref (projT1 (tsem T))) (λ o, o)
    | CUnaligned T => let s := tsem T in existT (unaligned (projT1 s)) (projT2 s)
    | CArray T n => let s := tsem T in
        existT (array (projT1 s) n)
          (fmap (λ c, match c with None => Uninit | Some v => Init (projT2 s v) end))
    | CRecord Ts => let s := tsems Ts in existT (record (projT1 s)) (projT2 s)
    | CErased B f Hf => existT (erased B f (Inj0:=Hf)) (λ b, b)
    | CTagged Ts w Hw => let ss := tsemc Ts in
        match decide (Z.of_nat (length (projT1 ss).2) < 256 ^ Z.of_nat w)%Z with
        | left Hn => existT (tagged (projT1 ss).1 (projT1 ss).2 w Hw Hn) (projT2 ss)
        | right _ => existT (untagged (projT1 ss).1 (projT1 ss).2 0) (projT2 ss)
        end
    | CUntagged Ts j => let ss := tsemc Ts in
        existT (untagged (projT1 ss).1 (projT1 ss).2 j) (projT2 ss)
    | CNiche Ts held at' width low => let ss := tsemc Ts in
        match decide (niche_ok (projT1 ss).1 (projT1 ss).2 held at' width) with
        | left Hok =>
            existT (niche (projT1 ss).1 (projT1 ss).2 held at' width low Hok) (projT2 ss)
        | right _ => existT (untagged (projT1 ss).1 (projT1 ss).2 0) (projT2 ss)
        end
    | CToken t p => existT (types.token (fsem t) p) (λ u, u)
    | CWhole t => existT (whole_token (fsem t (ftoken_part t))) (λ u, u)
    end
  with tsemc {B} (Ts : tcases mem_atom B) :
      { RRs : type Σ * list (type Σ) & B → ctors_car RRs.1 RRs.2 } :=
    match Ts in tcases _ B
      return { RRs : type Σ * list (type Σ) & B → ctors_car RRs.1 RRs.2 } with
    | CLast T => let s := tsem T in existT (projT1 s, []) (projT2 s)
    | CMore T Ts => let s := tsem T in let ss := tsemc Ts in
        existT (projT1 s, (projT1 ss).1 :: (projT1 ss).2)
          (λ b, match b with inl x => inl (projT2 s x) | inr y => inr (projT2 ss y) end)
    end
  with tsems {Bs} (Ts : tcodes mem_atom Bs) : { Xs : list (type Σ) & Bs → fields Xs } :=
    match Ts in tcodes _ Bs return { Xs : list (type Σ) & Bs → fields Xs } with
    | CNil => existT [] (λ u, u)
    | CCons T Ts => let s := tsem T in let ss := tsems Ts in
        existT (projT1 s :: projT1 ss) (λ '(v, vs), (projT2 s v, projT2 ss vs))
    end
  with token_sem (a : token mem_atom) : partwise :=
    match a with
    | TAccess T l c _ => let s := tsem T in
        Partwise (access (projT1 s) l
          (match c with None => Uninit | Some v => Init (projT2 s v) end))
    | TAlloc T l _ => Partwise (alloc (projT1 (tsem T)) l)
    | TAtomic l γ ζ m => fixed (AtomicPtsTo l γ ζ m)
    | TSeen l γ ζ => fixed (AtomicSeen l γ ζ)
    | TIn V => fixed (⊒V)
    | TCell l γ rule z t V => fixed (acell l γ rule z t V)
    | TSeqCell l γ z => fixed (seqcell l γ z)
    | TRiseCell l γ z t V => fixed (rcell l γ z t V)
    | TShare l γ _ => Partwise (aseen l γ)
    | TTurn l γ t => fixed (turn l γ t)
    | TWrote l γ t z V => fixed (wrote l γ t z V)
    | TCount γ o => fixed (count_auth γ o)
    | THandle γ q => fixed (count_frag γ q)
    | TOwn L γ a => fixed (ghost.Own L γ a)
    end
  with fsem (t : ftoken mem_atom) : partwise :=
    match t with
    | FToken a => token_sem a
    | FStake n (DfracOwn _) => Partwise (λ q, stake n (DfracOwn q))
    | FStake n dq => fixed (stake n dq)
    | FInv n c => fixed (invariant n c)
    | FPure φ => fixed ⌜φ⌝
    end.

  Definition tinterp {B} (T : tcode mem_atom B) : type Σ := projT1 (tsem T).
  Definition tval {B} (T : tcode mem_atom B) : B → ty_car (tinterp T) :=
    projT2 (tsem T).
  Definition tinterps {Bs} (Ts : tcodes mem_atom Bs) : list (type Σ) :=
    projT1 (tsems Ts).

  Definition tcontent {B} (T : tcode mem_atom B) (c : option B) :
      content (tinterp T) :=
    match c with None => Uninit | Some v => Init (tval T v) end.

  (** A token, and what a field of no bits holds, at its own part. *)
  Definition token_interp (a : token mem_atom) : vProp := token_sem a (token_part a).
  Definition ftoken_interp (t : ftoken mem_atom) : vProp := fsem t (ftoken_part t).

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
    - destruct a; try done; rewrite /token_interp /= /alloc; apply _.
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
    iPoseProof (H V ∅) as "H". rewrite /= /token_interp /= !monPred_at_in.
    by iApply "H".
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

  Lemma access_code {B} (T : tcode mem_atom B) l c q :
    interp mask (PAtom (TAccess T l c q)) ⊣⊢ access (tinterp T) l (tcontent T c) q.
  Proof. done. Qed.

  (** ** An [Own] of [std/ghost.lus] *)

  (** An [Own] of any algebra over the erased values is a code, and an
      objective one: it is a content of an invariant of every kind. *)
  Lemma own_code (L : algebra erasure) γ a :
    interp mask (PAtom (TOwn L γ a)) ⊣⊢ ghost.Own L γ a.
  Proof. done. Qed.

  Lemma own_code_objective (L : algebra erasure) γ a : objective (PAtom (TOwn L γ a)).
  Proof. done. Qed.

  Lemma access_u64_code l (z : Z) q :
    interp mask (PAtom (TAccess CU64 l (Some z) q)) ⊣⊢ access u64 l (Init z) q.
  Proof. done. Qed.

  (** ** The reading of each former *)

  Implicit Types (a : token mem_atom) (t : ftoken mem_atom).

  (** A code of a type reads as the former of [types.v] that it names, and
      the codes of the fields of a record as the types of its fields. So
      the access to a type made of these formers is a code. *)
  Lemma tinterp_word B f Hf : tinterp (CWord B f Hf) = word B f (Inj0:=Hf).
  Proof. done. Qed.
  Lemma tinterp_run B (Pr : B → Prop) k al f Hf Hk Ha Hak Hok g Hg L view HL :
    tinterp (CRun B Pr k al f Hf Hk Ha Hak Hok g Hg L view HL) =
    run B Pr k al f Hf Hk Ha Hak Hok g Hg L view HL.
  Proof. done. Qed.
  Lemma tinterp_integer signed k Hk :
    tinterp (CInteger signed k Hk) = integer signed k Hk.
  Proof. done. Qed.
  Lemma tinterp_byte : tinterp CByte = byte_ty.
  Proof. done. Qed.
  Lemma tinterp_ref {B} (T : tcode mem_atom B) : tinterp (CRef T) = ref (tinterp T).
  Proof. done. Qed.
  Lemma tinterp_option_ref {B} (T : tcode mem_atom B) :
    tinterp (COptionRef T) = option_ref (tinterp T).
  Proof. done. Qed.
  Lemma tinterp_unaligned {B} (T : tcode mem_atom B) :
    tinterp (CUnaligned T) = unaligned (tinterp T).
  Proof. done. Qed.
  Lemma tinterp_array {B} (T : tcode mem_atom B) n :
    tinterp (CArray T n) = array (tinterp T) n.
  Proof. done. Qed.
  Lemma tinterp_record {Bs} (Ts : tcodes mem_atom Bs) :
    tinterp (CRecord Ts) = record (tinterps Ts).
  Proof. done. Qed.
  Lemma tinterps_nil : tinterps CNil = [].
  Proof. done. Qed.
  Lemma tinterps_cons {B Bs} (T : tcode mem_atom B) (Ts : tcodes mem_atom Bs) :
    tinterps (CCons T Ts) = tinterp T :: tinterps Ts.
  Proof. done. Qed.
  Lemma tinterp_erased B (f : B → erasure) Hf :
    tinterp (CErased B f Hf) = erased B f (Inj0:=Hf).
  Proof. done. Qed.
  (** The codes of the constructors read as their records, the first and
      the others. *)
  Definition tinterpc {B} (Ts : tcases mem_atom B) : type Σ * list (type Σ) :=
    projT1 (tsemc Ts).
  Lemma tinterpc_last {B} (T : tcode mem_atom B) : tinterpc (CLast T) = (tinterp T, []).
  Proof. done. Qed.
  Lemma tinterpc_more {B Bs} (T : tcode mem_atom B) (Ts : tcases mem_atom Bs) :
    tinterpc (CMore T Ts) = (tinterp T, (tinterpc Ts).1 :: (tinterpc Ts).2).
  Proof. done. Qed.
  Lemma tinterp_tagged {B} (Ts : tcases mem_atom B) w Hw Hn :
    tinterp (CTagged Ts w Hw) = tagged (tinterpc Ts).1 (tinterpc Ts).2 w Hw Hn.
  Proof. rewrite /tinterp /=. by rewrite decide_True_pi. Qed.
  Lemma tinterp_untagged {B} (Ts : tcases mem_atom B) j :
    tinterp (CUntagged Ts j) = untagged (tinterpc Ts).1 (tinterpc Ts).2 j.
  Proof. done. Qed.
  (** Where the niche shape applies, the code is read as it. The facts it
      asks are decided on the records, so some proof of them is the one
      the reading holds. *)
  Lemma tinterp_niche {B} (Ts : tcases mem_atom B) held at' width low :
    niche_ok (tinterpc Ts).1 (tinterpc Ts).2 held at' width →
    ∃ Hok, tinterp (CNiche Ts held at' width low) =
      niche (tinterpc Ts).1 (tinterpc Ts).2 held at' width low Hok.
  Proof.
    intros Hok. rewrite /tinterp /=. rewrite /tinterpc.
    destruct (decide _) as [Hok'|]; [by exists Hok'|done].
  Qed.
  Lemma tinterp_token t (p : Qp) : tinterp (CToken t p) = types.token (fsem t) p.
  Proof. done. Qed.
  Lemma tinterp_whole t : tinterp (CWhole t) = whole_token (ftoken_interp t).
  Proof. done. Qed.

  (** [Access] and [Alloc] as fields are [access_token] and [alloc_token]. *)
  Lemma tinterp_access_token {B} (T : tcode mem_atom B) l c q (p : Qp) :
    tinterp (CToken (FToken (TAccess T l c q)) p) =
    access_token (tinterp T) l (tcontent T c) p.
  Proof. done. Qed.
  Lemma tinterp_alloc_token {B} (T : tcode mem_atom B) l q (p : Qp) :
    tinterp (CToken (FToken (TAlloc T l q)) p) = alloc_token (tinterp T) l p.
  Proof. done. Qed.

  (** A value of an array is the contents of its cells, and a value of a
      record the values of its fields. *)
  Lemma tval_array {B} (T : tcode mem_atom B) n (cs : list (option B)) :
    tval (CArray T n) cs = tcontent T <$> cs.
  Proof. done. Qed.
  Lemma tval_record_cons {B Bs} (T : tcode mem_atom B) (Ts : tcodes mem_atom Bs)
      (v : B) (vs : Bs) :
    tval (CRecord (CCons T Ts)) (v, vs) = (tval T v, tval (CRecord Ts) vs).
  Proof. done. Qed.

  (** ** A token inside a content *)

  (** What a field of no bits holds, as the code a content holds. *)
  Definition ftoken_code (t : ftoken mem_atom) : code :=
    match t with
    | FToken a => PAtom a
    | FStake n dq => PStake n dq
    | FInv n c => PInv n c
    | FPure φ => PPure φ
    end.

  (** At the part [q] of its cell, a field holds its token at the part
      [q]: the code of that token. *)
  Lemma fsem_code t q : fsem t q ⊣⊢ interp mask (ftoken_code (ftoken_at t q)).
  Proof. destruct t as [a|n [?| |?]| |]; [destruct a|..]; done. Qed.

  (** At its own part, it is its code. *)
  Lemma ftoken_interp_code t : ftoken_interp t ⊣⊢ interp mask (ftoken_code t).
  Proof. destruct t as [a|n [?| |?]| |]; [destruct a|..]; done. Qed.

  (** A token is timeless, so is what a field of no bits holds. *)
  Global Instance token_interp_timeless a : Timeless (token_interp a).
  Proof. apply _. Qed.
  Global Instance ftoken_interp_timeless t : Timeless (ftoken_interp t).
  Proof. apply _. Qed.

  (** A field whose token has a part that splits is cut by part, as
      [Splits] of [lang.md] 3.7 asks of a [Stake], a [Seen] and an
      [Alloc]. *)
  Lemma token_code_splits t (p : Qp) : Fractional (fsem t) → Splits (tinterp (CToken t p)).
  Proof. apply token_splits. Qed.

  Global Instance stake_code_splits n q (p : Qp) :
    Splits (tinterp (CToken (FStake n (DfracOwn q)) p)).
  Proof. apply token_code_splits, _. Qed.
  Global Instance share_code_splits l γ q (p : Qp) :
    Splits (tinterp (CToken (FToken (TShare l γ q)) p)).
  Proof. apply token_code_splits, _. Qed.
  Global Instance alloc_code_splits {B} (T : tcode mem_atom B) l q (p : Qp) :
    Splits (tinterp (CToken (FToken (TAlloc T l q)) p)).
  Proof. apply token_code_splits, _. Qed.

  (** The whole access to a [u8] is the cell of the machine, which holds
      its number. This is where a cell becomes an atomic cell of one byte:
      the mark of its block and its flag are dropped, and it is not freed
      after. *)
  Lemma access_u8_own l (z : Z) : access u8 l (Init z) 1 ⊢ l ↦ #z.
  Proof.
    iIntros "[_ [(%ws & Hl & [%Hz ->]) _]]".
    rewrite /= /num_bytes /= cells_singleton. iDestruct "Hl" as "[Hl _]".
    rewrite /byte_of Z.pow_0_r Z.div_1_r Z.mod_small; [done|].
    rewrite /in_width /= in Hz. lia.
  Qed.
End tokens.
