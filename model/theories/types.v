(** The reading of the types of memory.

    A type of the language is read as a count of cells, a relation between
    a value, a part and the words of those cells, and which of the cells a
    value fills. A content is empty or holds a value. An access is a run of
    cells, what the content says of their words, and which are full. *)

From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From gpfsl.logic Require Import lifting proofmode.
From luminus Require Export machine.
From iris.prelude Require Import options.

Section types.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (l : loc) (q : Qp) (w : val) (ws : list val) (n : nat).

  (** * A type *)

  (** [ty_car] is the values of the type, as a content names them: every
      field, erased or not. [ty_size] is its length in cells. [ty_rep v q ws]
      says that [ws] are the words of [v] in the program, and holds the part
      [q] of every token [v] holds. A value held by the program, in
      registers, is its words with [ty_rep v 1]. [ty_fill v] says, cell by
      cell, whether [v] fills the cell: a value fills its cells, but for
      an array, whose value has an empty cell where its element is empty. *)
  Record type := Ty {
    ty_car : Type;
    ty_size : nat;
    ty_rep : ty_car → Qp → list val → vProp;
    ty_fill : ty_car → list bool;
    ty_rep_size v q ws : ty_rep v q ws ⊢ ⌜length ws = ty_size⌝;
    ty_fill_size v q ws : ty_rep v q ws ⊢ ⌜length (ty_fill v) = ty_size⌝;
    ty_rep_timeless v q ws : Timeless (ty_rep v q ws);
  }.
  Global Existing Instance ty_rep_timeless.

  (** A type of class [*]: a value holds no token, so its relation is a
      fact that no part changes. *)
  Class Copy (T : type) := {
    #[global] copy_persistent v q ws :: Persistent (ty_rep T v q ws);
    copy_part v q q' ws : ty_rep T v q ws ⊢ ty_rep T v q' ws;
  }.

  (** A type whose tokens all have a part. An access to it is cut by
      part. *)
  Class Splits (T : type) :=
    #[global] splits v ws :: Fractional (λ q, ty_rep T v q ws).

  (** A type whose value is known from its words and its tokens. *)
  Class Agrees (T : type) :=
    agrees v1 v2 q1 q2 ws : ty_rep T v1 q1 ws -∗ ty_rep T v2 q2 ws -∗ ⌜v1 = v2⌝.

  (** A type whose values fill every cell: it holds no array. *)
  Class Fills (T : type) :=
    fills_all v : ty_fill T v = replicate (ty_size T) true.

  Global Instance copy_splits T : Copy T → Splits T.
  Proof.
    intros ? v ws p q. iSplit.
    - iIntros "#H". iSplit; by iApply (copy_part with "H").
    - iIntros "[#H _]". by iApply (copy_part with "H").
  Qed.

  (** * A content and an access *)

  (** [Content(T)]: empty, or a value. *)
  Inductive content (T : type) :=
    | Uninit
    | Init (v : ty_car T).
  Global Arguments Uninit {_}.
  Global Arguments Init {_} _.

  (** What a content says of the words of its cell. An empty cell holds
      words nobody knows. *)
  Definition content_rep T (c : content T) q ws : vProp :=
    match c with
    | Uninit => ⌜length ws = ty_size T⌝
    | Init v => ty_rep T v q ws
    end.

  (** Which cells a content fills. An empty content fills none. *)
  Definition content_fill T (c : content T) : list bool :=
    match c with
    | Uninit => replicate (ty_size T) false
    | Init v => ty_fill T v
    end.

  (** The part [q] of a run of cells at [l], whose words satisfy [A] and
      whose flags are [bs]. *)
  Definition owned l q (A : list val → vProp) (bs : list bool) : vProp :=
    (∃ ws, cells l q ws ∗ A ws) ∗ fills l q bs.

  (** [Access(at, content, part)]: the part [q] of the cells of [T] at
      [l], with the words the content says, the part [q] of every token
      the content holds, and the cells full where the content fills them. *)
  Definition access T l (c : content T) q : vProp :=
    owned l q (content_rep T c q) (content_fill T c).

  (** [Alloc(at, part)], by the heap: the part [q] of the right to free
      the block that starts at [l]. *)
  Definition alloc T l q : vProp := block l (ty_size T) q.

  (** [Heap], the state of the allocator. The allocator of the machine
      keeps nothing, so the token only puts its calls in an order. *)
  Definition heap : vProp := True.

  Global Instance content_rep_timeless T c q ws :
    Timeless (content_rep T c q ws).
  Proof. destruct c; apply _. Qed.
  Global Instance access_timeless T l c q : Timeless (access T l c q).
  Proof. apply _. Qed.
  Global Instance alloc_timeless T l q : Timeless (alloc T l q).
  Proof. apply _. Qed.

  Lemma content_rep_size T c q ws :
    content_rep T c q ws ⊢ ⌜length ws = ty_size T⌝.
  Proof. destruct c; [done|apply ty_rep_size]. Qed.

  Lemma content_fill_size T c q ws :
    content_rep T c q ws ⊢ ⌜length (content_fill T c) = ty_size T⌝.
  Proof.
    destruct c; simpl; [|apply ty_fill_size].
    iIntros "_". by rewrite length_replicate.
  Qed.

  (** Two runs of cells side by side. Every access to a record or to an
      array is cut and mended by this. *)
  Lemma owned_split l q (A B : list val → vProp) bs1 bs2 (n : nat) :
    (∀ ws, A ws ⊢ ⌜length ws = n⌝) →
    (∀ ws, A ws ⊢ ⌜length bs1 = n⌝) →
    owned l q (λ ws, ∃ ws1 ws2, ⌜ws = ws1 ++ ws2⌝ ∗ A ws1 ∗ B ws2)%I
      (bs1 ++ bs2) ⊣⊢
    owned l q A bs1 ∗ owned (l >> n) q B bs2.
  Proof.
    intros HA HA'. rewrite /owned fills_app. iSplit.
    - iIntros "[(%ws & Hl & %ws1 & %ws2 & -> & HA & HB) [Hf1 Hf2]]".
      iDestruct (HA with "HA") as %<-. iDestruct (HA' with "HA") as %->.
      rewrite cells_app. iDestruct "Hl" as "[H1 H2]". iFrame.
    - iIntros "[[(%ws1 & H1 & HA) Hf1] [(%ws2 & H2 & HB) Hf2]]".
      iDestruct (HA with "HA") as %<-. iDestruct (HA' with "HA") as %->.
      iFrame "Hf1 Hf2". iExists (ws1 ++ ws2). rewrite cells_app. by iFrame.
  Qed.

  (** * Words *)

  (** A type of one cell whose value is its word: a machine integer, an
      address. *)
  Program Definition word (A : Type) (f : A → val) : type := {|
    ty_car := A;
    ty_size := 1;
    ty_rep a q ws := ⌜ws = [f a]⌝%I;
    ty_fill _ := [true];
  |}.
  Next Obligation. by iIntros (A f a q ws ->). Qed.
  Next Obligation. by iIntros (A f a q ws ->). Qed.

  Global Instance word_fills A f : Fills (word A f).
  Proof. done. Qed.

  Global Instance word_copy A f : Copy (word A f).
  Proof. split; [apply _|done]. Qed.
  Global Instance word_agrees A f : Inj (=) (=) f → Agrees (word A f).
  Proof. iIntros (? a1 a2 q1 q2 ws -> [= ?%(inj f)]). done. Qed.

  (** A machine integer. *)
  Definition int : type := word Z (λ z, #z).
  (** [Ref(T)]: a location. It is one word, and no word of it is the zero. *)
  Definition ref : type := word loc (λ l, #l).
  (** [Option(Ref(T))]: one word, and [.None] is the zero. *)
  Definition option_ref : type :=
    word (option loc) (λ o, match o with None => #0 | Some l => #l end).

  Global Instance int_agrees : Agrees int.
  Proof. apply word_agrees. by intros ?? [= ?]. Qed.
  Global Instance ref_agrees : Agrees ref.
  Proof. apply word_agrees. by intros ?? [= ?]. Qed.
  Global Instance option_ref_agrees : Agrees option_ref.
  Proof. apply word_agrees. intros [?|] [?|] ?; by simplify_eq. Qed.

  (** An erased field: a value the content names and no cell holds. *)
  Program Definition erased (A : Type) : type := {|
    ty_car := A;
    ty_size := 0;
    ty_rep a q ws := ⌜ws = []⌝%I;
    ty_fill _ := [];
  |}.
  Next Obligation. by iIntros (A a q ws ->). Qed.
  Next Obligation. by iIntros (A a q ws ->). Qed.

  Global Instance erased_fills A : Fills (erased A).
  Proof. done. Qed.

  Global Instance erased_copy A : Copy (erased A).
  Proof. split; [apply _|done]. Qed.

  (** * Tokens *)

  (** A token with a part, as a type: no cell, and the part of the cell
      scales the part of the token. *)
  Program Definition token (P : Qp → vProp) `{!∀ q, Timeless (P q)} (p : Qp) :
      type := {|
    ty_car := unit;
    ty_size := 0;
    ty_rep _ q ws := (⌜ws = []⌝ ∗ P (q * p)%Qp)%I;
    ty_fill _ := [];
  |}.
  Next Obligation. by iIntros (P ? p [] q ws) "[-> _]". Qed.
  Next Obligation. by iIntros (P ? p [] q ws) "_". Qed.

  Global Instance token_fills P `{!∀ q, Timeless (P q)} p : Fills (token P p).
  Proof. done. Qed.

  Global Instance token_splits P `{!∀ q, Timeless (P q)} p :
    Fractional P → Splits (token P p).
  Proof.
    intros HP [] ws q1 q2. rewrite /= Qp.mul_add_distr_r HP. iSplit.
    - iIntros "[#$ [$ $]]".
    - iIntros "[[$ $] [_ $]]".
  Qed.
  Global Instance token_agrees P `{!∀ q, Timeless (P q)} p : Agrees (token P p).
  Proof. intros [] [] ???. by iIntros "_ _". Qed.

  (** A token with no part, as a type. It is in a content only when the
      access is whole. *)
  Program Definition whole_token (P : vProp) `{!Timeless P} : type := {|
    ty_car := unit;
    ty_size := 0;
    ty_rep _ q ws := (⌜ws = []⌝ ∗ ⌜q = 1%Qp⌝ ∗ P)%I;
    ty_fill _ := [];
  |}.
  Next Obligation. by iIntros (P ? [] q ws) "[-> _]". Qed.
  Next Obligation. by iIntros (P ? [] q ws) "_". Qed.

  (** * A record *)

  (** The values of a record: one for each field, in the order the fields
      are declared. *)
  Fixpoint fields (Ts : list type) : Type :=
    match Ts with
    | [] => unit
    | T :: Ts => (ty_car T * fields Ts)%type
    end.

  Fixpoint fields_size (Ts : list type) : nat :=
    match Ts with
    | [] => O
    | T :: Ts => (ty_size T + fields_size Ts)%nat
    end.

  (** The words of a record are the words of its fields, one after the
      other. *)
  Fixpoint fields_rep (Ts : list type) : fields Ts → Qp → list val → vProp :=
    match Ts with
    | [] => λ _ _ ws, ⌜ws = []⌝%I
    | T :: Ts => λ vs q ws,
      (∃ ws1 ws2, ⌜ws = ws1 ++ ws2⌝ ∗
        ty_rep T vs.1 q ws1 ∗ fields_rep Ts vs.2 q ws2)%I
    end.

  Lemma fields_rep_size Ts vs q ws :
    fields_rep Ts vs q ws ⊢ ⌜length ws = fields_size Ts⌝.
  Proof.
    revert vs ws. induction Ts as [|T Ts IH]; intros vs ws; simpl.
    - by iIntros (->).
    - iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
      iDestruct (ty_rep_size with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite length_app. lia.
  Qed.

  Global Instance fields_rep_timeless Ts vs q ws :
    Timeless (fields_rep Ts vs q ws).
  Proof. revert vs ws. induction Ts; intros; apply _. Qed.

  (** A record fills the cells its fields fill. *)
  Fixpoint fields_fill (Ts : list type) : fields Ts → list bool :=
    match Ts with
    | [] => λ _, []
    | T :: Ts => λ vs, ty_fill T vs.1 ++ fields_fill Ts vs.2
    end.

  Lemma fields_fill_size Ts vs q ws :
    fields_rep Ts vs q ws ⊢ ⌜length (fields_fill Ts vs) = fields_size Ts⌝.
  Proof.
    revert vs ws. induction Ts as [|T Ts IH]; intros vs ws; simpl.
    - by iIntros (->).
    - iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
      iDestruct (ty_fill_size with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite length_app. lia.
  Qed.

  Program Definition record (Ts : list type) : type := {|
    ty_car := fields Ts;
    ty_size := fields_size Ts;
    ty_rep := fields_rep Ts;
    ty_fill := fields_fill Ts;
  |}.
  Next Obligation. apply fields_rep_size. Qed.
  Next Obligation. apply fields_fill_size. Qed.

  Global Instance record_fills Ts : TCForall Fills Ts → Fills (record Ts).
  Proof.
    intros HTs vs. revert vs. induction HTs as [|T Ts HT ? IH]; intros vs;
      simpl; [done|].
    rewrite replicate_add. f_equal; [apply HT|apply IH].
  Qed.

  Global Instance record_copy Ts : TCForall Copy Ts → Copy (record Ts).
  Proof.
    intros HTs. split.
    - intros vs q ws. revert vs ws.
      induction HTs; intros vs ws; simpl; apply _.
    - intros vs q q' ws. revert vs ws.
      induction HTs as [|T Ts ? ? IH]; intros vs ws; simpl; [done|].
      iIntros "(%ws1 & %ws2 & -> & H1 & H2)". iExists _, _. iSplit; [done|].
      iSplitL "H1"; [by iApply copy_part|by iApply IH].
  Qed.

  Global Instance record_splits Ts : TCForall Splits Ts → Splits (record Ts).
  Proof.
    intros HTs vs ws. revert vs ws.
    induction HTs as [|T Ts ? ? IH]; intros vs ws p q; simpl.
    { iSplit; [iIntros "#$"|iIntros "[$ _]"]. }
    iSplit.
    - iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
      iDestruct (splits with "H1") as "[H1 H1']".
      iDestruct (IH with "H2") as "[H2 H2']".
      iSplitL "H1 H2"; iExists _, _; by iFrame.
    - iIntros "[(%ws1 & %ws2 & -> & H1 & H2) (%ws1' & %ws2' & %Heq & H1' & H2')]".
      iDestruct (ty_rep_size with "H1") as %?.
      iDestruct (ty_rep_size with "H1'") as %?.
      apply app_inj_1 in Heq as [<- <-]; [|congruence].
      iExists _, _. iSplit; [done|].
      iSplitL "H1 H1'"; [iApply splits|iApply IH]; iFrame.
  Qed.

  Global Instance record_agrees Ts : TCForall Agrees Ts → Agrees (record Ts).
  Proof.
    intros HTs. induction HTs as [|T Ts HT ? IH]; intros vs1 vs2 q1 q2 ws.
    { destruct vs1, vs2. by iIntros "_ _". }
    destruct vs1 as [v1 vs1], vs2 as [v2 vs2]; simpl.
    iIntros "(%ws1 & %ws2 & -> & H1 & H2) (%ws1' & %ws2' & %Heq & H1' & H2')".
    iDestruct (ty_rep_size with "H1") as %?.
    iDestruct (ty_rep_size with "H1'") as %?.
    apply app_inj_1 in Heq as [<- <-]; [|congruence].
    iDestruct (HT with "H1 H1'") as %->.
    by iDestruct (IH with "H2 H2'") as %->.
  Qed.

  (** The layout of a record is the offset of each of its fields, in
      cells. The model asks one thing of it: the fields tile the record.
      The first is at [o], and each next one starts where the one before
      it ends. *)
  Fixpoint tiles (o : nat) (Ts : list type) (os : list nat) : Prop :=
    match Ts, os with
    | [], [] => True
    | T :: Ts, o' :: os => o' = o ∧ tiles (o + ty_size T) Ts os
    | _, _ => False
    end.

  (** One content for each field. *)
  Fixpoint contents (Ts : list type) : Type :=
    match Ts with
    | [] => unit
    | T :: Ts => (content T * contents Ts)%type
    end.

  Fixpoint inits (Ts : list type) : fields Ts → contents Ts :=
    match Ts with
    | [] => λ _, ()
    | T :: Ts => λ vs, (Init vs.1, inits Ts vs.2)
    end.

  Fixpoint uninits (Ts : list type) : contents Ts :=
    match Ts with
    | [] => ()
    | T :: Ts => (Uninit, uninits Ts)
    end.

  (** One access for each field of the record at [l], each at its offset
      and all at one part. *)
  Fixpoint accesses (Ts : list type) (os : list nat) l :
      contents Ts → Qp → vProp :=
    match Ts with
    | [] => λ _ _, True%I
    | T :: Ts => λ cs q,
      match os with
      | [] => False%I
      | o :: os => (access T (l >> o) cs.1 q ∗ accesses Ts os l cs.2 q)%I
      end
    end.

  (** * An array *)

  (** The content of an array is the list of the contents of its cells. *)
  Fixpoint array_rep (T : type) (cs : list (content T)) q ws : vProp :=
    match cs with
    | [] => ⌜ws = []⌝
    | c :: cs =>
      ∃ ws1 ws2, ⌜ws = ws1 ++ ws2⌝ ∗
        content_rep T c q ws1 ∗ array_rep T cs q ws2
    end.

  Lemma array_rep_size T cs q ws :
    array_rep T cs q ws ⊢ ⌜length ws = (length cs * ty_size T)%nat⌝.
  Proof.
    revert ws. induction cs as [|c cs IH]; intros ws; simpl.
    - by iIntros (->).
    - iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
      iDestruct (content_rep_size with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite length_app. lia.
  Qed.

  Global Instance array_rep_timeless T cs q ws : Timeless (array_rep T cs q ws).
  Proof. revert ws. induction cs; intros; apply _. Qed.

  (** An array fills the cells its full elements fill. *)
  Fixpoint array_fill (T : type) (cs : list (content T)) : list bool :=
    match cs with
    | [] => []
    | c :: cs => content_fill T c ++ array_fill T cs
    end.

  Lemma array_fill_size T cs q ws :
    array_rep T cs q ws ⊢
    ⌜length (array_fill T cs) = (length cs * ty_size T)%nat⌝.
  Proof.
    revert ws. induction cs as [|c cs IH]; intros ws; simpl.
    - by iIntros (->).
    - iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
      iDestruct (content_fill_size with "H1") as %?.
      iDestruct (IH with "H2") as %?. iPureIntro.
      rewrite length_app. lia.
  Qed.

  (** [Array(T, n)]: [n] times [T], with nothing between two elements. *)
  Program Definition array (T : type) (n : nat) : type := {|
    ty_car := list (content T);
    ty_size := n * ty_size T;
    ty_rep cs q ws := (⌜length cs = n⌝ ∗ array_rep T cs q ws)%I;
    ty_fill := array_fill T;
  |}.
  Next Obligation.
    iIntros (T n cs q ws) "[<- H]". iApply (array_rep_size with "H").
  Qed.
  Next Obligation.
    iIntros (T n cs q ws) "[<- H]". iApply (array_fill_size with "H").
  Qed.

  Global Instance array_splits T n : Splits T → Splits (array T n).
  Proof.
    intros HT cs ws p q. simpl.
    assert (array_rep T cs (p + q) ws ⊣⊢
      array_rep T cs p ws ∗ array_rep T cs q ws) as ->.
    { revert ws. induction cs as [|c cs IH]; intros ws; simpl.
      { iSplit; [iIntros "#$"|iIntros "[$ _]"]. }
      iSplit.
      - iIntros "(%ws1 & %ws2 & -> & H1 & H2)".
        iDestruct (IH with "H2") as "[H2 H2']".
        iAssert (content_rep T c p ws1 ∗ content_rep T c q ws1)%I
          with "[H1]" as "[H1 H1']".
        { destruct c; simpl; [by iDestruct "H1" as "#$"|by iApply splits]. }
        iSplitL "H1 H2"; iExists _, _; by iFrame.
      - iIntros "[(%ws1 & %ws2 & -> & H1 & H2) (%ws1' & %ws2' & %Heq & H1' & H2')]".
        iDestruct (content_rep_size with "H1") as %?.
        iDestruct (content_rep_size with "H1'") as %?.
        apply app_inj_1 in Heq as [<- <-]; [|congruence].
        iExists _, _. iSplit; [done|]. iSplitL "H1 H1'".
        + destruct c; simpl; [done|]. iApply splits. iFrame.
        + iApply IH. iFrame. }
    iSplit.
    - iIntros "[#$ [$ $]]".
    - iIntros "[[$ $] [_ $]]".
  Qed.

  (** The address of the cell [i] of an array, and the address of the
      range that starts at its cell [from]. The count of a range is in its
      type only. *)
  Definition at_cell (T : type) l (i : nat) : loc := l >> (i * ty_size T)%nat.
  Definition at_offset (T : type) l (from : nat) : loc :=
    l >> (from * ty_size T)%nat.

  (** * The tokens of memory, as types *)

  (** A field of type [Access(at, content, part)]. *)
  Definition access_token T l (c : content T) (p : Qp) : type :=
    token (access T l c) p.
  (** A field of type [Alloc(at, part)]. *)
  Definition alloc_token T l (p : Qp) : type := token (alloc T l) p.
End types.

Global Arguments type : clear implicits.
Global Arguments content {_} _.
Global Arguments Uninit {_ _}.
Global Arguments Init {_ _} & _.
Global Typeclasses Opaque owned access alloc heap.
