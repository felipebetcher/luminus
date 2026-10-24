(** The algebras of [std/ghost.lus], and one camera that holds the pieces
    of every one of them.

    An [Algebra(M)] of the library is [algebra M]: a join, what is valid,
    and a core, with the laws of [RAMixin] one for one. An [Own] of an
    algebra may be in the content of an invariant, and a content is a code,
    made before the logic is. So the camera of an [Own] cannot be the
    algebra's own: it is one camera for all of them, [piecesR M].

    A value of [piecesR M] is a list of pieces, each an algebra and a
    value. The join of two lists is the two lists. A list is valid when
    every piece is of one algebra and the join of the values is valid
    there. Two lists are equal when they are of the same algebras and
    their values join to the same value at each: so [[(A, join a b)]] and
    [[(A, a); (A, b)]] are equal, and an [Own] of a join is the two
    [Own]. Two pieces of two algebras at one name join to a list that is
    not valid, which no holder has. *)

From iris.algebra Require Import stepindex_finite cmra updates.
From iris.prelude Require Import options.

(** [Algebra(M)], field for field. *)
Record algebra (M : Type) := Algebra {
  alg_join : M → M → M;
  alg_valid : M → Prop;
  alg_core : M → M;
  alg_core_more : M → M → M;
  alg_assoc a b c : alg_join (alg_join a b) c = alg_join a (alg_join b c);
  alg_comm a b : alg_join a b = alg_join b a;
  alg_valid_part a b : alg_valid (alg_join a b) → alg_valid a;
  alg_core_left a : alg_join (alg_core a) a = a;
  alg_core_twice a : alg_core (alg_core a) = alg_core a;
  alg_core_grows a b :
    alg_core (alg_join a b) = alg_join (alg_core a) (alg_core_more a b);
}.
Global Arguments alg_join {_} _ _ _.
Global Arguments alg_valid {_} _ _.
Global Arguments alg_core {_} _ _.
Global Arguments alg_core_more {_} _ _ _.

(** A value is itself joined with its core. *)
Lemma alg_join_core {M} (A : algebra M) a : alg_join A a (alg_core A a) = a.
Proof. by rewrite (alg_comm _ A) (alg_core_left _ A). Qed.

(** A list of pieces. *)
Record pieces (M : Type) := Pieces { pieces_list : list (algebra M * M) }.
Global Arguments Pieces {_} _.
Global Arguments pieces_list {_} _.

Section pieces.
  Context {M : Type}.
  Implicit Types (A : algebra M) (a b c : M) (x y z : option M).
  Implicit Types (xs ys zs : list (algebra M * M)) (p q r : pieces M).

  (** The join of two values that may be missing. *)
  Definition join_opt A x y : option M :=
    match x, y with
    | Some a, Some b => Some (alg_join A a b)
    | Some a, None => Some a
    | None, y => y
    end.

  (** The join of the values of a list, read at [A]. *)
  Fixpoint join_all A xs : option M :=
    match xs with
    | [] => None
    | pc :: xs => join_opt A (Some pc.2) (join_all A xs)
    end.

  (** Every piece of the list is of [A]. *)
  Definition all_of A xs : Prop := Forall (λ pc, pc.1 = A) xs.

  Lemma join_opt_comm A x y : join_opt A x y = join_opt A y x.
  Proof.
    destruct x as [a|], y as [b|]; simpl; [|done..]. by rewrite (alg_comm _ A a b).
  Qed.

  Lemma join_opt_assoc A x y z :
    join_opt A x (join_opt A y z) = join_opt A (join_opt A x y) z.
  Proof.
    destruct x as [a|], y as [b|], z as [c|]; simpl; try done.
    by rewrite (alg_assoc _ A a b c).
  Qed.

  Lemma join_all_app A xs ys :
    join_all A (xs ++ ys) = join_opt A (join_all A xs) (join_all A ys).
  Proof.
    induction xs as [|pc xs IH]; [done|]. cbn [join_all app]. by rewrite IH join_opt_assoc.
  Qed.

  Lemma join_all_cons_some A pc xs : ∃ a, join_all A (pc :: xs) = Some a.
  Proof. simpl. destruct (join_all A xs); eauto. Qed.

  Lemma all_of_app A xs ys : all_of A (xs ++ ys) ↔ all_of A xs ∧ all_of A ys.
  Proof. apply Forall_app. Qed.

  (** ** The camera *)

  Local Instance pieces_equiv : Equiv (pieces M) := λ p q,
    ∀ A, (all_of A (pieces_list p) ↔ all_of A (pieces_list q)) ∧
      (all_of A (pieces_list p) →
        join_all A (pieces_list p) = join_all A (pieces_list q)).

  Local Instance pieces_equivalence : Equivalence (≡@{pieces M}).
  Proof.
    split.
    - intros p A. split; [done|by intros].
    - intros p q H A. destruct (H A) as [Hiff Hj]. split; [done|].
      intros Hq. symmetry. by apply Hj, Hiff.
    - intros p q r Hpq Hqr A. destruct (Hpq A) as [H1 J1], (Hqr A) as [H2 J2].
      split; [by rewrite H1|]. intros Hp. rewrite J1 //. apply J2, H1, Hp.
  Qed.

  Canonical Structure piecesO : ofe := discreteO (pieces M).

  (** Every piece is of the algebra of each piece, and the join is valid
      at that algebra. *)
  Local Instance pieces_valid : Valid (pieces M) := λ p,
    (∀ pc, pc ∈ pieces_list p → all_of pc.1 (pieces_list p)) ∧
    ∀ A a, all_of A (pieces_list p) → join_all A (pieces_list p) = Some a →
      alg_valid A a.
  Local Instance pieces_pcore : PCore (pieces M) := λ _, Some (Pieces []).
  Local Instance pieces_op : Op (pieces M) := λ p q,
    Pieces (pieces_list p ++ pieces_list q).
  Local Instance pieces_unit : Unit (pieces M) := Pieces [].

  (** A list equal to no piece is no piece. *)
  Lemma pieces_equiv_nil xs : Pieces [] ≡ Pieces xs → xs = [].
  Proof.
    destruct xs as [|pc xs]; [done|]. intros H.
    destruct (H pc.1) as [_ Hj].
    assert (join_all pc.1 [] = join_all pc.1 (pc :: xs)) as E.
    { apply Hj. constructor. }
    destruct (join_all_cons_some pc.1 pc xs) as [a Ha]. rewrite Ha in E. discriminate E.
  Qed.

  Lemma pieces_valid_proper p q : p ≡ q → ✓ p → ✓ q.
  Proof.
    destruct p as [xs], q as [ys]. rewrite /valid /pieces_valid /=.
    intros Hpq [Hall Hv].
    destruct xs as [|pc0 xs].
    - apply pieces_equiv_nil in Hpq as ->. split; [by intros ? ?%elem_of_nil|].
      intros A a _ [=].
    - assert (all_of pc0.1 (pc0 :: xs)) as H0.
      { apply Hall. apply elem_of_cons. by left. }
      destruct (Hpq pc0.1) as [Hiff Hj]. simpl in Hiff.
      assert (all_of pc0.1 ys) as Hys by by apply Hiff.
      split.
      + intros pc Hpc. rewrite (proj1 (Forall_forall _ _) Hys pc Hpc). done.
      + intros A a HA Ha.
        destruct ys as [|pc1 ys]; [done|].
        assert (A = pc0.1) as ->.
        { inversion HA as [|? ? E]. inversion Hys as [|? ? E']. by rewrite -E -E'. }
        apply (Hv pc0.1 a H0). rewrite -Ha. by apply Hj.
  Qed.

  Lemma pieces_ra_mixin : RAMixin (pieces M).
  Proof.
    split.
    - intros [zs] [xs] [ys] H A. simpl. destruct (H A) as [Hiff Hj]. simpl in *.
      rewrite !all_of_app Hiff. split; [done|].
      intros [Hz Hy]. rewrite !join_all_app Hj //. by apply Hiff.
    - intros p q cp _ [= <-]. by exists (Pieces []).
    - intros p q H Hp. by apply (pieces_valid_proper p q).
    - intros [xs] [ys] [zs] A. rewrite /op /pieces_op /= app_assoc.
      split; [done|by intros].
    - intros [xs] [ys] A. simpl. rewrite !all_of_app. split; [naive_solver|].
      intros _. by rewrite !join_all_app join_opt_comm.
    - intros [xs] cp [= <-]. reflexivity.
    - intros p cp [= <-]. done.
    - intros p q cp _ [= <-]. exists (Pieces []). split; [done|]. by exists (Pieces []).
    - intros [xs] [ys]. rewrite /valid /pieces_valid /=. intros [Hall Hv]. split.
      + intros pc Hpc. assert (pc ∈ xs ++ ys) as Hin by (apply elem_of_app; by left).
        apply (proj1 (all_of_app pc.1 xs ys)), (Hall pc Hin).
      + intros A a HA Ha. destruct xs as [|pc xs]; [done|].
        assert (A = pc.1) as ->.
        { inversion HA. done. }
        assert (all_of pc.1 (pc :: xs ++ ys)) as Hxy.
        { apply (Hall pc). apply elem_of_cons. by left. }
        destruct (join_all pc.1 ys) as [b|] eqn:Hb.
        * apply (alg_valid_part _ pc.1 a b). apply (Hv pc.1 _ Hxy).
          by rewrite join_all_app Ha Hb.
        * apply (Hv pc.1 _ Hxy). by rewrite join_all_app Ha Hb.
  Qed.
  Canonical Structure piecesR : cmra := discreteR (pieces M) pieces_ra_mixin.

  Global Instance pieces_cmra_discrete : CmraDiscrete piecesR.
  Proof. apply discrete_cmra_discrete. Qed.

  Global Instance pieces_cmra_total : CmraTotal piecesR.
  Proof. intros p. by eexists. Qed.

  Lemma pieces_ucmra_mixin : UcmraMixin (pieces M).
  Proof.
    split.
    - rewrite /valid /pieces_valid /=. split; [by intros ? ?%elem_of_nil|].
      by intros ? ? _ [=].
    - intros [xs]. reflexivity.
    - done.
  Qed.
  Canonical Structure piecesUR : ucmra := Ucmra (pieces M) pieces_ucmra_mixin.

  (** ** One piece *)

  (** One piece is valid where its value is valid. *)
  Lemma piece_valid A a : ✓ (Pieces [(A, a)] : piecesR) ↔ alg_valid A a.
  Proof.
    split.
    - rewrite /valid /pieces_valid /=. intros [_ Hv].
      apply (Hv A a); [by constructor|done].
    - intros Ha. rewrite /valid /pieces_valid /=. split.
      + intros pc ->%list_elem_of_singleton. by constructor.
      + intros A' a' HA [= <-]. inversion HA as [|? ? E]; subst. done.
  Qed.

  (** A piece of a join is the two pieces. *)
  Lemma piece_join A a b :
    (Pieces [(A, alg_join A a b)] : piecesR) ≡ Pieces [(A, a)] ⋅ Pieces [(A, b)].
  Proof.
    intros A'. simpl. split.
    - rewrite /all_of !Forall_cons. naive_solver.
    - intros HA. inversion HA as [|? ? E]; simpl in E; subst. done.
  Qed.

  (** What [update] asks is a frame-preserving update. The library asks it
      of every frame that is a value. With no frame it follows: a value is
      itself joined with its core. *)
  Lemma piece_update A a b :
    (∀ f, alg_valid A (alg_join A a f) → alg_valid A (alg_join A b f)) →
    (Pieces [(A, a)] : piecesR) ~~> Pieces [(A, b)].
  Proof.
    intros Hf. apply (proj2 (cmra_discrete_total_update _ _)).
    intros [zs]. rewrite /valid /pieces_valid /=. intros [Hall Hv].
    assert (all_of A zs) as Hzs.
    { assert (all_of A ((A, a) :: zs)) as H.
      { apply (Hall (A, a)). apply elem_of_cons. by left. }
      by inversion H. }
    split.
    - intros pc Hpc. apply elem_of_cons in Hpc as [->|Hpc]; [by constructor|].
      rewrite (proj1 (Forall_forall _ _) Hzs pc Hpc). by constructor.
    - intros A' c HA' Hc. assert (A' = A) as ->.
      { by inversion HA'. }
      specialize (Hv A). simpl in Hv, Hc.
      destruct (join_all A zs) as [f|]; simpl in Hv, Hc; injection Hc as <-.
      + apply Hf. apply (Hv (alg_join A a f)); [by constructor|done].
      + apply (alg_valid_part _ A b (alg_core A a)), Hf.
        rewrite alg_join_core. apply (Hv a); [by constructor|done].
  Qed.
End pieces.

Global Arguments piecesO : clear implicits.
Global Arguments piecesR : clear implicits.
Global Arguments piecesUR : clear implicits.
