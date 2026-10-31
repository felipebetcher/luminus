(** The views of [std/atomic.lus], which are data of the library, read as
    the views of ORC11.

    A [View] of the library is a list of stamps [(at, time)]. Its time at
    a key is the latest time of the stamps that name the key, and 0 where
    none does. [join] appends, so its time is the larger of the two. The
    library reads a stamp only through its key, and never relates a key to
    an address.

    A view of ORC11 maps a location to a [timeInfo]: the time of a write,
    and three sets of ids that the detection of races reads. So a view of
    ORC11 is encoded into stamps: one key for the time of the write of each
    location, and one key for each id of each set, at time 1. [decode] is
    total, and [canonical v] says what an encoding keeps and every view
    below one keeps too: a key of a set has time 0 or 1, and a number that
    is no key has time 0.

    | The library | The model |
    | [In(v)] | [in_data v]: [⌜canonical v⌝ ∗ ⊒(decode v)] |
    | [At(P, v)] | [at_data P v]: [@{decode v} P] |
    | [Acquires(v, thread)] | [acquires_data tid v]: [⌜canonical v⌝ ∗
                                ▽{tid} ⊒(decode v)] |
    | [Releases(v, thread)] | [releases_data tid v]: [⌜canonical v⌝ ∗
                                △{tid} ⊒(decode v)] |
    | [ViewLe(a, b)], taken | [decode a ⊑ decode b] ([view_le_decode]) |
    | [ViewLe(a, b)], given | the order of stamps, where the model chooses
                              [b] as [encode V] ([view_le_encode]) |
    | a [Write] | [write_of l t V]: a stamp of time [t] at the key of the
                  write of [l], and [encode V] |

    A view that a program names is built from [none], [join] and the views
    that the moves and the instructions give, each the [encode] of a view
    of ORC11. Each of these is canonical, and so is every view below a
    canonical one. *)

From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From luminus.atomics Require Export views.
From luminus.atomics Require Import cell.
From luminus.gpfsl.logic Require Import relacq.
From iris.prelude Require Import options.
#[local] Open Scope nat_scope.

(** ** The library, transcribed

    [atomic.lus] line by line, over [nat]: [sub] is the truncated [-], and
    [eq_nat] decides [=]. [at] is a keyword of Rocq, so a field and a
    binder named [at] are [at_] here. A constructor of Rocq cannot have the
    name of its type, so [Stamp(at, time)] is [mkStamp], and so on. *)
Module atomic.
  Record Stamp := mkStamp { at_ : nat; time : nat }.

  Record View := mkView { stamps : list Stamp }.

  (* The time a list of stamps has seen at [at_]. *)
  Fixpoint time_in (stamps : list Stamp) (at_ : nat) : nat :=
    match stamps with
    | [] => 0
    | first :: rest =>
        let later := time_in rest at_ in
        if decide (first.(atomic.at_) = at_)
        then later + (first.(atomic.time) - later)
        else later
    end.

  (* The time a view has seen at a location. *)
  Definition time_at (v : View) (at_ : nat) : nat :=
    time_in v.(stamps) at_.

  Definition none : View := mkView [].

  Definition join (a b : View) : View :=
    mkView (a.(stamps) ++ b.(stamps)).

  Record ViewLe (a b : View) : Prop := mkViewLe {
    at_each : ∀ at_, time_at a at_ ≤ time_at b at_;
  }.

  Record Write := mkWrite { stamp : Stamp; seen : View }.

  Definition view (w : Write) : View :=
    w.(seen).
End atomic.

(** ** The time of a list of stamps *)

Section time.
  Implicit Types (xs ys : list atomic.Stamp) (s : atomic.Stamp) (n k : nat).

  Lemma time_in_app xs ys k :
    atomic.time_in (xs ++ ys) k = atomic.time_in xs k `max` atomic.time_in ys k.
  Proof.
    induction xs as [|s xs IH]; simpl; [done|]. rewrite IH. case_decide; lia.
  Qed.

  (** The time at [k] is above every stamp that names [k]. *)
  Lemma time_in_ge xs s k :
    s ∈ xs → s.(atomic.at_) = k → s.(atomic.time) ≤ atomic.time_in xs k.
  Proof.
    intros Hs Hk. induction xs as [|s' xs IH]; [by apply elem_of_nil in Hs|].
    simpl. apply elem_of_cons in Hs as [->|Hs].
    - rewrite decide_True; [|done]. lia.
    - specialize (IH Hs). case_decide; lia.
  Qed.

  (** And it is no more than the latest of them. *)
  Lemma time_in_le xs k n :
    (∀ s, s ∈ xs → s.(atomic.at_) = k → s.(atomic.time) ≤ n) →
    atomic.time_in xs k ≤ n.
  Proof.
    intros Hall. induction xs as [|s xs IH]; simpl; [lia|].
    assert (atomic.time_in xs k ≤ n).
    { apply IH. intros s' Hs'. apply Hall. by apply elem_of_cons; right. }
    case_decide; [|done].
    assert (s.(atomic.time) ≤ n) by (apply Hall; [apply elem_of_cons; by left|done]).
    lia.
  Qed.

  (** A time above 0 is the time of a stamp. *)
  Lemma time_in_attained xs k :
    0 < atomic.time_in xs k →
    ∃ s, s ∈ xs ∧ s.(atomic.at_) = k ∧ s.(atomic.time) = atomic.time_in xs k.
  Proof.
    induction xs as [|s xs IH]; simpl; [lia|]. intros Hpos.
    case_decide as Hk.
    - destruct (decide (atomic.time_in xs k ≤ s.(atomic.time))).
      + exists s. split; [by apply elem_of_cons; left|]. split; [done|]. lia.
      + destruct IH as (s' & Hs' & Hk' & Ht'); [lia|].
        exists s'. split; [by apply elem_of_cons; right|]. split; [done|]. lia.
    - destruct (IH Hpos) as (s' & Hs' & Hk' & Ht').
      exists s'. split; [by apply elem_of_cons; right|]. done.
  Qed.

  Lemma time_at_none k : atomic.time_at atomic.none k = 0.
  Proof. done. Qed.

  (** [join] is the later time at each key. *)
  Lemma time_at_join a b k :
    atomic.time_at (atomic.join a b) k = atomic.time_at a k `max` atomic.time_at b k.
  Proof. apply time_in_app. Qed.
End time.

(** ** The keys

    A key names the time of the write of a location, or one id of one of
    its three sets. Keys are numbers through [encode_nat], which is
    injective. A number that is not the [key_nat] of a key encodes
    nothing. *)

Inductive read_set := SetAWrite | SetNRead | SetARead.

Global Instance read_set_eq_dec : EqDecision read_set.
Proof. solve_decision. Defined.

Global Instance read_set_countable : Countable read_set.
Proof.
  refine (inj_countable'
    (λ r, match r with SetAWrite => 0 | SetNRead => 1 | SetARead => 2 end)
    (λ n, match n with 0 => SetAWrite | 1 => SetNRead | _ => SetARead end) _).
  by intros [].
Qed.

Definition read_set_of (r : read_set) (ti : timeInfo) : gset positive :=
  match r with
  | SetAWrite => tawrite ti
  | SetNRead => tnread ti
  | SetARead => taread ti
  end.

Inductive view_key :=
  | KeyWrite (l : loc)
  | KeyRead (l : loc) (r : read_set) (p : positive).

Global Instance view_key_eq_dec : EqDecision view_key.
Proof. solve_decision. Defined.

Global Instance view_key_countable : Countable view_key.
Proof.
  refine (inj_countable'
    (λ k, match k with KeyWrite l => inl l | KeyRead l r p => inr (l, r, p) end)
    (λ x, match x with inl l => KeyWrite l | inr (l, r, p) => KeyRead l r p end) _).
  by intros [].
Qed.

Definition key_loc (k : view_key) : loc :=
  match k with KeyWrite l | KeyRead l _ _ => l end.

Definition key_nat (k : view_key) : nat := encode_nat k.

(** [decode_nat] alone could give a key of a number that is not its
    [key_nat]. Such a number encodes nothing. *)
Definition nat_key (n : nat) : option view_key :=
  match decode_nat n with
  | Some k => if decide (key_nat k = n) then Some k else None
  | None => None
  end.

Lemma nat_key_key k : nat_key (key_nat k) = Some k.
Proof. rewrite /nat_key /key_nat decode_encode_nat. by rewrite decide_True. Qed.

Lemma nat_key_Some n k : nat_key n = Some k → n = key_nat k.
Proof. rewrite /nat_key. destruct (decode_nat n); [|done]. case_decide; naive_solver. Qed.

Global Instance key_nat_inj : Inj (=) (=) key_nat.
Proof.
  intros k1 k2 Hk. apply (inj Some).
  by rewrite -(nat_key_key k1) -(nat_key_key k2) Hk.
Qed.

(** ** The encoding *)

Definition loc_stamps (l : loc) (ti : timeInfo) : list atomic.Stamp :=
  atomic.mkStamp (key_nat (KeyWrite l)) (Pos.to_nat (twrite ti)) ::
  ([SetAWrite; SetNRead; SetARead] ≫= λ r,
     (λ p, atomic.mkStamp (key_nat (KeyRead l r p)) 1) <$> elements (read_set_of r ti)).

Definition encode (V : view) : atomic.View :=
  atomic.mkView (map_to_list V ≫= λ lti, loc_stamps lti.1 lti.2).

(** The time [encode V] has at a number. *)
Definition encoded_time (V : view) (n : nat) : nat :=
  match nat_key n with
  | Some (KeyWrite l) => from_option (λ ti, Pos.to_nat (twrite ti)) 0 (V !! l)
  | Some (KeyRead l r p) =>
      from_option (λ ti, if decide (p ∈ read_set_of r ti) then 1 else 0) 0 (V !! l)
  | None => 0
  end.

(** ** The decoding

    A location is in [decode v] where one of its keys has a time above 0.
    Its write is at [max 1] of the time of its write key, read as a
    positive, and an id is in a set where its key has a time of at least 1.
    A number that encodes nothing is not read. *)

Definition seen_locs (v : atomic.View) : gset loc :=
  list_to_set (omap (λ s,
    if decide (0 < s.(atomic.time)) then key_loc <$> nat_key s.(atomic.at_) else None)
    v.(atomic.stamps)).

Definition read_of (l : loc) (r : read_set) (s : atomic.Stamp) : option positive :=
  if decide (1 ≤ s.(atomic.time)) then
    match nat_key s.(atomic.at_) with
    | Some (KeyRead l' r' p) => if decide (l' = l ∧ r' = r) then Some p else None
    | _ => None
    end
  else None.

Definition reads_of (v : atomic.View) (l : loc) (r : read_set) : gset positive :=
  list_to_set (omap (read_of l r) v.(atomic.stamps)).

Definition info (v : atomic.View) (l : loc) : timeInfo :=
  [{ Pos.of_nat (1 `max` atomic.time_at v (key_nat (KeyWrite l))),
     reads_of v l SetAWrite, reads_of v l SetNRead, reads_of v l SetARead }].

Definition decode (v : atomic.View) : view := set_to_map (info v) (seen_locs v).

(** Every key of a set has time 0 or 1, and a number that is no key has
    time 0. An encoding is canonical, and so is every view below one. A
    canonical view need not be an encoding: its write key may be at 0 where
    a key of a set is at 1, and [decode] reads that as the time 1. *)
Definition canonical (v : atomic.View) : Prop :=
  ∀ n, match nat_key n with
       | Some (KeyWrite _) => True
       | Some (KeyRead _ _ _) => atomic.time_at v n ≤ 1
       | None => atomic.time_at v n = 0
       end.

(** A write of the library: a stamp at the key of the write of its
    location, at its time, and the encoding of its view. *)
Definition write_of (l : loc) (t : positive) (V : view) : atomic.Write :=
  atomic.mkWrite (atomic.mkStamp (key_nat (KeyWrite l)) (Pos.to_nat t)) (encode V).

(** ** What each side reads of the other *)

Section data.
  Implicit Types (v a b : atomic.View) (V : view) (l : loc) (n : nat).

  (** [view] is a constant, so the lemma of [gmap] is not found by
      unification. *)
  Lemma elem_of_map_to_list_view V l ti : (l, ti) ∈ map_to_list V ↔ V !! l = Some ti.
  Proof. exact (elem_of_map_to_list (M:=gmap loc) (A:=timeInfo) V l ti). Qed.

  Lemma elem_of_encode V s :
    s ∈ (encode V).(atomic.stamps) ↔
    ∃ l ti, V !! l = Some ti ∧
      (s = atomic.mkStamp (key_nat (KeyWrite l)) (Pos.to_nat (twrite ti)) ∨
       ∃ r p, p ∈ read_set_of r ti ∧ s = atomic.mkStamp (key_nat (KeyRead l r p)) 1).
  Proof.
    rewrite /encode /= list_elem_of_bind. split.
    - intros ([l ti] & Hs & Hin). exists l, ti.
      split; [by apply elem_of_map_to_list_view|].
      rewrite /loc_stamps elem_of_cons in Hs. destruct Hs as [->|Hs]; [by left|right].
      apply list_elem_of_bind in Hs as (r & Hs & _).
      apply list_elem_of_fmap in Hs as (p & -> & Hp%elem_of_elements). eauto.
    - intros (l & ti & Hl & Hs). exists (l, ti).
      split; [|by apply elem_of_map_to_list_view].
      rewrite /loc_stamps elem_of_cons.
      destruct Hs as [->|(r & p & Hp & ->)]; [by left|right].
      apply list_elem_of_bind. exists r. split.
      + apply list_elem_of_fmap. exists p. split; [done|]. by apply elem_of_elements.
      + destruct r; set_solver.
  Qed.

  Lemma time_at_encode V n : atomic.time_at (encode V) n = encoded_time V n.
  Proof.
    apply Nat.le_antisymm.
    - apply time_in_le. intros s (l & ti & Hl & Hs)%elem_of_encode Hn.
      destruct Hs as [->|(r & p & Hp & ->)]; simpl in Hn; subst n;
        rewrite /encoded_time nat_key_key Hl /=; [done|].
      rewrite decide_True; done.
    - rewrite /encoded_time.
      destruct (nat_key n) as [[l|l r p]|] eqn:Hn; [..|lia];
        apply nat_key_Some in Hn as ->; destruct (V !! l) as [ti|] eqn:Hl; simpl; try lia.
      + apply (time_in_ge _
          (atomic.mkStamp (key_nat (KeyWrite l)) (Pos.to_nat (twrite ti)))); [|done].
        apply elem_of_encode. eauto 10.
      + case_decide; [|lia].
        apply (time_in_ge _ (atomic.mkStamp (key_nat (KeyRead l r p)) 1)); [|done].
        apply elem_of_encode. eauto 10.
  Qed.

  Lemma elem_of_seen_locs v l :
    l ∈ seen_locs v ↔ ∃ k, key_loc k = l ∧ 0 < atomic.time_at v (key_nat k).
  Proof.
    rewrite /seen_locs elem_of_list_to_set list_elem_of_omap. split.
    - intros (s & Hs & Hl). case_decide; [|done].
      destruct (nat_key s.(atomic.at_)) as [k|] eqn:Hk; [|done]. simplify_eq/=.
      exists k. split; [done|]. apply nat_key_Some in Hk.
      pose proof (time_in_ge _ s _ Hs Hk). rewrite /atomic.time_at. lia.
    - intros (k & <- & Hk). rewrite /atomic.time_at in Hk.
      destruct (time_in_attained _ _ Hk) as (s & Hs & Hat & Ht).
      exists s. split; [done|]. rewrite decide_True; [|lia]. by rewrite Hat nat_key_key.
  Qed.

  Lemma not_elem_of_seen_locs v l k :
    l ∉ seen_locs v → key_loc k = l → atomic.time_at v (key_nat k) = 0.
  Proof.
    intros Hl Hk. destruct (decide (atomic.time_at v (key_nat k) = 0)); [done|].
    destruct Hl. apply elem_of_seen_locs. exists k. split; [done|lia].
  Qed.

  Lemma elem_of_reads_of v l r p :
    p ∈ reads_of v l r ↔ 1 ≤ atomic.time_at v (key_nat (KeyRead l r p)).
  Proof.
    rewrite /reads_of elem_of_list_to_set list_elem_of_omap /read_of. split.
    - intros (s & Hs & Hp). case_decide; [|done].
      destruct (nat_key s.(atomic.at_)) as [[|l' r' p']|] eqn:Hk; try done.
      case_decide as Hlr; [|done]. destruct Hlr as [-> ->]. simplify_eq.
      apply nat_key_Some in Hk. pose proof (time_in_ge _ s _ Hs Hk).
      rewrite /atomic.time_at. lia.
    - intros Hk. rewrite /atomic.time_at in Hk.
      destruct (time_in_attained v.(atomic.stamps) (key_nat (KeyRead l r p)) ltac:(lia))
        as (s & Hs & Hat & Ht).
      exists s. split; [done|]. rewrite decide_True; [|lia].
      rewrite Hat nat_key_key decide_True; done.
  Qed.

  Lemma read_set_of_info v l r : read_set_of r (info v l) = reads_of v l r.
  Proof. by destruct r. Qed.

  Lemma decode_lookup v l :
    decode v !! l = if decide (l ∈ seen_locs v) then Some (info v l) else None.
  Proof.
    rewrite /decode lookup_set_to_map. case_decide.
    - by rewrite option_guard_True.
    - by rewrite option_guard_False.
  Qed.

  Lemma timeInfo_eq (x y : timeInfo) :
    twrite x = twrite y → (∀ r, read_set_of r x = read_set_of r y) → x = y.
  Proof.
    destruct x as [??? ?], y as [????]. intros Ht Hr. simpl in Ht.
    pose proof (Hr SetAWrite). pose proof (Hr SetNRead). pose proof (Hr SetARead).
    simpl in *. by subst.
  Qed.

  Lemma of_nat_max1 n : Pos.to_nat (Pos.of_nat (1 `max` n)) = 1 `max` n.
  Proof. apply Nat2Pos.id. lia. Qed.

  (** *** The encoding decodes back *)

  Lemma decode_encode V : decode (encode V) = V.
  Proof.
    apply (map_eq (M:=gmap loc)) => l. rewrite decode_lookup.
    assert (Hseen : l ∈ seen_locs (encode V) ↔ is_Some (V !! l)).
    { rewrite elem_of_seen_locs. setoid_rewrite time_at_encode.
      rewrite /encoded_time. split.
      - intros ([l'|l' r p] & <- & Hk); rewrite nat_key_key /= in Hk;
          destruct (V !! _); simpl in *; [done|lia|done|lia].
      - intros [ti Hl]. exists (KeyWrite l). split; [done|].
        rewrite nat_key_key Hl /=. lia. }
    case_decide as Hl.
    - apply Hseen in Hl as [ti Hl]. rewrite Hl. f_equal. apply timeInfo_eq.
      + rewrite /= time_at_encode /encoded_time nat_key_key Hl /=.
        rewrite Nat.max_r; [|lia]. apply Pos2Nat.id.
      + intros r. rewrite read_set_of_info. apply set_eq => p.
        rewrite elem_of_reads_of time_at_encode /encoded_time nat_key_key Hl /=.
        case_decide; split; (done || lia).
    - destruct (V !! l) eqn:?; [|done]. exfalso. apply Hl, Hseen. eauto.
  Qed.

  Lemma encode_inj V1 V2 : encode V1 = encode V2 → V1 = V2.
  Proof. intros H. by rewrite -(decode_encode V1) -(decode_encode V2) H. Qed.

  Lemma canonical_encode V : canonical (encode V).
  Proof.
    intros n. rewrite time_at_encode /encoded_time.
    destruct (nat_key n) as [[l|l r p]|]; [done| |done].
    destruct (V !! l); simpl; [case_decide|]; lia.
  Qed.

  (** *** [none] and [join] *)

  Lemma decode_none : decode atomic.none = ∅.
  Proof.
    apply (map_eq (M:=gmap loc)) => l. rewrite decode_lookup.
    case_decide as Hl; [|done].
    apply elem_of_seen_locs in Hl as (k & _ & Hk). rewrite time_at_none in Hk. lia.
  Qed.

  Lemma canonical_none : canonical atomic.none.
  Proof.
    intros n. rewrite time_at_none. destruct (nat_key n) as [[]|]; [done|lia|done].
  Qed.

  (** The join of two [timeInfo] is the later write and the union of
      each set. *)
  Lemma twrite_join (x y : timeInfo) : twrite (x ⊔ y) = Pos.max (twrite x) (twrite y).
  Proof.
    change (twrite (x ⊔ y)) with (twrite x ⊔ twrite y).
    unfold join, lat_join; simpl. case_decide; lia.
  Qed.

  Lemma read_set_of_join r (x y : timeInfo) :
    read_set_of r (x ⊔ y) = read_set_of r x ∪ read_set_of r y.
  Proof. by destruct r. Qed.

  Lemma timeInfo_le (x y : timeInfo) :
    (twrite x ≤ twrite y)%positive → (∀ r, read_set_of r x ⊆ read_set_of r y) →
    x ⊑ y.
  Proof.
    intros Ht Hr. split; [done|].
    split; [apply (Hr SetAWrite)|]. split; [apply (Hr SetNRead)|apply (Hr SetARead)].
  Qed.

  Lemma timeInfo_le_inv (x y : timeInfo) :
    x ⊑ y →
    (twrite x ≤ twrite y)%positive ∧ ∀ r, read_set_of r x ⊆ read_set_of r y.
  Proof. intros (Ht & Ha & Hn & Hr). split; [done|]. by intros []. Qed.

  (** The [timeInfo] of a location that no key names: the bottom. *)
  Definition ti_bot : timeInfo := [{ 1, ∅, ∅, ∅ }].

  Lemma info_unseen v l : l ∉ seen_locs v → info v l = ti_bot.
  Proof.
    intros Hl. apply timeInfo_eq.
    - by rewrite /= (not_elem_of_seen_locs v l (KeyWrite l)).
    - intros r. rewrite read_set_of_info. apply set_eq => p.
      rewrite elem_of_reads_of (not_elem_of_seen_locs v l (KeyRead l r p)) //.
      split; [lia|]. destruct r; set_solver.
  Qed.

  Lemma ti_bot_join_l x : ti_bot ⊔ x = x.
  Proof.
    apply timeInfo_eq; [rewrite twrite_join /=; lia|].
    intros r. rewrite read_set_of_join. destruct r; set_solver.
  Qed.

  Lemma ti_bot_join_r x : x ⊔ ti_bot = x.
  Proof.
    apply timeInfo_eq; [rewrite twrite_join /=; lia|].
    intros r. rewrite read_set_of_join. destruct r; set_solver.
  Qed.

  Lemma info_join a b l : info (atomic.join a b) l = info a l ⊔ info b l.
  Proof.
    apply timeInfo_eq.
    - rewrite twrite_join /= time_at_join. apply Pos2Nat.inj.
      rewrite Pos2Nat.inj_max !of_nat_max1. lia.
    - intros r. rewrite read_set_of_join !read_set_of_info. apply set_eq => p.
      rewrite elem_of_union !elem_of_reads_of time_at_join. lia.
  Qed.

  Lemma elem_of_seen_locs_join a b l :
    l ∈ seen_locs (atomic.join a b) ↔ l ∈ seen_locs a ∨ l ∈ seen_locs b.
  Proof.
    rewrite !elem_of_seen_locs. setoid_rewrite time_at_join. split.
    - intros (k & Hk & Ht).
      destruct (decide (0 < atomic.time_at a (key_nat k))); [left|right];
        exists k; split; [done|lia|done|lia].
    - intros [(k & Hk & Ht)|(k & Hk & Ht)]; exists k; split; (done || lia).
  Qed.

  (** [none] and [join] read as [∅] and [⊔]. *)
  Lemma decode_join a b : decode (atomic.join a b) = decode a ⊔ decode b.
  Proof.
    apply (map_eq (M:=gmap loc)) => l. rewrite lookup_join !decode_lookup info_join.
    pose proof (elem_of_seen_locs_join a b l) as Hj.
    case_decide as Hab; case_decide as Ha; case_decide as Hb.
    - done.
    - by rewrite (info_unseen b) // ti_bot_join_r.
    - by rewrite (info_unseen a) // ti_bot_join_l.
    - exfalso. tauto.
    - exfalso. tauto.
    - exfalso. tauto.
    - exfalso. tauto.
    - done.
  Qed.

  Lemma canonical_join a b : canonical a → canonical b → canonical (atomic.join a b).
  Proof.
    intros Ha Hb n. specialize (Ha n). specialize (Hb n). rewrite time_at_join.
    destruct (nat_key n) as [[]|]; [done|lia|lia].
  Qed.

  (** *** The order *)

  (** A [ViewLe] that the library has reads as [⊑] of the decodings. *)
  Lemma view_le_decode a b : atomic.ViewLe a b → decode a ⊑ decode b.
  Proof.
    intros [Hle] l. rewrite !decode_lookup.
    case_decide as Ha; [|done].
    rewrite decide_True.
    2:{ apply elem_of_seen_locs in Ha as (k & Hk & Ht). apply elem_of_seen_locs.
        exists k. split; [done|]. specialize (Hle (key_nat k)). lia. }
    apply timeInfo_le.
    - rewrite /=. apply Pos2Nat.inj_le. rewrite !of_nat_max1.
      specialize (Hle (key_nat (KeyWrite l))). lia.
    - intros r p. rewrite !read_set_of_info !elem_of_reads_of.
      specialize (Hle (key_nat (KeyRead l r p))). lia.
  Qed.

  (** A [ViewLe] that the model gives, where it chooses the larger view as
      the [encode] of one of its own. *)
  Lemma view_le_encode a V : canonical a → decode a ⊑ V → atomic.ViewLe a (encode V).
  Proof.
    intros Hc Hle. constructor. intros n. rewrite time_at_encode /encoded_time.
    specialize (Hc n). destruct (nat_key n) as [[l|l r p]|] eqn:Hn; [| |lia];
      apply nat_key_Some in Hn as ->.
    - destruct (decide (atomic.time_at a (key_nat (KeyWrite l)) = 0))
        as [->|Ht]; [lia|].
      assert (l ∈ seen_locs a) as Hl.
      { apply elem_of_seen_locs. exists (KeyWrite l). split; [done|lia]. }
      specialize (Hle l). rewrite decode_lookup decide_True // in Hle.
      destruct (V !! l) as [ti|] eqn:HVl; rewrite HVl in Hle;
        [|exact (False_rect _ Hle)].
      apply timeInfo_le_inv in Hle as [Htw _].
      apply Pos2Nat.inj_le in Htw. rewrite /= of_nat_max1 in Htw. simpl. lia.
    - destruct (decide (atomic.time_at a (key_nat (KeyRead l r p)) = 0))
        as [->|Ht]; [lia|].
      assert (p ∈ reads_of a l r) as Hp by (apply elem_of_reads_of; lia).
      assert (l ∈ seen_locs a) as Hl.
      { apply elem_of_seen_locs. exists (KeyRead l r p). split; [done|lia]. }
      specialize (Hle l). rewrite decode_lookup decide_True // in Hle.
      destruct (V !! l) as [ti|] eqn:HVl; rewrite HVl in Hle;
        [|exact (False_rect _ Hle)].
      apply timeInfo_le_inv in Hle as [_ Hr].
      rewrite -read_set_of_info in Hp. apply Hr in Hp. simpl. rewrite decide_True //.
  Qed.

  Lemma view_le_encode_mono V1 V2 : V1 ⊑ V2 → atomic.ViewLe (encode V1) (encode V2).
  Proof. intros. apply view_le_encode; [apply canonical_encode|by rewrite decode_encode]. Qed.

  (** Below a canonical view every view is canonical. *)
  Lemma canonical_le a b : atomic.ViewLe a b → canonical b → canonical a.
  Proof.
    intros [Hle] Hc n. specialize (Hle n). specialize (Hc n).
    destruct (nat_key n) as [[]|]; [done|lia|lia].
  Qed.

  (** *** A write *)

  Lemma view_write_of l t V : atomic.view (write_of l t V) = encode V.
  Proof. done. Qed.

  Lemma write_of_inj l1 t1 V1 l2 t2 V2 :
    write_of l1 t1 V1 = write_of l2 t2 V2 → l1 = l2 ∧ t1 = t2 ∧ V1 = V2.
  Proof.
    intros Heq.
    pose proof (f_equal (λ w, w.(atomic.stamp).(atomic.at_)) Heq) as Hk.
    pose proof (f_equal (λ w, w.(atomic.stamp).(atomic.time)) Heq) as Ht.
    pose proof (f_equal atomic.view Heq) as HV. simpl in Hk, Ht, HV.
    apply (inj key_nat) in Hk. apply Pos2Nat.inj in Ht. apply encode_inj in HV.
    by simplify_eq.
  Qed.
End data.

(** ** The readings, and the moves over them

    Each lemma is the move of [views.v] that it names, over the data of
    the library. *)
Section reading.
  Context {code : Type} `{!noprolG Σ, !levGS Σ code, !Universe (vPropI Σ) code}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (P : vProp) (v a b : atomic.View) (V : view) (tid : thread_id).

  Definition in_data v : vProp := ⌜canonical v⌝ ∗ ⊒(decode v).
  Definition at_data P v : vProp := @{decode v} P.
  Definition acquires_data tid v : vProp :=
    ⌜canonical v⌝ ∗ ▽{tid} (⊒(decode v)).
  Definition releases_data tid v : vProp :=
    ⌜canonical v⌝ ∗ △{tid} (⊒(decode v)).

  (** A view that the model gives is the [encode] of one of its own. *)
  Lemma in_encode V : in_data (encode V) ⊣⊢ ⊒V.
  Proof.
    rewrite /in_data decode_encode. iSplit; [by iIntros "[_ $]"|].
    iIntros "$". iPureIntro. apply canonical_encode.
  Qed.

  Lemma at_encode P V : at_data P (encode V) ⊣⊢ @{V} P.
  Proof. by rewrite /at_data decode_encode. Qed.

  Lemma acquires_encode tid V : acquires_data tid (encode V) ⊣⊢ ▽{tid} (⊒V).
  Proof.
    rewrite /acquires_data decode_encode. iSplit; [by iIntros "[_ $]"|].
    iIntros "$". iPureIntro. apply canonical_encode.
  Qed.

  Lemma releases_encode tid V : releases_data tid (encode V) ⊣⊢ △{tid} (⊒V).
  Proof.
    rewrite /releases_data decode_encode. iSplit; [by iIntros "[_ $]"|].
    iIntros "$". iPureIntro. apply canonical_encode.
  Qed.

  (** [in_none], [in_mono], [in_join]. *)
  Lemma in_none_data : ⊢ in_data atomic.none.
  Proof.
    rewrite /in_data decode_none. iSplit; [iPureIntro; apply canonical_none|].
    iApply in_none.
  Qed.

  Lemma in_mono_data a b : atomic.ViewLe a b → in_data b ⊢ in_data a.
  Proof.
    iIntros (Hle) "[%Hb H]". iSplit; [iPureIntro; by eapply canonical_le|].
    iApply (in_mono with "H"). by apply view_le_decode.
  Qed.

  Lemma in_join_data a b : in_data a -∗ in_data b -∗ in_data (atomic.join a b).
  Proof.
    iIntros "[%Ha HA] [%Hb HB]". rewrite /in_data decode_join.
    iSplit; [iPureIntro; by apply canonical_join|]. iApply (in_join with "HA HB").
  Qed.

  (** [Sees(v)] reads as [In(v)] does, [in_data v]. *)
  Lemma sees_intro_data v : in_data v ⊢ in_data v.
  Proof. iIntros "[% H]". iSplit; [done|]. iApply (sees_intro with "H"). Qed.
  Lemma sees_elim_data v : in_data v ⊢ in_data v ∗ in_data v.
  Proof.
    iIntros "[% H]". iDestruct (sees_elim with "H") as "[H1 H2]".
    iSplitL "H1"; iFrame; done.
  Qed.
  Lemma sees_forget_data v : in_data v ⊢ emp.
  Proof. iIntros "[_ H]". iApply (sees_forget with "H"). Qed.

  (** [at_intro], [at_elim], [at_mono]. The others of [At] take and give
      one view, [decode v], and are the lemmas of [views.v] as they are. *)
  Lemma at_intro_data P : P ⊢ ∃ v, in_data v ∗ at_data P v.
  Proof.
    iIntros "H". iDestruct (at_intro with "H") as (V) "[HV HP]".
    iExists (encode V). rewrite in_encode at_encode. iFrame.
  Qed.

  Lemma at_elim_data P v : in_data v -∗ at_data P v -∗ P.
  Proof. iIntros "[_ HV] HP". iApply (at_elim with "HV HP"). Qed.

  Lemma at_mono_data P a b : atomic.ViewLe a b → at_data P a ⊢ at_data P b.
  Proof. intros. apply at_mono. by apply view_le_decode. Qed.

  (** [pending_at], [released_none], [released_at]. *)
  Lemma pending_at_data P tid v : acquires_data tid v -∗ at_data P v -∗ ▽{tid} P.
  Proof. iIntros "[_ H] HP". iApply (pending_at with "H HP"). Qed.

  Lemma acquires_none_data tid : ⊢ |==> acquires_data tid atomic.none.
  Proof.
    rewrite /acquires_data decode_none. iMod (acquires_none tid) as "$".
    iPureIntro. apply canonical_none.
  Qed.

  Lemma released_none_data tid : ⊢ |==> releases_data tid atomic.none.
  Proof.
    rewrite /releases_data decode_none. iMod (released_none tid) as "$".
    iPureIntro. apply canonical_none.
  Qed.

  Lemma released_at_data P tid v : releases_data tid v -∗ at_data P v -∗ △{tid} P.
  Proof. iIntros "[_ H] HP". iApply (released_at with "H HP"). Qed.

  (** [Pending(P, thread)] and [Released(P, thread)] are tuples of a view,
      its fact and [P] under its stamp. Each reads as the modality, both
      ways. *)
  Lemma pending_data P tid : ▽{tid} P ⊣⊢ ∃ v, acquires_data tid v ∗ at_data P v.
  Proof.
    rewrite pending_eq. iSplit.
    - iDestruct 1 as (V) "[HV HP]". iExists (encode V).
      rewrite acquires_encode at_encode. iFrame.
    - iDestruct 1 as (v) "[[_ HV] HP]". iExists (decode v). iFrame.
  Qed.

  Lemma released_data P tid : △{tid} P ⊣⊢ ∃ v, releases_data tid v ∗ at_data P v.
  Proof.
    rewrite released_eq. iSplit.
    - iDestruct 1 as (V) "[HV HP]". iExists (encode V).
      rewrite releases_encode at_encode. iFrame.
    - iDestruct 1 as (v) "[[_ HV] HP]". iExists (decode v). iFrame.
  Qed.

  (** [acquires_join], [releases_join]. *)
  Lemma acquires_join_data tid a b :
    acquires_data tid a -∗ acquires_data tid b -∗ acquires_data tid (atomic.join a b).
  Proof.
    iIntros "[%Ha HA] [%Hb HB]". rewrite /acquires_data decode_join.
    iSplit; [iPureIntro; by apply canonical_join|]. iApply (acquires_join with "HA HB").
  Qed.

  Lemma releases_join_data tid a b :
    releases_data tid a -∗ releases_data tid b -∗ releases_data tid (atomic.join a b).
  Proof.
    iIntros "[%Ha HA] [%Hb HB]". rewrite /releases_data decode_join.
    iSplit; [iPureIntro; by apply canonical_join|]. iApply (releases_join with "HA HB").
  Qed.

  (** An instruction gives [after: ViewLe(before, now)] where the model
      has [decode before ⊑ V''] and gives [now] as [encode V'']. *)
  Lemma in_after before V :
    decode before ⊑ V → in_data before ⊢ ⌜atomic.ViewLe before (encode V)⌝.
  Proof. iIntros (HV) "[%Hc _]". iPureIntro. by apply view_le_encode. Qed.

  (** A write with no [.Release] gives [carries: ViewLe(released,
      view(next))] where the model has [decode released ⊑ V']. *)
  Lemma releases_after tid released V :
    decode released ⊑ V →
    releases_data tid released ⊢ ⌜atomic.ViewLe released (encode V)⌝.
  Proof. iIntros (HV) "[%Hc _]". iPureIntro. by apply view_le_encode. Qed.
End reading.

(** ** A write of a cell

    [Cell], [Wrote] and [Turn] name a [Write]. Each reads it as the
    [write_of] of the stamp and the view that the token of the model names.
    A [Turn] names only a stamp, so it carries the [Wrote] of its write:
    that is how [turn_last] tells its write apart from the last. *)
Section cell.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (l : loc) (γ : cell_name) (rule : Z → phase) (z : Z).
  Implicit Types (w r : atomic.Write).

  Definition cell_data l γ rule z w : vProp :=
    ∃ t V, ⌜w = write_of l t V⌝ ∗ acell l γ rule z t V.
  Definition wrote_data l γ w z : vProp :=
    ∃ t V, ⌜w = write_of l t V⌝ ∗ wrote l γ t z V.
  Definition turn_data l γ w : vProp :=
    ∃ t V z, ⌜w = write_of l t V⌝ ∗ turn l γ t ∗ wrote l γ t z V.

  (** [wrote_last]: a write of a [.Final] value is the last. *)
  Lemma wrote_last_data l γ rule z w r z' :
    cell_data l γ rule z w -∗ wrote_data l γ r z' -∗
    ⌜rule z' = Final → r = w ∧ z' = z⌝.
  Proof.
    iIntros "(%t & %V & -> & Hcell) (%t' & %V' & -> & Hw)".
    iDestruct (cell_wrote with "Hcell Hw") as %(_ & Hsame & Hfinal).
    iPureIntro. intros Hf. destruct (Hsame (Hfinal Hf)) as [-> ->].
    by rewrite (Hfinal Hf).
  Qed.

  (** [turn_last]: a [Turn] is of the last write, whose value is [.Held]. *)
  Lemma turn_last_data l γ rule z w r :
    cell_data l γ rule z w -∗ turn_data l γ r -∗ ⌜r = w ∧ rule z = Held⌝.
  Proof.
    iIntros "(%t & %V & -> & Hcell) (%t' & %V' & %z' & -> & Ht & Hw)".
    iDestruct (cell_turn_last with "Hcell Ht") as %[-> Hheld].
    iDestruct (cell_wrote with "Hcell Hw") as %(_ & Hsame & _).
    destruct (Hsame eq_refl) as [_ ->]. done.
  Qed.

  (** Where a [Cell] and a [Turn] name one write, the model reads one
      stamp and one view in both: what [store] asks. *)
  Lemma cell_turn_data l γ rule z w :
    cell_data l γ rule z w -∗ turn_data l γ w -∗
    ∃ t V, ⌜w = write_of l t V⌝ ∗ acell l γ rule z t V ∗ turn l γ t.
  Proof.
    iIntros "(%t & %V & -> & Hcell) (%t' & %V' & %z' & %Heq & Ht & _)".
    apply write_of_inj in Heq as (_ & <- & <-). iExists t, V. by iFrame.
  Qed.

  (** [above: ViewLe(view(w), view(next))], where the model has [V ⊑ Vw]. *)
  Lemma above_data l t V t' Vw :
    V ⊑ Vw →
    atomic.ViewLe (atomic.view (write_of l t V)) (atomic.view (write_of l t' Vw)).
  Proof. apply view_le_encode_mono. Qed.
End cell.
