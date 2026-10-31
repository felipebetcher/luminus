(** The atomic cell of [std/atomic.lus].

    The cell of the machine is the byte. An atomic cell of [std/atomic.lus]
    holds a [u64]: eight cells of the machine, from [l], that every access
    takes at once, as one step. Each cell of the machine is every write it
    ever had: a write has a stamp, a value and a view, and a thread reads
    any write it has not seen past. An access of the eight cells reads or
    writes in each the write that is the same number of stamps from its
    last write. So the eight cells keep their writes in step: a write of
    the atomic cell is eight writes, one in each, and a load reads eight
    writes of one write of the atomic cell. The stamp of a write of the
    atomic cell is the stamp of its write in the first cell, and its view
    is the join of the views of its eight writes and of the view at which
    the cell was made.

    This file gives the reading of a cell that has one state, the value of
    its last write, and says when that reading is true.

    A cell has a rule: each value is [Open], [Held] or [Final].

    - From an [Open] value any thread writes by a compare-and-exchange. A
      compare-and-exchange that succeeds puts its write right after the
      write it read, so no second one succeeds on that write: it read the
      last write.
    - A [Held] value is written over by a store of the thread that holds
      the [Turn] of the cell, and by no other write. The [Turn] says that
      its holder has seen the last write, so its store comes after it.
    - No write follows a [Final] value. So a load that gives a [Final]
      value has read the last write.

    A store by a thread that has no [Turn] is not here: after it the last
    write is not the state. A compare-and-exchange may still succeed on an
    older write, between that write and the store.

    [Seen(at, id, part)] is [aseen]: its holder has seen the cell, and has
    seen every access made through that part. Every instruction takes a
    part and gives it back. The whole of it has seen every access, which
    is what turns the cell back into a cell that is not atomic. *)

From iris.algebra Require Import auth numbers lib.frac_auth.
From iris.bi Require Import monpred.
From iris.proofmode Require Import proofmode monpred.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From gpfsl.algebra Require Import lattice_cmra.
From luminus.gpfsl.logic Require Export atomics.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus.gpfsl.base_logic Require Export wide_lifting.
From luminus.gpfsl.base_logic Require Import history.
From luminus Require Export instructions.
From luminus Require Import wide.
From iris.prelude Require Import options.

(** What the rule of a cell says of a value. *)
Inductive phase := Open | Held | Final.

Global Instance phase_eq_dec : EqDecision phase.
Proof. solve_decision. Defined.

(** The algebra of a count of handles: each handle is one unit with a
    part, and the count is the units and the sum of their parts. *)
Definition countUR : ucmra := optionUR (prodR fracR positiveR).

(** The ghost state of a cell: its writes, the views of the parts of its
    [Seen], the stamp of its last write, and a count of handles. *)
Class cellG Σ := CellG {
  #[local] cell_histG :: ghost_mapG Σ time (Z * view);
  #[local] cell_seenG :: inG Σ (frac_authR (latR view_Lat));
  #[local] cell_turnG :: ghost_varG Σ time;
  #[local] cell_countG :: inG Σ (authR countUR);
}.

Definition cellΣ : gFunctors :=
  #[ghost_mapΣ time (Z * view); GFunctor (frac_authR (latR view_Lat));
    ghost_varΣ time; GFunctor (authR countUR)].

Global Instance subG_cellΣ {Σ} : subG cellΣ Σ → cellG Σ.
Proof. solve_inG. Qed.

(** The [id] of a cell: its three ghost names, how many stamps each of its
    eight cells of the machine is from the first, and the view at which it
    was made. *)
Record cell_name := CellName {
  cell_hist : gname; cell_seen : gname; cell_turn : gname;
  cell_shift : list Z; cell_init : view
}.

(** The part of the stamp of the last write that the cell keeps: half of
    it when the value is [Held], and the [Turn] is the other half. *)
Definition turn_part (p : phase) : Qp :=
  match p with Held => (1/2)%Qp | _ => 1%Qp end.

(** The writes of an atomic cell: for each stamp, the value written and
    the view of the write. *)
Notation whist := (gmap time (Z * view)).

(** [t] is the last write of [H], it wrote [z] at the view [V], and [H]
    follows the rule: a write that is not the last has a write right after
    it or a value that is not [Open], and it has no [Final] value. *)
Definition last_write (rule : Z → phase) (H : whist) (t : time) (z : Z)
    (V : view) : Prop :=
  H !! t = Some (z, V) ∧
  ∀ t' z' V', H !! t' = Some (z', V') →
    (t' ≤ t)%positive ∧
    (t' ≠ t → (is_Some (H !! (t' + 1)%positive) ∨ rule z' ≠ Open) ∧
      rule z' ≠ Final).

(** [t] is the last write of [H], and it wrote [z] at the view [V]. What a
    cell whose every access is at [SeqCst] asks of its writes: it has no
    rule. *)
Definition seq_write (H : whist) (t : time) (z : Z) (V : view) : Prop :=
  H !! t = Some (z, V) ∧ ∀ t' x, H !! t' = Some x → (t' ≤ t)%positive.

(** The rule of a rising cell: every value is [Held], so the holder of the
    [Turn] is the one writer. *)
Definition held : Z → phase := λ _, Held.

(** The writes of a rising cell are in the order of their values, and of
    their views: a later write wrote a greater value at a view at least as
    high. *)
Definition rising (H : whist) : Prop :=
  ∀ s1 s2 z1 z2 V1 V2, H !! s1 = Some (z1, V1) → H !! s2 = Some (z2, V2) →
    (s1 < s2)%positive → (z1 < z2)%Z ∧ V1 ⊑ V2.

Lemma rising_singleton t x : rising {[t := x]}.
Proof.
  intros s1 s2 z1 z2 V1 V2 [<- _]%lookup_singleton_Some [<- _]%lookup_singleton_Some. lia.
Qed.

(** Of two writes of a rising cell, the one of the lower or equal value has
    the lower or equal view: values never repeat. *)
Lemma rising_le H s1 s2 z1 z2 V1 V2 :
  rising H → H !! s1 = Some (z1, V1) → H !! s2 = Some (z2, V2) →
  (z1 ≤ z2)%Z → V1 ⊑ V2.
Proof.
  intros R H1 H2 Hle.
  destruct (Pos.lt_total s1 s2) as [Hlt|[->|Hgt]].
  - by destruct (R _ _ _ _ _ _ H1 H2 Hlt).
  - rewrite H1 in H2. by simplify_eq.
  - destruct (R _ _ _ _ _ _ H2 H1 Hgt). lia.
Qed.

(** The last write of a rising cell wrote the greatest value and has the
    highest view. *)
Lemma rising_last H t z V s zs Vs :
  rising H → last_write held H t z V → H !! s = Some (zs, Vs) →
  (zs ≤ z)%Z ∧ Vs ⊑ V.
Proof.
  intros R [Ht Hall] Hs. destruct (Hall _ _ _ Hs) as [Hle _].
  destruct (decide (s = t)) as [->|Hne].
  - rewrite Ht in Hs. simplify_eq. done.
  - destruct (R _ _ _ _ _ _ Hs Ht) as [??]; [lia|]. split; [lia|done].
Qed.

(** A write after the last, of a greater value at a view at least as high,
    keeps the writes rising. *)
Lemma rising_insert H t z V s' z' V' :
  rising H → last_write held H t z V → H !! s' = None → (t < s')%positive →
  (z < z')%Z → V ⊑ V' → rising (<[s' := (z', V')]> H).
Proof.
  intros R Hl Hnone Hlt Hz HV s1 s2 z1 z2 V1 V2 H1 H2 H12.
  have Hmax := proj2 Hl.
  apply lookup_insert_Some in H1 as [[<- [= <- <-]]|[Hne1 H1]];
    apply lookup_insert_Some in H2 as [[<- [= <- <-]]|[Hne2 H2]].
  - lia.
  - destruct (Hmax _ _ _ H2) as [Hle _]. lia.
  - destruct (rising_last _ _ _ _ _ _ _ R Hl H1) as [??].
    split; [lia|]. by etrans.
  - by apply R with s1 s2.
Qed.

Lemma view_join_mono (A B C : view) : A ⊑ B → A ⊔ C ⊑ B ⊔ C.
Proof. solve_lat. Qed.
Lemma view_join_le (A B C : view) : A ⊔ B ⊑ C → A ⊑ C ∧ B ⊑ C.
Proof. split; solve_lat. Qed.

(** * The eight cells of the machine *)

(** The views that the writes of one access carry, joined. *)
Definition msg_join (ms : list baseMessage) : view :=
  foldr (λ m V, default ∅ m.(mrel) ⊔ V) ∅ ms.

Lemma msg_join_le ms i m : ms !! i = Some m → default ∅ m.(mrel) ⊑ msg_join ms.
Proof.
  revert i. induction ms as [|m' ms IH]; intros [|i] Hi; simplify_eq/=;
    [apply lat_join_sqsubseteq_l|].
  etrans; [by eapply IH|apply lat_join_sqsubseteq_r].
Qed.

Lemma msg_join_lub ms W :
  (∀ i m, ms !! i = Some m → default ∅ m.(mrel) ⊑ W) → msg_join ms ⊑ W.
Proof.
  induction ms as [|m ms IH]; intros HW; simpl; [apply lat_bottom_sqsubseteq|].
  apply lat_join_lub; [by apply (HW 0%nat)|]. apply IH. intros i m' Hi. by apply (HW (S i)).
Qed.

(** The eight cells of the machine and the writes of the atomic cell. Cell
    [i] has a write at [s + d] for each write [s] of the atomic cell, where
    [d] is its shift, and no other. That write is byte [i] of the value,
    and the view of the write of the atomic cell joins their views. The
    view at which the cell was made has seen a write of each cell, and the
    reads of each that are not atomic. *)
Record wide_hist (l : loc) (ds : list Z) (Vi : view) (H : whist)
    (cs : list wcell) : Prop := {
  wh_len : length cs = 8%nat;
  wh_shifts : length ds = 8%nat;
  wh_shift0 : ds !! 0%nat = Some 0%Z;
  wh_dom : ∀ i c d t, cs !! i = Some c → ds !! i = Some d →
    is_Some (c.(wc_hist) !! t) → ∃ s, is_Some (H !! s) ∧ Z.pos t = (Z.pos s + d)%Z;
  wh_msg : ∀ s z V, H !! s = Some (z, V) → (0 ≤ z < 2 ^ 64)%Z ∧
    ∃ ms, length ms = 8%nat ∧ V = Vi ⊔ msg_join ms ∧
      ∀ i c d, cs !! i = Some c → ds !! i = Some d → ∃ t m,
        Z.pos t = (Z.pos s + d)%Z ∧ ms !! i = Some m ∧ c.(wc_hist) !! t = Some m ∧
        m.(mval) = VVal #(byte_of z i);
  wh_local : ∀ i c, cs !! i = Some c →
    alloc_local (l >> i) c.(wc_hist) Vi ∧ na_local (l >> i) c.(wc_nr) Vi;
}.
Global Arguments wh_len {_ _ _ _ _} _.
Global Arguments wh_shifts {_ _ _ _ _} _.
Global Arguments wh_shift0 {_ _ _ _ _} _.
Global Arguments wh_dom {_ _ _ _ _} _.
Global Arguments wh_msg {_ _ _ _ _} _.
Global Arguments wh_local {_ _ _ _ _} _.

(** What the view [Vb] has seen of the cells: the atomic accesses, and
    every write. *)
Definition cells_local (l : loc) (cs : list wcell) (Vb : view) : Prop :=
  ∀ i c, cs !! i = Some c →
    atr_local (l >> i) c.(wc_ar) Vb ∧ atw_local (l >> i) c.(wc_aw) Vb ∧
    ∀ t, is_Some (c.(wc_hist) !! t) → seen_local (l >> i) t Vb.

Section whist.
  Implicit Types (l : loc) (H : whist) (cs : list wcell) (ds : list Z).

  Lemma mem_int_lookup z (i : nat) :
    (i < 8)%nat → mem_int z 8 !! i = Some (LitInt (byte_of z i)).
  Proof. intros Hi. by rewrite /mem_int list_lookup_fmap lookup_seq_lt. Qed.

  Lemma wh_cell l ds Vi H cs i :
    wide_hist l ds Vi H cs → (i < 8)%nat →
    ∃ c d, cs !! i = Some c ∧ ds !! i = Some d.
  Proof.
    intros WH Hi.
    destruct (lookup_lt_is_Some_2 cs i) as [c Hc]; [by rewrite (wh_len WH)|].
    destruct (lookup_lt_is_Some_2 ds i) as [d Hd]; [by rewrite (wh_shifts WH)|].
    by exists c, d.
  Qed.

  Lemma wh_shift l ds Vi H cs i c :
    wide_hist l ds Vi H cs → cs !! i = Some c → ∃ d, ds !! i = Some d.
  Proof.
    intros WH Hc. apply lookup_lt_is_Some_2. rewrite (wh_shifts WH) -(wh_len WH).
    by eapply lookup_lt_Some.
  Qed.

  (** The last write of each cell is at the last write of the atomic
      cell. *)
  Lemma wh_last l ds Vi H cs t x i c d :
    wide_hist l ds Vi H cs → H !! t = Some x →
    (∀ t' x', H !! t' = Some x' → (t' ≤ t)%positive) →
    cs !! i = Some c → ds !! i = Some d →
    ∃ tm, Z.pos tm = (Z.pos t + d)%Z ∧ last_stamp c.(wc_hist) tm.
  Proof.
    intros WH Ht Hmax Hc Hd. destruct x as [z V].
    destruct (wh_msg WH _ _ _ Ht) as (_ & ms & _ & _ & Hm).
    destruct (Hm i c d Hc Hd) as (tm & m & Etm & _ & Hcm & _).
    exists tm. split; [done|]. split; [by eexists|].
    intros t'' Ht''. destruct (wh_dom WH i c d t'' Hc Hd Ht'') as (s & [x' Hs] & Es).
    have := Hmax s x' Hs. lia.
  Qed.

  (** The last writes of the cells are the bytes of the value. *)
  Lemma wh_bytes l ds Vi H cs t z V :
    wide_hist l ds Vi H cs → H !! t = Some (z, V) →
    (∀ t' x', H !! t' = Some x' → (t' ≤ t)%positive) →
    wcells_last cs (mem_int z 8).
  Proof.
    intros WH Ht Hmax i c b Hc Hb.
    destruct (wh_shift _ _ _ _ _ _ _ WH Hc) as [d Hd].
    destruct (wh_last _ _ _ _ _ _ _ _ _ _ WH Ht Hmax Hc Hd) as (tm & Etm & Hl).
    destruct (wh_msg WH _ _ _ Ht) as (_ & ms & _ & _ & Hm).
    destruct (Hm i c d Hc Hd) as (tm' & m & Etm' & _ & Hcm & Hv).
    have ? : tm' = tm by lia. subst tm'.
    exists tm, m. split; [done|]. split; [done|]. rewrite Hv.
    have Hi : (i < 8)%nat by rewrite -(wh_len WH); eapply lookup_lt_Some.
    rewrite mem_int_lookup in Hb; [|done]. by injection Hb as <-.
  Qed.

  (** What an access that reads at [r] stamps from the last write reads: a
      write [t0] of the atomic cell. In each cell it reads the write of
      [t0], whose value is that byte of the value of [t0]. *)
  Lemma wh_read l ds Vi H cs t x r c0 tm0 t0 :
    wide_hist l ds Vi H cs → H !! t = Some x →
    (∀ t' x', H !! t' = Some x' → (t' ≤ t)%positive) →
    cs !! 0%nat = Some c0 → last_stamp c0.(wc_hist) tm0 →
    Z.pos t0 = (Z.pos tm0 + r)%Z → is_Some (c0.(wc_hist) !! t0) →
    ∃ zs Vs ms, H !! t0 = Some (zs, Vs) ∧ Z.pos t0 = (Z.pos t + r)%Z ∧
      (0 ≤ zs < 2 ^ 64)%Z ∧ length ms = 8%nat ∧ Vs = Vi ⊔ msg_join ms ∧
      ∀ i c tm t' m, cs !! i = Some c → last_stamp c.(wc_hist) tm →
        Z.pos t' = (Z.pos tm + r)%Z → c.(wc_hist) !! t' = Some m →
        ms !! i = Some m ∧ m.(mval) = VVal #(byte_of zs i).
  Proof.
    intros WH Ht Hmax Hc0 Hl0 E0 Hs0.
    destruct (wh_last _ _ _ _ _ _ _ _ _ _ WH Ht Hmax Hc0 (wh_shift0 WH))
      as (tm0' & E0' & Hl0').
    have ? := last_stamp_unique _ _ _ Hl0 Hl0'. subst tm0'.
    destruct (wh_dom WH 0%nat c0 0%Z t0 Hc0 (wh_shift0 WH) Hs0)
      as (s & [[zs Vs] Hs] & Es).
    have ? : s = t0 by lia. subst s.
    destruct (wh_msg WH _ _ _ Hs) as (Hzs & ms & Hlen & EV & Hm).
    exists zs, Vs, ms. split; [done|]. split; [lia|]. do 3 (split; [done|]).
    intros i c tm t' m Hc Hl Et' Hm'.
    destruct (wh_shift _ _ _ _ _ _ _ WH Hc) as [d Hd].
    destruct (wh_last _ _ _ _ _ _ _ _ _ _ WH Ht Hmax Hc Hd) as (tm' & Etm' & Hl').
    have ? := last_stamp_unique _ _ _ Hl Hl'. subst tm'.
    destruct (Hm i c d Hc Hd) as (t'' & m'' & Et'' & Hms & Hcm & Hv).
    have ? : t'' = t' by lia. subst t''. rewrite Hm' in Hcm. by injection Hcm as <-.
  Qed.

  (** An access that writes nothing leaves the writes as they are. *)
  Lemma wh_same l ds Vi H cs cs' :
    wide_hist l ds Vi H cs → length cs' = length cs →
    (∀ i c c', cs !! i = Some c → cs' !! i = Some c' →
       c'.(wc_hist) = c.(wc_hist) ∧ c'.(wc_nr) = c.(wc_nr)) →
    wide_hist l ds Vi H cs'.
  Proof.
    intros WH Hlen Hsame.
    have Hget : ∀ i c', cs' !! i = Some c' → ∃ c, cs !! i = Some c ∧
      c'.(wc_hist) = c.(wc_hist) ∧ c'.(wc_nr) = c.(wc_nr).
    { intros i c' Hc'. destruct (lookup_lt_is_Some_2 cs i) as [c Hc].
      { rewrite -Hlen. by eapply lookup_lt_Some. }
      exists c. split; [done|]. by apply (Hsame i). }
    split.
    - by rewrite Hlen (wh_len WH).
    - apply (wh_shifts WH).
    - apply (wh_shift0 WH).
    - intros i c' d t Hc' Hd Ht. destruct (Hget i c' Hc') as (c & Hc & Eh & _).
      rewrite Eh in Ht. by eapply (wh_dom WH).
    - intros s z V Hs. destruct (wh_msg WH s z V Hs) as (Hz & ms & Hms & EV & Hm).
      split; [done|]. exists ms. do 2 (split; [done|]). intros i c' d Hc' Hd.
      destruct (Hget i c' Hc') as (c & Hc & Eh & _). rewrite Eh. by apply Hm.
    - intros i c' Hc'. destruct (Hget i c' Hc') as (c & Hc & Eh & En).
      rewrite Eh En. by apply (wh_local WH).
  Qed.

  (** An access that writes one write [s'] of the atomic cell, the bytes of
      [z'], one in each cell at the shift of the cell. *)
  Lemma wh_insert l ds Vi H cs cs' s' z' ms (ts : list time) :
    wide_hist l ds Vi H cs → (0 ≤ z' < 2 ^ 64)%Z →
    length ms = 8%nat → length cs' = length cs →
    (∀ i c d t, cs !! i = Some c → ds !! i = Some d → ts !! i = Some t →
       Z.pos t = (Z.pos s' + d)%Z ∧ c.(wc_hist) !! t = None) →
    (∀ i c c', cs !! i = Some c → cs' !! i = Some c' →
       ∃ t m, ts !! i = Some t ∧ ms !! i = Some m ∧ m.(mval) = VVal #(byte_of z' i) ∧
       c'.(wc_hist) = <[t := m]> c.(wc_hist) ∧ c'.(wc_nr) = c.(wc_nr)) →
    H !! s' = None ∧
    wide_hist l ds Vi (<[s' := (z', Vi ⊔ msg_join ms)]> H) cs'.
  Proof.
    intros WH Hz' Hms Hlen Hts Hnew.
    have Hget : ∀ i c', cs' !! i = Some c' → ∃ c d t m, cs !! i = Some c ∧
      ds !! i = Some d ∧ ts !! i = Some t ∧ ms !! i = Some m ∧
      m.(mval) = VVal #(byte_of z' i) ∧ c'.(wc_hist) = <[t := m]> c.(wc_hist) ∧
      c'.(wc_nr) = c.(wc_nr) ∧ Z.pos t = (Z.pos s' + d)%Z ∧ c.(wc_hist) !! t = None.
    { intros i c' Hc'. destruct (lookup_lt_is_Some_2 cs i) as [c Hc].
      { rewrite -Hlen. by eapply lookup_lt_Some. }
      destruct (wh_shift _ _ _ _ _ _ _ WH Hc) as [d Hd].
      destruct (Hnew i c c' Hc Hc') as (t & m & Ht & Hm & Hv & Eh & En).
      destruct (Hts i c d t Hc Hd Ht) as [Et Hnone].
      exists c, d, t, m. naive_solver. }
    have Hnone : H !! s' = None.
    { destruct (H !! s') as [[z V]|] eqn:Hs; [|done]. exfalso.
      destruct (lookup_lt_is_Some_2 cs' 0%nat) as [c0' Hc0'].
      { rewrite Hlen (wh_len WH). lia. }
      destruct (Hget 0%nat c0' Hc0') as (c0 & d0 & t0 & m0 & Hc0 & Hd0 & Ht0 & _ & _ & _ & _
        & Et0 & Hn0).
      rewrite (wh_shift0 WH) in Hd0. injection Hd0 as <-.
      destruct (wh_msg WH _ _ _ Hs) as (_ & ms0 & _ & _ & Hm).
      destruct (Hm 0%nat c0 0%Z Hc0 (wh_shift0 WH)) as (t & m & Et & _ & Hcm & _).
      have ? : t = t0 by lia. subst t. by rewrite Hn0 in Hcm. }
    split; [done|]. split.
    - by rewrite Hlen (wh_len WH).
    - apply (wh_shifts WH).
    - apply (wh_shift0 WH).
    - intros i c' d t'' Hc' Hd Ht''.
      destruct (Hget i c' Hc') as (c & d' & t & m & Hc & Hd' & _ & _ & _ & Eh & _ & Et & _).
      rewrite Hd in Hd'. injection Hd' as <-.
      rewrite Eh lookup_insert_is_Some' in Ht''. destruct Ht'' as [<-|Ht''].
      + exists s'. rewrite lookup_insert_eq. split; [by eexists|done].
      + destruct (wh_dom WH i c d t'' Hc Hd Ht'') as (s & Hs & Es).
        exists s. split; [|done]. rewrite lookup_insert_is_Some'. by right.
    - intros s z V. rewrite lookup_insert_Some. intros [[<- [= <- <-]]|[Hne Hs]].
      + split; [done|]. exists ms. do 2 (split; [done|]). intros i c' d Hc' Hd.
        destruct (Hget i c' Hc') as (c & d' & t & m & Hc & Hd' & Ht & Hm & Hv & Eh & _ & Et & _).
        rewrite Hd in Hd'. injection Hd' as <-.
        exists t, m. rewrite Eh lookup_insert_eq. done.
      + destruct (wh_msg WH s z V Hs) as (Hz & ms' & Hms' & EV & Hm).
        split; [done|]. exists ms'. do 2 (split; [done|]). intros i c' d Hc' Hd.
        destruct (Hget i c' Hc') as (c & d' & t & m & Hc & Hd' & _ & _ & _ & Eh & _ & Et & Hn).
        rewrite Hd in Hd'. injection Hd' as <-.
        destruct (Hm i c d Hc Hd) as (t1 & m1 & Et1 & Hms1 & Hcm1 & Hv1).
        exists t1, m1. rewrite Eh lookup_insert_ne; [done|]. intros ->. congruence.
    - intros i c' Hc'.
      destruct (Hget i c' Hc') as (c & _ & t & m & Hc & _ & _ & _ & _ & Eh & En & _ & Hn).
      rewrite Eh En. destruct (wh_local WH i c Hc) as [AL NA]. split; [|done].
      eapply alloc_local_mono; [|done|exact AL]. by apply insert_subseteq.
  Qed.

  (** The bytes of a number below [2 ^ 64] are the number. *)
  Lemma bytes_number_seq z a k :
    bytes_number ((λ j, LitInt (byte_of z j)) <$> seq a k) =
    Some (le_num ((λ j, byte_of z j) <$> seq a k)).
  Proof.
    revert a. induction k as [|k IH]; intros a; [done|]. simpl.
    rewrite decide_True; [|apply byte_of_range]. by rewrite IH.
  Qed.

  Lemma bytes_number_mem_int z :
    (0 ≤ z < 2 ^ 64)%Z → bytes_number (mem_int z 8) = Some z.
  Proof.
    intros Hz. rewrite /mem_int bytes_number_seq le_num_bytes. f_equal.
    apply Z.mod_small. rewrite (_ : (256 ^ 8 = 2 ^ 64)%Z); [done|done].
  Qed.

  (** Eight bytes that are the bytes of a number below [2 ^ 64] are that
      number as a word. *)
  Lemma bytes_word_int bs zs w :
    (0 ≤ zs < 2 ^ 64)%Z → length bs = 8%nat →
    (∀ i b, bs !! i = Some b → b = LitInt (byte_of zs i)) →
    bytes_word bs = Some w → bs = mem_int zs 8 ∧ w = LitInt zs.
  Proof.
    intros Hzs Hlen Hb Hw.
    have Ebs : bs = mem_int zs 8.
    { apply list_eq. intros i. destruct (decide (i < 8)%nat) as [Hi|Hi].
      - rewrite mem_int_lookup; [|done].
        destruct (lookup_lt_is_Some_2 bs i) as [b Hbi]; [lia|].
        rewrite Hbi. by rewrite (Hb i b Hbi).
      - rewrite !lookup_ge_None_2; [done|by rewrite mem_int_length; lia|lia]. }
    split; [done|]. subst bs.
    rewrite (bytes_word_number _ zs) in Hw; [by injection Hw as <-|].
    by apply bytes_number_mem_int.
  Qed.
End whist.

(** A run of separating conjunctions over one list, read over another list
    of the same length. *)
Lemma big_sepL_transfer {PROP : bi} {A B} (Φ : nat → A → PROP)
    (Ψ : nat → B → PROP) (xs : list A) (ys : list B) :
  length xs = length ys →
  (∀ i x y, xs !! i = Some x → ys !! i = Some y → Φ i x ⊢ Ψ i y) →
  ([∗ list] i ↦ x ∈ xs, Φ i x) ⊢ [∗ list] i ↦ y ∈ ys, Ψ i y.
Proof.
  revert Φ Ψ ys. induction xs as [|x xs IH]; intros Φ Ψ [|y ys] Hlen HΦ;
    simplify_eq/=; [done|].
  rewrite (HΦ 0%nat x y) //. f_equiv.
  apply (IH (λ i, Φ (S i)) (λ i, Ψ (S i))); [done|]. intros i x' y' ??.
  by apply (HΦ (S i)).
Qed.

Lemma big_sepL_imap_iff {PROP : bi} {A B} (f : nat → A → B) (Φ : nat → B → PROP)
    (xs : list A) :
  ([∗ list] i ↦ y ∈ imap f xs, Φ i y) ⊣⊢ [∗ list] i ↦ x ∈ xs, Φ i (f i x).
Proof.
  revert f Φ. induction xs as [|x xs IH]; intros f Φ; [done|].
  simpl. f_equiv. apply (IH (λ i, f (S i)) (λ i, Φ (S i))).
Qed.

Section cell.
  Context `{!memG Σ, !atomicG Σ, !cellG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Local Typeclasses Transparent access owned cell fill in_block.
  Implicit Types (l : loc) (γ : cell_name) (rule : Z → phase) (z e d : Z).
  Implicit Types (t : time) (V : view) (q : Qp) (H : whist).
  Implicit Types (tid : thread_id) (E : coPset).

  (** The marks of the blocks of the eight cells. *)
  Definition marks l : vProp := [∗ list] i ↦ _ ∈ replicate 8 (), in_block (l >> i).

  (** The eight cells of the machine and what holds them in step: the
      writes [H] of the atomic cell, the view [Vb] that has seen every
      write and every atomic access, and the view [Vs] that the parts of
      the [Seen] have seen, together. *)
  Definition wbody l γ H Vb Vs : vProp :=
    ∃ cs, ⎡[∗ list] i ↦ c ∈ cs, wcell_own (l >> i) c⎤ ∗
      ⌜placed_at u64 l ∧ wide_hist l γ.(cell_shift) γ.(cell_init) H cs ∧
       cells_local l cs Vb ∧ (∀ s x, H !! s = Some x → x.2 ⊑ Vb) ∧ Vb ⊑ Vs⌝ ∗
      ⎡own γ.(cell_seen) (●F (to_latT Vs))⎤ ∗ marks l ∗ fills l 1 (replicate 8 0%nat).

  (** [Cell(at, id, rule, value, w)]: the atomic cell at [l] holds [z],
      which its last write, of stamp [t] and view [V], wrote. It does not
      depend on what a thread has seen. *)
  Definition acell l γ rule z t V : vProp :=
    ∃ H Vb Vs, wbody l γ H Vb Vs ∗ ⌜last_write rule H t z V⌝ ∗
      ⎡γ.(cell_hist) ↪●MAP H⎤ ∗ ⎡[∗ map] s ↦ x ∈ H, γ.(cell_hist) ↪◯MAP[s]□ x⎤ ∗
      ⎡ghost_var γ.(cell_turn) (DfracOwn (turn_part (rule z))) t⎤.

  (** [Seen(at, id, part)]: the thread has seen the cell, and every access
      made through this part. *)
  Definition aseen l γ q : vProp :=
    ∃ V, ⊒V ∗ ⌜γ.(cell_init) ⊑ V⌝ ∗ ⎡own γ.(cell_seen) (◯F{q} (to_latT V))⎤.

  (** [Turn(at, id, w)]: the value of the cell is [Held], [w] is its last
      write, and the thread has seen it. It is held once. *)
  Definition turn l γ t : vProp :=
    ⎡ghost_var γ.(cell_turn) (DfracOwn (1/2)) t⎤ ∗ seen_time l t.

  (** [Wrote(id, w, value)]: the write [w] of the cell wrote [value]. A
      fact, which does not depend on what a thread has seen. *)
  Definition wrote l γ t z V : vProp := ⎡γ.(cell_hist) ↪◯MAP[t]□ (z, V)⎤.

  (** The atomic cell at [l], every access to which is at [SeqCst], holds
      [z], which its last write wrote. That write is the only one the cell
      has, or the view of all the threads holds it: a load at [SeqCst] then
      reads it and no older write, and a write at [SeqCst] goes after it.
      So the last write is the state, with no rule and no [Turn]. It does
      not depend on what a thread has seen. *)
  Definition seqcell l γ z : vProp :=
    ∃ H Vb Vs t V, wbody l γ H Vb Vs ∗ ⌜seq_write H t z V⌝ ∗
      (⌜H = {[t := (z, V)]}⌝ ∨ ∃ 𝓢 : view, ⎡sc_view 𝓢⎤ ∗ ⌜Some t ⊑ 𝓢 !!w l⌝).

  (** [RiseCell(at, id, value, w)]: the rising cell at [l] holds [z], which
      its last write, of stamp [t] and view [V], wrote. It is a [Cell] whose
      every value is [Held], whose writes rise. It does not depend on what
      a thread has seen. *)
  Definition rcell l γ z t V : vProp :=
    ∃ H Vb Vs, wbody l γ H Vb Vs ∗ ⌜last_write held H t z V ∧ rising H⌝ ∗
      ⎡γ.(cell_hist) ↪●MAP H⎤ ∗ ⎡[∗ map] s ↦ x ∈ H, γ.(cell_hist) ↪◯MAP[s]□ x⎤ ∗
      ⎡ghost_var γ.(cell_turn) (DfracOwn (1/2)) t⎤.

  Global Instance marks_persistent l : Persistent (marks l).
  Proof. rewrite /marks. apply _. Qed.
  Global Instance marks_objective l : Objective (marks l).
  Proof. rewrite /marks. apply _. Qed.
  Global Instance fills_objective l q bs : Objective (fills l q bs).
  Proof. rewrite /fills. apply _. Qed.
  Global Instance wbody_objective l γ H Vb Vs : Objective (wbody l γ H Vb Vs).
  Proof. apply _. Qed.
  Global Instance seqcell_objective l γ z : Objective (seqcell l γ z).
  Proof. apply _. Qed.
  Global Instance rcell_objective l γ z t V : Objective (rcell l γ z t V).
  Proof. apply _. Qed.
  Global Instance cell_objective l γ rule z t V :
    Objective (acell l γ rule z t V).
  Proof. apply _. Qed.
  Global Instance wrote_objective l γ t z V : Objective (wrote l γ t z V).
  Proof. apply _. Qed.
  Global Instance wrote_persistent l γ t z V : Persistent (wrote l γ t z V).
  Proof. apply _. Qed.

  Lemma marks_lookup l (i : nat) : (i < 8)%nat → marks l ⊢ in_block (l >> i).
  Proof.
    intros Hi. rewrite /marks (big_sepL_lookup _ _ i ()); [done|].
    by apply lookup_replicate_2.
  Qed.

  (** ** The access to a cell of a [u64], taken apart *)

  Lemma access_u64_split l z :
    access u64 l (Init z) 1 ⊣⊢
    ⌜placed_at u64 l ∧ (0 ≤ z < 2 ^ 64)%Z⌝ ∗ cells l 1 (LitV <$> mem_int z 8) ∗
    fills l 1 (replicate 8 0%nat).
  Proof.
    rewrite /access /owned. iSplit.
    - iIntros "[%Hp [(%ws & Hl & %Hw) [Hf _]]]". destruct Hw as [Hz ->].
      rewrite bytes_vals num_bytes_lit. iFrame. iPureIntro. split; [done|].
      rewrite /in_width (_ : (256 ^ 8 = 2 ^ 64)%Z) in Hz; [done|done].
    - iIntros "([%Hp %Hz] & Hl & Hf)". iSplit; [done|]. iFrame "Hf". iSplitL "Hl".
      + iExists _. iFrame "Hl". iPureIntro. rewrite bytes_vals num_bytes_lit.
        split; [|done]. rewrite /in_width (_ : (256 ^ 8 = 2 ^ 64)%Z); [done|done].
      + by rewrite /towers /= /tower /=.
  Qed.

  (** ** A cell of the machine, as the logic owns it *)

  (** What a points-to of the machine says at a view [V] the thread has
      seen: its one write, of the value, and what [V] has seen of the
      cell. *)
  Definition na_facts l (c : wcell) t (m : baseMessage) (v : val) V : Prop :=
    c.(wc_hist) = {[t := m]} ∧ memval_val_rel m.(mval) v ∧
    default ∅ m.(mrel) ⊑ V ∧ seen_local l t V ∧
    atr_local l c.(wc_ar) V ∧ atw_local l c.(wc_aw) V ∧ na_local l c.(wc_nr) V.

  Lemma na_facts_mono l c t m v V V' :
    V ⊑ V' → na_facts l c t m v V → na_facts l c t m v V'.
  Proof.
    intros LE (Eh & Hv & Hrel & HS & AR & AW & NA). split_and!; [done|done| | | | |].
    - by etrans.
    - by eapply seen_local_mono.
    - by eapply atr_local_mono.
    - by eapply atw_local_mono.
    - by eapply na_local_mono.
  Qed.

  Lemma na_wcell l v :
    l ↦ v ⊢ ∃ c t m V, ⎡wcell_own l c⎤ ∗ ⊒V ∗ ⌜na_facts l c t m v V⌝.
  Proof.
    iStartProof (iProp _). iIntros (V) "H".
    rewrite own_loc_na_eq /own_loc_na_def.
    iDestruct "H" as (t m) "(H & %VAL & %Hrel)".
    iDestruct "H" as (rsa rsn ws) "(%GH & %AL & %AR & %AW & H)".
    iDestruct "H" as "[[%Va %NA] (Hh & Har & Haw & Hnr)]".
    iExists (WCell {[t := m]} rsa ws rsn), t, m, V. rewrite /wcell_own /=. iFrame.
    iSplit; [done|]. iPureIntro.
    destruct AL as (t' & m' & [<- <-]%lookup_singleton_Some & _ & HS).
    destruct NA as [NA LEa]. split_and!; try done.
    by eapply na_local_mono.
  Qed.

  Lemma wcell_na l c t m v V :
    good_hist {[t := m]} → na_facts l c t m v V →
    ⊒V ∗ ⎡wcell_own l c⎤ ⊢ l ↦ v.
  Proof.
    intros GH (Eh & VAL & Hrel & HS & AR & AW & NA).
    iStartProof (iProp _). iIntros (V0) "[%LE (Hh & Har & Haw & Hnr)]".
    rewrite own_loc_na_eq /own_loc_na_def. rewrite Eh.
    iExists t, m. iSplit; [|iPureIntro; split; [done|by etrans]].
    iExists c.(wc_ar), c.(wc_nr), c.(wc_aw). iFrame. iSplit; [done|].
    iSplit; [|iSplit; [|iSplit]].
    - iPureIntro. exists t, m. split; [by rewrite lookup_singleton_eq|].
      split; [by inversion VAL|]. by eapply seen_local_mono.
    - iPureIntro. by eapply atr_local_mono.
    - iPureIntro. by eapply atw_local_mono.
    - iExists V. iPureIntro. done.
  Qed.

  (** The points-to of a run of cells, as the logic owns them. *)
  Lemma cells_wcells l (ws : list val) :
    ([∗ list] i ↦ w ∈ ws, (l >> i) ↦ w) ⊢
    ∃ cs (ts : list time) (ms : list baseMessage) V,
      ⎡[∗ list] i ↦ c ∈ cs, wcell_own (l >> i) c⎤ ∗ ⊒V ∗
      ⌜length cs = length ws ∧ length ts = length ws ∧ length ms = length ws ∧
       ∀ i c t m w, cs !! i = Some c → ts !! i = Some t → ms !! i = Some m →
         ws !! i = Some w → na_facts (l >> i) c t m w V⌝.
  Proof.
    revert l. induction ws as [|w ws IH]; intros l.
    - iIntros "_". iDestruct (monPred_in_intro True%I with "[//]") as (V0) "[#HV0 _]".
      iExists [], [], [], V0. iSplitR; [by rewrite big_sepL_nil embed_emp|]. iSplit; [done|]. iPureIntro.
      split_and!; [done..|]. by intros [].
    - rewrite big_sepL_cons. iIntros "[Hw Hws]".
      iAssert ([∗ list] i ↦ w ∈ ws, ((l >> 1) >> i) ↦ w)%I with "[Hws]" as "Hws".
      { iApply (big_sepL_impl with "Hws"). iIntros "!>" (i w' _) "H".
        by rewrite shift_succ. }
      iDestruct (IH with "Hws") as (cs ts ms V) "(Hcs & #HV & %F)".
      destruct F as (Lc & Lt & Lm & F).
      rewrite shift_lblock_0.
      iDestruct (na_wcell with "Hw") as (c t m V0) "(Hc & #HV0 & %F0)".
      iExists (c :: cs), (t :: ts), (m :: ms), (V0 ⊔ V). iSplitL "Hc Hcs".
      { rewrite big_sepL_cons shift_lblock_0. iFrame "Hc".
        rewrite (wcells_shift (λ l c, wcell_own l c)). iFrame. }
      iSplit; [iApply monPred_in_view_op; by iFrame "#"|]. iPureIntro.
      split_and!; [simpl; lia..|].
      intros [|i] c' t' m' w'; simpl; intros Hc Ht Hm Hw.
      + simplify_eq. rewrite shift_lblock_0. eapply na_facts_mono; [|done]. solve_lat.
      + rewrite -shift_succ. eapply na_facts_mono; [|by eapply F]. solve_lat.
  Qed.

  (** A thread that has seen a view has seen what it has seen. *)
  Lemma seen_time_intro l t V : seen_local l t V → ⊒V ⊢@{vPropI Σ} seen_time l t.
  Proof.
    intros HS. iStartProof (iProp _). iIntros (V0) "%LE". iPureIntro.
    by eapply seen_local_mono.
  Qed.

  (** ** The parts of a [Seen] *)

  Lemma aseen_split l γ q1 q2 :
    aseen l γ (q1 + q2) ⊣⊢ aseen l γ q1 ∗ aseen l γ q2.
  Proof.
    iSplit.
    - iIntros "(%V & #HV & %Hi & Hs)".
      assert (to_latT V ≡ to_latT V ⋅ to_latT V) as Heq.
      { by rewrite lat_op_join' lat_join_idem_L. }
      rewrite Heq frac_auth_frag_op own_op embed_sep.
      iDestruct "Hs" as "[H1 H2]".
      iSplitL "H1"; iExists V; by iFrame "#∗%".
    - iIntros "[(%V1 & #HV1 & %Hi1 & H1) (%V2 & #HV2 & %Hi2 & H2)]".
      iExists (V1 ⊔ V2). iSplit; [|iSplit].
      + iApply monPred_in_view_op. by iFrame "#".
      + iPureIntro. solve_lat.
      + rewrite -lat_op_join' frac_auth_frag_op own_op embed_sep. iFrame.
  Qed.

  Lemma aseen_cut l γ q1 q2 :
    aseen l γ (q1 + q2) ⊢ aseen l γ q1 ∗ aseen l γ q2.
  Proof. by rewrite aseen_split. Qed.
  Lemma aseen_join l γ q1 q2 :
    aseen l γ q1 ∗ aseen l γ q2 ⊢ aseen l γ (q1 + q2).
  Proof. by rewrite aseen_split. Qed.

  (** A [Seen] is put at a view the thread has seen, and taken from it. *)
  Lemma aseen_at l γ q : aseen l γ q ⊢ ∃ V, ⊒V ∗ @{V} aseen l γ q.
  Proof. iIntros "H". iDestruct (view_at_intro with "H") as (V) "[$ $]". Qed.

  (** ** A cell is made, and unmade *)

  (** The eight cells of an access to a [u64], as the logic owns them. *)
  Lemma wbody_cells l z :
    access u64 l (Init z) 1 ⊢
    ∃ cs ts ms V, ⎡[∗ list] i ↦ c ∈ cs, wcell_own (l >> i) c⎤ ∗ ⊒V ∗
      ⌜placed_at u64 l ∧ (0 ≤ z < 2 ^ 64)%Z ∧ length cs = 8%nat ∧
       length ts = 8%nat ∧ length ms = 8%nat ∧
       ∀ i c t m, cs !! i = Some c → ts !! i = Some t → ms !! i = Some m →
         na_facts (l >> i) c t m #(byte_of z i) V⌝ ∗
      marks l ∗ fills l 1 (replicate 8 0%nat).
  Proof.
    rewrite access_u64_split. iIntros "([%Hpl %Hz] & Hl & Hf)".
    rewrite /cells /cell big_sepL_sep. iDestruct "Hl" as "[Hl #Hb]".
    iDestruct (cells_wcells with "Hl") as (cs ts ms V) "(Hcs & #HV & %F)".
    destruct F as (Lc & Lt & Lm & F). rewrite length_fmap mem_int_length in Lc Lt Lm.
    iExists cs, ts, ms, V. iFrame "Hcs HV Hf". iSplit.
    { iPureIntro. split_and!; try done; try lia. intros i c t m Hc Ht Hm.
      apply (F i c t m); [done..|]. rewrite list_lookup_fmap mem_int_lookup; [done|].
      rewrite -Lc. by eapply lookup_lt_Some. }
    rewrite /marks. iApply big_sepL_forall. iIntros (k [] Hk).
    apply lookup_replicate in Hk as [_ Hk].
    destruct (lookup_lt_is_Some_2 (LitV <$> mem_int z 8) k) as [w Hw].
    { by rewrite length_fmap mem_int_length. }
    by iDestruct (big_sepL_lookup with "Hb") as "[$ _]".
  Qed.

  (** The eight cells made atomic: one write, of [z]. *)
  Lemma wbody_make l z (P : vProp) :
    P -∗ access u64 l (Init z) 1 ==∗
    ∃ ds Vi H γs Vw, wbody l (CellName γs γs γs ds Vi) H Vw Vw ∗
      ⎡own γs (◯F (to_latT Vw))⎤ ∗ ⊒Vw ∗ @{Vw} P ∗ ⌜Vi ⊑ Vw⌝ ∗
      ∃ t0, seen_time l t0 ∗ ⌜H = {[t0 := (z, Vw)]}⌝.
  Proof.
    iIntros "HP Hl".
    iDestruct (wbody_cells with "Hl") as (cs ts ms V) "(Hcs & #HV & %F & #Hmk & Hf)".
    destruct F as (Hpl & Hz & Lc & Lt & Lm & F).
    iDestruct (view_at_intro with "HP") as (VP) "[#HVP HP]".
    set Vi := VP ⊔ V.
    set Vw := Vi ⊔ msg_join ms.
    set t0 := ts !!! 0%nat.
    set ds := (λ t, (Z.pos t - Z.pos t0)%Z) <$> ts.
    set H : whist := {[t0 := (z, Vw)]}.
    have Fi : ∀ i, (i < 8)%nat → ∃ c t m, cs !! i = Some c ∧ ts !! i = Some t ∧
      ms !! i = Some m ∧ ds !! i = Some (Z.pos t - Z.pos t0)%Z ∧
      na_facts (l >> i) c t m #(byte_of z i) V.
    { intros i Hi. destruct (lookup_lt_is_Some_2 cs i) as [c Hc]; [lia|].
      destruct (lookup_lt_is_Some_2 ts i) as [t Ht]; [lia|].
      destruct (lookup_lt_is_Some_2 ms i) as [m Hm]; [lia|].
      exists c, t, m. split_and!; [done..| |by apply F].
      by rewrite /ds list_lookup_fmap Ht. }
    have Ht0 : ts !! 0%nat = Some t0.
    { rewrite /t0 list_lookup_total_alt. destruct (ts !! 0%nat) eqn:E; [done|].
      apply lookup_ge_None_1 in E. lia. }
    have Hlen : ∀ i c, cs !! i = Some c → (i < 8)%nat.
    { intros i c Hc. rewrite -Lc. by eapply lookup_lt_Some. }
    have Hmsg : msg_join ms ⊑ V.
    { apply msg_join_lub. intros i m Hm.
      have Hi : (i < 8)%nat by rewrite -Lm; eapply lookup_lt_Some.
      destruct (Fi i Hi) as (c & t & m' & _ & _ & Hm' & _ & NF).
      rewrite Hm in Hm'. injection Hm' as <-. apply NF. }
    have LeV : V ⊑ Vw by rewrite /Vw /Vi; solve_lat.
    have LeVw : Vw ⊑ Vi by rewrite /Vw /Vi; solve_lat.
    have WH : wide_hist l ds Vi H cs.
    { split.
      - done.
      - by rewrite /ds length_fmap.
      - by rewrite /ds list_lookup_fmap Ht0 /= Z.sub_diag.
      - intros i c d t Hc Hd Ht.
        destruct (Fi i (Hlen i c Hc)) as (c' & ti & m & Hc' & _ & _ & Hd' & NF).
        rewrite Hc in Hc'. injection Hc' as <-. rewrite Hd in Hd'. injection Hd' as ->.
        destruct NF as (Eh & _). rewrite Eh in Ht.
        apply lookup_singleton_is_Some in Ht as <-.
        exists t0. split; [by rewrite lookup_singleton_eq|]. lia.
      - intros s z' V'. rewrite lookup_singleton_Some. intros [<- [= <- <-]].
        split; [done|]. exists ms. do 2 (split; [done|]). intros i c d Hc Hd.
        destruct (Fi i (Hlen i c Hc)) as (c' & ti & m & Hc' & _ & Hm & Hd' & NF).
        rewrite Hc in Hc'. injection Hc' as <-. rewrite Hd in Hd'. injection Hd' as ->.
        destruct NF as (Eh & VAL & _). exists ti, m. split; [lia|]. split; [done|].
        rewrite Eh lookup_singleton_eq. split; [done|]. by inversion VAL.
      - intros i c Hc.
        destruct (Fi i (Hlen i c Hc)) as (c' & ti & m & Hc' & _ & _ & _ & NF).
        rewrite Hc in Hc'. injection Hc' as <-.
        destruct NF as (Eh & VAL & _ & HS & _ & _ & NA). split.
        + rewrite Eh. exists ti, m. split; [by rewrite lookup_singleton_eq|].
          split; [by inversion VAL|]. eapply seen_local_mono; [|done]. solve_lat.
        + eapply na_local_mono; [done| |done]. solve_lat. }
    have CL : cells_local l cs Vw.
    { intros i c Hc.
      destruct (Fi i (Hlen i c Hc)) as (c' & ti & m & Hc' & _ & _ & _ & NF).
      rewrite Hc in Hc'. injection Hc' as <-.
      destruct (na_facts_mono _ _ _ _ _ _ _ LeV NF) as (Eh & _ & _ & HS & AR & AW & _).
      split; [done|]. split; [done|]. intros t Ht. rewrite Eh in Ht.
      by apply lookup_singleton_is_Some in Ht as <-. }
    have HS0 : seen_local l t0 V.
    { destruct (Fi 0%nat ltac:(lia)) as (c & t & m & _ & Ht & _ & _ & NF).
      rewrite Ht0 in Ht. injection Ht as <-. rewrite shift_lblock_0 in NF. apply NF. }
    iAssert (⊒Vw)%I as "#HVw".
    { iApply (monPred_in_mono with "[]"); [exact LeVw|].
      iApply monPred_in_view_op. by iFrame "#". }
    iMod (own_alloc (●F (to_latT Vw) ⋅ ◯F (to_latT Vw))) as (γs) "[Ha Hs]";
      [by apply frac_auth_valid|].
    iModIntro. iExists ds, Vi, H, γs, Vw. iFrame "Hs HVw".
    iSplitL "Hcs Ha Hf".
    { iExists cs. iFrame "Hcs Ha Hmk Hf". iPureIntro. split_and!; [done..| |done].
      intros s x [<- <-]%lookup_singleton_Some. done. }
    iSplitL "HP"; [iApply (view_at_mono_2 with "HP"); rewrite /Vw /Vi; solve_lat|].
    iSplit; [iPureIntro; rewrite /Vw; solve_lat|].
    iExists t0. iSplit; [|done]. by iApply (seen_time_intro with "HV").
  Qed.

  (** [share]: the whole access to a cell of a [u64] makes it atomic. The
      one who makes it holds the whole [Seen], and the [Turn] where the
      value is [Held]. *)
  Lemma cell_make l rule z (P : vProp) :
    P -∗ access u64 l (Init z) 1 ==∗
    ∃ γ t V, acell l γ rule z t V ∗ aseen l γ 1 ∗ ⊒V ∗ @{V} P ∗
      wrote l γ t z V ∗
      (if decide (rule z = Held) then turn l γ t else True).
  Proof.
    iIntros "HP Hl".
    iMod (wbody_make with "HP Hl")
      as (ds Vi H γs Vw) "(Hb & Hs & #HVw & HP & %LeVi & %t0 & #Hst & ->)".
    iMod (ghost_map_alloc {[t0 := (z, Vw)]}) as (γh) "[Hm Hel]".
    rewrite big_sepM_singleton. iMod (ghost_map_elem_persist with "Hel") as "#Hel".
    iMod (ghost_var_alloc t0) as (γt) "Ht".
    set γ := CellName γh γs γt ds Vi.
    iAssert (wbody l γ {[t0 := (z, Vw)]} Vw Vw) with "[Hb]" as "Hb"; [iExact "Hb"|].
    iAssert (aseen l γ 1) with "[Hs]" as "Hs".
    { iExists Vw. by iFrame "HVw Hs". }
    assert (last_write rule {[t0 := (z, Vw)]} t0 z Vw) as Hl.
    { split; [by rewrite lookup_singleton_eq|].
      intros t' z' V' [<- _]%lookup_singleton_Some. split; [done|]. done. }
    iAssert (⎡ghost_var γt (DfracOwn (turn_part (rule z))) t0⎤ ∗
             (if decide (rule z = Held) then turn l γ t0 else True))%I
      with "[Ht]" as "[Ht Htn]".
    { destruct (decide (rule z = Held)) as [Hr|Hr].
      - rewrite Hr /turn_part. iDestruct "Ht" as "[$ Ht]". by iFrame "Ht Hst".
      - assert (turn_part (rule z) = 1%Qp) as ->; [by destruct (rule z)|]. by iFrame. }
    iModIntro. iExists γ, t0, Vw. iFrame "Hs HVw Htn HP". iSplit; [|done].
    iExists _, Vw, Vw. iFrame "Hb Hm Ht". iSplit; [done|].
    by rewrite big_sepM_singleton.
  Qed.

  (** The whole [Seen] has seen what the eight cells hold. *)
  Lemma wbody_whole_seen l γ H Vb Vs V1 :
    wbody l γ H Vb Vs -∗ ⊒V1 -∗ ⎡own γ.(cell_seen) (◯F (to_latT V1))⎤ -∗
    ⊒Vb ∗ wbody l γ H Vb Vs ∗ ⎡own γ.(cell_seen) (◯F (to_latT V1))⎤.
  Proof.
    iIntros "(%cs & Hcs & %F & Ha & Hmk & Hf) #HV1 Hs".
    iDestruct (own_valid_2 with "Ha Hs") as %Hv%frac_auth_agree.
    apply (inj to_latT) in Hv.
    iSplit.
    { iApply (monPred_in_mono with "HV1"). destruct F as (_ & _ & _ & _ & HVs).
      simpl. by rewrite HVs Hv. }
    iFrame "Hs". iExists cs. by iFrame.
  Qed.

  (** The eight cells, and the whole [Seen], give the access back. *)
  Lemma wbody_unmake l γ H Vb Vs t z V V1 E :
    ↑histN ⊆ E → H !! t = Some (z, V) →
    (∀ t' x, H !! t' = Some x → (t' ≤ t)%positive) →
    ⎡hist_inv⎤ -∗ wbody l γ H Vb Vs -∗ ⊒V1 -∗
    ⎡own γ.(cell_seen) (◯F (to_latT V1))⎤ ={E}=∗ access u64 l (Init z) 1.
  Proof.
    iIntros (SUB Ht Hmax) "#Hinv Hb #HV1 Hs".
    iDestruct (wbody_whole_seen with "Hb HV1 Hs") as "(#HVb & Hb & _)".
    iDestruct "Hb" as (cs) "(Hcs & %F & _ & #Hmk & Hf)".
    destruct F as (Hpl & WH & CL & HVb & _).
    destruct (wh_msg WH _ _ _ Ht) as (Hz & ms & Hms & EV & Hm).
    have HVt : V ⊑ Vb by apply (HVb t (z, V) Ht).
    have HVi : γ.(cell_init) ⊑ Vb by rewrite -HVt EV; solve_lat.
    rewrite embed_big_sepL.
    iMod (big_sepL_fupd _ (λ i c, (l >> i) ↦ #(byte_of z i))%I with "[Hcs]") as "Hpts".
    { iApply (big_sepL_impl with "Hcs"). iIntros "!>" (i c Hc) "Hc".
      destruct (wh_shift _ _ _ _ _ _ _ WH Hc) as [d Hd].
      destruct (wh_last _ _ _ _ _ _ _ _ _ _ WH Ht Hmax Hc Hd) as (tm & Etm & [_ Hmx]).
      destruct (Hm i c d Hc Hd) as (t' & m & Et' & Hmi & Hcm & Hv).
      have ? : t' = tm by lia. subst t'.
      iDestruct "Hc" as "(Hh & Har & Haw & Hnr)".
      iInv histN as (σ) ">[Hσ ctx]" "HClose".
      iEval (rewrite -(insert_id _ _ _ Hcm)) in "Hh".
      iMod (hist_ctx_hist_drop_singleton with "ctx Hh") as "[ctx Hh]";
        [done|by rewrite Hv|].
      iDestruct (hist_ctx_hist_good with "ctx Hh") as %GH.
      iMod ("HClose" with "[Hσ ctx]") as "_"; [iExists _; by iFrame|].
      iModIntro.
      iApply (wcell_na (l >> i) (WCell {[tm := m]} c.(wc_ar) c.(wc_aw) c.(wc_nr))
                tm m _ Vb GH).
      { destruct (CL i c Hc) as (AR & AW & SL).
        destruct (wh_local WH i c Hc) as [_ NA].
        split_and!; [done| | | |done|done|].
        - rewrite Hv. constructor.
        - etrans; [by eapply msg_join_le|]. rewrite -HVt EV. solve_lat.
        - apply SL. by eexists.
        - by eapply na_local_mono. }
      iFrame "HVb". rewrite /wcell_own /=. iFrame. }
    iModIntro. rewrite access_u64_split. iFrame "Hf". iSplit; [done|].
    rewrite /cells /cell big_sepL_sep. iSplitL "Hpts".
    - iApply (big_sepL_transfer with "Hpts").
      { by rewrite length_fmap mem_int_length (wh_len WH). }
      intros i c w Hc Hw.
      have Hi : (i < 8)%nat by rewrite -(wh_len WH); eapply lookup_lt_Some.
      rewrite list_lookup_fmap mem_int_lookup in Hw; [|done]. by injection Hw as <-.
    - iApply big_sepL_forall. iIntros (k w Hk).
      have Hk' : (k < 8)%nat.
      { apply lookup_lt_Some in Hk. by rewrite length_fmap mem_int_length in Hk. }
      iSplit; [by iApply marks_lookup|]. iPureIntro.
      by eapply Forall_lookup_1; [apply mem_int_bytes|].
  Qed.

  (** The whole [Seen] has seen every access to the cell, and so its last
      write. *)
  Lemma cell_whole_seen l γ rule z t V :
    acell l γ rule z t V -∗ aseen l γ 1 -∗ ⊒V.
  Proof.
    iIntros "(%H & %Vb & %Vs & Hb & %Hl & _) (%V1 & #HV1 & _ & Hs)".
    iDestruct (wbody_whole_seen with "Hb HV1 Hs") as "(#HVb & Hb & _)".
    iDestruct "Hb" as (cs) "(_ & %F & _)". destruct F as (_ & _ & _ & HVb & _).
    iApply (monPred_in_mono with "HVb"). destruct Hl as [Ht _].
    by apply (HVb t (z, V)).
  Qed.

  (** [unshare]: the cell and the whole [Seen] give the access back, with
      the value of the cell in it. *)
  Lemma cell_unmake l γ rule z t V E :
    ↑histN ⊆ E →
    ⎡hist_inv⎤ -∗ acell l γ rule z t V -∗ aseen l γ 1 ={E}=∗
    access u64 l (Init z) 1.
  Proof.
    iIntros (SUB) "#Hinv (%H & %Vb & %Vs & Hb & %Hl & _) (%V1 & #HV1 & _ & Hs)".
    destruct Hl as [Ht Hall].
    iApply (wbody_unmake with "Hinv Hb HV1 Hs"); [done|done|].
    intros t' [z' V'] Ht'. by destruct (Hall _ _ _ Ht') as [? _].
  Qed.

  (** ** What a write of the cell says of its last write *)

  Lemma cell_wrote l γ rule z t V t' z' V' :
    acell l γ rule z t V -∗ wrote l γ t' z' V' -∗
    ⌜(t' ≤ t)%positive ∧ (t' = t → z' = z ∧ V' = V) ∧
     (rule z' = Final → t' = t)⌝.
  Proof.
    iIntros "(%H & %Vb & %Vs & _ & %Hl & Hm & _) Hw".
    iDestruct (ghost_map_lookup with "Hm Hw") as %Ht'.
    iPureIntro. destruct Hl as [Ht Hall].
    destruct (Hall _ _ _ Ht') as (Hle & Hrest).
    split; [done|]. split.
    - intros ->. rewrite Ht in Ht'. by simplify_eq.
    - intros Hf. destruct (decide (t' = t)) as [|Hne]; [done|].
      by destruct (Hrest Hne) as [_ []].
  Qed.

  (** A [Turn] is of the last write, and the value is then [Held]. *)
  Lemma cell_turn_last l γ rule z t V t' :
    acell l γ rule z t V -∗ turn l γ t' -∗ ⌜t' = t ∧ rule z = Held⌝.
  Proof.
    iIntros "(%H & %Vb & %Vs & _ & _ & _ & _ & Ht) [Ht' _]".
    iDestruct (ghost_var_valid_2 with "Ht Ht'") as %[Hq ->].
    iPureIntro. split; [done|]. destruct (rule z); simpl in Hq; try done.
  Qed.

  Lemma turn_exclusive l γ t1 t2 : turn l γ t1 -∗ turn l γ t2 -∗ ⌜t1 = t2⌝.
  Proof.
    iIntros "[H1 _] [H2 _]".
    by iDestruct (ghost_var_agree with "H1 H2") as %->.
  Qed.

  (** ** The instructions on the eight cells *)

  (* The view a thread has is ghost state of the logic of the machine. *)
  Local Existing Instances histGpreS_tview hist_inG.

  (** The part of the [Seen] that an instruction took, after it: the view
      [V''] the thread has then is one more access that part has seen. *)
  Local Lemma seen_step γ q Vs Vq V'' :
    own γ.(cell_seen) (●F (to_latT Vs)) -∗ own γ.(cell_seen) (◯F{q} (to_latT Vq)) ==∗
    own γ.(cell_seen) (●F (to_latT (Vs ⊔ V''))) ∗
    own γ.(cell_seen) (◯F{q} (to_latT (Vq ⊔ V''))).
  Proof.
    iIntros "Ha Hs". iMod (own_update_2 with "Ha Hs") as "[$ $]"; [|done].
    apply frac_auth_update, latT_local_update.
  Qed.

  (** A load of the eight cells, at any order. It reads a write [s] of the
      atomic cell, and gives its value. *)
  Lemma wide_load (sco : bool) 𝓢0 l γ H Vb Vs t z V q o tid V0 E :
    Relaxed ⊑ o → (sco → o = SeqCst) → ↑histN ⊆ E →
    H !! t = Some (z, V) → (∀ t' x, H !! t' = Some x → (t' ≤ t)%positive) →
    {{{ wbody l γ H Vb Vs ∗ aseen l γ q ∗ ⊒V0 ∗ ⎡if sco then sc_view 𝓢0 else True⎤ }}}
      LoadN 8 o #l @ tid; E
    {{{ s (zs : Z) Vr V'', RET #zs;
        wbody l γ H (Vb ⊔ V'') (Vs ⊔ V'') ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗
        ⌜V0 ⊑ V'' ∧ H !! s = Some (zs, Vr) ∧ (sco → 𝓢0 !!w l ⊑ Some s)⌝ ∗
        (if decide (AcqRel ⊑ o) then ⌜Vr ⊑ V''⌝ else ▽{tid} (⊒Vr)) }}}.
  Proof.
    intros RLX SCO SUB Ht Hmax Φ. iStartProof (iProp _).
    iIntros (V1) "(Hb & Hsh & %LeV0 & SC)". iIntros (V2 LeV12) "Post".
    iDestruct "Hb" as (cs) "(Hcs & %F & Ha & #Hmk & Hf)".
    destruct F as (Hpl & WH & CL & HVb & LeVbs).
    iDestruct "Hsh" as (Vq) "(%LeVq & %Hiq & Hs)".
    rewrite wp_eq /wp_def /=.
    iIntros (𝓥 Le𝓥) "oL #sV".
    have LeVi : γ.(cell_init) ⊑ 𝓥.(cur) by rewrite Hiq LeVq LeV12 Le𝓥.
    have READY : wcells_ready 𝓥 l cs.
    { intros i c Hc. destruct (wh_local WH i c Hc) as [AL NA].
      split; [by eapply alloc_local_mono|by eapply na_local_mono]. }
    destruct (wh_msg WH _ _ _ Ht) as [Hz _].
    iApply program_logic.weakestpre.wp_fupd.
    iApply (iwp_wide_load sco 𝓢0 8 l o cs (mem_int z 8) z E 𝓥 with "[$sV $Hcs $SC]");
      [lia|done|done|done|apply WH|apply mem_int_length|by apply bytes_number_mem_int|
       done|by eapply wh_bytes|].
    iIntros "!>" (𝓥' w trs) "(#sV' & Hcs & %F)".
    destruct F as (Le𝓥' & r & bs' & Hw & Hlen & F).
    destruct (wh_cell _ _ _ _ _ 0 WH ltac:(lia)) as (c0 & d0 & Hc0 & _).
    destruct (F 0%nat c0 Hc0) as (tm0 & t0 & m0 & b0 & _ & _ & Hl0 & Et0 & _ & Hm0 & _ & _ & _ & _ & SC0).
    destruct (wh_read _ _ _ _ _ _ _ r c0 tm0 t0 WH Ht Hmax Hc0 Hl0 Et0 (mk_is_Some _ _ Hm0))
      as (zs & Vr & ms & Hs & Es & Hzs & Hms & EVr & Hmsg).
    have Hb' : ∀ i b, bs' !! i = Some b → b = LitInt (byte_of zs i).
    { intros i b Hb. have Hi : (i < 8)%nat by rewrite -Hlen; eapply lookup_lt_Some.
      destruct (wh_cell _ _ _ _ _ i WH Hi) as (c & d & Hc & _).
      destruct (F i c Hc) as (tm & t' & m & b'' & 𝓥i & 𝓥i' & Hl & Et' & Hb'' & Hm & Hv & _).
      rewrite Hb in Hb''. injection Hb'' as <-.
      destruct (Hmsg i c tm t' m Hc Hl Et' Hm) as [_ Hv']. rewrite Hv in Hv'.
      by injection Hv' as ->. }
    destruct (bytes_word_int bs' zs w Hzs Hlen Hb' Hw) as [_ ->].
    have LeVr : Vr ⊑ (if decide (AcqRel ⊑ o) then 𝓥'.(cur) else 𝓥'.(acq)).
    { rewrite EVr. apply lat_join_lub.
      - have LeVi' : γ.(cell_init) ⊑ 𝓥'.(cur).
        { etrans; [exact LeVi|]. by apply tview_sqsubseteq_cur. }
        destruct (decide _); [done|]. etrans; [exact LeVi'|apply cur_acq].
      - apply msg_join_lub. intros i m Hm.
        have Hi : (i < 8)%nat by rewrite -Hms; eapply lookup_lt_Some.
        destruct (wh_cell _ _ _ _ _ i WH Hi) as (c & d & Hc & _).
        destruct (F i c Hc) as (tm & t' & m' & b & 𝓥i & 𝓥i' & Hl & Et' & _ & Hm' & _ & _ &
          LEi' & RH & _).
        destruct (Hmsg i c tm t' m' Hc Hl Et' Hm') as [Hmm _].
        rewrite Hm in Hmm. injection Hmm as <-.
        etrans; [eapply read_helper_view_at; [exact RH|done|done]|].
        destruct (decide _).
        + by apply tview_sqsubseteq_cur.
        + by apply tview_sqsubseteq_acq. }
    set cs' := imap (λ i c, wc_read c (trs !!! i)) cs.
    have WH' : wide_hist l γ.(cell_shift) γ.(cell_init) H cs'.
    { apply (wh_same _ _ _ _ cs); [done|by rewrite /cs' length_imap|].
      intros i c c' Hc. rewrite /cs' list_lookup_imap Hc /=. by intros [= <-]. }
    have CL' : cells_local l cs' (Vb ⊔ 𝓥'.(cur)).
    { intros i c'. rewrite /cs' list_lookup_imap.
      destruct (cs !! i) as [c|] eqn:Hc; [|done]. intros [= <-].
      destruct (CL i c Hc) as (AR & AW & SL).
      destruct (F i c Hc) as (tm & t' & m & b & 𝓥i & 𝓥i' & _ & _ & _ & _ & _ & _ &
        LEi' & RH & _).
      have LEc : 𝓥i'.(cur) ⊑ 𝓥'.(cur) by apply tview_sqsubseteq_cur.
      split; [|split].
      - have AR' := read_helper_atr_local _ _ _ _ _ _ _ _ _ RH AR.
        rewrite /= decide_True in AR'; [|done].
        eapply atr_local_mono; [done| |exact AR']. solve_lat.
      - eapply atw_local_mono; [done| |exact AW]. solve_lat.
      - intros t'' Ht''. eapply seen_local_mono; [|by apply SL]. solve_lat. }
    iMod (seen_step _ _ _ _ 𝓥'.(cur) with "Ha Hs") as "[Ha Hs]".
    iMod (own_lat_auth_update with "oL") as "[$ oTV]"; [done|].
    have LEV1 : V2 ⊑ 𝓥'.(cur) by rewrite Le𝓥; apply tview_sqsubseteq_cur.
    iDestruct (objective_at (marks l) _ 𝓥'.(cur) with "Hmk") as "Hmk'".
    iDestruct (objective_at (fills _ _ _) _ 𝓥'.(cur) with "Hf") as "Hf".
    iModIntro. iApply ("Post" $! t0 zs Vr 𝓥'.(cur)).
    iSplitL "Hcs Ha Hf"; [|iSplit; [done|iSplitL "Hs"; [|iSplit]]].
    - iExists cs'. rewrite /cs' big_sepL_imap_iff. iFrame "Hcs Ha Hmk' Hf".
      iPureIntro. split_and!; [done|done|done| |solve_lat].
      intros s x Hx. etrans; [by apply (HVb s x)|solve_lat].
    - rewrite view_at_unfold_2. iExists (Vq ⊔ 𝓥'.(cur)). iFrame "Hs".
      iSplit; [iPureIntro; solve_lat|]. iPureIntro. solve_lat.
    - iPureIntro. split; [solve_lat|]. split; [done|].
      intros Hsco. rewrite shift_lblock_0 in SC0. by apply SC0.
    - destruct (decide (AcqRel ⊑ o)); [done|].
      rewrite acq_mod_eq /acq_mod_def /=. iExists _. iFrame "oTV". iPureIntro. done.
  Qed.

  (** A store of the eight cells, at any order: the bytes of [z'], which are
      one write [s'] of the atomic cell. It goes after [t], which the thread
      has seen, or which the view of all the threads holds. *)
  Lemma wide_store (sco : bool) 𝓢0 l γ H Vb Vs t z V q o (z' : Z) tid V0 Vrel E :
    Relaxed ⊑ o → (sco → o = SeqCst) → ↑histN ⊆ E → (0 ≤ z' < 2 ^ 64)%Z →
    H !! t = Some (z, V) → (∀ t' x, H !! t' = Some x → (t' ≤ t)%positive) →
    {{{ wbody l γ H Vb Vs ∗ aseen l γ q ∗ ⊒V0 ∗
        (if decide (AcqRel ⊑ o) then True else △{tid} (⊒Vrel)) ∗
        (seen_time l t ∨ ⌜sco ∧ Some t ⊑ 𝓢0 !!w l⌝) ∗
        ⎡if sco then sc_view 𝓢0 else True⎤ }}}
      StoreN 8 o #l #z' @ tid; E
    {{{ s' Vw V'', RET #☠;
        wbody l γ (<[s' := (z', Vw)]> H) (Vb ⊔ V'') (Vs ⊔ V'') ∗ ⊒V'' ∗
        @{V''} aseen l γ q ∗ @{V''} seen_time l s' ∗
        ⌜V0 ⊑ V'' ∧ (t < s')%positive ∧ H !! s' = None ∧ Vw ⊑ V'' ∧
         (if decide (AcqRel ⊑ o) then V'' = Vw else Vrel ⊑ Vw)⌝ ∗
        ⎡if sco then ∃ 𝓢', sc_view 𝓢' ∗ ⌜Some s' ⊑ 𝓢' !!w l⌝ else True⎤ }}}.
  Proof.
    intros RLX SCO SUB Hz' Ht Hmax Φ. iStartProof (iProp _).
    iIntros (V1) "(Hb & Hsh & %LeV0 & Hrel & Hseen & SC)". iIntros (V2 LeV12) "Post".
    iDestruct "Hb" as (cs) "(Hcs & %F & Ha & #Hmk & Hf)".
    destruct F as (Hpl & WH & CL & HVb & LeVbs).
    iDestruct "Hsh" as (Vq) "(%LeVq & %Hiq & Hs)".
    iAssert ⌜seen_local l t V1 ∨ (sco ∧ Some t ⊑ 𝓢0 !!w l)⌝%I with "[Hseen]" as %Hseen.
    { iDestruct "Hseen" as "[%HS|%HS]"; iPureIntro; [by left|by right]. }
    rewrite wp_eq /wp_def /=.
    iIntros (𝓥 Le𝓥) "oL #sV".
    iAssert (⌜if decide (AcqRel ⊑ o) then True else Vrel ⊑ 𝓥.(rel)⌝ ∗
             own tid (● to_latT 𝓥 : authR (latUR tview_Lat)))%I
      with "[Hrel oL]" as "[%HVrel oL]".
    { destruct (decide (AcqRel ⊑ o)); [by iFrame|].
      iDestruct (rel_at_unfold with "Hrel oL") as "[%HR $]". done. }
    have LeV1 : V1 ⊑ 𝓥.(cur) by rewrite LeV12.
    have LeVi : γ.(cell_init) ⊑ 𝓥.(cur) by rewrite Hiq LeVq LeV1.
    have READY : wcells_ready 𝓥 l cs.
    { intros i c Hc. destruct (wh_local WH i c Hc) as [AL NA].
      split; [by eapply alloc_local_mono|by eapply na_local_mono]. }
    iApply program_logic.weakestpre.wp_fupd.
    iApply (iwp_wide_store sco 𝓢0 8 l o (LitInt z') (mem_int z' 8) cs E 𝓥
              with "[$sV $Hcs $SC]"); [lia|done|done|done|apply WH|done|done|].
    iIntros "!>" (𝓥' ts ms) "(#sV' & Hcs & SC' & %F)".
    destruct F as (Le𝓥' & Lts & Lms & r & F).
    destruct (wh_cell _ _ _ _ _ 0 WH ltac:(lia)) as (c0 & d0 & Hc0 & Hd0).
    rewrite (wh_shift0 WH) in Hd0. injection Hd0 as <-.
    destruct (F 0%nat c0 Hc0) as (tm0 & s' & m0 & b0 & 𝓥0 & 𝓥0' & Hl0 & Es' & Hts0 & Hms0 &
      _ & _ & _ & _ & LE0 & LE0' & _ & WH0 & SC0).
    rewrite shift_lblock_0 in WH0 SC0.
    destruct (wh_last _ _ _ _ _ _ _ _ _ _ WH Ht Hmax Hc0 (wh_shift0 WH))
      as (tm0' & Etm0 & Hl0').
    have ? := last_stamp_unique _ _ _ Hl0 Hl0'. subst tm0'.
    set cs' := imap (λ i c, wc_write c (ts !!! i) (ms !!! i)) cs.
    set Vw := γ.(cell_init) ⊔ msg_join ms.
    have P1 : ∀ i c d ti, cs !! i = Some c → γ.(cell_shift) !! i = Some d →
      ts !! i = Some ti → Z.pos ti = (Z.pos s' + d)%Z ∧ c.(wc_hist) !! ti = None.
    { intros i c d ti Hc Hd Hti.
      destruct (F i c Hc) as (tm & ti' & mi & bi & 𝓥i & 𝓥i' & Hl & Eti & Hti' & _ & _ &
        Hnone & _).
      rewrite Hti in Hti'. injection Hti' as <-.
      destruct (wh_last _ _ _ _ _ _ _ _ _ _ WH Ht Hmax Hc Hd) as (tm' & Etm' & Hl').
      have ? := last_stamp_unique _ _ _ Hl Hl'. subst tm'. split; [lia|done]. }
    have P2 : ∀ i c c', cs !! i = Some c → cs' !! i = Some c' →
      ∃ ti mi, ts !! i = Some ti ∧ ms !! i = Some mi ∧ mi.(mval) = VVal #(byte_of z' i) ∧
        c'.(wc_hist) = <[ti := mi]> c.(wc_hist) ∧ c'.(wc_nr) = c.(wc_nr).
    { intros i c c' Hc. rewrite /cs' list_lookup_imap Hc. intros [= <-].
      destruct (F i c Hc) as (tm & ti & mi & bi & 𝓥i & 𝓥i' & _ & _ & Hti & Hmi & Hbi &
        _ & Hv & _).
      have Hi : (i < 8)%nat by rewrite -(wh_len WH); eapply lookup_lt_Some.
      rewrite mem_int_lookup in Hbi; [|done]. injection Hbi as <-.
      exists ti, mi. rewrite (list_lookup_total_correct _ _ _ Hti)
        (list_lookup_total_correct _ _ _ Hmi). done. }
    destruct (wh_insert _ _ _ _ cs cs' s' z' ms ts WH Hz' Lms
                ltac:(by rewrite /cs' length_imap) P1 P2) as [Hnone WH'].
    have Hmsg : msg_join ms ⊑ 𝓥'.(cur).
    { apply msg_join_lub. intros i m Hm.
      have Hi : (i < 8)%nat by rewrite -Lms; eapply lookup_lt_Some.
      destruct (wh_cell _ _ _ _ _ i WH Hi) as (c & d & Hc & _).
      destruct (F i c Hc) as (tm & ti & mi & bi & 𝓥i & 𝓥i' & _ & _ & _ & Hmi & _ & _ & _ & _ &
        _ & LEi' & _ & WHi & _).
      rewrite Hm in Hmi. injection Hmi as <-.
      have Hb0 : (∅ : view) ⊑ 𝓥i.(cur) by apply lat_bottom_sqsubseteq.
      have LE := write_helper_cur_tview_include WHi Hb0.
      etrans; [|exact (tview_sqsubseteq_cur _ _ LEi')].
      destruct (m.(mrel)); simpl; [exact LE|apply lat_bottom_sqsubseteq]. }
    have LeVw : Vw ⊑ 𝓥'.(cur).
    { apply lat_join_lub; [|done]. etrans; [exact LeVi|]. by apply tview_sqsubseteq_cur. }
    have Hlt : (t < s')%positive.
    { have HS : Some t ⊏ Some s'.
      { destruct Hseen as [HS|[Hsco HS]].
        - eapply strict_trans_r; [|exact (write_helper_fresh WH0)].
          etrans; [exact (seen_local_mono _ _ _ _ LeV1 HS)|].
          apply view_sqsubseteq. by apply tview_sqsubseteq_cur.
        - eapply strict_trans_r; [exact HS|]. by apply SC0. }
      destruct HS as [_ Hn]. by apply Pos.lt_nle in Hn. }
    have Ho : if decide (AcqRel ⊑ o) then 𝓥'.(cur) = Vw else Vrel ⊑ Vw.
    { destruct (decide (AcqRel ⊑ o)) as [Hacq|Hacq].
      - apply (anti_symm (⊑)); [|done].
        destruct (wh_cell _ _ _ _ _ 7 WH ltac:(lia)) as (c7 & d7 & Hc7 & _).
        destruct (F 7%nat c7 Hc7) as (tm & ti & mi & bi & 𝓥i & 𝓥i' & _ & _ & _ & Hmi & _ &
          _ & _ & _ & _ & _ & Last & WHi & _).
        rewrite -(Last eq_refl).
        have := write_helper_release_seqcst_mrel_cur _ _ _ _ _ _ _ Hacq WHi. intros LE.
        etrans; [|apply lat_join_sqsubseteq_r]. etrans; [|by eapply msg_join_le].
        destruct (mi.(mrel)); [done|done].
      - have ? : o = Relaxed by destruct o. subst o.
        have := write_helper_relaxed_mrel _ _ _ _ _ _ WH0. intros LE.
        etrans; [exact HVrel|]. etrans; [by apply tview_sqsubseteq_rel|].
        etrans; [|apply lat_join_sqsubseteq_r]. etrans; [|by eapply msg_join_le].
        destruct (m0.(mrel)); [|done]. simpl in LE. etrans; [|exact LE]. solve_lat. }
    have CL' : cells_local l cs' (Vb ⊔ 𝓥'.(cur)).
    { intros i c'. rewrite /cs' list_lookup_imap.
      destruct (cs !! i) as [c|] eqn:Hc; [|done]. intros [= <-].
      destruct (CL i c Hc) as (AR & AW & SL).
      destruct (F i c Hc) as (tm & ti & mi & bi & 𝓥i & 𝓥i' & _ & _ & Hti & Hmi & _ & _ & _ &
        _ & _ & LEi' & _ & WHi & _).
      rewrite (list_lookup_total_correct _ _ _ Hti) (list_lookup_total_correct _ _ _ Hmi).
      have LEc : 𝓥i'.(cur) ⊑ 𝓥'.(cur) by apply tview_sqsubseteq_cur.
      split; [|split].
      - eapply atr_local_mono; [done| |exact AR]. solve_lat.
      - have AW' := write_helper_atw_local _ _ _ _ _ _ _ _ _ WHi AW RLX.
        eapply atw_local_mono; [done| |exact AW']. solve_lat.
      - intros t'' Ht''. simpl in Ht''. rewrite lookup_insert_is_Some' in Ht''.
        destruct Ht'' as [<-|Ht''].
        + eapply seen_local_mono; [|exact (write_helper_seen_local WHi)]. solve_lat.
        + eapply seen_local_mono; [|by apply SL]. solve_lat. }
    iMod (seen_step _ _ _ _ 𝓥'.(cur) with "Ha Hs") as "[Ha Hs]".
    iMod (own_lat_auth_update with "oL") as "[$ oTV]"; [done|].
    have LEV2 : V2 ⊑ 𝓥'.(cur) by rewrite Le𝓥; apply tview_sqsubseteq_cur.
    iDestruct (objective_at (marks l) _ 𝓥'.(cur) with "Hmk") as "Hmk'".
    iDestruct (objective_at (fills _ _ _) _ 𝓥'.(cur) with "Hf") as "Hf".
    iModIntro. iApply ("Post" $! s' Vw 𝓥'.(cur)).
    iSplitL "Hcs Ha Hf"; [|iSplit; [done|iSplitL "Hs"; [|iSplit; [|iSplit]]]].
    - iExists cs'. rewrite /cs' big_sepL_imap_iff. iFrame "Hcs Ha Hmk' Hf".
      iPureIntro. split_and!; [done|done|done| |solve_lat].
      intros s x. rewrite lookup_insert_Some. intros [[<- <-]|[_ Hx]].
      + simpl. etrans; [exact LeVw|solve_lat].
      + etrans; [by apply (HVb s x)|solve_lat].
    - rewrite view_at_unfold_2. iExists (Vq ⊔ 𝓥'.(cur)). iFrame "Hs".
      iSplit; [iPureIntro; solve_lat|]. iPureIntro. solve_lat.
    - rewrite view_at_unfold_2. iPureIntro.
      eapply seen_local_mono; [|exact (write_helper_seen_local WH0)].
      by apply tview_sqsubseteq_cur.
    - iPureIntro. split_and!; [solve_lat|done|done|done|].
      destruct (decide (AcqRel ⊑ o)); [done|done].
    - destruct sco; [|done]. iDestruct "SC'" as (𝓢') "[HS %HS]".
      iExists 𝓢'. iFrame "HS". iPureIntro. rewrite -(shift_lblock_0 l). by apply HS.
  Qed.

  (** The bytes of a number are the bytes of its low [64] bits. *)
  Lemma byte_of_mod z (i : nat) : (i < 8)%nat → byte_of (z `mod` 2 ^ 64) i = byte_of z i.
  Proof.
    intros Hi. rewrite /byte_of.
    have E : (2 ^ 64 = 256 ^ i * 256 ^ (8 - i))%Z.
    { rewrite -Z.pow_add_r; [|lia|lia]. by rewrite (_ : (i + (8 - i))%Z = 8%Z); [|lia]. }
    have Hb : (0 < 256 ^ i)%Z by apply Z.pow_pos_nonneg; lia.
    have Hc : (0 < 256 ^ (8 - i))%Z by apply Z.pow_pos_nonneg; lia.
    rewrite E Z.rem_mul_r; [|lia|lia].
    rewrite (Z.mul_comm (256 ^ i)) Z.div_add; [|lia].
    rewrite (Z.div_small (z `mod` 256 ^ i)); [|by apply Z.mod_pos_bound].
    rewrite Z.add_0_l. apply Z.mod_mod_divide.
    rewrite (_ : (8 - i = 1 + (7 - i))%Z); [|lia]. rewrite Z.pow_add_r; [|lia|lia].
    apply Z.divide_factor_l.
  Qed.

  (** What an access that reads at [r] stamps from the last write, and
      writes right after what it reads, does: it read a write [s] of the
      atomic cell and wrote the bytes of [zn] as the write [s + 1]. *)
  Lemma wh_update l ds Vi H cs Vb t x r (zn : Z) (bs' : list lit) (ts : list time)
      (ms : list baseMessage) (trs : list time_id) (𝓥 𝓥' : threadView) or ow :
    wide_hist l ds Vi H cs → cells_local l cs Vb → H !! t = Some x →
    (∀ t' x', H !! t' = Some x' → (t' ≤ t)%positive) →
    Relaxed ⊑ or → Relaxed ⊑ ow → (0 ≤ zn < 2 ^ 64)%Z → length ms = 8%nat →
    length bs' = 8%nat → Vi ⊑ 𝓥.(cur) → 𝓥 ⊑ 𝓥' →
    (∀ i c, cs !! i = Some c → ∃ tm t' (m' m : baseMessage) b' 𝓥i 𝓥x 𝓥i',
      last_stamp c.(wc_hist) tm ∧ Z.pos t' = (Z.pos tm + r)%Z ∧ bs' !! i = Some b' ∧
      c.(wc_hist) !! t' = Some m' ∧ m'.(mval) = VVal (LitV b') ∧
      ts !! i = Some (t' + 1)%positive ∧ ms !! i = Some m ∧
      c.(wc_hist) !! (t' + 1)%positive = None ∧ m.(mval) = VVal #(byte_of zn i) ∧
      𝓥 ⊑ 𝓥i ∧ 𝓥i' ⊑ 𝓥' ∧ (S i = 8%nat → 𝓥i' = 𝓥') ∧
      read_helper 𝓥i or (l >> i) t' (trs !!! i) (default ∅ m'.(mrel)) 𝓥x ∧
      write_helper 𝓥x ow (l >> i) (t' + 1)%positive (default ∅ m'.(mrel)) m.(mrel) 𝓥i') →
    ∃ s zs Vr, H !! s = Some (zs, Vr) ∧ Z.pos s = (Z.pos t + r)%Z ∧
      (0 ≤ zs < 2 ^ 64)%Z ∧ (∀ i b, bs' !! i = Some b → b = LitInt (byte_of zs i)) ∧
      H !! (s + 1)%positive = None ∧
      wide_hist l ds Vi (<[(s + 1)%positive := (zn, Vi ⊔ msg_join ms)]> H)
        (imap (λ i c, wc_update c (trs !!! i) (ts !!! i) (ms !!! i)) cs) ∧
      cells_local l (imap (λ i c, wc_update c (trs !!! i) (ts !!! i) (ms !!! i)) cs)
        (Vb ⊔ 𝓥'.(cur)) ∧
      seen_local l (s + 1)%positive 𝓥'.(cur) ∧ Vr ⊑ Vi ⊔ msg_join ms ∧
      (AcqRel ⊑ ow → 𝓥'.(cur) ⊑ Vi ⊔ msg_join ms) ∧
      (ow = Relaxed → 𝓥.(rel) ⊑ Vi ⊔ msg_join ms) ∧
      Vi ⊔ msg_join ms ⊑ Vr ⊔ 𝓥'.(cur) ∧
      (Vi ⊔ msg_join ms ⊑ if decide (AcqRel ⊑ or) then 𝓥'.(cur) else 𝓥'.(acq)).
  Proof.
    intros WH CL Ht Hmax RLXR RLXW Hzn Lms Lbs LeVi Le𝓥' F.
    destruct (wh_cell _ _ _ _ _ 0 WH ltac:(lia)) as (c0 & d0 & Hc0 & Hd0).
    rewrite (wh_shift0 WH) in Hd0. injection Hd0 as <-.
    destruct (F 0%nat c0 Hc0) as (tm0 & s & m0' & m0 & b0 & 𝓥0 & 𝓥0x & 𝓥0' & Hl0 & Es0 &
      _ & Hm0' & _ & Hts0 & Hms0 & _ & _ & LE0 & LE0' & _ & RH0 & WH0).
    rewrite shift_lblock_0 in RH0 WH0.
    destruct (wh_read _ _ _ _ _ _ _ r c0 tm0 s WH Ht Hmax Hc0 Hl0 Es0 (mk_is_Some _ _ Hm0'))
      as (zs & Vr & msr & Hs & Es & Hzs & Hmsr & EVr & Hmsg).
    set cs' := imap (λ i c, wc_update c (trs !!! i) (ts !!! i) (ms !!! i)) cs.
    set Vw := Vi ⊔ msg_join ms.
    (* The cell [i] of each index below eight. *)
    have Hcell : ∀ i, (i < 8)%nat → ∃ c, cs !! i = Some c.
    { intros i Hi. destruct (wh_cell _ _ _ _ _ i WH Hi) as (c & _ & Hc & _). by exists c. }
    have Hb' : ∀ i b, bs' !! i = Some b → b = LitInt (byte_of zs i).
    { intros i b Hb. destruct (Hcell i) as [c Hc]; [rewrite -Lbs; by eapply lookup_lt_Some|].
      destruct (F i c Hc) as (tm & t' & m' & m & b'' & 𝓥i & 𝓥x & 𝓥i' & Hl & Et' & Hb'' &
        Hm' & Hv' & _).
      rewrite Hb in Hb''. injection Hb'' as <-.
      destruct (Hmsg i c tm t' m' Hc Hl Et' Hm') as [_ Hv]. rewrite Hv' in Hv.
      by injection Hv as ->. }
    have P1 : ∀ i c d ti, cs !! i = Some c → ds !! i = Some d → ts !! i = Some ti →
      Z.pos ti = (Z.pos (s + 1) + d)%Z ∧ c.(wc_hist) !! ti = None.
    { intros i c d ti Hc Hd Hti.
      destruct (F i c Hc) as (tm & t' & m' & m & b' & 𝓥i & 𝓥x & 𝓥i' & Hl & Et' & _ & _ & _ &
        Hti' & _ & Hnone & _).
      rewrite Hti in Hti'. injection Hti' as ->.
      destruct (wh_last _ _ _ _ _ _ _ _ _ _ WH Ht Hmax Hc Hd) as (tm' & Etm' & Hl').
      have ? := last_stamp_unique _ _ _ Hl Hl'. subst tm'. split; [lia|done]. }
    have P2 : ∀ i c c', cs !! i = Some c → cs' !! i = Some c' →
      ∃ ti mi, ts !! i = Some ti ∧ ms !! i = Some mi ∧ mi.(mval) = VVal #(byte_of zn i) ∧
        c'.(wc_hist) = <[ti := mi]> c.(wc_hist) ∧ c'.(wc_nr) = c.(wc_nr).
    { intros i c c' Hc. rewrite /cs' list_lookup_imap Hc. intros [= <-].
      destruct (F i c Hc) as (tm & t' & m' & m & b' & 𝓥i & 𝓥x & 𝓥i' & _ & _ & _ & _ & _ &
        Hti & Hmi & _ & Hv & _).
      exists (t' + 1)%positive, m. rewrite (list_lookup_total_correct _ _ _ Hti)
        (list_lookup_total_correct _ _ _ Hmi). done. }
    destruct (wh_insert _ _ _ _ cs cs' (s + 1)%positive zn ms ts WH Hzn Lms
                ltac:(by rewrite /cs' length_imap) P1 P2) as [Hnone WH'].
    have CL' : cells_local l cs' (Vb ⊔ 𝓥'.(cur)).
    { intros i c'. rewrite /cs' list_lookup_imap.
      destruct (cs !! i) as [c|] eqn:Hc; [|done]. intros [= <-].
      destruct (CL i c Hc) as (AR & AW & SL).
      destruct (F i c Hc) as (tm & t' & m' & m & b' & 𝓥i & 𝓥x & 𝓥i' & _ & _ & _ & _ & _ &
        Hti & Hmi & _ & _ & _ & LEi' & _ & RH & WHi).
      rewrite (list_lookup_total_correct _ _ _ Hti) (list_lookup_total_correct _ _ _ Hmi).
      have LEx := write_helper_tview_sqsubseteq _ _ _ _ _ _ _ WHi.
      have LEc : 𝓥i'.(cur) ⊑ 𝓥'.(cur) by apply tview_sqsubseteq_cur.
      have LExc : 𝓥x.(cur) ⊑ 𝓥'.(cur) by apply tview_sqsubseteq_cur; etrans.
      split; [|split].
      - have AR' := read_helper_atr_local _ _ _ _ _ _ _ _ _ RH AR.
        rewrite /= decide_True in AR'; [|done].
        eapply atr_local_mono; [done| |exact AR']. solve_lat.
      - have AW' := write_helper_atw_local _ _ _ _ _ _ _ _ _ WHi AW RLXW.
        eapply atw_local_mono; [done| |exact AW']. solve_lat.
      - intros t'' Ht''. simpl in Ht''. rewrite lookup_insert_is_Some' in Ht''.
        destruct Ht'' as [<-|Ht''].
        + eapply seen_local_mono; [|exact (write_helper_seen_local WHi)]. solve_lat.
        + eapply seen_local_mono; [|by apply SL]. solve_lat. }
    exists s, zs, Vr. do 7 (split; [first [done|lia]|]).
    split; [|split; [|split; [|split; [|split]]]].
    - (* The write [s + 1] is in the first cell, which the thread has seen. *)
      eapply seen_local_mono; [|exact (write_helper_seen_local WH0)].
      by apply tview_sqsubseteq_cur.
    - (* Each write is above the write it read. *)
      rewrite EVr. apply lat_join_lub; [solve_lat|]. apply msg_join_lub.
      intros i m'' Hm''. destruct (Hcell i) as [c Hc]; [rewrite -Hmsr; by eapply lookup_lt_Some|].
      destruct (F i c Hc) as (tm & t' & m' & m & b' & 𝓥i & 𝓥x & 𝓥i' & Hl & Et' & _ & Hm' & _ &
        _ & Hmi & _ & _ & _ & _ & _ & _ & WHi).
      destruct (Hmsg i c tm t' m' Hc Hl Et' Hm') as [Hmm _].
      rewrite Hm'' in Hmm. injection Hmm as <-.
      etrans; [exact (write_helper_read_write_relaxed WHi RLXW)|].
      etrans; [by eapply msg_join_le|]. solve_lat.
    - (* A write that releases holds what the thread has seen after it. *)
      intros Hacq. destruct (Hcell 7%nat) as [c Hc]; [lia|].
      destruct (F 7%nat c Hc) as (tm & t' & m' & m & b' & 𝓥i & 𝓥x & 𝓥i' & _ & _ & _ & _ & _ &
        _ & Hmi & _ & _ & _ & _ & Last & _ & WHi).
      rewrite -(Last eq_refl).
      have LE := write_helper_release_seqcst_mrel_cur _ _ _ _ _ _ _ Hacq WHi.
      etrans; [|apply lat_join_sqsubseteq_r]. etrans; [|by eapply msg_join_le].
      destruct (m.(mrel)); [exact LE|done].
    - (* A relaxed write holds what the thread released. *)
      intros ->. have LE := write_helper_relaxed_mrel _ _ _ _ _ _ WH0.
      have LE1 : 𝓥.(rel) ⊑ 𝓥0x.(rel).
      { apply tview_sqsubseteq_rel. etrans; [exact LE0|].
        exact (read_helper_tview_sqsubseteq _ _ _ _ _ _ _ RH0). }
      etrans; [exact LE1|]. etrans; [|apply lat_join_sqsubseteq_r].
      etrans; [|by eapply msg_join_le].
      destruct (m0.(mrel)); [|done]. simpl in LE. etrans; [|exact LE]. solve_lat.
    - (* What a write holds is what the write it read held, and what the
         thread has seen after it. *)
      have LeVi' : Vi ⊑ 𝓥'.(cur) by etrans; [exact LeVi|by apply tview_sqsubseteq_cur].
      apply lat_join_lub; [solve_lat|]. apply msg_join_lub. intros i m Hm.
      destruct (Hcell i) as [c Hc]; [rewrite -Lms; by eapply lookup_lt_Some|].
      destruct (F i c Hc) as (tm & t' & m' & m'' & b' & 𝓥i & 𝓥x & 𝓥i' & Hl & Et' & _ & Hm' &
        _ & _ & Hmi & _ & _ & _ & LEi' & _ & _ & WHi).
      rewrite Hm in Hmi. injection Hmi as <-.
      destruct (Hmsg i c tm t' m' Hc Hl Et' Hm') as [Hmm _].
      have INV := write_helper_read_write_relaxed_inv _ _ _ _ _ _ _ WHi RLXW.
      etrans; [exact INV|]. apply lat_join_lub.
      + rewrite EVr. etrans; [by eapply msg_join_le|]. solve_lat.
      + etrans; [by apply tview_sqsubseteq_cur|]. solve_lat.
    - (* What a read at the order [or] gives the thread. *)
      have LeVi' : Vi ⊑ 𝓥'.(cur) by etrans; [exact LeVi|by apply tview_sqsubseteq_cur].
      apply lat_join_lub.
      { destruct (decide _); [done|]. etrans; [exact LeVi'|apply cur_acq]. }
      apply msg_join_lub. intros i m Hm.
      destruct (Hcell i) as [c Hc]; [rewrite -Lms; by eapply lookup_lt_Some|].
      destruct (F i c Hc) as (tm & t' & m' & m'' & b' & 𝓥i & 𝓥x & 𝓥i' & _ & _ & _ & _ & _ &
        _ & Hmi & _ & _ & _ & LEi' & _ & RH & WHi).
      rewrite Hm in Hmi. injection Hmi as <-.
      have LEx := write_helper_tview_sqsubseteq _ _ _ _ _ _ _ WHi.
      have INV := write_helper_read_write_relaxed_inv _ _ _ _ _ _ _ WHi RLXW.
      have RV := read_helper_view_at _ _ _ _ _ (mrel m') (mrel m') _ RH ltac:(done) RLXR.
      etrans; [exact INV|]. apply lat_join_lub.
      + etrans; [exact RV|]. destruct (decide _).
        * apply tview_sqsubseteq_cur. by etrans.
        * apply tview_sqsubseteq_acq. by etrans.
      + destruct (decide _).
        * by apply tview_sqsubseteq_cur.
        * etrans; [apply cur_acq|]. by apply tview_sqsubseteq_acq.
  Qed.

  (** A compare-and-exchange of the eight cells, at any three orders. It
      reads a write [s] of the atomic cell. Where its value is the one
      expected, it writes the bytes of [d] right after it, as the write
      [s + 1]; else it writes nothing. *)
  Lemma wide_cas (sco : bool) 𝓢0 l γ H Vb Vs t z V q orf or ow (e d : Z) tid V0 Vrel E :
    Relaxed ⊑ orf → Relaxed ⊑ or → Relaxed ⊑ ow →
    (sco → orf = SeqCst ∧ or = SeqCst ∧ ow = SeqCst) → ↑histN ⊆ E →
    (0 ≤ d < 2 ^ 64)%Z →
    H !! t = Some (z, V) → (∀ t' x, H !! t' = Some x → (t' ≤ t)%positive) →
    {{{ wbody l γ H Vb Vs ∗ aseen l γ q ∗ ⊒V0 ∗
        (if decide (AcqRel ⊑ ow) then True else △{tid} (⊒Vrel)) ∗
        ⎡if sco then sc_view 𝓢0 else True⎤ }}}
      CasN 8 #l #e #d orf or ow @ tid; E
    {{{ s (zs : Z) Vr V'', RET #zs;
        ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V'' ∧ H !! s = Some (zs, Vr)⌝ ∗
        if decide (zs = e) then
          ∃ Vw, wbody l γ (<[(s + 1)%positive := (d, Vw)]> H) (Vb ⊔ V'') (Vs ⊔ V'') ∗
            @{V''} seen_time l (s + 1)%positive ∗
            ⌜H !! (s + 1)%positive = None ∧ Vr ⊑ Vw ∧
             (if decide (AcqRel ⊑ ow) then V'' ⊑ Vw else Vrel ⊑ Vw) ∧
             (sco → 𝓢0 !!w l ⊏ Some (s + 1)%positive)⌝ ∗
            (if decide (AcqRel ⊑ or) then ⌜Vw ⊑ V''⌝ else ▽{tid} (⊒Vw)) ∗
            ⎡if sco then ∃ 𝓢', sc_view 𝓢' ∗ ⌜Some (s + 1)%positive ⊑ 𝓢' !!w l⌝
             else True⎤
        else
          wbody l γ H (Vb ⊔ V'') (Vs ⊔ V'') ∗ ⌜sco → 𝓢0 !!w l ⊑ Some s⌝ ∗
          (if decide (AcqRel ⊑ orf) then ⌜Vr ⊑ V''⌝ else ▽{tid} (⊒Vr)) }}}.
  Proof.
    intros RLXF RLXR RLXW SCO SUB Hd Ht Hmax Φ. iStartProof (iProp _).
    iIntros (V1) "(Hb & Hsh & %LeV0 & Hrel & SC)". iIntros (V2 LeV12) "Post".
    iDestruct "Hb" as (cs) "(Hcs & %F & Ha & #Hmk & Hf)".
    destruct F as (Hpl & WH & CL & HVb & LeVbs).
    iDestruct "Hsh" as (Vq) "(%LeVq & %Hiq & Hs)".
    rewrite wp_eq /wp_def /=.
    iIntros (𝓥 Le𝓥) "oL #sV".
    iAssert (⌜if decide (AcqRel ⊑ ow) then True else Vrel ⊑ 𝓥.(rel)⌝ ∗
             own tid (● to_latT 𝓥 : authR (latUR tview_Lat)))%I
      with "[Hrel oL]" as "[%HVrel oL]".
    { destruct (decide (AcqRel ⊑ ow)); [by iFrame|].
      iDestruct (rel_at_unfold with "Hrel oL") as "[%HR $]". done. }
    have LeV1 : V1 ⊑ 𝓥.(cur) by rewrite LeV12.
    have LeVi : γ.(cell_init) ⊑ 𝓥.(cur) by rewrite Hiq LeVq LeV1.
    have READY : wcells_ready 𝓥 l cs.
    { intros i c Hc. destruct (wh_local WH i c Hc) as [AL NA].
      split; [by eapply alloc_local_mono|by eapply na_local_mono]. }
    destruct (wh_msg WH _ _ _ Ht) as [Hz _].
    destruct (wh_cell _ _ _ _ _ 0 WH ltac:(lia)) as (c0 & d0 & Hc0 & Hd0).
    rewrite (wh_shift0 WH) in Hd0. injection Hd0 as <-.
    destruct (wh_last _ _ _ _ _ _ _ _ _ _ WH Ht Hmax Hc0 (wh_shift0 WH))
      as (tm0' & Etm0 & Hl0').
    iApply program_logic.weakestpre.wp_fupd.
    iApply (iwp_wide_cas sco 𝓢0 8 l orf or ow e (LitInt d) (mem_int d 8) cs (mem_int z 8) z
              E 𝓥 with "[$sV $Hcs $SC]");
      [lia|done|done|done|done|done|apply WH|apply mem_int_length|
       by apply bytes_number_mem_int|done|done|by eapply wh_bytes|].
    iIntros "!>" (𝓥' w b trs ts ms) "(#sV' & Hcs & SC' & %F)".
    destruct F as (Le𝓥' & Lts & Lms & r & bs' & Hw & Hlen & Hb & F).
    have LEV2 : V2 ⊑ 𝓥'.(cur) by rewrite Le𝓥; apply tview_sqsubseteq_cur.
    iDestruct (objective_at (marks l) _ 𝓥'.(cur) with "Hmk") as "Hmk'".
    iDestruct (objective_at (fills _ _ _) _ 𝓥'.(cur) with "Hf") as "Hf".
    iMod (seen_step _ _ _ _ 𝓥'.(cur) with "Ha Hs") as "[Ha Hs]".
    iMod (own_lat_auth_update with "oL") as "[$ oTV]"; [done|].
    iAssert ((@{𝓥'.(cur)} aseen l γ q) 𝓥'.(cur))%I with "[Hs]" as "Hs".
    { rewrite view_at_unfold_2. iExists (Vq ⊔ 𝓥'.(cur)). iFrame "Hs".
      iSplit; [iPureIntro; solve_lat|]. iPureIntro. solve_lat. }
    destruct b.
    - (* It succeeded: it wrote right after the write it read. *)
      have FU : ∀ i c, cs !! i = Some c → ∃ tm t' (m' m : baseMessage) b' 𝓥i 𝓥x 𝓥i',
        last_stamp c.(wc_hist) tm ∧ Z.pos t' = (Z.pos tm + r)%Z ∧ bs' !! i = Some b' ∧
        c.(wc_hist) !! t' = Some m' ∧ m'.(mval) = VVal (LitV b') ∧
        ts !! i = Some (t' + 1)%positive ∧ ms !! i = Some m ∧
        c.(wc_hist) !! (t' + 1)%positive = None ∧ m.(mval) = VVal #(byte_of d i) ∧
        𝓥 ⊑ 𝓥i ∧ 𝓥i' ⊑ 𝓥' ∧ (S i = 8%nat → 𝓥i' = 𝓥') ∧
        read_helper 𝓥i or (l >> i) t' (trs !!! i) (default ∅ m'.(mrel)) 𝓥x ∧
        write_helper 𝓥x ow (l >> i) (t' + 1)%positive (default ∅ m'.(mrel)) m.(mrel) 𝓥i'.
      { intros i c Hc.
        destruct (F i c Hc) as (tm & t' & m' & b' & 𝓥i & 𝓥x & 𝓥i' & Hl & Et' & Hb' & Hm' &
          Hv' & LEi & LEi' & m & d' & Hts & Hms & Hds & Last & Hnone & Hv & _ & RH & WHi & _).
        have Hi : (i < 8)%nat by rewrite -(wh_len WH); eapply lookup_lt_Some.
        rewrite mem_int_lookup in Hds; [|done]. injection Hds as <-.
        exists tm, t', m', m, b', 𝓥i, 𝓥x, 𝓥i'. done. }
      destruct (wh_update _ _ _ _ _ _ _ _ r d bs' ts ms trs 𝓥 𝓥' or ow WH CL Ht Hmax
                  RLXR RLXW Hd (Lms I) Hlen LeVi Le𝓥' FU)
        as (s & zs & Vr & Hs & Es & Hzs & Hb' & Hnone & WH' & CL' & HS1 & LeVrw & Hrel1 &
            Hrel2 & HVw & Hacq).
      destruct (bytes_word_int bs' zs w Hzs Hlen Hb' Hw) as [_ ->].
      injection Hb as ->.
      have Hs0 : ts !! 0%nat = Some (s + 1)%positive ∧
        (sco → 𝓢0 !!w l ⊏ Some (s + 1)%positive).
      { destruct (F 0%nat c0 Hc0) as (tm & t' & m' & b' & 𝓥i & 𝓥x & 𝓥i' & Hl & Et' & _ & _ &
          _ & _ & _ & m & d' & Hts & _ & _ & _ & _ & _ & _ & _ & _ & SCi).
        have ? := last_stamp_unique _ _ _ Hl Hl0'. subst tm.
        have ? : t' = s by lia. subst t'. split; [done|].
        intros Hsco. rewrite -(shift_lblock_0 l). by apply SCi. }
      set Vw := γ.(cell_init) ⊔ msg_join ms.
      iModIntro. iApply ("Post" $! s e Vr 𝓥'.(cur)).
      rewrite decide_True; [|done].
      iSplit; [done|]. iFrame "Hs".
      iSplit; [iPureIntro; split; [solve_lat|done]|].
      iExists Vw. iSplitL "Hcs Ha Hf".
      { iExists (imap (λ i c, wc_update c (trs !!! i) (ts !!! i) (ms !!! i)) cs).
      rewrite big_sepL_imap_iff. iFrame "Hcs Ha Hmk' Hf".
        iPureIntro. split_and!; [done|done|done| |solve_lat].
        intros s' x. rewrite lookup_insert_Some. intros [[<- <-]|[_ Hx]].
        + simpl. etrans; [exact HVw|]. have := HVb s _ Hs. simpl. intros. solve_lat.
        + etrans; [by apply (HVb s' x)|solve_lat]. }
      iSplit; [rewrite view_at_unfold_2; by iPureIntro|].
      iSplit.
      { iPureIntro. split_and!; [done|done| |by destruct Hs0].
        destruct (decide (AcqRel ⊑ ow)) as [Ho|Ho]; [by apply Hrel1|].
        have ? : ow = Relaxed by destruct ow. etrans; [exact HVrel|]. by apply Hrel2. }
      iSplitL "oTV".
      { destruct (decide (AcqRel ⊑ or)); [done|].
        rewrite acq_mod_eq /acq_mod_def /=. iExists _. iFrame "oTV". iPureIntro. done. }
      destruct sco; [|done]. iDestruct "SC'" as (𝓢') "[HS %HS]".
      iExists 𝓢'. iFrame "HS". iPureIntro. rewrite -(shift_lblock_0 l).
      apply (HS 0%nat). by destruct Hs0.
    - (* It failed: it read a write of another value. *)
      destruct (F 0%nat c0 Hc0) as (tm0 & t0 & m0 & b0 & _ & _ & _ & Hl0 & Et0 & _ & Hm0 &
        _ & _ & _ & _ & _ & _ & SC0).
      have ? := last_stamp_unique _ _ _ Hl0 Hl0'. subst tm0.
      destruct (wh_read _ _ _ _ _ _ _ r c0 tm0' t0 WH Ht Hmax Hc0 Hl0 Et0
                  (mk_is_Some _ _ Hm0))
        as (zs & Vr & msr & Hs & Es & Hzs & Hmsr & EVr & Hmsg).
      have Hb' : ∀ i b, bs' !! i = Some b → b = LitInt (byte_of zs i).
      { intros i b' Hb'. have Hi : (i < 8)%nat by rewrite -Hlen; eapply lookup_lt_Some.
        destruct (wh_cell _ _ _ _ _ i WH Hi) as (c & dd & Hc & _).
        destruct (F i c Hc) as (tm & t' & m & b'' & 𝓥i & 𝓥x & 𝓥i' & Hl & Et' & Hb'' & Hm &
          Hv & _).
        rewrite Hb' in Hb''. injection Hb'' as <-.
        destruct (Hmsg i c tm t' m Hc Hl Et' Hm) as [_ Hv']. rewrite Hv in Hv'.
        by injection Hv' as ->. }
      destruct (bytes_word_int bs' zs w Hzs Hlen Hb' Hw) as [_ ->].
      have Hne : zs ≠ e by intros ->; inversion Hb.
      have LeVr : Vr ⊑ (if decide (AcqRel ⊑ orf) then 𝓥'.(cur) else 𝓥'.(acq)).
      { rewrite EVr. apply lat_join_lub.
        - have LeVi' : γ.(cell_init) ⊑ 𝓥'.(cur).
          { etrans; [exact LeVi|]. by apply tview_sqsubseteq_cur. }
          destruct (decide (AcqRel ⊑ orf)); [done|]. etrans; [exact LeVi'|apply cur_acq].
        - apply msg_join_lub. intros i m Hm.
          have Hi : (i < 8)%nat by rewrite -Hmsr; eapply lookup_lt_Some.
          destruct (wh_cell _ _ _ _ _ i WH Hi) as (c & dd & Hc & _).
          destruct (F i c Hc) as (tm & t' & m' & b & 𝓥i & 𝓥x & 𝓥i' & Hl & Et' & _ & Hm' &
            _ & _ & LEi' & _ & <- & RH & _).
          destruct (Hmsg i c tm t' m' Hc Hl Et' Hm') as [Hmm _].
          rewrite Hm in Hmm. injection Hmm as <-.
          etrans; [eapply read_helper_view_at; [exact RH|done|done]|].
          destruct (decide (AcqRel ⊑ orf)).
          + by apply tview_sqsubseteq_cur.
          + by apply tview_sqsubseteq_acq. }
      set cs' := imap (λ i c, wc_read c (trs !!! i)) cs.
      have WH' : wide_hist l γ.(cell_shift) γ.(cell_init) H cs'.
      { apply (wh_same _ _ _ _ cs); [done|by rewrite /cs' length_imap|].
        intros i c c' Hc. rewrite /cs' list_lookup_imap Hc /=. by intros [= <-]. }
      have CL' : cells_local l cs' (Vb ⊔ 𝓥'.(cur)).
      { intros i c'. rewrite /cs' list_lookup_imap.
        destruct (cs !! i) as [c|] eqn:Hc; [|done]. intros [= <-].
        destruct (CL i c Hc) as (AR & AW & SL).
        destruct (F i c Hc) as (tm & t' & m & b & 𝓥i & 𝓥x & 𝓥i' & _ & _ & _ & _ & _ & _ &
          LEi' & _ & <- & RH & _).
        have LEc : 𝓥x.(cur) ⊑ 𝓥'.(cur) by apply tview_sqsubseteq_cur.
        split; [|split].
        - have AR' := read_helper_atr_local _ _ _ _ _ _ _ _ _ RH AR.
          rewrite /= decide_True in AR'; [|done].
          eapply atr_local_mono; [done| |exact AR']. solve_lat.
        - eapply atw_local_mono; [done| |exact AW]. solve_lat.
        - intros t'' Ht''. eapply seen_local_mono; [|by apply SL]. solve_lat. }
      iModIntro. iApply ("Post" $! t0 zs Vr 𝓥'.(cur)).
      rewrite decide_False; [|done].
      iSplit; [done|]. iFrame "Hs".
      iSplit; [iPureIntro; split; [solve_lat|done]|].
      iSplitL "Hcs Ha Hf".
      { iExists cs'. rewrite /cs' big_sepL_imap_iff. iFrame "Hcs Ha Hmk' Hf".
        iPureIntro. split_and!; [done|done|done| |solve_lat].
        intros s x Hx. etrans; [by apply (HVb s x)|solve_lat]. }
      iSplit.
      { iPureIntro. intros Hsco. rewrite shift_lblock_0 in SC0. by apply SC0. }
      destruct (decide (AcqRel ⊑ orf)); [done|].
      rewrite acq_mod_eq /acq_mod_def /=. iExists _. iFrame "oTV". iPureIntro. done.
  Qed.

  (** An update in place of the eight cells, at any two orders. It reads a
      write [s] of the atomic cell and writes the low [64] bits of the
      result right after it, as the write [s + 1]. *)
  Lemma wide_rmw (sco : bool) 𝓢0 l γ H Vb Vs t z V q op or ow (k : Z) tid V0 Vrel E :
    Relaxed ⊑ or → Relaxed ⊑ ow → (sco → or = SeqCst ∧ ow = SeqCst) → ↑histN ⊆ E →
    (∀ x, is_Some (rmw_eval op x k)) →
    H !! t = Some (z, V) → (∀ t' x, H !! t' = Some x → (t' ≤ t)%positive) →
    {{{ wbody l γ H Vb Vs ∗ aseen l γ q ∗ ⊒V0 ∗
        (if decide (AcqRel ⊑ ow) then True else △{tid} (⊒Vrel)) ∗
        ⎡if sco then sc_view 𝓢0 else True⎤ }}}
      RmwN 8 op #l #k or ow @ tid; E
    {{{ s (zs zn : Z) Vr Vw V'', RET #zs;
        ⌜rmw_eval op zs k = Some zn⌝ ∗
        wbody l γ (<[(s + 1)%positive := (zn `mod` 2 ^ 64, Vw)]> H) (Vb ⊔ V'') (Vs ⊔ V'') ∗
        ⊒V'' ∗ @{V''} aseen l γ q ∗ @{V''} seen_time l (s + 1)%positive ∗
        ⌜V0 ⊑ V'' ∧ H !! s = Some (zs, Vr) ∧ H !! (s + 1)%positive = None ∧ Vr ⊑ Vw ∧
         (if decide (AcqRel ⊑ ow) then V'' ⊑ Vw else Vrel ⊑ Vw) ∧
         (sco → 𝓢0 !!w l ⊏ Some (s + 1)%positive)⌝ ∗
        (if decide (AcqRel ⊑ or) then ⌜Vw ⊑ V''⌝ else ▽{tid} (⊒Vw)) ∗
        ⎡if sco then ∃ 𝓢', sc_view 𝓢' ∗ ⌜Some (s + 1)%positive ⊑ 𝓢' !!w l⌝
         else True⎤ }}}.
  Proof.
    intros RLXR RLXW SCO SUB OP Ht Hmax Φ. iStartProof (iProp _).
    iIntros (V1) "(Hb & Hsh & %LeV0 & Hrel & SC)". iIntros (V2 LeV12) "Post".
    iDestruct "Hb" as (cs) "(Hcs & %F & Ha & #Hmk & Hf)".
    destruct F as (Hpl & WH & CL & HVb & LeVbs).
    iDestruct "Hsh" as (Vq) "(%LeVq & %Hiq & Hs)".
    rewrite wp_eq /wp_def /=.
    iIntros (𝓥 Le𝓥) "oL #sV".
    iAssert (⌜if decide (AcqRel ⊑ ow) then True else Vrel ⊑ 𝓥.(rel)⌝ ∗
             own tid (● to_latT 𝓥 : authR (latUR tview_Lat)))%I
      with "[Hrel oL]" as "[%HVrel oL]".
    { destruct (decide (AcqRel ⊑ ow)); [by iFrame|].
      iDestruct (rel_at_unfold with "Hrel oL") as "[%HR $]". done. }
    have LeV1 : V1 ⊑ 𝓥.(cur) by rewrite LeV12.
    have LeVi : γ.(cell_init) ⊑ 𝓥.(cur) by rewrite Hiq LeVq LeV1.
    have READY : wcells_ready 𝓥 l cs.
    { intros i c Hc. destruct (wh_local WH i c Hc) as [AL NA].
      split; [by eapply alloc_local_mono|by eapply na_local_mono]. }
    destruct (wh_msg WH _ _ _ Ht) as [Hz _].
    destruct (wh_cell _ _ _ _ _ 0 WH ltac:(lia)) as (c0 & d0 & Hc0 & Hd0).
    rewrite (wh_shift0 WH) in Hd0. injection Hd0 as <-.
    destruct (wh_last _ _ _ _ _ _ _ _ _ _ WH Ht Hmax Hc0 (wh_shift0 WH))
      as (tm0' & Etm0 & Hl0').
    iApply program_logic.weakestpre.wp_fupd.
    iApply (iwp_wide_rmw sco 𝓢0 8 l op or ow k cs (mem_int z 8) z E 𝓥
              with "[$sV $Hcs $SC]");
      [lia|done|done|done|done|apply WH|apply mem_int_length|
       by apply bytes_number_mem_int|done|done|by eapply wh_bytes|].
    iIntros "!>" (𝓥' zo zn trs ts ms) "(#sV' & Hcs & SC' & %F)".
    destruct F as (Le𝓥' & Lts & Lms & Hzn & r & bs' & Hzo & Hlen & F).
    have LEV2 : V2 ⊑ 𝓥'.(cur) by rewrite Le𝓥; apply tview_sqsubseteq_cur.
    iDestruct (objective_at (marks l) _ 𝓥'.(cur) with "Hmk") as "Hmk'".
    iDestruct (objective_at (fills _ _ _) _ 𝓥'.(cur) with "Hf") as "Hf".
    iMod (seen_step _ _ _ _ 𝓥'.(cur) with "Ha Hs") as "[Ha Hs]".
    iMod (own_lat_auth_update with "oL") as "[$ oTV]"; [done|].
    have Hzn' : (0 ≤ zn `mod` 2 ^ 64 < 2 ^ 64)%Z by apply Z.mod_pos_bound.
    have FU : ∀ i c, cs !! i = Some c → ∃ tm t' (m' m : baseMessage) b' 𝓥i 𝓥x 𝓥i',
      last_stamp c.(wc_hist) tm ∧ Z.pos t' = (Z.pos tm + r)%Z ∧ bs' !! i = Some b' ∧
      c.(wc_hist) !! t' = Some m' ∧ m'.(mval) = VVal (LitV b') ∧
      ts !! i = Some (t' + 1)%positive ∧ ms !! i = Some m ∧
      c.(wc_hist) !! (t' + 1)%positive = None ∧
      m.(mval) = VVal #(byte_of (zn `mod` 2 ^ 64) i) ∧
      𝓥 ⊑ 𝓥i ∧ 𝓥i' ⊑ 𝓥' ∧ (S i = 8%nat → 𝓥i' = 𝓥') ∧
      read_helper 𝓥i or (l >> i) t' (trs !!! i) (default ∅ m'.(mrel)) 𝓥x ∧
      write_helper 𝓥x ow (l >> i) (t' + 1)%positive (default ∅ m'.(mrel)) m.(mrel) 𝓥i'.
    { intros i c Hc.
      destruct (F i c Hc) as (tm & t' & m' & m & b' & 𝓥i & 𝓥x & 𝓥i' & Hl & Et' & Hb' & Hm' &
        Hv' & Hts & Hms & Hnone & Hv & _ & LEi & LEi' & Last & RH & WHi & _).
      have Hi : (i < 8)%nat by rewrite -(wh_len WH); eapply lookup_lt_Some.
      exists tm, t', m', m, b', 𝓥i, 𝓥x, 𝓥i'. rewrite byte_of_mod; [|done]. done. }
    destruct (wh_update _ _ _ _ _ _ _ _ r (zn `mod` 2 ^ 64) bs' ts ms trs 𝓥 𝓥' or ow WH CL
                Ht Hmax RLXR RLXW Hzn' Lms Hlen LeVi Le𝓥' FU)
      as (s & zs & Vr & Hs & Es & Hzs & Hb' & Hnone & WH' & CL' & HS1 & LeVrw & Hrel1 &
          Hrel2 & HVw & Hacq).
    have ? : zo = zs.
    { have Hw := bytes_word_number _ _ Hzo.
      destruct (bytes_word_int bs' zs _ Hzs Hlen Hb' Hw) as [_ Hw']. by injection Hw'. }
    subst zo.
    have Hs0 : ts !! 0%nat = Some (s + 1)%positive ∧
      (sco → 𝓢0 !!w l ⊏ Some (s + 1)%positive).
    { destruct (F 0%nat c0 Hc0) as (tm & t' & m' & m & b' & 𝓥i & 𝓥x & 𝓥i' & Hl & Et' & _ &
        _ & _ & Hts & _ & _ & _ & _ & _ & _ & _ & _ & _ & SCi).
      have ? := last_stamp_unique _ _ _ Hl Hl0'. subst tm.
      have ? : t' = s by lia. subst t'. split; [done|].
      intros Hsco. rewrite -(shift_lblock_0 l). by apply SCi. }
    set Vw := γ.(cell_init) ⊔ msg_join ms.
    iModIntro. iApply ("Post" $! s zs zn Vr Vw 𝓥'.(cur)).
    iSplit; [done|]. iSplitL "Hcs Ha Hf".
    { iExists (imap (λ i c, wc_update c (trs !!! i) (ts !!! i) (ms !!! i)) cs).
      rewrite big_sepL_imap_iff. iFrame "Hcs Ha Hmk' Hf".
      iPureIntro. split_and!; [done|done|done| |solve_lat].
      intros s' x. rewrite lookup_insert_Some. intros [[<- <-]|[_ Hx]].
      + simpl. etrans; [exact HVw|]. have := HVb s _ Hs. simpl. intros. solve_lat.
      + etrans; [by apply (HVb s' x)|solve_lat]. }
    iSplit; [done|]. iSplitL "Hs".
    { rewrite view_at_unfold_2. iExists (Vq ⊔ 𝓥'.(cur)). iFrame "Hs".
      iSplit; [iPureIntro; solve_lat|]. iPureIntro. solve_lat. }
    iSplit; [rewrite view_at_unfold_2; by iPureIntro|].
    iSplit.
    { iPureIntro. split_and!; [solve_lat|done|done|done| |by destruct Hs0].
      destruct (decide (AcqRel ⊑ ow)) as [Ho|Ho]; [by apply Hrel1|].
      have ? : ow = Relaxed by destruct ow. etrans; [exact HVrel|]. by apply Hrel2. }
    iSplitL "oTV".
    { destruct (decide (AcqRel ⊑ or)); [done|].
      rewrite acq_mod_eq /acq_mod_def /=. iExists _. iFrame "oTV". iPureIntro. done. }
    destruct sco; [|done]. iDestruct "SC'" as (𝓢') "[HS %HS]".
    iExists 𝓢'. iFrame "HS". iPureIntro. rewrite -(shift_lblock_0 l).
    apply (HS 0%nat). by destruct Hs0.
  Qed.

  (** ** The instructions on an atomic cell *)

  Local Lemma elems_insert γh H s x :
    ([∗ map] k ↦ y ∈ H, γh ↪◯MAP[k]□ y) -∗ γh ↪◯MAP[s]□ x -∗
    [∗ map] k ↦ y ∈ <[s := x]> H, γh ↪◯MAP[k]□ y.
  Proof.
    iIntros "#H1 #H2".
    by iApply (big_sepM_insert_2 (λ k y, γh ↪◯MAP[k]□ y)%I with "H2 H1").
  Qed.

  Local Lemma elems_lookup γh H s x :
    H !! s = Some x → ([∗ map] k ↦ y ∈ H, γh ↪◯MAP[k]□ y) -∗ γh ↪◯MAP[s]□ x.
  Proof.
    iIntros (Hs) "#H". by iApply (big_sepM_lookup (λ k y, γh ↪◯MAP[k]□ y)%I with "H").
  Qed.

  Local Lemma last_write_max rule H t z V :
    last_write rule H t z V → ∀ t' x, H !! t' = Some x → (t' ≤ t)%positive.
  Proof. intros [_ Hall] t' [z' V'] Hx. by destruct (Hall _ _ _ Hx). Qed.

  (** A write after the last write of a cell that follows the rule, where
      the last write is not [Open] or the new write is right after it. *)
  Local Lemma last_write_insert rule H t z V t' z' V' :
    last_write rule H t z V → (t < t')%positive →
    (rule z ≠ Final) → (t' = (t + 1)%positive ∨ rule z ≠ Open) →
    last_write rule (<[t' := (z', V')]> H) t' z' V'.
  Proof.
    intros [Ht Hall] Hlt Hnf Hnext. split; [by rewrite lookup_insert_eq|].
    intros t1 z1 V1 [[<- [= <- <-]]|[Hne H1]]%lookup_insert_Some; [done|].
    destruct (Hall _ _ _ H1) as (Hle & Hrest). split; [lia|]. intros _.
    destruct (decide (t1 = t)) as [->|Hne'].
    - rewrite Ht in H1. simplify_eq. split; [|done].
      destruct Hnext as [->|Hr]; [|by right]. left. rewrite lookup_insert_eq. by eexists.
    - destruct (Hrest Hne') as [[[x Hx]|Hr] Hf'].
      + split; [left|done]. exists x. rewrite lookup_insert_ne; [done|].
        intros Heq. lia.
      + split; [by right|done].
  Qed.

  (** [load], at any order. It gives the value of some write of the cell,
      which the thread had not seen past. The thread has seen the view of
      that write when the order has [.Acquire], and else it is pending. *)
  Lemma cell_load l γ rule z t V q o tid V0 E :
    Relaxed ⊑ o → ↑histN ⊆ E →
    {{{ acell l γ rule z t V ∗ aseen l γ q ∗ ⊒V0 }}}
      LoadN 8 o #l @ tid; E
    {{{ (z' : Z) t' V' V'', RET #z';
        acell l γ rule z t V ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ ∗
        wrote l γ t' z' V' ∗
        (if decide (AcqRel ⊑ o) then ⌜V' ⊑ V''⌝ else ▽{tid} (⊒V')) }}}.
  Proof.
    iIntros (RLX SUB Φ) "((%H & %Vb & %Vs & Hb & %Hl & Hm & #Hel & Ht) & Hsh & #HV0) Post".
    pose proof Hl as [Ht0 _].
    iApply (wide_load false ∅ _ _ _ _ _ _ _ _ _ _ _ _ _ RLX ltac:(done) SUB Ht0
              (last_write_max _ _ _ _ _ Hl) with "[$Hb $Hsh $HV0 //]").
    iIntros "!>" (s zs Vr V'') "(Hb & #HV'' & Hsh & %F & Hacq)".
    destruct F as (LeV0 & Hs & _).
    iApply ("Post" $! zs s Vr V''). iFrame "HV'' Hsh Hacq".
    iSplitL; [|iSplit; [done|]].
    - iExists H, _, _. by iFrame "Hb Hm Hel Ht".
    - iApply (elems_lookup with "Hel"). done.
  Qed.

  (** [store], at any order, by the holder of the [Turn], of a [u64]. The
      value was [Held]. The write is the last one. Its view is the view the
      thread has after it when the order has [.Release], and else it is
      above what the thread released. *)
  Lemma cell_store l γ rule z t V q o (z' : Z) tid V0 Vrel E :
    Relaxed ⊑ o → ↑histN ⊆ E → (0 ≤ z' < 2 ^ 64)%Z →
    {{{ acell l γ rule z t V ∗ aseen l γ q ∗ turn l γ t ∗ ⊒V0 ∗
        (if decide (AcqRel ⊑ o) then True else △{tid} (⊒Vrel)) }}}
      StoreN 8 o #l #z' @ tid; E
    {{{ t' V' V'', RET #☠;
        acell l γ rule z' t' V' ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗
        @{V''} (if decide (rule z' = Held) then turn l γ t' else True) ∗
        wrote l γ t' z' V' ∗ ⌜V0 ⊑ V''⌝ ∗ ⌜V' ⊑ V''⌝ ∗
        ⌜if decide (AcqRel ⊑ o) then V'' = V' else Vrel ⊑ V'⌝ }}}.
  Proof.
    iIntros (RLX SUB Hz' Φ) "((%H & %Vb & %Vs & Hb & %Hl & Hm & #Hel & Ht) & Hsh & [Ht' #Hst] &
      #HV0 & Hrel) Post".
    iDestruct (ghost_var_valid_2 with "Ht Ht'") as %[Hq _].
    assert (rule z = Held) as Hheld.
    { destruct (rule z); simpl in Hq; done. }
    rewrite Hheld /turn_part.
    pose proof Hl as [Ht0 _].
    iApply wp_fupd.
    iApply (wide_store false ∅ _ _ _ _ _ t z V _ _ z' _ V0 Vrel _ RLX ltac:(done) SUB Hz'
              Ht0 (last_write_max _ _ _ _ _ Hl) with "[$Hb $Hsh $HV0 $Hrel $Hst //]").
    iIntros "!>" (s' Vw V'') "(Hb & #HV'' & Hsh & #Hst' & %F & _)".
    destruct F as (LeV0 & Hlt & Hnone & LeVw & Ho).
    iMod (ghost_var_update_halves s' with "Ht Ht'") as "[Ht Ht']".
    iMod (ghost_map_insert_persist s' (z', Vw) Hnone with "Hm") as "[Hm #Hw]".
    iDestruct (elems_insert with "Hel Hw") as "#Hel'".
    have Hl' : last_write rule (<[s' := (z', Vw)]> H) s' z' Vw.
    { apply (last_write_insert _ _ _ _ _ _ _ _ Hl Hlt); rewrite Hheld; [done|by right]. }
    iModIntro. iApply ("Post" $! s' Vw V''). iFrame "HV'' Hsh Hw".
    iAssert (⌜if decide (AcqRel ⊑ o) then V'' = Vw else Vrel ⊑ Vw⌝)%I as "$".
    { iPureIntro. destruct (decide (AcqRel ⊑ o)); [done|done]. }
    destruct (decide (rule z' = Held)) as [Hr|Hr].
    - iSplitR "Ht'".
      + iExists _, _, _. rewrite Hr /turn_part. by iFrame "Hb Hm Hel' Ht".
      + rewrite view_at_sep view_at_embed. by iFrame "Ht' Hst'".
    - iCombine "Ht Ht'" as "Ht". iSplitL.
      + iExists _, _, _.
        assert (turn_part (rule z') = 1%Qp) as ->; [by destruct (rule z')|].
        iFrame "Hb Hm Hel'". rewrite ?dfrac_op_own ?Qp.half_half. by iFrame "Ht".
      + by rewrite view_at_pure.
  Qed.

  (** [compare_exchange], at any three orders, from a value that is
      [Open], to a [u64]. It gives the value it found, and it succeeded
      where that is the value expected. Where it succeeds it read the last
      write: the value of the cell was the one expected, and its write is
      the last write, right after it. The view of that write is above the
      view of the write it read, at any order. *)
  Lemma cell_cas l γ rule z t V q orf or ow e d tid V0 Vrel E :
    Relaxed ⊑ orf → Relaxed ⊑ or → Relaxed ⊑ ow → ↑histN ⊆ E →
    rule e = Open → (0 ≤ d < 2 ^ 64)%Z →
    {{{ acell l γ rule z t V ∗ aseen l γ q ∗ ⊒V0 ∗
        (if decide (AcqRel ⊑ ow) then True else △{tid} (⊒Vrel)) }}}
      CasN 8 #l #e #d orf or ow @ tid; E
    {{{ (z' : Z) V'', RET #z';
        ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ ∗
        if decide (z' = e) then
          ∃ Vw, ⌜e = z⌝ ∗ acell l γ rule d (t + 1)%positive Vw ∗ ⌜V ⊑ Vw⌝ ∗
            wrote l γ (t + 1)%positive d Vw ∗
            @{V''} (if decide (rule d = Held)
                    then turn l γ (t + 1)%positive else True) ∗
            ⌜if decide (AcqRel ⊑ ow) then V'' ⊑ Vw else Vrel ⊑ Vw⌝ ∗
            (if decide (AcqRel ⊑ or) then ⌜Vw ⊑ V''⌝ else ▽{tid} (⊒Vw))
        else
          ∃ t' V', acell l γ rule z t V ∗ wrote l γ t' z' V' ∗
            (if decide (AcqRel ⊑ orf) then ⌜V' ⊑ V''⌝ else ▽{tid} (⊒V')) }}}.
  Proof.
    iIntros (RLXF RLXR RLXW SUB He Hd Φ) "((%H & %Vb & %Vs & Hb & %Hl & Hm & #Hel & Ht) & Hsh & #HV0 &
      Hrel) Post".
    pose proof Hl as [Ht0 Hall].
    iApply wp_fupd.
    iApply (wide_cas false ∅ _ _ _ _ _ t z V _ orf or ow e d _ V0 Vrel _ RLXF RLXR RLXW
              ltac:(done) SUB Hd Ht0 (last_write_max _ _ _ _ _ Hl)
              with "[$Hb $Hsh $HV0 $Hrel //]").
    iIntros "!>" (s zs Vr V'') "(#HV'' & Hsh & %F & Hcase)".
    destruct F as (LeV0 & Hs).
    destruct (decide (zs = e)) as [->|Hne].
    - (* It read a write of the value expected and put its own right after
         it. That value is [Open], so the write it read is the last. *)
      iDestruct "Hcase" as (Vw) "(Hb & #Hst' & %F & Hacq & _)".
      destruct F as (Hnone & LeVrw & Ho & _).
      destruct (Hall _ _ _ Hs) as (_ & Hrest).
      assert (s = t) as ->.
      { destruct (decide (s = t)) as [|Hne]; [done|].
        destruct (Hrest Hne) as [[[x Hx]|Hr] _]; congruence. }
      rewrite Ht0 in Hs. injection Hs as -> ->.
      rewrite He /turn_part.
      iMod (ghost_var_update (t + 1)%positive with "Ht") as "Ht".
      iMod (ghost_map_insert_persist (t + 1)%positive (d, Vw) Hnone with "Hm")
        as "[Hm #Hw]".
      iDestruct (elems_insert with "Hel Hw") as "#Hel'".
      have Hl' : last_write rule (<[(t + 1)%positive := (d, Vw)]> H) (t + 1)%positive d Vw.
      { apply (last_write_insert _ _ _ _ _ _ _ _ Hl); [lia|by rewrite He|by left]. }
      iModIntro. iApply ("Post" $! e V''). destruct (decide (e = e)) as [_|]; [|done].
      iFrame "HV'' Hsh". iSplit; [done|].
      iExists Vw. iSplit; [done|]. iFrame "Hw Hacq".
      destruct (decide (rule d = Held)) as [Hr|Hr].
      + iDestruct "Ht" as "[Ht Ht']". iSplitR "Ht'".
        * iExists _, _, _. rewrite Hr /turn_part. by iFrame "Hb Hm Hel' Ht".
        * iSplit; [done|]. iSplit; [|done].
          rewrite view_at_sep view_at_embed. by iFrame "Ht' Hst'".
      + iSplitL.
        * iExists _, _, _.
          assert (turn_part (rule d) = 1%Qp) as ->; [by destruct (rule d)|].
          by iFrame "Hb Hm Hel' Ht".
        * iSplit; [done|]. iSplit; [by rewrite view_at_pure|done].
    - (* It failed: it read a write of another value. *)
      iDestruct "Hcase" as "(Hb & _ & Hacq)".
      iModIntro. iApply ("Post" $! zs V''). destruct (decide (zs = e)); [done|].
      iFrame "HV'' Hsh". iSplit; [done|].
      iExists s, Vr. iFrame "Hacq". iSplitL.
      + iExists H, _, _. by iFrame "Hb Hm Hel Ht".
      + iApply (elems_lookup with "Hel"). done.
  Qed.

  (** [rmw], at any two orders: one instruction, which
      reads a write, puts the sum or the difference right after it, modulo
      [2 ^ 64], and gives the value it read. The rule has no [Held] value,
      so a write that is not the last has a write right after it: the
      instruction read the last write. Its value is [Open]. So it gives the
      value of the cell, and its write is the last. *)
  Lemma cell_rmw l γ rule z t V q op or ow (k : Z) tid V0 Vrel E :
    Relaxed ⊑ or → Relaxed ⊑ ow → ↑histN ⊆ E →
    (∀ x, is_Some (rmw_eval op x k)) →
    (∀ x, rule x ≠ Held) → rule z = Open →
    {{{ acell l γ rule z t V ∗ aseen l γ q ∗ ⊒V0 ∗
        (if decide (AcqRel ⊑ ow) then True else △{tid} (⊒Vrel)) }}}
      RmwN 8 op #l #k or ow @ tid; E
    {{{ (zn : Z) Vw V'', RET #z;
        ⌜rmw_eval op z k = Some zn⌝ ∗
        ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ ∗
        acell l γ rule (zn `mod` 2 ^ 64) (t + 1)%positive Vw ∗ ⌜V ⊑ Vw⌝ ∗
        wrote l γ (t + 1)%positive (zn `mod` 2 ^ 64) Vw ∗
        ⌜if decide (AcqRel ⊑ ow) then V'' ⊑ Vw else Vrel ⊑ Vw⌝ ∗
        (if decide (AcqRel ⊑ or) then ⌜Vw ⊑ V''⌝ else ▽{tid} (⊒Vw)) }}}.
  Proof.
    iIntros (RLXR RLXW SUB Hop Hrule Hz Φ)
      "((%H & %Vb & %Vs & Hb & %Hl & Hm & #Hel & Ht) & Hsh & #HV0 & Hrel) Post".
    pose proof Hl as [Ht0 Hall].
    iApply wp_fupd.
    iApply (wide_rmw false ∅ _ _ _ _ _ t z V _ op or ow k _ V0 Vrel _ RLXR RLXW ltac:(done)
              SUB Hop Ht0 (last_write_max _ _ _ _ _ Hl) with "[$Hb $Hsh $HV0 $Hrel //]").
    iIntros "!>" (s zs zn Vr Vw V'') "(%Hzn & Hb & #HV'' & Hsh & #Hst' & %F & Hacq & _)".
    destruct F as (LeV0 & Hs & Hnone & LeVrw & Ho & _).
    destruct (Hall _ _ _ Hs) as (_ & Hrest).
    assert (s = t) as ->.
    { destruct (decide (s = t)) as [|Hne]; [done|].
      destruct (Hrest Hne) as [[[x Hx]|Hr] Hfin]; [congruence|].
      destruct (rule zs) eqn:Hzs; [done|by destruct (Hrule zs)|done]. }
    rewrite Ht0 in Hs. injection Hs as -> ->.
    rewrite Hz /turn_part.
    iMod (ghost_var_update (t + 1)%positive with "Ht") as "Ht".
    iMod (ghost_map_insert_persist (t + 1)%positive (zn `mod` 2 ^ 64, Vw) Hnone with "Hm")
      as "[Hm #Hw]".
    iDestruct (elems_insert with "Hel Hw") as "#Hel'".
    have Hl' : last_write rule (<[(t + 1)%positive := (zn `mod` 2 ^ 64, Vw)]> H)
                 (t + 1)%positive (zn `mod` 2 ^ 64) Vw.
    { apply (last_write_insert _ _ _ _ _ _ _ _ Hl); [lia|by rewrite Hz|by left]. }
    iModIntro. iApply ("Post" $! zn Vw V''). iFrame "HV'' Hsh Hw Hacq".
    iSplit; [done|]. iSplit; [done|]. iSplitL; [|iPureIntro; done].
    iExists _, _, _.
    assert (turn_part (rule (zn `mod` 2 ^ 64)) = 1%Qp) as ->.
    { have := Hrule (zn `mod` 2 ^ 64). by destruct (rule (zn `mod` 2 ^ 64)). }
    by iFrame "Hb Hm Hel' Ht".
  Qed.

  (** The values of the writes of the cell are [u64]s. *)
  Lemma wbody_range l γ H Vb Vs t z V :
    H !! t = Some (z, V) → wbody l γ H Vb Vs ⊢ ⌜(0 ≤ z < 2 ^ 64)%Z⌝.
  Proof.
    iIntros (Ht) "(%cs & _ & %F & _)". destruct F as (_ & WH & _).
    iPureIntro. by destruct (wh_msg WH _ _ _ Ht).
  Qed.

  Lemma cell_range l γ rule z t V : acell l γ rule z t V ⊢ ⌜(0 ≤ z < 2 ^ 64)%Z⌝.
  Proof.
    iIntros "(%H & %Vb & %Vs & Hb & %Hl & _)". destruct Hl as [Ht _].
    by iApply (wbody_range _ _ _ _ _ _ _ _ Ht with "Hb").
  Qed.

  (** Every write of the cell wrote a [u64]. *)
  Lemma cell_wrote_range l γ rule z t V t' z' V' :
    acell l γ rule z t V -∗ wrote l γ t' z' V' -∗ ⌜(0 ≤ z' < 2 ^ 64)%Z⌝.
  Proof.
    iIntros "(%H & %Vb & %Vs & Hb & _ & Hm & _) Hw".
    iDestruct (ghost_map_lookup with "Hm Hw") as %Ht'.
    by iApply (wbody_range _ _ _ _ _ _ _ _ Ht' with "Hb").
  Qed.

  (** The only write of a cell that has one write is seen by every part of
      its [Seen]: the view at which the cell was made has seen it. *)
  Lemma wbody_single_seen l γ H Vb Vs q t x :
    H = {[t := x]} → wbody l γ H Vb Vs -∗ aseen l γ q -∗
    seen_time l t ∗ wbody l γ H Vb Vs ∗ aseen l γ q.
  Proof.
    iIntros (->) "(%cs & Hcs & %F & Ha & #Hmk & Hf) (%Vq & #HVq & %Hiq & Hs)".
    have HS : seen_local l t γ.(cell_init).
    { destruct F as (_ & WH & _).
      destruct (wh_cell _ _ _ _ _ 0 WH ltac:(lia)) as (c0 & d0 & Hc0 & Hd0).
      rewrite (wh_shift0 WH) in Hd0. injection Hd0 as <-.
      destruct (wh_local WH 0 c0 Hc0) as [(t' & m & Hm & _ & HS) _].
      destruct (wh_dom WH 0 c0 0 t' Hc0 (wh_shift0 WH) (mk_is_Some _ _ Hm))
        as (s & Hs & Es).
      apply lookup_singleton_is_Some in Hs as <-.
      have ? : t' = t by lia. subst t'. by rewrite shift_lblock_0 in HS. }
    iSplitR.
    { iApply (seen_time_intro _ _ _ HS). by iApply (monPred_in_mono with "HVq"). }
    iSplitR "Hs".
    - iExists cs. iFrame "Hcs Ha Hmk Hf". by iPureIntro.
    - iExists Vq. iFrame "HVq Hs". by iPureIntro.
  Qed.

  (** ** A rising cell *)

  (** [rise_share]: the whole access to a cell of a [u64] makes it a rising
      cell. The one who makes it holds the whole [Seen] and the [Turn]. *)
  Lemma rcell_make l z (P : vProp) :
    P -∗ access u64 l (Init z) 1 ==∗
    ∃ γ t V, rcell l γ z t V ∗ aseen l γ 1 ∗ ⊒V ∗ @{V} P ∗
      wrote l γ t z V ∗ turn l γ t.
  Proof.
    iIntros "HP Hl".
    iMod (wbody_make with "HP Hl")
      as (ds Vi H γs Vw) "(Hb & Hs & #HVw & HP & %LeVi & %t0 & #Hst & ->)".
    iMod (ghost_map_alloc {[t0 := (z, Vw)]}) as (γh) "[Hm Hel]".
    rewrite big_sepM_singleton. iMod (ghost_map_elem_persist with "Hel") as "#Hel".
    iMod (ghost_var_alloc t0) as (γt) "[Ht Ht']".
    set γ := CellName γh γs γt ds Vi.
    iAssert (wbody l γ {[t0 := (z, Vw)]} Vw Vw) with "[Hb]" as "Hb"; [iExact "Hb"|].
    iAssert (aseen l γ 1) with "[Hs]" as "Hs".
    { iExists Vw. by iFrame "HVw Hs". }
    assert (last_write held {[t0 := (z, Vw)]} t0 z Vw) as Hl.
    { split; [by rewrite lookup_singleton_eq|].
      intros t' z' V' [<- _]%lookup_singleton_Some. split; [done|]. done. }
    iModIntro. iExists γ, t0, Vw. iFrame "Hs HVw HP Hel". iSplitR "Ht'".
    - iExists _, Vw, Vw. iFrame "Hb Hm Ht". iSplit.
      + iPureIntro. split; [done|apply rising_singleton].
      + by rewrite big_sepM_singleton.
    - by iFrame "Ht' Hst".
  Qed.

  (** The whole [Seen] has seen the last write of a rising cell. *)
  Lemma rcell_whole_seen l γ z t V :
    rcell l γ z t V -∗ aseen l γ 1 -∗ ⊒V.
  Proof.
    iIntros "(%H & %Vb & %Vs & Hb & %Hl & _) (%V1 & #HV1 & _ & Hs)".
    iDestruct (wbody_whole_seen with "Hb HV1 Hs") as "(#HVb & Hb & _)".
    iDestruct "Hb" as (cs) "(_ & %F & _)". destruct F as (_ & _ & _ & HVb & _).
    iApply (monPred_in_mono with "HVb"). destruct Hl as [[Ht _] _].
    by apply (HVb t (z, V)).
  Qed.

  (** [rise_unshare]: the cell, the whole [Seen] and the [Turn] give the
      access back, with the value of the cell in it. The [Turn] is not
      used: it is taken so that no write is left to make. *)
  Lemma rcell_unmake l γ z t V E :
    ↑histN ⊆ E →
    ⎡hist_inv⎤ -∗ rcell l γ z t V -∗ aseen l γ 1 -∗ turn l γ t ={E}=∗
    access u64 l (Init z) 1.
  Proof.
    iIntros (SUB) "#Hinv (%H & %Vb & %Vs & Hb & %Hl & _) (%V1 & #HV1 & _ & Hs) _".
    destruct Hl as [[Ht Hall] _].
    iApply (wbody_unmake with "Hinv Hb HV1 Hs"); [done|done|].
    intros t' [z' V'] Ht'. by destruct (Hall _ _ _ Ht') as [? _].
  Qed.

  (** [rise_turn_last]: a [Turn] is of the last write, and what its holder
      wrote there is the state. *)
  Lemma rcell_turn_last l γ z t V t' z' V' :
    rcell l γ z t V -∗ turn l γ t' -∗ wrote l γ t' z' V' -∗
    ⌜t' = t ∧ z' = z ∧ V' = V⌝.
  Proof.
    iIntros "(%H & %Vb & %Vs & _ & %Hl & Hm & _ & Ht) [Ht' _] Hw".
    iDestruct (ghost_var_agree with "Ht Ht'") as %<-.
    iDestruct (ghost_map_lookup with "Hm Hw") as %Ht'.
    destruct Hl as [[Ht _] _]. rewrite Ht in Ht'. by simplify_eq.
  Qed.

  (** [rise_below]: a write of a rising cell wrote at most its state. *)
  Lemma rcell_below l γ z t V t' z' V' :
    rcell l γ z t V -∗ wrote l γ t' z' V' -∗ ⌜(z' ≤ z)%Z⌝.
  Proof.
    iIntros "(%H & %Vb & %Vs & _ & %Hl & Hm & _) Hw".
    iDestruct (ghost_map_lookup with "Hm Hw") as %Ht'.
    destruct Hl as [Hl R]. iPureIntro. by destruct (rising_last _ _ _ _ _ _ _ R Hl Ht').
  Qed.

  (** [risen]: of two writes of a rising cell, the one of the lower or
      equal value has the lower or equal view. *)
  Lemma rcell_risen l γ z t V t1 z1 V1 t2 z2 V2 :
    (z1 ≤ z2)%Z →
    rcell l γ z t V -∗ wrote l γ t1 z1 V1 -∗ wrote l γ t2 z2 V2 -∗ ⌜V1 ⊑ V2⌝.
  Proof.
    iIntros (Hle) "(%H & %Vb & %Vs & _ & %Hl & Hm & _) Hw1 Hw2".
    iDestruct (ghost_map_lookup with "Hm Hw1") as %H1.
    iDestruct (ghost_map_lookup with "Hm Hw2") as %H2.
    destruct Hl as [_ R]. iPureIntro. by eapply rising_le.
  Qed.

  (** [rise_load], at any order. It gives the value of some write of the
      cell, which is at most the state. *)
  Lemma rcell_load l γ z t V q o tid V0 E :
    Relaxed ⊑ o → ↑histN ⊆ E →
    {{{ rcell l γ z t V ∗ aseen l γ q ∗ ⊒V0 }}}
      LoadN 8 o #l @ tid; E
    {{{ (z' : Z) t' V' V'', RET #z';
        rcell l γ z t V ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗ ⌜V0 ⊑ V''⌝ ∗
        wrote l γ t' z' V' ∗ ⌜(z' ≤ z)%Z⌝ ∗
        (if decide (AcqRel ⊑ o) then ⌜V' ⊑ V''⌝ else ▽{tid} (⊒V')) }}}.
  Proof.
    iIntros (RLX SUB Φ) "((%H & %Vb & %Vs & Hb & %Hl & Hm & #Hel & Ht) & Hsh & #HV0) Post".
    destruct Hl as [Hl R]. pose proof Hl as [Ht0 _].
    iApply (wide_load false ∅ _ _ _ _ _ _ _ _ _ _ _ _ _ RLX ltac:(done) SUB Ht0
              (last_write_max _ _ _ _ _ Hl) with "[$Hb $Hsh $HV0 //]").
    iIntros "!>" (s zs Vr V'') "(Hb & #HV'' & Hsh & %F & Hacq)".
    destruct F as (LeV0 & Hs & _).
    iApply ("Post" $! zs s Vr V''). iFrame "HV'' Hsh Hacq".
    iSplitL; [|iSplit; [done|iSplit]].
    - iExists H, _, _. by iFrame "Hb Hm Hel Ht".
    - iApply (elems_lookup with "Hel"). done.
    - iPureIntro. by destruct (rising_last _ _ _ _ _ _ _ R Hl Hs).
  Qed.

  (** [rise_store]: a store at [AcqRel], by the holder of the [Turn], who
      has seen the last write, of a value above the state. The new write
      is the last, and its view is the view of the thread after it. *)
  Lemma rcell_store l γ z t V q (z' : Z) tid V0 E :
    ↑histN ⊆ E → (0 ≤ z' < 2 ^ 64)%Z → (z < z')%Z → V ⊑ V0 →
    {{{ rcell l γ z t V ∗ aseen l γ q ∗ turn l γ t ∗ ⊒V0 }}}
      StoreN 8 AcqRel #l #z' @ tid; E
    {{{ t' V'', RET #☠;
        rcell l γ z' t' V'' ∗ ⊒V'' ∗ @{V''} aseen l γ q ∗ @{V''} turn l γ t' ∗
        wrote l γ t' z' V'' ∗ ⌜V0 ⊑ V''⌝ }}}.
  Proof.
    iIntros (SUB Hz' Hgrow HV Φ) "((%H & %Vb & %Vs & Hb & %Hl & Hm & #Hel & Ht) & Hsh & [Ht' #Hst] &
      #HV0) Post".
    destruct Hl as [Hl R]. pose proof Hl as [Ht0 _].
    iApply wp_fupd.
    iApply (wide_store false ∅ _ _ _ _ _ t z V _ AcqRel z' _ V0 ∅ _ ltac:(done) ltac:(done) SUB Hz'
              Ht0 (last_write_max _ _ _ _ _ Hl) with "[$Hb $Hsh $HV0 $Hst //]").
    iIntros "!>" (s' Vw V'') "(Hb & #HV'' & Hsh & #Hst' & %F & _)".
    destruct F as (LeV0 & Hlt & Hnone & LeVw & Ho).
    have {}Ho : V'' = Vw.
    { revert Ho. case_decide as Hd; [done|]. intros _. by exfalso; apply Hd. }
    subst V''.
    iMod (ghost_var_update_halves s' with "Ht Ht'") as "[Ht Ht']".
    iMod (ghost_map_insert_persist s' (z', Vw) Hnone with "Hm") as "[Hm #Hw]".
    iDestruct (elems_insert with "Hel Hw") as "#Hel'".
    have Hl' : last_write held (<[s' := (z', Vw)]> H) s' z' Vw.
    { apply (last_write_insert _ _ _ _ _ _ _ _ Hl Hlt); [done|by right]. }
    have R' : rising (<[s' := (z', Vw)]> H).
    { apply (rising_insert _ _ _ _ _ _ _ R Hl Hnone Hlt Hgrow). etrans; [exact HV|exact LeV0]. }
    iModIntro. iApply ("Post" $! s' Vw). iFrame "HV'' Hsh Hw".
    iSplitR "Ht'"; [|iSplitL; [|done]].
    - iExists _, _, _. by iFrame "Hb Hm Hel' Ht".
    - rewrite view_at_sep view_at_embed. by iFrame "Ht' Hst'".
  Qed.
End cell.

(** * A count of handles *)

(** The ghost state a library needs to count the handles of a thing that
    is shared, and to know which handle is the last. [count_auth γ o] is
    the count: [None] when no handle is left, and else the sum of the
    parts of the handles and their number. [count_frag γ q] is one handle,
    of part [q]. Neither depends on what a thread has seen. *)
Section count.
  Context `{!cellG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (γ : gname) (q : Qp) (k : positive).

  Definition count_auth γ (o : option (Qp * positive)) : vProp :=
    ⎡own γ (● (o : countUR))⎤.
  Definition count_frag γ q : vProp :=
    ⎡own γ (◯ (Some (q, 1%positive) : countUR))⎤.

  Global Instance count_auth_objective γ o : Objective (count_auth γ o).
  Proof. apply _. Qed.
  Global Instance count_frag_objective γ q : Objective (count_frag γ q).
  Proof. apply _. Qed.

  Lemma count_new : ⊢@{vPropI Σ} |==> ∃ γ,
    count_auth γ (Some (1%Qp, 1%positive)) ∗ count_frag γ 1.
  Proof.
    iMod (own_alloc (● (Some (1%Qp, 1%positive) : countUR) ⋅
                     ◯ (Some (1%Qp, 1%positive) : countUR))) as (γ) "[Ha Hf]".
    { by apply auth_both_valid_discrete. }
    iModIntro. iExists γ. iFrame.
  Qed.

  (** A handle is cut in two: one unit more. *)
  Lemma count_clone γ qo k q :
    count_auth γ (Some (qo, k)) -∗ count_frag γ q ==∗
    count_auth γ (Some (qo, (1 + k)%positive)) ∗
    count_frag γ (q / 2) ∗ count_frag γ (q / 2).
  Proof.
    iIntros "Ha Hf". rewrite /count_auth /count_frag -!embed_sep -!own_op.
    iMod (own_update_2 with "Ha Hf") as "$"; [|done].
    rewrite -auth_frag_op -Some_op -pair_op frac_op Qp.div_2.
    apply auth_update, option_local_update, prod_local_update_2.
    apply (op_local_update_discrete k 1%positive 1%positive). done.
  Qed.

  (** A handle is given up. What is left is the other handles, or none. *)
  Lemma count_drop γ qo k q :
    count_auth γ (Some (qo, k)) -∗ count_frag γ q ==∗
    ∃ o, count_auth γ o ∗
      ⌜match o with
       | None => qo = q ∧ k = 1%positive
       | Some (qf, kf) => qo = (q + qf)%Qp ∧ k = (1 + kf)%positive
       end⌝.
  Proof.
    iIntros "Ha Hf". rewrite /count_auth /count_frag.
    iDestruct (own_valid_2 with "Ha Hf") as %[[o Ho] _]%auth_both_valid_discrete.
    iMod (own_update_2 _ _ _ (● (o : countUR) ⋅ ◯ (ε : countUR)) with "Ha Hf")
      as "[Ha _]".
    { apply auth_update. rewrite Ho. apply: cancel_local_update_unit. }
    iModIntro. iExists o. iFrame "Ha". iPureIntro.
    destruct o as [[qf kf]|].
    - rewrite -Some_op -pair_op in Ho. apply (inj Some) in Ho.
      destruct Ho as [Hq Hk]. simpl in *.
      split; [by apply leibniz_equiv in Hq|by apply leibniz_equiv in Hk].
    - rewrite right_id in Ho. apply (inj Some) in Ho.
      destruct Ho as [Hq Hk]. simpl in *.
      split; [by apply leibniz_equiv in Hq|by apply leibniz_equiv in Hk].
  Qed.

  (** A handle says that the count is not none. *)
  Lemma count_none γ q : count_auth γ None -∗ count_frag γ q -∗ False.
  Proof.
    iIntros "Ha Hf". rewrite /count_auth /count_frag.
    iDestruct (own_valid_2 with "Ha Hf") as %[Hi _]%auth_both_valid_discrete.
    iPureIntro. apply option_included in Hi as [?|(a & b & ? & ? & _)]; done.
  Qed.
End count.

Global Typeclasses Opaque wbody acell seqcell aseen turn wrote count_auth count_frag.
