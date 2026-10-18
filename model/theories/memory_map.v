(** The memory of ORC11 under a map on the words its messages hold.

    ORC11 looks at the word of a message only to tell a word from the mark
    of an allocation ([AVal]) and from the mark of a free ([DVal]). A map
    [f] on words, which keeps those marks, so maps every step of memory to a
    step of memory: the same event with its words mapped, the same views,
    and the memory with every message mapped. And back: a step from the
    mapped memory is the map of a step from the memory, where the words that
    the step writes are given. [erasure.v] takes [f] to be the erasure of
    prophecies. *)

From luminus.gpfsl.lang Require Export lang.
From iris.prelude Require Import options.

Section map.
  Context (f : val → val).

  Definition map_mval (mv : value.val (VAL:=val)) : value.val (VAL:=val) :=
    match mv with VVal v => VVal (f v) | AVal => AVal | DVal => DVal end.
  Definition map_bmsg (m : baseMessage) : baseMessage :=
    mkBMes (map_mval m.(mval)) m.(mrel).
  Definition map_mem (M : memory) : memory := map_bmsg <$> M.
  Definition map_msg (𝑚 : message) : message :=
    mkMsg 𝑚.(mloc) 𝑚.(mto) (map_bmsg 𝑚.(mbase)).
  Definition map_event (evt : event) : event :=
    match evt with
    | event.Read l v o => event.Read l (map_mval v) o
    | event.Write l v o => event.Write l (f v) o
    | event.Update l vr vw or ow => event.Update l (f vr) (f vw) or ow
    | evt => evt
    end.
  Definition map_global (G : state) : state :=
    mkGB G.(sc) G.(na) (map_mem G.(mem)).

  (* The word an event writes. *)
  Definition written (evt : event) : option val :=
    match evt with
    | event.Write _ v _ | event.Update _ _ v _ _ => Some v
    | _ => None
    end.

  (** ** Words and messages *)

  Lemma map_mval_DVal mv : map_mval mv = DVal ↔ mv = DVal.
  Proof. destruct mv; naive_solver. Qed.

  Lemma map_mval_isval mv : isval (map_mval mv) ↔ isval mv.
  Proof. split; destruct mv; inversion 1; constructor. Qed.

  Lemma map_mval_VVal mv v' : map_mval mv = VVal v' → ∃ v, mv = VVal v ∧ f v = v'.
  Proof. destruct mv; naive_solver. Qed.

  (* The messages of an allocation and of a free hold marks, which the map
     keeps. *)
  Lemma map_msg_mark 𝑚 :
    𝑚.(mbase).(mval) = AVal ∨ 𝑚.(mbase).(mval) = DVal → map_msg 𝑚 = 𝑚.
  Proof. destruct 𝑚 as [l t [[] r]]; naive_solver. Qed.

  Lemma map_msgs_mark (𝑚s : list message) :
    (∀ (n : nat) 𝑚, 𝑚s !! n = Some 𝑚 →
      𝑚.(mbase).(mval) = AVal ∨ 𝑚.(mbase).(mval) = DVal) →
    map_msg <$> 𝑚s = 𝑚s.
  Proof.
    intros MARK. apply list_eq=> i. rewrite list_lookup_fmap.
    destruct (𝑚s !! i) as [𝑚|] eqn:Eq; [|done]. simpl. f_equal.
    apply map_msg_mark. by eapply MARK.
  Qed.

  (** ** Lookups *)

  Lemma map_mem_lookup M l t : map_mem M !! (l, t) = map_bmsg <$> M !! (l, t).
  Proof. by rewrite /map_mem lookup_fmap. Qed.

  Lemma map_mem_lookup_Some M l t m' :
    map_mem M !! (l, t) = Some m' → ∃ m, M !! (l, t) = Some m ∧ map_bmsg m = m'.
  Proof.
    rewrite map_mem_lookup. destruct (M !! (l, t)); naive_solver.
  Qed.

  Lemma map_mem_is_Some M l t : is_Some (map_mem M !! (l, t)) ↔ is_Some (M !! (l, t)).
  Proof. by rewrite map_mem_lookup fmap_is_Some. Qed.

  Lemma map_mem_cell M l : map_mem M !!c l = map_bmsg <$> (M !!c l).
  Proof.
    apply map_eq=> t. by rewrite lookup_fmap -!memory_lookup_cell map_mem_lookup.
  Qed.

  Lemma map_mem_cell_empty M l : map_mem M !!c l = ∅ ↔ M !!c l = ∅.
  Proof. rewrite map_mem_cell. apply fmap_empty_iff. Qed.

  Lemma map_mem_elem_of_dom M l : l ∈ dom (map_mem M) ↔ l ∈ dom M.
  Proof. by rewrite !memory_loc_elem_of_dom map_mem_cell_empty. Qed.

  Lemma map_mem_dom M : dom (map_mem M) = dom M.
  Proof. apply set_eq=> l. apply map_mem_elem_of_dom. Qed.

  Lemma gmap_top_map R `{∀ x y, Decision (R x y)} `{!PartialOrder R} `{!Total R}
      (C : cell) :
    gmap_top R (map_bmsg <$> C) = (λ tm, (tm.1, map_bmsg tm.2)) <$> gmap_top R C.
  Proof.
    rewrite /gmap_top dom_fmap_L. destruct (merge_sort R _) as [|t ?]; [done|].
    rewrite lookup_fmap. by destruct (C !! t).
  Qed.

  Lemma cell_deallocated_map (C : cell) :
    cell_deallocated (map_bmsg <$> C) ↔ cell_deallocated C.
  Proof.
    rewrite /cell_deallocated /cell_max gmap_top_map.
    destruct (gmap_top _ C) as [[t m]|]; [|done]. apply map_mval_DVal.
  Qed.

  Lemma map_mem_deallocated M : mem_deallocated (map_mem M) = mem_deallocated M.
  Proof.
    apply set_eq=> l. rewrite /mem_deallocated !elem_of_filter map_mem_cell.
    by rewrite cell_deallocated_map map_mem_elem_of_dom.
  Qed.

  Lemma map_mem_insert M l (C : cell) :
    map_mem (<[l := C]> M) = <[l := map_bmsg <$> C]> (map_mem M).
  Proof.
    apply (map_eq (M := gmap (loc * time)))=> [[l' t]].
    rewrite map_mem_lookup !memory_lookup_cell.
    destruct (decide (l = l')) as [<-|NE].
    - by rewrite !memory_cell_lookup_insert lookup_fmap.
    - rewrite !memory_cell_lookup_insert_ne //.
      by rewrite -!memory_lookup_cell map_mem_lookup.
  Qed.

  Lemma map_mem_closed_view (V : view) M : V ∈ map_mem M ↔ V ∈ M.
  Proof.
    split; intros HV l t Ht; destruct (HV l t Ht) as (m & t' & Le & Eq).
    - apply map_mem_lookup_Some in Eq as (m0 & Eq & _). eauto.
    - exists (map_bmsg m), t'. by rewrite map_mem_lookup Eq.
  Qed.

  Lemma map_mem_closed_opt (oV : option view) M : oV ∈ map_mem M ↔ oV ∈ M.
  Proof. destruct oV; [apply map_mem_closed_view|done]. Qed.

  Lemma map_msg_elem_of 𝑚 M : 𝑚 ∈ M → map_msg 𝑚 ∈ map_mem M.
  Proof. rewrite /elem_of /message_ElemOf /= map_mem_lookup. by intros ->. Qed.

  Lemma map_msg_elem_of_inv 𝑚' M :
    𝑚' ∈ map_mem M → ∃ 𝑚, 𝑚 ∈ M ∧ map_msg 𝑚 = 𝑚'.
  Proof.
    destruct 𝑚' as [l t m']. rewrite /elem_of /message_ElemOf /=.
    intros (m & Eq & <-)%map_mem_lookup_Some. by exists (mkMsg l t m).
  Qed.

  Lemma map_mem_allocated l M : allocated l (map_mem M) ↔ allocated l M.
  Proof.
    split.
    - intros AL t m Eq. specialize (AL t (map_bmsg m)).
      rewrite map_mem_lookup Eq /= map_mval_DVal in AL. by apply AL.
    - intros AL t m' (m & Eq & <-)%map_mem_lookup_Some.
      rewrite /= map_mval_DVal. by apply (AL t).
  Qed.

  (** ** Adding messages *)

  Lemma cell_addins_map t m (C C' : cell) :
    cell_addins t m C C' →
    cell_addins t (map_bmsg m) (map_bmsg <$> C) (map_bmsg <$> C').
  Proof. intros [DISJ]. rewrite fmap_insert. constructor. by rewrite lookup_fmap DISJ. Qed.

  Lemma cell_addins_unmap t m (C C'' : cell) :
    cell_addins t (map_bmsg m) (map_bmsg <$> C) C'' →
    ∃ C', cell_addins t m C C' ∧ map_bmsg <$> C' = C''.
  Proof.
    inversion 1 as [DISJ]. exists (<[t := m]> C). split.
    - constructor. rewrite lookup_fmap in DISJ. by destruct (C !! t).
    - by rewrite fmap_insert.
  Qed.

  Lemma memory_addins_map 𝑚 M M' :
    memory_addins 𝑚 M M' → memory_addins (map_msg 𝑚) (map_mem M) (map_mem M').
  Proof.
    intros [? C' ADD]. rewrite map_mem_insert.
    change (mloc 𝑚) with (mloc (map_msg 𝑚)). constructor.
    rewrite /= map_mem_cell. by apply cell_addins_map.
  Qed.

  Lemma memory_addins_unmap 𝑚 M M'' :
    memory_addins (map_msg 𝑚) (map_mem M) M'' →
    ∃ M', memory_addins 𝑚 M M' ∧ map_mem M' = M''.
  Proof.
    inversion 1 as [? C'' ADD]; subst. simpl in ADD. rewrite map_mem_cell in ADD.
    apply cell_addins_unmap in ADD as (C' & ADD & <-).
    exists (<[mloc 𝑚 := C']> M). split; [by constructor|]. by rewrite map_mem_insert.
  Qed.

  Lemma memory_write_map M 𝑚 M' :
    memory_write M 𝑚 M' → memory_write (map_mem M) (map_msg 𝑚) (map_mem M').
  Proof.
    intros [MEM WF CL ISV AL LALL]. constructor.
    - by apply memory_addins_map.
    - exact WF.
    - by apply map_mem_closed_opt.
    - by apply map_mval_isval.
    - by apply map_mem_allocated.
    - destruct LALL as (t' & IS & Le). exists t'. by rewrite /= map_mem_is_Some.
  Qed.

  Lemma memory_write_unmap M 𝑚 M'' :
    memory_write (map_mem M) (map_msg 𝑚) M'' →
    ∃ M', memory_write M 𝑚 M' ∧ map_mem M' = M''.
  Proof.
    intros [MEM WF CL ISV AL LALL].
    apply memory_addins_unmap in MEM as (M' & MEM & <-).
    exists M'. split; [|done]. constructor; [done|exact WF|..].
    - move: CL. by rewrite map_mem_closed_opt.
    - move: ISV. by rewrite map_mval_isval.
    - move: AL. by rewrite map_mem_allocated.
    - destruct LALL as (t' & IS & Le). exists t'. by rewrite -map_mem_is_Some.
  Qed.

  Lemma mem_list_addins_map 𝑚s M M' :
    mem_list_addins 𝑚s M M' →
    mem_list_addins (map_msg <$> 𝑚s) (map_mem M) (map_mem M').
  Proof.
    induction 1 as [|𝑚 𝑚s M1 M2 M3 NEXT IH ADD WF CL]; [constructor|].
    econstructor; [exact IH|by apply memory_addins_map|exact WF|].
    by apply map_mem_closed_opt.
  Qed.

  Lemma mem_list_addins_unmap 𝑚s M M'' :
    mem_list_addins (map_msg <$> 𝑚s) (map_mem M) M'' →
    ∃ M', mem_list_addins 𝑚s M M' ∧ map_mem M' = M''.
  Proof.
    revert M''. induction 𝑚s as [|𝑚 𝑚s IH]; intros M'' ADD; simpl in ADD.
    - inversion ADD; subst. exists M. split; [constructor|done].
    - inversion ADD as [|? ? ? M2 ? NEXT ADD' WF CL]; subst.
      destruct (IH _ NEXT) as (M2' & ADD2 & <-).
      apply memory_addins_unmap in ADD' as (M3 & ADD3 & <-).
      exists M3. split; [|done]. econstructor; [exact ADD2|exact ADD3|exact WF|].
      move: CL. by rewrite map_mem_closed_opt.
  Qed.

  (** ** Allocation and free *)

  Lemma map_mem_alloc M n l : alloc (map_mem M) n l ↔ alloc M n l.
  Proof.
    split; intros [? MAX]; constructor; [done| |done|]; intros n' IN;
      apply (MAX n'); revert IN; by rewrite map_mem_elem_of_dom.
  Qed.

  Lemma map_mem_dealloc M n l : dealloc (map_mem M) n l ↔ dealloc M n l.
  Proof.
    have EqD : ∀ l', l' ∈ dom (map_mem M) ∖ state_dealloc (map_mem M) ↔
                     l' ∈ dom M ∖ state_dealloc M.
    { intros l'. rewrite !elem_of_difference map_mem_elem_of_dom.
      by rewrite /state_dealloc /= map_mem_deallocated. }
    split; intros [? ALLOC SIZE]; constructor; try done.
    - intros n' Lt. apply EqD. by apply ALLOC.
    - intros n'. rewrite -SIZE. by rewrite map_mem_elem_of_dom.
    - intros n' Lt. apply EqD. by apply ALLOC.
    - intros n'. rewrite -SIZE. by rewrite map_mem_elem_of_dom.
  Qed.

  Lemma memory_alloc_marks n l 𝑚s M M' :
    memory_alloc n l 𝑚s M M' → map_msg <$> 𝑚s = 𝑚s.
  Proof.
    intros [_ AMES _ _]. apply map_msgs_mark. intros n' 𝑚 Eq. left. by apply AMES in Eq as (_ & ? & _).
  Qed.

  Lemma memory_dealloc_marks n l 𝑚s M M' :
    memory_dealloc n l 𝑚s M M' → map_msg <$> 𝑚s = 𝑚s.
  Proof.
    intros [_ DMES _ _]. apply map_msgs_mark. intros n' 𝑚 Eq. right. by apply DMES in Eq as (_ & ? & _).
  Qed.

  Lemma memory_alloc_map n l 𝑚s M M' :
    memory_alloc n l 𝑚s M M' → memory_alloc n l 𝑚s (map_mem M) (map_mem M').
  Proof.
    intros ALL. have FIX := memory_alloc_marks _ _ _ _ _ ALL.
    destruct ALL as [LEN AMES ADD ALLOC]. constructor; [done|done| |].
    - rewrite -FIX. by apply mem_list_addins_map.
    - by apply map_mem_alloc.
  Qed.

  Lemma memory_alloc_unmap n l 𝑚s M M'' :
    memory_alloc n l 𝑚s (map_mem M) M'' →
    ∃ M', memory_alloc n l 𝑚s M M' ∧ map_mem M' = M''.
  Proof.
    intros ALL. have FIX := memory_alloc_marks _ _ _ _ _ ALL.
    destruct ALL as [LEN AMES ADD ALLOC]. rewrite -{1}FIX in ADD.
    apply mem_list_addins_unmap in ADD as (M' & ADD & <-).
    exists M'. split; [|done]. constructor; [done|done|done|].
    move: ALLOC. by rewrite map_mem_alloc.
  Qed.

  Lemma map_mem_dealloc_msgs M (𝑚 : message) :
    ((∀ (t' : time) m', map_mem M !! (𝑚.(mloc), t') = Some m' →
        mval m' ≠ DVal ∧ (t' < 𝑚.(mto))%positive) ∧
      ∃ t', is_Some (map_mem M !! (𝑚.(mloc), t'))) ↔
    ((∀ (t' : time) m', M !! (𝑚.(mloc), t') = Some m' →
        mval m' ≠ DVal ∧ (t' < 𝑚.(mto))%positive) ∧
      ∃ t', is_Some (M !! (𝑚.(mloc), t'))).
  Proof.
    setoid_rewrite map_mem_is_Some. split; intros [H ?]; split; try done.
    - intros t' m' Eq. specialize (H t' (map_bmsg m')).
      rewrite map_mem_lookup Eq /= map_mval_DVal in H. by apply H.
    - intros t' m' (m & Eq & <-)%map_mem_lookup_Some.
      rewrite /= map_mval_DVal. by apply H.
  Qed.

  Lemma memory_dealloc_map n l 𝑚s M M' :
    memory_dealloc n l 𝑚s M M' → memory_dealloc n l 𝑚s (map_mem M) (map_mem M').
  Proof.
    intros ALL. have FIX := memory_dealloc_marks _ _ _ _ _ ALL.
    destruct ALL as [LEN DMES ADD DEALLOC]. constructor; [done| | |].
    - intros n' 𝑚 Eq. destruct (DMES n' 𝑚 Eq) as (? & ? & ? & D1 & D2).
      do 3 (split; [done|]). by apply map_mem_dealloc_msgs.
    - rewrite -FIX. by apply mem_list_addins_map.
    - by apply map_mem_dealloc.
  Qed.

  Lemma memory_dealloc_unmap n l 𝑚s M M'' :
    memory_dealloc n l 𝑚s (map_mem M) M'' →
    ∃ M', memory_dealloc n l 𝑚s M M' ∧ map_mem M' = M''.
  Proof.
    intros ALL. have FIX := memory_dealloc_marks _ _ _ _ _ ALL.
    destruct ALL as [LEN DMES ADD DEALLOC]. rewrite -{1}FIX in ADD.
    apply mem_list_addins_unmap in ADD as (M' & ADD & <-).
    exists M'. split; [|done]. constructor; [done| |done|].
    - intros n' 𝑚 Eq. destruct (DMES n' 𝑚 Eq) as (? & ? & ? & D1 & D2).
      do 3 (split; [done|]). by apply map_mem_dealloc_msgs.
    - move: DEALLOC. by rewrite map_mem_dealloc.
  Qed.

  (** ** The steps of a thread *)

  Lemma read_step_map 𝓥 M tr 𝑚 o 𝓥' :
    read_step 𝓥 M tr 𝑚 o 𝓥' → read_step 𝓥 (map_mem M) tr (map_msg 𝑚) o 𝓥'.
  Proof.
    intros [R IN AL]. constructor; [exact R|by apply map_msg_elem_of|].
    by apply map_mem_allocated.
  Qed.

  Lemma read_step_unmap 𝓥 M tr 𝑚' o 𝓥' :
    read_step 𝓥 (map_mem M) tr 𝑚' o 𝓥' →
    ∃ 𝑚, map_msg 𝑚 = 𝑚' ∧ read_step 𝓥 M tr 𝑚 o 𝓥'.
  Proof.
    intros [R IN AL]. apply map_msg_elem_of_inv in IN as (𝑚 & IN & <-).
    exists 𝑚. split; [done|]. constructor; [exact R|done|].
    move: AL. by rewrite map_mem_allocated.
  Qed.

  Lemma write_step_map 𝓥 M 𝑚 o V 𝓥' M' :
    write_step 𝓥 M 𝑚 o V 𝓥' M' →
    write_step 𝓥 (map_mem M) (map_msg 𝑚) o V 𝓥' (map_mem M').
  Proof. intros [W WH]. constructor; [by apply memory_write_map|exact WH]. Qed.

  Lemma write_step_unmap 𝓥 M 𝑚 o V 𝓥' M'' :
    write_step 𝓥 (map_mem M) (map_msg 𝑚) o V 𝓥' M'' →
    ∃ M', write_step 𝓥 M 𝑚 o V 𝓥' M' ∧ map_mem M' = M''.
  Proof.
    intros [W WH]. apply memory_write_unmap in W as (M' & W & <-).
    exists M'. split; [by constructor|done].
  Qed.

  (** A step of memory, mapped. *)
  Lemma machine_step_map 𝓥 M 𝓢 evt ot 𝑚s 𝓥' M' 𝓢' :
    lbl_machine_step 𝓥 M 𝓢 evt ot 𝑚s 𝓥' M' 𝓢' →
    lbl_machine_step 𝓥 (map_mem M) 𝓢 (map_event evt) ot (map_msg <$> 𝑚s) 𝓥'
                     (map_mem M') 𝓢'.
  Proof.
    destruct 1 as [l n 𝓥2 M2 𝑚s [? ? ALL VALL]|l n 𝑚s 𝓥2 M2 DEALLOC
      |𝑚 o 𝓥2 𝓝2 tr READ|𝑚 o 𝓥2 M2 v ISVAL WRITE
      |𝑚1 𝑚2 or ow 𝓥2 𝓥3 M3 tr v1 v2 ISV1 ISV2 ADJ SAME READ WRITE
      |𝓥2 FACQ|𝓥2 FREL|𝓥2 𝓢2 FSC]; simpl.
    - rewrite (memory_alloc_marks _ _ _ _ _ ALL). constructor. constructor; [|done].
      by apply memory_alloc_map.
    - inversion DEALLOC as [? ? ? ALL VALL]; subst.
      rewrite (memory_dealloc_marks _ _ _ _ _ ALL). constructor. constructor; [|done].
      by apply memory_dealloc_map.
    - apply (PStepR _ _ _ (map_msg 𝑚) _ _ 𝓝2). by apply read_step_map.
    - apply (PStepW _ _ _ (map_msg 𝑚) _ _ _ (f v)); [by rewrite /= ISVAL|].
      by apply write_step_map.
    - apply (PStepU _ _ _ (map_msg 𝑚1) (map_msg 𝑚2) _ _ 𝓥2 _ _ _ (f v1) (f v2));
        [by rewrite /= ISV1|by rewrite /= ISV2|done|done|by apply read_step_map|].
      by apply write_step_map.
    - by constructor.
    - by constructor.
    - by constructor.
  Qed.

  (** A step of memory from the mapped memory is the map of a step, whose
      write is any word [w] the map takes to the word written. *)
  Lemma machine_step_unmap 𝓥 M 𝓢 evt' ot 𝑚s' 𝓥' M'' 𝓢' (w : val) :
    lbl_machine_step 𝓥 (map_mem M) 𝓢 evt' ot 𝑚s' 𝓥' M'' 𝓢' →
    (∀ v', written evt' = Some v' → v' = f w) →
    ∃ evt 𝑚s M', map_event evt = evt' ∧ (∀ v, written evt = Some v → v = w) ∧
      map_msg <$> 𝑚s = 𝑚s' ∧ map_mem M' = M'' ∧
      lbl_machine_step 𝓥 M 𝓢 evt ot 𝑚s 𝓥' M' 𝓢'.
  Proof.
    destruct 1 as [l n 𝓥2 M2 𝑚s [? ? ALL VALL]|l n 𝑚s 𝓥2 M2 DEALLOC
      |𝑚' o 𝓥2 𝓝2 tr READ|𝑚' o 𝓥2 M2 v' ISVAL WRITE
      |𝑚1' 𝑚2' or ow 𝓥2 𝓥3 M3 tr v1' v2' ISV1 ISV2 ADJ SAME READ WRITE
      |𝓥2 FACQ|𝓥2 FREL|𝓥2 𝓢2 FSC]; simpl; intros HW.
    - have FIX := memory_alloc_marks _ _ _ _ _ ALL.
      apply memory_alloc_unmap in ALL as (M' & ALL & <-).
      exists (event.Alloc l n), 𝑚s, M'. do 4 (split; [done|]).
      constructor. by constructor.
    - inversion DEALLOC as [? ? ? ALL VALL]; subst.
      have FIX := memory_dealloc_marks _ _ _ _ _ ALL.
      apply memory_dealloc_unmap in ALL as (M' & ALL & <-).
      exists (event.Dealloc l n), 𝑚s, M'. do 4 (split; [done|]).
      constructor. by constructor.
    - apply read_step_unmap in READ as (𝑚 & <- & READ).
      exists (event.Read 𝑚.(mloc) 𝑚.(mbase).(mval) o), [], M.
      do 4 (split; [done|]). by apply (PStepR _ _ _ 𝑚 _ _ 𝓝2).
    - have Eqv : v' = f w by apply HW. subst v'.
      destruct 𝑚' as [l t [mv r]]. simpl in *. subst mv.
      set 𝑚 := mkMsg l t (mkBMes (VVal w) r).
      have Eq𝑚 : map_msg 𝑚 = mkMsg l t (mkBMes (VVal (f w)) r) by done.
      rewrite -Eq𝑚 in WRITE. apply write_step_unmap in WRITE as (M' & WRITE & <-).
      exists (event.Write l w o), [𝑚], M'. do 4 (split; [naive_solver|]).
      by apply (PStepW _ _ _ 𝑚 _ _ _ w).
    - have Eqv2 : v2' = f w by apply HW. subst v2'.
      apply read_step_unmap in READ as (𝑚1 & <- & READ).
      simpl in ISV1. apply map_mval_VVal in ISV1 as (v1 & ISV1 & <-).
      destruct 𝑚2' as [l t [mv r]]. simpl in *. subst mv.
      set 𝑚2 := mkMsg l t (mkBMes (VVal w) r).
      have Eq𝑚 : map_msg 𝑚2 = mkMsg l t (mkBMes (VVal (f w)) r) by done.
      rewrite -Eq𝑚 in WRITE. apply write_step_unmap in WRITE as (M' & WRITE & <-).
      exists (event.Update 𝑚1.(mloc) v1 w or ow), [𝑚2], M'.
      do 4 (split; [naive_solver|]).
      by apply (PStepU _ _ _ 𝑚1 𝑚2 _ _ 𝓥2 _ _ _ v1 w).
    - exists (event.Fence AcqRel Relaxed), [], M. do 4 (split; [done|]). by constructor.
    - exists (event.Fence Relaxed AcqRel), [], M. do 4 (split; [done|]). by constructor.
    - exists (event.Fence SeqCst SeqCst), [], M. do 4 (split; [done|]). by constructor.
  Qed.

  (** ** What the step of the machine asks of an event *)

  Lemma map_msgs_mto (P : time → Prop) (𝑚s : list message) :
    (∀ 𝑚, 𝑚 ∈ map_msg <$> 𝑚s → P 𝑚.(mto)) ↔ (∀ 𝑚, 𝑚 ∈ 𝑚s → P 𝑚.(mto)).
  Proof.
    split.
    - intros H 𝑚 IN. apply (H (map_msg 𝑚)). by apply list_elem_of_fmap_2.
    - intros H 𝑚 (𝑚0 & -> & IN)%list_elem_of_fmap. exact (H 𝑚0 IN).
  Qed.

  Lemma sc_pre_map 𝓢 evt 𝓥' 𝑚s :
    sc_pre 𝓢 (map_event evt) 𝓥' (map_msg <$> 𝑚s) ↔ sc_pre 𝓢 evt 𝓥' 𝑚s.
  Proof.
    rewrite /sc_pre. destruct evt as [| | |l v o|l v o|l vr vw or ow| |]; simpl; try done.
    - split; intros H Ho; apply (map_msgs_mto (λ t, 𝓢 !!w l ⊏ Some t)); by apply H.
    - split; intros H Ho; apply (map_msgs_mto (λ t, 𝓢 !!w l ⊏ Some t)); by apply H.
  Qed.

  Lemma sc_write_view_map l 𝑚s 𝓢 :
    sc_write_view l (map_msg <$> 𝑚s) 𝓢 = sc_write_view l 𝑚s 𝓢.
  Proof. induction 𝑚s as [|𝑚 𝑚s IH]; [done|]. by rewrite /= IH. Qed.

  Lemma sc_post_map 𝓢 evt 𝑚s :
    sc_post 𝓢 (map_event evt) (map_msg <$> 𝑚s) = sc_post 𝓢 evt 𝑚s.
  Proof.
    rewrite /sc_post. by destruct evt; simpl; rewrite ?sc_write_view_map.
  Qed.

  Lemma map_mem_msgs_at M l (P : time → Prop) :
    (∀ 𝑚', 𝑚' ∈ map_mem M → 𝑚'.(mloc) = l → P 𝑚'.(mto)) ↔
    (∀ 𝑚', 𝑚' ∈ M → 𝑚'.(mloc) = l → P 𝑚'.(mto)).
  Proof.
    split.
    - intros H 𝑚 IN. apply (H (map_msg 𝑚)). by apply map_msg_elem_of.
    - intros H 𝑚' (𝑚 & IN & <-)%map_msg_elem_of_inv. exact (H 𝑚 IN).
  Qed.

  Lemma drf_pre_read_map l 𝓝 𝓥 M o :
    drf_pre_read l 𝓝 𝓥 (map_mem M) o ↔ drf_pre_read l 𝓝 𝓥 M o.
  Proof.
    assert ((∀ 𝑚' : message, 𝑚' ∈ map_mem M → 𝑚'.(mloc) = l →
               Some 𝑚'.(mto) ⊑ 𝓥.(cur) !!w l) ↔
            (∀ 𝑚' : message, 𝑚' ∈ M → 𝑚'.(mloc) = l →
               Some 𝑚'.(mto) ⊑ 𝓥.(cur) !!w l)) as EQ.
    { exact (map_mem_msgs_at M l (λ t, Some t ⊑ 𝓥.(cur) !!w l)). }
    split; intros [W A]; constructor; try done; case_decide; try done;
      destruct A as [A1 A2]; split; try done.
    - exact (proj1 EQ A1).
    - exact (proj2 EQ A1).
  Qed.

  Lemma drf_pre_write_map l 𝓝 𝓥 M o :
    drf_pre_write l 𝓝 𝓥 (map_mem M) o ↔ drf_pre_write l 𝓝 𝓥 M o.
  Proof.
    assert ((∀ 𝑚' : message, 𝑚' ∈ map_mem M → 𝑚'.(mloc) = l →
               Some 𝑚'.(mto) ⊑ 𝓥.(cur) !!w l) ↔
            (∀ 𝑚' : message, 𝑚' ∈ M → 𝑚'.(mloc) = l →
               Some 𝑚'.(mto) ⊑ 𝓥.(cur) !!w l)) as EQ.
    { exact (map_mem_msgs_at M l (λ t, Some t ⊑ 𝓥.(cur) !!w l)). }
    split; intros [R A W]; constructor; try done; case_decide; try done;
      destruct W as [W1 W2]; split; try done.
    - exact (proj1 EQ W1).
    - exact (proj2 EQ W1).
  Qed.

  Lemma drf_pre_dealloc_map l n 𝓥 M 𝓝 :
    drf_pre_dealloc l n 𝓥 (map_mem M) 𝓝 ↔ drf_pre_dealloc l n 𝓥 M 𝓝.
  Proof.
    have EQ : ∀ n' : nat,
      (∀ 𝑚' : message, 𝑚' ∈ map_mem M → 𝑚'.(mloc) = l >> n' →
         Some 𝑚'.(mto) ⊑ 𝓥.(cur) !!w (l >> n')) ↔
      (∀ 𝑚' : message, 𝑚' ∈ M → 𝑚'.(mloc) = l >> n' →
         Some 𝑚'.(mto) ⊑ 𝓥.(cur) !!w (l >> n')).
    { intros n'.
      exact (map_mem_msgs_at M (l >> n') (λ t, Some t ⊑ 𝓥.(cur) !!w (l >> n'))). }
    split; intros [W A]; constructor; try done; intros n' Lt.
    - exact (proj1 (EQ n') (W n' Lt)).
    - exact (proj2 (EQ n') (W n' Lt)).
  Qed.

  Lemma drf_pre_map 𝓝 𝓥 M evt :
    drf_pre 𝓝 𝓥 (map_mem M) (map_event evt) ↔ drf_pre 𝓝 𝓥 M evt.
  Proof.
    split.
    - destruct evt; simpl; inversion 1; subst; constructor; try done;
        first [by apply (drf_pre_read_map _ _ _ M)|by apply (drf_pre_write_map _ _ _ M)
              |by apply (drf_pre_dealloc_map _ _ _ M)].
    - destruct 1; simpl; constructor; try done;
        first [by apply (drf_pre_read_map _ _ _ M)|by apply (drf_pre_write_map _ _ _ M)
              |by apply (drf_pre_dealloc_map _ _ _ M)].
  Qed.

  Lemma alloc_new_na_map 𝓝 𝑚s : alloc_new_na 𝓝 (map_msg <$> 𝑚s) = alloc_new_na 𝓝 𝑚s.
  Proof. induction 𝑚s as [|𝑚 𝑚s IH]; [done|]. by rewrite /= IH. Qed.

  Lemma drf_post_map 𝓝 evt ot 𝑚s 𝓝' :
    drf_post 𝓝 (map_event evt) ot (map_msg <$> 𝑚s) 𝓝' ↔ drf_post 𝓝 evt ot 𝑚s 𝓝'.
  Proof.
    split.
    - destruct evt as [|l n|l n|l v o|l v o|l vr vw or ow|o1 o2|]; simpl;
        inversion 1; subst.
      + rewrite alloc_new_na_map. constructor.
      + rewrite alloc_new_na_map. constructor.
      + destruct 𝑚s; simplify_eq/=. by constructor.
      + destruct 𝑚s as [|𝑚1 [|]]; simplify_eq/=. by apply (DRFPostW _ 𝑚1).
      + destruct 𝑚s as [|𝑚1 [|]]; simplify_eq/=. by apply (DRFPostU _ 𝑚1).
      + destruct 𝑚s; simplify_eq/=. constructor.
    - destruct 1 as [𝑚 v o 𝓝'|l tr o v 𝓝'|𝑚 or ow tr vr vw 𝓝'|l n 𝑚s|l n 𝑚s|o1 o2];
        simpl.
      + by apply (DRFPostW _ (map_msg 𝑚)).
      + by constructor.
      + by apply (DRFPostU _ (map_msg 𝑚)).
      + rewrite -(alloc_new_na_map 𝓝 𝑚s). constructor.
      + rewrite -(alloc_new_na_map 𝓝 𝑚s). constructor.
      + constructor.
  Qed.

  (** ** What an expression reads of the memory *)

  Lemma map_mem_unalloc M l :
    (map_mem M !!c l = ∅ ∨ cell_deallocated (map_mem M !!c l)) ↔
    (M !!c l = ∅ ∨ cell_deallocated (M !!c l)).
  Proof. by rewrite map_mem_cell_empty map_mem_cell cell_deallocated_map. Qed.

  (* A comparison reads the memory to tell whether an address is live. *)
  Lemma lit_eq_map M l1 l2 : lit_eq (map_mem M) l1 l2 ↔ lit_eq M l1 l2.
  Proof.
    have U := map_mem_unalloc M.
    split; inversion 1; subst;
      [constructor|constructor|constructor
      |apply LocUnallocL; by apply U|apply LocUnallocR; by apply U
      |constructor|constructor|constructor
      |apply LocUnallocL; by apply U|apply LocUnallocR; by apply U].
  Qed.

  Lemma bin_op_eval_map M op l1 l2 l' :
    bin_op_eval (map_mem M) op l1 l2 l' ↔ bin_op_eval M op l1 l2 l'.
  Proof. split; destruct 1; econstructor; try done; by apply (lit_eq_map M). Qed.

  Lemma alloc_fits_map M l a n : alloc_fits (map_mem M) l a n ↔ alloc_fits M l a n.
  Proof.
    rewrite /alloc_fits. setoid_rewrite map_mem_elem_of_dom.
    setoid_rewrite map_mem_cell. by setoid_rewrite cell_deallocated_map.
  Qed.

  Lemma live_map M l : live (map_mem M) l ↔ live M l.
  Proof. by rewrite /live map_mem_cell_empty map_mem_cell cell_deallocated_map. Qed.

  Lemma numbers_inv_map M : numbers_inv (map_mem M) ↔ numbers_inv M.
  Proof. rewrite /numbers_inv. by setoid_rewrite live_map. Qed.
  (** ** Several steps of memory in one step of the language *)

  Lemma written_map evt : written (map_event evt) = f <$> written evt.
  Proof. by destruct evt. Qed.

  Lemma mem_event_step_map σ 𝓥 evt σ1 𝓥1 :
    mem_event_step σ 𝓥 evt σ1 𝓥1 →
    mem_event_step (map_global σ) 𝓥 (map_event evt) (map_global σ1) 𝓥1.
  Proof.
    destruct 1 as [ot 𝑚s 𝓥' M' 𝓢' 𝓝' PStep SCPre DRFPost DRFPre].
    rewrite /map_global /= -(sc_post_map 𝓢' evt 𝑚s).
    econstructor.
    - by apply machine_step_map.
    - by apply sc_pre_map.
    - by apply drf_post_map.
    - by apply drf_pre_map.
  Qed.

  (** Back, where the word the step writes is given. *)
  Lemma mem_event_step_unmap σ 𝓥 evt' σ1' 𝓥1 (w : val) :
    mem_event_step (map_global σ) 𝓥 evt' σ1' 𝓥1 →
    (∀ v', written evt' = Some v' → v' = f w) →
    ∃ evt σ1, map_event evt = evt' ∧ (∀ v, written evt = Some v → v = w) ∧
      map_global σ1 = σ1' ∧ mem_event_step σ 𝓥 evt σ1 𝓥1.
  Proof.
    destruct 1 as [ot 𝑚s' 𝓥' M'' 𝓢' 𝓝' PStep SCPre DRFPost DRFPre]. intros HW.
    simpl in *.
    destruct (machine_step_unmap _ _ _ _ _ _ _ _ _ w PStep HW)
      as (evt & 𝑚s & M' & <- & Hw & <- & <- & P).
    exists evt, (mkGB (sc_post 𝓢' evt 𝑚s) 𝓝' M'). split_and!; [done|done| |].
    - by rewrite /map_global /= sc_post_map.
    - econstructor; [exact P| | |].
      + exact (proj1 (sc_pre_map _ _ _ _) SCPre).
      + exact (proj1 (drf_post_map _ _ _ _ _) DRFPost).
      + exact (proj1 (drf_pre_map _ _ _ _) DRFPre).
  Qed.

  Lemma mem_steps_map l σ 𝓥 evts ts σ' 𝓥' :
    mem_steps l σ 𝓥 evts ts σ' 𝓥' →
    mem_steps l (map_global σ) 𝓥 (map_event <$> evts) ts (map_global σ') 𝓥'.
  Proof.
    induction 1 as [|??????????? ES Ht _ IH]; simpl; [constructor|].
    econstructor; [by apply mem_event_step_map|done|exact IH].
  Qed.

  (** Back, where each word written is its own image. *)
  Lemma mem_steps_unmap l σ 𝓥 evts' ts σ2' 𝓥2 :
    mem_steps l (map_global σ) 𝓥 evts' ts σ2' 𝓥2 →
    Forall (λ e', ∀ v', written e' = Some v' → f v' = v') evts' →
    ∃ evts σ2, map_event <$> evts = evts' ∧
      Forall2 (λ e e', written e = written e') evts evts' ∧
      map_global σ2 = σ2' ∧ mem_steps l σ 𝓥 evts ts σ2 𝓥2.
  Proof.
    intros S. remember (map_global σ) as σm eqn:Eσ. revert σ Eσ.
    induction S as [l σm 𝓥|l σm 𝓥 evt' evts' t ts σ1' 𝓥1 σ2' 𝓥2 ES Ht S IH];
      intros σ -> HF.
    { exists [], σ. split_and!; [done|constructor|done|constructor]. }
    apply Forall_cons in HF as [Hw HF].
    set w := default (LitV LitPoison) (written evt').
    destruct (mem_event_step_unmap σ 𝓥 evt' σ1' 𝓥1 w ES) as (evt & σ1 & <- & Hw' & <- & ES').
    { intros v' Hv'. rewrite /w Hv' /=. symmetry. by apply Hw. }
    destruct (IH σ1 eq_refl HF) as (evts & σ2 & <- & Hws & <- & S').
    exists (evt :: evts), σ2. split_and!; [done| |done|by econstructor].
    constructor; [|done].
    have Wm : ∀ e, written (map_event e) = f <$> written e by intros [].
    rewrite Wm. destruct (written evt) as [v|] eqn:E; [|done]. simpl.
    have Hv := Hw' v eq_refl. rewrite /w Wm E /= in Hv. by rewrite -Hv.
  Qed.

  Lemma cells_agree_map M l tms r : cells_agree (map_mem M) l tms r ↔ cells_agree M l tms r.
  Proof.
    have LS : ∀ l t, last_stamp (map_mem M !!c l) t ↔ last_stamp (M !!c l) t.
    { intros l' t. rewrite /last_stamp map_mem_cell.
      setoid_rewrite lookup_fmap. setoid_rewrite fmap_is_Some. done. }
    have HW : ∀ l z, has_write (map_mem M !!c l) z ↔ has_write (M !!c l) z.
    { intros l' z. rewrite /has_write map_mem_cell.
      setoid_rewrite lookup_fmap. setoid_rewrite fmap_is_Some. done. }
    rewrite /cells_agree. setoid_rewrite LS. setoid_rewrite HW. done.
  Qed.
End map.
