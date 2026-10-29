(** The effects of [std/effects.lus]: [puts], [exit], [fork_host] and
    [join_host].

    [Host] has no reading. The model keeps no state of the host, so it is
    any proposition, and each lemma holds whatever it is. [open_heap] and
    [close_heap] are in [heap.v].

    [fork_host] gives a thread or a task a [Host] of its own, and
    [join_host] takes it back. With no reading of [Host] there is no trace
    to order, so what is left of each is a move of the [Host]: [fork_host]
    makes the child's from nothing, as [spawn_spec] of [threads/spawn.v]
    makes the [Host] of a new thread, and [join_host] gives it up. The
    child is a token, so the program joins it once; the model owes nothing
    for the trace the joiner then holds.

    The machine has no output. What [puts] does to memory is to read the
    bytes of its string up to the zero byte, so it is that loop, and its
    lemma says that no read of it is stuck.

    [exit] ends the process. The machine has no step that ends every
    thread, so [exit] is a loop that takes no step of memory and never
    ends. What it gives is an [Exited], a type of no constructor, which
    holds of no state: [False]. A loop that never ends gives it. A run of the program in which the process ends at [exit] is the
    beginning of a run of this machine in which the thread loops there,
    and safety is a fact of every beginning of a run: no thread of it is
    stuck. So what the model proves safe with this [exit] is safe with
    the one of the system.

    A string literal is static data: its bytes, and the zero after them,
    are in cells that the loader fills before the first step, and that no
    step writes or frees. The checker gives it [Frozen(literal, bytes)]
    with nothing written ([lang.md] 2.11, 4.6). [str_frozen] is that fact,
    and [literal_spec] makes it from the cells that the loader fills: an
    allocation and the stores of the bytes, then [freeze] at [Str]. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode invariants new_delete.
From luminus Require Import machine.
From iris.prelude Require Import options.

(** [Str]: the bytes of a string, with no zero among them. The zero that
    ends it is not in the value: it is where the string ends. *)
Definition str : Type := list Z.

Definition str_bytes (s : str) : Prop := Forall (λ z, 0 < z < 256)%Z s.

(** [puts]: the loads of the bytes from [text], up to the zero byte. *)
Definition puts : val :=
  rec: "puts" ["text"] :=
    if: !"text" = #0 then #☠ else "puts" ["text" +ₗ #1].

(** [exit]: the end of the process, read as a loop that never ends. *)
Definition exit : val :=
  rec: "exit" ["status"] := "exit" ["status"].

Section effects.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (Host : vProp) (l : loc) (q : Qp) (s : str).

  (** [Access(text, bytes, part)] at [Str]: the cells of the bytes of the
      string and of the zero after it, at the part [part]. [Str] has no
      size, so it is no [type] of [types.v], and this is its access. *)
  Definition str_access l (s : str) q : vProp :=
    ⌜str_bytes s⌝ ∗ cells l q ((λ z : Z, #z) <$> s ++ [0%Z]).

  (** [puts]: the [Host] and an access to the string at any part, both
      given back. *)
  Lemma puts_spec Host tid E l s q :
    ↑histN ⊆ E →
    {{{ Host ∗ str_access l s q }}} puts [ #l ] @ tid; E
    {{{ RET #☠; Host ∗ str_access l s q }}}.
  Proof.
    iIntros (? Φ) "[Hh [%Hs Hc]] Post".
    iInduction s as [|z s IH] forall (l Hs); simpl.
    - rewrite cells_singleton. wp_rec. wp_bind (!_)%E.
      iApply (load_spec with "Hc"); [done|]. iIntros "!> Hc". wp_op.
      wp_if. iApply "Post".
      iFrame "Hh". iSplit; [done|]. by rewrite cells_singleton.
    - apply Forall_cons in Hs as [Hz Hs].
      rewrite cells_cons. iDestruct "Hc" as "[Hz Hc]".
      wp_rec. wp_bind (!_)%E.
      iApply (load_spec with "Hz"); [done|]. iIntros "!> Hz". wp_op.
      rewrite bool_decide_false; [|lia]. wp_if. wp_op.
      iApply ("IH" with "[//] Hh Hc"). iIntros "!> [Hh [_ Hc]]".
      iApply "Post". iFrame "Hh". iSplit; [iPureIntro; by constructor|].
      rewrite cells_cons. iFrame.
  Qed.

  (** [exit]: the [Host] and a status, and an [Exited], which is [False]:
      it never returns. *)
  Lemma exit_spec Host tid E (status : Z) :
    {{{ Host }}} exit [ #status ] @ tid; E {{{ RET #☠; False }}}.
  Proof.
    iIntros (Φ) "Hh Post". iLöb as "IH". wp_rec. iApply ("IH" with "Hh Post").
  Qed.

  (** [fork_host]: the [Host] comes back, and a second one is made for the
      child. A [Host] is made from nothing, so the lemma holds for any
      reading that holds with no premise, as [spawn_spec] asks. *)
  Lemma fork_host Host : (⊢ Host) → Host ⊢ Host ∗ Host.
  Proof. iIntros (HHost) "$". iApply HHost. Qed.

  (** [join_host]: the child's [Host] is given up, and the joiner's comes
      back. It holds whatever [Host] is. *)
  Lemma join_host Host : Host ∗ Host ⊢ Host.
  Proof. by iIntros "[$ _]". Qed.

  (** ** The [Frozen] of a string literal *)

  (** An access at [Str] is cut and joined by part. *)
  Lemma str_access_split l s p q :
    str_access l s (p + q) ⊣⊢ str_access l s p ∗ str_access l s q.
  Proof.
    rewrite /str_access. iSplit.
    - iIntros "[%Hs [H1 H2]]". by iFrame.
    - iIntros "[[%Hs H1] [_ H2]]". iSplit; [done|]. by iCombine "H1 H2" as "H".
  Qed.

  (** Two accesses at [Str] at one address hold one string: each ends at
      the first zero, and no byte of a string is zero. *)
  Lemma str_access_agree l s1 s2 q1 q2 :
    str_access l s1 q1 -∗ str_access l s2 q2 -∗ ⌜s1 = s2⌝.
  Proof.
    rewrite /str_access. iIntros "[%H1 C1] [%H2 C2]".
    iInduction s1 as [|z1 s1 IH] forall (l s2 H1 H2);
      destruct s2 as [|z2 s2]; simpl; rewrite !cells_cons;
      iDestruct "C1" as "[c1 C1]"; iDestruct "C2" as "[c2 C2]";
      iDestruct (cell_agree with "c1 c2") as %Heq.
    - done.
    - apply Forall_cons in H2 as [? _]. simplify_eq. lia.
    - apply Forall_cons in H1 as [? _]. simplify_eq. lia.
    - apply Forall_cons in H1 as [_ H1]. apply Forall_cons in H2 as [_ H2].
      simplify_eq. by iDestruct ("IH" $! _ s2 H1 H2 with "C1 C2") as %->.
  Qed.

  (** Where two accesses at [Str] are at one address, the two parts sum to
      at most 1: the zero that ends the string is a cell. *)
  Lemma str_access_bounded l s1 s2 q1 q2 :
    str_access l s1 q1 -∗ str_access l s2 q2 -∗ ⌜(q1 + q2 ≤ 1)%Qp⌝.
  Proof.
    rewrite /str_access. iIntros "[_ C1] [_ C2]".
    destruct s1 as [|z1 s1], s2 as [|z2 s2]; simpl; rewrite !cells_cons;
      iDestruct "C1" as "[c1 _]"; iDestruct "C2" as "[c2 _]";
      iApply (cell_bounded_2 with "c1 c2").
  Qed.

  (** [Frozen(at, bytes)] at [Str]: the access is kept in an invariant, at
      the view of the thread that froze it, as [frozen] of [frozen.v] keeps
      the access to a cell of a type. *)
  Definition str_frozen l (s : str) : vProp :=
    ∃ V, ⊒V ∗ inv memN (∃ q, @{V} str_access l s q).

  Global Instance str_frozen_persistent l s : Persistent (str_frozen l s).
  Proof. apply _. Qed.

  (** [freeze] at [Str]. *)
  Lemma str_freeze E l s q : str_access l s q ⊢ |={E}=> str_frozen l s.
  Proof.
    iIntros "H". iDestruct (view_at_intro with "H") as (V) "[#HV H]".
    iMod (inv_alloc memN E (∃ q, @{V} str_access l s q) with "[H]") as "#Hinv".
    { iNext. by iExists q. }
    iModIntro. iExists V. by iFrame "#".
  Qed.

  (** [thaw] at [Str]: some part of the access, which [puts] reads. *)
  Lemma str_thaw E l s :
    ↑memN ⊆ E → str_frozen l s ⊢ |={E}=> ∃ q, str_access l s q.
  Proof.
    iIntros (?) "(%V & #HV & #Hinv)".
    iMod (inv_acc_timeless with "Hinv") as "[(%q & H) Hclose]"; [done|].
    rewrite -(Qp.div_2 q) str_access_split view_at_sep.
    iDestruct "H" as "[H1 H2]".
    iMod ("Hclose" with "[H1]") as "_"; [by iExists _|].
    iModIntro. iExists (q / 2)%Qp. iApply (view_at_elim with "HV H2").
  Qed.

  (** [below_frozen] at [Str]: where a literal is frozen, every part held
      of it is below 1 and holds its bytes. So no step writes or frees
      it: a store and a free ask the whole cell. *)
  Lemma str_below_frozen E l s s' q :
    ↑memN ⊆ E →
    str_frozen l s -∗ str_access l s' q ={E}=∗
    str_access l s' q ∗ ⌜(q < 1)%Qp⌝ ∗ ⌜s' = s⌝.
  Proof.
    iIntros (?) "(%V & #HV & #Hinv) H".
    iMod (inv_acc_timeless with "Hinv") as "[(%q0 & H0) Hclose]"; [done|].
    iAssert ⌜(q0 + q ≤ 1)%Qp ∧ s' = s⌝%I as %[Hq ->].
    { iDestruct (view_at_elim with "HV H0") as "H0".
      iDestruct (str_access_bounded with "H0 H") as %?.
      by iDestruct (str_access_agree with "H H0") as %->. }
    iMod ("Hclose" with "[H0]") as "_"; [by iExists _|].
    iModIntro. iFrame. iPureIntro. split; [|done].
    eapply Qp.lt_le_trans; [|exact Hq]. apply Qp.lt_add_r.
  Qed.

  (** A string literal: the loader allocates the cells of its bytes and of
      the zero after them, and stores each, before the program runs. What
      is left is [Frozen(literal, bytes)]: no part of the access is held
      by anybody, and none will be whole again. *)
  Lemma literal_spec tid E s Φ :
    ↑histN ⊆ E → str_bytes s →
    (∀ l, str_frozen l s -∗ Φ #l) -∗
    WP new [ #(S (length s)) ] @ tid; E
      {{ v, ∃ l : loc, ⌜v = #l⌝ ∗
              stores tid E l ((λ z : Z, #z) <$> s ++ [0%Z]) (Φ #l) }}.
  Proof.
    iIntros (? Hs) "HΦ". iApply (new_spec with "[//]"); [done|].
    iIntros "!>" (l) "(Hc & _ & _ & _)". iExists l. iSplit; [done|].
    iApply (stores_spec with "Hc"); [done| |..].
    { by rewrite length_replicate length_fmap length_app /= Nat.add_1_r. }
    { apply Forall_fmap, Forall_app. split.
      - eapply Forall_impl; [exact Hs|]. intros z Hz. cbn in *. lia.
      - constructor; [cbn; lia|constructor]. }
    iIntros "Hc". iMod (str_freeze with "[$Hc]") as "Hf"; [done|].
    iModIntro. by iApply "HΦ".
  Qed.
End effects.

Global Typeclasses Opaque str_frozen.
