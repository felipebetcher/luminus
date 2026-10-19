(** The registers of the hardware: [std/device.lus].

    A [Device] is the right to use a register. A register is not memory of
    the machine: the hardware changes it, and no step of the program is
    needed for that. So the model keeps nothing of it. [Device(at, part)]
    is [device T l q], which holds of every address and every part, and
    has a part only so that the moves of the library have a reading.

    [read] is a volatile load. The bits it gives are any bits: the model
    reads it as one [FreezeOp] of poison for each byte, which gives any
    number below 256. [Plain(T)] says that every list of [size(T)] such
    numbers is a value of [T], and [read] gives that value. [write] is a
    volatile store: the hardware takes the bits, and the memory of the
    program does not change. The model reads it as a step that touches no
    cell. *)

From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode.
From luminus Require Import instructions.
From luminus.std Require Import bytes.
From iris.prelude Require Import options.

(** The read of [n] bytes of a register: [n] numbers below 256, any. As a
    load of several cells, it is no one expression: [freezes n Φ] says
    that the [n] steps, each run to its end before the next, give words
    that satisfy [Φ]. *)
Section freezes.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).

  Fixpoint freezes tid E (n : nat) (Φ : list val → vProp) : vProp :=
    match n with
    | O => |={E}=> Φ []
    | S n => WP UnOp FreezeOp #☠ @ tid; E {{ w, freezes tid E n (λ ws, Φ (w :: ws)) }}
    end.

  Lemma freezes_wand tid E n Φ Ψ :
    freezes tid E n Φ -∗ (∀ ws, Φ ws -∗ Ψ ws) -∗ freezes tid E n Ψ.
  Proof.
    iInduction n as [|n IH] forall (Φ Ψ); iIntros "H HΦ"; simpl.
    - iMod "H". iModIntro. by iApply "HΦ".
    - iApply (wp_wand with "H"). iIntros (w) "H".
      iApply ("IH" with "H"). iIntros (ws). iApply "HΦ".
  Qed.

  (** Each step gives a number below 256, any. *)
  Lemma freezes_numbers tid E n (Ψ : list Z → vProp) :
    (∀ ns, ⌜Forall (λ m, 0 ≤ m < 256)%Z ns⌝ -∗ ⌜length ns = n⌝ -∗ Ψ ns) -∗
    freezes tid E n (λ ws, ∃ ns, ⌜ws = (λ m : Z, #m) <$> ns⌝ ∗ Ψ ns).
  Proof.
    iInduction n as [|n IH] forall (Ψ); iIntros "H"; simpl.
    - iModIntro. iExists []. iSplit; [done|]. by iApply "H".
    - iApply wp_freeze_poison; [done|]. iIntros "!>" (m Hm).
      iSpecialize ("IH" $! (λ ns, Ψ (m :: ns)) with "[H]").
      { iIntros (ns Hns Hlen). iApply "H"; iPureIntro; [by constructor|by rewrite /= Hlen]. }
      iApply (freezes_wand with "IH"). iIntros (ws) "(%ns & -> & H)".
      iExists (m :: ns). by iFrame.
  Qed.
End freezes.

Section device.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (T : type Σ) (l : loc) (p q : Qp) (ws : list val).

  (** [Device(at, part)]. *)
  Definition device T l q : vProp := True.

  Global Instance device_fractional T l : Fractional (device T l).
  Proof. intros p q. rewrite /device. iSplit; auto. Qed.

  (** [Plain(T)]: every list of [size(T)] numbers below 256 is a value of
      [T]. *)
  Definition plain T : Type :=
    ∀ ns : list Z, Forall (λ n, 0 ≤ n < 256)%Z ns → length ns = ty_size T →
      valid_bytes T ((λ n, Some (Num n)) <$> ns).

  (** Numbers below 256, as words, hold the bytes they are, and each is a
      byte. *)
  Lemma numbers_held ns :
    Forall (λ n, 0 ≤ n < 256)%Z ns →
    bytes_held ((λ n, Some (Num n)) <$> ns) ((λ n : Z, #n) <$> ns) ∧
    Forall is_byte_val ((λ n : Z, #n) <$> ns).
  Proof.
    induction 1 as [|n ns Hn _ [IH1 IH2]]; [split; constructor|].
    split; constructor; [|done| |done].
    - by intros b [= <-].
    - exact (byte_ok_byte (Num n) Hn).
  Qed.

  (** [read]: any part reads, and gives a value of [T] made of the bits
      the hardware gives. [Valid] makes it filled, and its words are those
      bits ([valid_reads]). *)
  Lemma read T tid E l q (pl : plain T) Φ :
    device T l q -∗
    (∀ (got : ty_car T) ws, ty_rep T got 1 ws -∗ ⌜ty_filled T got⌝ -∗ device T l q -∗ Φ ws) -∗
    freezes tid E (ty_size T) Φ.
  Proof.
    iIntros "_ Post".
    iPoseProof (freezes_numbers tid E (ty_size T)
      (λ ns, ⌜Forall (λ m, 0 ≤ m < 256)%Z ns ∧ length ns = ty_size T⌝)%I
      with "[]") as "H".
    { iIntros (ns ??). by iPureIntro. }
    iApply (freezes_wand with "H"). iIntros (ws) "(%ns & -> & %Hns & %Hlen)".
    destruct (pl ns Hns Hlen) as [valid Wv].
    destruct (valid_reads T _ valid Wv) as (Fv & Hb & _ & _ & Hrep).
    destruct (numbers_held ns Hns) as [Hheld Hbyte].
    iApply ("Post" $! (layout.valid_value valid) with "[] [//] [//]").
    iApply Hrep; [by eapply bytes_held_below|done].
  Qed.

  (** [write]: any part writes. The value is taken whole, with its words,
      and nothing of the memory changes. *)
  Lemma write T tid E l q v ws :
    {{{ device T l q ∗ ty_rep T v 1 ws }}} Skip @ tid; E {{{ RET #☠; device T l q }}}.
  Proof.
    iIntros (Φ) "[Hd _] Post". wp_seq. by iApply "Post".
  Qed.

  (** [split_device]. *)
  Lemma split_device T l p q : device T l (p + q) ⊢ device T l p ∗ device T l q.
  Proof. by rewrite fractional. Qed.

  (** [join_device]. *)
  Lemma join_device T l p q : device T l p ∗ device T l q ⊢ device T l (p + q).
  Proof. by rewrite fractional. Qed.

  (** [cut_device]: [cut] of an access with no content. *)
  Lemma cut_device T n l q k :
    (k ≤ n)%nat →
    device (array T n) l q ⊢
    device (array T k) (at_offset T l 0) q ∗ device (array T (n - k)) (at_offset T l k) q.
  Proof. iIntros (_) "_". rewrite /device. iSplit; auto. Qed.

  (** [mend_device]: [mend] of an access with no content. *)
  Lemma mend_device T n l q k :
    (k ≤ n)%nat →
    device (array T k) (at_offset T l 0) q ∗ device (array T (n - k)) (at_offset T l k) q ⊢
    device (array T n) l q.
  Proof. iIntros (_) "_". rewrite /device. auto. Qed.

  (** [as_cell_device]: [as_cell] of an access with no content. *)
  Lemma as_cell_device T l q : device (array T 1) l q ⊢ device T (at_cell T l 0) q.
  Proof. iIntros "_". rewrite /device. auto. Qed.

  (** [as_array_device]: [as_array] of an access with no content. *)
  Lemma as_array_device T l q : device T (at_cell T l 0) q ⊢ device (array T 1) l q.
  Proof. iIntros "_". rewrite /device. auto. Qed.
End device.
