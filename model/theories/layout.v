(** The layout of a type, as data.

    [std/prelude.lus] defines the layout of a type as a value of [Layout],
    and [std/bytes.lus] and [std/memory.lus] define over it the size, the
    alignment, [Filled], the bytes of a value, [Bounded], [whole], [Reads],
    [Valid] and [laid_apart]. Here they are transcribed over [nat] and the
    bytes of the model, line against line, with the names of the library.

    [layout(T)] and [rep(value)] are externs: the checker computes them one
    former at a time ([lang.md] 2.10, section 5). They have no body here.
    [types.v] gives each [type] its reading of them, [ty_layout] and
    [ty_view], and proves that what is defined here agrees with what the
    model has of the type. The definitions here that name a type take its
    layout and the view of its values as arguments, in place of
    [layout(T)] and [rep].

    How the library's data is read:
    - [Nat] is [nat]. [add], [mul], [sub] and [div] are [+], [*], the [-]
      that stops at zero, and [/].
    - [Bool] is [bool], [.Yes] is [true] and [.No] is [false].
    - A type of class [0] that is a fact is a [Prop]: [Unit] is [True],
      [Empty] is [False], a pair of facts is [∧], and [Eq] and [Lt] are [=]
      and [<].
    - [List] is [list]. A tuple of data is a product.
    - [Content(T)] is [option T]: [.Uninit] is [None] and [.Init(value)] is
      [Some value]. So [Content(Byte)] is [option byte], as [ty_bytes] of
      [types.v] has it. It is not [content byte_ty] of [types.v]: [Rep]
      holds contents of any data, and [content] is over a [type].
    - [Result(A, B)] is [A + B]: [.Ok] is [inl] and [.Error] is [inr].
    - [Option] is [option].

    Three constructors of [Layout] take a prime: [Scalar'] is [.Scalar],
    whose name is the type [Scalar] in Rocq, and [Record'] and [End'] are
    [.Record] and [.End], which are keywords. The constructor of [Valid] is
    [Valid'], and its fields take the prefix [valid_]: [whole] and [value]
    are names of their own here. The externs [number] and [low_byte] of
    [bytes.lus], and [pattern] of [fixed_integers.lus], are read as [number_of],
    [low_byte_of] and [pattern_of]: [std/bytes.v] names its lemma of
    [number] so. *)

From stdpp Require Import list.
From luminus.gpfsl.lang Require Import lang.
From iris.prelude Require Import options.

Local Open Scope nat_scope.

(** * Bytes *)

(** A byte of memory: a number below 256, or byte [k] of an address. It is
    [Byte] of the prelude. *)
Inductive byte := Num (n : Z) | Piece (l : loc) (k : nat).

(** [number(n)]: the byte that is the [u8] [n]. A [u8] is a number below
    256. *)
Definition number_of (n : nat) : byte := Num (Z.of_nat n).

(** [low_byte(n)]: the [u8] whose number is [rem(n, 256)], as the law
    [nat_low_byte] says. *)
Definition low_byte_of (n : nat) : nat := n mod 256.

(** [pow2(n)] of the prelude. A Rocq [nat] is unary, so [pow2 64] is never
    computed: it is read as [2 ^ 64] in [Z] ([pow2_Z]). *)
Definition pow2 (n : nat) : nat := 2 ^ n.

Lemma pow2_Z n : Z.of_nat (pow2 n) = (2 ^ Z.of_nat n)%Z.
Proof. by rewrite /pow2 Nat2Z.inj_pow. Qed.

Global Arguments pow2 : simpl never.
Global Opaque pow2.

(** * Layouts *)

(** What the bits of a scalar are: an integer, of a sign; a byte; an
    address, of a [Ref] or of a [Thread]; a code address. *)
Inductive Scalar :=
  | Number (signed : bool)
  | Byte
  | Address
  | Code.

(** A record is the chain of its fields in the order they are declared to
    [End']: each at its offset with its layout, or [Erased], with no bytes,
    where it is held at [0] or tracked. A type of several constructors is
    the chain of their records, [Choice] to [Last]. [Tagged] is the tag
    shape of [lang.md] 5: the tag is [tag] bytes at offset 0, and each
    record starts at [start]. [Niche] is the niche shape: each record is at
    offset 0, the constructor at [held] is its record, and the [j]-th other
    is the number [low + j] in the [width] bytes at [at']. *)
Inductive Layout :=
  | Scalar' (kind : Scalar) (size align : nat)
  | Array (element : Layout) (count : nat)
  | Unaligned (inner : Layout)
  | Record' (fields : Layout) (size align : nat)
  | Field (offset : nat) (layout : Layout) (rest : Layout)
  | Erased (rest : Layout)
  | End'
  | Tagged (ctors : Layout) (tag start size align : nat)
  | Untagged (ctors : Layout) (size align : nat)
  | Choice (record rest : Layout)
  | Last (record : Layout)
  | Niche (ctors : Layout) (held at' width low size align : nat).

(** The size in bytes, padding included, and the alignment of a layout. *)
Fixpoint size_of (layout : Layout) : nat :=
  match layout with
  | Scalar' _ size _ => size
  | Array element count => count * size_of element
  | Unaligned inner => size_of inner
  | Record' _ size _ => size
  | Field _ _ _ => 0
  | Erased _ => 0
  | End' => 0
  | Tagged _ _ _ size _ => size
  | Untagged _ size _ => size
  | Choice _ _ => 0
  | Last _ => 0
  | Niche _ _ _ _ _ size _ => size
  end.

Fixpoint align_of (layout : Layout) : nat :=
  match layout with
  | Scalar' _ _ align => align
  | Array element _ => align_of element
  | Unaligned _ => 1
  | Record' _ _ align => align
  | Field _ _ _ => 1
  | Erased _ => 1
  | End' => 1
  | Tagged _ _ _ _ align => align
  | Untagged _ _ align => align
  | Choice _ _ => 1
  | Last _ => 1
  | Niche _ _ _ _ _ _ align => align
  end.

(** * Contents *)

(** What a scalar is seen as: its bytes, and for an address its number and
    the size of a cell of what it points to beside them. An address is
    [(number, reach, word)], so [.1.1] is its number, [.1.2] its reach and
    [.2] its word. *)
Definition ScalarRep (kind : Scalar) : Type :=
  match kind with
  | Number _ => list byte
  | Byte => list byte
  | Address => (nat * nat * list byte)%type
  | Code => list byte
  end.

(** The value of a type seen through its layout. *)
Fixpoint Rep (layout : Layout) : Type :=
  match layout with
  | Scalar' kind _ _ => ScalarRep kind
  | Array element _ => list (option (Rep element))
  | Unaligned inner => Rep inner
  | Record' fields _ _ => Rep fields
  | Field _ layout rest => (Rep layout * Rep rest)%type
  | Erased rest => Rep rest
  | End' => unit
  | Tagged ctors _ _ _ _ => Rep ctors
  | Untagged ctors _ _ => Rep ctors
  | Choice record rest => (Rep record + Rep rest)%type
  | Last record => Rep record
  | Niche ctors _ _ _ _ _ _ => Rep ctors
  end.

(** Every cell is full, of a value [P] holds of. *)
Fixpoint AllFull {T} (P : T → Prop) (cells : list (option T)) : Prop :=
  match cells with
  | [] => True
  | cell :: rest =>
      match cell with
      | None => False
      | Some value => P value ∧ AllFull P rest
      end
  end.

(** [P] of the value of an [.Ok], or [Q] of the reason of an [.Error]. *)
Definition OnSide {A B} (P : A → Prop) (Q : B → Prop) (result : A + B) : Prop :=
  match result with
  | inl value => P value
  | inr reason => Q reason
  end.

(** Every cell of every array of a value seen through a layout is full. *)
Fixpoint FilledRep (layout : Layout) : Rep layout → Prop :=
  match layout return Rep layout → Prop with
  | Scalar' _ _ _ => λ _, True
  | Array element _ => λ value, AllFull (λ cell, FilledRep element cell) value
  | Unaligned inner => λ value, FilledRep inner value
  | Record' fields _ _ => λ value, FilledRep fields value
  | Field _ layout rest => λ value, FilledRep layout value.1 ∧ FilledRep rest value.2
  | Erased rest => λ value, FilledRep rest value
  | End' => λ _, True
  | Tagged ctors _ _ _ _ => λ value, FilledRep ctors value
  | Untagged ctors _ _ => λ value, FilledRep ctors value
  | Choice record rest => λ value,
      OnSide (λ this, FilledRep record this) (λ other, FilledRep rest other) value
  | Last record => λ value, FilledRep record value
  | Niche ctors _ _ _ _ _ _ => λ value, FilledRep ctors value
  end.

(** One of two is yes. *)
Definition either (a b : bool) : bool :=
  match a with
  | true => true
  | false => b
  end.

(** Whether a layout holds an array, at any depth. *)
Fixpoint has_array (layout : Layout) : bool :=
  match layout with
  | Scalar' _ _ _ => false
  | Array _ _ => true
  | Unaligned inner => has_array inner
  | Record' fields _ _ => has_array fields
  | Field _ layout rest => either (has_array layout) (has_array rest)
  | Erased rest => has_array rest
  | End' => false
  | Tagged ctors _ _ _ _ => has_array ctors
  | Untagged ctors _ _ => has_array ctors
  | Choice record rest => either (has_array record) (has_array rest)
  | Last record => has_array record
  | Niche ctors _ _ _ _ _ _ => has_array ctors
  end.

(** Neither of two is yes. *)
Lemma neither a b : either a b = false → a = false ∧ b = false.
Proof. by destruct a. Qed.

(** A value seen through a layout that holds no array has no empty cell. *)
Lemma filled_rep_no_array layout (value : Rep layout) :
  has_array layout = false → FilledRep layout value.
Proof.
  revert value. induction layout; intros value none; simpl in *;
    try apply neither in none as [??]; try done; try by auto.
  by destruct value; simpl; auto.
Qed.

(** * The bytes of a scalar *)

(** The first [count] bytes of the number [n], the lowest first. *)
Fixpoint digits (n count : nat) : list byte :=
  match count with
  | 0 => []
  | S rest => number_of (low_byte_of n) :: digits (n / 256) rest
  end.

(** [pattern(x)] of [fixed_integers.lus]: the bits of an integer [x] of [bits]
    bits, as a number. An integer of the model is a [Z] of its range. *)
Definition pattern_of (bits : nat) (x : Z) : nat :=
  Z.to_nat (x `mod` 2 ^ Z.of_nat bits)%Z.

(** The bytes of an integer: those of its pattern, one for each 8 bits of
    its width. It is what [rep] gives of an integer. The sign does not
    change the pattern, so it is no argument here. *)
Definition integer_bytes (bits : nat) (x : Z) : list byte :=
  digits (pattern_of bits x) (bits / 8).

(** The eight pieces of the address [at'], in order. A [loc] names no
    type. *)
Definition pieces (at' : loc) : list byte :=
  [Piece at' 0; Piece at' 1; Piece at' 2; Piece at' 3;
   Piece at' 4; Piece at' 5; Piece at' 6; Piece at' 7].

(** The bytes of a scalar seen through its layout. *)
Definition scalar_word (kind : Scalar) : ScalarRep kind → list byte :=
  match kind return ScalarRep kind → list byte with
  | Number _ => λ value, value
  | Byte => λ value, value
  | Address => λ value, value.2
  | Code => λ value, value
  end.

(** * The bytes of a value *)

(** [contents(items)] of the prelude: an array full of [items]. *)
Fixpoint contents {T} (items : list T) : list (option T) :=
  match items with
  | [] => []
  | head :: tail => Some head :: contents tail
  end.

(** [count] contents: [bytes] cut there, or with [.Uninit] past their end. *)
Fixpoint fit (count : nat) (bytes : list (option byte)) : list (option byte) :=
  match count with
  | 0 => []
  | S rest =>
      match bytes with
      | [] => None :: fit rest []
      | b :: tail => b :: fit rest tail
      end
  end.

(** The bytes of the cells of an array: those of each value, and [size]
    bytes [.Uninit] for an empty cell. *)
Fixpoint cells_bytes {T} (bytes : T → list (option byte)) (size : nat)
    (cells : list (option T)) : list (option byte) :=
  match cells with
  | [] => []
  | cell :: rest =>
      match cell with
      | None => replicate size None ++ cells_bytes bytes size rest
      | Some item => bytes item ++ cells_bytes bytes size rest
      end
  end.

(** Whether [a] is at most [b]. *)
Fixpoint at_most (a b : nat) : bool :=
  match a with
  | 0 => true
  | S a1 =>
      match b with
      | 0 => false
      | S b1 => at_most a1 b1
      end
  end.

(** Whether two numbers are equal. *)
Fixpoint equal (a b : nat) : bool :=
  match a with
  | 0 =>
      match b with
      | 0 => true
      | S _ => false
      end
  | S a1 =>
      match b with
      | 0 => false
      | S b1 => equal a1 b1
      end
  end.

(** The place of the constructor that a value seen through a chain of
    constructors is, from 0: the number its tag holds. *)
Fixpoint choice (layout : Layout) : Rep layout → nat :=
  match layout return Rep layout → nat with
  | Scalar' _ _ _ => λ _, 0
  | Array _ _ => λ _, 0
  | Unaligned _ => λ _, 0
  | Record' _ _ _ => λ _, 0
  | Field _ _ _ => λ _, 0
  | Erased _ => λ _, 0
  | End' => λ _, 0
  | Tagged _ _ _ _ _ => λ _, 0
  | Untagged _ _ _ => λ _, 0
  | Choice _ rest => λ value,
      match value with
      | inl _ => 0
      | inr other => S (choice rest other)
      end
  | Last _ => λ _, 0
  | Niche _ _ _ _ _ _ _ => λ _, 0
  end.

(** [pick(b, yes, no)] and [Pick(b, yes, no)]: [yes] where [b] is yes, and
    [no] otherwise, of data and of facts. *)
Definition pick {T} (b : bool) (yes no : T) : T :=
  match b with
  | true => yes
  | false => no
  end.

Definition Pick (b : bool) (yes no : Prop) : Prop :=
  match b with
  | true => yes
  | false => no
  end.

(** Whether a value seen through a chain of constructors is the constructor
    at [held]: the one of the niche shape that has its record ([lang.md]
    5). *)
Definition is_held (ctors : Layout) (value : Rep ctors) (held : nat) : bool :=
  equal (choice ctors value) held.

(** The number of the niche shape for the constructor at [place], which is
    not [held]: [low + j], where [j] is its place among the others
    ([lang.md] 5). Its bytes are cut to the width of the niche, so it is
    taken below [2^(8 width)]. *)
Definition niche_number (place held low : nat) : nat :=
  match at_most place held with
  | true => low + place
  | false => low + (place - 1)
  end.

(** The bytes of a value seen through [layout] ([lang.md] 3.5). A link of a
    chain of fields gives the bytes from the offset [at'] of its record to
    the end of its last field. *)
Fixpoint serialize (layout : Layout) : Rep layout → nat → list (option byte) :=
  match layout return Rep layout → nat → list (option byte) with
  | Scalar' kind size _ => λ value _, fit size (contents (scalar_word kind value))
  | Array element count => λ value _,
      fit (count * size_of element)
        (cells_bytes (λ item, serialize element item 0) (size_of element) value)
  | Unaligned inner => λ value _, fit (size_of inner) (serialize inner value 0)
  | Record' fields size _ => λ value _, fit size (serialize fields value 0)
  | Field offset layout rest => λ value at',
      replicate (offset - at') None ++
        (serialize layout value.1 0 ++ serialize rest value.2 (offset + size_of layout))
  | Erased rest => λ value at', serialize rest value at'
  | End' => λ _ _, []
  | Tagged ctors tag start size _ => λ value _,
      fit size (fit start (contents (digits (choice ctors value) tag)) ++ serialize ctors value 0)
  | Untagged ctors size _ => λ value _, fit size (serialize ctors value 0)
  | Choice record rest => λ value _,
      match value with
      | inl this => serialize record this 0
      | inr other => serialize rest other 0
      end
  | Last record => λ value _, serialize record value 0
  | Niche ctors held spot width low size _ => λ value _,
      fit size
        (pick (is_held ctors value held) (serialize ctors value 0)
          (replicate spot None ++
            contents (digits (niche_number (choice ctors value) held low) width)))
  end.

(** * Bytes that are a value *)

(** Both are yes. *)
Definition both (a b : bool) : bool :=
  match a with
  | true => b
  | false => false
  end.

(** An address seen through its layout is not null, and a cell of what it
    points to ends below [2^64] there. Every other scalar says nothing. *)
Definition BoundedScalar (kind : Scalar) : ScalarRep kind → Prop :=
  match kind return ScalarRep kind → Prop with
  | Number _ => λ _, True
  | Byte => λ _, True
  | Address => λ value, 0 < value.1.1 ∧ value.1.1 + value.1.2 < pow2 64
  | Code => λ _, True
  end.

(** [P] of the value of each full cell. *)
Fixpoint OnCells {T} (P : T → Prop) (cells : list (option T)) : Prop :=
  match cells with
  | [] => True
  | cell :: rest =>
      match cell with
      | None => OnCells P rest
      | Some value => P value ∧ OnCells P rest
      end
  end.

(** Every address of a value seen through [layout] is bounded. *)
Fixpoint BoundedRep (layout : Layout) : Rep layout → Prop :=
  match layout return Rep layout → Prop with
  | Scalar' kind _ _ => λ value, BoundedScalar kind value
  | Array element _ => λ value, OnCells (λ cell, BoundedRep element cell) value
  | Unaligned inner => λ value, BoundedRep inner value
  | Record' fields _ _ => λ value, BoundedRep fields value
  | Field _ layout rest => λ value, BoundedRep layout value.1 ∧ BoundedRep rest value.2
  | Erased rest => λ value, BoundedRep rest value
  | End' => λ _, True
  | Tagged ctors _ _ _ _ => λ value, BoundedRep ctors value
  | Untagged ctors _ _ => λ value, BoundedRep ctors value
  | Choice record rest => λ value,
      OnSide (λ this, BoundedRep record this) (λ other, BoundedRep rest other) value
  | Last record => λ value, BoundedRep record value
  | Niche ctors _ _ _ _ _ _ => λ value, BoundedRep ctors value
  end.

(** Whether the bytes of a value of a layout give all of the value: no
    field is held at 0 or tracked, no scalar is the address of code, no
    type of several constructors goes without a tag, and no array of cells
    holds cells of no size ([lang.md] 3.5). At the niche shape every record
    is read: a constructor of a number takes no byte, but a field of it may
    be held at 0. *)
Fixpoint whole (layout : Layout) : bool :=
  match layout with
  | Scalar' kind _ _ =>
      match kind with
      | Number _ => true
      | Byte => true
      | Address => true
      | Code => false
      end
  | Array element count =>
      match count with
      | 0 => whole element
      | S _ =>
          match size_of element with
          | 0 => false
          | S _ => whole element
          end
      end
  | Unaligned inner => whole inner
  | Record' fields _ _ => whole fields
  | Field _ layout rest => both (whole layout) (whole rest)
  | Erased _ => false
  | End' => true
  | Tagged ctors _ _ _ _ => whole ctors
  | Untagged _ _ _ => false
  | Choice record rest => both (whole record) (whole rest)
  | Last record => whole record
  | Niche ctors _ _ _ _ _ _ => whole ctors
  end.

(** The cells of an array read from [bytes], the first at [at'] and [size]
    bytes each: each full cell by [P] at its place. *)
Fixpoint ReadCells {T} (P : T → nat → Prop) (size : nat) (cells : list (option T))
    (at' : nat) : Prop :=
  match cells with
  | [] => True
  | cell :: rest =>
      match cell with
      | None => ReadCells P size rest (at' + size)
      | Some value => P value at' ∧ ReadCells P size rest (at' + size)
      end
  end.

(** The bytes of a value seen through [layout] are those of [bytes] from
    [at'] on. A byte the layout leaves free is any. A constructor of the
    niche shape other than [held] is its number alone ([lang.md] 3.5). *)
Fixpoint Reads (layout : Layout) : Rep layout → list (option byte) → nat → Prop :=
  match layout return Rep layout → list (option byte) → nat → Prop with
  | Scalar' kind size _ => λ value bytes at',
      take size (drop at' bytes) = contents (scalar_word kind value)
  | Array element count => λ value bytes at',
      length value = count ∧
      ReadCells (λ cell from, Reads element cell bytes from) (size_of element) value at'
  | Unaligned inner => λ value bytes at', Reads inner value bytes at'
  | Record' fields _ _ => λ value bytes at', Reads fields value bytes at'
  | Field offset layout rest => λ value bytes at',
      Reads layout value.1 bytes (at' + offset) ∧ Reads rest value.2 bytes at'
  | Erased rest => λ value bytes at', Reads rest value bytes at'
  | End' => λ _ _ _, True
  | Tagged ctors tag start _ _ => λ value bytes at',
      take tag (drop at' bytes) = contents (digits (choice ctors value) tag) ∧
      Reads ctors value bytes (at' + start)
  | Untagged ctors _ _ => λ value bytes at', Reads ctors value bytes at'
  | Choice record rest => λ value bytes at',
      OnSide (λ this, Reads record this bytes at') (λ other, Reads rest other bytes at') value
  | Last record => λ value bytes at', Reads record value bytes at'
  | Niche ctors held spot width low _ _ => λ value bytes at',
      Pick (is_held ctors value held) (Reads ctors value bytes at')
        (take width (drop (at' + spot) bytes) =
          contents (digits (niche_number (choice ctors value) held low) width))
  end.

(** * Bytes read back *)

(** [test] of the value of each full cell. *)
Fixpoint all_cells {T} (test : T → bool) (cells : list (option T)) : bool :=
  match cells with
  | [] => true
  | cell :: rest =>
      match cell with
      | None => all_cells test rest
      | Some item => both (test item) (all_cells test rest)
      end
  end.

(** Whether a layout has a size of its own: it is no link of a chain. *)
Definition sized (layout : Layout) : bool :=
  match layout with
  | Scalar' _ _ _ => true
  | Array _ _ => true
  | Unaligned _ => true
  | Record' _ _ _ => true
  | Field _ _ _ => false
  | Erased _ => false
  | End' => false
  | Tagged _ _ _ _ _ => true
  | Untagged _ _ _ => true
  | Choice _ _ => false
  | Last _ => false
  | Niche _ _ _ _ _ _ _ => true
  end.

(** Whether the parts of [value] lie apart in [room] bytes. [from] is where
    a link of a chain of fields starts in its record, and 0 for every other
    layout. *)
Fixpoint apart_in (layout : Layout) : Rep layout → nat → nat → bool :=
  match layout return Rep layout → nat → nat → bool with
  | Scalar' kind size _ => λ value from room,
      both (equal from 0)
        (both (at_most size room) (equal (length (scalar_word kind value)) size))
  | Array element count => λ value from room,
      both (equal from 0)
        (both (at_most (count * size_of element) room)
          (both (equal (length value) count)
            (both (sized element)
              (all_cells (λ cell, apart_in element cell 0 (size_of element)) value))))
  | Unaligned inner => λ value from room,
      both (equal from 0)
        (both (at_most (size_of inner) room) (apart_in inner value 0 (size_of inner)))
  | Record' fields size _ => λ value from room,
      both (equal from 0) (both (at_most size room) (apart_in fields value 0 size))
  | Field offset part rest => λ value from room,
      both (at_most from offset)
        (both (at_most (offset + size_of part) room)
          (both (sized part)
            (both (apart_in part value.1 0 (size_of part))
              (apart_in rest value.2 (offset + size_of part) room))))
  | Erased rest => λ value from room, apart_in rest value from room
  | End' => λ _ _ _, true
  | Tagged ctors tag start size _ => λ value from room,
      both (equal from 0)
        (both (at_most size room)
          (both (at_most tag start)
            (both (at_most start size) (apart_in ctors value 0 (size - start)))))
  | Untagged _ _ _ => λ _ _ _, false
  | Choice record rest => λ value from room,
      both (equal from 0)
        (match value with
         | inl this => apart_in record this 0 room
         | inr other => apart_in rest other 0 room
         end)
  | Last record => λ value from room, both (equal from 0) (apart_in record value 0 room)
  | Niche ctors held spot width _ size _ => λ value from room,
      both (equal from 0)
        (both (at_most size room)
          (both (at_most (spot + width) size)
            (pick (is_held ctors value held) (apart_in ctors value 0 size) true)))
  end.

(** What [reads_serialize] asks of a layout and a value. *)
Definition laid_apart (layout : Layout) (value : Rep layout) : bool :=
  apart_in layout value 0 (size_of layout).

(** * The definitions over a type *)

(** A type of the language as [layout(T)] and [rep] see it: its values
    [T], its layout [layout], and each value seen through it, [rep].
    [types.v] gives them of each [type] as [ty_car], [ty_layout] and
    [ty_view]. *)
Section a_type.
  Context {T : Type} (layout : Layout) (rep : T → Rep layout).

  (** [size(T)] and [align(T)] of [memory.lus]. *)
  Definition size : nat := size_of layout.
  Definition align : nat := align_of layout.

  (** [NoSize(T)]: a [T] occupies nothing when the program runs. *)
  Definition NoSize : Prop := size_of layout = 0.

  (** The contents of the cells of an array, each value seen through the
      layout of the element. *)
  Fixpoint rep_cells (cells : list (option T)) : list (option (Rep layout)) :=
    match cells with
    | [] => []
    | cell :: rest =>
        match cell with
        | None => None :: rep_cells rest
        | Some value => Some (rep value) :: rep_cells rest
        end
    end.

  Definition Filled (value : T) : Prop := FilledRep layout (rep value).

  (** A value of a type whose layout holds no array is filled. *)
  Lemma filled_no_array (value : T) : has_array layout = false → Filled value.
  Proof. apply filled_rep_no_array. Qed.

  (** An address seen through its layout: its number, the size of a cell of
      [T], and its pieces. It is what [rep] gives of an address. *)
  Definition address_rep (at' : loc) : nat * nat * list byte :=
    (Z.to_nat (addr at'), size, pieces at').

  (** The bytes that a value is: [size(T)] contents of [Byte], with
      [.Uninit] for each byte of padding ([lang.md] 3.5). *)
  Definition to_bytes (item : T) : list (option byte) :=
    fit size (serialize layout (rep item) 0).

  Definition Bounded (value : T) : Prop := BoundedRep layout (rep value).

  (** [Valid(T, bytes)]: [bytes] are a value of [T] ([lang.md] 3.5). *)
  Record Valid (bytes : list (option byte)) : Type := Valid' {
    valid_value : T;
    valid_whole : whole layout = true;
    valid_long : length bytes = size;
    valid_filled : Filled valid_value;
    valid_bounded : Bounded valid_value;
    valid_read : Reads layout (rep valid_value) bytes 0;
  }.
End a_type.

Global Arguments valid_value {_ _ _ _} _.
Global Arguments valid_whole {_ _ _ _} _.
Global Arguments valid_long {_ _ _ _} _.
Global Arguments valid_filled {_ _ _ _} _.
Global Arguments valid_bounded {_ _ _ _} _.
Global Arguments valid_read {_ _ _ _} _.

(** * Lemmas of the library, proved here *)

Lemma fit_len count bytes : length (fit count bytes) = count.
Proof.
  revert bytes. induction count as [|count IH]; intros [|b bytes]; simpl; auto.
Qed.

Lemma digits_len n count : length (digits n count) = count.
Proof. revert n. induction count as [|count IH]; intros n; simpl; auto. Qed.

Lemma length_contents {T} (items : list T) : length (contents items) = length items.
Proof. induction items; simpl; auto. Qed.

Lemma contents_fmap {T} (items : list T) : contents items = Some <$> items.
Proof. induction items as [|x xs IH]; simpl; [done|]. by rewrite IH. Qed.

(** Bytes cut to their own length are themselves. *)
Lemma fit_exact m bytes : length bytes = m → fit m bytes = bytes.
Proof.
  intros <-. induction bytes as [|b bytes IH]; simpl; [done|]. by rewrite IH.
Qed.

(** Bytes cut to a count at least their length: [.Uninit] past their end. *)
Lemma fit_pad m bytes :
  length bytes ≤ m → fit m bytes = bytes ++ replicate (m - length bytes) None.
Proof.
  revert m. induction bytes as [|b bytes IH]; intros m Hm; simpl.
  - rewrite Nat.sub_0_r. clear Hm. induction m as [|m IHm]; simpl; [done|].
    by rewrite IHm.
  - destruct m as [|m]; simpl in *; [lia|]. rewrite IH; [done|lia].
Qed.

(** Bytes cut twice are cut once, to the shorter count. *)
Lemma fit_fit m n bytes : m ≤ n → fit m (fit n bytes) = fit m bytes.
Proof.
  revert n bytes. induction m as [|m IH]; intros [|n] [|b bytes] Hmn; simpl;
    try lia; try done; f_equal; apply IH; lia.
Qed.

(** The bytes of a part with a size are as many as its size. *)
Lemma serialize_len layout (value : Rep layout) at' :
  sized layout = true → length (serialize layout value at') = size_of layout.
Proof.
  destruct layout; cbn -[fit replicate]; intros Hs; try done; apply fit_len.
Qed.

Lemma both_andb a b : both a b = a && b.
Proof. by destruct a. Qed.

Lemma both_true a b : both a b = true ↔ a = true ∧ b = true.
Proof. rewrite both_andb. apply andb_true_iff. Qed.

Lemma at_most_le a b : at_most a b = true ↔ a ≤ b.
Proof.
  revert b. induction a as [|a IH]; intros [|b]; simpl;
    [split; intros; (done || lia)..|]. rewrite IH. lia.
Qed.

Lemma equal_eq a b : equal a b = true ↔ a = b.
Proof.
  revert b. induction a as [|a IH]; intros [|b]; simpl;
    [split; intros; (done || lia)..|]. rewrite IH. lia.
Qed.

(** The bytes of a number, as the machine has them: byte [j] of the number
    is [byte_of n j]. *)
Lemma digits_byte_of n count :
  digits n count = (λ j, Num (byte_of (Z.of_nat n) j)) <$> seq 0 count.
Proof.
  revert n. induction count as [|count IH]; intros n; [done|].
  change (seq 0 (S count)) with (0 :: seq 1 count).
  rewrite fmap_cons -fmap_S_seq -list_fmap_compose. cbn [digits]. rewrite IH.
  f_equal.
  - rewrite /number_of /low_byte_of /byte_of. f_equal.
    rewrite Z.pow_0_r Z.div_1_r Nat2Z.inj_mod. done.
  - apply list_fmap_ext. intros _ j _. unfold compose. cbv beta. f_equal.
    rewrite /byte_of Nat2Z.inj_div (Nat2Z.inj_succ j) Z.pow_succ_r; [|lia].
    rewrite -Z.div_div; [done|lia|].
    apply Z.pow_pos_nonneg; lia.
Qed.

(** Byte [j] of a number below [k] bytes is that byte of the number cut to
    [k] bytes. *)
Lemma byte_of_mod z (j k : nat) :
  j < k → byte_of (z `mod` 256 ^ Z.of_nat k)%Z j = byte_of z j.
Proof.
  intros Hjk. rewrite /byte_of.
  assert (256 ^ Z.of_nat k = 256 ^ Z.of_nat j * 256 ^ (Z.of_nat k - Z.of_nat j))%Z
    as ->.
  { rewrite -Z.pow_add_r; [f_equal|..]; lia. }
  set (A := (256 ^ Z.of_nat j)%Z). set (C := (256 ^ (Z.of_nat k - Z.of_nat j))%Z).
  assert (0 < A)%Z by (apply Z.pow_pos_nonneg; lia).
  assert (0 < C)%Z by (apply Z.pow_pos_nonneg; lia).
  rewrite Z.rem_mul_r; [|lia|lia].
  rewrite Z.add_comm (Z.mul_comm A) Z.div_add_l; [|lia].
  rewrite (Z.div_small (z `mod` A) A); [|apply Z.mod_pos_bound; lia].
  rewrite Z.add_0_r. apply Z.mod_mod_divide.
  exists (256 ^ (Z.of_nat k - Z.of_nat j - 1))%Z.
  rewrite /C Z.mul_comm -Z.pow_succ_r; [f_equal; lia|lia].
Qed.

(** The bytes of an integer of [k] bytes are byte [j] of it for each [j]
    below [k], as the machine stores it. *)
Lemma integer_bytes_byte_of (k : nat) z :
  integer_bytes (8 * k) z = (λ j, Num (byte_of z j)) <$> seq 0 k.
Proof.
  rewrite /integer_bytes /pattern_of.
  rewrite (Nat.mul_comm 8 k) Nat.div_mul; [|lia].
  rewrite digits_byte_of Z2Nat.id; last first.
  { apply Z.mod_pos_bound, Z.pow_pos_nonneg; lia. }
  assert (2 ^ Z.of_nat (k * 8) = 256 ^ Z.of_nat k)%Z as ->.
  { rewrite Nat2Z.inj_mul Z.mul_comm Z.pow_mul_r; [done|lia|lia]. }
  apply list_fmap_ext. intros i j Hj. apply lookup_seq in Hj as [-> ?].
  f_equal. apply byte_of_mod. lia.
Qed.
