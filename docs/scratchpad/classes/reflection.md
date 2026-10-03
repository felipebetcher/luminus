# The judgments of the kernel as definitions

The owner decided that the kernel trusts the base theory, conversion, and as
few primitives as possible. This file is the design for that move, written
on `lane/backend` at `338da75c`. Nothing here is written in `lang.md`,
the library or the compiler yet.

**The test.** The owner set it, and every row below is read against it. A
thing stays primitive in the kernel when it buys speed or is the machine
itself:

- `Nat`, `Int` and the machine integers, with native literals and their
  arithmetic;
- the arithmetic of 3.1 and the equality of 3.2;
- arrays, with their length and their index;
- `layout(T)`;
- the moves of memory.

A judgment or a law that is special-cased for no gain in speed becomes an
ordinary definition or a lemma: `Valid`, `Kept`, `Filled`, the reading of
bytes, and every law that follows from others.

Every count of lines below is of code outside `#[cfg(test)]`, measured on
this tree. Where a number is an estimate, it says so.

## 1. The short form

- One new primitive, `layout(T)`, gives the layout of a type as a value of an
  ordinary data type, `Layout`. With it come `rep(T, v)`, the value `v` seen
  through that layout, and `unrep`, the way back, with one law,
  `unrep_rep`. `layout` is stuck on a type variable and on every type
  section 5 gives no layout.
- `size`, `align`, `NoSize`, `Filled`, `to_bytes`, `from_bytes`, `Valid` and
  `Kept` become definitions over `layout` and `rep`. `bytes_len`,
  `from_to_bytes`, `unaligned_size` and `unaligned_align` become lemmas.
- The checker proves a hole of those forms with a term: a chain of lemmas
  over the goal's own terms, as 3.2 and the steps of the contents already
  do, and computation on closed data where the data is closed. No syntax
  type and no interpretation function is needed (section 6, (a)).
- The kernel loses `valid.rs` and `filled.rs` whole, the `NoSize` half of
  `size.rs`, the reading of list lengths in `cells.rs`, the rule of parts in
  conversion, the `Lex` evidence, and its own calls of the Omega search: an
  estimated 3,600 lines deleted and 500 added.
- `Part`, `View`, `Write`, `Region` and `Heap` become data, and one retyping
  primitive, `retype`, replaces two instructions and five laws of
  addresses. 41 externs of 247 go; 8 come. Of the 174 assumed laws, 14 go
  and 5 come.
- `class`, the marks, the actions, and the three judgments that read the
  formation of a type (`Splits`, `Objective`, `depth`) stay in the kernel:
  they are the type system, not judgments over data (section 4).
- The arithmetic of 3.1 stays primitive (section 4.2).
- The first step is a pilot on `Filled`, measured, with a go/no-go rule
  (section 8).

## 2. The trusted base after the change

Each row is one thing the kernel still believes. "Why not a definition" is
the test of the owner applied to it.

| Primitive | Where in the kernel | Why it is not a definition |
|---|---|---|
| The base theory: functions, inductive types, `match`, levels, positivity, termination, conversion | `typing`, `eval`, `conv`, `value`, `matching`, `positivity`, `ending`, `level`, `lib` (10,700 lines) | It is the logic every definition is read in. |
| Classes, kinds of function, counting, actions | `class`, `marks`, `action` (4,450) | They decide what runs and what is counted, which is what typing means in this language (1.1 to 1.3). A definition cannot say which of its own positions run. |
| The formation judgments `Splits`, `Objective`, `depth` | `objective`, `depth`, the end of `forms` (about 730) | They read which formers and which fields a type has, tokens included, as `class` does. A Luminus function has no `match` on a `Type` (rule 3 of 1.3), and `layout` drops what has no bytes. Section 4.1 says why they stay, and open question 1 asks the owner. |
| Native numbers | `eval.rs` `literal_rule`, `integers.rs` (526) | Speed. A closed `Nat` is binary; `add`, `sub`, `half`, `pow2`, `mul`, `div`, `rem`, `bitwise` of the prelude run natively on literals, and so do the externs of `machine.lus` on literals. Each native rule computes what a definition of the prelude or a law of `machine.lus` states, as the GMP numbers of Lean's kernel do. |
| 3.1 and 3.2 | `arith`, `reading` (about 2,700 after the change) | Speed, and the owner's decision: a unary derivation about `2^64` cannot be written down. 3.2 already emits terms; 3.1 keeps its translation and its checker of certificates. |
| The `decided` term, compared by its goal | `conv.rs` `decided` | It is what makes `nth(items, i, _)` written twice one value. Its evidence is now a term for every form but those of 3.1 and the formation judgments (section 3.5). |
| Arrays | `Term::Array`, `cells.rs` (the types of an array, of a list literal, of a repeat: about 280), `array_len`, `index`, `slice`, `at_offset` | The machine: `n` cells at consecutive addresses, and an erased array is the list of its contents with its length. |
| `layout(T)`, `rep`, `unrep`, `unrep_rep` | the layout half of `size.rs` (700), reshaped, and about 450 new lines (estimate) | A type is not data, so no Luminus function reads its fields; and the layout is what the backend lays out (section 5 of `lang.md`). It is the one place where the type becomes data. |
| The forms of memory | `forms.rs` but `Splits` (about 1,600) | The moves of memory: the cell of a local, the address of a field, the cut and the mend of a record with its shell, the string literal. |
| The rules on `main` and on an open invariant | `root`, `statics`, `devices`, `atomic` (1,700) | Rules on code paths and on bindings, read as the marks are. No data to define them over. |
| The strict evaluator | `strict`, `memory` (1,830) | `const` needs it. It is also what runs a closed check where one is long (section 6, (b)); no new evaluator comes. |
| The externs that stay | `std/` | 214 declarations: the machine, the tokens of the model and their laws (section 5). Each assumed one is a lemma of the model. |

What leaves the list of `lang.md` 0: "`Valid`, `depth`, `Splits` and
`Objective`, judgments on a type" loses `Valid`, and the table of layouts
becomes the primitive `layout` with its laws.

## 3. The primitive `layout`

### 3.1 The data type

A sketch, in the syntax of the language. The exact fields are for the
first step to fix.

```
pub Scalar = 0 type {
    pub Number(signed: Bool),           // an integer type
    pub Byte,
    pub Address(to: Option(Type)),      // a Ref; `to` is what it points to, where that is closed
    pub Code,                           // a function that runs
};

pub Field = 0 type {
    pub At(offset: Nat, layout: Layout),
    pub Erased,                         // a field held at 0 or tracked: no bytes
};

pub Layout = 0 type {
    pub Scalar(T: Type, kind: Scalar, size: Nat, align: Nat),
    pub Array(element: Layout, count: Nat),
    pub Unaligned(inner: Layout),
    pub Record(fields: List(Field), size: Nat, align: Nat),
    pub Tagged(ctors: List(List(Field)), start: Nat, size: Nat, align: Nat),
    pub OneWord(empty: Nat, holds: Nat, address: Field),
};

pub extern layout: function (T: Type) -> Layout;
pub size_of = function (layout: Layout) -> Nat { .. };
pub align_of = function (layout: Layout) -> Nat { .. };
pub size = function (T: Type) -> Nat { size_of(layout(T)) };
pub align = function (T: Type) -> Nat { align_of(layout(T)) };
```

`Layout` holds a `Type` in two leaves, so it lives one level above the types
it describes (1.4). `layout` is given types of the lowest level; a `Ref` to a
type of a higher level has `to = .None`. No program of `std/` or `examples/`
asks more (open question 5).

### 3.2 How `layout` reduces

`layout(T)` reduces where section 5 states the layout of `T`'s head, and
stays stuck elsewhere. It reduces one former at a time, so it reduces on a
type that is not closed when its head is known:

- `layout(Array(T, n))` is `.Array(layout(T), n)` whatever `T` and `n` are.
  So `size(Array(T, n))` is `mul(n, size(T))` by conversion. 3.1 still
  reads `size(Array(T, n))` by its head, as it is written, so the rule
  "above zero exactly when `n` and `size(T)` are" stays.
- `layout(Unaligned(T))` is `.Unaligned(layout(T))`. So
  `size(Unaligned(T))` is `size(T)` and `align(Unaligned(T))` is `1` by
  conversion, at every `T`: `unaligned_size` and `unaligned_align` are
  `.Refl`.
- `layout` of a tuple type and of a `type` reduces when the tag rule of 3.3
  and the layouts of its fields in the program are known. The tag rule
  needs the unification of 2.6, which the kernel has (`size::may_unify`).
  A field whose type mentions another field has `Address(.None)` at its
  `Ref`: the kernel reads it so today (`valid.rs`, `leaves_of`, which reads
  a field type under fresh variables), so `Valid` loses nothing.
- `layout(T)` is stuck at a type variable, at an application of one, at a
  type that holds itself by value, at a `type` with no constructor, and at
  `Str` and `Thread`, whose layout `size.rs` does not read today either.
  Stuck, `size(T)` is an atom of 3.1, as today.

The kernel keeps `size::layout` as it is and adds a function that writes
its result as a value of `Layout`. No code that is to be deleted is moved
to the new form.

### 3.3 The view of a value

```
pub Rep = function (layout: Layout) -> Type { .. };   // Scalar(T, ..) is T; Array is a list of contents of Rep(element); Record is the tuple of the reps of its fields in the program; ..

pub extern rep:   0 function (T: Type, value: T) -> Rep(layout(T));
pub extern unrep: 0 function (T: Type, r: Rep(layout(T))) -> T;
pub extern unrep_rep: function (T: Type, value: T, whole: NoErased(layout(T)))
    -> Eq(unrep(r = rep(value)), value);
```

- `rep` of a scalar is the value itself. `rep` of an array is
  `map_contents(rep(U), cells)`, a definition of the prelude, so a list that
  is not known stays a list that is not known. `rep` of a record is the
  tuple of `rep` of each projection in the program, so it reduces on a
  record that is not known too. `rep` of a value of a type with a tag
  reduces only where the value computes to a constructor, as 3.5 reads it
  today.
- `unrep` goes back. It reduces on a written `Rep`. It is erased, so it
  costs nothing.
- `unrep_rep` holds where the type keeps no erased field, which is what
  `Valid` asks. The model has it: `ty_agree` of `types.v`, "a value is known
  from its words, its tokens, its marks and its erased part".

`rep` and `unrep` are not a second primitive. They are the value half of
`layout`: no Luminus function takes a value of an arbitrary `T` apart, for
the reason no function reads a type. Open question 3 asks the owner.

### 3.4 What becomes a definition

All of these are erased. None runs.

| Name | Definition, in words |
|---|---|
| `size`, `align` | `size_of(layout(T))`, `align_of(layout(T))` |
| `NoSize(T)` | `Eq(size(T), 0)` |
| `Filled(T, value)` | `FilledRep(layout(T), rep(value))`: every cell of every array in the view is `.Init` of a filled view |
| `to_bytes(T, item)` | `serialize(layout(T), rep(item))`: the bytes of an integer through `convert_wrap` and `shr` of `machine.lus`, the eight `piece`s of an address, `.Uninit` at padding and after the largest constructor |
| `content_bytes` | already a definition in `bytes.lus` |
| `Valid(T, bytes)` | a witness `r: Rep(layout(T))` whose bytes are `bytes` where the layout asks a full byte, free where it leaves one free, with the length `Eq(length(bytes), size(T))` and the bound of each address of 3.5. A field `.Erased` has no witness, so the type fails, as 3.5 says. |
| `from_bytes(valid)` | `unrep(valid.witness)` |
| `Kept(T, bytes, part)` | the rule of 3.5 read on the layout: a byte of an integer is a `number`, and below part 1 a byte the layout leaves free is `.Uninit` |
| `Plain`, `Solid`, `Full` | unchanged: they were definitions over `Valid` and `Filled` already |

And the lemmas, each proved once in the library:

| Law | Proof |
|---|---|
| `bytes_len` | induction on `Layout`: `serialize` gives `size_of` bytes |
| `from_to_bytes` | the witness of `Valid(T, to_bytes(item))` is `rep(item)` where `item` is filled (`valid_unique`), then `unrep_rep` |
| `unaligned_size`, `unaligned_align` | `.Refl` |
| `valid_unique` | two witnesses of one list of bytes are one: the bytes of a scalar fix it |

The three cases of the bound of an address in 3.5 stay as they are written.
The first, "`T` is `U`", is `Eq(to, U)` at `Type`, proved by `.Refl` where
the two convert.

### 3.5 How a hole of these forms is proved

The checker keeps its deciders (`lus_core/src/valid.rs`, `filled.rs`,
`check/nosize`), since they give the errors (section 6, (d)). Where a decider
says yes, a builder in `lus_decide` writes the term the run of the decider
amounts to:

- a lemma for each form of a list of contents: `filled_append`,
  `filled_contents`, `filled_replicate`, `filled_update`, `filled_take`,
  `filled_drop`; for bytes the same, with `valid_numbers` for
  `contents(numbers(values))` and `valid_to_bytes` for `to_bytes(value)` at
  its own type;
- computation where the data is closed: `has_array(layout(T))` is `.No` by
  conversion, so `filled_no_array(T, value, .Refl)` proves `Filled` at every
  type that holds no array; a written list is checked by a boolean function
  on it and a lemma that reads `.True` back;
- a hole of 3.1 for each arithmetic side: the length, and the bound of an
  address;
- a fact in scope where one answers: `Filled(v)`, `Solid(T)`, `Valid(..)`.

The `decided` term stays a node of the core. Its evidence becomes one more
kind, `Evidence::Term(TermId)`, and the kernel types that term against the
goal. Conversion still compares two `decided` terms by their goals. That
asks every goal form to have one proof up to what it gives; `Valid` is a
witness and a proof, and `valid_unique` says the bytes fix the witness, so
`from_bytes` of one list is one value whichever proof stands. The
`Evidence` kinds `NoSize`, `Valid`, `Kept`, `Filled` and `Lex` go.
`Refuted`, `Splits`, `Objective` and `Depth` stay.

## 4. Every judgment the kernel decides today

### 4.1 By module

| Module, function | Lines | Becomes | Why |
|---|---|---|---|
| `typing`, `eval`, `conv`, `value`, `matching`, `positivity`, `ending`, `level`, `lib` | 10,700 | stays | the base theory |
| `class.rs`: the class of a type, kinds, `check_declared` | 1,844 | stays | the type system (1.1 to 1.3) |
| `marks.rs`: uses against classes | 2,237 | stays | the type system |
| `action.rs`: rule 6 of 1.3 | 370 | stays | conversion reads it: an action never reduces |
| `atomic.rs`: LUS4024, LUS4029 | 1,000 | stays | a rule on code paths, read as marks are |
| `root.rs`, `statics.rs`, `devices.rs` | 695 | stay | rules on the bindings of `main` |
| `strict.rs`, `memory.rs` | 1,826 | stay | `const` |
| `forms.rs`: cell, field, cut, mend, shell, string | about 1,560 | stays | the moves of memory |
| `forms.rs`: the `Part` literal, `part_value` | about 30 | goes | a literal of a part is the constructor of the data type `Part` |
| `forms.rs`: `splits`, `splits_of` (3.7) | about 150 | stays | formation judgment, see below |
| `objective.rs` (3.8) | 260 | stays | formation judgment |
| `depth.rs` (3.6) | 322 | stays | formation judgment |
| `size.rs`: `layout`, `closed_layout`, `lay`, `several`, `may_unify` | about 700 | stays, and writes a `Layout` value | the primitive |
| `size.rs`: `no_size`, `judge`, `judge_type`, `type_con`, `type_con_rule`, `covered`, `is_hypothesis`, `no_size_of`, `matches` | about 400 | goes | `NoSize` is `Eq(size(T), 0)` |
| `valid.rs`: `valid`, `kept` and the reading of bytes | 1,565 | goes | `Valid`, `Kept`, `to_bytes` are definitions |
| `filled.rs` | 582 | goes | `Filled` is a definition |
| `cells.rs`: types of arrays, list literals, repeats | about 280 | stays | arrays |
| `cells.rs`: `content_list`, `read_length`, `call_length`, `law_stated`, `read_law`, `length_decided` | about 550 | goes | the length of a list given for an array is a hole of 3.1 the checker writes, with the length lemmas of the prelude applied as its hypotheses; the kernel stops reading the prelude's laws by name |
| `arith.rs`: translation and checker of certificates | about 2,400 | stays | 3.1 (section 4.2) |
| `arith.rs`: `prove_lex` and the `Lex` arm | about 60 to 120 | goes | `.LexFirst(_)` or `.LexSecond(_, _)` with decided holes is an ordinary term |
| `arith.rs`: the arms `NoSize`, `Valid`, `Kept`, `Filled` | about 70 | goes | the evidence is a term |
| `arith.rs`: `decides`, `decides_under`, `field_facts` | about 110 | goes | only `cells.rs` and `valid.rs` call them; with those, no goal reaches the kernel without a hole, and the kernel no longer calls `lus_decide::omega::decide` |
| `eval.rs`: `part_rule`, `part_function` | about 130 | goes | `part_sum` and the rest are definitions |
| `eval.rs`: `layout_rule`, `layout_function` | about 40 | replaced | the rules of `layout`, `rep`, `unrep` |
| `integers.rs`, `eval.rs` `machine_rule`, `literal_rule` | about 700 | stay | native numbers |
| `reading.rs` | 80 | stays | 3.1 |

Estimated: 3,600 lines deleted, about 500 added (the value of a layout,
`rep`, `unrep`, `Evidence::Term`), so about 3,100 fewer: 11% of the
kernel's 28,648. The rest is the type theory with classes and linearity.
The holes found lately were all in what goes, or in an extern.

**Why the formation judgments stay.** `Splits`, `Objective` and `depth`
read which declared formers a type holds, tokens included: an `Access`, a
`Mask`, an `At`. `layout` sees none of that, since a token has no bytes. To
define them, the library would need a second description of types that
names each declared former, and a fact per former in place of the tables of
3.6 to 3.8: about forty new externs, for 730 lines of kernel. That is the
wrong trade under the test, which counts externs too. They are the same
walk as `class`, over formation and not over data: they belong to the type
system. The work worth doing on them is to share one walk with `class.rs`
and its formulas, which is no change of the language. Open question 1.

### 4.2 The arithmetic of 3.1 and 3.2

It stays primitive, as the owner decided: the kernel keeps its translation
of a goal into a problem (`translate`, about 1,150 lines), its comparison of
readings (`reading.rs`) and its checker of certificates (`refutes`, about
220 lines), with binary `Nat` and exact rationals. A certificate checked by
conversion is a later optimization at most, and not part of this change.
Two things move all the same: the kernel stops proposing certificates of its
own (`decides`), since every goal it meets is a decided hole the checker
wrote; and a `Lex` goal is a constructor applied to two decided holes.

## 5. Every extern of `std/`

### 5.1 The changes that settle many rows

Each group is one change. A row below names its group.

- **L. `layout`.** `layout`, `rep`, `unrep` and `unrep_rep` come (section
  3). `size`, `align`, `NoSize`, `Filled`, `to_bytes`, `Valid`,
  `from_bytes`, `Kept` become definitions; `bytes_len`, `from_to_bytes`,
  `unaligned_size`, `unaligned_align` lemmas. 12 go, 4 come.
- **P. `Part` is data.** `Part = 0 type { Part(above: Nat, below: Nat) }`,
  the rational `(above + 1)/(below + 1)`: no zero is written, so no proof
  field is needed. `part_sum`, `part_half`, `part_of` reduce to lowest
  terms (with `gcd` by `rem`, native on literals), so closed parts that are
  equal convert, as `part_rule` makes them convert today. `PartLe` and
  `PartLt` are definitions by cross products. 3.1 reads them by their heads,
  as written, so the reading does not change but for the literal. 6 go.
- **V. `View` and `Write` are data.** `View` is the finite map of the model
  (`gmap loc time`), as a sorted list of pairs; `none`, `join` and `ViewLe`
  are definitions, `le_refl` and `le_trans` lemmas. `Write` is a stamp and a
  view, and `view` its projection. `In`, `At` and the rest stay. 8 go.
- **H. `Region` and `Heap` are data.** `Region = 0 type { Heap, Libc }`.
  `Heap = tracked type { Heap }`: the model reads `Heap` as `True`, so a
  `Heap` made from nothing proves nothing. `open_heap`, `close_heap`,
  `checker_heap` and `close_checker_heap` become definitions. 8 go. Open
  question 2.
- **R. `retype`.** An address is one word whatever it points to (section 5).
  One primitive says so: `retype(U, at: Ref(T)) -> Ref(U)`, the same word,
  with three laws: `retype` at its own type is `at`, two are one, and
  `address(retype(at))` is `address(at)`. Then `bytes_of` and `value_at` are
  `retype`, `at_cell(at, i)` is `retype(at_offset(at, i, count = 1))`, and
  `value_at_bytes_of`, `bytes_of_value_at`, `bytes_of_address` and
  `cell_of_offset` are lemmas. 7 go, 4 come.

### 5.2 The rows

Kinds, as `model/README.md` counts them: name, instruction (instr), call to
C, fact, move, checker. Verdicts: **P** stays primitive; **D** becomes a
definition; **L** becomes a lemma; **new** comes.

**`prelude.lus`** (6)

| Extern | Kind | Verdict | Reason |
|---|---|---|---|
| `NoSize` | name | D (L) | `Eq(size(T), 0)` |
| `Splits` | name | P | formation judgment (4.1) |
| `Objective` | name | P | formation judgment |
| `depth` | name | P | formation judgment |
| `Array` | name | P | arrays |
| `Filled` | name | D (L) | over `layout` and `rep` |
| `layout`, `rep`, `unrep` | name | new (L) | the layout of a type and the value through it |
| `unrep_rep` | fact | new (L) | `ty_agree` of the model |

**`memory.lus`** (71)

| Extern | Kind | Verdict | Reason |
|---|---|---|---|
| `Ref` | name | P | a pointer with provenance; as a record over `u64` every use would be an `inttoptr` |
| `Part` | name | D (P) | positive rationals as data, erased |
| `part_sum`, `part_half`, `part_of` | name | D (P) | arithmetic on the data |
| `PartLe`, `PartLt` | name | D (P) | cross products |
| `Access` | name | P | a move of memory; its content has erased levels the bytes do not hold (model, "The erased part"), so it is no access to bytes |
| `Frozen` | name | P | a move of memory |
| `Shell` | name | P | the cut of a record, built in |
| `read`, `move_out`, `write`, `set` | instr | P | a load, a store |
| `array_len` | fact | P | arrays |
| `read_at`, `move_out_at`, `write_at`, `set_at` | instr | P | a load, a store at an offset |
| `at_cell` | name | D (R) | `retype(at_offset(at, i, count = 1))` |
| `at_offset` | name | P | arrays: an address inside one |
| `index`, `slice` | instr | P | arrays: an addition |
| `offset_of_offset`, `offset_whole` | fact | P | laws of `at_offset`, proved in the model |
| `cell_of_offset` | fact | L (R) | from `offset_of_offset` under `retype` |
| `address`, `eq_ref` | instr | P | `ptrtoaddr`, a compare |
| `size`, `align` | name | D (L) | `size_of(layout(T))` |
| `with_address` | instr | P | a byte offset |
| `with_address_same`, `with_address_twice` | fact | P | laws of a primitive instruction; deriving them asks a new primitive "same block" with as many laws |
| `Exposed` | name | P | provenance; the model reads it as `True`, which says less than LLVM does |
| `expose`, `from_exposed` | instr | P | `ptrtoint`, `inttoptr` |
| `Region`, `heap`, `libc` | name | D (H) | an erased enumeration |
| `Heap` | name | D (H) | a token the model reads as `True` |
| `Alloc` | name | P | a move of memory |
| `leak`, `split_alloc`, `join_alloc` | move | P | moves of memory |
| `alloc`, `alloc_array`, `resize_array`, `free`, `free_array`, `free_libc`, `move_array` | C | P | `malloc`, `realloc`, `free`, `memmove` |
| `checker_heap`, `close_checker_heap` | checker | D (H) | `.Heap`, and its end |
| `static` | checker | P | the checker makes a cell of static memory |
| `alloca` | instr | P | a variable-length array |
| `forget`, `spread`, `gather`, `split_part`, `join_part`, `cut`, `mend`, `as_cell`, `as_array`, `freeze`, `thaw` | move | P | moves of memory |
| `bounded`, `apart`, `agree`, `below_frozen`, `placed` | move | P | facts of the moves of memory |

**`bytes.lus`** (29)

| Extern | Kind | Verdict | Reason |
|---|---|---|---|
| `Byte` | name | P | `b8`, or `i8` with no `noundef`; no defined type lowers so (6, (e)) |
| `number` | instr | P | the bits; a `Byte` is no record over `u8` |
| `piece` | name | P | byte `k` of an address: no `Byte` is taken apart |
| `value` | instr | P | a `freeze` where `Byte` is `i8` |
| `value_number` | fact | P | a law of two primitives |
| `to_bytes` | name | D (L) | `serialize(layout(T), rep(item))` |
| `bytes_len` | fact | L (L) | induction on `Layout` |
| `Valid` | name | D (L) | a witness over the layout |
| `from_bytes` | name | D (L) | `unrep` of the witness |
| `Kept` | name | D (L) | the rule of 3.5 on the layout |
| `from_to_bytes` | fact | L (L) | `valid_unique` and `unrep_rep` |
| `bytes_of`, `value_at` | instr | D (R) | `retype` |
| `value_at_bytes_of`, `bytes_of_value_at`, `bytes_of_address` | fact | L (R) | the laws of `retype` |
| `as_bytes`, `as_full_bytes`, `as_value`, `as_uninit` | move | P | moves of memory |
| `copy_bytes` | C | P | `memcpy` |
| `freeze_bytes` | instr | P | a load, a `freeze`, a store |
| `Unaligned` | name | P | a layout at alignment 1, which no definition states |
| `unaligned_size`, `unaligned_align` | fact | L (L) | `.Refl`: `layout(Unaligned(T))` reduces at every `T` |
| `pack`, `unpack` | instr | P | the bits, loaded and stored at alignment 1 |
| `unpack_pack`, `pack_unpack` | fact | P | laws of two primitive instructions |

**`machine.lus`** (34)

| Extern | Kind | Verdict | Reason |
|---|---|---|---|
| `Integer`, `nat`, `int` | name | P | native machine integers |
| `int_nat`, `nat_bound`, `int_bound_low`, `int_bound_high`, `nat_inj`, `int_inj` | fact | P | laws of the native integers, which 3.1 reads |
| `add_exact`, `sub_exact`, `mul_exact`, `div_exact`, `rem_exact`, `and`, `or`, `xor`, `shl`, `shr`, `lt`, `eq`, `add_wrap`, `sub_wrap`, `mul_wrap`, `add_checked`, `sub_checked`, `mul_checked`, `div_checked`, `rem_checked`, `shl_checked`, `shr_checked`, `convert`, `convert_checked`, `convert_wrap` | instr | P | one instruction each, computed natively on literals |

**`device.lus`** (5)

| Extern | Kind | Verdict | Reason |
|---|---|---|---|
| `Device` | name | P | a token for a register |
| `read`, `write` | instr | P | volatile load and store |
| `split_device`, `join_device` | move | P | parts of a token |

**`effects.lus`** (6)

| Extern | Kind | Verdict | Reason |
|---|---|---|---|
| `Host` | name | P | the world; it has no law, and made from nothing it would let any function claim the right to do I/O |
| `Str` | name | P | C's bytes behind a `char *` |
| `puts`, `exit` | C | P | calls to C |
| `open_heap`, `close_heap` | move | D (H) | `Heap` is data |

**`threads.lus`** (3), **`prophecy.lus`** (4), **`trade.lus`** (3), **`ghost.lus`** (8)

| Extern | Kind | Verdict | Reason |
|---|---|---|---|
| `Thread` | name | P | a handle whose block the backend lays out |
| `spawn`, `join` | C | P | `pthread_create`, `pthread_join` |
| `Prophecy` | name | P | a prophecy of the machine |
| `new`, `end` | move | P | ghost moves of the machine |
| `resolve` | instr | P | a step of the machine that emits nothing |
| `Trade` | name | P | it owns its kept part, which a tracked lambda cannot (2.5), and is a code an invariant holds |
| `make`, `use` of `trade` | move | P | the wand of the model |
| `Name` | name | P | no law; as data it would buy nothing |
| `Own` | name | P | `own` of Iris |
| `make`, `cut`, `join`, `valid`, `update`, `forget` of `ghost` | move | P | the laws of a resource algebra |

**`invariant.lus`** (19)

| Extern | Kind | Verdict | Reason |
|---|---|---|---|
| `ThreadId`, `first` | name | P | no law; as data they would buy nothing |
| `Invariant`, `Stake`, `Permanent`, `RootMask`, `Mask`, `Above`, `Opened` | name | P | the invariants by level of the model |
| `take_mask`, `give_mask`, `split_stake`, `join_stake`, `create`, `open`, `open_permanent`, `close`, `cancel`, `make_permanent` | move | P | the same |

**`atomic.lus`** (59)

| Extern | Kind | Verdict | Reason |
|---|---|---|---|
| `View` | name | D (V) | the finite map of the model, erased |
| `none`, `join` | name | D (V) | the empty map, the pointwise largest |
| `ViewLe` | name | D (V) | pointwise order |
| `le_refl`, `le_trans` | move | L (V) | proved over the data |
| `In`, `Acquires`, `Releases`, `At`, `Pending`, `Released` | name | P | what a thread has seen: the machine |
| `in_none`, `in_mono`, `in_join` | move | P | laws of `In` |
| `at_intro`, `at_elim`, `at_mono`, `at_pair`, `at_unpair`, `at_plain`, `at_objective`, `at_step` | move | P | laws of `At` |
| `pending_at`, `pending_objective`, `pending_pair`, `pending_unpair`, `released_none`, `released_at`, `released_view`, `released_pair`, `released_unpair` | move | P | laws of `Pending` and `Released` |
| `fence` | instr | P | a fence |
| `Write` | name | D (V) | a stamp and a view |
| `view` | name | D (V) | its projection |
| `Cell`, `Seen`, `Turn`, `Wrote` | name | P | the atomic cell of the model |
| `share`, `unshare`, `split_seen`, `join_seen`, `whole_seen`, `wrote_last`, `turn_last` | move | P | the same |
| `load`, `store`, `compare_exchange`, `fetch_add`, `fetch_sub` | instr | P | atomic instructions |
| `SeqCell` | name | P | the sequential cell of the model |
| `seq_share`, `seq_unshare` | move | P | the same |
| `seq_load`, `seq_store`, `seq_compare_exchange`, `seq_fetch_add`, `seq_fetch_sub` | instr | P | instructions at `seq_cst` |

**Group R adds** `retype` (instr: the same word) and `retype_same`,
`retype_retype`, `address_retype` (facts).

The four externs of `examples/files.lus` (`File`, `Open`, `fopen`, `fclose`)
are a program's own calls to C and stay.

### 5.3 The count

| | Externs | Names | Checker | Assumed |
|---|---|---|---|---|
| today | 247 | 70 | 3 | 174 |
| go | 41 | 25 | 2 | 14 |
| come | 8 | 3 | 0 | 5 |
| after | 214 | 48 | 1 | 165 |

The 14 assumed that go: `cell_of_offset`, `bytes_len`, `from_to_bytes`,
`bytes_of`, `value_at`, `value_at_bytes_of`, `bytes_of_value_at`,
`bytes_of_address`, `unaligned_size`, `unaligned_align`, `open_heap`,
`close_heap`, `le_refl`, `le_trans`. The 5 that come: `unrep_rep`,
`retype`, and its three laws.

The drop in assumed laws is small, and it is the honest answer to the
challenge of `findings.md`. The rest are true primitives: a load and a
store; the tokens of memory and of concurrency, whose meaning is the
resource algebra of the model; and the native integers. Defining an
`Access` in Luminus would need the logic of the model inside the language.
The large gain is elsewhere: `Valid`, `Kept`, `Filled`, `NoSize` and `size`
were counted as names, with no statement to prove, and they were trusted
kernel code. That code is what goes.

## 6. Costs and risks

### 6.1 The seven costs, each with a verdict

**(a) Reflection over symbolic lists.** The judgments read `contents(l)`,
`append`, lengths not known and facts in scope, not closed data. A decider
run by conversion would need each term reified into a syntax type, an
interpretation function that converts back to the term, a decision function
and its soundness lemma: four pieces for each judgment, with a reifier in
the checker. That is not the design. A hole is proved by construction: a
chain of lemmas over the goal's own terms (`filled_append(..)`,
`valid_numbers(..)`), as 3.2 and the steps of the contents prove theirs
today, and computation only where the data is closed (`has_array(layout(T))`,
a written list). No syntax type and no interpretation function exist. The
machinery is the definitions and their lemmas, in the library: for
`Filled`, about 10 lemmas (estimate 150 to 300 lines); for `Valid` and
`Kept`, about 25 (estimate 800 to 1,400 lines). The builder of the terms is
in `lus_decide`, beside the builder of 3.2's terms, and is not trusted.
**Verdict: acceptable, and smaller than reflection.**

**(b) The evaluator.** The kernel has two. `eval` and `whnf` are lazy, over
environments, with a cache of weak head normal forms for one definition, at
most 1,000,000 steps for one outermost conversion and a depth of 10,000.
`strict` is a machine with its own stack, for `const`, at most 10,000,000
steps. The new work is linear walks: a layout, and a list of contents at
most as long as a buffer. `whnf` does that at a few steps a cell. What it
needs: the rules of `layout`, `rep` and `unrep`; and a cache of the layout
of a closed type for the whole run, not for one definition, since a layout
is the same everywhere. No bytecode machine and no native compiler, so no
trust moves the way `vm_compute` moves it in Coq. A long closed check, if
one ever comes, runs on `strict`, which is trusted already. **Verdict:
nothing new to trust.**

**(c) A buffer of 4096 bytes.** By the form of its bytes:

| The bytes | The term | Its size |
|---|---|---|
| `to_bytes(cells)` of an `Array(u8, 4096)` at its own type | `valid_to_bytes(..)` | constant |
| `contents(numbers(values))` from `freeze_bytes` or a device | `valid_numbers(.., plain: .Refl, long: _)`; `plain(layout(T))` reads the element once | constant |
| `[.Uninit; 4096]` | none: `as_uninit` owes no `Valid` | constant |
| `append` of pieces cut and mended | one lemma for each `append` | the length of the expression, not of the buffer |
| 4096 bytes written out in a literal | a boolean check on the list, read back by one lemma | constant; about 4096 times a few steps of `whnf` |

The checker's decider is linear in the same things. **Verdict: no
quadratic term; the only linear check is on a list the program wrote out.**

**(d) The errors still need a decider in the checker.** LUS3005 names the
byte, LUS4005 the empty cell, LUS3003 the field with a size: the deciders
of `lus_core` stay (`valid.rs` 2,214, `filled.rs` 693, `check/nosize`).
They gain the builder. Estimates: the builder 800 to 1,200 lines of Rust;
the definitions and lemmas 1,200 to 2,000 lines of Luminus; the kernel 3,100
lines fewer. The total stays about the same, between 100 lines fewer and
900 more. What changes is where the code is: the trusted part shrinks by
3,100 lines, and what is added is checked or untrusted. **Verdict: no
shrink in total; the gain is in the trusted base, which is the point.**

**(e) `Byte` or `View` as data.** A defined type keeps the bits only where
its layout and its LLVM type are those of the declared one:

| Definition | Sound | Why |
|---|---|---|
| any `0 type`: `Part`, `View`, `Write`, `Region`, `ThreadId`, `Name` | yes | no bits at all |
| `Heap = tracked type { Heap }` | yes | no bits; the model reads `Heap` as `True` |
| `Byte = * type { Number(n: u8), Piece(0 of: Ref(T), 0 k: Nat) }` | no | two constructors whose results unify need a tag (3.3): two words, and `.Piece` holds nothing to match on |
| `Byte = * type (bits: u8, 0 origin: Origin)` | no | one byte, but lowered as a `u8`: an `i8` load with `noundef` strips the provenance of a piece and makes an undefined byte poison, and `value` is a `freeze` where `Byte` is `i8` |
| `Ref` as a record over `u64` with an erased block | no | `ptr` becomes `i64`: every use an `inttoptr`, and LLVM's alias analysis is lost |
| `Access` as an access to bytes | no | the bytes forget erased fields: with `(0 ghost: Nat, x: u64)` a program would rewrite `ghost` for free; the model keeps the erased part in ghost state |
| `Integer`, `Unaligned`, `Thread`, `Str` | no | each is a layout or a lowering no definition states |

**Verdict: `View`, `Write`, `Part`, `Region`, `Heap` become data; `Byte`,
`Ref` and the tokens stay.**

**(f) The work bound.** A definition of the library is checked within the
10,000,000 calls of LUS9002, and `work.rs` pins a hard case at 2,500,000. The
lemmas here are inductions on `Layout` and on lists, each small; a long
proof is split into private helpers, as `findings.md` says the library
already does. At a use, the kernel checks a chain of lemma applications;
each conversion is on one layout or one list, far below its 1,000,000
steps. The checker does not check the term it builds a second time, so its
own count does not grow by the term. **Verdict: no limit is near; the pilot
measures it.**

**(g) The time, against what it buys.** Estimates, in weeks of one lane:

| Step | Weeks |
|---|---|
| 0, each item (parts, views, regions, `retype`, `Lex`, lengths) | 0.5 to 1 each, in parallel |
| 1, `layout` and `size`, `align` | 1 to 2 |
| 2, the pilot on `Filled` | 1 to 2 |
| 3, `NoSize` | 0.5 |
| 4, `to_bytes`, `from_bytes` | 1 to 2 |
| 5, `Valid` | 2 to 3 |
| 6, `Kept` | 1 to 2 |
| 7, the model | 2 to 4, beside 4 to 6 |

About 10 to 16 weeks in all. What it buys: 3,100 lines of trusted kernel
fewer, in the code where every recent hole was; one definition of `Valid`,
`Kept` and `Filled`, read by the checker, the kernel and the model alike, so
no "two readings" of bytes can disagree again (the two statements the model
refuted were such a disagreement); 41 externs and 14 assumed laws fewer.
What it costs: a slower kernel, bounded by the rule of the pilot; a new
primitive the backend has to agree with; about 2,000 more lines to keep.
**Verdict: worth it for the bytes and `Filled`; the formation judgments are
left as they are.**

### 6.2 Check time

Measured on this tree, release, a loaded machine (load average 14):
`lus check` over `std` and `examples` took 14.1 s in all and 1.9 s in the
kernel; the owner's figure is 12.8 s. A hole of `Filled` at a type with no
array becomes one lemma and one conversion of `has_array(layout(T))`,
cheaper than the walk of `filled.rs`. A hole over a list of contents
becomes a chain as long as the list's expression. The risk is the number of
conversions of layouts; the cache of the layout of a closed type for the
run takes it. The rule of the pilot bounds the rest (section 8).

### 6.3 Conversion of `layout` and of the definitions

- `layout(T)` reduces lazily, one former at a time (3.2). A closed layout is
  cached for the run, by the type's term.
- `rep` reduces at a scalar and a record whatever the value, and at a type
  with a tag only on a constructor. A list stays a `map_contents` of it.
- Sizes and offsets are closed numbers computed natively.
- Proof terms are shared in the store: a chain names the goal's subterms by
  id, and the decided node keeps conversion by goal, so a term is compared
  through its goal and never walked twice.

### 6.4 What the model proves then

It shrinks to the primitives:

- it loses the lemmas of the 14 assumed externs that go;
- it proves `unrep_rep` (it has `ty_agree`) and the three laws of `retype`
  (a location has no type, so each is `eq_refl`);
- it reads `Part`, `View` and `Write` through the data: `Qp` and `gmap loc
  time` against the Luminus data, one isomorphism each;
- it reads `Valid`, `Kept` and `Filled` as the Luminus definitions, written
  once in Rocq from `Layout` and checked against `struct_offsets` and
  `ty_bytes` of `types.v`, and proves `as_value` and `as_full_bytes` over
  them. Where its reading is narrower today (`as_value` is "less"), the
  definition the language takes is the one the model proves: a filled
  value, and no erased field.

### 6.5 What the backend needs

The backend lays out types in `lus_backend/src/layout.rs` and
`lower/leaves.rs`, from section 5. The kernel's `layout` and the backend's
have to agree, or a proof speaks of another layout than the one that runs.
How it is checked:

1. One text: section 5 of `lang.md`.
2. The kernel gives back, with its yes, the layout of every closed type it
   reduced `layout` at, as `Layout` values.
3. The lowering compares each with its own layout of that type, and refuses
   to build on a difference, as a fault of the compiler (LUS9003). It is
   always on, and costs a table lookup for each type.
4. A test lays out every closed type of `std/`, `examples/` and
   `compiler/tests/build/` with both, and compares; the tests of
   `layout.rs` against `clang` stay.

### 6.6 Other risks

- **The level of `Layout`.** It holds a `Type`, so it is one level up; a
  `Ref` to a type of a higher level has an unknown target (open question
  5).
- **Dependent fields.** A `Ref` whose target mentions another field has
  `Address(.None)`, and the first two cases of the bound fail there, as they
  do in the kernel today. To be confirmed on the library in step 5.
- **The prelude grows.** `Layout`, `Rep`, `layout`, `rep` and `Filled` are
  in the prelude, before `Full`. `Scalar(T, ..)` names the machine types by
  the type itself, so the prelude needs nothing of `machine.lus`;
  `to_bytes`, `Valid` and `Kept` are in `bytes.lus`, after it.
- **The decided node.** Comparison by goal is sound only where a goal has
  one proof up to what it gives. `valid_unique` carries it for `Valid`;
  `Filled`, `Kept` and `NoSize` give nothing.

## 7. What changes in `lang.md` and `rationale.md`

Each step edits its sections, so the text and the library stay in step.

- **0.** The trusted list: `Valid` leaves it; "the table of layouts"
  becomes the primitive `layout` with `rep`, `unrep` and their law; the
  checker's judgments are `depth`, `Splits` and `Objective`.
- **2.10.** `size` and `align` are definitions over `layout`; `Part` is
  data, with its literal the constructor in lowest terms; `retype`, and
  `bytes_of`, `value_at`, `at_cell` defined from it; `to_bytes` and
  `from_bytes` definitions.
- **3 (intro).** The holes of `NoSize`, `Valid`, `Kept` and `Filled` are
  proved with terms; the evidence of a decided term may be a term.
- **3.1.** `Filled` is a definition, its rules the cases of the
  definition; `Lex` is a constructor over two holes; parts are read from
  the data.
- **3.3.** `NoSize(T)` is `Eq(size(T), 0)`. The tag rule moves to the
  description of `layout`.
- **3.5.** `Valid` and `Kept` are definitions; the rules stay as their
  cases; a field whose target mentions another field is said.
- **4.10.** `View` and `Write` are data; `le_refl` and `le_trans` lemmas.
- **4.2.** `Heap` and `Region` are data.
- **5.** `layout` is the layout of this section, and the backend checks it
  against its own (6.5).
- **6.** The new names of the prelude.
- **8.** No new code: a disagreement of layouts is LUS9003.

`rationale.md` gains an entry in each of those sections: the decision, the
reason, and what was rejected (reflection by syntax types; `Byte` and
`Access` as data; the formation judgments as definitions).

## 8. A staged plan

Each step leaves `compiler/check.sh` green, deletes what it replaces, and
moves no code that a later step deletes. Each edits `lang.md`,
`rationale.md` and the library with its code.

**Step 0. Independent, small, in parallel with step 1.** Each is one
change:

- 0a. `Part` is data. Delete `part_rule`, `part_function` and
  `forms::part_value` in the kernel, and their twins in `lus_core`. Tests:
  `lus_kernel/tests/parts.rs` on the definitions; the agreement of the two
  readings of 3.1 on 2,000 random goals over parts.
- 0b. `View` and `Write` are data; `le_refl`, `le_trans` proved. Tests: the
  library and the four examples of threads.
- 0c. `Region` and `Heap` are data; the four heap externs defined. Tests:
  the build cases.
- 0d. `retype`. Tests: `tagged`, `halves`, `words`, the build cases of
  bytes; the backend's table loses `bytes_of` and `value_at` and gains
  `retype`.
- 0e. `Lex` is a term. Delete `prove_lex` and `Evidence::Lex`. Tests: the
  measures of `binary_search` and every loop with two.
- 0f. The length of a list given for an array is a decided hole the checker
  writes. Delete the reading of lengths in `cells.rs`. Tests: every list
  the library gives for an array; the mutant of the false `array_len` equation.

**Step 1. `layout`.** Add `Layout`, `size_of`, `align_of` to the prelude
and `layout` as a primitive in both checkers: the kernel's `size::layout`
and the core's `arith/layout.rs` write their result as a value. `size` and
`align` become definitions; `unaligned_size` and `unaligned_align` become
`.Refl`. Add `Evidence::Term`. Add the check of 6.5 in the backend. Delete
`layout_rule` and `layout_function`. Tests: `lus_kernel/tests/size.rs` on
the definitions; a new test that compares the layouts of both checkers and
of the backend on every closed type of the library and the build cases; a
mutant that changes one offset, refused at the build.

**Step 2. The pilot: `Filled`.** Add `Rep`, `rep`, `map_contents`,
`FilledRep` and the lemmas to the prelude; `Filled` becomes a definition;
the builder writes the terms. Delete `lus_kernel/src/filled.rs`,
`Evidence::Filled` and its arm. Measure, against step 1 on the same machine,
five runs each, the median:

1. the time of the kernel and in all, on `std` and `examples`;
2. the number of terms in the store, and the largest term of a hole of
   `Filled` against the size of its goal;
3. the lines of the kernel deleted and added;
4. the lines of Luminus added, and the most calls one of its definitions
   takes.

**Go** when all hold: the kernel at most 10% slower and the whole at most
3%; the store at most 5% larger and no hole's term above four times its
goal; at least 500 lines of kernel deleted for at most 300 added; at most
600 lines of Luminus, each definition far from LUS9002; every test green,
`kernel_library` empty, the mutants of `Filled` refused. **No-go** when the
time or the size is past twice its bound: the pilot is reverted by git,
`Valid` and `Kept` stay primitive, and step 1 stays for `size` and `align`.
Between the two, the owner decides.

**Step 3. `NoSize`.** `Eq(size(T), 0)`. Delete the `NoSize` half of
`size.rs` and `Evidence::NoSize`. In parallel with step 2. Tests:
`holes/ok` on `NoSize`, LUS3003 in `holes/fail`.

**Step 4. The reading of bytes.** `unrep`, `unrep_rep`, `serialize`;
`to_bytes` and `from_bytes` definitions; `bytes_len` and `from_to_bytes`
lemmas. Nothing in the kernel goes yet: `valid.rs` still reads
`to_bytes` by its own rule until step 5 deletes it, and it is not changed.
Tests: the cases of 3.5 on `to_bytes`, as holes; the build cases of bytes.

**Step 5. `Valid`.** The definition, its lemmas, `valid_unique`; the
builder. Delete the `Valid` half of `valid.rs` and `Evidence::Valid`.
Tests: every case of `lus_kernel/tests/valid.rs` rewritten as a hole over
source; the two refuted statements of `findings.md` as failing holes.

**Step 6. `Kept`.** The definition and its lemmas. Delete the rest of
`valid.rs` and `Evidence::Kept`. Tests: the cases of `Kept` in 3.5 and the
refuted `as_value` over pieces.

**Step 7. The model.** From step 4 on, beside 4 to 6: `Layout` and the
definitions in Rocq, `unrep_rep`, the laws of `retype`, the isomorphisms of
step 0, `as_value` over the definitions; delete the lemmas of what went.

The order removes the most trusted code first under the rule of the pilot:
step 0f and step 2 delete 1,100 lines before anything large is built on
`layout`, and steps 5 and 6 delete `valid.rs`, the largest piece. Steps 0a
to 0f run in parallel with each other and with step 1; step 3 with step 2;
step 7 with steps 4 to 6.

## 9. Open questions for the owner

1. **`Splits`, `Objective` and `depth`.** Keep them in the kernel as
   formation judgments beside `class`, or define them over a second
   description of types with a fact per declared former? Recommendation:
   keep them, and later share one walk with `class.rs`. The other way adds
   about forty assumed facts for 730 lines.
2. **`Heap` made from nothing.** `Heap = tracked type { Heap }` is sound
   today, since the model reads `Heap` as `True`. It closes the way to an
   allocator whose state is that token. Recommendation: make it data now; a
   stateful allocator declares its own `State`, as `Allocator(id)` already
   lets it.
3. **`rep` and `unrep` as part of `layout`.** The other way is a layout that
   carries projections and constructors as functions, which makes the
   kernel build terms of `match`. Recommendation: `rep` and `unrep`, with
   one law.
4. **A `Ref` whose target mentions another field.** Keep what the kernel
   does today: the first two cases of the bound fail there. Recommendation:
   say it in 3.5.
5. **The level of `Layout`.** `layout` describes types of the lowest level;
   a `Ref` to a type of a higher level has `to = .None`. Recommendation:
   accept it.
6. **`NoSize`.** No program of the library uses it. Recommendation: keep
   the name as `Eq(size(T), 0)`, so a program can still pin a layout.
7. **The thresholds of the pilot.** 10% of the kernel, 3% in all, 5% of the
   store, four times a goal. Recommendation: these, measured on an idle
   machine.
8. **`Exposed`.** The model reads it as `True`, so it could be `Unit`.
   Recommendation: keep it primitive; LLVM's provenance asks it, and the
   model is the weaker reading.
9. **The instructions of `machine.lus` with a body.** An instruction could
   carry its definition, which the kernel unfolds and the backend replaces,
   so `integers.rs` would go. It is the same trust in another place, and
   the test says native numbers stay. Recommendation: not in this change.

## 10. Decided

The owner's test stands (top of this file). The nine questions are settled
as recommended: `Splits`, `Objective` and `depth` stay in the kernel;
`Heap` becomes data; `rep` and `unrep` are the value half of `layout`, with
the one law `unrep_rep`; a `Ref` whose target mentions another field fails
the first two cases of the bound, said in 3.5; `layout` describes types of
the lowest level; `NoSize` is `Eq(size(T), 0)`; the thresholds of the
pilot are those of step 2, measured with no other check running;
`Exposed` stays primitive; no instruction gets a body in this change.
Step 1, then the pilot, first. Step 0 runs as lanes are free; 0f waits for
the two readings of an array, which touch `cells.rs`.
