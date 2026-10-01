# The model

The library of Luminus assumes facts about memory and about concurrency. Each
one is an `extern` in `std/`. This folder is the model that proves them: a
development in Rocq over Iris where each assumed fact is a lemma.

The logical root is `luminus`. A file `theories/a/b.v` is the module
`luminus.a.b`.

| File | What it holds |
|---|---|
| `ground.v` | One small lemma against each thing the model stands on. If it builds, the toolchain is whole. |
| `machine.v` | The machine: a cell, a run of cells, a load, a store, an allocation, a free, and the ghost state of a cell. |
| `types.v` | The reading of a type, of a content, of `Access`, `Alloc` and `Heap`. |
| `access.v` | The tracked moves and the tracked facts of an access. |
| `instructions.v` | The reads and the writes, and the addresses inside an array. |
| `heap.v` | The allocator, and the part of an `Alloc`. |
| `frozen.v` | `Frozen`, with `freeze`, `thaw` and `below_frozen`. |
| `builtin.v` | The cell of a local, the address of a field, the cut of a record by field with its shell, and its mend. |
| `adequacy.v` | Soundness: a program proved with the lemmas has no undefined behaviour. |
| `example.v` | Two small programs proved with the lemmas and nothing else, and safe by soundness. |
| `assumptions.v` | `Print Assumptions` on each lemma of the tables below. |

## The machine

The machine is the language of gpfsl, `gpfsl.lang`, with its memory ORC11 and
its logic iRC11. Nothing is added to the language and nothing is assumed of
it.

- **An address** is a location: a block and an offset. A block is one
  allocation. Two locations of two blocks are never equal. `l >> n` is the
  location `n` cells after `l`, in the same block.
- **A cell** holds one word: an integer, a location, or poison. Poison is
  what a cell holds before its first store.
- **A load** gives the word of the cell. **A store** puts a word in it. A
  load that is not atomic and races with a store, and two stores that race,
  are stuck.
- **An allocation** of `n` cells, `n` above zero, makes a new block of `n`
  cells that hold poison. **A free** takes a whole block. A load or a store
  in a block that was freed is stuck.
- **Undefined behaviour** is a stuck step. A lemma of an instruction proves
  that the step is not stuck.

In the logic, `l ↦{q} w` is the part `q` of the cell `l`, which holds `w`.
Any part loads; the part 1 stores. `†l…n` is the right to free the block of
`n` cells at `l`. `machine.v` builds five things on them:

- `cell l q w` is `l ↦{q} w` with a mark that never goes: the cell is inside
  an allocation, whose first cell and length the mark names. `cells l q ws`
  is a run of cells from `l`, one for each word of `ws`.
- `fill l q b` is the part `q` of one mark for each cell. It is ghost state
  and no state of the machine: a value that moves out of a cell leaves its
  word there. The mark is a number. 0 is a full cell. A number above 0 is an
  empty cell, and says how the content spells it: 1 for an empty cell, and
  one more for each array around it that is empty as a whole. Two parts of
  a mark agree, and the whole part changes it. `fills l q bs` is the marks
  of a run.
- `tower c q o xs` is the part `q` of the erased part of the cell `c`: one
  erased value at each level from `o`, those of `xs`. An erased value is a
  tree over the atoms `mem_atom`, a type the program fixes. Two parts of a
  level agree, and the whole part changes it. `towers l q gs` is the towers
  of a run, each from level 0. A new cell has every level, blank.
- `block l n q` is the part `q` of the right to free. The token of the
  machine is not cut by part, so the parts are counted in ghost state, and
  the whole is the token.
- A value of several cells is loaded and stored cell by cell. The language
  of the machine has no tuple, so `loads l n Φ` says that the `n` loads from
  `l`, each run to its end before the next, give words that satisfy `Φ`, and
  `stores l ws Φ` the same for the stores of `ws`. With one cell they are
  the load and the store. `Φ` holds after an update of ghost state, which
  is where a cell goes from full to empty and back.

**Why this ground.** The rules of threads, of invariants and of the weak
orders are proved later over the same machine, and iRC11 is the logic that
has them. Its points-to has a part, its accesses that are not atomic are
stuck when they race, and its atomic accesses have the four orders. So what
this part proves of a cell stays true when a second thread and a `.Relaxed`
load come in, and nothing here is proved twice. A heap of our own over plain
Iris would be smaller, and would be thrown away at the first weak order.

**What it costs.**

- A proposition is a `vProp`: it may depend on what the thread has seen.
  An access is such a proposition. What is put in an invariant has to be
  cut from the thread first, with `@{V}`, as `Frozen` does.
- A cell holds a whole word. The machine has no byte, no width and no
  padding, so a size is a count of cells and the layout in bytes is outside
  the model (below).
- A location has no number. The machine has no cast from an address to an
  integer, so `address`, `with_address`, `expose`, `from_exposed` and `==`
  on two addresses have no step to be a lemma of, and alignment cannot be
  said.
- An allocation never fails and is never resized, so `alloc` and
  `resize_array` are small programs over it: `alloc_cells`, which may
  refuse, and `resize`, which allocates, copies and frees.
- The points-to has no part that is given up for ever. `Frozen` is an
  invariant that keeps a part, so `thaw` and `below_frozen` are updates
  under a mask.
- The invariants of gpfsl are those of Iris, with the later modality.

## The reading of each type

A type of the language is a `type`: a set of values, a count of cells, a
relation, the marks of the cells, and the erased part of a value.

```
ty_car     : Type                           the values, as a content names them
ty_size    : nat                            the cells it takes
ty_rep     : ty_car → Qp → list val → vProp
ty_fill    : ty_car → list nat              the mark of each cell of a value
ty_empty   : list nat                       the mark of each cell, empty
ty_heights : list nat                       the levels of each cell
ty_ghost   : ty_car → list (list erasure)   the erased part, by cell and level
ty_code    : ty_car → erasure               the erased part, as one value
```

`ty_rep v q ws` says that `ws` are the words of `v` in the program, and
holds the part `q` of every token `v` holds. An erased field is in the value
and has no word. A token in the value has no word and is in `ty_rep`.
`ty_fill v` is one mark for each cell: a value fills its cells, but for an
array, whose value has an empty cell where its element is empty.

A type has three laws, and every lemma below holds of every `type`:

- `ty_fill_mark`: no value marks its cells as the empty content does, nor
  as an empty array around it does.
- `ty_agree`: a value is known from its words, its tokens, its marks and
  its erased part. `ty_code` is read only for a type of no cell.
- `ty_join`: two parts of the tokens of a value join.

| The language | The model |
|---|---|
| `Ref(T)` | a location. Its word is never the word of zero, and `Option(Ref(T))` is one word, zero for `.None`. |
| `Content(T)` | `content T`: `Uninit` or `Init v` |
| `Part` | `Qp`, the positive rationals. `part_sum` is `+`, `part_of` is `*`. |
| `size(T)` | `ty_size T`, counted in cells and not in bytes. The library reads one thing of it, whether it is zero, and a type takes no cell when it takes no byte. |
| `at_cell(at, i)`, `at_offset(at, from, count)` | `at_cell T l i` and `at_offset T l from`: `l >> (i * ty_size T)`. The count of a range is in its type only. |
| `Access(at, content, part)` | `access T l c q`: the part `q` of the cells at `l` with the words the content says, of the tokens the content holds, of the marks `content_fill T c`, and of the towers `content_ghost T c` |
| `Shell(at, content, part)` | `shell Ts l c q`: on each cell of the record, the part `q` of the level above the levels of its field, which holds the fields of `c` as erased values |
| `Alloc(at, by = heap, part)` | `alloc T l q`: `block l (ty_size T) q` |
| `Frozen(at, content)` | `frozen T l c`: `∃ V, ⊒V ∗ inv memN (∃ q, @{V} access T l c q)`, an invariant that keeps some part of the access for ever |
| `Heap` | `True`. The allocator of the machine keeps nothing. |
| a value of `T` held by the program | its words `ws`, with `ty_rep v 1 ws` |
| `T: * Type` | `Copy T`: `ty_rep` is persistent and no part changes it |
| `Splits(T)` | `Splits T`: `ty_rep` is fractional in the part |

An empty content says three things. `content_rep T Uninit q ws` says only
that `ws` has the length of `T`: an empty cell holds words nobody knows.
`content_fill T Uninit` is `ty_empty T`: every cell is marked empty.
`content_ghost T Uninit` is blank at every level. So `.Uninit` and
`.Init(v)` are two states, two parts of one cell agree on which it is, and
only the whole access goes from one to the other.

**The erased part.** A content names more than the words of its cells: an
erased field of a record, and whether an empty array is `.Uninit` or
`[.Uninit; n]`. Two accesses at one address agree on all of it (`agree`), so
it is kept in ghost state with the part of the access: any part reads it,
the whole changes it.

- A record keeps its fields as erased values at one level above the levels
  of its fields, on each of its cells. Cells nest, the first cell of a
  record is the first cell of its first field, so a cell has a level for
  each record around it.
- An array keeps nothing of its own. Its erased part is that of its
  elements, so an array of one cell is that cell, and an array is its
  ranges. What tells `.Uninit` from `[.Uninit; n]` is the mark of each
  cell, which is one more under an array that is empty as a whole.
- A type of no cell has no level. Its erased part is in the record around
  it. Alone, it is in no access: `erased_any`.

The types the lemmas are stated over:

- `word A f` is one cell whose word is `f a`, with `f` injective: `int`,
  `ref`, `option_ref`.
- `erased A f` is a value with no cell. `f` is the erased value it is.
- `record Ts` is the fields `Ts` in the order they are declared. Its words
  are the words of its fields, one after the other.
- `array T n` is `n` times `T`. Its value is the list of the contents of
  its elements.
- `token P p` is a token with a part, held in a content: no cell, and
  `P (q * p)` at the part `q` of the cell. `P` is any family whose parts
  join. `access_token` and `alloc_token` are the two of memory, and `Stake`
  and `Device` are read the same way, by a family that is fractional.
  `whole_token P` is a token with no part: it is in a content only at a
  part that is not below 1.

**The layout is a parameter.** The language trusts its table of layouts, so
the model does not compute one. The layout of a record is the list `os` of
the offsets of its fields, in cells, and a lemma on a record takes it with
one property, `tiles 0 Ts os`:

- the first field is at offset 0;
- each next field starts where the one before it ends.

So the fields are apart, inside the record, and cover it. The model has no
padding: the machine has no byte, and a cell is a word of a field. So the
shell of the model is the erased fields alone. For an array the model fixes
what the language states: element `i` is at `i * ty_size T`, and the array
takes `n * ty_size T` cells. A `word` is one cell. The table of the backend
counts bytes and the model counts cells. The model speaks of a target as
far as each cell of the model is a range of bytes of its own.

## The form of a statement

An `extern` of `std/memory.lus` is of one of three kinds, and each kind is
read one way. In every lemma a binder of the signature that is in the
program or erased is a variable of the lemma, a token taken is on the left,
and a token given is on the right. A proof the signature takes, such as
`inside: Lt(nat(i), n)`, is a hypothesis of the lemma. An equation the
signature gives, such as `same: Eq(.Init(got), content)`, is in what the
lemma concludes: the content on the right is written with the value the
equation names.

- **An instruction** runs. Its lemma is a specification of the steps of the
  machine it is, for every thread `tid` and every mask `E` that holds
  `histN`:

  ```
  tokens taken -∗ (∀ result, tokens given -∗ Φ result) -∗ WP e @ tid; E {{ Φ }}
  ```

  or the triple `{{{ tokens taken }}} e @ tid; E {{{ result, RET result;
  tokens given }}}`, which says the same. An instruction on a value of
  several cells has `loads` or `stores` in the place of the `WP`. The lemma
  says that the steps are not stuck, so the instruction has no undefined
  behaviour.
- **A tracked move** runs no code. Its lemma is an update with no step:

  ```
  tokens taken ⊢ |={E}=> tokens given
  ```

  for every mask `E` that holds `memN`. Most are proved as the entailment
  `tokens taken ⊢ tokens given`, and the moves of the whole access that
  change its marks or its erased part as `⊢ |==>`: both are stronger. A cut
  and its mend are the two directions of one `⊣⊢`.
- **A tracked fact** takes tokens and gives them back with a fact. Its
  lemma is an entailment into the fact:

  ```
  tokens ⊢ ⌜fact⌝
  ```

  A fact is persistent, so the tokens are kept: `P ⊢ ⌜φ⌝` gives
  `P ⊢ P ∗ ⌜φ⌝`. `below_frozen` opens an invariant, so it is an update that
  gives the access back with the fact.

A lemma has the premises of its signature, all of them and no other. The
logic is affine: a lemma may drop a token. So a premise that is there only
to keep a token from being dropped is in the lemma and is not used. The
same of a bound that keeps an address inside its array: the machine adds
any offset. The table says which.

## The lemmas

Each `extern` of `std/memory.lus` that speaks of memory, and each form of
memory the checkers have built in, with the lemma that proves it. `Print
Assumptions` says "Closed under the global context" of each: see
`assumptions.v`. Every lemma is its signature. The last column names a
premise of the signature that the proof does not use.

| Extern | Lemma | File | Not used |
|---|---|---|---|
| `read` | `read` | `instructions.v` | |
| `move_out` | `move_out` | `instructions.v` | |
| `write` | `write` | `instructions.v` | |
| `set` | `set` | `instructions.v` | `T: * Type` |
| `read_at` | `read_at` | `instructions.v` | `inside` |
| `move_out_at` | `move_out_at` | `instructions.v` | `inside` |
| `write_at` | `write_at` | `instructions.v` | `empty` |
| `set_at` | `set_at` | `instructions.v` | `T: * Type` |
| `index` | `index`, with `at_cell` | `instructions.v`, `types.v` | `within` |
| `slice` | `slice`, with `at_offset` | `instructions.v`, `types.v` | `fits` |
| `offset_of_offset` | `at_offset_at_offset` | `access.v` | |
| `cell_of_offset` | `at_cell_at_offset` | `access.v` | |
| `offset_whole` | `at_offset_0` | `access.v` | |
| `forget` | `forget` | `access.v` | `T: * Type` |
| `forget_at` | `forget_at` | `access.v` | `T: * Type` |
| `spread` | `spread` | `access.v` | |
| `gather` | `gather` | `access.v` | |
| `split_part` | `split_part` | `access.v` | |
| `join_part` | `join_part` | `types.v` | |
| `cut` | `cut` | `access.v` | |
| `mend` | `mend` | `access.v` | |
| `as_cell` | `as_cell` | `access.v` | |
| `as_array` | `as_array` | `access.v` | |
| `freeze` | `freeze` | `frozen.v` | |
| `thaw` | `thaw` | `frozen.v` | |
| `leak` | `leak` | `heap.v` | |
| `split_alloc` | `split_alloc` | `heap.v` | |
| `join_alloc` | `join_alloc` | `heap.v` | |
| `bounded` | `bounded` | `access.v` | |
| `apart` | `apart` | `access.v` | |
| `apart_ranges` | `apart_ranges` | `access.v` | |
| `agree` | `agree` | `access.v` | |
| `below_frozen` | `below_frozen` | `frozen.v` | |
| `size` of an array | `array_sized` | `access.v` | |
| `alloc` | `alloc_spec` | `heap.v` | |
| `alloc_array` | `alloc_array` | `heap.v` | |
| `resize_array` | `resize_array` | `heap.v` | `spare` |
| `free` | `free` | `heap.v` | |
| `free_array` | `free_array` | `heap.v` | |
| `move_array` | `move_array` | `heap.v` | |
| `alloca` | `alloca`, ended by `local_end` | `builtin.v` | |
| the cell of a local | `local_begin`, `local_end` | `builtin.v` | the content of the end |
| the address of a field | `field`, with `at_field` | `builtin.v` | |
| the cut of a record by field | `record_cut_mend`, `record_uninit_cut_mend`, left to right | `builtin.v` | |
| the tokens of a record, at its cut | `accesses_token`, `accesses_whole_token`, `accesses_erased` | `builtin.v` | |
| the mend, where each field holds what it was cut with | `record_cut_mend`, `record_uninit_cut_mend`, right to left | `builtin.v` | |
| the mend at part 1 | `record_mend_whole`, `record_uninit_mend_whole` | `builtin.v` | |
| a token inside a content | `token_out`, `access_token_out`, `alloc_token_out`, `whole_token_out` | `builtin.v` | |
| a piece of an array | `piece`, `piece_same`, `cell_piece` | `access.v` | |

The lemmas on a record take the layout: `tiles 0 Ts os`.

What each row says, where the name does not:

- **`spread` and `gather`** take the whole access and are updates: they
  change the mark of each cell.
- **`split_part` and `thaw`** take `Splits T`. `join_part` takes nothing of
  the type.
- **`bounded`, `apart`, `agree` and `below_frozen`** take a cell,
  `0 < ty_size T`. `apart_ranges` takes two ranges of one array that are
  not empty, of a type that takes a cell, and gives: from `j < i + m`
  follows `j + k ≤ i`.
- **`agree`** holds at every type that takes a cell: two accesses at one
  address have one content, with its erased fields and with the way an
  empty array is spelled.
- **The cut of a record** gives its shell, one access for each field, and
  through them each token the record holds: a token with a part at its part
  scaled by the part of the record, a token with no part as itself and only
  where the record is whole. An erased field gives nothing: the shell keeps
  it.
- **The mend** takes the shell and the fields. Where the fields are those
  of the content of the shell, it gives that content back, at any part,
  part 1 too. Else it takes part 1, and gives the constructor applied to
  the fields as they are, with any erased fields.
- **A piece of an array.** `piece` is `cut` twice and `mend` twice with the
  laws of addresses: the piece of `count` cells from `from` is at
  `at_offset T l from` with the content `take count (drop from cs)`, and
  put back with the content `r` it gives `take from cs ++ r ++ drop (from +
  count) cs`, which is `cs` when `r` is what was cut (`piece_same`).
  `cell_piece` is the piece of one cell with `as_cell` and `as_array`: the
  cell `i` is at `at_cell T l i` with the content `cs !! i`, and put back
  with `c'` it gives `<[i := c']> cs`.

Beside these: `at_cell_inj` says that two cells of an array of cells are
one address only at one index. `read_one` and `store_one` are the read and
the write of one cell as a triple. `access_update` is the whole access
going to another content of the same words. `shell_split` and `shell_agree`
say that a shell is cut by part and that two parts of it name the same
erased fields. `whole_token_not_below` says that no access below part 1
holds a token with no part. `alloc_whole_alone` says that the whole `Alloc`
is never held beside a part of it.

### Why a statement asks what it asks

Each of these is a lemma, and each shows that a premise is needed.

- **A cell.** An access to no cell is nothing: `unbounded_empty` gives the
  access to an empty array at every address and at every part, and
  `frozen_empty` gives its whole access beside its `Frozen`. So `bounded`
  and `below_frozen` are false of an empty array. `disagree_empty` and
  `erased_any` name any erased value in a cell of no size, so `agree` is
  false there too.
- **The mend below part 1 compares the fields.** `shell_stale` cuts a whole
  record and writes a field: the shell still names the content of the cut.
  That is sound at part 1, where the mend does not read the content of the
  shell. `mend_unchecked_false` proves `False` from a mend that would give
  back the content of a shell without asking that the fields are those of
  that content: the stale shell and the field are cut by part, one half is
  mended, and it disagrees with the other half of the field.
- **`Splits T`.** A content that holds a token with no part is in an access
  only where the part is not below 1 (`whole_token_out`), so there is
  nothing to cut.

### What a lemma says less than its signature

- `Alloc(at, by, part)` is read for `by = heap`. `free_libc` has no lemma.
- `join_part` of two whole accesses to a cell of no size, whose content
  holds a token with no part, gives one access at part 2 with one content:
  one of the two tokens is dropped. The logic does not see it. The count of
  the checker does, if it ever proves the two addresses equal.
- `address`, `with_address`, `expose`, `from_exposed`, `eq_ref` and the
  alignment of `placed` have no lemma: an address of the machine has no
  number. `access_in_block` is the rest of `placed`: the address of an
  access is not the zero, and each of its cells is inside an allocation.

## Soundness

`adequacy.v` ties the lemmas to the machine.

```
Theorem soundness (A : Type) (e : expr) (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ), mem_atom = A →
    ∀ tid, heap -∗ WP e @ tid; ⊤ {{ v, ⌜φ v⌝ }}) →
  safe e φ.
```

The premise is a proof of the program: for every signature that has the
model, with the erased atoms `A`, the program has a weakest precondition
from the `Heap` alone. Such a proof has the lemmas of the model and the
rules of the logic, and nothing of the state of the machine.

`safe e φ` says: start the machine with the one thread `e`, which has seen
nothing, and a memory with no cell. After any number of steps of any of its
threads, in any order, no thread is stuck: each is a value or has a step.
And where the first thread has ended, its value satisfies `φ`.

A stuck thread is undefined behaviour. On this machine it is:

- a load, a store or a free of a cell that no allocation made, or of a cell
  of a block that was freed: use after free and double free.
  `load_no_cell_stuck` and `free_no_cell_stuck` are two of these steps the
  machine does not have;
- a load that is not atomic and races with a store, and a store or a free
  that races with any access;
- an operator, a branch or a call on poison: the word of a cell that was
  never written is used;
- an operator on words it is not defined on.

A cell that a value moved out of still holds its word, so the machine does
not see that it is empty. That no program reads such a cell is what the
logic says: `read` and `move_out` ask a full content, and no lemma gives one
for a cell that is empty.

The proof is the adequacy theorem of gpfsl, `noprol_adequacy_no_time'`, at
the signature `memΣ A`: the ghost state of the machine, the shares of the
right to free, the marks, and the towers. The model allocates no ghost
state before the program runs: every name is kept in the mark of a cell,
which an allocation sets.

`one_cell_safe` and `two_fields_safe` in `example.v` are the theorem used
on the two programs.

## Versions

| | |
|---|---|
| OCaml | `ocaml-variants.4.14.4+options` with `ocaml-option-flambda` |
| Rocq | `rocq-core.9.2.0`, with `rocq-stdlib.9.1.0` |
| Elpi | `elpi.3.7.3`, `rocq-elpi.3.5.1` |
| std++ | `rocq-stdpp.dev.2026-09-17.0.d510b616` |
| Iris | `rocq-iris.dev.2026-09-24.0.8e490959` |
| gpfsl | `coq-gpfsl.dev.2026-09-25.0.48b7183f` |

`luminus-model.opam` states the same versions and is what the switch is made
from.

gpfsl is the constraint. Each of its versions names one version of Iris, and
each Iris names one std++, so the three move together. Rocq 9.2.0 is the
release that gpfsl and Iris both build in their own tests. The opam files
allow Rocq 9.3, but gpfsl is not tested on it.

gpfsl holds the memory model ORC11 in `gpfsl.orc11` and the logic iRC11 in
`gpfsl.base_logic`, `gpfsl.logic` and `gpfsl.gps`. What Compass adds to the
logic is installed too: the view-at modality in `gpfsl.base_logic.vprop`,
objective invariants in `gpfsl.logic.invariants`, atomic points-to in
`gpfsl.logic.atomic_ops`, and logically atomic triples in
`gpfsl.logic.logatom`. The event graphs, the histories and the
specifications of Compass are in the folder `gpfsl-examples` of the same
repository. The opam package does not install that folder. It builds on this
switch: in a copy of the gpfsl sources at the commit `48b7183f`, run
`opam exec --switch=luminus-model -- ./make-package gpfsl-examples -j`.

## Making the switch

These commands need `opam` 2.1 or newer and nothing else. They do not edit
any shell file.

```
opam init --bare --no-setup
opam repo add coq-released https://coq.inria.fr/opam/released --dont-select
opam repo add iris-dev https://gitlab.mpi-sws.org/iris/opam.git --dont-select
opam switch create luminus-model --empty --repos default,coq-released,iris-dev
opam install --switch=luminus-model --deps-only ./model
```

The last line is run from the root of the repository. It compiles OCaml,
Rocq, std++, Iris and gpfsl, and takes a while.

On macOS, `zarith` needs `gmp` and `pkgconf` from Homebrew first:
`brew install gmp pkgconf`.

## Building

```
opam exec --switch=luminus-model -- make -C model -j
```

`make -C model clean` removes everything the build wrote.

## Changing a version

Change it in `luminus-model.opam` and in the table above, then run the
`opam install` line again. Move std++, Iris and gpfsl together: take a
version of gpfsl, read the Iris it names in its opam file, and the std++ that
Iris names.

## Invariants by level

The library, `std/invariant.lus`, opens an invariant to its content itself.
Iris opens one to its content under a later. The folder
`theories/invariants/` builds invariants that open with no later, over Iris,
and proves the rules of the library for them: first in any logic that the
propositions of Iris embed into, then over the machine of this model, whose
propositions depend on what a thread has seen.

| File | What is in it |
|---|---|
| `world.v` | The construction, and the rules as lemmas, in any logic. |
| `logic.v` | The program logic over any machine, and its soundness. |
| `props.v` | A syntax for the content of an invariant. |
| `paradox.v` | Why `create` asks for the depth. |
| `plain.v` | The world over the propositions of Iris. |
| `machine.v`, `mutex.v` | A small machine with a sequential memory, and the `Mutex` proved safe on it. |
| `weak.v` | The world and the program logic over the machine of the model. |
| `soundness.v` | A program proved there never reaches a stuck state. |
| `tokens.v` | The tokens of memory as codes, the stamps, and what a content has to be. |

### The construction

Iris needs the later because its invariant holds any proposition, so the
type of propositions is stored inside itself. Two moves avoid that.

An invariant holds a code. A code is a value of a type that is fixed before
the logic is. Ghost state stores it as plain data, so two owners of a name
agree on the code itself, now. A `Universe` says what a code means,
`interp`, and when the depth of a code is below a level, `below`. Its one
law is that the meaning of a code depends on the masks it reaches and on no
other.

The meaning is found by recursion on levels. `mask f b` owns the contents of
every invariant of the family `f` of a level below `b`, all closed. The
content of an invariant of level `l` may speak of a mask only at a bound
below `l`. So the masks of the next bound are the masks of this one and one
more level, and nothing is circular.

The invariants are in families, and one recursion defines the masks of all
of them: a content of level `l` may speak of the masks of every family below
`l`.

- The family `Shared` holds the invariants of kind `.Atomic`. Between two
  steps of the machine all of it is kept beside the state of the machine,
  with every invariant closed. A step takes it, hands the mask of any bound,
  and takes it back.
- The family `Thread k` holds the invariants of kind `.Local(thread)` of the
  thread whose key is `k`. Nothing of it is beside the state: the thread
  holds it. All of it, closed, is `RootMask(thread)`.

`Mask(thread, bound)` is `mask f bound`. `open` is a plain entailment: the
mask is cut at the level of the invariant, the content is taken out, and
what is left of the upper part is `Opened`. No update, no step, no later.
An invariant is not opened twice because the mask that is left does not
reach its level.

A family keeps a content by `keep f P`. This is a choice of the logic. Over
the propositions of Iris every family keeps `P`. Over the machine of the
model the family `Shared` keeps `<obj> P`, which is `P` at every view, and
the family of a thread keeps `P`.

The logic of the machine is not changed: `lwp` is the weakest precondition
of Iris with one more proposition beside the state, over any language.

### The rules

`f` is the family of the invariant, `fam n`.

| The library | The lemma |
|---|---|
| `Invariant(name, P, kind, level)` | `invariant n c`, with `level n` and `fam n` |
| `Stake(name, part)`, `Permanent(name)` | `stake n (DfracOwn part)`, `stake n DfracDiscarded` |
| `Mask(thread, bound)`, `Opened(name, kind)` | `mask f bound`, `opened n c bound` |
| `RootMask(thread)` | `closed (Thread k)` |
| `Lt(depth(P), level)` | `below c (level n)` |
| `create` | `create` |
| `open`, `close` | `open`, `close` |
| `cancel`, `make_permanent` | `cancel`, `make_permanent` |
| a `Stake` cut and joined by part | `stake_split`, `stake_whole_exclusive` |
| the `Mask` going down and up | `mask_split`, `mask_lower`, `mask_S` |
| a `Mask` from the `RootMask` | `closed_mask` |
| the `RootMask` of a thread is held once | `closed_exclusive` |
| a fresh key for a new thread | `pool_take` |

Over the propositions of Iris, in `plain.v`: one atomic instruction while
open is `lwp_atomic`, tracked moves with no instruction are `lwp_tracked` and
`lwp_tracked_post`, a proof of the machine is a proof here by `lwp_base`, and
soundness is `plain_adequacy`. `client_safe` in `mutex.v` is that theorem
used: two threads add two to a cell in two writes under the mutex, a third
locks and checks that the cell is even, and no thread is ever stuck.

### Over the machine of the model

A proposition is a `vProp`. `vlwp tid E e Φ` is the weakest precondition of
gpfsl, in `vProp`, with the family `Shared` and the pool of keys beside the
state. A proof in `vProp` uses these.

| The rule | The lemma, in `weak.v` |
|---|---|
| `create`, kind `.Atomic` | `create_shared` |
| `open`, `close`, kind `.Atomic` | `open_shared`, `close_shared` |
| `cancel`, kind `.Atomic` | `cancel_shared` |
| `make_permanent` | `make_permanent` |
| one atomic instruction while open | `vlwp_atomic` |
| tracked moves with no instruction | `vlwp_tracked`, `vlwp_tracked_post` |
| a proof of the machine is a proof here | `vlwp_base` |
| sequencing and steps that touch no memory | `vlwp_bind`, `vlwp_pure_step`, `vlwp_value`, `vlwp_wand` |
| `fork`, with a `RootMask` for the new thread | `vlwp_fork` |

**What a content has to be.** `open_shared` gives the content at the view of
the thread that opens. `create_shared` and `close_shared` ask a content that
is objective: one that does not depend on what a thread has seen. The reason
is in one line: the thread that closes and the thread that opens next have
not seen the same writes.

- An access to a cell is not objective, nor is "the thread has seen `V`".
  `seen_not_objective` is the smallest content that is refused.
- `@{V} P` is objective whatever `P` is (`keep_shared_at`). This is
  `At(Q, w)` of the library: `Q`, published at the view `V` of the write
  `w`. A thread that has seen `V` takes `Q` out (`at_elim`), any thread puts
  `Q` in at a view it has seen (`at_intro`), and a stamp moves to a later
  view (`at_mono`).
- A fact of an invariant, a `Stake`, and a mask of the family `Shared` are
  objective. A mask of the family of one thread is not.
- `objective c`, in `tokens.v`, is the check on the syntax: every token of
  `c` is under a stamp, and `c` reaches no mask of one thread.
  `objective_sound` says that such a code is a content of an invariant of
  kind `.Atomic`.

The tokens of memory are codes in `tokens.v`: `TAccess T l c q` is
`Access(at, content, part)` with its type as a code of a type, `TAlloc`,
`TAtomic` the whole of an atomic cell, `TSeen` and `TIn`. The stamps are
`At V` and `Obj`.

**Soundness.** `threads/soundness.v` states it in the form of `soundness`
above, for memory and invariants together:

```
Theorem soundness_invariants (A : Type) (e : expr) (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ) (Ha : atomicG Σ) (Hl : levGS Σ code), mem_atom = A →
    ∀ tid, heap -∗ closed (Thread 0) -∗ vlwp tid ⊤ e (λ v, ⌜φ v⌝)) →
  safe e φ.
```

The premise is a proof of the program in the logic of invariants, from the
`Heap` and the `RootMask` of the first thread. `safe` is the `safe` of
`adequacy.v`: no thread is ever stuck, and the value of the first thread
satisfies `φ`. A proof with no invariant is a proof here, by `vlwp_base`,
so `soundness_memory` gives `soundness` back from this theorem: the one
statement covers both.

It stands on `vlwp_adequacy`, in `invariants/soundness.v`, which is the
same for any universe of codes, any well formed state `σ` and any view `𝓥`
in it:

```
(∀ `{!noprolG Σ, !levGS Σ code} tid,
   ⎡time_ctx⎤ -∗ closed (Thread 0) -∗ vlwp tid ⊤ e (λ v, ⌜φ v⌝)) →
adequate NotStuck (e at 𝓥) σ (λ v _, φ v)
```

Its proof is the soundness of `lwp`, with the state of the logic of gpfsl
set up as gpfsl sets it up for its own soundness, and the empty world
beside it.

### Where a rule differs from the library

- `create` and `cancel` take a mask whose bound is above the level and give
  it back, because the content goes into, or comes out of, the family.
- `Opened` carries the bound the mask goes back to.
- A tracked move of the family `Shared` is tied to a step of the thread:
  before an expression that still has a step to take, or after its last
  one.
- A `Mask(thread, bound)` of the library is two masks here: the mask of the
  family of the thread, which the thread holds, and the mask of the family
  `Shared`, which a step hands. The two families do not order each other:
  an invariant of each may be open at one level.
- The content of an invariant of kind `.Atomic` is objective. An `Access`
  enters under a stamp, and never as it is.

### What it gives up

Against the invariants of Iris:

- The content is a code, not any proposition. In `props.v` no code binds a
  code: the type bound by `PExist` is smaller than the type of codes.
- A content reaches only masks below its level. So a function kept in an
  invariant never opens that invariant, nor one of its level or above.
- Two invariants of one level and one family are never open together, and
  the invariants of a family are opened from the higher level to the lower.
- The logic is affine: a `Stake` that is dropped is not seen here. The
  checker of the language sees it.
- A type whose access is a content has to be a code. `tokens.v` has the
  words and the arrays. A record, an erased value and a token inside a
  content are not there yet.

What it does not give up: an invariant may hold the fact of an invariant of
any level, its own and above (`create_holds_invariant`). The fact holds a
code and not its meaning, so it reaches no mask. This is the rule of
`lang.md` 3.6. The stratified logic of PulseCore stores the meaning, one
universe down, and so cannot store the fact of an invariant in an invariant
of the same level.

### How it escapes the counterexamples

`iris.bi.lib.counterexamples` proves `False` from an invariant that opens
with no later. It assumes `inv_alloc` for every proposition `P`, under a mask
that `P` itself may speak of. Both of its paradoxes store, in an invariant, a
function that opens under the mask of that invariant: `□ (P -∗ fupd M1
False)` in the first, `□ fupd M1 False` in the second. Here such a content
has a depth that is not below the level, and `create` refuses it
(`bad_not_below`). The first paradox also binds every proposition inside a
proposition, and no code does that.

`paradox.v` is the second paradox in the shape of the rules of the library:
with `create`, `open` and `close` as stated, and no premise on depth, `False`
follows. So the premise is needed, and not only enough.

### What was tried

A tower of signatures, where the signature of level `n+1` holds the
propositions of level `n` by agreement. The signatures and the agreement
with no later are accepted by Rocq. The world of level `n+1` then needs a
proposition of level `n` read at level `n+1`, and that needs every ghost
state of the signature to be independent of the logic. Iris's own invariants
are not, and the logics of weak memory are built on them. It would also
refuse an invariant that holds the fact of an invariant of its own level.

Later credits, with the level as the bound on credits. An `open` would cost
a credit, and credits come from steps. The library opens and closes any
number of times with no instruction between, so no bound holds.

A world in the propositions of Iris with the propositions of the machine of
the model on top. The family of one thread then keeps a content at one fixed
view, and a function kept in it could not take a mask at a later view. So
the world is built in the logic of the machine itself, and Iris embeds into
it.

Storing a code in place of a proposition is the way of Nola (Matsushita and
Tsukada, PLDI 2025), a library over Iris for propositions kept with no
later. Nola is not in the switch, so nothing here is taken from it. The
levels are what this construction adds: they let a content keep a function
that takes a mask.

## Threads

The folder `theories/threads/` proves, over the machine of the model, what
the library assumes of threads, and the `Mutex` of `std/mutex.lus`.

| File | What is in it |
|---|---|
| `soundness.v` | Soundness of memory, invariants and threads together. |
| `mutex.v` | The `Mutex`, and three threads on one cell proved safe. |
| `local.v` | Invariants of kind `.Local(thread)`, and a program that keeps one open across instructions. |
| `spawn.v` | `spawn` and `join` as programs, and their two lemmas. |
| `assumptions.v` | `Print Assumptions` on each lemma of the tables. |

| Rule or extern | Lemma | File |
|---|---|---|
| `fork`; the new thread has a `RootMask` of its own | `vlwp_fork` | `invariants/weak.v` |
| `RootMask(thread)` gives a `Mask` of any bound | `root_mask_mask` | `local.v` |
| a key is the key of one thread | `root_mask_once` | `local.v` |
| `create`, kind `.Local(thread)`, any content | `create_local` | `local.v` |
| `open`, `close`, kind `.Local(thread)`, with the `Mask` of that thread | `open_local`, `close_local` | `local.v` |
| `cancel`, kind `.Local(thread)` | `cancel_local` | `local.v` |
| a `Mutex` is made | `mutex_create` | `mutex.v` |
| `lock`, with a compare-and-exchange at `.Acquire` | `lock_spec` | `mutex.v` |
| `unlock`, with a store at `.Release` | `unlock_spec` | `mutex.v` |
| `spawn` | `spawn_spec` | `spawn.v` |
| `join` | `join_spec` | `spawn.v` |

`Print Assumptions` says "Closed under the global context" of each.

**Threads and keys.** The first thread has the key 0, and its `RootMask`
is in the premise of `soundness_invariants`. A `fork` takes a fresh key out of a pool
that is kept beside the state, and the new thread starts with the whole
family of that key. Nothing ties a key to the thread but the holding: the
`RootMask` of a key is held once.

**`.Local(thread)`.** The content is kept as it is, at the view of its
thread, so it need not be objective: the access to a cell goes in with no
stamp. `open` is no step, and nothing has to find the invariant closed, so
it stays open across any number of instructions. `local_client_safe`: a
thread keeps the access to its cell in such an invariant, opens it across a
load and a store twice, and a second thread holds the fact with no mask to
open it.

**The `Mutex`.** The flag is an atomic cell. On this machine such a cell is
every write it ever had, and a thread reads any write it has not seen past.
So the invariant does not say that the flag holds 0 and here is the data.
It says of each write of 0 that no write follows right after: here is the
data, published by this write. A compare-and-exchange that succeeds on a
write is the only one that ever does, since it puts its own write right
after it, so it takes what that write published. It reads at `.Acquire`,
so the thread has then seen the view of the write and the stamp comes off.
`unlock` stores at `.Release`: its write carries the view of the thread, and
so the data the thread holds. The data is `Access(data, value)` as
`access.v` states it, read and written with the lemmas of `instructions.v`.
`client_safe`: two threads add one to a cell by a load and a store that are
not atomic, a third reads it, and no thread is ever stuck. With no mutex
the two stores race, and a race is stuck.

**`spawn` and `join`.** `spawn` makes a block of two cells, a flag and a
place for the result, and forks a thread that runs the function on the
state, stores the result, and stores 1 in the flag at `.Release`. `join`
loads the flag at `.Acquire` until it reads 1, and loads the result.

- What goes in comes out as the family says. `spawn_spec` takes `P`, every
  token of the state, and a proof that the function, given `P` and a
  `RootMask`, gives `Q` of its result and the `RootMask` back. `join_spec`
  gives the result with `Q` of it. `Q` is a code for each result: it is
  kept in an invariant, at the view of the last write of the thread.
- The handle is used once. `thread h Q` holds a token with one holder.
  `join` puts it in the invariant in the place of what it takes.

`par_client_safe`: a thread is given the access to a cell, adds one to
it, and the first thread, after `join`, loads the cell with a load that is
not atomic. No thread is stuck, and the result is 2.

### Where a lemma differs from the library

- **A thread has to have seen the cell.** `lock_spec`, `unlock_spec` and
  `join_spec` take, beside the fact of the invariant, the fact that the
  thread has seen a write of the flag (`mutex_seen`, `h sn⊒{γ} ζ` in the
  handle). On this machine a thread loads a cell only when it has seen the
  cell allocated. The fact is copied, it is not objective, and it goes to a
  new thread through `fork`, which hands over what the thread has seen.
- **The content of the `Mutex` is the writes of the flag**, and not one
  state of the flag with the data beside it.
- **`spawn` never refuses.** The machine always forks and always allocates,
  so the lemma has no case where the state comes back.
- **`join` does not free the block.** The flag became an atomic cell when
  the invariant was made, and the invariant is permanent.
- **The result is one word**, with tokens that are a code.
