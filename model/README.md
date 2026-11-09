# The model

The library of Luminus assumes facts about memory and about concurrency. Each
one is an `extern` in `std/`. This folder is the model that proves them: a
development in Rocq over Iris where each assumed fact is a lemma.

The logical root is `luminus`. A file `theories/a/b.v` is the module
`luminus.a.b`.

| File | What it holds |
|---|---|
| `ground.v` | One small lemma against each thing the model stands on. If it builds, the toolchain is whole. |
| `pieces.v` | `Algebra(M)` of `logical.lus`, and one camera that holds the pieces of every algebra over `M`. |
| `machine.v` | The machine: a cell, a run of cells, a load, a store, an allocation, a free, and the ghost state of a cell. |
| `wide.v` | A load and a store of an integer and of an address over several cells of one byte, as programs over loads and stores of one byte. |
| `layout.v` | A byte, `Layout`, and the definitions of `prelude.lus`, `bytes.lus` and `memory.lus` over it: the size, `Rep`, `Filled`, the bytes of a value, `Bounded`, `whole`, `Reads`, `Valid` and `laid_apart`, over `nat`, line against line. |
| `types.v` | The reading of a type, of a content, of `Access`, `Alloc` and `Heap`. |
| `variants.v` | The reading of a type of several constructors: of the tag shape, with no tag, and of the niche shape. |
| `recursive.v` | A type that mentions itself through a token: the access to an empty cell reads only the layout of its type, and a reading made from itself is the union of its approximations. Needs a build. |
| `access.v` | The tracked moves and the tracked facts of an access. |
| `instructions.v` | The reads and the writes, and the addresses inside an array. |
| `heap.v` | The allocator, and the part of an `Alloc`. |
| `frozen.v` | `Frozen`, with `freeze`, `thaw` and `below_frozen`. |
| `builtin.v` | The cell of a local, the address of a field, the cut of a record by field with its shell, and its mend. |
| `variant_cells.v` | The cut of the access to a variant in a cell at the constructor its content states, with its shell, and its mend; the tag read through the shell. |
| `adequacy.v` | Soundness: a program proved with the lemmas has no undefined behaviour. |
| `memory_map.v` | The steps of the memory of ORC11 under a map on the words of its messages. |
| `erasure.v` | Prophecies are erased: a safe program is safe with them taken out. `expose` and `from_exposed` are their own erasure. |
| `example.v` | Two small programs proved with the lemmas and nothing else, and safe by soundness. |
| `numbers.v` | The number of an address: `address`, `with_address`, `expose`, `from_exposed`, `==`, `placed`, and two programs proved safe; `size_word` and `align_word`. |
| `widths.v` | The integers of every sign and width, the operations of `fixed_integers.lus` as programs over the pure operators of the machine, and the bytes of an integer. |
| `floats.v` | The floats of both precisions as the words of their bits, the operations of `floats.lus` as programs over the pure operators of the machine, and the functions of `floats.lus` that their statements name. |
| `rounding.v` | The value of a float and its rounding, as `floats.lus` writes them, and the outcome of each operation of arithmetic and of the conversion between precisions of `floats.lus`, held against Flocq. |
| `simd.v` | The vectors of fixed integers as their lanes, the operations of `simd.lus` as programs over the pure operators of the machine, lane by lane, the loads and the stores of lanes in the cells of an array, the functions of `simd.lus` that their statements name, and the bytes of a vector. |
| `std/memory.v` | `retype`: the same address at another type, its three laws, and `at_cell` over it. |
| `std/parts.v` | `Part` and its functions, as `memory.lus` writes them, and its reading as a `Qp`: a bijection that agrees with the functions and the orders. |
| `assumptions.v` | `Print Assumptions` on each lemma of the tables below. |
| `gpfsl/` | The language and the logic of gpfsl, copied, with the instructions the model adds. |

## The library against the model

Every `extern` of `std/`, as the library is written today, with what the
model has for it. An extern is of one of these kinds:

- **a name**: a type, a token or an erased function. It has no statement
  to prove. The model gives it a reading, a definition.
- **an instruction**: it runs, and the backend emits it.
- **a call to C**.
- **a fact**: an erased function whose result is an equation or an order.
- **a move**: a tracked function, which takes tokens and gives tokens.
- **the checker**: it runs in the checker only, and nothing of it is in
  the program.

An instruction, a call to C, a fact and a move are assumed, and each owes a
lemma. The column "Statement" says how the lemma stands against the
extern:

- **same**: the binders, the premises and the result of the extern, read
  as "The form of a statement" says. A premise that the proof does not use
  is named.
- **less**: a lemma is there and its statement is not the extern's. The
  note says what differs.
- **none**: no lemma.

`compiler/crates/lus_cli/tests/model.rs` holds these tables against `std/`
and `theories/` by name: every extern has a row, or a place in the names of
its file, and every name in the column "Lemma" is a declaration of the
model. `statements.txt` keeps a hash of the text of each of those
declarations, so a statement that changes fails the check until its row is
read again against its extern and the file is written again with
`LUS_BLESS=1`. The check does not read what a statement says.

| | Externs | Names | The checker | Assumed | same | less | none |
|---|---|---|---|---|---|---|---|
| `memory.lus` | 61 | 8 | 1 | 52 | 51 | | 1 |
| `atomic.lus` | 56 | 11 | | 45 | 45 | | |
| `invariant.lus` | 15 | 7 | | 8 | 8 | | |
| `logical.lus` | 8 | 2 | | 6 | 6 | | |
| `prophecy.lus` | 4 | 1 | | 3 | 3 | | |
| `threads.lus` | 3 | 1 | | 2 | 2 | | |
| `trade.lus` | 3 | 1 | | 2 | 2 | | |
| `device.lus` | 2 | | | 2 | 2 | | |
| `effects.lus` | 7 | 3 | | 4 | 4 | | |
| `bytes.lus` | 26 | 5 | | 21 | 21 | | |
| `fixed_integers.lus` | 47 | 3 | | 44 | 42 | | 2 |
| `floats.lus` | 26 | 2 | | 24 | 16 | 7 | 1 |
| `simd.lus` | 39 | 2 | | 37 | 37 | | |
| `prelude.lus` | 11 | 9 | | 2 | 2 | | |
| `system.lus` | 27 | | | 27 | | | 27 |
| `driver.lus` | 10 | | | 10 | | | 10 |
| `poller.lus` | 10 | | | 10 | | | 10 |
| `uring.lus` | 6 | | | 6 | | | 6 |
| `classical.lus` | 1 | | | 1 | | | 1 |
| all | 362 | 55 | 1 | 306 | 241 | 7 | 58 |

Some laws of the library are not externs: they are proved in Luminus
from the others, so the model owes no lemma for them. `forget_at` and
`apart_ranges` of `memory.lus` are proved from `cut`, `mend`, `as_cell`,
`as_array`, `forget`, `apart` and the laws of addresses. `released_objective`
of `atomic.lus` is proved from `at_plain`, `released_none` and
`released_at`. `Pending` and `Released` are tuples of a view, its fact and
an `At`, so `pending_at`, `pending_objective`, `pending_pair`,
`pending_unpair`, `released_at`, `released_pair`, `released_unpair` and
`released_view` are proved from `at_objective`, `at_mono`, `at_pair`,
`at_unpair`, `acquires_join`, `releases_join` and `releases_in`; the model
reads each tuple as gpfsl's modality, both ways (`pending_tuple_thread`,
`released_tuple_thread`). `le_refl`, `le_trans`, `le_join_left` and
`le_join_right` of `atomic.lus` are proved from the
order of `Nat`, and `open_heap`, `close_heap`, `checker_heap` and
`close_checker_heap` build a `Heap`, which is data with one constructor.
`nat_bound` and `nat_inj` of `fixed_integers.lus` are proved from `int_nat`,
`int_range_high` and `int_inj`. The model has a lemma of each still, which no extern asks. The six moves
of a `Device`, `split_device`, `join_device`, `cut_device`,
`mend_device`, `as_cell_device` and `as_array_device`, take a `Device`
apart and build the ones they give, as `open_heap` does a `Heap`. The
model has no lemma of these: `device` is `True`.

`cell_of_offset` of `memory.lus` is proved from `offset_of_offset`. The
model keeps its lemma, `at_cell_at_offset` of `access.v`, which `piece`
and `cell_piece` use. `value_at_bytes_of`, `bytes_of_value_at` and
`bytes_of_address` of `bytes.lus` are proved from `retype_retype`,
`retype_same` and `address_retype`, `bytes_len` from `fit_len`, and
`unaligned_size` and `unaligned_align` by computing the layout. The model
has no lemma of these.

### Data of the library that the model reads

`Part`, `View`, `Write`, `Region`, `Heap` and `Device` are data of the
library, with the functions over them, and no longer names. The model
reads a value of each, and a reading of data is sound only where it agrees
with the functions the library defines. Each bullet says how it is
proved to agree:

- **`Part`** is read as the rational `part_top(p) / part_bottom(p)`, a
  `Qp`: `part_q` of `std/parts.v`, which transcribes `Above`, `Part` and
  their functions over `nat`. Proved there, with no axiom:
  - `part_top_pos`, `part_bottom_pos`: both numbers are above zero, so the
    reading is defined.
  - `part_q_fraction`: for `t` and `b` above zero, `part_fraction(t, b)`
    reads as `t / b`. The fuel `bottom` of `above_of` is enough.
  - `part_q_inj`: two parts of one reading are one value. `part_q_onto`,
    `part_q_surj`: every `Qp` is the reading of `part_fraction(t, b)` for
    some `t` and `b`. So the reading is a bijection onto `Qp`, and the part
    a lemma gives is the reading of one value.
  - `part_q_sum`, `part_q_half`, `part_q_of`: `part_sum`, `part_half` and
    `part_of` read as `+`, `/ 2` and `*`.
  - `part_le`, `part_lt`: `PartLe` and `PartLt` hold where the readings are
    in `≤` and `<`.
  - The literals: `1` is `Whole(0)` (`part_fraction_one`), which reads as 1
    (`part_q_one`), and the value that reads as `m / n` is
    `part_fraction(m, n)` (`part_literal`).
- **`View`** is proved, in `atomics/view_data.v`. The module `atomic`
  there transcribes `Stamp`, `View`, `time_in`, `time_at`, `none`, `join`,
  `ViewLe`, `Write` and `view` line by line, over `nat`. A key is the
  `encode_nat` of the write of a location, or of an id of one of the three
  sets of reads of a location, and a number that is the `encode_nat` of
  nothing is no key. `encode V` gives each location of `V` a stamp at its
  write key with the time of its write, and a stamp of time 1 at the key
  of each id of each set. `decode v` is total: a location is in it where
  one of its keys is above 0, its write is at `max 1` of the time of its
  write key, read as a positive, and an id is in a set where its key is
  at least 1. `canonical v` says that a key of a set is at 0 or 1, and
  that a number that is no key is at 0. Without the second, a stamp at
  such a number would be above `encode V` there, and no `after` of an
  instruction would hold.

  The readings, in the same file: `In(v)` is `⌜canonical v⌝ ∗ ⊒(decode v)`
  (`in_data`), `At(P, v)` is `@{decode v} P` (`at_data`), and
  `Acquires(v, thread)` and `Releases(v, thread)` are
  `▽{tid} ⊒(decode v)` and `△{tid} ⊒(decode v)`, each with
  `⌜canonical v⌝` (`acquires_data`, `releases_data`). A `ViewLe` that a
  lemma takes reads as `⊑` of the decodings. A `ViewLe` that it gives is
  the order of stamps, where the model gives the larger view as
  `encode V`: every view on its left is canonical, from an `In`, a
  `Releases`, a `Cell` or an `encode`. A `Write` is `write_of l t V`: a
  stamp at the write key of `l`, of time `t`, and `encode V`. `Cell`,
  `Wrote` and `Turn` read their `Write` so (`cell_data`, `wrote_data`,
  `turn_data`), and a `Turn` carries the `Wrote` of its write: `turn`
  names a stamp and no view, and `turn_last` gives `Eq(r, w)`.

  Proved of the data: `time_at_join` (the time of `join(a, b)` is the
  larger of the two), `decode_encode`, `canonical_encode`, `decode_none`,
  `canonical_none`, `decode_join` (`⊔`), `canonical_join`,
  `view_le_decode` (`ViewLe(a, b) → decode a ⊑ decode b`),
  `view_le_encode` (`canonical a → decode a ⊑ V → ViewLe(a, encode V)`),
  `view_le_encode_mono`, `canonical_le` (below a canonical view every view
  is canonical) and `write_of_inj`. Over the readings, each from its lemma
  of `views.v` or `cell.v`: `in_none_data`, `in_mono_data`,
  `in_join_data`, `sees_intro_data`, `sees_elim_data`,
  `sees_forget_data`, `at_intro_data`, `at_elim_data`, `at_mono_data`,
  `pending_at_data`, `acquires_none_data`, `released_none_data`, `released_at_data`,
  `acquires_join_data`, `releases_join_data`, and `pending_data` and
  `released_data` for the tuples; `in_after`
  for `after: ViewLe(before, now)` of every instruction, `releases_after`
  for `carries` with no `.Release`, `above_data` for `above`;
  `wrote_last_data` and `turn_last_data` for `Eq(r, w)`, and
  `cell_turn_data` for the `Cell` and the `Turn` that `store` takes. Every
  other view a lemma gives is an `encode V`, and `in_encode`,
  `at_encode`, `acquires_encode` and `releases_encode` make it the view of
  the model. So no row of `atomic.lus` changes: each is `same` under this
  reading.
- **`Region`** and **`Heap`** need nothing: the machine has one allocator,
  so an `Alloc` of either region is `alloc`, and `Heap` is `True`.
- **`Device`** needs nothing: a register is not memory of the machine, and
  `Device(at, part)` is `device T l q`, which is `True` (`std/device.v`).

### Where a statement of the library is not proved as written

None is: each lemma of the tables below has the statement of its extern,
read as "The form of a statement" says.

### `memory.lus`

Names: `Pointer` (a location), `Access` (`access`), `Frozen` (`frozen`),
`Shell` (`shell_named`), `Gave` (a type with no value, which only names
in the `taken` of a shell), `at_offset`, `Exposed` (`exposed`: the address is in
the set of the addresses the machine exposed, and its type has a size),
`Allocation` (`alloc`), `heap_instance` (a `gname` that no ghost state is
allocated at: malloc's formers do not read it). `Aligned` is `aligned`.
`Part`, `Region` and `Heap` are data (above). The checker: `static`.

`size` and `align` are definitions of the library over `layout` of the
prelude, and the model reads them as `ty_size` and `ty_align`. `retype` is
the identity on locations: a location has no type. `at_cell` is a
definition too: `retype` of the range of one cell that `at_offset` gives
at `i`. The model reads it as `at_cell T l i`, which is that address,
`l >> (i * ty_size T)`: `at_offset T l i` is that location, and `retype`
keeps it (`at_cell_retype`). The premise that `retype` owes there, a cell
no larger than a range of one, holds (`cell_fits`).

| Extern | Kind | Lemma | File | Statement | Not used |
|---|---|---|---|---|---|
| `read` | instruction | `read` | `instructions.v` | same | `filled` |
| `move_out` | instruction | `move_out` | `instructions.v` | same | `filled` |
| `write` | instruction | `write` | `instructions.v` | same | |
| `read_at` | instruction | `read_at` | `instructions.v` | same | `inside`, `filled` |
| `move_out_at` | instruction | `move_out_at` | `instructions.v` | same | `inside`, `filled` |
| `write_at` | instruction | `write_at` | `instructions.v` | same | `empty` |
| `index` | instruction | `index`, with `at_cell` | `instructions.v`, `types.v` | same | `inside`, a strict bound |
| `slice` | instruction | `slice`, with `at_offset` | `instructions.v`, `types.v` | same | `fits` |
| `offset_of_offset` | fact | `at_offset_at_offset` | `access.v` | same | |
| `offset_whole` | fact | `at_offset_0` | `access.v` | same | |
| `offset_zero_is_retype` | fact | `at_offset_0`, with `retype` the identity on locations | `access.v` | same: the range at 0 is the location, and so is `retype` of it | `within` |
| `retype` | instruction | `retype_spec` | `std/memory.v` | same | |
| `retype_same` | fact | `retype_same` | `std/memory.v` | same | `fits` |
| `retype_retype` | fact | `retype_retype` | `std/memory.v` | same | `first`, `second`, `both` |
| `address` | instruction | `address_spec`, with `addr` | `numbers.v` | same | |
| `address_retype` | fact | `address_retype` | `std/memory.v` | same | `fits` |
| `address_offset` | fact | `address_offset` | `numbers.v` | same | `within` |
| `size_word` | instruction | `size_word_spec`, with `ty_size` | `numbers.v` | the size is below `2^64`, which the backend checks at the instance | |
| `align_word` | instruction | `align_word_spec`, with `ty_align` | `numbers.v` | same | |
| `decide_address_equal` | instruction | `eq_ref_spec`; of two live cells, `numbers_apart` | `numbers.v` | same | |
| `decide_address_not_equal` | instruction | | | none | |
| `with_address` | instruction | `with_address_spec` | `numbers.v` | same | `not_null`, `fits` |
| `outer` | instruction | `outer_spec`, with `at_field` | `numbers.v` | the form `Outer` the checker writes: `at` is `at_field l o`, the field at the offset `o` of the record at `l`, as `field` and `is` say, and the result is `l` | `field`, `is` |
| `with_address_same` | fact | `with_address_address` | `numbers.v` | same | `not_null`, `fits` |
| `with_address_twice` | fact | `with_address_with_address` | `numbers.v` | same | `first`, `first_fits`, `second`, `second_fits` |
| `expose` | instruction | `expose_spec` | `numbers.v` | same | |
| `from_exposed` | instruction | `from_exposed_spec` | `numbers.v` | same | |
| `leak` | move | `leak` | `heap.v` | same | |
| `split_allocation` | move | `split_alloc` | `heap.v` | same | |
| `join_allocation` | move | `join_alloc` | `heap.v` | same | |
| `allocate` | call to C | `alloc_spec` | `heap.v` | same | `inst`, `fits` |
| `allocate_array` | call to C | `alloc_array` | `heap.v` | same | `inst`, `fits` |
| `resize_array` | call to C | `resize_array` | `heap.v` | same | `spare`, `inst`, `fits` |
| `deallocate` | call to C | `free` | `heap.v` | same | `inst` |
| `deallocate_array` | call to C | `free_array` | `heap.v` | same | `inst` |
| `deallocate_libc` | call to C | `free_libc` | `heap.v` | same | |
| `move_array` | call to C | `move_array` | `heap.v` | same | |
| `alloca` | instruction | `alloca`: the cell of a local of `Array(T, nat(count))`, empty, ended by `local_end` | `builtin.v` | same | |
| `forget` | move | `forget` | `access.v` | same | `T: * Type` |
| `spread` | move | `spread` | `access.v` | same | |
| `gather` | move | `gather` | `access.v` | same | |
| `split_part` | move | `split_part` | `access.v` | same | |
| `join_part` | move | `join_part` | `types.v` | same | |
| `cut` | move | `cut` | `access.v` | same | |
| `mend` | move | `mend` | `access.v` | same | |
| `as_cell` | move | `as_cell` | `access.v` | same | |
| `as_array` | move | `as_array` | `access.v` | same | |
| `freeze` | move | `freeze` | `frozen.v` | same | |
| `thaw` | move | `thaw` | `frozen.v` | same | |
| `bounded` | move | `bounded` | `access.v` | same | |
| `apart` | move | `apart` | `access.v` | same | |
| `agree` | move | `agree` | `access.v` | same | |
| `below_frozen` | move | `below_frozen` | `frozen.v` | same | |
| `placed` | move | `placed` | `numbers.v` | same | |

`retype` gives the word it is given, which is no step. So its lemma is
an entailment between two readings of the words: those of a `Ref(T)` the
program holds, `ty_rep (ref T) l`, are those of `ty_rep (ref U) l`.
`fits` is used: the bound of a `Ref(T)`, `fits_at (ty_size T) l`, gives
the bound of `U`, whose cell is no larger. The three laws hold as they
are written.

### `atomic.lus`

Names: `In` (`⌜canonical v⌝ ∗ ⊒V`), `Sees` (the same, as a token,
`TIn`, which is not objective), `Acquires`, `Releases`, `At`
(`@{V} P`), `Cell` (`acell`), `Seen` (`aseen`),
`Turn` (`turn`), `Wrote` (`wrote`), `SequentialCell` (`seqcell`, which is
objective: `seqcell_objective`), `RiseCell` (`rcell`, which is objective:
`rcell_objective`). `Cell`, `Wrote` and `Turn` read the
`Write` they name as `cell_data`, `wrote_data` and `turn_data` of
`atomics/view_data.v`. `View`, `none`, `join`, `ViewLe`, `Write`
and `view` are data and functions of the library (above). `swapped` is a
function of the library, and `swapped` of `std/atomic.v` is the same
function. `Pending(P, thread)` and `Released(P, thread)` are tuples of the
library, read as `▽{tid} P` and `△{tid} P`: `pending_tuple_thread` and
`released_tuple_thread` prove that the tuple and the modality are the
same, both ways, by `acq_mod_eq` and `rel_mod_eq` of gpfsl.

The lemmas of `std/atomic.v` name the thread and take the `Mask`. An
instruction is stated once for the orders of the machine, and the order of
the library is read by cases: `Reads(order)` is `AcqRel ⊑ or` and
`Writes(order)` is `AcqRel ⊑ ow`. A `u64` is a number `z` with
`0 ≤ z < 2^64`: a value written is asked to be one, and a value read is
one.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `in_none`, `in_mono`, `in_join` | move | the same names | `atomics/views.v` | same |
| `sees_introduction`, `sees_elimination`, `sees_forget` | move | `sees_intro`, `sees_elim`, `sees_forget` | `atomics/views.v` | same |
| `at_introduction`, `at_elimination`, `at_mono` | move | `at_intro`, `at_elim`, `at_mono` | `atomics/views.v` | same |
| `at_pair`, `at_unpair` | move | `at_sep`, the two directions | `atomics/views.v` | same |
| `at_plain`, `at_objective` | move | `at_objective`, the two directions | `atomics/views.v` | same |
| `at_step` | move | `at_step_fn`, with the step a closure | `atomics/views.v` | same |
| `acquires_join`, `releases_join` | move | `acquires_join_thread`, `releases_join_thread` | `std/atomic.v` | same |
| `acquires_none` | move | `acquires_none_thread` | `std/atomic.v` | same |
| `released_none` | move | `released_none_thread` | `std/atomic.v` | same |
| `releases_in` | move | `releases_in_thread` | `std/atomic.v` | same |
| `fence` | instruction | `fence_relaxed_thread`, `fence_acquire_thread`, `fence_release_thread`, `fence_acquire_release_thread`, `fence_sequential_thread` | `std/atomic.v` | same |
| `share` | move | `cell_make` | `atomics/cell.v` | same |
| `unshare` | move | `cell_unmake` | `atomics/cell.v` | same |
| `split_seen`, `join_seen` | move | `aseen_cut`, `aseen_join` | `atomics/cell.v` | same |
| `whole_seen` | move | `cell_whole_seen` | `atomics/cell.v` | same |
| `wrote_last` | move | `cell_wrote` | `atomics/cell.v` | same |
| `turn_last` | move | `cell_turn_last` | `atomics/cell.v` | same |
| `load` | instruction | `load_thread`, over `cell_load` | `std/atomic.v` | same |
| `store` | instruction | `store_thread`, over `cell_store` | `std/atomic.v` | same |
| `compare_exchange` | instruction | `compare_exchange_thread`, over `cell_cas` | `std/atomic.v` | same |
| `read_modify_write` | instruction | `rmw_thread`, over `cell_rmw` | `std/atomic.v` | same |
| `sequential_share` | move | `seqcell_make` | `atomics/sequential.v` | same |
| `sequential_unshare` | move | `seqcell_unmake` | `atomics/sequential.v` | same |
| `sequential_load` | instruction | `seq_load_thread`, over `seqcell_load` | `std/atomic.v` | same |
| `sequential_store` | instruction | `seq_store_thread`, over `seqcell_store` | `std/atomic.v` | same |
| `sequential_compare_exchange` | instruction | `seq_compare_exchange_thread`, over `seqcell_cas` | `std/atomic.v` | same |
| `sequential_read_modify_write` | instruction | `seq_rmw_thread`, over `seqcell_rmw` | `std/atomic.v` | same |
| `rise_share` | move | `rcell_make` | `atomics/cell.v` | same |
| `rise_unshare` | move | `rcell_unmake` | `atomics/cell.v` | same |
| `rise_whole_seen` | move | `rcell_whole_seen` | `atomics/cell.v` | same |
| `rise_turn_last` | move | `rcell_turn_last` | `atomics/cell.v` | same |
| `rise_below` | move | `rcell_below` | `atomics/cell.v` | same |
| `risen` | move | `rcell_risen` | `atomics/cell.v` | same |
| `rise_load` | instruction | `rise_load_thread`, over `rcell_load` | `std/atomic.v` | same |
| `rise_store` | instruction | `rise_store_thread`, over `rcell_store` | `std/atomic.v` | same |

`fence` is one lemma for each order. At `.Acquire`, `.Release` and
`.Sequential` it is one instruction of the machine. At `.Relaxed` it is no
step: it takes the `Mask` and gives it back. At `.AcquireRelease` it is
the two fences, `FenceAcq` then `FenceRel`, and takes and gives what
`.Sequential` does. These two are stated of a program (`thread_wp`), and
not of one instruction (`instr`).

`read_modify_write` takes `count_rule_is_never_held` and `open`, which
`rmw_thread` takes as `∀ x, rule x ≠ Held` and `rule z = Open`, and `fits`,
which it takes as a result below `2^64` and not below zero: the machine
writes the result modulo `2^64`, and `fits` says it is whole. Its key
`operation` is the `op` of `rmw_eval`: `PlusOp` at `.Sum`, `MinusOp` at
`.Difference`, `OrOp` at `.Or` and `AndOp` at `.And`, so
`read_modify_write_value` is `rmw_eval` and `ReadModifyWriteFits` is the
premise on the result. At `.Or` and `.And` that premise is `Unit`: the bitwise
or and and of two numbers below `2^64` are below `2^64` and not below zero. An
instruction of a `SequentialCell` names no order: it is the instruction of
the machine at `SeqCst`. `sequential_compare_exchange` gives the state of
the cell and leaves the cell at `swapped z e d`. `fits` of
`sequential_read_modify_write` says, as for `read_modify_write`, that the
result is whole.

A `RiseCell` is `rcell` of `atomics/cell.v`: the history of an `acell`
whose rule makes every value `Held`, with one more fact of it, `rising`:
a later write wrote a greater value at a view at least as high. The holder
of the `Turn` is the one writer, and its only write is `rcell_store`, at
`AcqRel` (the `.Release` of the library), of a value above the state, by a
thread that has seen the last write, so every write keeps the history
rising (`rising_insert`). `risen` is `rising_le` over two writes the cell
has, and `rise_below` and the `below` of `rise_load` are `rising_last`.
`rise_unshare` takes the `Turn` and does not use it.

### `invariant.lus`

Names: `ThreadId` (`thread`), `first`, `Invariant`, `Stake`, `Permanent`,
`Mask`, `Opened`. `Bound` and `Below` are definitions of the library, read
as `bound` and `Below` of `std/invariant.v`.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `split_stake`, `join_stake` | move | the same names | `std/moves.v` | same |
| `create` | move | `create` | `std/moves.v` | same |
| `open` | move | `open` | `std/moves.v` | same |
| `open_permanent` | move | `open_permanent` | `std/moves.v` | same |
| `close` | move | `close` | `std/moves.v` | same |
| `cancel` | move | `cancel` | `std/moves.v` | same |
| `make_permanent` | move | `make_permanent` | `std/moves.v` | same |

### `logical.lus`, `trade.lus`, `prophecy.lus`, `threads.lus`

Names: `Name` (`gname`), `Own` (`Own A γ a`), `Trade` (the code `CTrade
give get`, read as `Trade M give get`),
`Prophecy` (`Prophecy p vs`), `Thread` (`thread ns nr h Q`).

| Extern | Kind | Lemma | File | Statement | Not used |
|---|---|---|---|---|---|
| `logical.make` | move | `make` | `std/ghost.v` | same | |
| `logical.cut`, `logical.join` | move | `cut`, `join` | `std/ghost.v` | same | |
| `logical.valid` | move | `valid` | `std/ghost.v` | same | `objective` |
| `logical.update` | move | `update` | `std/ghost.v` | same | |
| `logical.forget` | move | `forget` | `std/ghost.v` | same | |
| `trade.make` | move | `make` | `std/trade.v` | same | `shallow` |
| `trade.use` | move | `use` | `std/trade.v` | same | |
| `prophecy.new` | move | `new_spec`, with `prophecy_erasure` | `atomics/prophecy.v`, `erasure.v` | same | |
| `prophecy.resolve` | instruction | `resolve_valid`, over `resolve_spec` | `atomics/prophecy.v` | same | `V: * Type` |
| `prophecy.end` | move | `prophecy_end` | `atomics/prophecy.v` | same | |
| `threads.spawn` | call to C | `spawn_spec` | `threads/spawn.v` | same | |
| `threads.join` | call to C | `join_spec` | `threads/spawn.v` | same | |

`Algebra(M)` is `algebra M` (`pieces.v`), with the fields and the laws of
the library, which are those of a resource algebra with a total core.
`Own A γ a` is the `own` of Iris at one camera for every algebra over `M`,
`piecesR M` of `pieces.v`, of the piece `(A, a)`. A value of that camera
is a list of pieces; two lists are equal when they are of the same
algebras and their values join to the same value at each, and a list is
valid when its pieces are of one algebra and their join is valid there.
So the piece of a join is the two pieces (`piece_join`), and an update of
the algebra is one of the camera (`piece_update`). The content of an
invariant is a code, made before the logic is, and may hold an `Own`: a
camera per algebra cannot be named by it, and one camera can. The model
has it at the erased values, the values of an `M: 0 Type`: `mem_piecesG`
of `machine.v`, so every program has it, and an `Own` of any algebra is
the code `TOwn L γ a` of `tokens.v` (`own_code`).

`Prophecy T p vs` is the prophecy of the machine, `prophecy p pvs`, read
by the second word of each pair: `vs` is the list of the values of `T`
that the calls of `resolve` to come carry (`values`). A value is its
words, so `resolve p ws` is one step for each word, after one that carries
`#0` and marks where a value starts, so that a value of no word is seen
too. Each step is `Resolve NdInt p w`: the machine resolves a prophecy at a
step, and `NdInt` touches neither the memory nor a view, and its number is
not read. The backend emits nothing for `resolve`, which is the model with
those steps taken out. The words of a value are read back by `ty_decode`,
a law of every type: the words of a filled value of a type that keeps no
erased level, and that is fixed where it has no cell, decode to that value
(`ty_decode_rep`). That is what `filled` and `valid` of the library say:
`valid` gives `whole`, and a whole type keeps no erased level and is fixed
(`ty_whole_heights`, `ty_whole_fixed`). So
`resolve_spec` gives that the list starts with the value and the
`Prophecy` of the rest. A `Prophecy` is objective, with no premise:
`Prophecy_objective`. `prophecy_resolve` and
`prophecy_resolve_atomic` are the rule of a `Resolve` around any atomic
instruction, which the library does not have.

A `Trade` is a code, so it may be the content of an invariant. Its code
is a wand, from `give` to `get` after an update: a wand owns its kept part
and does not name it. `Give`, `Get` and `Kept` are codes, and `shallow` is
`below kept (S bound)`. The depth of the code is that of `give` and of
`get` (`trade_below`). The library adds `bound` to the depth and asks
`shallow`. The model needs neither, so every level the library allows for
a trade the model allows (`trade_depth`, `trade_local`), and `make` does
not use `shallow`. The lemmas are over the codes of `props.v`, for any
tokens and any masks.

### `bytes.lus`, `device.lus`, `effects.lus`

Names of `device.lus`: `Device` (`device`). Of `effects.lus`: `Host` and
`Blocking`, which have no reading, and `Text`, read at an access as
`str_access`. A wait on another agent is no step of the machine, so
`spawn_spec` and `join_spec` take `Blocking` as a parameter, as they take
`Host`: each holds whatever it is.

`puts` and `exit` are `puts_spec` and `exit_spec` of `std/effects.v`,
which hold whatever `Host` is: `Host` has no reading. The machine has no output, so `puts` is what it does to memory:
the loads of the bytes of its string up to the zero byte. `Access` at
`Str`, which has no size, is `str_access l s q`: the cells of the bytes of
`s`, none of them zero, and of the zero after them. The machine has no step
that ends every thread, so `exit` is a loop that never ends and takes no
step of memory: a run of the program that ends at `exit` is the beginning
of a run of the model that loops there, and safety is a fact of every
beginning of a run. What `exit` gives, an `Exited`, is a type of no
constructor, which holds of no state: its lemma gives `False`, and a loop
that never ends gives it.

`fork_host` and `join_host` give a thread or a task a `Host` of its own and
take it back. The model keeps no trace, so each is a move of the `Host`:
`fork_host` makes the child's from nothing, and holds for any reading of
`Host` that holds with no premise, `⊢ Host`, as `spawn_spec` asks;
`join_host` gives the child's up, and holds whatever `Host` is. What the
externs say of the trace, that the child's events stand between
`.Spawned` and `.Joined(did)`, has no counterpart in the model.

**A string literal.** The checker gives a string literal
`Frozen(literal, bytes)` with nothing written (`lang.md` 2.11, 4.6): its
bytes are read-only static data, which nobody writes or frees. The model
has no static data, so a literal is the work of the loader before the
first step: an allocation of its cells, and a store of each byte and of
the zero after them. `literal_spec` is that work, and gives
`str_frozen l s`, the reading of `Frozen` at `Str`: some part of the
access, kept in an invariant at the view of the loader, as `frozen` of
`frozen.v` keeps an access to a cell of a type. `str_freeze`,
`str_thaw` and `str_below_frozen` are `freeze`, `thaw` and `below_frozen`
at `Str`. `str_thaw` gives the access at some part that `puts` reads.
`str_below_frozen` says that every part held of the literal is below 1
and holds its bytes, so no store and no free, which ask the whole cell,
touches it. Two accesses at `Str` at one address hold one string
(`str_access_agree`): each ends at its first zero.

A register is not memory of the machine: the hardware changes it with no
step of the program. So `Device(at, part)` is `device T l q`, which holds
of every address and part and keeps nothing. `Device` is data of the
library (above), and its six moves are definitions. `read` is one
`FreezeOp` of poison for each byte, which gives any number below 256, and
`plain`, the reading of `Plain(T)`, makes those numbers a value of `T`, which `Valid`
makes filled (`freezes`, `read`). `write` takes the value whole and is a step that touches no cell:
the hardware takes the bits.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `device.read` | instruction | `read`, over `freezes` | `std/device.v` | same |
| `device.write` | instruction | `write` | `std/device.v` | same |
| `puts` | call to C | `puts_spec` | `std/effects.v` | same |
| `exit` | call to C | `exit_spec` | `std/effects.v` | same |
| `fork_host` | move | `fork_host` | `std/effects.v` | same |
| `join_host` | move | `join_host` | `std/effects.v` | same |

Names of `bytes.lus`: `piece` (`Piece`, which names an address and no
type), `low_byte` (`low_byte`), `from_numbers` (`from_numbers`),
`address_as` (`address_as`, the identity), `Unaligned` (`unaligned`).
`low_byte` and `from_numbers` are in `widths.v`,
with the integers. `Byte` is an extern of the prelude, read as `byte_ty`.
`Aligned` of `memory.lus` is `aligned`. `Filled`, `Bounded`, `whole`,
`laid_apart`, `to_bytes`, `Valid`, `from_bytes` and `Kept` are definitions of the
library, which `layout.v` transcribes; the lemmas read them at
`ty_layout T` and `ty_view T`. `to_bytes(item)` is `ty_bytes T item`
(`ty_to_bytes`), `Valid` is `valid_bytes` and `from_bytes` is
`from_bytes`. A `Content(Byte)` is an `option byte`, and an access to bytes
`bs` holds `byte_contents bs`. The definitions `content_bytes` and
`contents(numbers(values))` of `bytes.lus` are `content_byte_contents` and
`number_contents`. `bytes_of` and `value_at` are definitions too: `retype`
of their address, the identity, which the model names `bytes_of` and
`value_at`. A function that gives the bits it is given is no step: its
lemma says that the words of what it takes are the words of what it
gives, and `pack` and `unpack` are the identity.

| Extern | Kind | Lemma | File | Statement | Not used |
|---|---|---|---|---|---|
| `number` | instruction | `number` | `std/bytes.v` | same | |
| `value` | instruction | `value`, `NumOp` | `std/bytes.v` | same | |
| `value_number` | fact | `value_number` | `std/bytes.v` | same | |
| `value_piece` | fact | `value_piece`: `value_of` of a piece is the byte at its index of the number of its address | `std/bytes.v` | same | |
| `natural_low_byte` | fact | `nat_low_byte` | `widths.v` | same | |
| `bytes_from_numbers` | fact | `bytes_from_numbers` | `widths.v` | same | |
| `address_as_number`, `address_as_pieces` | fact | the same names | `std/bytes.v` | same | |
| `held_bounded` | fact | `held_bounded` | `std/bytes.v` | same | that the value is filled |
| `layout_apart` | fact | `layout_apart` | `std/bytes.v` | same | that the value is filled |
| `pack`, `unpack` | instruction | `pack_spec`, `unpack_spec` | `std/bytes.v` | same | |
| `unpack_pack`, `pack_unpack` | fact | the same names | `std/bytes.v` | same | |
| `as_full_bytes` | move | `as_full_bytes` | `std/bytes.v` | same | |
| `as_value` | move | `as_value` | `std/bytes.v` | same | |
| `from_to_bytes` | fact | `from_to_bytes` | `std/bytes.v` | same | |
| `as_bytes` | move | `as_bytes` | `std/bytes.v` | same | |
| `as_uninitialized` | move | `as_uninit` | `std/bytes.v` | same | |
| `copy_bytes` | call to C | `copy_bytes`, over `copy_spec` | `std/bytes.v` | same | |
| `freeze_bytes` | instruction | `freeze_bytes`, over `freeze_cells_spec`; `pieces`: a piece is frozen to its `value`, the byte `FreezeOp` gives of a piece | `std/bytes.v` | same | |

**The bytes of an integer.** `low_byte(n)` is the `u8` of `widths.v`
whose word is `n mod 256`, and `nat_low_byte` is that of `nat`. The
definitions `digits`, `integer_bytes` and `numbers` of `bytes.lus` are
written again in `widths.v`, over `nat` where the library has `Nat`;
`number(x)` is `Num (int_of x)` (`u8_byte`). `from_numbers(values)` is
`wrap_z` of `le_num` of the values: the integer of the range that is the
number they are, lowest byte first, modulo `2 ^ bits`. Where the values
are as many as the bytes of the width, its pattern is that number
(`pattern_from_numbers`), whose digits are the values. So
`bytes_from_numbers` holds as written, at both signs and every width:
no case is false. The reading is the model's own. `integer_bytes x` is
`num_bytes (int_of x) k`, the bytes a cell of the integer holds
(`integer_bytes_num_bytes`), and `num_decode` of `numbers(values)`, which
reads a cell back, is `from_numbers(values)` (`from_numbers_decode`).

**An address at another type.** `address_as` is the identity, as
`retype` is, and owes no bound: `Valid` asks it. A piece names no type,
so `address_as_pieces` and `address_as_number` hold as written.

**A value in hand.** `held` of the prelude, `held_bounded` and
`layout_apart` speak of a value the program holds: its words with
`ty_rep v 1`, filled ("The form of a statement"). `ty_rep` makes the value
well formed, and the laws of the layout give the three facts of its view:
`ty_view_filled`, `ty_view_bounded` and `ty_view_apart`. `held_bounded`
and `layout_apart` do not use that the value is filled.

**`Valid`.** `Valid(T, bytes)` is `valid_bytes T bs`: `Valid` of
`layout.v` at `ty_layout T` and `ty_view T`, and that its value is well
formed. It gives `whole`, the length, `Filled`, `Bounded` and `Reads`, as
the library's does. The model reads a value of `T` as a well formed one,
here as in every lemma: an integer of the model is a `Z` with a range,
which bytes alone do not fix. `Reads` holds of the bytes of `256` at `u8`
as of those of `0`. `from_bytes` is the value. `valid_reads` of `types.v`
says what a proof of `Valid` gives in the model: the value is filled, each
byte it defines is that byte of `bs`, `T` keeps no erased level and is
fixed where it takes no cell, which `whole` gives, and words that hold its
bytes, each word a byte, are its words. At `Ref(T)` the view of an
address carries the size of `T`, so `Bounded` asks there the bound of a
cell of `T`, `fits_at (ty_size T)`. `Kept(T, bytes, part)` is
`kept_bytes T bs q`, its two constructors: `.Alone`, `T` whole and `q` 1;
and `.Exact`, `T` whole and `bs` the `to_bytes` of a filled value, well
formed as in `Valid`.

Two laws of `type` serve these lemmas, each proved at the eight
constructors. `ty_rep_bytes`: the words of any value hold the bytes it
defines, filled or not. `ty_bytes_known`: two filled, well formed values
of a type that keeps no erased level, and that is fixed where it takes no
cell, are one where each byte the first defines is that byte of the
second. So `from_to_bytes` holds: `item` is well formed, as every value of
its type is, `Valid` gives `whole`, and each byte that `from_bytes`
defines is a byte of `item`. A type of class `ghost` or `tracked` is laid out
as `.Record(.Erased(.End), 0, 1)`, which is not whole (`lang.md` 2.10,
3.5): no bytes are `Valid` at it, so `from_bytes` builds no proof and no
token.

`as_full_bytes` is an entailment at any part. A filled value marks the
bytes it defines full and the bytes it leaves free empty, padding among
them, and its words hold its bytes: `ty_filled_fill` and
`ty_filled_rep`. Its erased levels are dropped. `as_value` is an update at
part 1, which sets the marks, and below it an entailment: `Kept` is
then `.Exact`, and `from_to_bytes` makes its value the value of `valid`,
whose marks the bytes already are. The words of the bytes are the
words of the value, and the new cell keeps no erased level
(`valid_reads`). `aligned` gives the alignment of `T` to the new access:
the access to the bytes has the alignment 1 only. `as_uninit` uses it the
same way.

`as_bytes` and `as_uninit` take the whole access. An empty cell is
`.Uninit` and its bytes `[.Uninit; size(T)]`: the marks differ, so each is
an update at part 1, which sets them. `as_bytes` holds of any content: the
words hold the bytes (`ty_rep_bytes`), and the erased levels and the tokens
of the content are dropped, since bytes hold none. `as_uninit` takes
`whole: Eq(whole(layout(T)), .Yes)`: an empty cell of `T` then keeps no
erased level (`ty_whole_heights`), and the bytes give it. Without it the
move is false in the model. Cut an empty record of an erased field and a
`u8`: its shell holds the whole level of the record on the cell of the
`u8`. That cell goes to its bytes by `as_bytes`, and `as_uninit` at the
record makes of them an empty record whose access holds that whole level a
second time. In the library the two are at `at` and at
`value_at(bytes_of(at_field(at, y)))`, two terms; in the model they are
one address.

`copy_bytes` is `copy` of `machine.v`, a load and a store for each cell,
whatever it holds, poison and pieces too (`copy_spec`). The target takes
the words of the source, and its marks become the source's: an update at
part 1. Two runs of bytes keep no erased level. `count` is a word of the
program, a `u64`, and `same` makes it `n`.

`freeze_bytes` is `freeze_cells`: for each cell a load, a `FreezeOp` and a
store (`freeze_cells_spec`, over `freeze_spec` of `wide.v`). It gives the
numbers `values`, each below 256, `long`, `stays`, and the whole access to
`contents(numbers(values))`, whose marks are all full. A list is no word,
so `values` is in the logic only, and the program gives the unit. Every
cell holds a byte, an empty one too (`cell_byte`), so `FreezeOp` has a
step on each.


### `system.lus`

The functions of the operating system, each a call to C, and one move.
None has its lemma yet: the model has no descriptor, no clock, no
environment and no thread's `errno` cell, and the machine takes no step
the system takes. What each owes is what its extern says it does to
memory: `read` and `recv` store the bytes that came into the first cells
of the buffer and none past them; `write` and `send` load the cells they
send; `fstat`, `clock_gettime`, `accept`, `getsockname` and `getpeername` take an empty
cell and, where they succeed, have stored a whole value of its type there,
every byte of it, and load nothing else, and where they fail they may
store nothing; `nanosleep` and `poll` store some value of the type of the
cell they are given and load nothing else; `getsockopt` writes the option's
value and its length; `accept4` does what `accept`
does; `clock_nanosleep` is given `TIMER_ABSTIME` and a null rest, so it
loads the time it is given and stores nothing; `open`, `getenv`, `connect`, `bind` and `setsockopt` load
the string or the record they are given; `getenv` gives a string that is
`str_frozen`, as a literal is; `__error` and `__errno_location` give an
access to a cell of the thread that holds a value, and `error_cell_done`
ends it; `close`, `socket`, `listen`, `fcntl` and `shutdown` touch no
cell.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `error_cell_of_macos`, `error_cell_of_linux` | call to C | | | none |
| `error_cell_done` | move | | | none |
| `system.close`, `socket`, `listen`, `fcntl`, `shutdown` | call to C | | | none |
| `system.open`, `getenv`, `connect`, `bind`, `setsockopt` | call to C | | | none |
| `system.read`, `recv` | call to C | | | none |
| `system.write`, `send` | call to C | | | none |
| `fstat`, `clock_gettime`, `nanosleep`, `clock_nanosleep`, `accept`, `accept4`, `getsockname`, `getpeername`, `getsockopt`, `poll` | call to C | | | none |

### `driver.lus`

The bell, the word a task waits on and another rings, behind two calls to
C that the program links. Neither has its lemma yet, for the reason of
`system.lus`: each calls the futex of the machine, a step the system
takes. What each owes is what it does to the cell of the `Bell`.
`wait_bell` loads `count` at `.Acquire` until it reads a value that is not
zero, and stores nothing; the futex waits on the low four bytes of
`count`. `ring_bell` adds one to `count` at `.Release` and wakes every
waiter. Neither touches `waiter`. The `Ring` holds the access to the cell
while a waiter loads `count`, which is why both are in C.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `wait_bell` | call to C | | | none |
| `ring_bell` | call to C | | | none |
| `take_ring`, `bell_rang`, `arm_bell`, `disarm_bell` | call to C | | | none |
| `futex_wait`, `futex_wake`, `ulock_wait`, `ulock_wake` | call to C | | | none |

A loop of one thread parks a task on a bell with the four calls of the
third row, none of which waits: each reads or swaps the word of the `Bell`
and, for `arm_bell` and `disarm_bell`, its `waiter`, and touches no other
cell. `take_ring` gives `Rung` only where it took a ring. The calls of the
fourth row are the futex of Linux and the ulock of macOS, by which the
driver's thread sleeps on a word of its own and wakes another: `futex_wait`
loads the span it is given, and none of the four stores into a cell the
program holds an access to. They have no lemma for the reason of
`system.lus`.

### `poller.lus`

The readiness queue of the system, each a call to C. None has its lemma
yet, for the reason of `system.lus`: the model has no descriptor and no
poller. What each owes is what its extern says it does to memory:
`epoll_ctl` loads the event it is given; `kevent` loads the changes it is
given and stores some events into the first cells of the array it is given
and none past them, so an array that was full stays full (`still`), since
every field of an event is a number; `epoll_wait` does the same with no
changes, and `epoll_pwait2` too, after it loads the span it is given; `eventfd_read` stores some value into its cell; `epoll_create1`,
`kqueue`, `close`, `eventfd` and `eventfd_write` touch no cell.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `epoll_create1`, `kqueue`, `poller.close`, `eventfd`, `eventfd_write` | call to C | | | none |
| `epoll_ctl` | call to C | | | none |
| `kevent`, `epoll_wait`, `epoll_pwait2` | call to C | | | none |
| `eventfd_read` | call to C | | | none |

### `uring.lus`

The completion queue of Linux, five calls to C and one move. None has its
lemma yet, for the reason of `system.lus`: the model has no descriptor, no
ring and no step the kernel takes. What each owes is what its extern says
it does to memory: `setup` loads the parameters it is given and, where it
makes the ring, stores a whole value into each of their words, so an array
that was full stays full (`still`); `enter_ring` loads the argument and the
span it is given, and stores into no cell the program holds an access to:
the regions of the ring are a `Device`, and the buffer of a read the kernel
holds is in a request, whose access no one uses until `landed`; `map`
touches no cell, and where it succeeds gives the number of a new mapping,
exposed, half of an empty access to it and its `Device`; `unmap` takes
them back; `close` touches no cell. `landed` is the move of a read the
kernel made inside `enter_ring`: it is the statement of `read` of
`system.lus`, given the result the completion carried.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `setup`, `enter_ring` | call to C | | | none |
| `map`, `unmap`, `uring.close` | call to C | | | none |
| `landed` | move | | | none |

### `classical.lus`

Choice, from which the file proves excluded middle. `choice` is erased and
never runs, so it is no step of the machine: its lemma would be a
statement of the logic, Hilbert's choice over an inhabited type, which
Rocq's `Coq.Logic.Epsilon` assumes. The model does not assume it yet.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `choice` | fact | | | none |

### `fixed_integers.lus`, `prelude.lus`

Names of `fixed_integers.lus`: `FixedInteger` (`integer`), `natural` (`nat_of`),
`integer` (`int_of`). The four facts and thirty-eight of the forty
instructions have a lemma in `widths.v`, each read against its extern and
the same; `decide_fixed_integer_less_or_equal` and
`decide_fixed_integer_not_equal` have none: the section "The
integers of every width" lists them, and says how the functions of the
prelude that a statement names are read.

The externs of `prelude.lus` are names, but two facts, each "same":
`held` (above, "A value in hand"), and `array_len`, the length of an
array: the content of an `Array(T, n)` is `n` cells long, wherever the
former is written.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `held` | fact | `held` | `std/bytes.v` | same |
| `array_length` | fact | `array_len` | `access.v` | same |

The names: `Splits` (`Splits T`), `Objective` (`Objective P`, and
`objective c` on a code), `NoMask` (`True`: a content of the model may
hold a mask, and the rule that none is stored is the checker's),
`Capturable` (`True`: what a lambda captures is held at 0, which the
model erases, and the rule that it is objective is the checker's), `depth`
(`below c l`), `nodes` (the number of constructors of a value, which the
checker computes on a constructor and no lemma reads: a recursion that goes
down in it goes down in its fuel, which the model reads as structural),
`Array` (`array T n`), `Byte` (`byte_ty`), `layout`
(`ty_layout T`) and `rep` (`ty_view T`). `NoSize` and `Filled` are
definitions of the library. The lemmas read `NoSize(T)` as
`ty_size T = 0`, and `Filled(value)` as `ty_filled T v`, which is
`FilledRep` of the view of a well formed value at every type
(`ty_view_filled_iff`) and what `lang.md` 3.1 decides: every
value of a type that holds no array, an array whose cells are each `.Init`
of a filled value, a record whose fields with bits are each filled, and
`Unaligned` of a type as that type. A field held at 0 or tracked is
`Erased` in the layout, and `Filled` does not look at it. `Full(content)` is `Init v` with `ty_filled T v`.
`Solid` is a definition of the library. One type of the model has no
filled value: `word`, one cell of one byte that the type does not
name, which is the state of a thread in `threads/spawn.v`.

## The machine

The machine is the language of gpfsl with its memory ORC11 and its logic
iRC11, and what Luminus has that it lacks. Nothing is assumed of it: each
rule of the logic is a lemma over the steps of the machine.

**How it is had.** The model keeps a copy of the language and of the logic
of gpfsl, in `theories/gpfsl/`, and changes the copy. The base rules that
stand on a changed part are proved again there. The memory ORC11
(`gpfsl.orc11`) and the algebras (`gpfsl.algebra`) are used as the library
installs them, until a change reaches them.

The other way is a layer over the machine as it is: a theory that reads
more into its cells and its steps, with no change to either. Six things
are in the language and not in the machine of gpfsl. What each way
reaches:

| What the language has | A layer over the machine as it is | The copy, changed |
|---|---|---|
| A compare-and-exchange that gives the value it found | No. The instruction gives a boolean, and a load after it is a second step, which may read another write. | Yes: the result of the two cases of the step, in `lang.v`. |
| `rmw` as one instruction | No. A load and a compare-and-exchange in a loop are several steps, and several steps do not stand where an invariant of kind `.Atomic` is open. | Yes: one instruction more in `lang.v`. ORC11 has its event already, the update. |
| An access at `.Sequential` that reads the last write at that order | No. Which write a load reads is the step of the machine. | Yes, and ORC11 is not copied for it: the step of the language, in `lang.v`, asks more of the step of ORC11 where the order is `SeqCst`. |
| Prophecies | No. A step of the language has no observation: their type is empty. | Yes: observations in `lang.v`, and the prophecies beside the state in `weakestpre.v`. `erasure.v` proves they cost nothing. |
| A number for an address | In part. A placement of the blocks at numbers, taken as a parameter as the layout is, states `address` and alignment. It gives `expose`, `from_exposed` and `==` no step, and the allocator does not know it. | Yes: the placement is a function fixed once, the step of an allocation gives a block whose numbers no live cell has, three operators read the numbers, and the machine keeps the addresses it exposed. |
| Bytes | In part. A reading of a word cell as bytes states `to_bytes`. A cell of 1, 2 or 4 bytes that is atomic, a raw byte in a cell and arithmetic that wraps need values and cells of the machine. | Yes: the cell of ORC11 is the byte, and an access of several bytes is a step over several cells. See "Bytes" below. |

So the copy is the way that reaches all six, and the model takes it.

**What a change costs.** It is read off what stands on the part it
changes.

- The expressions and their steps (`lang/lang.v`) are read by cases in one
  file of the logic, `base_logic/base_lifting.v`: the base rule of each
  instruction, 908 lines. `logic/lifting.v` states those rules again for
  `vProp`, and `logic/atomic_ops.v` holds the rules of an atomic cell, each
  proved from a base rule. A new instruction costs its progress lemma, its
  base rule, and its rule in `atomic_ops.v`.
- The memory, its events and the views of a thread are what
  `base_logic/history.v`, `history_cmra.v`, `memory.v` and `na.v` read: the
  ghost state of the memory, 2900 lines. They do not read the expressions.
  The compare-and-exchange and the update in place are one event of ORC11,
  so nothing of these files is proved again for them.
- The language as a whole, with its state and its observations, is read by
  `base_logic/weakestpre.v` and `adequacy.v`, 570 lines, and by the opening
  line of each base rule. Prophecies change these.
- The step of ORC11 for an access is read by `history.v`. An access at
  `.Sequential` that reads the last write does not change it: the step of
  the language wraps the step of ORC11, with one premise more and the view
  of all the threads moved after it. So `history.v` gains one lemma, and
  the four base rules of an access and the four roots of `atomic_ops.v`
  are stated once more, with what `SeqCst` gives.
- The rest of the logic is over `vProp` and the weakest precondition, and
  stands on no part that changes: it is compiled again, and no proof of it
  is touched.

**What was copied.** From gpfsl at the commit `48b7183f`, under its BSD
licence (`theories/gpfsl/LICENSE`): `lang/` (3 files), `base_logic/` (14
files) and, of `logic/`, `lifting.v`, `proofmode.v`, `relacq.v`,
`new_delete.v`, `invariants.v`, `atomic_cmra.v`, `atomic_ghost.v`,
`atomic_preds.v` and `atomic_ops.v`: about 13200 lines. `logic/atomics.v` names the
last four. Each file imports the copy and not the library. `gps/` and the
other files of `logic/` are not used and not copied. The 25 `TODO` and
`FIXME` comments in `theories/gpfsl/` are upstream's, and are left as
gpfsl wrote them: they mark work of gpfsl, not a gap of this model.

**What was changed.**

| File | Change |
|---|---|
| `lang/lang.v` | The operators on bits `AndOp`, `OrOp` and `XorOp`, and the shifts `ShlOp` and `ShrOp`, each a case of `bin_op_eval`. |
| `base_logic/base_lifting.v` | New: `pure_and`, `pure_or`, `pure_xor`, `pure_shl`, `pure_shr`. |
| `lang/lang.v` | The operator `FreezeOp`, two cases of `un_op_eval`: it is not a function of its operand on poison. |
| `base_logic/base_lifting.v`, `logic/lifting.v` | New: `pure_freeze_int`, `pure_freeze_piece`, and the rule of the case that is not deterministic, `iwp_freeze_poison` and `wp_freeze_poison`. |
| `lang/lang.v` | `CAS` gives the value it read, in both cases: `CasFailS`, `CasSucS`. `update_base_step` says so. A new expression, `RmwAt w op e1 e2 or ow`, the update in place, with its two contexts, its step `RmwS`, `rmw_eval`, and its progress lemma `rmw_base_step`. `Rmw` is its form on a word and `RmwB` its form on a byte (see "Bytes"). |
| `lang/tactics.v` | `RmwAt` in the reified expressions and in `reshape_expr`. |
| `base_logic/base_lifting.v` | `iwp_cas` gives the value read. New: `rmw_base_reducible`, `iwp_rmw`, and for the two forms `iwp_rmw_at_sc`, `iwp_rmw_byte_sc`. |
| `logic/atomic_ops.v` | The twelve rules of a compare-and-exchange give the value read. New: `AtomicSeen_RMWX_later`, `AtomicSeen_CON_RMW`. |
| `lang/lang.v` | Prophecies: the expressions `NewProph` and `Resolve e0 e1 e2`, with no context in a `Resolve`, the literal `LitProph p` of a name, which every step treats as poison (`UnOpFreezeProph`), the state `pstate` and the observations, the step `proph_step` of the machine over the step of memory, and `Atomic` over `atomic_instr`. The language of Iris is now that of `proph_step`; `nopro_mem_lang` is the language of the steps of memory. |
| `lang/tactics.v` | `NewProph` and `Resolve` in the reified expressions and in `inv_base_step`. |
| `lang/lang.v`, `lang/tactics.v` | `NdInt` is an `atomic_instr`: a step that touches neither the memory nor a view, which a `Resolve` of a value the program computed stands on. |
| `base_logic/history.v` | The ghost state has the prophecies (`noprolG_prophG`), and the state interpretation holds `proph_map_interp`. The state of the memory is owned as the state of `nopro_mem_lang`. |
| `base_logic/weakestpre.v` | The five lemmas that unfold the weakest precondition carry the prophecies along. New: `hist_interp_proph_step_seen`. |
| `base_logic/base_lifting.v` | New: the lifting lemmas of Iris over the steps of memory (`wp_lift_atomic_mem_step` and four more), which every base rule now goes through, and `iwp_new_proph`, `iwp_resolve`. |
| `base_logic/adequacy.v` | The machine starts from a state with its set of prophecy names, and the ghost state of the prophecies is made. |
| `logic/lifting.v` | The rules that read a step call the lifting over the steps of memory. New: `wp_new_proph`, `wp_resolve`. |
| `lang/lang.v` | Accesses at `SeqCst`: `sc_pre`, `sc_post`, and the constructor `impure_step` with the premise `SCPre` and the state `sc_post` gives. The progress lemmas of a load, a store, a CAS and an update take `σ.(sc) ∈ σ.(mem)`, hold at every order, and take the last message of the cell. |
| `base_logic/history.v` | New: `hist_ctx_sc_post`, `sc_view_bot`. |
| `base_logic/base_lifting.v` | New: `iwp_read_sc`, `iwp_write_sc`, `iwp_cas_sc`, `iwp_rmw_sc`, and `iwp_read_atomic_sc`, `iwp_write_atomic_sc`. The four rules that were there are their case with no `SeqCst` fact, with the statements they had. |
| `logic/atomic_ops.v` | New: `AtomicSeen_readX_sc`, `AtomicSeen_writeX_sc`, `AtomicSeen_CASX_later_sc`, `AtomicSeen_RMWX_later_sc`, of which the four roots that were there are a case; and `AtomicSeen_read_sc`, `AtomicSeen_concurrent_write_sc`, `AtomicSeen_CON_CAS_int_sc`, `AtomicSeen_CON_RMW_sc`. |

Every other file is the file of gpfsl with its imports renamed.

**The update in place.** `Rmw op #l #k or ow` reads a write of the cell
`l` that the thread has not seen past, writes `op` of its value and `k`
right after it, and gives the value it read. `op` is `PlusOp` or
`MinusOp`: `rmw` at `.Add` and at `.Sub`. `or` is the order of the read and
`ow` the order of the write. It is stuck where a write it may read does
not hold an integer. It never fails: the last write of a cell has no write
right after it, and the thread may always read it (`rmw_base_step`). Its
rule is that of a compare-and-exchange that succeeds, with no value
expected.

**The compare-and-exchange.** `CAS #l #e #d orf or ow` gives the value of
the write it read. It wrote where that value is `e`. On integers the
program finds whether it succeeded by comparing the two.

**Prophecies.** The state of the machine is the state of the memory, the
set of the names of prophecies it gave, and the set of the addresses it
exposed (below). A step is seen from outside as
a list of observations, each a name and two values.

- `NewProph` gives a name the machine has not given, the literal
  `LitProph p`. A name is no number: every step treats it as poison.
  `FreezeOp` gives any number below 256 of it, and no other operator, no
  comparison and no branch takes it. It is a byte as poison is (`is_byte`):
  a cell holds it, and it is loaded and stored as any byte.
- `Resolve e #p w` takes the one step of `e`, which is an instruction of
  memory whose operands are values: a load, a store, a
  compare-and-exchange or an update in place with an order, an
  allocation, a free, a fence, a fork. The step is seen as the name `p`
  with the value `e` gave and `w`. No part of a `Resolve` is evaluated in
  a context: `e` is an instruction already, and `#p` and `w` are values.
- `ExposeOp` and `FromExposedOp` read and write the addresses exposed
  (below).
- Every other step is a step of memory, as before, seen as nothing.

The step of memory is the relation gpfsl had, unchanged, and the step of
the machine is these cases over it (`proph_step`). So the base rule
of each instruction is proved over the state of the memory alone, as it
was, and one lemma lifts it (`wp_lift_atomic_mem_step_fupd`): a step of
memory resolves nothing. The logic keeps, beside the state, the values
that the steps to come resolve each name with (`proph_map_interp`, of
Iris). `iwp_resolve` is the rule of HeapLang for its `Resolve`, proved for
this machine.

**The erasure of prophecies.** `erasure.v` proves the theorem of Jung et
al., "The Future is Ours" (POPL 2020), which Iris proves for HeapLang in
`proph_erasure.v`. The erasure `erase_expr` makes `NewProph` the step
`Skip`, which gives poison, `Resolve e0 _ _` the instruction `e0`, and a
name `LitProph p` poison (`erase_lit`, `erase_val`). The memory is erased
message by message, the set of names is dropped, and the set of the
addresses exposed is kept (`erase_pstate`): `ExposeOp` and
`FromExposedOp` are their own erasure, and their steps read the set and
the live cells alike in both programs (`live_map`).

```
Theorem prophecy_erasure (e : expr) (φ : val → Prop) :
  safe e φ → safe (erase_expr e) (λ v, ∃ v0, v = erase_val v0 ∧ φ v0).
```

A name is poison to every step, and a `Resolve` steps as its instruction,
so the two programs step in lock step. The proof is a backward simulation
(`erased_steps_unerase`): every run of the erasure is the erasure of a run
of the program. A thread of the erasure that steps is the erasure of a
thread of the program, which is not stuck since the program is safe, and
the step of the erasure is the erasure of a step of that thread
(`prim_step_unerase`). Where the step reads the memory, the thread reads
the message whose erasure the erased step read; where it writes, it writes
the word of its own expression. `memory_map.v` proves that each step of
ORC11 commutes with a map on the words of messages that keeps the marks of
an allocation and a free, both ways, and that the race conditions,
`sc_pre`, `sc_post`, `lit_eq`, `alloc_fits` and `numbers_inv` read the
erased memory as they read the memory. An access of several cells is a
list of such steps (`mem_steps_map`, `mem_steps_unmap`); its bytes are
numbers or pieces of an address, never a name, so it is its own erasure
(`wide_step_erase`, `wide_step_unerase`). `soundness_erased` is
`soundness_invariants` for the erasure: a program proved with the lemmas
of the model has a safe erasure.

**An access at `.Sequential`.** ORC11 keeps one view for all the threads,
`σ.(sc)`, which `fence(.Sequential)` joins with the view of its thread. On
the machine of gpfsl an access does not read it. Here:

- a load at `SeqCst` reads a write that is not older than what that view
  holds of the cell (`sc_pre`);
- a store, a compare-and-exchange that succeeds and an update in place at
  `SeqCst` put their write after what that view holds of the cell, and the
  view then holds that write (`sc_pre`, `sc_post`).

So the writes at `SeqCst` of a cell are in one order, the order they are
made in, and a load at `SeqCst` reads the last of them or a later write.
The machine never blocks on it: the last write of a cell is always read,
and a write is always put after it. In the logic `sc_view 𝓢` is a lower
bound of that view. A rule at `SeqCst` takes one and says the stamp it
read is not below it, and a write gives one that holds its stamp.

This is stronger than the C11 model of `seq_cst` as RC11 repairs it, and
than `stlr` and `ldar` on Arm, in two cases. Thread 1 stores 1 in `x` at
`SeqCst`, then stores 1 in `y` at `Relaxed`. Thread 2 loads that write of
`y` at `Relaxed`, then:

- stores 2 in `x` at `SeqCst`. RC11 lets the store of 2 be before the
  store of 1 in the order of `x`, since a `.Relaxed` load orders nothing,
  and Arm does it where the store of `y` is done before the `stlr` of `x`.
  This machine puts the store of 2 after the store of 1, which was made
  before it.
- or loads `x` at `SeqCst`. RC11 lets it read 0, and Arm does it where the
  `ldar` of `x` is done before the `ldr` of `y`. This machine reads 1.

A proof sees both: a token of ghost state that the write of `y` carries
tells thread 2 that the store of 1 was made. The two cases are litmus tests
that `herd7` runs, against `aarch64.cat`, against `rc11.cat`, and against
the machine written as RC11 with its axiom of `seq_cst` replaced by
`acyclic (sb | rf | [SC]; (mo | rb); [SC])`: one order of the steps, which
a write at `SeqCst` of a cell follows and a load at `SeqCst` does not read
back across.

So two things of the language are read as two things of the machine:

- An access at `.Sequential` to a `Cell` is the machine's access at
  `AcqRel`. `lang.md` 4.10 gives it what `.Acquire` gives of a read and
  `.Release` of a write, and nothing more, and the lemmas of `cell.v` hold
  at `AcqRel`. `std/atomic.v` states the reading: `reads_at` and
  `writes_at` give the orders of the machine for an order of the library,
  never `SeqCst` (`cell_orders_not_sequential`), and `load_order`,
  `store_order`, `compare_exchange_order` and `rmw_order` are the
  instructions on a `Cell` at them. An access at `AcqRel` of ORC11 has every behaviour of one at
  `seq_cst` of RC11, which asks more, so the target compiles it to `ldar`,
  `stlr` and their updates with no barrier.
- An instruction over a sequential cell is the machine's access at
  `SeqCst`. The target pays for the two cases there (`lang.md` 5): on
  arm64 a barrier `dmb ishld` before its read, which keeps the `ldar` after
  every load before it, and `dmb ish` after its write, which keeps the
  stores after it after the `stlr`. With both, `herd7` finds neither case
  on `aarch64.cat`. On x86 a store at `seq_cst` is an exchange and no load
  passes a load, so nothing is added.

**The number of an address.** `place b` is the number of the first cell of
the block `b`, a function fixed once, as the layout is: `Z.pos b`. `addr
l` is `place l.1 + l.2`. A number counts bytes, as a size does: a cell
of the machine is a byte.

- An allocation names its alignment, `Alloc a n`, a constant of the
  instruction as the order of a load is. It gives a block that starts at
  offset 0, at a number that `a` divides, that ends below `2^64`, and
  whose numbers no live cell has (`alloc_fits`, a premise of `AllocS`). So the address one past the end of a block is a number of 64
  bits and is not zero. The numbers of a block that was freed are given
  again.
- An allocation may give no block: it gives the word of zero then
  (`AllocFailS`), as `malloc` does. It is the step the machine always has
  (`alloc_fail_base_step`). Where the first multiple of the alignment
  above every address of the memory has room after it, it has the other
  too (`alloc_fresh_base_step`, `fresh_number_above`). `new_at a` asks
  again until it has a block, and gives for a block of no cell the address
  whose number is `a` (`wp_new_at_offset`). `new` is `new_at 1`, so the
  rule of `new` is the one it had, and a program that finds no room for a
  local does not go on. Each allocation that makes an access names the
  alignment of its type (`new_at_spec`, `alloc_cells`, `resize`).
- Three operators are pure steps. `AddrOp` gives the number of an
  address, and exposes nothing. `WithAddrOp` gives the address of the same
  block at another number. `EqAddrOp` compares the numbers of two
  addresses, and does not read the memory.
- The machine keeps the addresses it exposed, `exposed` beside the memory
  in its state. Two operators are steps of the machine on it, not of
  memory: they touch no message and no view. `ExposeOp` of an address of
  the memory gives its number and adds the address to the set
  (`expose_step`). `FromExposedOp` of a number gives an address that is in
  the set, is live, and has that number (`from_exposed_step`); where there
  is none it has no step. The compiled program has the same two
  instructions, `ptrtoint` and `inttoptr`, with the same operand: nothing
  is erased, so no simulation stands between the two, and `erasure.v`
  takes each to itself. This is the quasi-concrete memory of Kang et al.
  (PLDI 2015), which PNVI-ae and the exposed provenance of Rust follow,
  with every block at its number from its allocation.
- Beside the state the logic keeps that two live cells have two numbers
  (`numbers_inv`), which every step of memory keeps
  (`base_step_numbers_inv`), and the steps on the set do not change the
  memory. So `FromExposedOp` of the number of a live exposed address gives
  that address and no other (`wp_from_exposed`). `addr` is one to one on
  the live cells and not on all cells: `place b` is `b`, so the cell `k`
  of the block `b` has the number of the cell `k - 1` of the block
  `b + 1`, and an allocation may take the numbers of a freed block. So
  the number of a freed cell names nothing, and `from_exposed` takes an
  access that says the cell is live.
- The logic holds the set as an authoritative set of addresses in the
  state interpretation (`exposed_interp`). `exposed_own l`, its part
  that holds `l`, is persistent, and `ExposeOp` gives it
  (`wp_expose`).

The files changed for it: `lang/lang.v` (`place`, `addr`, `with_address`,
the operators, `Alloc` with its alignment, `alloc_fits`, `AllocFailS`,
`numbers_inv`, `alloc_fresh_base_step`, which names another block, and
`exposed` in the state with `expose_step` and `from_exposed_step`),
`lang/tactics.v` (`Alloc` in the reified expressions), `lang/notation.v`,
`base_logic/history.v` (the state interpretation holds `numbers_inv` and
the set exposed), `base_logic/weakestpre.v` (the two steps on the set
change no view), `base_logic/base_lifting.v` (the three `PureExec` instances,
`wp_lift_atomic_mem_step_fupd_numbers`, which keeps the invariant at each
step of memory, and `iwp_alloc`, which gives the zero or a block with the
facts of its address), `base_logic/adequacy.v` (the start memory has
`numbers_inv`, and the set exposed is allocated), `logic/lifting.v`
(`wp_alloc`, the same, `wp_eq_addr_live`, `wp_expose` and
`wp_from_exposed`), `logic/proofmode.v` (the tactic `wp_alloc` is gone)
and `logic/new_delete.v` (`new_at` is a loop, and `wp_new_at_offset` and
`wp_new_offset` give the facts).

**Bytes.** The design, and how far it is done. The route is the one of the
table above: the copy is changed until the cell of ORC11 is the byte. A
layer that reads a word cell as eight bytes is refused, for four things it
cannot say:

- two threads that store to two bytes of one word do not race, and a
  word cell has one history;
- `copy_bytes` copies a run where some bytes are poison and some are
  pieces of an address, and a word cell is poison as a whole or not at all;
- an atomic cell of 1, 2 or 4 bytes is a cell of the machine;
- the number of an address counts bytes, so alignment and the bound
  `2^64` are facts of the placement, which is the machine's.

ORC11 is not copied for it: its cell and its value are parameters, and
the value of the copy already has the byte.

*A cell.* A cell is one byte: poison, a number below 256, or a piece
`LitPiece l k` with `k` below 8 (`is_byte`). Poison is the byte nothing
defined: a new cell, and padding. A value the program holds outside
memory is still a word, `LitInt` or `LitLoc`: a register has no bytes.
A store, a compare-and-exchange and an update in place have a step only
where what they write is a byte. A load gives the byte, poison too.

*A load and a store that are not atomic.* A program over byte steps, as
`loads` and `stores` are today: `k` loads then the join of the bytes
(`JoinIntOp`, or `HighOp` and `JoinRefOp`), or `ByteOp` `k` times then `k`
stores. The lowest byte is first. A load of an integer takes `NumOp` of
each byte, so it reads a piece as that byte of the number of its address.
A load of an address joins eight pieces of one address and has no step on
anything else. Poison in a byte the load reads is poison in the word, and
the first operator on it is stuck. No rule of the logic changes for it.

*An atomic access.* At 1 byte it is the instruction that is there. At 2,
4 and 8 bytes it is one step of the language over that many cells, made
of that many steps of ORC11, as `SCPre` wraps one. The writes go
together: one stamp, the same in each cell, and one view. A load reads
the writes of one stamp. Where the cells have no stamp in common that
the thread may read, the step is stuck: the cells were written at
another width, which is undefined. A compare-and-exchange joins the bytes
it read and compares them as one value: a number, or the eight pieces of
one address.

*Races.* They are those of ORC11, cell by cell, so byte by byte. A load
that is not atomic races with a store to the same byte and with no
other. An access of several bytes races where one of its bytes does.

*`freeze`.* One operator more, `FreezeOp`: a number stays, a piece gives
that byte of the number of its address, and poison gives any number below
256. It is not deterministic on poison, so that case is a step with a rule
of its own, as `NdInt` is. `freeze_bytes` is a loop of a load, `FreezeOp` and a store,
and `copy_bytes` a loop of a load and a store.

*The layout.* `types.v` computes it, as `lang.md` section 5 gives it,
and takes no layout as a parameter any more. A `type` gains `ty_align`, a
power of two that divides `ty_size`, and `ty_bytes`, the bytes of a
value, with no byte for padding.

| Type | Size | Alignment | Bytes |
|---|---|---|---|
| `Integer(sign, width)` | `width / 8` | its size | the number modulo `2 ^ width`, lowest byte first |
| `Byte` | 1 | 1 | itself |
| `Ref(T)` | 8 | 8 | the pieces 0 to 7 of the address |
| `Array(T, n)` | `n * size(T)` | that of `T` | those of each element; none for an empty cell |
| a record, a tuple | each field at the next offset its alignment divides, then rounded up to the alignment | the largest of the fields, 1 with none | those of the fields; none in the padding |
| a type with a tag | the offset of the fields plus the largest constructor, rounded up | the largest of the tag's and the fields' | the number of the constructor in the `w` bytes of the tag, then its fields; none elsewhere |
| the niche shape | that of `held`, rounded up to the largest alignment of the constructors | the largest of the constructors' | the fields of `held`, or the number of another constructor in `width` bytes at `at`; none elsewhere |
| `Unaligned(T)` | that of `T` | 1 | those of `T` |

A field held at `ghost` or `tracked` and a field of no size have no bytes.
The cells of padding hold any byte, and the shell of a record owns them.
`Valid T bs` says that there is a value whose bytes `bs` are: `bs` has
`ty_size T` entries, each byte of the value is in `bs` with one reading
(a piece at an integer type is read as its number), and the bytes of
padding are free. `from_bytes` is that value, and it is one: `ty_bytes`
is injective up to padding. At a type with an erased or a tracked field
no bytes are `Valid`.

*The placement.* `place b` stays `Z.pos b`, and `addr l` counts bytes. An
allocation names its alignment, a constant of the instruction, as the
order of a load is. The block it gives starts at offset 0, at a number
the alignment divides, no live cell has one of its numbers, and it ends
below `2^64`: the address one past its end is still a number of 64 bits
and is not zero. Where no block fits, and at any other time, the
allocation gives the word of zero and no block, as `malloc` does. `new`
tries again until it has a block, so the cell of a local is there or the
program does not go on: a stack that is full is no undefined behaviour.
A block of no cell has no step of the machine. `new` gives for it the
address whose number is the alignment.

*The access.* `access T l c q` says, beside its cells, three facts of its
address (`placed_at`): `ty_align T` divides its number (`aligned`), the
number is above zero, and it plus `ty_size T` is below `2^64`. They come
from the block of its cells where it has one, and are kept as facts where
it has none. So `placed` asks no `sized`. An access to a type of no cell
holds at every address that has the three facts, and no longer at every
address.

*A `Ref`.* `address` gives a `u64`, so the number of a `Ref` is below
`2^64`, and it is never zero. The library says more of a `Ref(T)`: its
number plus `size(T)` is below `2^64` (`lang.md` 2.10). `with_address`
keeps it: it takes a `u64` that is not zero and where a cell of `T` ends
below `2^64`. `index`, `slice` and the address of a field keep it, since
each gives an address inside the cell it is given: see "What the library
owes" below.

**What each file has to change.** Each step is costed by what stands on
the part it changes.

| Step | Changed | Stands on it, proved again |
|---|---|---|
| 1. The placement: the bound, the failure of an allocation | `lang.v` (`alloc_fits`, `AllocS`, `AllocFailS`), `iwp_alloc`, `wp_alloc`, `new`, `in_block` | Nothing above `new_spec`: `new` still gives a block. `placed` gains `inside`. |
| 2. The alignment of an allocation | `Alloc` takes a constant: `lang.v`, `tactics.v`, the three rules above, `new_at` | `new` is `new_at 1`. The callers that make an access name the alignment of their type: `local_begin` and `alloca` run `new_at (ty_align T)`, `alloc_spec`, `alloc_array` and `resize_array` run `alloc_cells` and `resize` at it. |
| 3. A load and a store of several bytes | Two programs in `machine.v`, with their rules over `cells` | Nothing: they are new. `loads` and `stores` are stated over them in step 5. |
| 4. `FreezeOp` | `lang.v`, one base rule | Nothing. |
| 5. `types.v` in bytes | `type` gains `ty_align` and `ty_bytes`; `word` is a run of bytes; `record` computes its offsets and owns its padding; `access` has the three facts | `access.v`, `instructions.v`, `heap.v`, `frozen.v`, `builtin.v`, `numbers.v`: 2400 lines whose statements stay and whose proofs read `ty_size` and `tiles`. `invariants/tokens.v` for the codes of the types. |
| 6. An atomic access of several cells | One instruction `Wide` in `lang.v` for the load, the store, the compare-and-exchange and the update in place of `k` cells, and their base rules over the lemmas of `history.v` used once for each cell, in `base_logic/wide_lifting.v` | `atomics/cell.v` restated over the eight cells and the base rules, with the statements it had and a `u64` where it had an `int`. `atomic_preds.v` and `atomic_ops.v` are not used by it. Above it the size of a block, and a range where a value is written: `shared.v`, `mutex.v`, `arc.v`, `counter.v`, `window.v`, `prophecy.v`, `sequential.v`, `std/atomic.v`, `spawn.v`. |
| 7. A cell holds a byte only | `WriteS`, `CasSucS` and `RmwS` ask `is_byte` of what they write; one premise more in each base rule of a write, in `base_lifting.v`, `lifting.v` and `atomic_ops.v` | `cell` of `machine.v` holds a byte, and a store asks one. A type says that the words of a value are bytes (`ty_rep_byte`): a record and an array say it of their padding and of their empty elements, and `word` holds a byte. `int` is gone: the programs that stored a word in one cell store a `u8` or a `u64`, and the state of a thread that is an address is its eight pieces. |
| 8. `bytes.lus` and the widths | `as_bytes`, `as_value`, `as_uninit` over `ty_bytes`; `copy_bytes`, `freeze_bytes`; an integer of each width in its cells | New lemmas. `widths.v` keeps its arithmetic: a register is a word. |

Steps 1 to 4 keep a cell a word: they are true of both machines, and the
model builds after each. Step 5 moves the types to bytes while the
machine still lets a word in a cell. Step 7 closes that.

**What the library owes.** Five things found while the design was
written. The library was changed for each: an extern for the first, the
second, the fourth and the fifth, and the rule of `Valid` for the third.

- **`index`, `slice` and the address of a field take no access**, and
  each adds to a number. `with_address(at, a)` gave a `Ref` at any `a`
  that is not zero, so at `2^64 - 8`, and the field at offset 8 of a
  record there has the number `2^64`, which is zero in 64 bits. That
  `Ref` is null. `.Some` of it is the word of `.None` (the niche
  shape), so a `match` runs the branch the checker refuted. The library
  now says of every `Ref(T)` that its number plus `size(T)` is below
  `2^64`. `with_address` asks it of the number it is given, `fits:
  Lt(add(nat(a), size(T)), pow2(64))`, beside `not_null`, and its two
  laws take the same premises. `index` asks `inside: Lt(nat(i), n)`
  where it asked `Le`, so the cell it gives lies inside the array; one
  past the end is the range of no cell that `slice` gives. `placed`
  gives `inside` as a strict `Lt`. `from_exposed` asks nothing more: it
  takes an access at the address it gives back. The reading of `Ref(T)`
  now carries the bound, `fits_at (ty_size T)`, and `placed` gives it of
  an access. The lemmas of `index`, `slice` and `with_address` still use
  none of the new premises: the machine adds any offset.
- **`as_bytes` and `as_uninit` at a part below 1** gave a content spelled
  another way: `.Uninit` becomes `[.Uninit; size(T)]` and back. The
  library derives nothing false from it: the two accesses are at
  `at` and at `bytes_of(at)`, two terms, and no law makes them one. The
  laws that gave an equation of addresses were `value_at_bytes_of`,
  `bytes_of_value_at`, `offset_whole`, `offset_of_offset`,
  `cell_of_offset`, the two of `with_address` and `from_exposed`, and
  none related `bytes_of(at)` to `at`. Now `bytes_of(at)` is `retype` of
  `at`, and at `T = Array(Byte, 8)`, whose size computes to 8,
  `retype_same` makes it `at`: the case below, which part 1 closes. Here
  a `Ref` is its word, so at
  `T = Array(Byte, n)` the two are one address at one type. Half of an
  access to `.Uninit` goes through `as_bytes`, the other half stays, and
  `agree` equates `.Uninit` with `[.Uninit; n]`. So in the model the two
  moves are entailments at any part only where the marks and the erased
  part of each byte are the same on both sides: where no cell of an
  array type is `.Uninit` as a whole, at any depth. Elsewhere they are
  updates at part 1. The library is proved as written only if it asks
  part 1 of `as_uninit`, and of `as_bytes` where the content, or a cell
  of an array type inside it, is `.Uninit`. An empty cell below part 1
  is neither read nor written, so no program loses a use. The library
  now asks part 1 of `as_uninit`, and of `as_bytes`, which takes any
  content; below part 1 the move is `as_full_bytes`, which takes a
  content `.Init(item)` and `filled: Filled(item)` (`lang.md` 3.1, 4.6):
  every cell of every array in `item` is full, so no cell of an array
  type inside it is `.Uninit`, at any depth. The lemma of `as_full_bytes`
  is an entailment at any part under that premise. `Full` asks the same
  of the value a read gives: `.Full(value, filled)`. The model reads
  `Filled` as `ty_filled`, and proves `as_full_bytes` as an entailment at
  any part. For it, a cell of padding is empty in a value as in an empty
  record: a value defines no byte there. `as_uninit` is proved at part 1
  where the layout of `T` is whole, which the library asks: bytes hold no
  erased level.
- **`Valid` at `Ref(T)` did not ask the type of the address** whose
  pieces the bytes are (`lang.md` 3.5), and the bound of a `Ref(T)`
  names `size(T)`. `with_address` gives a `Ref(Byte)` at `2^64 - 8`:
  `fits` holds, since a byte there ends below `2^64`. It is written in a
  cell, the cell is taken as its bytes, and the bytes are `Valid` at
  `Ref(P)` with `P` a record of two `u64`. The `Ref(P)` read back has
  the number `2^64 - 8`, and the address of its second field is zero.
  The library now asks it (`lang.md` 3.5, "The bound of an address"):
  the pieces of `of: Ref(U)` are `Valid` at `Ref(T)` where `T` is `U`,
  where `size(T)` is at most `size(U)`, or where
  `Lt(add(nat(address(of)), size(T)), pow2(64))` is decided, and the same
  at a `Ref` in a field and at the address of a type of one word. Every
  `Ref` made from bytes goes through `Valid`, by `from_bytes` or
  `as_value`. `value_at`, `bytes_of`, `pack`, `unpack`, `from_exposed`
  and a cast between equal types keep the type the address points to, or
  its size, and `retype` asks a type no larger. The model asks the
  same in its reading of `Valid` at `Ref(T)`: `Bounded` there asks that
  a cell of `T` at the number of the address ends below `2^64`
  (`fits_at (ty_size T)`).

- **`device.read` gave any bits at any type.** The model has no
  register, so it has no lemma of `read`. Any reading of it gives bits
  that the program did not write, and at `T = Ref(U)` those are a `Ref`
  with no bound, and at a type with a tag a tag of no constructor.
  `read` now takes `plain: Plain(T)`, a definition of `bytes.lus`: every
  list of `size(T)` numbers is `Valid` at `T` (`lang.md` 3.5). So the
  lemma the model owes for `read` is over a list of numbers and the
  reading of `Valid`, and gives `from_bytes` of them. `write` is
  unchanged.
- **`as_value` below part 1 gave a content that is not the bytes.** The
  move gives the content `from_bytes(valid)`, whose bytes are
  `to_bytes(from_bytes(valid))`, and those need not be the bytes it took.
  With `p: Ref(Ref(U))` holding `r`, the access is split in two and each
  half taken by `as_full_bytes`: both are at `bytes_of(p)` with
  `to_bytes(r)`, the pieces of `r`. One half goes by `as_value` to a cell
  of `u64`, which pieces are `Valid` at, and back by `as_full_bytes`: by
  `bytes_of_value_at` it is at `bytes_of(p)` again, with `to_bytes(n)`,
  numbers. `agree` gives `to_bytes(r) = to_bytes(n)`. `n` is written to a
  new cell of `u64`, whose bytes are then `to_bytes(r)` by the equation,
  `Valid` at `Ref(U)`, and `as_value` with `from_to_bytes` gives a `Ref(U)`
  in the program equal to `r`. On the machine that cell holds eight
  numbers: an address with no provenance, and no `Exposed`. Full bytes of
  padding read as a record and given back as `.Uninit` give a false
  equation the same way. The checker and the kernel accepted it
  (`compiler/tests/holes/fail/an_address_made_from_the_number_of_its_pieces_through_a_shared_access`).
  `as_value` now takes `kept: Kept(T, bytes, part)` of `bytes.lus`, a
  judgment the checker and the kernel decide (`lang.md` 3.5): at part 1
  it holds, and below it the bytes are those of the value they make, so a
  byte of an integer is a number and a byte of padding is `.Uninit`. So
  the lemma the model owes for `as_value` below part 1 is an entailment
  where `ty_bytes T (from_bytes bs) = bs`, which is what the reading of
  `Kept` says, and at part 1 an update of the whole cell. That is the
  lemma `as_value`, over the reading of `Valid`, which asks a filled value
  and a type that keeps no erased level: the marks of the bytes are then
  the marks of the value, and the bytes hold no level a cell of `T`
  needs. `copy_bytes`
  and `freeze_bytes` owe nothing more: `copy_bytes` leaves in its target
  the content of its source, and `freeze_bytes` takes the whole access.

**How far.** Steps 1 to 4 are done. `in_block`, the mark of a cell, says
that its block ends below `2^64` (`in_block_number`). `Alloc` takes its
alignment, and `new_at a` gives an address whose number `a` divides
(`new_at_spec`). Step 3 is done, in `wide.v`, over the points-to of the
machine:

- `load_int` joins `k` bytes read highest first, and `load_int_spec`
  gives the number that the bytes are, lowest first (`le_num`), from any
  part of them, a piece read as that byte of the number of its address.
- `store_word` stores byte `j` of a word for each `j` below `k`.
  `store_int_spec` leaves the `k` low bytes of a number, `mem_int z k`,
  and `store_ref_spec` the eight pieces of an address, `mem_loc l 8`.
  Each takes the whole of the cells, whatever they hold.
- `load_ref` joins eight bytes with `HighOp` and `JoinRefOp`.
  `load_ref_spec` gives the address from any part of its eight pieces,
  and `load_ref_zero` gives the zero from eight zeros. On other bytes it
  has no step (`join_ref_loc_inv` of `bytes.v`).
- `mem_int_nums`, `mem_loc_nums` and `le_num_bytes` say that a load of an
  integer reads back what a store left, modulo `256 ^ k`, and reads the
  pieces of an address as its number.

They are not stated over `cells` yet: `loads` and `stores` of `machine.v`
are stated over them in step 5.

Step 4: `FreezeOp` is an operator of one operand whose evaluation is a
relation. On a number below 256 and on a piece it is a pure step. On
poison it gives any number below 256, by a rule of its own
(`wp_freeze_poison`). `freeze_spec`, in `wide.v`, is the one statement
over every byte: the result is below 256, and it is the number of the
byte where the byte has one. The loops `freeze_bytes` and `copy_bytes`
are in `std/bytes.v`.

Step 5 is done, with step 7, which takes from a cell the word it could still hold. A type has `ty_align` and `ty_bytes`; an integer,
`Byte`, a `Ref` and `Option(Ref(T))` are runs of bytes, read and
written by `load_int`, `load_ref` and `store_word`; a record lays out its
fields with padding, and its shell owns the padding. `access` carries
the three facts of its address (`placed_at`), and `placed` gives them at
every type, as the library states it. An allocation that makes an access
is at the alignment of its type: `local_begin`, `alloca`, `alloc_spec`,
`alloc_array` and `resize_array`. The facts pass to a part of a cell
(`placed_at_inner`): a cell of an array, since `ty_align T` divides
`ty_size T`, and a field, since its alignment divides its offset and the
alignment of the record. The shell of a record keeps the facts of the
record, so the mend gives them back (`record_placed`). The bytes of a
cell have the alignment 1, and `as_value` and `as_uninit` take the
alignment of `T` from their premise `aligned`.

Step 6 is done. `Wide k w` is one step of the language over `k` cells
from an address, made of `k` steps of ORC11: `LoadN`, `StoreN`, `CasN`
and `RmwN` (`lang.v`). The stamps of
the `k` cells need not be equal: in each cell the access reads or writes
the write that is the same number of stamps from the last write of the
cell, and it has no step where the cells disagree between that write and
their last writes. A compare-and-exchange joins the bytes it read
(`bytes_word`) and compares the word, and a write puts byte `j` of its
word in cell `j`, modulo `256 ^ k`. The base rules `wide_load`,
`wide_store`, `wide_cas` and `wide_rmw` are in `atomics/cell.v`, over
the rules of each cell in `base_logic/wide_lifting.v`. An atomic cell of
`atomic.lus` is a `u64`: eight cells that every access takes at once.
What changed above it:

- A store and a compare-and-exchange write a `u64`: the lemmas ask
  `0 ≤ z < 2^64` of what they write, which the library has from the
  type of the value. A load gives a `u64` (`cell_wrote_range`).
- An update in place writes its result modulo `2^64`, as the machine
  does. `rmw_thread` takes `fits` of `rmw`, and so does
  `seq_rmw_thread`: the result is the sum, or the difference, with no
  wrap.
- `clone` of `arc.v` is a loop of a load and a compare-and-exchange, as
  `arc.lus` is: a count of handles with no bound would wrap. It gives up
  where one more handle would not fit.
- A block has the layout of its type: the flag and the count of the
  program of `mutex.v` and the `Arc` of `arc.v` are records of two `u64`,
  and the block of a thread in `spawn.v` is a `u64` flag then the state.

Step 7 is done. A store, a compare-and-exchange and an update in place
have a step only where what they write is a byte (`is_byte_val` in
`lang.v`), and each base rule of a write asks it: `iwp_write`,
`iwp_cas_sc`, `iwp_rmw_at_sc` and the rules above them, in `lifting.v`
and `atomic_ops.v`. The update in place of a word asks it of every result
it may write; the update of a byte writes one always. `cell l q w` holds
a byte (`cell_byte`), since a new cell holds poison and a store asks a
byte (`store_spec`). So what a load gives is a byte, and `copy` asks
nothing more. The words of a value are bytes too (`ty_rep_byte`, a law of
a type): a record says it of its padding and an array of its empty
elements, and `word` holds a byte. The store of a value is so a store of
bytes, and `write` keeps its statement. `int`, one cell of a
whole word, is gone: the programs of the model that kept a number in a
cell keep a `u8`, which is one cell, or a `u64`, and the state of a
thread that is an address is the eight pieces of the address
(`store_state`, `load_state` in `threads/spawn.v`). A flag of one cell
that the atomics of gpfsl own is a `u8` (`access_u8_own`).

Step 8 is done: every extern of `bytes.lus` has its lemma, and a run of
bytes of a filled value is in its cells already. `freeze_bytes` takes the
access as the library states it, since each cell holds a byte.

What is there: the values and the operators, and no cell holds them yet.
A literal `LitPiece l k` is byte `k` of the address `l`, and `is_byte`
holds of poison, of a number below 256 and of a piece below 8. `ByteOp`
gives byte `k` of a number or of an address, `NumOp` the number of a byte,
`JoinIntOp` a number from its bytes, and `HighOp` then `JoinRefOp` an
address from its pieces 7 down to 0, or zero from zeros. The pieces joined
so far are `LitPart l k`, the pieces from 7 down to `k`: a literal of its
own, which is not a byte, so a `LitPiece` is a byte or nothing. `bytes.v`
has the laws: the bytes of a number joined give the number, the pieces of
an address joined give the address and nothing else does, and their
numbers joined give the number of the address when it is below `2^64`.

**The comparison of bytes.** `EqOp`, and the compare-and-exchange with
it, compares two numbers as numbers, and finds a piece equal to itself:
the same `k` of the same address. A piece against a number, against a
piece of another address or of another `k`, and poison against anything,
is not comparable, and the comparison has no step (`lit_eq`, `lit_neq`,
`lit_comparable`; `eq_op_bytes`, `piece_comparable` and
`poison_not_comparable` in `bytes.v`).

- Why. Whether byte 3 of an address is 7 depends on the number of the
  address. A comparison that answered would expose the address without
  saying so. The program that wants the answer takes `NumOp` of the piece
  first, and that is where the address is exposed. Two pieces that are the
  same literal are the same byte whatever the number is, so that case is
  decided with no number. Two different pieces may be the same number or
  not, so that case is not decided.
- A compare-and-exchange asks, as before, that every write it may read is
  comparable with the value expected. On a byte cell that holds only
  numbers this is the rule that was there, and it is used as it was: the
  invariant of the cell says "a number below 256". On a byte cell that may
  hold a piece it needs more: with a number expected, the invariant has to
  rule out a piece and poison in every write the thread may read; with the
  piece `LitPiece l k` expected, every such write has to be that same
  piece. A cell that may hold a number or a piece, at the choice of another
  thread, has no compare-and-exchange. The program cannot take `NumOp` of
  the cell inside the instruction, so there is nothing to offer it. An
  atomic cell of an address is not this case: it is eight cells compared
  as one address, in the step over several cells.

**The update in place of a byte.** `RmwAt w op e1 e2 or ow` has two forms.
`Rmw` is `RmwAt RmwWord`, the form that was there: it reads any number and
writes the result. `RmwB` is `RmwAt RmwByte`: it reads a number below 256
and writes the result modulo 256 (`rmw_reads`, `rmw_at_eval`). It has no
step where a write it may read holds a piece or poison, as the word form
has none on an address. The step `RmwS`, the progress lemma
`rmw_base_step` and the base rule `iwp_rmw_at_sc` are stated once for both
forms. `iwp_rmw_sc` and `iwp_rmw` are the word form with the statements
they had, and `iwp_rmw_byte_sc` is the byte form: the value read is below
256 and the value written is `zn mod 256`. The cells of the model are
still words, so everything above the base rule uses `Rmw`. When a cell
becomes a byte, the rules of `atomic_ops.v` are restated over
`iwp_rmw_byte_sc`, and nothing of the machine changes.

Then `ty_size` counts bytes, the layout has padding, and the integers
have a width. Arithmetic by width needs no byte: it is a program over the
pure operators of the machine, in `widths.v` (see "The integers of every
width").

What the machine still lacks is in the last section of "Atomics", and in
"What it costs" below.

- **An address** is a location: a block and an offset. A block is one
  allocation. Two locations of two blocks are never equal. `l >> n` is the
  location `n` cells after `l`, in the same block.
- **A cell** holds one byte: a number below 256, a piece of an address,
  or poison. Poison is what a cell holds before its first store.
- **A load** gives the byte of the cell. **A store** puts a byte in it,
  and has no step on another word. A load that is not atomic and races
  with a store, and two stores that race, are stuck.
- **An allocation** of `n` cells, `n` above zero, makes a new block of `n`
  cells that hold poison, or gives the word of zero and no block. **A free** takes a whole block. A load or a store
  in a block that was freed is stuck.
- **Undefined behaviour** is a stuck step. A lemma of an instruction proves
  that the step is not stuck.

In the logic, `l ↦{q} w` is the part `q` of the cell `l`, which holds `w`.
Any part loads; the part 1 stores. `†l…n` is the right to free the block of
`n` cells at `l`. `machine.v` builds five things on them:

- `cell l q w` is `l ↦{q} w` with a mark that never goes: the cell is inside
  an allocation, whose first cell and length the mark names. `w` is a
  byte. `cells l q ws` is a run of cells from `l`, one for each word of
  `ws`.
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
- `new` never fails and a block is never resized, so `alloc` and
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
ty_align   : nat                            the alignment, a power of two below 2^64
ty_bytes   : ty_car → list (option byte)    the bytes of a value, none for padding
ty_filled  : ty_car → Prop                  Filled(value): no empty cell at any depth
ty_fixed   : bool                           a value of no cell is known from its type
ty_layout  : Layout                         layout(T), as the checker computes it
ty_view    : ty_car → Rep ty_layout         rep(value): a value seen through it
ty_erased  : bool                           the type has no bits: held at 0 or tracked
```

`ty_align` divides `ty_size`. `ty_bytes v` has `ty_size` entries: it is
`to_bytes` of `bytes.lus`, with `None` for `.Uninit`. A `byte` is `Num n`
or `Piece l k`. The layout of section 5 of `lang.md` is computed in
`types.v` from sizes and alignments: `struct_offsets`, `struct_size` and
`struct_align` for a record or a tuple, `tag_offset`, `tag_size` and
`tag_align` for a type with a tag of `w` bytes.

`ty_rep v q ws` says that `ws` are the words of `v` in the program, and
holds the part `q` of every token `v` holds. An erased field is in the value
and has no word. A token in the value has no word and is in `ty_rep`.
`ty_fill v` is one mark for each cell: a value fills its cells, but for an
array, whose value has an empty cell where its element is empty, and for
the padding of a record, which is empty in a value too.

A type has these laws, and every lemma below holds of every `type`:

- `ty_fill_mark`: no value marks its cells as the empty content does, nor
  as an empty array around it does.
- `ty_agree`: a value is known from its words, its tokens, its marks and
  its erased part. `ty_code` is read only for a type of no cell.
- `ty_join`: two parts of the tokens of a value join.
- `ty_filled_fill` and `ty_filled_rep`: a filled value marks full the
  bytes it defines and empty the bytes it leaves free, and its words hold
  its bytes. So its access is the access to its bytes (`as_full_bytes`).
- `ty_fixed_code`: where the type is fixed and takes no cell, two values
  have one `ty_code`.
- `ty_wf_bytes` and `ty_rep_wf`: a value of the type is well formed
  (`ty_wf`: an array value has its length), a value the program holds is,
  and the bytes of a well formed value are as many as the cells of the
  type.
- `ty_decode_rep`: the words of a filled value of a type that keeps no
  erased level, and that is fixed where it has no cell, decode to that
  value (`ty_decode`). A prophecy reads its values so.
- `ty_rep_bytes` and `ty_bytes_known`: the words of any value hold its
  bytes, and a filled, well formed value of such a type is known from its
  bytes. `from_to_bytes` stands on it.

| The language | The model |
|---|---|
| `Integer(sign, width)` | `integer signed k`, `k` bytes at the alignment `k`: the `k` low bytes of the number, lowest first, as `Num`. `u8`, `u64` and `i64` are three of them. `read_integer` is `load_int` over them and `write_integer` is `store_word` (`instructions.v`). |
| `Byte` | `byte_ty`: one byte, `Num n` with `n` below 256 or `Piece l k` with `k` below 8 |
| `Ref(T)` | `ref T`: the eight pieces of a location, at the alignment 8, whose number has the bound of `T` (`fits_at`): above zero, and a cell of `T` there ends below `2^64`. `read_ref` is `load_ref` and `write_ref` is `store_word`. |
| `Option(Ref(T))`, of the niche shape | `option_ref T`: the pieces of the address, or eight zero bytes for `.None`. `read_option_ref` and `write_option_ref`. |
| `Unaligned(T)` | `unaligned T`: `T` at the alignment 1, the same values and bytes |
| a type of several constructors with a tag | `tagged R Rs w`, over the records of its constructors, `R` the first (`variants.v`): the number of the constructor in the `w` bytes of the tag, then its record at `tagged_start`, then padding. `w` is an alignment and holds the number of the last constructor. Its layout is the `.Tagged` the checker computes (`tagged_records_layout`). Where a constructor is not fixed, every cell keeps one level more, which holds the value. |
| a type of several constructors with no tag | `untagged R Rs j`: the record of the constructor `j`, the one the indices leave at the instance, at offset 0, then padding. Its empty content marks the padding `2`, so that a constructor of no size is not read as empty. |
| a type of several constructors of the niche shape | `niche R Rs held at width low`: the record of the constructor `held` at offset 0, then padding; the `j`-th other constructor is the number `low + j` in the `width` bytes at `at`, every other byte free. `niche_ok` decides what the shape asks of the records: every other one takes no byte, the number lies in the record of `held`, `width` bytes tell the others apart, and the empty content of `held` marks no cell as a value does. A value of `held` carries `niche_free`: its bytes leave out every number taken (`leaves_out`). A tag of `n` constructors leaves out every number from `n` below `2^(8w)` (`tagged_leaves_out`), and an address leaves out 0 (`ref_leaves_out`). An unsigned field that a proof beside it holds in `lo ..= hi` leaves out every number below `2^(8w)` outside it (`integer_leaves_out`), so each number taken just below `lo` (`taken_outside`, `integer_leaves_out_taken`), and above 0 it leaves out 0 (`integer_leaves_out_zero`). A record leaves out what its field `k` leaves out, at the offset of the field (`record_leaves_out`), so the record of `.Some` of `Option(Ref(T))` leaves out 0 (`record_ref_leaves_out`). A value of `held` whose record leaves out every number taken carries `niche_free` (`niche_free_leaves_out`). The layout `.Niche` carries every record, so `whole` sees the fields of no bits of the others. |
| an atomic cell | `u64`: eight cells of the machine, at the alignment 8. An atomic instruction of 8 bytes reads and writes the eight as one step (`atomics/cell.v`). |
| `Content(T)` | `content T`: `Uninit` or `Init v` |
| `Part` | `Qp`, the positive rationals: `part_top(p) / part_bottom(p)`, a bijection (`part_q`). `part_sum` is `+`, `part_half` is `/ 2`, `part_of` is `*` (`std/parts.v`, above). |
| `size(T)` | `ty_size T`, in bytes: a cell of the machine for each |
| `align(T)`, `Aligned(T, at)` | `ty_align T`, and `aligned T l`: `ty_align T` divides `addr l` |
| `at_cell(at, i)`, `at_offset(at, from, count)` | `at_cell T l i` and `at_offset T l from`: `l >> (i * ty_size T)`. The count of a range is in its type only. |
| `retype(at, U)` | `retype l`: `l` itself (`std/memory.v`) |
| `Access(at, content, part)` | `access T l c q`: the three facts of the address `l` (`placed_at T l`: `aligned T l`, `0 < addr l`, `addr l + ty_size T < 2^64`), and the part `q` of the cells at `l` with the words the content says, of the tokens the content holds, of the marks `content_fill T c`, and of the towers `content_ghost T c` |
| `Shell(at, content, part, taken)` | `shell_named Ts l c q taken`, which is `shell Ts l c q` at every `taken` (`shell_named_erased`): `taken` names the tokens the cut gave out, for the checker, and is erased. `shell Ts l c q`: the three facts of the address of the record; where the record keeps a level, on each cell of the record the part `q` of the level above the levels of its field, which holds the fields of `c` as erased values; and the part `q` of the cells of padding |
| `Gave(T, token, rest)` | no value: a type that only names, in the `taken` of a shell |
| `Alloc(at, by = heap, part)` | `alloc T l q`: `block l (ty_size T) q` |
| `Frozen(at, content)` | `frozen T l c`: `∃ V, ⊒V ∗ inv memN (∃ q, @{V} access T l c q)`, an invariant that keeps some part of the access for ever |
| `Heap` | `True`. The allocator of the machine keeps nothing. |
| `Device(at, part)` | `device T l q`: `True`. A register is not memory of the machine. |
| a value of `T` held by the program | its words `ws`, with `ty_rep v 1 ws`, and filled: `ty_filled v` |
| `T: * Type` | `Copy T`: `ty_rep` is persistent and no part changes it |
| `Splits(T)` | `Splits T`: `ty_rep` is fractional in the part |

An empty content says three things. `content_rep T Uninit q ws` says only
that `ws` has the length of `T`: an empty cell holds bytes nobody knows.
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
  of its fields, on each of its cells, where one of its fields of no cell
  is not fixed: an erased field, or an array of cells of no size. Cells
  nest, the first cell of a record is the first cell of its first field,
  so a cell has a level for each such record around it. A record whose
  fields are all fixed keeps no level (`record_fixed`): its fields say
  all of it, and its access is the access to its bytes, which hold no
  level.
- An array keeps nothing of its own. Its erased part is that of its
  elements, so an array of one cell is that cell, and an array is its
  ranges. What tells `.Uninit` from `[.Uninit; n]` is the mark of each
  cell, which is one more under an array that is empty as a whole.
- A type of no cell has no level. Its erased part is in the record around
  it. Alone, it is in no access: `erased_any`.

The types the lemmas are stated over:

- `word A f` is one cell whose word is `f a`, a byte, with `f`
  injective. `integer`, `byte_ty`, `ref` and `option_ref` are runs of
  bytes (`run`).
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

**The layout is computed.** The layout of a record is that of section 5 of
`lang.md`: each field at the next offset its alignment divides, then
padding up to the alignment of the record, the largest of its fields'.
`record_offsets Ts` is the list of the offsets, and a lemma on a record
takes the offsets `os` with `os = record_offsets Ts`. The cells of padding
are cells of the record: an access to it holds them with any bytes,
empty in a value as in an empty record, and with no erased part. Its cut
gives them to the shell (`pads`). The bytes of the padding are `None`. For
an array the model fixes what the language states: element `i` is at
`i * ty_size T`, and the array takes `n * ty_size T` cells, at the
alignment of `T`. `ty_size` counts bytes. The words of every value are
bytes (`ty_rep_byte`), so a store of a value is a store of bytes.

**The layout as data.** `layout(T)` and `rep(value)` of the prelude are
externs, which the checker computes one former at a time. The model reads
them as `ty_layout T` and `ty_view T v`. `layout.v` transcribes the
definitions of the library over them, over `nat` and `byte`, with the
names of the library: `size_of`, `align_of`, `Rep`, `FilledRep`,
`serialize`, `BoundedRep`, `whole`, `Reads`, `apart_in`, `laid_apart`,
`Valid` and the rest. A `Content(T)` there is an `option`: `.Uninit` is
`None`, so `Content(Byte)` is the `option byte` of `ty_bytes`. A
definition that names a type takes its layout and its view in place of
`layout(T)` and `rep`. Each former has the layout the checker gives it:

| Former | `ty_layout` | `ty_view` | `ty_erased` |
|---|---|---|---|
| `integer signed k` | `Scalar'(Number(signed), k, k)` | `integer_bytes`: the `k` low bytes of the pattern, which are `num_bytes z k` | no |
| `byte_ty` | `Scalar'(Byte, 1, 1)` | `[b]` | no |
| `ref T` | `Scalar'(Address, 8, 8)` | `address_rep`: the number of `l`, `size_of(ty_layout T)`, which is `ty_size T`, and `pieces l` | no |
| `option_ref T` | the niche shape, `Niche(Choice(Record'(End', 0, 1), Last(Record'(Field(0, Scalar'(Address, 8, 8), End'), 8, 8))), 1, 0, 8, 0, 8, 8)` | the record of `.None`, or that of `.Some` | no |
| `unaligned T` | `Unaligned(ty_layout T)` | that of `T` | that of `T` |
| `array T n` | `Array(ty_layout T, n)` | `rep_cells` of the cells | that of `T` |
| `record Ts` | `Record'(fields_layout 0 Ts, size, alignment)` | each field with bits, through its layout | no |
| `erased`, `token`, `whole_token` | `no_bits`, `Record'(Erased(End'), 0, 1)` | `()` | yes |
| `word` | `Array(Scalar'(Byte, 1, 1), 1)` | `[None]` | no |

The checker lays out a type of class `ghost` or `tracked` as a record of size
0 whose chain is one `Erased` link (`lang.md` 2.10), so the three types
with no bits have that layout, which is not whole. A field of such a
type is `Erased` in its record, and moves no offset. Any other field is a
`Field` at the next offset its alignment divides, an empty record and an
array of no cell too: `ty_erased` tells the two apart, which the size
cannot. The offsets of the fields are `record_offsets`
(`fields_layout_offsets`). A word is no type of the language, and the
checker gives it no layout. It is one byte the model does not know, so its
layout is one byte with its cell empty: one cell, no byte defined, never
filled, as `ty_bytes` and `ty_filled` of the word say.

The laws of the layout, which every `type` proves:

- `ty_layout_size`, `ty_layout_align`: `size_of ty_layout = ty_size` and
  `align_of ty_layout = ty_align`. `ty_layout_sized`: the layout is no link
  of a chain. `ty_erased_none`: a type with no bits has the size 0 and the
  alignment 1.
- `ty_view_filled` and `ty_filled_view`: a well formed value is filled
  where it is `FilledRep`, at every type (`ty_view_filled_iff`).
- `ty_view_bounded`: a well formed value is `BoundedRep`.
- `ty_view_bytes`: `fit ty_size (serialize ty_layout (ty_view v) 0)` is
  `ty_bytes v`, for a well formed value. So `to_bytes` is `ty_bytes`.
- `ty_view_apart`: the parts of a well formed value of a whole layout lie
  apart. It is `layout_apart` of `bytes.lus`.
- `ty_view_reads`: where `Reads ty_layout (ty_view v) bs at` holds of a well
  formed value, each byte that `ty_bytes v` defines is the byte at its index
  in `bs` from `at` (`bytes_read`).
- `ty_whole_heights` and `ty_whole_fixed`: a whole layout keeps no erased
  level, and its type is fixed.
- `ty_whole_rep`: at a whole type, the words that hold the bytes of a
  filled, well formed value are its words, where each word is a byte.
- `ty_erased_bare` and `ty_erased_filled`: a type with no bits marks no
  cell and defines no byte, and where it is fixed every well formed value
  of it is filled. A record skips such a field in `ty_filled`, and these
  two give its laws there.

`valid_reads` puts them together: a proof of `Valid` whose value is well
formed gives that the value is filled, that each byte it defines is that
byte of the bytes, that the type keeps no erased level and is fixed, and
that words holding the bytes of the value, each a byte, are its words.

Where the laws say less than the library reads: a value they speak of is
well formed. An integer of the model is any `Z`, and the bytes of `256` at
`u8` are those of `0`: `Reads` gives no `ty_wf`. An array value of the
wrong length does not lie apart. A value of the library is a value of its
type, as `bytes_len` reads it.

### A type that mentions itself through a token

`lang.md` 2.4 reads `Self` in the arguments of a declared former, and in an
argument that is not a `Type` it does not read the parameters of a
constructor, which repeat the type the value has there. So
`Node(at: Ref(Option(Self)), a: Access(at, .Uninit))` is a type, and so is a
request whose field is an invariant over a cell of requests, the mailbox of
`driver.lus`. `recursive.v` proves what the reading of such a type rests on.
It has not been built yet.

- `access_uninit_shape`: `access T l Uninit q` reads of `T` its size, its
  alignment, the marks of an empty cell and the heights of its erased part.
  The layout of a type is computed before any reading, so the field `a` of
  `Node` reads the same at every reading of `Node`.
- `chain_fix_unfold`: for a map `F` on readings that keeps entailment and
  goes through the union of a rising chain, the union of the
  approximations, `F` applied `n` times to `False`, is a fixpoint of `F`.
  The access at `.Init(v)` holds `ty_rep T v` beside its cells, under `∗`
  and `∃`, so the reading of a type through such accesses is such an `F`.
  `chain_fix_timeless`: the union is timeless where `F` keeps timeless
  readings, which `ty_rep_timeless` asks. No later guards the recursion.
  A wand from the reading of `Self` is no such `F`, and `lang.md` 2.4 still
  refuses `Self` to the left of an arrow inside a token.

The fact of an invariant holds the code of its content and not its meaning
(`PInv` of `invariants/props.v`), so an invariant whose content names the
type that carries the fact reads no meaning twice. What the model does not
have yet is the code: a code of a type in `tokens.v` is a finite tree, and
the code of an access to a cell of a request holds the code of a request.
A code by name, read through the types of the program as the fixpoint
above, is the step left.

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

  for every mask `E` that holds `memN`. A move on an invariant that any
  thread opens holds the mask of those invariants that a step lends, as
  the update of Iris holds its invariants: see "The thread that runs".
  Most are proved as the entailment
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

A value of `T` that a function that runs takes or gives is its words
`ws`, with `ty_rep v 1 ws`, and is filled, `ty_filled v`: `held` of the
prelude says it (`lang.md` 2.10). A lemma that gives a value gives a
filled one. `read`, `move_out`, `read_at` and `move_out_at` give the value
of a content that `Full` makes filled; `device.read` gives `ty_filled`;
every other instruction and call to C gives a value of a type that holds
no array (an integer, a `Byte`, a `Ref`, the unit): a run of bytes, whose
`ty_filled` holds of every value (`run`). `threads.join` gives the
words the thread left with its family `Q`, which says what the function
of the thread gave. A lemma that takes a value and does not use that it
is filled does not ask it, which is stronger; `held_bounded` and
`layout_apart` ask it and do not use it, as their signatures read.

A lemma has the premises of its signature, all of them and no other. The
logic is affine: a lemma may drop a token. So a premise that is there only
to keep a token from being dropped is in the lemma and is not used. The
same of a bound that keeps an address inside its array: the machine adds
any offset. The table says which.

## The lemmas

The forms of memory that the checkers have built in, each with the lemma
that proves it. The externs of `std/memory.lus` are in the table of the
section "The library against the model". `Print Assumptions` says "Closed
under the global context" of each lemma of both tables: see
`assumptions.v`. The last column names a premise that the proof does not
use.

| Form | Lemma | File | Not used |
|---|---|---|---|
| `size` of an array | `array_sized` | `access.v` | |
| the cell of a local | `local_begin`, `local_end` | `builtin.v` | the content of the end |
| the address of a field | `field`, with `at_field` | `builtin.v` | |
| the cut of a record by field | `record_cut_mend`, `record_uninit_cut_mend`, left to right | `builtin.v` | |
| the tokens of a record, at its cut | `accesses_token`, `accesses_whole_token`, `accesses_erased` | `builtin.v` | |
| the mend, where each field holds what it was cut with | `record_cut_mend`, `record_uninit_cut_mend`, right to left | `builtin.v` | |
| the mend at part 1 | `record_mend_whole`, `record_uninit_mend_whole` | `builtin.v` | |
| the mend that takes a token of an `extern` former that the cut did not give, as the one the content names | `token_one_value`, `whole_token_one_value` | `builtin.v` | |
| the cut of a variant in a cell, at its constructor | `variant_cut_mend`, left to right | `variant_cells.v` | |
| the mend of a variant, to the content of its shell | `variant_cut_mend`, right to left | `variant_cells.v` | |
| the mend of a variant at part 1 | `variant_mend_whole`, `variant_uninit_mend_whole` | `variant_cells.v` | |
| a `match` on the address of a variant, through the shell of its cut | `shell_reads_tag`, with `variant_shell_tag` | `variant_cells.v` | |
| the cut of a variant with no tag, at its constructor | `untagged_cut_mend`, left to right | `variant_cells.v` | |
| the mend of a variant with no tag, to the content of its shell | `untagged_cut_mend`, right to left | `variant_cells.v` | |
| the mend of a variant with no tag at part 1 | `untagged_mend_whole`, `untagged_uninit_mend_whole` | `variant_cells.v` | |
| the cut of a variant of the niche shape, at the constructor with bytes | `niche_cut_mend`, left to right | `variant_cells.v` | |
| the mend of a variant of the niche shape, to the content of its shell | `niche_cut_mend`, right to left | `variant_cells.v` | |
| the mend of a variant of the niche shape at part 1 | `niche_mend_whole`, `niche_uninit_mend_whole` | `variant_cells.v` | |
| a token inside a content | `token_out`, `access_token_out`, `alloc_token_out`, `whole_token_out` | `builtin.v` | |
| a piece of an array | `piece`, `piece_same`, `cell_piece` | `access.v` | |

The lemmas on a record take the layout: `os = record_offsets Ts`.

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
  it. The shell holds the three facts of the address of the record, and
  the access to each field those of its own address, which follow from
  them. So a token and an erased field come out with the facts of the
  address of their field, and the mend takes them from the shell.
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
say that a shell is cut by part and that two parts of a shell that keeps a
level name the same erased fields. `whole_token_not_below` says that no access below part 1
holds a token with no part. `alloc_whole_alone` says that the whole `Alloc`
is never held beside a part of it.

### Why a statement asks what it asks

Each of these is a lemma, and each shows that a premise is needed.

- **A cell.** An access to no cell is nothing but the facts of its
  address: `unbounded_empty` gives the access to an empty array at every
  address that has them and at every part, and `frozen_empty` gives its
  whole access beside its `Frozen`. So `bounded`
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

- `Alloc(at, by, part)` is `alloc` at both regions: the machine has one
  allocator. `deallocate_libc` is the step of `free`, with no `Heap`.
- `join_part` of two whole accesses to a cell of no size, whose content
  holds a token with no part, gives one access at part 2 with one content:
  one of the two tokens is dropped. The logic does not see it. The count of
  the checker does, if it ever proves the two addresses equal.
- `numbers_apart` says more than `lang.md` 2.12: `==` on the addresses of
  two live cells decides whether they are one cell. `eq_ref_spec` is the
  rule of `lang.md`, which compares numbers and gives no more.
  `renumber_safe` and `two_cells_safe` are the two on programs.

## The integers of every width

`widths.v` proves the externs of `fixed_integers.lus` over the machine as it is.
A word of the machine is an integer with no width. An integer of
`Integer(sign, width)` is a word in the range of its type (`integer`):
`int_of` is the word, and `nat_of` is the word of an unsigned type as a
natural number. Each operation is an expression over `+`, `-`, `*`,
`` `mod` ``, `≤`, `<` and `=`, and its lemma is generic in the sign and the
width. `Print Assumptions` says "Closed under the global context" of each.

| Extern | Lemma | The program |
|---|---|---|
| `natural`, `integer` | `nat_of`, `int_of` | |
| `integer_natural`, `integer_range_low`, `integer_range_high`, `integer_injective` | `int_nat`, `int_range_low`, `int_range_high`, `int_inj` | |
| `pattern` | `pattern`, with `pattern_bound`, `pattern_unsigned` | |
| `fixed_integer_sum`, `fixed_integer_difference`, `fixed_integer_product` | `add_exact_spec`, `sub_exact_spec`, `mul_exact_spec` | The operator. |
| `fixed_integer_quotient` | `div_exact_spec`, over `udiv_spec`, `sdiv_spec` | `udiv` on an unsigned type, `sdiv` on a signed one. |
| `fixed_integer_remainder` | `rem_exact_spec`, over `srem_spec` | `` `mod` `` on an unsigned type, `srem` on a signed one. |
| `decide_fixed_integer_less`, `decide_fixed_integer_equal` | `lt_spec`, `eq_spec` | The operator. |
| `decide_fixed_integer_less_or_equal`, `decide_fixed_integer_not_equal` | | No lemma. |
| `wrapping_sum`, `wrapping_difference`, `wrapping_product` | `add_wrap_spec`, `sub_wrap_spec`, `mul_wrap_spec` | The operator, then `wrap`. |
| `checked_sum`, `checked_difference`, `checked_product` | `add_checked_spec`, `sub_checked_spec`, `mul_checked_spec` | The operator, then `checked`. |
| `checked_quotient`, `checked_remainder` | `div_checked_spec`, `rem_checked_spec` | `division_checked` around the exact form. |
| `and`, `or`, `xor` | `and_spec`, `or_spec`, `xor_spec` | The operator, `bits_exact`. |
| `shift_left` | `shl_spec` | The operator, then `wrap`. |
| `shift_right` | `shr_spec` | The operator. |
| `checked_shift_left`, `checked_shift_right` | `shl_checked_spec`, `shr_checked_spec` | `shift_checked` around the exact form. |
| `convert`, `checked_convert`, `wrapping_convert` | `convert_spec`, `convert_checked_spec`, `convert_wrap_spec` | Nothing, `checked`, `wrap`. |
| `not` | `not_spec` | `XorOp` with all ones, then `wrap`. |
| `count_ones`, `count_leading_zeros`, `count_trailing_zeros` | `popcount_spec`, `clz_spec`, `ctz_spec` | The operator at the width. |
| `swap_bytes`, `reverse_bits` | `bswap_spec`, `bitreverse_spec` | The operator at the width, then `wrap`. |
| `fixed_integer_minimum`, `fixed_integer_maximum` | `min_spec`, `max_spec` | A comparison. |
| `rotate_left`, `rotate_right` | `rotate_left_spec`, `rotate_right_spec` | The count modulo the width, then `rotate`. |
| `wide_product`, `sum_with_carry`, `difference_with_borrow` | `mul_wide_spec`, `add_carry_spec`, `sub_borrow_spec` | The operator, then a call of `ok` with the low word and the high word. |

`natural_low_byte` and `bytes_from_numbers` of `bytes.lus` are proved in
`widths.v` too, with `pattern_from_numbers`, `integer_bytes_num_bytes`
and `from_numbers_decode`: see `bytes.lus`.

What each row says, where the name does not:

- **An exact form** gives the word the operator gives. What it owes says
  that this word is in the range (`fits_range`, `quot_range`,
  `rem_range`), and a result with that word is the result (`Is_int`).
  `rem_exact_spec` does not use `divides`.
- **`wrap`** takes the word modulo `2 ^ bits`. On a signed type it adds
  `2 ^ (bits - 1)` before and takes it away after. Its word is in the
  range, it is the same modulo `2 ^ bits`, and it is the word itself where
  that is in the range (`wrap_z_range`, `wrap_z_mod`, `wrap_z_fits`).
- **A checked form** compares the word with the two ends of the range. A
  value of the machine is one word, so the `Result` is not a value: the
  program ends in a call of `ok` with the result or of `err` with nothing,
  the two branches of a `match` on it. The lemma asks the weakest
  precondition of each call, under what the extern gives on that side.
- **The division.** The machine has `` `mod` `` and no quotient. `udiv` is
  a loop: the quotient by twice the divisor, doubled, and one more where
  the rest allows. `sdiv` and `srem` work on the two distances from zero
  and put the sign back. So a division is a program of several steps here,
  and one instruction in the language.
- **The numbers of `Nat` next to a power of two** are read in `Z`: `Fits`
  on an unsigned type, `nat_bound` and `pattern`.

- **The bits.** The machine has five pure operators for them, in
  `lang.v`: `AndOp`, `OrOp`, `XorOp`, `ShlOp` and `ShrOp`. A word has no
  width, so each reads it in two's complement with no end: a word below
  zero has ones all the way up (`Z.land`, `Z.lor`, `Z.lxor`, `Z.shiftl`,
  `Z.shiftr`). A shift has no step by a count below zero. The operation on
  two words of a type gives a word of that type (`bits_op_range`), and its
  low bits are `bitwise` of the prelude on the low bits of the operands
  (`bitwise_bits_op`, `bits_pattern`). `bitwise` is the function of the
  prelude, written again bit by bit.
- **The counts of bits and the orders of bytes and of bits.** The machine
  has five more operators, which read the low `n` bits of a word, `n` the
  second operand: `CtpopOp`, `CtlzOp`, `CttzOp`, `BswapOp` and
  `BitrevOp`, each a function of `Z` of its own in `lang.v` (`ctpop_z`,
  `ctlz_z`, `cttz_z`, `reverse_z`), as LLVM states each intrinsic at a
  width. Each reads the low bits alone (`ctpop_low` and the like), and on
  them each is the function of the prelude written again over `nat`
  (`ones_ctpop`, `leading_zeros_ctlz`, `trailing_zeros_cttz`,
  `reverse_digits_reverse`). A count is a value of every type of the width
  (`count_range`).
- **A rotation** is the pattern shifted left by the count and right by the
  width less it, added, and brought into the range: the bits a shift left
  pushes past the width come back at the bottom (`rotation_mod`). The
  count is the pattern of the second operand modulo the width, so every
  count is valid. `int_lesser` and `int_greater` of the prelude are read as
  `Z.min` and `Z.max`.
- **The two words** of `mul_wide`, `add_carry` and `sub_borrow` are the
  whole result modulo `2 ^ bits` and its quotient by it, or the borrow.
  The model has no value of two words, so each ends in a call of `ok` with
  the two, as a checked form ends in a call.
- **The shifts.** A shift left is the operator and then `wrap`. A shift
  right is the operator alone: it rounds down, so it keeps the sign, and
  its word is in the range (`shr_range`). `shl_spec` and `shr_spec` do not
  use `shifts`: a word has no width, so a count past the width is no
  undefined behaviour here, and the instruction of a processor has one.
  `int_floor` of the prelude by a power of two is read as the quotient of
  `Z`, which rounds down.

**How the prelude is read.** `div`, `rem`, `int_div` and `int_rem` are
total in the prelude, and so are the functions of Rocq they are read as,
with the same values at a divisor of zero: `div(a, 0)` is 0 and
`rem(a, 0)` is `a`. `int_mod(x, m)` is `` x `mod` m `` of `Z`, which is
never below zero. `pattern` is `` int_of x `mod` 2 ^ bits `` at both
signs, which on an unsigned type is `nat(x)` (`pattern_unsigned`).

## The floats of both precisions

`floats.v` proves the externs of `floats.lus` over the machine as it is.
The machine has no float. A float is its bits: the word of the unsigned
integer of its width (`float`), and `bits_of` is that word as a natural
number, as `nat_of` is. LLVM keeps every bit of a float through a load, a
store and a `bitcast`, so `to_bits` and `from_bits` are the word itself,
and a float in memory is read as the unsigned integer of its width, which
has the same layout and the same bytes. Each instruction on floats is the
program over the word that gives the bits LangRef states it gives, and its
lemma is generic in the precision. No lemma needs a theory of the reals:
each is arithmetic on words. `Print Assumptions` says "Closed under the
global context" of each.

Names of `floats.lus`: `Float` (`float`), `bits_of` (`bits_of`).

| Extern | Lemma | The program |
|---|---|---|
| `to_bits`, `from_bits` | `to_bits_spec`, `from_bits_spec` | The word. |
| `equal_bits_give_equal_naturals` | `bits_inj` | |
| `negation`, `absolute`, `copy_sign` | `negate_spec`, `abs_spec`, `copysign_spec` | The weight of the sign added modulo the width, the word modulo the weight of the sign, and that and the sign bit of the second word. |
| `is_negative` | `is_negative_spec` | A comparison with the weight of the sign. |
| `is_nan`, `is_infinite`, `is_zero`, `is_subnormal` | `is_nan_spec`, `is_infinite_spec`, `is_zero_spec`, `is_subnormal_spec` | A comparison of the bits below the sign. |
| `decide_before`, `decide_before_or_same`, `decide_same` | `less_spec`, `less_equal_spec`, `equal_spec` | False where either word is a NaN, and the operator on the two keys where neither is. |
| `decide_not_same` | | No lemma. |
| `to_integer` | `to_integer_spec` | The fields, the significand shifted by the exponent less the place of its point, its sign, then the range. |
| `from_integer` | `from_integer_spec` | The count of digits by `CtlzOp`, the top digits kept and rounded, then the fields. |

What each row says, where the name does not:

- **The functions of `floats.lus`** that a statement names are written
  again over `nat`, line against line: `sign_place`, `sign_bit`,
  `unsigned_bits`, `exponent_field`, `fraction_field`, `exponent_top`,
  `class_of`, `order_key`, `Ordered`, `Before`, `NotAfter`, `Same`,
  `bias`, `significand`, `scale`, `truncated`, `saturated`, `round_up` and
  `rounded`. Each is read in `Z` where a program computes (`class_of_Z`,
  `order_key_Z`, and the like). `saturated` returns an `Int` of the
  prelude, read as `Z`: `int_greater` and `int_lesser` are `Z.max` and
  `Z.min`.
- **The fields.** The weight of the sign is a multiple of the weight of
  the exponent, so the fraction is the low bits of the whole word and the
  exponent is at most all ones (`fields_split`). A NaN is a word below the
  sign above the exponent of all ones with a fraction of zero, an infinity
  is that word, a zero is zero, and a subnormal number is above zero and
  below the lowest exponent (`class_of_Z`).
- **The order.** The key of a word is above the weight of the sign by the
  bits below it where the sign is clear, and below it by them where it is
  set (`order_key_Z`). Each comparison reads the two keys, and gives false
  where either word is a NaN.
- **The conversions** are lines of steps: each `if:` chooses between two
  words already computed, and each count of a shift is taken at zero where
  it would be below zero, which is what `sub` of `Nat` does. Each word is
  named as it is computed, so the program does not grow
  (`to_integer_steps`, `from_integer_steps`). A float to an integer gives
  `saturated` (`to_integer_z_saturated`), always in the range of the type.
  An integer to a float gives `rounded` (`from_integer_z_rounded`): the
  count of digits is 64 less `leading_zeros`, read by `CtlzOp` through
  `leading_zeros_ctlz`, and a word that is not zero is below 2 to that
  count (`ctlz_lt`), so the digits kept are at most `2 ^ (fraction_bits +
  1)` and the bits are below 2 to the width.

`rounding.v` proves the arithmetic of `floats.lus` against Flocq. The
machine has no float, and LLVM states `fadd`, `fsub`, `fmul`, `fdiv`,
`llvm.sqrt` and `llvm.fma` with no flag as the operations of IEEE-754 in
its default environment, to the nearest with ties to even, and `fpext` and
`fptrunc` as its conversion between formats. Flocq has no conversion, so
`convert` is written as CompCert writes it: a NaN to any NaN, an infinity
and a zero to those of their sign, and a finite float to its value rounded
by `binary_normalize` at the other format. So the program
of each extern is Flocq's operation on the floats the bits of its operands
decode to, and its lemma says that the outcome the library writes is
`Gives` of the bits of that float, for any NaN Flocq gives. Each is
**less**: a lemma on the bits, not on a program of the machine, which
stands on that reading of the instruction. `difference` is the sum with
the sign bit of `b` flipped, as LLVM states `fsub`. The functions of
`floats.lus` the outcomes name are written again over `Z`, line against
line, for any format Flocq's `Bits` takes; `value` is `B2R` of the float
the bits decode to. These lemmas rest on the axioms of the real numbers
of Rocq's library, as Flocq does.

| Extern | Lemma | File |
|---|---|---|
| `float_sum`, `float_difference` | `sum_outcome_spec`, `difference_outcome_spec` | `rounding.v` |
| `float_product`, `float_quotient` | `product_outcome_spec`, `quotient_outcome_spec` | `rounding.v` |
| `square_root` | `root_outcome_spec`, over `root_bits_spec` and `isqrt_spec` | `rounding.v` |
| `fused_multiply_add` | `fused_outcome_spec` | `rounding.v` |
| `to_precision` | `converted_outcome_spec` | `rounding.v` |

## The vectors of fixed integers

`simd.v` proves the externs of `simd.lus` over the machine as it is. The
machine has no vector. A vector is its lanes: `count(lanes)` integers of
its sign and width, lane 0 first (`vector`). `lane(v, i)` is the pattern
of the integer of lane `i`, as a natural number, and 0 past the last lane.
A value of the machine is one word, so an operation that gives a vector
ends in a call of `ok` with the words of its lanes, lane 0 first, as
`mul_wide` ends in a call with two words. Each argument of that call is the
program of `widths.v` for the scalar operation on that lane: LLVM states
each instruction on a vector lane by lane. A reduction folds the scalar
operation over the lanes, lane 0 first, and names each step before the
next reads it (`fold_lanes`). `Print Assumptions` says "Closed under the
global context" of each lemma.

Names of `simd.lus`: `Vector` (`vector`), `lane` (`lane`).

| Extern | Lemma | The program |
|---|---|---|
| `lane_bound`, `vector_injective` | `lane_bound`, `vector_inj` | |
| `splat` | `vector_splat_spec` | The word, once for each lane. |
| `extract` | `vector_extract_spec` | The index compared with that of each lane. |
| `insert` | `vector_insert_spec` | In each lane, the index compared with that of the lane. |
| `shuffle` | `vector_shuffle_spec` | For each cell of the key, in order, the word of the lane it names among those of `a` and then `b`. |
| `wrapping_sum`, `wrapping_difference`, `wrapping_product` | `vector_add_wrap_spec`, `vector_sub_wrap_spec`, `vector_mul_wrap_spec` | The program of `widths.v` on each lane. |
| `lanes_minimum`, `lanes_maximum` | `vector_min_spec`, `vector_max_spec` | The same. |
| `and`, `or`, `xor` | `vector_and_spec`, `vector_or_spec`, `vector_xor_spec` | The same. |
| `not` | `vector_not_spec` | The same. |
| `shift_left`, `shift_right` | `vector_shl_spec`, `vector_shr_spec` | The same. |
| `rotate_left`, `rotate_right` | `vector_rotate_left_spec`, `vector_rotate_right_spec` | The same. |
| `count_ones`, `count_leading_zeros`, `count_trailing_zeros` | `vector_popcount_spec`, `vector_clz_spec`, `vector_ctz_spec` | The same. |
| `swap_bytes`, `reverse_bits` | `vector_bswap_spec`, `vector_bitreverse_spec` | The same. |
| `lanes_less`, `lanes_equal` | `vector_lt_spec`, `vector_eq_spec` | In each lane, the comparison, then the word of all ones or zero. |
| `select` | `vector_select_spec` | In each lane, the pattern of the mask against the place of its top bit. |
| `reduce_sum` | `vector_reduce_add_spec` | `wrapping_sum` folded from zero. |
| `reduce_and`, `reduce_or`, `reduce_xor` | `vector_reduce_and_spec`, `vector_reduce_or_spec`, `vector_reduce_xor_spec` | The operator folded from all ones for `and` and from zero for the others. |
| `reduce_minimum`, `reduce_maximum` | `vector_reduce_min_spec`, `vector_reduce_max_spec` | `fixed_integer_minimum` or `fixed_integer_maximum` folded from lane 0. |
| `load_lanes`, `load_lanes_aligned` | `vector_load_lanes_spec`, `vector_load_lanes_aligned_spec` | For each lane, the load of its cell, `j` cells past the address of cell `i`, then on a signed type `wrap`; then `ok` with the words. |
| `store_lanes`, `store_lanes_aligned` | `vector_store_lanes_spec`, `vector_store_lanes_aligned_spec` | The store of the word of each lane into its cell, lane 0 first, then the unit. |

What each row says, where the name does not:

- **The functions of `simd.lus`** that a statement names are written again
  over `nat`, line against line: `count`, `value_of`, `vector_bits`,
  `int_before`, `nat_same`, `mask_lane`, `top_set`, `pick`, `shuffled`,
  `indices_below`, `sum_lanes`, `bits_lanes`, `least_lanes`,
  `greatest_lanes` and `cell_bits`, and `content_at` of the prelude. A
  `Bool` is a `bool`. A `Content(T)` is an `option`, as `layout.v` reads
  it: `.Uninit` is `None`.
  An `Int` is a `Z`: `int_diff(a, b)` is `a - b`, and `int_lesser` and
  `int_greater` are `Z.min` and `Z.max`. `int_floor` of the prelude is
  written again over `Z`, and is the quotient of `Z` by a number above zero
  (`int_floor_div`). `pattern` is a `Z` in `widths.v`, so a statement that
  sets a lane equal to a pattern reads the lane in `Z`.
- **The value of a lane.** `value_of(sign, width, pattern(x))` is `int(x)`
  at both signs (`value_of_pattern`). So `min`, `max`, `shift_right`, `lt` and the
  reductions to the least and the greatest lane state, through `value_of`,
  what the scalar operation gives on the words.
- **Two vectors of the same lanes are one.** A pattern fixes the integer:
  the range of the type is as wide as the patterns (`pattern_inj`). The
  length of a vector is a boolean, so `vector_inj` needs no axiom.
- **The shifts.** A lane of `b` below the width is not below zero on a
  signed type: the pattern of a word below zero is at least half of
  `2 ^ bits`, which is above the width (`shift_lane`). So each lane owes
  what `shl` and `shr` of `widths.v` owe.
- **A mask.** A comparison gives the word of all ones, `-1` on a signed
  type and `2 ^ bits - 1` on an unsigned one, whose pattern is
  `mask_lane(width, .Yes)`. `select` takes the mask modulo `2 ^ bits` and
  compares it with `2 ^ (bits - 1)`, which is `top_set` (`top_set_high`).
- **A shuffle.** The key is a constant of the program, so the program is
  made of it: for each cell, the word of the lane its index names in the
  words of `a` and then `b`, which is a value, so the result is the call of
  `ok` with them. A cell of the key is an `option` of a `u32`. The model
  reads a value of a type as a well formed one, so the key has
  `count(out)` cells: the lemma takes it, and it is no premise of the
  extern. `inside` gives a full cell below twice the count at each index
  (`indices_below_lookup`).
- **Lanes in memory.** `Integer(sign, width)` in memory is `integer_ty`,
  the integer of `types.v` of `bytes(width)` bytes, whose value is its
  word, a `Z` of its range: so `cell_bits` of a full cell is that word
  modulo `pow2_bits`. `content_at(cells, k)` reads `contents_of cells`,
  the content of each cell as an `option`. `at` is the address of the
  array, `cells` its content, `part` the part of the access, and the
  program has the address of cell `i`, as `read_at` and `write_at` have
  that of their cell. Each
  lane of a load is `load_int` over the bytes of its cell
  (`read_integer`), which gives their pattern, and on a signed type `wrap`
  of it, the word of the range of that pattern. The access is taken at
  `part` by the read of each lane and given back unchanged, and at the end
  the lemma gives it back. A store is `store_word` of the word of each
  lane over its cell (`write_integer`), whatever the cell held: an integer
  has no token, so nothing is dropped. `written` is the content of a full
  cell of the word of each lane (`lane_cell`), well formed and filled. The
  aligned forms are the same programs, since the machine has no
  alignment; they do not use `multiple` and `aligned`. The model has no
  type of a vector, so `Aligned(Vector(sign, width, lanes), at)` is
  `vector_aligned`: `aligned` of `types.v` at the alignment of a vector,
  the lesser of its size and 16 bytes.
- **The bytes of a vector** are those of its lanes, lane 0 first
  (`vector_bytes`): `count(lanes) * bytes(width)` of them
  (`vector_bytes_length`), and the digits of `vector_bits(v, count(lanes))`
  (`vector_bytes_digits`). Cells whose `cell_bits` are the lanes of a
  vector, lane 0 first, have its bytes (`vector_bytes_cells`), so the
  digits of `vector_bits` (`vector_bytes_cells_digits`): the bytes of a
  word are those of any word of its pattern (`num_bytes_pattern`). So the
  cells a load reads from cell `i` on have the bytes of the vector it
  gives (`load_lanes_bytes`), and those a store writes the bytes of the
  vector it stores (`store_lanes_bytes`): lane `j` at cell `i + j` is the
  layout of section 5 of `lang.md`.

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
nothing, a memory with no cell, and no prophecy. After any number of steps of any of its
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

A cell that a value moved out of still holds its byte, so the machine does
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

On Debian or Ubuntu, `zarith` needs `libgmp-dev` first: `apt-get install
libgmp-dev`. In a container that has no `bwrap`, or that runs as root, run
`opam init` with `--disable-sandboxing` and set `OPAMROOTISOK=1`. There the
switch takes about 40 minutes on four cores, and the model about 8.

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
| `thread.v` | The thread that runs: `running`, the weakest precondition of a thread, and an instruction of a thread. |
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
  holds it. All of it, closed, is `Mask(thread, .Top)`.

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
| `Mask(thread, .At(bound))`, `Opened(name, kind)` | `mask f bound`, `opened n c bound` |
| `Mask(thread, .Top)` | `closed (Thread k)` |
| `Lt(depth(P), level)` | `below c (level n)` |
| `create` | `create` |
| `create`, where the content names its invariant | `create_named` |
| `open`, `close` | `open`, `close` |
| an invariant that is open is not behind a whole mask | `opened_not_whole` |
| `cancel`, `make_permanent` | `cancel`, `make_permanent` |
| a `Stake` cut and joined by part | `stake_split`, `stake_whole_exclusive` |
| the `Mask` going down and up | `mask_split`, `mask_lower`, `mask_S` |
| the `Mask` at `.Top` cut at a bound | `closed_mask` |
| the `Mask` at `.Top` of a thread is held once | `closed_exclusive` |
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
| `create`, kind `.Atomic`, where the content names its invariant | `create_shared_named` |
| `open`, `close`, kind `.Atomic` | `open_shared`, `close_shared` |
| `cancel`, kind `.Atomic` | `cancel_shared` |
| `make_permanent` | `make_permanent` |
| one atomic instruction while open | `vlwp_atomic` |
| tracked moves with no instruction | `vlwp_tracked`, `vlwp_tracked_post` |
| a proof of the machine is a proof here | `vlwp_base` |
| sequencing and steps that touch no memory | `vlwp_bind`, `vlwp_pure_step`, `vlwp_value`, `vlwp_wand` |
| `fork`, with a `Mask` at `.Top` for the new thread | `vlwp_fork` |
| what a thread released is at a view it has seen | `vlwp_rel_revert_view_at` |
| the invariant of the machine's memory, before any step | `vlwp_hist_inv` |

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
  `c` that depends on what a thread has seen is under a stamp, and `c`
  reaches no mask of one thread. `objective_sound` says that such a code
  is a content of an invariant of kind `.Atomic`.

The tokens of memory are codes in `tokens.v`: `TAccess T l c q` is
`Access(at, content, part)` with its type as a code of a type, `TAlloc`,
`TAtomic` the whole of an atomic cell as the machine has it, `TSeen` and
`TIn`. The tokens of `std/atomic.lus` are there too: `TCell`, `TShare`,
`TTurn` and `TWrote` (section "Atomics"), and `TCount` and `THandle`, a
count of handles. `TOwn L γ a` is an `Own` of `std/logical.lus` of any
algebra over the erased values. `TCell`, `TWrote`, `TCount`, `THandle` and
`TOwn` do not depend on what a thread has seen, and need no stamp, and
neither does `TAlloc`.
The stamps are `At V` and `Obj`.

A code of a type, `tcode A B`, is one for each former of `types.v`: a word,
a run of bytes (an integer, a `Byte`, a `Ref`, an `Option(Ref)` and any type
with a tag whose value is plain bytes), `Unaligned`, an array, a record
over the codes of its fields, a type of several constructors in each of
its three shapes, an erased value, and a field of no bits that holds a
token with a part or with none. A code is syntax, and cannot carry a fact
of what it means, so the reading decides what the shapes ask: that the
number of the constructors fits the `w` bytes of the tag, and `niche_ok`
of the niche shape. A code that fails one
is read as the type with no tag over the same values; no type of the
language is such a code. `B` is the type of its values, and
holds no logic: `tinterp` reads the code as the `type` it names, and `tval`
its values as values of that type (`tinterp_word` to `tinterp_whole`). A
field that holds a token holds a token of memory, a `Stake`, the fact of an
invariant or a fact of logic: what a content holds as `PAtom`, `PStake`,
`PInv` and `PPure` (`fsem_code`). So the access to a record of tokens and
erased values is a code, and so is the access to any type that `types.v`
reads. The tokens and the codes of types are defined
together, since an access names a type and a type may hold a token.

The order of the levels stays. No code of a type has codes as its values
(`erases_a_code` and `accesses_a_code` fail): `B` is smaller than the type
of codes, as the type `PExist` binds is. A field holds a code only as `PInv`
does, as the fact of an invariant, which reaches no mask. And a token reads
no mask: a type's meaning is the same under any mask, so the depth of a
content is what its `PMask` say, as before.

**Soundness.** `threads/soundness.v` states it in the form of `soundness`
above, for memory and invariants together:

```
Theorem soundness_invariants (A : Type) (e : expr) (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ) (Ha : atomicG Σ) (Hc : cellG Σ) (Hl : levGS Σ code),
    mem_atom = A →
    ∀ tid, heap -∗ closed (Thread 0) -∗ vlwp tid ⊤ e (λ v, ⌜φ v⌝)) →
  safe e φ.
```

The premise is a proof of the program in the logic of invariants, from the
`Heap` and the `Mask` at `.Top` of the first thread, for every signature that has
the ghost state of memory, of the atomic cells of the machine, of the cells
of `std/atomic.lus` (`cellG`) and of the invariants. `safe` is the `safe` of
`adequacy.v`: no thread is ever stuck, and the value of the first thread
satisfies `φ`. A proof with no invariant is a proof here, by `vlwp_base`,
so `soundness_memory` gives `soundness` back from this theorem: the one
statement covers both. `soundness_erased`, in `erasure.v`, gives the same of
the program with its prophecies taken out.

It stands on `vlwp_adequacy`, in `invariants/soundness.v`, which is the
same for any universe of codes, any well formed state `σ` of the memory
whose live cells have two numbers each (`numbers_inv`),
any view `𝓥` in it, and any set `ps` of names of prophecies already given:

```
(∀ `{!noprolG Σ, !levGS Σ code} tid,
   ⎡time_ctx⎤ -∗ closed (Thread 0) -∗ vlwp tid ⊤ e (λ v, ⌜φ v⌝)) →
adequate NotStuck (e at 𝓥) (mkPState σ ps) (λ v _, φ v)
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
  `Shared`, which a step hands. "The masks", in the section "Atomics", is
  the reading of the one token over the two. The section "The thread that
  runs" adds the thread to the first.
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
- A type whose access is a content has to be a code. `tokens.v` has a
  code for each former of `types.v`, and one for an `Own` of any algebra
  of `logical.lus`, so this asks nothing that the types of the language do
  not have.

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
the library assumes of threads, and a mutex read as the writes of its flag.
The `Mutex` of `std/mutex.lus`, with one state, is in the section
"Atomics".

| File | What is in it |
|---|---|
| `soundness.v` | Soundness of memory, invariants and threads together. |
| `mutex.v` | A mutex read as the writes of its flag, and three threads on one cell proved safe. |
| `local.v` | Invariants of kind `.Local(thread)`, and a program that keeps one open across instructions. |
| `spawn.v` | `spawn` and `join` as programs over a shared cell and one block from the allocator, and their lemmas. |
| `assumptions.v` | `Print Assumptions` on each lemma of the tables. |

| Rule or extern | Lemma | File |
|---|---|---|
| `fork`; the new thread has a `Mask` at `.Top` of its own | `vlwp_fork` | `invariants/weak.v` |
| `Mask(thread, .Top)` gives a `Mask` of any bound | `root_mask_mask` | `local.v` |
| a key is the key of one thread | `root_mask_once` | `local.v` |
| `create`, kind `.Local(thread)`, any content | `create_local` | `local.v` |
| `open`, `close`, kind `.Local(thread)`, with the `Mask` of that thread | `open_local`, `close_local` | `local.v` |
| `cancel`, kind `.Local(thread)` | `cancel_local` | `local.v` |
| a mutex is made, read as its writes | `mutex_create` | `mutex.v` |
| `lock`, with a compare-and-exchange at `.Acquire` | `lock_spec` | `mutex.v` |
| `unlock`, with a store at `.Release`, by any thread that holds the data | `unlock_spec` | `mutex.v` |
| `spawn` | `spawn_spec` | `spawn.v` |
| `join`, which frees the block of the thread | `join_spec` | `spawn.v` |
| a handle is joined once | `thread_once` | `spawn.v` |

`Print Assumptions` says "Closed under the global context" of each.

**Threads and keys.** The first thread has the key 0, and its `Mask` at
`.Top` is in the premise of `soundness_invariants`. A `fork` takes a fresh key out of a pool
that is kept beside the state, and the new thread starts with the whole
family of that key. Nothing ties a key to the thread but the holding: the
`Mask` at `.Top` of a key is held once.

**`.Local(thread)`.** The content is kept as it is, at the view of its
thread, so it need not be objective: the access to a cell goes in with no
stamp. `open` is no step, and nothing has to find the invariant closed, so
it stays open across any number of instructions. `local_client_safe`: a
thread keeps the access to its cell in such an invariant, opens it across a
load and a store twice, and a second thread holds the fact with no mask to
open it.

**A mutex read as its writes.** The flag is an atomic cell. On this machine
such a cell is every write it ever had, and a thread reads any write it has
not seen past. `mutex.v` reads the flag so, with no state: the invariant
says of each write of 0 that no write follows right after: here is the
data, published by this write. A compare-and-exchange that succeeds on a
write is the only one that ever does, since it puts its own write right
after it, so it takes what that write published. It reads at `.Acquire`,
so the thread has then seen the view of the write and the stamp comes off.
`unlock` stores at `.Release`: its write carries the view of the thread,
and so the data the thread holds. Any thread that holds the data may
unlock, and two such stores leave two writes of 0 that each hold a data:
the last write is not the state. Its `lock` and `unlock` take one fact
beside the invariant, `mutex_seen`: the thread has seen a write of the
flag. A cell of the library carries that in its `Seen`. `client_safe`: two
threads add one to a
cell by a load and a store that are not atomic, a third reads it, and no
thread is ever stuck. With no mutex the two stores race, and a race is
stuck.

**`spawn` and `join`.** The machine has no tuple, and a function gives one
word. So a state and a result of several words go through memory, as the
C ABI passes a large struct. The backend lowers `spawn` and `join` per
state and result, so `spawn ns nr` and `join ns nr` are programs for a
state of `ns` words and a result of `nr` words. A word of either is any
byte, `any`: an address in the state is its eight pieces (`store_state`,
`load_state`).

- The caller of `spawn` writes the state in cells it holds and gives their
  address, as C passes a struct by value. `spawn` asks the allocator for
  one block of `8 + ns + nr` cells, at an address that 8 divides: a flag,
  which is a `u64`, the state, and the place of the result (`lang.md`
  section 5). Where the allocator refuses, `spawn` gives
  the zero. Else it stores 0 in the flag, copies the state into the block,
  and forks a thread. That thread runs the function on the address of the
  state and the address of the place of the result, and then stores 1 in
  the flag at `.Release`. `spawn` gives the address of the block.
- The caller of `join` gives the address of a place for the result, as C's
  `sret`. `join` loads the flag at `.Acquire` until it reads 1, copies the
  result to that place, and frees the block.

The flag is a cell of `atomics/shared.v`, whose rule says that 0 is `Held`
by the new thread and 1 is `Final`.

- What goes in comes out as the family says. `spawn_spec` takes the access
  to the words `ws` of the state at `src`, at any part, and `P`, every
  token of the state. It takes a proof that the function, given `P`, a
  `Mask` at `.Top`, a `Host`, a `Blocking`, the whole access to the copy of
  the state and the whole access to the empty place of the result, gives
  the `Mask`, the `Host` and the `Blocking` back, the cells of the state
  with any content, and words `rs` in the place of the result with `Q rs`.
  It gives the access at `src` back as it was, and the zero with `P`, or
  the handle. `join_spec` takes the handle, a `Blocking` and the whole
  access to a place of `nr` words with any content, and gives the
  `Blocking` back and the words `rs` there with `Q rs`. `Q` is a code for
  each list of words, as the content of an invariant is: it is kept in the
  invariant of the thread, published by the last write of the thread.
- `.Error` is the zero. `spawn` only read the state, so it is where the
  caller wrote it, with its words: that is `same`, and `P` comes back. The
  machine always forks, so the allocator is the only one that refuses.
- `Host` has no reading in the model (`std/effects.v`, `open_heap` of
  `heap.v`), and neither has `Blocking`. `spawn` makes the `Host` and the
  `Blocking` of the new thread from nothing, as the signature of the
  library does. So `spawn_spec` holds for any reading of each that holds
  with no premise, `⊢ Host` and `⊢ Blocking`. `True` is one, and
  `par_client` uses it for both. `join_spec` holds for any reading of
  `Blocking`: the loop on the flag only carries it.
- The load that reads 1 has read the last write, since 1 is `Final`. So it
  takes what that write published, against the token of the handle.
- The block is freed. The new thread and the handle each hold half of the
  stake of the invariant and half of the `Seen` of the flag. The new thread
  leaves its halves, the cells of the state and the result in what its
  last write publishes. `join` takes them, copies the result, cancels the
  invariant with the whole stake, turns the flag back into a cell that is
  not atomic with the whole `Seen`, and frees the block.
- The handle is used once. `thread ns nr h Q` holds a token with one
  holder, and the whole right to free the block: `thread_once` refutes two
  handles of one thread.

`par_client_safe`: the state is the address of a cell, and the access to
the cell goes to the thread with it. The thread adds one to the cell and
writes what the cell holds as its result. Where `spawn` refuses, the first
thread runs the function itself on the state that came back. After `join`
it loads the cell and the result with loads that are not atomic. No thread
is stuck, and the result is 2.

### Where a lemma differs from the library

- **The content of the invariant of a thread names its invariant**: it
  keeps half of its own stake. `create` of the library gives the name after
  the content, so `spawn` is proved with `create_shared_named`.

## The thread that runs

The library names a thread by a `ThreadId` and ties the thread that runs
to a token. Every instruction of `std/atomic.lus`, `fence` and
`releases_in` take `mask: Mask(thread, bound)` and give it back, and
`Pending(P, thread)`, `Released(P, thread)`, `Acquires` and `Releases`
name that thread. `invariants/thread.v` and the folder `theories/std/`
state the model that way. The lemmas of the other sections name a thread
by a free `tid`, and are what these stand on.

| File | What is in it |
|---|---|
| `invariants/thread.v` | `running`, `thread_wp`, `instr`, and their rules. |
| `std/invariant.v` | `bound`, `Below`, `Mask`, and soundness with the thread named. |
| `std/moves.v` | `kind`, `Invariant`, `Stake`, `Permanent`, `Opened`, `shared_at`, `Lent`, and one lemma for each move of `std/invariant.lus`. |
| `std/atomic.v` | `Pending`, `Released`, `Acquires`, `Releases`, the fences and the instructions on a cell, each with the `Mask`. |
| `std/ghost.v` | `Algebra`, `Own`, and the moves of `std/logical.lus`. |
| `std/trade.v` | The code of a `Trade`, `make` and `use`, and its depth. |
| `std/bytes.v` | A byte and its number, the length of the bytes of a value, the address of the bytes of a cell, and `Unaligned`. |
| `std/assumptions.v` | `Print Assumptions` on each lemma of this section. |

**The reading.** A `ThreadId` is a `thread`: the name of the view of the
thread in ghost state, and the key of its family of invariants. The logic
of the machine keeps what a thread has seen under that name, and a step
of the thread needs the whole of it. Here it is cut in two halves.

- `thread_wp th E e Φ`, the weakest precondition of a thread, holds one
  half. It is `vlwp` with that half in the place of the whole.
- `running th` is the other half, with the fact that the view of the
  thread is below what the holder has seen. It is not objective.
- `instr th E e Φ` is one instruction of the thread: the weakest
  precondition of the machine, with one half.
- `Mask th BTop` is `running th` and every level of the family of the
  thread, closed: what `Mask(thread, .Top)` says. `Mask th (BAt b)` is
  `running th` and the mask of that family at `b`.

So holding the `Mask` of a thread is running as that thread:

- A rule of the machine for the thread `th` is an instruction of `th`
  only for the holder of `running th`, which comes back after it
  (`instr_run`, `instr_mask`). The `running` of another thread is of no
  use: its half is of another name.
- `releases_in` is a tracked move, as the library has it, and no rule
  of a step: the `Mask` says that its holder has seen what its thread
  released.
- A new thread gets a name and a `Mask` at `.Top` of its own
  (`thread_wp_fork`).

| The library | The lemma | File |
|---|---|---|
| `Bound`, `Below(level, bound)`, `Mask(thread, bound)` | `bound`, `Below l bd`, `Mask th bd` | `std/invariant.v` |
| `Kind`, `Runs(kind, thread)`, `Owed(kind, Q)` | `kind`, `Runs kd th`, `Owed kd Q` | `std/moves.v` |
| `Invariant(name, P, kind, level)`, `Stake(name, part)`, `Permanent(name)` | `Invariant n c kd l`, `Stake n q`, `Permanent n` | `std/moves.v` |
| `Opened(name, kind, thread, bound)` | `Opened n kd th bd` | `std/moves.v` |
| `split_stake`, `join_stake` | `split_stake`, `join_stake` | `std/moves.v` |
| `create`, `open`, `open_permanent`, `close`, `cancel`, `make_permanent` | the same names, each with the update `lend` | `std/moves.v` |
| an invariant that any thread opens is closed before the step ends | `opened_not_lent` | `std/moves.v` |
| the rule of the checker for an `Opened` of such an invariant: moves in a row, and one atomic instruction at most between them, in one step | `lend_bind`, `lend_instr`, `lend_tracked` | `std/moves.v` |
| one token is not enough for the two families | `one_mask_twice` | `std/moves.v` |
| an invariant that is open is not beside the `Mask` at `.Top` | `opened_not_top` | `std/invariant.v` |
| a rule of the machine, for the holder of the `Mask` | `instr_mask`, `thread_wp_mask` | `std/invariant.v` |
| `releases_in` | `released_view`, `running_released_view` | `std/invariant.v`, `invariants/thread.v` |
| `fork`, with a `Mask` at `.Top` for the new thread | `thread_wp_fork` | `std/invariant.v` |
| `Pending`, `Released`, `Acquires`, `Releases`, and their moves | `pending_tuple_thread`, `released_tuple_thread`, `acquires_join_thread`, `releases_join_thread`, `acquires_none_thread`, `released_none_thread`, `released_objective_thread`, `releases_in_thread` | `std/atomic.v` |
| `fence`, at each order | `fence_relaxed_thread`, `fence_acquire_thread`, `fence_release_thread`, `fence_acquire_release_thread`, `fence_sequential_thread` | `std/atomic.v` |
| `load`, `store` | `load_thread`, `store_thread` | `std/atomic.v` |
| `compare_exchange` | `compare_exchange_thread` | `std/atomic.v` |
| `rmw` | `rmw_thread` | `std/atomic.v` |
| `open`, an instruction and `close`, in one step | `load_open_thread` | `std/atomic.v` |
| one atomic instruction while open, tracked moves, sequencing | `thread_wp_atomic`, `thread_wp_atomic_closed`, `thread_wp_tracked`, `thread_wp_tracked_closed`, `thread_wp_tracked_post`, `thread_wp_instr`, `thread_wp_bind`, `thread_wp_pure_step`, `thread_wp_value`, `thread_wp_wand` | `invariants/thread.v` |
| the two weakest preconditions | `thread_wp_run`, `thread_wp_vlwp` | `invariants/thread.v` |

`Print Assumptions` says "Closed under the global context" of each.

**Soundness.** `soundness_threads`, in `std/invariant.v`, is
`soundness_invariants` with the thread named: the premise is a proof of
the program for every name `first` of the first thread, whose key is 0,
from the `Heap` and `Mask first BTop`.

**The mask at the top.** `Mask th BTop` is what a thread holds with every
invariant of its family closed, as the mask ⊤ is in Iris; no move makes
one or ends one. `open` from `.Top` cuts the mask of the thread at the
next level above the invariant (`mask_at_below`), opens it there, and its
`Opened` keeps the way back to the whole family. So `close` gives back
`Mask th BTop`, and nothing gives it back while the invariant is open:
an invariant of the thread that is open is not beside the `Mask` at
`.Top` (`opened_not_top`). That is what a root mask with a recorded bound
was for, and the `Opened` records it already.

**The update of a move on an invariant.** An invariant of the kind
`.Atomic` or `.Sequential` is in the family `Shared`, whose mask is beside
the state of the machine between two steps, whole: a step lends it whole
or at a bound and takes it back as it lent it
(`thread_wp_atomic_closed`, `thread_wp_atomic`, `thread_wp_tracked`). A
tracked move is an update, and the update of a move on an invariant is
`lend kd bd bd' P`: it holds the lent mask at the bound `bd` and gives it
back at `bd'`; at `BTop` the lent mask is the whole family, `closed
Shared` (`shared_at`). That is how the update `|={E1,E2}=>` of Iris holds the
invariants of Iris, at the mask `E1`, and gives them back at `E2`. The
bounds are those of the `Mask` the move takes and gives. `open` lowers the
lent mask with the `Mask` to the level of the invariant. `close` raises
both back to the bound its `Opened` records, which is the bound of the
`Mask` that `open` took. `create` and `cancel` give it back where it was.
So the five moves take the tokens and the premises of the library and no
other, and the rows are "same". At the kind `.Local` the update is one of
ghost state.

The rule of `thread_wp_atomic` is the rule of the checker for an `Opened`
of such an invariant (LUS4024): one atomic instruction at most, between
the update that lends the mask and the one that takes it back. Holding the
lent mask in the `Mask` instead is false: between two steps the mask of
`Shared` is beside the state of the machine, and a `Mask` that `open`
lowers and that the end of the step accepts at any bound gives a content
twice (`one_mask_twice`). `opened_not_lent` says that the lent mask at the
bound of an `Opened` is not held beside it, so the step cannot end while
the invariant is open. `lend_instr` is the rule of the checker in the
words of the moves: moves that lend the mask from the bound `bd`, one
atomic instruction, and moves that give it back at `bd`, are one step of
the thread. `lend_tracked` is the same with no instruction, and
`lend_bind` puts moves in a row. `load_open_thread` is the reading on one
instruction.

**Where it differs from the library.**

- `fill` of `create` is an entailment with an update:
  `Stake n 1 ∗ Kept ⊢ |==> interp mask (c n) ∗ L n`.
- A program proved for a free `tid` is a program of the thread of a
  `Mask` (`thread_wp_mask`). The programs of the other sections are not
  stated again.

## Atomics

The folder `theories/atomics/` proves what `std/atomic.lus` assumes: the
atomic instructions at each order, the fences, and the tokens they move. It
states `std/invariant.lus` and `std/threads.lus` over the same tokens, and
ends with a mutex and an `Arc`: the algorithms of `std/mutex.lus` and
`std/arc.lus`, which have no extern, written in the language of the machine
and proved.

| File | What is in it |
|---|---|
| `cell.v` | An atomic cell of eight cells of the machine, and the rules of an access to the eight as one step. A cell with one state: `Cell`, `Seen`, `Turn`, `Wrote`, and the load, the store, the compare-and-exchange and the update in place at every order. A count of handles. |
| `views.v` | `In`, `At`, `Pending` and `Released`, their moves, and the fences. |
| `view_data.v` | `View`, `none`, `join`, `ViewLe` and `Write` of the library, transcribed, and read as views of ORC11 through an encoding into stamps: the moves of `views.v` and of `cell.v` over that reading. |
| `masks.v` | `Mask(thread, bound)` read over the two families of masks. |
| `shared.v` | A cell in an invariant, with what its state guards: what an order moves. |
| `mutex.v` | The `Mutex`, with its `cancel`, and a program proved safe. |
| `arc.v` | `Arc`, and a program proved safe. |
| `counter.v` | A counter at `.Relaxed`, and a program proved safe. |
| `window.v` | An invariant of each kind under one `Mask`, on a program proved safe. |
| `prophecy.v` | `Prophecy`, `prophecy.new`, an atomic instruction that resolves one, and a program proved safe. |
| `sequential.v` | A cell whose every access is at `.Sequential`, and Dekker's mutual exclusion proved safe. |
| `assumptions.v` | `Print Assumptions` on each lemma of the tables below. |

`Print Assumptions` says "Closed under the global context" of each lemma
named in this section.

### The atomic cell of the machine

What the machine does, which the statements below have to be true of:

- **A compare-and-exchange gives the value it read**, and wrote where that
  value is the one expected.
- **An update in place** reads a write, puts its own right after it, and
  gives the value it read. It never fails.

- **An atomic cell is eight cells of the machine**, one byte each, which
  every access to it takes at once, as one step. A write of the cell is
  eight writes, one in each, and byte `j` of its `u64` is in cell `j`. A
  load reads in each cell the write that is the same number of stamps
  from its last write, so it reads the eight bytes of one write. The
  rules below are those of each cell, and so of the eight together.
- **A cell is every write it ever had.** A write has a stamp, a value and
  a view: what its thread had seen when it wrote, as far as the order
  says.
- **A load** gives the value of any write that the thread has not seen
  past. It need not be the last one.
- **A store** puts its write at any free stamp after the writes the thread
  has seen. It need not be right after the last one.
- **A compare-and-exchange** that succeeds puts its write at the stamp
  right after the write it read. So no second one succeeds on that write.
- **The view of a write.** With `.Release` it is the view of the thread.
  With no `.Release` it is what the thread released, at its last
  `fence(.Release)`. The write of a compare-and-exchange also carries the
  view of the write it read, at every order.
- **A read** with `.Acquire` leaves the thread having seen the view of the
  write it read. With no `.Acquire` the thread sees that view at its next
  `fence(.Acquire)`.
- **A store that is not atomic and a free** are stuck unless the thread
  has seen every access to the cell, and a load that is not atomic unless
  it has seen every write.

- **An instruction over a sequential cell** is an access at `SeqCst`. It
  reads and moves the one view that `fence(.Sequential)` keeps for all
  threads. A load reads no write older than the last write at `SeqCst` of
  the cell. A store or an update puts its write after it. An access at
  `.Sequential` to a `Cell` is one at `AcqRel` (section "The machine").

### Views

A view is a set of writes. `V` below is the decoding of the value `v` of
the library (section "Data of the library that the model reads"). Four
readings, and two facts of a thread:

| The library | The logic |
|---|---|
| `In(v)` | `⌜canonical v⌝ ∗ ⊒V`: the thread has seen `V`. A fact of the thread that holds it. |
| `ViewLe(a, b)` | the order of the stamps. Taken, it gives `A ⊑ B`; given, `B` is the encoding of a view of the model. A fact. |
| `At(P, v)` | `@{V} P`: `P` as a thread that has seen `V` holds it. |
| `Pending(P, thread)` | `▽{tid} P`: `P`, once the thread acquires. A tuple of the library, read so by `pending_eq`. |
| `Released(P, thread)` | `△{tid} P`: `P`, at what the thread released. A tuple of the library, read so by `released_eq`. |
| `Acquires(v, thread)` | `⌜canonical v⌝ ∗ ▽{tid} ⊒V`: the thread will have seen `V` once it acquires. A fact. |
| `Releases(v, thread)` | `⌜canonical v⌝ ∗ △{tid} ⊒V`: the thread has released `V`. A fact. |
| `Objective(P)` | `Objective P`, and `objective c` on a code: `P` does not depend on what a thread has seen. |

`At(P, v)` is objective whatever `P` is. A fact of an invariant, a
`Stake`, a `Permanent`, a token of ghost state, an `Alloc`, a `Cell` and a
`Wrote` are objective. An `Access`, a `Frozen`, an `In`, a `Sees`, a `Seen`, a
`Turn` and a `Mask` of one thread are not. `token_objective` and `objective`, in
`invariants/tokens.v`, are that check on a code.

| Extern | Lemma | File |
|---|---|---|
| `in_none`, `in_mono`, `in_join` | `in_none`, `in_mono`, `in_join` | `views.v` |
| `sees_introduction`, `sees_elimination`, `sees_forget` | `sees_intro`, `sees_elim`, `sees_forget` | `views.v` |
| `at_introduction`, `at_elimination`, `at_mono` | `at_intro`, `at_elim`, `at_mono` | `views.v` |
| `at_pair`, `at_unpair` | `at_sep`, the two directions | `views.v` |
| `at_plain`, `at_objective` | `at_objective`, the two directions | `views.v` |
| `at_step` | `at_step_fn`, over `at_step_capture` and `at_step` | `views.v` |
| `acquires_join`, `releases_join` | `acquires_join`, `releases_join`: the views of a thread form a lattice | `views.v` |
| `released_objective`, `released_none` | `released_objective`, `released_none` | `views.v` |
| `acquires_none` | `acquires_none` | `views.v` |
| `releases_in` | `released_view`, which takes the `Mask`; `vlwp_rel_revert_view_at`, tied to a step | `std/invariant.v`, `invariants/weak.v` |
| `fence(.Acquire)` | `fence_acquire` | `views.v` |
| `fence(.Release)` | `fence_release` | `views.v` |
| `fence(.Sequential)` | `fence_sequential` | `views.v` |

`at_step` runs a tracked function under a stamp. A function value is a
closure. A lambda captures erased variables only, and no fact that is not
objective (`lang.md` 2.5), so what it captures is a `C` that is objective
and persistent, and its body is an update from `C` and what it takes.
`tracked_fn P Q` is `∃ C, ⌜Objective C ∧ Persistent C ∧ (C ∗ P ⊢ |==> Q)⌝
∗ C`. It is persistent and objective (`tracked_fn_objective`), as a
function type is (`lang.md` 3.8), and `tracked_fn_capture` makes it from
what a lambda captures. `at_step_capture` runs the body under the stamp:
`C` is objective, so it holds at the view of the stamp as at the view of
the caller. `at_step_fn` is the extern, with `step` that closure: `C` may
hold an `Invariant`, a `Wrote` or a `Permanent` of the caller, and not
its `In`. A lambda that captures nothing is `tracked_fn_intro`, and its
body is the entailment `P ⊢ |==> Q` of `at_step`.

The other externs that take a tracked function, `create` of
`invariant.lus` and `make` of `trade.lus`, take it as an entailment from
the kept part and what it is given. A closure fits there: its `C` is
persistent, so the caller keeps a copy and the copy goes in with the kept
part, as a field of the kept code for `make`.

### A cell with one state

`lang.md` 4.10 gives an atomic cell one state, the value of its last
write, under a rule. On this machine that is true of a cell whose writes
follow a rule, and false otherwise, which is why the library asks the
rule. `cell.v` gives the rule and the tokens.

- `Cell(at, id, rule, value, w)` is `acell l γ rule z t V`: the cell at
  `at` is atomic, its last write is `w`, of stamp `t` and view `V`, and
  that write wrote `value`. It is objective. It keeps the mark of the
  block of the cell and its mark of a full cell, so the access comes back.
- `Seen(at, id, part)` is `aseen l γ q`: the thread has seen the cell, and
  every access made through this part. It is cut and joined by part. It is
  not objective.
- `Turn(at, id, w)` is `turn l γ t`: `w` is the last write, the thread has
  seen it, and nobody else writes next. It is held once.
- `Wrote(id, w, value)` is `wrote l γ t z V`: a fact, objective.

The rule gives each value a phase:

- **`.Open`.** Any thread writes next, by a compare-and-exchange that
  expects this value.
- **`.Held`.** The holder of the `Turn` writes next, by a store. A write
  that leaves a `.Held` value gives the `Turn` to its thread.
- **`.Final`.** Nobody writes next.

Under the rule the last write is the state:

- A compare-and-exchange that succeeds read the last write. It expects an
  `.Open` value, and a write of an `.Open` value that is not the last has
  a write right after it. So the value of the cell was the one expected,
  and the new write is the last (`cell_cas`).
- A store by the holder of the `Turn` comes after the last write, which
  the holder has seen (`cell_store`).
- A load reads any write. It gives `Wrote(id, r, got)`, and not the state.
  Where `got` is `.Final`, `r` is the last write (`cell_wrote`).

So the reading is sound for these uses, each an instance of the one rule:

| Use | The rule | Proved on |
|---|---|---|
| every write is a compare-and-exchange that succeeds, or an `rmw` | every value `.Open` | `Arc`, the counter |
| one writer at a time, which stores | every value `.Held`, or `.Final` at the end | `spawn` and `join` |
| a compare-and-exchange takes the turn, and a store gives it back | 0 is `.Open`, the rest `.Held` | the `Mutex` |

It is not sound for:

- **A store by a thread that has no `Turn`.** Take a cell that holds 1, an
  `.Open` value, written at stamp `t`. A thread stores 2, at the stamp
  `t + 2`. The last write is 2. A second thread, which has not seen that
  store, compares and exchanges 1 for 3: it reads the write at `t`, finds
  `t + 1` free, and succeeds. It succeeded on a value that was not the
  state, and its write is not the last. `threads/mutex.v` proves a mutex
  whose `unlock` is such a store: its content speaks of each write of 0
  that no write follows, and not of one state.

A cell whose every access is at `.Sequential` needs no rule: its last
write is its state. That is the cell of the section "Sequential
consistency" below. An access at `.Sequential` to a `Cell` is the
machine's access at `AcqRel`, as one at `.AcquireRelease` is: `lang.md`
4.10 gives it nothing more, and the machine's `SeqCst` asks the target for
barriers that a `Cell` does not need.

**The `Seen`.** Every instruction takes a part of the `Seen` and gives it
back. This is how "the thread has seen the cell" is carried: by a token
the program already holds beside its `Stake`, found as an access is, and
not by a fact it passes. It has a part because of how a cell ends. The one
that turns the cell back into a cell that is not atomic, to read it with
no order or to free it, has to have seen every access to it, or the free
races. The whole `Seen` says so (`cell_whole_seen`), and `unshare` asks it.
A part that crosses to another thread crosses as any token that is not
objective does: through `spawn`, or published by a write with `.Release`.

### `atomic.lus`

The statements are those of `std/atomic.lus`, and its rows are in the
table of "The library against the model": the lemmas of `std/atomic.v`,
which name the thread and take the `Mask`. Each stands on a lemma of
`cell.v`, stated for a free `tid`.

Each instruction, at each order, with the instruction of the machine and
its lemma. The lemmas of `cell.v` are stated once for every order: `o` is
the order of the machine, and the lemma says what it gives by cases on
`AcqRel ⊑ o`, which is true of `AcqRel` and of `SeqCst`.

| Extern | Order | Instruction of the machine | Lemma, in `cell.v` |
|---|---|---|---|
| `share` | | none | `cell_make` |
| `unshare` | | none | `cell_unmake` |
| `split_seen`, `join_seen` | | none | `aseen_cut`, `aseen_join` |
| `whole_seen` | | none | `cell_whole_seen` |
| `wrote_last` | | none | `cell_wrote` |
| `turn_last` | | none | `cell_turn_last` |
| `load` | `.Relaxed` | `Read Relaxed` | `cell_load` |
| `load` | `.Acquire` | `Read AcqRel` | `cell_load` |
| `load` | `.Sequential` | `Read AcqRel` | `cell_load` |
| `store` | `.Relaxed` | `Write Relaxed` | `cell_store` |
| `store` | `.Release` | `Write AcqRel` | `cell_store` |
| `store` | `.Sequential` | `Write AcqRel` | `cell_store` |
| `compare_exchange` | `success` `.Relaxed` | `CAS _ Relaxed Relaxed` | `cell_cas` |
| `compare_exchange` | `success` `.Acquire` | `CAS _ AcqRel Relaxed` | `cell_cas` |
| `compare_exchange` | `success` `.Release` | `CAS _ Relaxed AcqRel` | `cell_cas` |
| `compare_exchange` | `success` `.AcquireRelease` | `CAS _ AcqRel AcqRel` | `cell_cas` |
| `compare_exchange` | `success` `.Sequential` | `CAS _ AcqRel AcqRel` | `cell_cas` |
| `compare_exchange` | `failure` `.Relaxed`, `.Acquire`, `.Sequential` | the first order of `CAS`: `Relaxed`, `AcqRel`, `AcqRel` | `cell_cas` |
| `read_modify_write` at `.Sum` | `.Relaxed` | `Rmw PlusOp _ _ Relaxed Relaxed` | `cell_rmw` |
| `read_modify_write` at `.Sum` | `.Acquire` | `Rmw PlusOp _ _ AcqRel Relaxed` | `cell_rmw` |
| `read_modify_write` at `.Sum` | `.Release` | `Rmw PlusOp _ _ Relaxed AcqRel` | `cell_rmw` |
| `read_modify_write` at `.Sum` | `.AcquireRelease` | `Rmw PlusOp _ _ AcqRel AcqRel` | `cell_rmw` |
| `read_modify_write` at `.Sum` | `.Sequential` | `Rmw PlusOp _ _ AcqRel AcqRel` | `cell_rmw` |
| `read_modify_write` at `.Difference` | every order | `Rmw MinusOp`, at the same orders | `cell_rmw` |

`unshare` is an update under a mask, as `thaw` is: it opens the invariant
of the machine's memory, which `vlwp_hist_inv` hands before any step.

What a lemma says less than its signature, or otherwise:

- **`compare_exchange` gives the value it found**, as `lang.md` 4.10 has
  it. `cell_cas` states the outcome by cases on whether that value is the
  one expected, which is how the program finds out.
- **`rmw` asks that the rule has no `.Held` value**, beside the
  `.Open` value of the cell, as the extern does: `never_held` is
  `∀ x, rule x ≠ Held` of `cell_rmw`. It reads some write that the thread has not
  seen past, and it puts its own right after it. Take the rule of the
  mutex: a compare-and-exchange writes 1, which is `.Held`, and the holder
  stores 0, at a stamp that need not be right after. A thread that has not
  seen that store adds to the 1, right after it: its write is not the
  last, and it gave a value that was not the state. With no `.Held` value
  every write that is not the last has a write right after it, so the
  instruction read the last write. A compare-and-exchange is not caught
  by this: it names the value it expects, and that value is `.Open`.
- **`rmw` leaves no `Turn`.** No value of its rule is `.Held`, so
  `TurnOf` of the extern is `Unit` at every value.
- **`store` gives no `ViewLe(view(w), view(next))`**, as the extern
  gives none. A store does not read, so its write does not carry the view
  of the write before it. What the old value guarded stays at its old
  stamp.

### `invariant.lus` and `threads.lus`

The statements are those of `std/invariant.lus` and `std/threads.lus`,
and their rows are in the table of "The library against the model":
`std/moves.v`, `std/invariant.v` and `threads/spawn.v`. The lemmas below
are what `std/moves.v` stands on, over the two families of masks.

| The library | Lemma | File |
|---|---|---|
| `create`, kind `.Atomic` | `create_atomic`; with a content that names its invariant, `create_shared_named` | `masks.v`, `invariants/weak.v` |
| `create`, kind `.Local(thread)` | `create_local_masks`; with a content that names its invariant, `create_named` | `masks.v`, `invariants/world.v` |
| `open`, `close`, kind `.Atomic` | `open_atomic`, `close_atomic` | `masks.v` |
| `open`, `close`, kind `.Local(thread)` | `open_local_masks`, `close_local_masks` | `masks.v` |
| `cancel` | `cancel_atomic`, `cancel_local_masks` | `masks.v` |
| `make_permanent` | `make_permanent` | `invariants/world.v` |
| a `Stake` cut and joined by part | `stake_split` | `invariants/world.v` |
| a `Mask` at `.Top` cut at a bound, and given back | `root_mask_mask`, `mask_at_below` | `threads/local.v`, `std/moves.v` |
| the `Mask` of `.Atomic` invariants, lent by a step | `masks_atomic`, `masks_tracked` | `masks.v` |
| an `.Atomic` invariant is closed before the step ends | `opened_atomic_not_whole` | `masks.v` |
| `spawn` | `spawn_spec` | `threads/spawn.v` |
| `join` | `join_spec` | `threads/spawn.v` |
| a `Thread` is joined once | `thread_once` | `threads/spawn.v` |

**The masks.** In the library a thread holds one token,
`Mask(thread, bound)`, at `.Top` while every invariant of the thread is
closed. In the model the masks
are of two families. The thread holds the mask of its own family. A step
of the thread lends the mask of the family `Shared`, at any bound, and
takes it back whole at that bound when the step ends.

The reading: `Mask(thread, bound)` is `masks k bound bs`, the mask of the
thread at `bound` and, while a step lends it, the mask of `Shared` at some
`bs` not below `bound`. Between two steps it is the mask of the thread
alone. The rules of the library are then lemmas:

- `open` of an `.Atomic` invariant lowers both masks to its level
  (`open_atomic`), and `close` puts both back (`close_atomic`). Its
  `Opened` is not held beside the mask of `Shared` at the bound the step
  lent (`opened_atomic_not_whole`). The step has to give that mask back.
  So the invariant is closed before the step ends: it is open across
  tracked moves and one atomic instruction (`masks_atomic`), or across
  tracked moves alone (`masks_tracked`), and across no more.
- `open` of a `.Local` invariant lowers the mask of the thread alone
  (`open_local_masks`). Nothing of it is owed to a step, so it stays open
  across any number of instructions, and `masks_atomic` lets the mask of
  the thread end a step at another bound than it began.

A tracked move on an `.Atomic` invariant has no instruction of its own, but
it stands at a step of its thread: before an expression that still has a
step to take, or with one atomic instruction.

`window_client_safe`, in `window.v`, is the reading on a program. A thread
makes an invariant of each kind with the mask it cut from its mask at
the top. It opens its `.Local` invariant, and while that one is open it
loads a shared counter at `.Relaxed`, with `open`, `load` and `close` on
the `.Atomic` invariant of the counter in one step, and then stores in its
own cell, with a store that is not atomic. The proof calls `cell_load` and
the lemmas of `masks.v`, and nothing of `shared.v`.

**`spawn` and `join`.** The section "Threads" says what the two lemmas
state.

### What an order moves

`shared.v` puts the cell in an invariant of kind `.Atomic`, with what its
state guards. The content is

```
Shared = function (at: Ref(u64), id: Name, rule: function (value: u64) -> Phase,
                   R: function (value: u64) -> tracked Type) -> tracked Type {
    (value: 0 u64, w: Write, cell: Cell(at, id, rule, value, w), held: At(R(value), view(w)))
};
```

which is `shared_inside l γ rule R`. Each lemma is one instruction with
the `open` before it, the moves of views after it, and the `close`. A
write moves the content from `R(old)` to `R(new)` by a tracked step

```
step: tracked function (held: R(old), give: Give, stake: Stake(name, part), seen: Seen(at, id, part))
    -> (held: R(new), get: Get)
```

which captures nothing and is run at the view of the new write, by
`at_step`. The step of a store has no `held` to take. What an order moves
is read off where `Give` and `Get` stand at that view:

| | The write has `.Release` | It has not |
|---|---|---|
| `Give` is taken | as the thread holds it | released: `Released(Give, thread)` |
| the part of the `Seen` | goes through the step | comes back to the thread |

| | The read has `.Acquire` | It has not |
|---|---|---|
| `Get` is given | to the thread | pending: `Pending(Get, thread)` |

The stake that opened the invariant goes through the step at every order.
A `Give` or a `Get` that is objective needs no order: `released_objective`
releases it with no fence, and `pending_objective` takes it with no fence.
So `.Relaxed` moves what is objective, and nothing else.

The step takes `R(old)` at the view of the new write, though the thread
may not have seen the old write. It can, because the write of a
compare-and-exchange carries the view of the write it read, at every
order. This is the one thing a compare-and-exchange moves that a load and
a store do not.

| The library | Lemma, in `shared.v` |
|---|---|
| `share`, `create` | `shared_create` |
| `cancel`, `whole_seen`, `at_elim`, `unshare` | `shared_cancel` |
| `open`, `load`, `close` | `shared_load` |
| `open`, `store`, the step, `close` | `shared_store` |
| `open`, `compare_exchange`, the step, `close` | `shared_cas` |
| `open`, `rmw`, the step, `close` | `shared_rmw`; `fetch_add_spec`, `fetch_sub_spec`, at `.Add` and at `.Sub` |

- `shared_load` gives the value of a write. Where it is `.Final` the write
  is the last, and the load runs a step on `R(value)`, which it does not
  change. The `Give` of that step is objective: no write publishes it.
- `shared_rmw` is the update in place on a cell whose every value is
  `.Open`: the instruction with the invariant open across it. Its step
  takes `R(old)` and gives `R(new)`, as that of a compare-and-exchange
  that succeeds.
- `shared_store` asks the `Turn`. It does not give the step what the old
  value guarded: a store does not carry the view of the write before it.
  The logic drops it. A program takes it out with the `In` it got with
  its `Turn`.

### `mutex.lus`

`std/mutex.lus` has no extern: `make`, `lock`, `unlock` and `cancel` are
proved in Luminus over `atomic.lus` and `invariant.lus`, so the model owes
no lemma for it. `mutex.v` writes the same algorithm in the language of the
machine and proves it with the lemmas of `shared.v`: a check that they
compose into a program with no undefined behaviour. The flag holds 0 where
the mutex is free, and its rule makes 0 `.Open` and the rest `.Held`. The
invariant holds the `Cell` of the flag, and what the state guards at the
view of its last write: the data at 0, and one ticket at any other value.
`lock` is a loop on one compare-and-exchange from 0 to 1, which takes the
`Turn`. `unlock` is one store of 0 by the holder of the `Turn`, at
`.Release`.

The tickets are the `Law` `issued(total)` of the library: `tickets total`,
an algebra over the erased values whose value is a count, `tick n`, joined
by `add` and valid at or below `total`. A tree that is no count is never
valid, and the laws hold of it too. `make` gives every ticket, `lock`
takes one and leaves it in the content, and `unlock` takes it back.

| Function | Lemma, in `mutex.v` | What it uses of `shared.v` |
|---|---|---|
| `make` | `mutex_make` | `shared_create` |
| `lock` | `mutex_lock` | `shared_cas`, at `CAS _ AcqRel Relaxed` |
| `unlock` | `mutex_unlock` | `shared_store_held`, at `Write AcqRel` |
| `cancel` | `mutex_cancel` | `shared_cancel` |

The two programs, `lock` and `unlock`, are a loop on one
compare-and-exchange, whose result is compared with 0, and one store. What
is proved:

- `lock` takes a ticket and gives what the mutex protects and the guard.
  `unlock` takes both and gives the ticket back: `shared_store_held` gives
  the thread what the old state guarded, under the view of the old write,
  and a ticket is objective. The guard is the `Turn`: only the thread that
  locked stores 0.
- `cancel` takes every ticket. A taken state would hold one more, which
  is not valid (`tickets_too_many`): so the flag comes back as a cell that
  is not atomic, holding 0, with the data.
- `mutex_client_safe`: two threads add to a cell under the mutex, by a
  load and a store that are not atomic, with a ticket each. The first
  joins the second, which gives its ticket back, cancels with no test of
  the flag, reads the cell with no order, and frees the block of the flag
  and the cell. No thread is ever stuck.

### `arc.lus`

`std/arc.lus` has no extern either: it is proved in Luminus, and the model
owes no lemma for it. `arc.v` writes the same algorithm in the language of
the machine, over `shared.v`, as `mutex.v` does for the mutex. A block holds
two cells: the count of the handles, and the value. Every value of the count
is `.Open`, and the invariant holds what the count guards: above zero the
units of the handles, counted in ghost state with the sum of their parts,
and the parts the handles that were dropped left; at zero nothing. `clone`
adds one at `.Relaxed`, by a compare-and-exchange in a loop that gives up
where one more would not fit a `u64`. `drop` subtracts at `.Release`, and the
handle that found 1 takes every part after `fence(.Acquire)`, ends the
invariant and frees the block.

| Function | Lemma, in `arc.v` | What it uses of `shared.v` |
|---|---|---|
| `new` | `arc_new_spec` | `shared_create`, with a content that names its invariant |
| `clone` | `arc_clone_spec` | `shared_cas`, at `CAS _ Relaxed Relaxed`, in a loop |
| `get` | `arc_get_spec` | |
| `drop` | `arc_drop_spec` | `fetch_sub_spec`, at `Rmw MinusOp _ _ Relaxed AcqRel`; `fence_acquire`; `shared_cancel` |
| `one_more`, `one_less` | `arc_step_clone`, `arc_step_drop` | |

What is proved:

- `clone` moves ghost state only, at `.Relaxed`: `count_clone` adds a unit
  to the count of handles. The handle is cut in two outside the invariant.
- `drop` publishes the parts of its handle by its write, at `.Release`.
  The handle that finds the count at 1 is the last (`count_drop`), and its
  step takes every part. They are pending. After `fence(.Acquire)` the
  thread holds the whole stake and the whole `Seen`, cancels the
  invariant, and frees the block.
- Without the fence the proof stops at `unshare` and at `deallocate`: the parts
  of the `Seen` and of the access that the other handles left are
  pending, and the whole `Seen` is what says the thread has seen every
  access to the count. It does not stop at `cancel`: a `Stake` is
  objective, so the parts of the stake are the thread's with no fence
  (`pending_objective`). `cancel` then gives a `Cell` that the thread
  cannot turn back into a cell that is not atomic.
- `arc_client_safe`: two threads share a value through two handles, read
  it and drop them. No thread is ever stuck, the block is freed once, and
  the result is the value.

`Own(count, handles, _)` is the one algebra the model has for a library:
`count_auth` and `count_frag` of `cell.v`, a count of units with the sum
of their parts. `rmw` is one instruction.

### `prophecy.lus`

The statements are those of `std/prophecy.lus`, and its rows are in the
table of "The library against the model".

| The library | The model, in `prophecy.v` |
|---|---|
| `Prophecy(name, values)` | `prophecy p pvs`: `⎡proph p pvs⎤`, with `pvs` a list of pairs of words |
| `prophecy.new` | `prophecy_new`, on the instruction `NewProph` |
| an atomic extern that takes `Prophecy(name, .Cons(v, rest))` and gives `Prophecy(name, rest)` | `prophecy_resolve`, and `prophecy_resolve_atomic` where an invariant of kind `.Atomic` is open: the rule of the instruction, with `v` its result |
| a `Prophecy` is held once | `prophecy_once` |
| a `Prophecy` does not depend on what a thread has seen | `prophecy_objective`, `Prophecy_objective` |
| `Prophecy(name, values)`, with the values the calls of `resolve` carry | `Prophecy T p vs`: `prophecy p pvs` with `vs` the values of `T` that the second words of the pairs are |
| `prophecy.new`, `prophecy.resolve`, `prophecy.end` | `new_spec`, `resolve_spec` on `resolve p ws`, `prophecy_end` |

`prophecy_resolve` takes the rule of the instruction as it is, a weakest
precondition of `e`, and gives the weakest precondition of `Resolve e #p
w`: what the instruction gives, and `values = (result, w) :: rest` with
the prophecy at `rest`. `read_instr`, `write_instr`, `cas_instr` and
`rmw_instr` say that a load, a store, a compare-and-exchange and an update
in place are such instructions, so each lemma of `cell.v` is resolved so.

`foresee_safe`: a program makes a prophecy, and resolves it with the value
a load of a cell gives. Its proof holds that value before the load. No
thread is ever stuck, and the program gives 7.

Where it differs from `lang.md` 4.9:

- **`prophecy.new` is an instruction here**, `NewProph`, and so is the
  resolve. The library has them tracked, with no code. The machine of the
  model is the program with its prophecies still in it, and
  `prophecy_erasure` proves they cost nothing: the program with each
  `NewProph` made `Skip`, each `Resolve e0 _ _` made `e0` and each name
  made poison is safe, and its results are those of the program, erased.
  `Skip` and the `NdInt` a `resolve` leaves are steps that touch neither
  the memory nor a view, and whose value nothing reads: the backend emits
  nothing for them.
- **A prophecy is resolved by an instruction that is one step.** The value
  it is resolved with is the value the instruction gives, and one more
  word `w`, which the program holds. The `resolve` of the library stands
  alone, so here it is a `Resolve` around `NdInt` for each word of its
  value.

### Sequential consistency

`lang.md` 4.10 has `.Sequential(cells)`, the kind of an invariant over
cells that are accessed with `.Sequential` only. In the model it is an
invariant of kind `.Atomic` whose content holds a `SeqCell` for each of
those cells.

```
// SeqCell(at, id, value): the cell at `at` is atomic, every access to it is at
// .Sequential, and it holds `value`. It is objective.
pub extern SeqCell: function (at: Ref(u64), id: Name, value: u64) -> tracked Type;
```

| The library | Lemma, in `sequential.v` |
|---|---|
| `SeqCell(at, id, value)` | `seqcell l γ z`, defined in `cell.v`; the token `TSeqCell` of `tokens.v` |
| `seq_share`, `seq_unshare`: the whole access makes the cell, and the whole `Seen` gives it back | `seqcell_make`, `seqcell_unmake` |
| `seq_load` gives `value` | `seqcell_load` |
| `seq_store`, by any thread | `seqcell_store` |
| `seq_compare_exchange` gives `value`, and leaves `swapped(value, desired, ok)` | `seqcell_cas` |
| `seq_rmw` gives `value` | `seqcell_rmw` |

There is no rule, no `Turn` and no `Wrote`: a load gives the value of the
cell and not the value of some write, and any thread stores. Each
instruction takes a part of the `Seen` of `cell.v` and gives it back. The
state is "synchronized", as `lang.md` says: `seqcell` holds, with the last
write, that the view of all the threads holds that write, so the next
access at `.Sequential` reads it or comes after it.

`dekker_safe`: two cells `x` and `y` hold 0, in one invariant. A thread
stores 1 in `x` and loads `y`; the other stores 1 in `y` and loads `x`;
each at `.Sequential`. A thread that loads 0 writes a third cell with a
store that is not atomic. Two such stores would race, and a race is a
stuck step. No thread is ever stuck: at most one thread loads 0. With the
accesses at `.AcquireRelease` both may load 0, and the proof does not go
through.

Where it differs from `lang.md`:

- **The kind is `.Atomic`.** The model has no third family of invariants.
  What `.Sequential(cells)` adds is in the token: a content that holds
  `SeqCell` for a cell says that every access to it is at `.Sequential`,
  since no other instruction has a lemma that takes a `SeqCell`.
- **The cell in the content is a `SeqCell`, not the whole `Access`**, made
  from it by `seqcell_make`.
- **`fence(.Sequential)` has no history of `Seen(cell, w)`.** `seqcell`
  keeps the one fact it needs, a lower bound of the view of all the
  threads, inside the token.

Peterson's lock is not proved. It is Dekker's argument with a third cell.

### Where a statement differs from `lang.md`

`lang.md` 4.10 and `std/atomic.lus` state the atomic cell as `cell.v` has
it: a `Cell` made from the access by `share` and given back by `unshare`,
one state under a rule of `.Open`, `.Held` and `.Final` values, a `Turn`
for the one that stores, a part of the `Seen` taken by every instruction,
what a state guards at the view of its write, and `rmw` at a rule
with no `.Held` value. So each extern of `atomic.lus` is read one for one,
and its row is "same". What the target owes stands in `lang.md` 5: the
instructions over a sequential cell are the machine's `SeqCst`, stronger
than `seq_cst` of C11 in the two cases of the section "The machine", and
on arm64 they carry a barrier before the read and one after the write. An
access at `.Sequential` to a `Cell` carries none.

### What it does not have

- A cell with no rule, as a token of the library. `threads/mutex.v` proves
  one use of it, over the tokens of the machine.
- A family of invariants for the kind `.Sequential(cells)`. No extern
  asks one: the moves of `invariant.lus` are the same at `.Sequential` as
  at `.Atomic`, and the rule that ties the one instruction to `cells` is
  the checker's (LUS4029, `rationale.md` 4.10), which only takes programs
  away. So the rows of `invariant.lus` at that kind are those of
  `.Atomic`, and "same".
- Peterson's lock. No extern states it: it is a program of the library
  that is not written, and the model owes no lemma for it.
- A width for an integer: `rmw` adds integers.
- A cell of another type than one integer.
