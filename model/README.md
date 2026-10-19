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
| `wide.v` | A load and a store of an integer and of an address over several cells of one byte, as programs over loads and stores of one byte. |
| `layout.v` | A byte, `Layout`, and the definitions of `prelude.lus`, `bytes.lus` and `memory.lus` over it: the size, `Rep`, `Filled`, the bytes of a value, `Bounded`, `whole`, `Reads`, `Valid` and `laid_apart`, over `nat`, line against line. |
| `types.v` | The reading of a type, of a content, of `Access`, `Alloc` and `Heap`. |
| `access.v` | The tracked moves and the tracked facts of an access. |
| `instructions.v` | The reads and the writes, and the addresses inside an array. |
| `heap.v` | The allocator, and the part of an `Alloc`. |
| `frozen.v` | `Frozen`, with `freeze`, `thaw` and `below_frozen`. |
| `builtin.v` | The cell of a local, the address of a field, the cut of a record by field with its shell, and its mend. |
| `adequacy.v` | Soundness: a program proved with the lemmas has no undefined behaviour. |
| `memory_map.v` | The steps of the memory of ORC11 under a map on the words of its messages. |
| `erasure.v` | Prophecies are erased: a safe program is safe with them taken out. |
| `example.v` | Two small programs proved with the lemmas and nothing else, and safe by soundness. |
| `numbers.v` | The number of an address: `address`, `with_address`, `expose`, `from_exposed`, `==`, `placed`, and two programs proved safe. |
| `widths.v` | The integers of every sign and width, the operations of `machine.lus` as programs over the pure operators of the machine, and the bytes of an integer. |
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

| | Externs | Names | The checker | Assumed | same | less | none |
|---|---|---|---|---|---|---|---|
| `memory.lus` | 59 | 7 | 1 | 51 | 51 | | |
| `atomic.lus` | 51 | 11 | | 40 | 40 | | |
| `invariant.lus` | 19 | 9 | | 10 | 10 | | |
| `ghost.lus` | 8 | 2 | | 6 | 6 | | |
| `prophecy.lus` | 4 | 1 | | 3 | 3 | | |
| `threads.lus` | 3 | 1 | | 2 | 2 | | |
| `trade.lus` | 3 | 1 | | 2 | 2 | | |
| `device.lus` | 5 | 1 | | 4 | 4 | | |
| `effects.lus` | 4 | 2 | | 2 | 2 | | |
| `bytes.lus` | 26 | 6 | | 20 | 16 | 2 | 2 |
| `machine.lus` | 34 | 3 | | 31 | 31 | | |
| `prelude.lus` | 9 | 8 | | 1 | | | 1 |
| all | 225 | 52 | 1 | 172 | 167 | 2 | 3 |

Some laws of the library are not externs: they are proved in Luminus
from the others, so the model owes no lemma for them. `forget_at` and
`apart_ranges` of `memory.lus` are proved from `cut`, `mend`, `as_cell`,
`as_array`, `forget`, `apart` and the laws of addresses. `released_objective`
of `atomic.lus` is proved from `at_plain`, `released_none` and
`released_at`. `le_refl` and `le_trans` of `atomic.lus` are proved from the
order of `Nat`, and `open_heap`, `close_heap`, `checker_heap` and
`close_checker_heap` build a `Heap`, which is data with one constructor.
The model has a lemma of each still, which no extern asks.

`cell_of_offset` of `memory.lus` is proved from `offset_of_offset`. The
model keeps its lemma, `at_cell_at_offset` of `access.v`, which `piece`
and `cell_piece` use. `value_at_bytes_of`, `bytes_of_value_at` and
`bytes_of_address` of `bytes.lus` are proved from `retype_retype`,
`retype_same` and `address_retype`, `bytes_len` from `fit_len`, and
`unaligned_size` and `unaligned_align` by computing the layout. The model
has no lemma of these.

### Data of the library that the model reads

`Part`, `View`, `Write`, `Region` and `Heap` are data of the library, with
the functions over them, and no longer names. The model reads a value of
each, and a reading of data is sound only where it agrees with the
functions the library defines. Each bullet says how it is proved to
agree:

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
  `in_join_data`, `at_intro_data`, `at_elim_data`, `at_mono_data`,
  `pending_at_data`, `released_none_data`, `released_at_data`; `in_after`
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

### Where a statement of the library is not proved as written

Each of these is an extern whose lemma asks more, or gives less.

- **`as_value` of `bytes.lus`** is proved over the reading of `Valid`,
  which holds of fewer bytes than `lang.md` 3.5 decides. Two of the cases
  it leaves out are false in the model, whatever the reading:
  - *A piece at an integer type.* 3.5 reads `piece(of, k)` at `u64` as
    byte `k` of the number of `of`, so the eight pieces of an address are
    `Valid` at `u64`, and at part 1 `Kept` holds. Take the whole access to
    a `Ref(Array(Byte, 8))` whose cells hold the pieces of `l`, then
    `as_value` at `u64`, then `as_full_bytes`, then `read_at` of cell 0 at
    `Byte`. The bytes of a `u64` are numbers, so the read gives
    `number(byte_of(addr l, 0))`. The cell still holds the piece: no move
    runs code. The model's `read` gives the word of the cell, `LitPiece l
    0`, and a `Byte` that is a number is a `LitInt` word: `False`. A load
    of a `u64` reads a piece as its number, but a load of a `Byte` does
    not, and a move cannot change the cell.
  - *The bytes of a value with an empty cell, at its own type.* 3.5 says
    `to_bytes(value)` is `Valid` at the type of `value`, and
    `from_to_bytes` that `from_bytes` of it is `value`. At `T =
    Array(Array(u8, 1), 1)` the values `[.Uninit]` and
    `[.Init([.Uninit])]` have one byte each, nothing defined: the same
    bytes, `[.Uninit]`. Split a whole access to those bytes in two halves.
    Each half goes by `as_value` to a cell of `T`, the first with the
    `Valid` of `to_bytes([.Uninit])`, the second with that of
    `to_bytes([.Init([.Uninit])])`; `Kept` holds of both by its second
    rule. `agree` then gives `[.Uninit] = [.Init([.Uninit])]`. In the
    library the two `to_bytes` are two terms with no equation, so this is
    no derivation there; in any model where `to_bytes` is the bytes of the
    machine it is `False`. The model's `Valid` asks a filled value, so
    `from_to_bytes` holds there only of a filled `item`.

  The others are not refuted, and the model does not reach them. A record
  with a field of no cell that is an array of cells of no size keeps an
  erased level, which bytes do not hold. A type of no cell that is not
  fixed has values that no bytes tell apart (`Array(Array(u8, 0), 2)`:
  `[.Uninit; 2]` and `[.Init([]); 2]` differ only in their erased part),
  so the reading asks a type of no cell to be fixed, and `from_bytes` is
  then the one filled value the bytes give. And the pieces of an erased
  address with no bound at `Ref(T)` by the first case of the bound, which
  `lang.md` 3.5 already says no program reaches.
- **`as_uninit` of `bytes.lus`** is proved at a type that keeps no erased
  level, and is false in the model at a type that keeps one
  (`as_uninit_false`). Take the whole access to an empty `(a: 0 Atom, y:
  u8)` and cut it: the shell holds the whole level of the record on the
  cell of `y`, which is at offset 0. `as_bytes` takes `y` to one byte
  `.Uninit`, and `as_uninit` at the record makes of it an empty record
  again, whose access holds that whole level too. Two whole parts of one
  level are `False`. In the library the shell is at `at` and the new cell
  at `value_at(bytes_of(at_field(at, y)))`, two terms, so the library
  derives nothing false; in the model they are one address. The bytes of a
  cell hold no erased level, so no reading of `Access` at an array of
  `Byte` gives back what a record keeps. `as_uninit` holds as written where
  `T` has no field that is erased, nor an array of cells of no size, in a
  record at any depth.

### `memory.lus`

Names: `Ref` (a location), `Access` (`access`), `Frozen` (`frozen`),
`Shell` (`shell`), `at_offset`, `Exposed` (`exposed`, which is `True`),
`Alloc` (`alloc`). `Aligned` is `aligned`. `Part`, `Region` and `Heap` are
data (above). The checker: `static`.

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
| `set` | instruction | `set` | `instructions.v` | same | `T: * Type` |
| `read_at` | instruction | `read_at` | `instructions.v` | same | `inside`, `filled` |
| `move_out_at` | instruction | `move_out_at` | `instructions.v` | same | `inside`, `filled` |
| `write_at` | instruction | `write_at` | `instructions.v` | same | `empty` |
| `set_at` | instruction | `set_at` | `instructions.v` | same | `T: * Type` |
| `array_len` | fact | `array_len` | `access.v` | same | |
| `index` | instruction | `index`, with `at_cell` | `instructions.v`, `types.v` | same | `inside`, a strict bound |
| `slice` | instruction | `slice`, with `at_offset` | `instructions.v`, `types.v` | same | `fits` |
| `offset_of_offset` | fact | `at_offset_at_offset` | `access.v` | same | |
| `offset_whole` | fact | `at_offset_0` | `access.v` | same | |
| `retype` | instruction | `retype_spec` | `std/memory.v` | same | |
| `retype_same` | fact | `retype_same` | `std/memory.v` | same | `fits` |
| `retype_retype` | fact | `retype_retype` | `std/memory.v` | same | `first`, `second`, `both` |
| `address` | instruction | `address_spec`, with `addr` | `numbers.v` | same | |
| `address_retype` | fact | `address_retype` | `std/memory.v` | same | `fits` |
| `eq_ref` | instruction | `eq_ref_spec`; of two live cells, `numbers_apart` | `numbers.v` | same | |
| `with_address` | instruction | `with_address_spec` | `numbers.v` | same | `not_null`, `fits` |
| `with_address_same` | fact | `with_address_address` | `numbers.v` | same | `not_null`, `fits` |
| `with_address_twice` | fact | `with_address_with_address` | `numbers.v` | same | `first`, `first_fits`, `second`, `second_fits` |
| `expose` | instruction | `expose_spec` | `numbers.v` | same | |
| `from_exposed` | instruction | `from_exposed_spec` | `numbers.v` | same | `exposed` |
| `leak` | move | `leak` | `heap.v` | same | |
| `split_alloc` | move | `split_alloc` | `heap.v` | same | |
| `join_alloc` | move | `join_alloc` | `heap.v` | same | |
| `alloc` | call to C | `alloc_spec` | `heap.v` | same | |
| `alloc_array` | call to C | `alloc_array` | `heap.v` | same | |
| `resize_array` | call to C | `resize_array` | `heap.v` | same | `spare` |
| `free` | call to C | `free` | `heap.v` | same | |
| `free_array` | call to C | `free_array` | `heap.v` | same | |
| `free_libc` | call to C | `free_libc` | `heap.v` | same | |
| `move_array` | call to C | `move_array` | `heap.v` | same | |
| `alloca` | instruction | `alloca`, ended by `local_end` | `builtin.v` | same | |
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

Names: `In` (`⌜canonical v⌝ ∗ ⊒V`), `Acquires`, `Releases`, `At`
(`@{V} P`), `Pending`, `Released`, `Cell` (`acell`), `Seen` (`aseen`),
`Turn` (`turn`), `Wrote` (`wrote`), `SeqCell` (`seqcell`, which is
objective: `seqcell_objective`). `Cell`, `Wrote` and `Turn` read the
`Write` they name as `cell_data`, `wrote_data` and `turn_data` of
`atomics/view_data.v`. `View`, `none`, `join`, `ViewLe`, `Write`
and `view` are data and functions of the library (above). `swapped` is a
function of the library, and `swapped` of `std/atomic.v` is the same
function.

The lemmas of `std/atomic.v` name the thread and take the `Mask`. An
instruction is stated once for the orders of the machine, and the order of
the library is read by cases: `Reads(order)` is `AcqRel ⊑ or` and
`Writes(order)` is `AcqRel ⊑ ow`. A `u64` is a number `z` with
`0 ≤ z < 2^64`: a value written is asked to be one, and a value read is
one.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `in_none`, `in_mono`, `in_join` | move | the same names | `atomics/views.v` | same |
| `at_intro`, `at_elim`, `at_mono` | move | the same names | `atomics/views.v` | same |
| `at_pair`, `at_unpair` | move | `at_sep`, the two directions | `atomics/views.v` | same |
| `at_plain`, `at_objective` | move | `at_objective`, the two directions | `atomics/views.v` | same |
| `at_step` | move | `at_step` | `atomics/views.v` | same |
| `pending_at`, `pending_objective` | move | `pending_at_thread`, `pending_objective_thread` | `std/atomic.v` | same |
| `pending_pair`, `pending_unpair` | move | `pending_sep_thread`, the two directions | `std/atomic.v` | same |
| `released_none`, `released_at` | move | `released_none_thread`, `released_at_thread` | `std/atomic.v` | same |
| `released_pair`, `released_unpair` | move | `released_sep_thread`, the two directions | `std/atomic.v` | same |
| `released_view` | move | `released_view_thread` | `std/atomic.v` | same |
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
| `fetch_add`, `fetch_sub` | instruction | `rmw_thread`, over `cell_rmw` | `std/atomic.v` | same |
| `seq_share` | move | `seqcell_make` | `atomics/sequential.v` | same |
| `seq_unshare` | move | `seqcell_unmake` | `atomics/sequential.v` | same |
| `seq_load` | instruction | `seq_load_thread`, over `seqcell_load` | `std/atomic.v` | same |
| `seq_store` | instruction | `seq_store_thread`, over `seqcell_store` | `std/atomic.v` | same |
| `seq_compare_exchange` | instruction | `seq_compare_exchange_thread`, over `seqcell_cas` | `std/atomic.v` | same |
| `seq_fetch_add`, `seq_fetch_sub` | instruction | `seq_fetch_add_thread`, `seq_fetch_sub_thread`, over `seqcell_rmw` | `std/atomic.v` | same |

`fence` is one lemma for each order. At `.Acquire`, `.Release` and
`.Sequential` it is one instruction of the machine. At `.Relaxed` it is no
step: it takes the `Mask` and gives it back. At `.AcquireRelease` it is
the two fences, `FenceAcq` then `FenceRel`, and takes and gives what
`.Sequential` does. These two are stated of a program (`thread_wp`), and
not of one instruction (`instr`).

`fetch_add` and `fetch_sub` take `never_held` and `open`, which
`rmw_thread` takes as `∀ x, rule x ≠ Held` and `rule z = Open`, and
`fits`, which it takes as a result below `2^64` and not below zero: the
machine writes the result modulo `2^64`, and `fits` says it is whole. An
instruction of a `SeqCell` names no order: it is the instruction of the
machine at `SeqCst`. `seq_compare_exchange` gives the state of the cell
and leaves the cell at `swapped z e d`. `fits` of `seq_fetch_add` and of
`seq_fetch_sub` says, as for `fetch_add`, that the result is whole.

### `invariant.lus`

Names: `ThreadId` (`thread`), `first`, `Invariant`, `Stake`, `Permanent`,
`RootMask`, `Mask`, `Above`, `Opened`.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `take_mask`, `give_mask` | move | the same names | `std/invariant.v` | same |
| `split_stake`, `join_stake` | move | the same names | `std/moves.v` | same |
| `create` | move | `create` | `std/moves.v` | same |
| `open` | move | `open` | `std/moves.v` | same |
| `open_permanent` | move | `open_permanent` | `std/moves.v` | same |
| `close` | move | `close` | `std/moves.v` | same |
| `cancel` | move | `cancel` | `std/moves.v` | same |
| `make_permanent` | move | `make_permanent` | `std/moves.v` | same |

### `ghost.lus`, `trade.lus`, `prophecy.lus`, `threads.lus`

Names: `Name` (`gname`), `Own` (`Own A γ a`), `Trade` (the code `CTrade
give get`, read as `Trade M give get`),
`Prophecy` (`Prophecy p vs`), `Thread` (`thread ns nr h Q`).

| Extern | Kind | Lemma | File | Statement | Not used |
|---|---|---|---|---|---|
| `ghost.make` | move | `make` | `std/ghost.v` | same | |
| `ghost.cut`, `ghost.join` | move | `cut`, `join` | `std/ghost.v` | same | |
| `ghost.valid` | move | `valid` | `std/ghost.v` | same | `objective` |
| `ghost.update` | move | `update` | `std/ghost.v` | same | |
| `ghost.forget` | move | `forget` | `std/ghost.v` | same | |
| `trade.make` | move | `make` | `std/trade.v` | same | `shallow` |
| `trade.use` | move | `use` | `std/trade.v` | same | |
| `prophecy.new` | move | `new_spec`, with `prophecy_erasure` | `atomics/prophecy.v`, `erasure.v` | same | |
| `prophecy.resolve` | instruction | `resolve_valid`, over `resolve_spec` | `atomics/prophecy.v` | same | `V: * Type` |
| `prophecy.end` | move | `prophecy_end` | `atomics/prophecy.v` | same | |
| `threads.spawn` | call to C | `spawn_spec` | `threads/spawn.v` | same | |
| `threads.join` | call to C | `join_spec` | `threads/spawn.v` | same | |

`Algebra(M)` is `algebra M`, with the fields and the laws of the library,
which are those of a resource algebra with a total core. `Own` is the
`own` of Iris at that camera, for a signature that has it. The theorems of
soundness fix their signature, and are not stated again with a camera of
the program in it.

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
(`ty_decode_rep`). That is what `filled` and `valid` of the library say, so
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

`puts` and `exit` are `puts_spec` and `exit_spec` of `std/effects.v`,
which hold whatever `Host` is: `Host` has no reading. The machine has no output, so `puts` is what it does to memory:
the loads of the bytes of its string up to the zero byte. `Access` at
`Str`, which has no size, is `str_access l s q`: the cells of the bytes of
`s`, none of them zero, and of the zero after them. The machine has no step
that ends every thread, so `exit` is a loop that never ends and takes no
step of memory: a run of the program that ends at `exit` is the beginning
of a run of the model that loops there, and safety is a fact of every
beginning of a run.

A register is not memory of the machine: the hardware changes it with no
step of the program. So `Device(at, part)` is `device T l q`, which holds
of every address and part and keeps nothing. `read` is one `FreezeOp` of
poison for each byte, which gives any number below 256, and `plain`, the
reading of `Plain(T)`, makes those numbers a value of `T` (`freezes`,
`read`). `write` takes the value whole and is a step that touches no cell:
the hardware takes the bits. `split_device` and `join_device` are the
fractional laws of `device`.

| Extern | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `device.read` | instruction | `read`, over `freezes` | `std/device.v` | same |
| `device.write` | instruction | `write` | `std/device.v` | same |
| `split_device`, `join_device` | move | the same names | `std/device.v` | same |
| `puts` | call to C | `puts_spec` | `std/effects.v` | same |
| `exit` | call to C | `exit_spec` | `std/effects.v` | same |

Names of `bytes.lus`: `piece` (`Piece`, which names an address and no
type), `low_byte` (`low_byte`), `from_numbers` (`from_numbers`),
`address_as` (`address_as`, the identity), `Unaligned` (`unaligned`),
`Kept` (`kept_bytes`). `low_byte` and `from_numbers` are in `widths.v`,
with the integers. `Byte` is an extern of the prelude, read as `byte_ty`.
`Aligned` of `memory.lus` is `aligned`. `to_bytes`, `Valid` and
`from_bytes` are definitions of the library, and the lemmas below read
them as `ty_bytes` (as contents by `byte_contents`), `valid_bytes` and
`from_bytes`. The definitions `content_bytes` and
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
| `nat_low_byte` | fact | `nat_low_byte` | `widths.v` | same | |
| `bytes_from_numbers` | fact | `bytes_from_numbers` | `widths.v` | same | |
| `address_as_number`, `address_as_pieces` | fact | the same names | `std/bytes.v` | same | |
| `held_bounded`, `layout_apart` | fact | | | none | |
| `pack`, `unpack` | instruction | `pack_spec`, `unpack_spec` | `std/bytes.v` | same | |
| `unpack_pack`, `pack_unpack` | fact | the same names | `std/bytes.v` | same | |
| `as_full_bytes` | move | `as_full_bytes` | `std/bytes.v` | same | |
| `as_value` | move | `as_value` | `std/bytes.v` | less | |
| `from_to_bytes` | fact | `from_to_bytes` | `std/bytes.v` | same | |
| `as_bytes` | move | `as_bytes` | `std/bytes.v` | same | |
| `as_uninit` | move | `as_uninit`; as written, `as_uninit_false` | `std/bytes.v` | less | |
| `copy_bytes` | call to C | `copy_bytes`, over `copy_spec` | `std/bytes.v` | same | |
| `freeze_bytes` | instruction | `freeze_bytes`, over `freeze_cells_spec` | `std/bytes.v` | same | |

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

`held_bounded` and `layout_apart` of `bytes.lus`, and `held` of the
prelude, have no lemma. Each is stated over `layout` or `rep` of the
prelude, which the model does not read.

`Valid(T, bytes)` is `valid_bytes T bs`: a value `v` with the proof that
it is well formed and filled, that each byte it defines is in `bs` (a
byte it leaves free is any content), that any words holding `bs` are its
words at any part, that `T` keeps no erased level, and that `T` is fixed
where it takes no cell. The last two say that no bytes give an erased
field. `from_bytes` is that `v`. `Kept(T, bytes, part)` is `kept_bytes T
bs q`: `q` is 1, or for every `valid` the bytes of `from_bytes(valid)`,
with `.Uninit` where it leaves a byte free, are `bs`. Its three rules of
`lang.md` 3.5 hold of it. At `Ref(T)` it compares pieces, and a piece
carries no type, so the pieces of a `Ref(U)` are the pieces of the same
address at `Ref(T)`: what `Valid` asks there is the bound, `fits_at
(ty_size T)`.

Two laws of `type` serve these lemmas, each proved at the eight
constructors. `ty_rep_bytes`: the words of any value hold the bytes it
defines, filled or not. `ty_bytes_known`: two filled, well formed values
of a type that keeps no erased level, and that is fixed where it takes no
cell, are one where each byte the first defines is that byte of the
second. So `from_to_bytes` holds: `item` is well formed, as every value of
its type is, and each byte that `from_bytes` defines is a byte of `item`.

`as_full_bytes` is an entailment at any part. A filled value marks the
bytes it defines full and the bytes it leaves free empty, padding among
them, and its words hold its bytes: `ty_filled_fill` and
`ty_filled_rep`. Its erased levels are dropped. `as_value` is an update at
part 1, which sets the marks, and below it an entailment where `Kept`
says the marks are already the value's. `aligned` gives the alignment of
`T` to the new access: the access to the bytes has the alignment 1 only.
`as_uninit` uses it the same way. The row is "less" for the reading of
`Valid`: see
"Where a statement of the library is not proved as written".

`as_bytes` and `as_uninit` take the whole access. An empty cell is
`.Uninit` and its bytes `[.Uninit; size(T)]`: the marks differ, so each is
an update at part 1, which sets them. `as_bytes` holds of any content: the
words hold the bytes (`ty_rep_bytes`), and the erased levels and the tokens
of the content are dropped, since bytes hold none. `as_uninit` asks that
`T` keeps no erased level: an empty cell of `T` then has none, and the
bytes give it. At a type that keeps one it is false: see "Where a
statement of the library is not proved as written".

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


### `machine.lus`, `prelude.lus`

Names of `machine.lus`: `Integer` (`integer`), `nat` (`nat_of`), `int`
(`int_of`). The six facts and the twenty-five instructions have a lemma in
`widths.v`, each read against its extern and the same: the section "The
integers of every width" lists them, and says how the functions of the
prelude that a statement names are read.

The externs of `prelude.lus` are names, but `held`, a fact with no
lemma (above): `Splits` (`Splits T`), `Objective` (`Objective P`, and
`objective c` on a code), `NoMask` (`True`: a content of the model may
hold a mask, and the rule that none is stored is the checker's), `depth`
(`below c l`), `Array` (`array T n`), `Byte` (`byte_ty`), `layout` and
`rep`, which the model does not read. `NoSize` and `Filled` are
definitions of the library. The lemmas read `NoSize(T)` as
`ty_size T = 0`, and `Filled(value)` as `ty_filled T v`, which is what
`lang.md` 3.1 decides: every
value of a type that holds no array, an array whose cells are each `.Init`
of a filled value, a record whose fields are each filled, and `Unaligned`
of a type as that type. `Full(content)` is `Init v` with `ty_filled T v`.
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
| `fetch_add` and `fetch_sub` as one instruction | No. A load and a compare-and-exchange in a loop are several steps, and several steps do not stand where an invariant of kind `.Atomic` is open. | Yes: one instruction more in `lang.v`. ORC11 has its event already, the update. |
| An access at `.Sequential` that reads the last write at that order | No. Which write a load reads is the step of the machine. | Yes, and ORC11 is not copied for it: the step of the language, in `lang.v`, asks more of the step of ORC11 where the order is `SeqCst`. |
| Prophecies | No. A step of the language has no observation: their type is empty. | Yes: observations in `lang.v`, and the prophecies beside the state in `weakestpre.v`. `erasure.v` proves they cost nothing. |
| A number for an address | In part. A placement of the blocks at numbers, taken as a parameter as the layout is, states `address` and alignment. It gives `expose`, `from_exposed` and `==` no step, and the allocator does not know it. | Yes: the placement is a function fixed once, the step of an allocation gives a block whose numbers no live cell has, and four operators read the numbers. |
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
other files of `logic/` are not used and not copied.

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
`MinusOp`: `fetch_add` and `fetch_sub`. `or` is the order of the read and
`ow` the order of the write. It is stuck where a write it may read does
not hold an integer. It never fails: the last write of a cell has no write
right after it, and the thread may always read it (`rmw_base_step`). Its
rule is that of a compare-and-exchange that succeeds, with no value
expected.

**The compare-and-exchange.** `CAS #l #e #d orf or ow` gives the value of
the write it read. It wrote where that value is `e`. On integers the
program finds whether it succeeded by comparing the two.

**Prophecies.** The state of the machine is the state of the memory and
the set of the names of prophecies it gave. A step is seen from outside as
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
- Every other step is a step of memory, as before, seen as nothing.

The step of memory is the relation gpfsl had, unchanged, and the step of
the machine is these three cases over it (`proph_step`). So the base rule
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
message by message, and the set of names is dropped (`erase_pstate`).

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

This is stronger than the C11 model of `seq_cst` as RC11 repairs it, in
one case. Thread 1 stores 1 in `x` at `.Sequential`, then stores in `y` at
`.Relaxed`. Thread 2 loads that write of `y` at `.Relaxed`, then stores 2
in `x` at `.Sequential`. RC11 lets the store of 2 be before the store of 1
in the order of `x`, since a `.Relaxed` load orders nothing. This machine
does not: the store of 2 is made after the store of 1, so it is after it.
No processor does it either: it takes a compiler that moves the
`.Relaxed` store of thread 1 before its `.Sequential` store. So the
backend owes that an access at `.Sequential` is not moved across another
access of its thread, as it owes that a `.Relaxed` load does not pass a
later store.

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
- Four operators are pure steps. `AddrOp` gives the number of an address.
  `WithAddrOp` gives the address of the same block at another number.
  `EqAddrOp` compares the numbers of two addresses, and does not read the
  memory. `AtAddrOp` takes a number and an address, and gives the address
  where the number is its own: the compiled program has the number alone,
  and the address is an operand of the machine of the model only.
- Beside the state the logic keeps that two live cells have two numbers
  (`numbers_inv`), which every step of memory keeps
  (`base_step_numbers_inv`).

The files changed for it: `lang/lang.v` (`place`, `addr`, `with_address`,
the operators, `Alloc` with its alignment, `alloc_fits`, `AllocFailS`,
`numbers_inv`, and `alloc_fresh_base_step`, which names another block),
`lang/tactics.v` (`Alloc` in the reified expressions), `lang/notation.v`,
`base_logic/history.v` (the state interpretation holds `numbers_inv`),
`base_logic/base_lifting.v` (the four `PureExec` instances,
`wp_lift_atomic_mem_step_fupd_numbers`, which keeps the invariant at each
step of memory, and `iwp_alloc`, which gives the zero or a block with the
facts of its address), `base_logic/adequacy.v` (the start memory has
`numbers_inv`), `logic/lifting.v` (`wp_alloc`, the same, and
`wp_eq_addr_live`), `logic/proofmode.v` (the tactic `wp_alloc` is gone)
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
| a type with a tag | the offset of the fields plus the largest constructor, rounded up | the largest of 8 and the fields' | the number of the constructor in 8 bytes, then its fields; none elsewhere |
| the one-word shape | 8 | 8 | the pieces of the address, or eight zeros |
| `Unaligned(T)` | that of `T` | 1 | those of `T` |

A field held at `0` or `tracked` and a field of no size have no bytes.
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
  `Ref` is null. `.Some` of it is the word of `.None` (the one-word
  shape), so a `match` runs the branch the checker refuted. The library
  now says of every `Ref(T)` that its number plus `size(T)` is below
  `2^64`. `with_address` asks it of the number it is given, `fits:
  Lt(add(nat(a), size(T)), pow2(64))`, beside `not_null`, and its two
  laws take the same premises. `index` asks `inside: Lt(nat(i), n)`
  where it asked `Le`, so the cell it gives lies inside the array; one
  past the end is the range of no cell that `slice` gives. `placed`
  gives `inside` as a strict `Lt`. `from_exposed` asks nothing more: it
  gives back an address that an access was at. The model does not say
  this yet: a `Ref` there is a location with no bound, and the lemmas of
  `index`, `slice` and `with_address` use none of the new premises. To
  prove them with a bounded number, the reading of `Ref(T)` has to
  carry the bound, which is not done.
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
  where `T` keeps no erased level: bytes hold no level, and where `T`
  keeps one, `as_uninit_false` derives `False` from the move in the
  model, where the shell of a record cut before and the new cell are one
  address (see "Where a statement of the library is not proved as
  written").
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
  its size, and `retype` asks a type no larger. The model will ask the
  same in its reading of `Valid` at `Ref(T)`: that a cell of `T` at the
  number of the address ends below
  `2^64`. That reading is not written yet.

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

Step 5 is done in part. A type has `ty_align` and `ty_bytes`; an integer,
`Byte`, a `Ref` and the one-word shape are runs of bytes, read and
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
  does. `rmw_thread` takes `fits` of `fetch_add` and `fetch_sub`, and
  so does `seq_fetch_add_thread`: the result is the sum, or the
  difference, with no wrap.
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
bytes, and `write` and `set` keep their statements. `int`, one cell of a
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
`tag_align` for a type with a tag.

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
| `Option(Ref(T))`, the one-word shape | `option_ref T`: the pieces of the address, or eight zero bytes for `.None`. `read_option_ref` and `write_option_ref`. |
| `Unaligned(T)` | `unaligned T`: `T` at the alignment 1, the same values and bytes |
| an atomic cell | `u64`: eight cells of the machine, at the alignment 8. An atomic instruction of 8 bytes reads and writes the eight as one step (`atomics/cell.v`). |
| `Content(T)` | `content T`: `Uninit` or `Init v` |
| `Part` | `Qp`, the positive rationals: `part_top(p) / part_bottom(p)`, a bijection (`part_q`). `part_sum` is `+`, `part_half` is `/ 2`, `part_of` is `*` (`std/parts.v`, above). |
| `size(T)` | `ty_size T`, in bytes: a cell of the machine for each |
| `align(T)`, `Aligned(T, at)` | `ty_align T`, and `aligned T l`: `ty_align T` divides `addr l` |
| `at_cell(at, i)`, `at_offset(at, from, count)` | `at_cell T l i` and `at_offset T l from`: `l >> (i * ty_size T)`. The count of a range is in its type only. |
| `retype(at, U)` | `retype l`: `l` itself (`std/memory.v`) |
| `Access(at, content, part)` | `access T l c q`: the three facts of the address `l` (`placed_at T l`: `aligned T l`, `0 < addr l`, `addr l + ty_size T < 2^64`), and the part `q` of the cells at `l` with the words the content says, of the tokens the content holds, of the marks `content_fill T c`, and of the towers `content_ghost T c` |
| `Shell(at, content, part)` | `shell Ts l c q`: the three facts of the address of the record; where the record keeps a level, on each cell of the record the part `q` of the level above the levels of its field, which holds the fields of `c` as erased values; and the part `q` of the cells of padding |
| `Alloc(at, by = heap, part)` | `alloc T l q`: `block l (ty_size T) q` |
| `Frozen(at, content)` | `frozen T l c`: `∃ V, ⊒V ∗ inv memN (∃ q, @{V} access T l c q)`, an invariant that keeps some part of the access for ever |
| `Heap` | `True`. The allocator of the machine keeps nothing. |
| a value of `T` held by the program | its words `ws`, with `ty_rep v 1 ws` |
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
| `option_ref T` | the one-word shape, `OneWord(0, 1, Record'(Field(0, Scalar'(Address, 8, 8), End'), 8, 8))` | `None`, or the record of `.Some` | no |
| `unaligned T` | `Unaligned(ty_layout T)` | that of `T` | that of `T` |
| `array T n` | `Array(ty_layout T, n)` | `rep_cells` of the cells | that of `T` |
| `record Ts` | `Record'(fields_layout 0 Ts, size, alignment)` | each field with bits, through its layout | no |
| `erased`, `token`, `whole_token` | `no_bits`, `Record'(End', 0, 1)` | `()` | yes |
| `word` | `Array(Scalar'(Byte, 1, 1), 1)` | `[None]` | no |

The checker lays out a type of class `0` or `tracked` as a record of no
field, so the three types with no bits have that layout. A field of such a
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
- `ty_view_filled`: a well formed value that is filled is `FilledRep`.
  `ty_view_filled_whole`: at a whole layout, the other way too
  (`ty_view_filled_iff`).
- `ty_view_bounded`: a well formed value is `BoundedRep`.
- `ty_view_bytes`: `fit ty_size (serialize ty_layout (ty_view v) 0)` is
  `ty_bytes v`, for a well formed value. So `to_bytes` is `ty_bytes`.
- `ty_view_apart`: the parts of a well formed value of a whole layout lie
  apart. It is `layout_apart` of `bytes.lus`.
- `ty_view_reads`: where `Reads ty_layout (ty_view v) bs at` holds of a well
  formed value, each byte that `ty_bytes v` defines is the byte at its index
  in `bs` from `at` (`bytes_read`).
- `ty_whole_heights` and `ty_whole_fixed`: a whole layout keeps no erased
  level, and a whole type with bits is fixed.
- `ty_whole_rep`: at a whole type with bits, the words that hold the bytes
  of a filled, well formed value are its words, where each word is a byte.

`valid_reads` puts them together: a proof of `Valid` whose value is well
formed, at a type with bits, gives what `valid_of` of `std/bytes.v` asks,
with the words of the padding bytes.

Where the laws say less than the library reads:

- A value they speak of is well formed. An integer of the model is any `Z`,
  and the bytes of `256` at `u8` are those of `0`: `Reads` gives no
  `ty_wf`. An array value of the wrong length does not lie apart. A value
  of the library is a value of its type, as `bytes_len` reads it.
- `FilledRep` gives `ty_filled` at a whole layout only. The layout of
  `record [array erased_atom 1]` is `Record'(Erased(End'), 0, 1)`, which
  sees nothing of the erased field, so `([Uninit], ())` is `Filled` there,
  and it is not filled in the model.
- `ty_whole_fixed` and `ty_whole_rep` ask a type with bits. The layout of a
  type with no bits is whole, so `Valid(T, [])` of the library holds of
  every value of such a type. At `T = Layout`, `from_to_bytes` with
  `item = .End` and the proof of `Valid` that holds `.Erased(.End)` gives
  `Eq(.Erased(.End), .End)`. In the model `erased` is not fixed, and a
  token is no bytes.
- `valid_of` asks every run of words that holds the bytes to be the words
  of the value, padding too. A word of padding that is no byte is no word
  of a record, so `ty_whole_rep` asks each word to be a byte, as each word
  of a cell is.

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
  allocator. `free_libc` is the step of `free`, with no `Heap`.
- `join_part` of two whole accesses to a cell of no size, whose content
  holds a token with no part, gives one access at part 2 with one content:
  one of the two tokens is dropped. The logic does not see it. The count of
  the checker does, if it ever proves the two addresses equal.
- `Exposed(at)` is `True`. An address of the machine keeps its block, so
  nothing of the machine depends on what was exposed: it is what LLVM is
  told. `from_exposed` runs `AtAddrOp`, which takes the address as an
  operand; that the compiled program, which has the number alone, runs the
  same is not proved.
- `numbers_apart` says more than `lang.md` 2.12: `==` on the addresses of
  two live cells decides whether they are one cell. `eq_ref_spec` is the
  rule of `lang.md`, which compares numbers and gives no more.
  `renumber_safe` and `two_cells_safe` are the two on programs.

## The integers of every width

`widths.v` proves the externs of `machine.lus` over the machine as it is.
A word of the machine is an integer with no width. An integer of
`Integer(sign, width)` is a word in the range of its type (`integer`):
`int_of` is the word, and `nat_of` is the word of an unsigned type as a
natural number. Each operation is an expression over `+`, `-`, `*`,
`` `mod` ``, `≤`, `<` and `=`, and its lemma is generic in the sign and the
width. `Print Assumptions` says "Closed under the global context" of each.

| Extern | Lemma | The program |
|---|---|---|
| `nat`, `int` | `nat_of`, `int_of` | |
| `int_nat`, `nat_bound`, `int_bound_low`, `int_bound_high`, `nat_inj`, `int_inj` | the same names | |
| `pattern` | `pattern`, with `pattern_bound`, `pattern_unsigned` | |
| `add_exact`, `sub_exact`, `mul_exact` | `add_exact_spec`, `sub_exact_spec`, `mul_exact_spec` | The operator. |
| `div_exact` | `div_exact_spec`, over `udiv_spec`, `sdiv_spec` | `udiv` on an unsigned type, `sdiv` on a signed one. |
| `rem_exact` | `rem_exact_spec`, over `srem_spec` | `` `mod` `` on an unsigned type, `srem` on a signed one. |
| `lt`, `eq` | `lt_spec`, `eq_spec` | The operator. |
| `add_wrap`, `sub_wrap`, `mul_wrap` | `add_wrap_spec`, `sub_wrap_spec`, `mul_wrap_spec` | The operator, then `wrap`. |
| `add_checked`, `sub_checked`, `mul_checked` | `add_checked_spec`, `sub_checked_spec`, `mul_checked_spec` | The operator, then `checked`. |
| `div_checked`, `rem_checked` | `div_checked_spec`, `rem_checked_spec` | `division_checked` around the exact form. |
| `and`, `or`, `xor` | `and_spec`, `or_spec`, `xor_spec` | The operator, `bits_exact`. |
| `shl` | `shl_spec` | The operator, then `wrap`. |
| `shr` | `shr_spec` | The operator. |
| `shl_checked`, `shr_checked` | `shl_checked_spec`, `shr_checked_spec` | `shift_checked` around the exact form. |
| `convert`, `convert_checked`, `convert_wrap` | `convert_spec`, `convert_checked_spec`, `convert_wrap_spec` | Nothing, `checked`, `wrap`. |

`nat_low_byte` and `bytes_from_numbers` of `bytes.lus` are proved in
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
| `create`, where the content names its invariant | `create_named` |
| `open`, `close` | `open`, `close` |
| an invariant that is open is not behind a whole mask | `opened_not_whole` |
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
| `create`, kind `.Atomic`, where the content names its invariant | `create_shared_named` |
| `open`, `close`, kind `.Atomic` | `open_shared`, `close_shared` |
| `cancel`, kind `.Atomic` | `cancel_shared` |
| `make_permanent` | `make_permanent` |
| one atomic instruction while open | `vlwp_atomic` |
| tracked moves with no instruction | `vlwp_tracked`, `vlwp_tracked_post` |
| a proof of the machine is a proof here | `vlwp_base` |
| sequencing and steps that touch no memory | `vlwp_bind`, `vlwp_pure_step`, `vlwp_value`, `vlwp_wand` |
| `fork`, with a `RootMask` for the new thread | `vlwp_fork` |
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
count of handles. `TCell`, `TWrote`, `TCount` and `THandle` do not depend
on what a thread has seen, and need no stamp, and neither does `TAlloc`.
The stamps are `At V` and `Obj`.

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
`Heap` and the `RootMask` of the first thread, for every signature that has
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
| `fork`; the new thread has a `RootMask` of its own | `vlwp_fork` | `invariants/weak.v` |
| `RootMask(thread)` gives a `Mask` of any bound | `root_mask_mask` | `local.v` |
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
  `RootMask`, a `Host`, the whole access to the copy of the state and the
  whole access to the empty place of the result, gives the `RootMask` and
  the `Host` back, the cells of the state with any content, and words `rs`
  in the place of the result with `Q rs`. It gives the access at `src`
  back as it was, and the zero with `P`, or the handle. `join_spec` takes
  the handle and the whole access to a place of `nr` words with any
  content, and gives the words `rs` there with `Q rs`. `Q` is a code for
  each list of words, as the content of an invariant is: it is kept in the
  invariant of the thread, published by the last write of the thread.
- `.Error` is the zero. `spawn` only read the state, so it is where the
  caller wrote it, with its words: that is `same`, and `P` comes back. The
  machine always forks, so the allocator is the only one that refuses.
- `Host` has no reading in the model (`std/effects.v`, `open_heap` of
  `heap.v`). `spawn` makes the `Host` of the new thread from nothing, as
  the signature of the library does. So `spawn_spec` holds for any reading
  of `Host` that holds with no premise, `⊢ Host`. `True` is one, and
  `par_client` uses it.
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
`released_view` take `mask: Mask(thread, bound)` and give it back, and
`Pending(P, thread)`, `Released(P, thread)`, `Acquires` and `Releases`
name that thread. `invariants/thread.v` and the folder `theories/std/`
state the model that way. The lemmas of the other sections name a thread
by a free `tid`, and are what these stand on.

| File | What is in it |
|---|---|
| `invariants/thread.v` | `running`, `thread_wp`, `instr`, and their rules. |
| `std/invariant.v` | `RootMask`, `Mask`, `Above`, `take_mask`, `give_mask`, and soundness with the thread named. |
| `std/moves.v` | `kind`, `Invariant`, `Stake`, `Permanent`, `Opened`, `Lent`, and one lemma for each move of `std/invariant.lus`. |
| `std/atomic.v` | `Pending`, `Released`, `Acquires`, `Releases`, the fences and the instructions on a cell, each with the `Mask`. |
| `std/ghost.v` | `Algebra`, `Own`, and the moves of `std/ghost.lus`. |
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
- `RootMask th` is `running th` and every level of the family of the
  thread, closed. `Mask th b` is `running th` and the mask of that family
  at `b`. `Above th b` is the levels of the family from `b` up, closed.

So holding the `Mask` of a thread is running as that thread:

- A rule of the machine for the thread `th` is an instruction of `th`
  only for the holder of `running th`, which comes back after it
  (`instr_run`, `instr_mask`). The `running` of another thread is of no
  use: its half is of another name.
- `released_view` is a tracked move, as the library has it, and no rule
  of a step: the `Mask` says that its holder has seen what its thread
  released.
- A new thread gets a name and a `RootMask` of its own (`thread_wp_fork`).

| The library | The lemma | File |
|---|---|---|
| `Mask(thread, bound)`, `RootMask(thread)`, `Above(thread, bound)` | `Mask th b`, `RootMask th`, `Above th b` | `std/invariant.v` |
| `take_mask`, `give_mask` | `take_mask`, `give_mask` | `std/invariant.v` |
| `Kind`, `Runs(kind, thread)`, `Owed(kind, Q)` | `kind`, `Runs kd th`, `Owed kd Q` | `std/moves.v` |
| `Invariant(name, P, kind, level)`, `Stake(name, part)`, `Permanent(name)` | `Invariant n c kd l`, `Stake n q`, `Permanent n` | `std/moves.v` |
| `Opened(name, kind, thread, bound)` | `Opened n kd th b` | `std/moves.v` |
| `split_stake`, `join_stake` | `split_stake`, `join_stake` | `std/moves.v` |
| `create`, `open`, `open_permanent`, `close`, `cancel`, `make_permanent` | the same names, each with the update `lend` | `std/moves.v` |
| an invariant that any thread opens is closed before the step ends | `opened_not_lent` | `std/moves.v` |
| one token is not enough for the two families | `one_mask_twice` | `std/moves.v` |
| an invariant that is open is not beside the `RootMask` | `opened_not_root` | `std/invariant.v` |
| a rule of the machine, for the holder of the `Mask` | `instr_mask`, `thread_wp_mask` | `std/invariant.v` |
| `released_view` | `released_view`, `running_released_view` | `std/invariant.v`, `invariants/thread.v` |
| `fork`, with a `RootMask` for the new thread | `thread_wp_fork` | `std/invariant.v` |
| `Pending`, `Released`, `Acquires`, `Releases`, and their moves | `pending_at_thread`, `pending_objective_thread`, `pending_sep_thread`, `released_none_thread`, `released_at_thread`, `released_objective_thread`, `released_sep_thread`, `released_view_thread` | `std/atomic.v` |
| `fence`, at each order | `fence_relaxed_thread`, `fence_acquire_thread`, `fence_release_thread`, `fence_acquire_release_thread`, `fence_sequential_thread` | `std/atomic.v` |
| `load`, `store` | `load_thread`, `store_thread` | `std/atomic.v` |
| `compare_exchange` | `compare_exchange_thread` | `std/atomic.v` |
| `fetch_add`, `fetch_sub` | `rmw_thread` | `std/atomic.v` |
| `open`, an instruction and `close`, in one step | `load_open_thread` | `std/atomic.v` |
| one atomic instruction while open, tracked moves, sequencing | `thread_wp_atomic`, `thread_wp_tracked`, `thread_wp_tracked_post`, `thread_wp_instr`, `thread_wp_bind`, `thread_wp_pure_step`, `thread_wp_value`, `thread_wp_wand` | `invariants/thread.v` |
| the two weakest preconditions | `thread_wp_run`, `thread_wp_vlwp` | `invariants/thread.v` |

`Print Assumptions` says "Closed under the global context" of each.

**Soundness.** `soundness_threads`, in `std/invariant.v`, is
`soundness_invariants` with the thread named: the premise is a proof of
the program for every name `first` of the first thread, whose key is 0,
from the `Heap` and `RootMask first`.

**`take_mask` and `give_mask`.** `take_mask` cuts the `RootMask` at a
bound: the `Mask` of that bound, and the `Above`, which is the rest.
`give_mask` takes both at one bound. The two are entailments, so the pair
is sound. What makes it sound is that the `Above` records the bound.

A `give_mask` with no `Above`, which takes a `Mask` of any bound, is
false. Take a `Mask` of bound 2, and open an invariant of the thread of
level 1: the `Mask` is now at 1, and the `Opened` holds the rest. Give
that `Mask` back for the `RootMask`. Take a `Mask` of bound 2 again, and
open the same invariant a second time: its content is held twice.
`give_mask_unrecorded_false` is that argument in the model, up to the
`RootMask` held beside an invariant that is open, which is `False` here
(`opened_not_root`).

**The update of a move on an invariant.** An invariant of the kind
`.Atomic` or `.Sequential` is in the family `Shared`, whose mask is beside
the state of the machine between two steps: a step lends it at a bound and
takes it back at that bound (`thread_wp_atomic`, `thread_wp_tracked`). A
tracked move is an update, and the update of a move on an invariant is
`lend kd b b' P`: it holds the lent mask at the bound `b` and gives it back
at `b'`. That is how the update `|={E1,E2}=>` of Iris holds the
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
the invariant is open. `load_open_thread` is the reading on one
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
ends with the `Mutex` of `std/mutex.lus` and the `Arc` of `std/arc.lus`,
written against those statements and proved.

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

- **An access at `.Sequential`** reads and moves the one view that
  `fence(.Sequential)` keeps for all threads. A load reads no write older
  than the last write at `.Sequential` of the cell. A store or an update
  puts its write after it.

### Views

A view is a set of writes. `V` below is the decoding of the value `v` of
the library (section "Data of the library that the model reads"). Four
readings, and two facts of a thread:

| The library | The logic |
|---|---|
| `In(v)` | `⌜canonical v⌝ ∗ ⊒V`: the thread has seen `V`. A fact of the thread that holds it. |
| `ViewLe(a, b)` | the order of the stamps. Taken, it gives `A ⊑ B`; given, `B` is the encoding of a view of the model. A fact. |
| `At(P, v)` | `@{V} P`: `P` as a thread that has seen `V` holds it. |
| `Pending(P, thread)` | `▽{tid} P`: `P`, once the thread acquires. |
| `Released(P, thread)` | `△{tid} P`: `P`, at what the thread released. |
| `Acquires(v, thread)` | `⌜canonical v⌝ ∗ ▽{tid} ⊒V`: the thread will have seen `V` once it acquires. A fact. |
| `Releases(v, thread)` | `⌜canonical v⌝ ∗ △{tid} ⊒V`: the thread has released `V`. A fact. |
| `Objective(P)` | `Objective P`, and `objective c` on a code: `P` does not depend on what a thread has seen. |

`At(P, v)` is objective whatever `P` is. A fact of an invariant, a
`Stake`, a `Permanent`, a token of ghost state, an `Alloc`, a `Cell` and a
`Wrote` are objective. An `Access`, a `Frozen`, an `In`, a `Seen`, a `Turn`
and a `Mask` of one thread are not. `token_objective` and `objective`, in
`invariants/tokens.v`, are that check on a code.

| Extern | Lemma | File |
|---|---|---|
| `in_none`, `in_mono`, `in_join` | `in_none`, `in_mono`, `in_join` | `views.v` |
| `at_intro`, `at_elim`, `at_mono` | `at_intro`, `at_elim`, `at_mono` | `views.v` |
| `at_pair`, `at_unpair` | `at_sep`, the two directions | `views.v` |
| `at_plain`, `at_objective` | `at_objective`, the two directions | `views.v` |
| `at_step` | `at_step` | `views.v` |
| `pending_at`, `pending_pair`, `pending_unpair` | `pending_at`, `pending_sep` | `views.v` |
| `pending_objective` | `pending_objective` | `views.v` |
| `released_at`, `released_pair`, `released_unpair` | `released_at`, `released_sep` | `views.v` |
| `released_objective`, `released_none` | `released_objective`, `released_none` | `views.v` |
| `released_view` | `released_view`, which takes the `Mask`; `vlwp_rel_revert_view_at`, tied to a step | `std/invariant.v`, `invariants/weak.v` |
| `fence(.Acquire)` | `fence_acquire` | `views.v` |
| `fence(.Release)` | `fence_release` | `views.v` |
| `fence(.Sequential)` | `fence_sequential` | `views.v` |

`at_step` runs a tracked function under a stamp. The function captures
nothing: in the lemma it is an entailment, `P ⊢ |==> Q`. What it would
capture is given at the stamp, as part of `P`.

### A cell with one state

`lang.md` 4.10 keeps an atomic cell in the content of an invariant as
`Access(at, state)`: the cell has one state. On this machine that is true
of a cell whose writes follow a rule, and false otherwise. `cell.v` gives
the rule and the tokens.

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
| every write is a compare-and-exchange that succeeds, or a `fetch_add` | every value `.Open` | `Arc`, the counter |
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
consistency" below. An access at `.Sequential` to a `Cell` with a rule is
still stated as one at `.AcquireRelease`: `cell.v` does not use what
`.Sequential` adds.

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

```
// atomic.lus
// invariant.lus and ghost.lus are in scope.

pub Order = 0 type { pub Relaxed, pub Acquire, pub Release, pub AcquireRelease, pub Sequential };

// ---- What a thread has seen ----------------------------------------------------
// A view is a set of writes of the machine. In(v) is a fact of the thread that
// holds it: it has seen `v`. At(P, v) is P as a thread that has seen `v` holds
// it, and is objective whatever P is. Pending(P, thread) is P once the thread
// acquires, and Released(P, thread) is P at what the thread released.

pub extern View: 0 Type;
pub extern none: View;
pub extern join: function (a: View, b: View) -> View;
pub extern ViewLe: function (a: View, b: View) -> 0 Type;
pub extern In: function (v: View) -> 0 Type;
pub extern Acquires: function (v: View, thread: ThreadId) -> 0 Type;
pub extern Releases: function (v: View, thread: ThreadId) -> 0 Type;
pub extern At: function (P: tracked Type, v: View) -> tracked Type;
pub extern Pending: function (P: tracked Type, thread: ThreadId) -> tracked Type;
pub extern Released: function (P: tracked Type, thread: ThreadId) -> tracked Type;

// Objective(P): P does not depend on what a thread has seen. A goal form, which
// the checker decides by looking at P, as it decides depth(P).
pub extern Objective: function (P: tracked Type) -> 0 Type;

pub extern le_refl: tracked function (a: View) -> (le: ViewLe(a, a));
pub extern le_trans: tracked function (a: View, b: View, c: View, left: ViewLe(a, b), right: ViewLe(b, c))
    -> (le: ViewLe(a, c));
pub extern in_none: tracked function () -> (saw: In(none));
pub extern in_mono: tracked function (a: View, b: View, le: ViewLe(a, b), saw: In(b)) -> (saw: In(a));
pub extern in_join: tracked function (a: View, b: View, left: In(a), right: In(b)) -> (saw: In(join(a, b)));

pub extern at_intro: tracked function (P: tracked Type, held: P) -> (v: View, saw: In(v), kept: At(P, v));
pub extern at_elim: tracked function (P: tracked Type, v: View, saw: In(v), kept: At(P, v)) -> (held: P);
pub extern at_mono: tracked function (P: tracked Type, a: View, b: View, le: ViewLe(a, b), kept: At(P, a))
    -> (kept: At(P, b));
pub extern at_pair: tracked function (P: tracked Type, Q: tracked Type, v: View, left: At(P, v), right: At(Q, v))
    -> (kept: At((left: P, right: Q), v));
pub extern at_unpair: tracked function (P: tracked Type, Q: tracked Type, v: View, kept: At((left: P, right: Q), v))
    -> (left: At(P, v), right: At(Q, v));
pub extern at_plain: tracked function (P: tracked Type, v: View, objective: Objective(P), held: P)
    -> (kept: At(P, v));
pub extern at_objective: tracked function (P: tracked Type, v: View, objective: Objective(P), kept: At(P, v))
    -> (held: P);
// `step` captures nothing: what it needs is in `kept`.
pub extern at_step: tracked function (P: tracked Type, Q: tracked Type, v: View, kept: At(P, v),
                                      step: tracked function (held: P) -> (got: Q))
    -> (kept: At(Q, v));

pub extern pending_at: tracked function (P: tracked Type, v: View, thread: ThreadId,
                                         will: Acquires(v, thread), kept: At(P, v))
    -> (pending: Pending(P, thread));
pub extern pending_objective: tracked function (P: tracked Type, thread: ThreadId, objective: Objective(P),
                                                pending: Pending(P, thread))
    -> (held: P);
pub extern pending_pair: tracked function (P: tracked Type, Q: tracked Type, thread: ThreadId,
                                           left: Pending(P, thread), right: Pending(Q, thread))
    -> (pending: Pending((left: P, right: Q), thread));
pub extern pending_unpair: tracked function (P: tracked Type, Q: tracked Type, thread: ThreadId,
                                             pending: Pending((left: P, right: Q), thread))
    -> (left: Pending(P, thread), right: Pending(Q, thread));

pub extern released_none: tracked function (thread: ThreadId) -> (did: Releases(none, thread));
pub extern released_at: tracked function (P: tracked Type, v: View, thread: ThreadId,
                                          did: Releases(v, thread), kept: At(P, v))
    -> (released: Released(P, thread));
pub extern released_view: tracked function (P: tracked Type, thread: ThreadId, released: Released(P, thread))
    -> (v: View, saw: In(v), did: Releases(v, thread), kept: At(P, v));
pub extern released_objective: tracked function (P: tracked Type, thread: ThreadId, objective: Objective(P),
                                                 held: P)
    -> (released: Released(P, thread));
pub extern released_pair: tracked function (P: tracked Type, Q: tracked Type, thread: ThreadId,
                                            left: Released(P, thread), right: Released(Q, thread))
    -> (released: Released((left: P, right: Q), thread));
pub extern released_unpair: tracked function (P: tracked Type, Q: tracked Type, thread: ThreadId,
                                              released: Released((left: P, right: Q), thread))
    -> (left: Released(P, thread), right: Released(Q, thread));

// ---- The fences ------------------------------------------------------------------
// One instruction each. .Acquire makes what is pending the thread's. .Release
// releases what the thread holds: a write with no .Release after it publishes
// it. .Sequential does both. Several Pending are paired first.

pub extern fence: function (
    order: const Order,                         // .Acquire, .Release or .Sequential
    P: tracked Type, Q: tracked Type, thread: ThreadId,
    pending: match order { .Acquire { Pending(P, thread) } .Sequential { Pending(P, thread) } .Release { Unit } },
    held: match order { .Release { Q } .Sequential { Q } .Acquire { Unit } },
) -> (got: match order { .Acquire { P } .Sequential { P } .Release { Unit } },
      released: match order { .Release { Released(Q, thread) } .Sequential { Released(Q, thread) } .Acquire { Unit } });

// ---- An atomic cell --------------------------------------------------------------
// The rule of a cell gives each value a phase. From an .Open value any thread
// writes, by a compare-and-exchange. From a .Held value the holder of the Turn
// writes, by a store. After a .Final value nobody writes.

pub Phase = 0 type { pub Open, pub Held, pub Final };

pub extern Write: 0 Type;
pub extern view: function (w: Write) -> View;

// Cell(at, id, rule, value, w): the cell at `at` is atomic, and its last write,
// `w`, wrote `value`. It is objective.
pub extern Cell: function (at: Ref(u64), id: Name, rule: function (value: u64) -> Phase,
                           value: u64, w: Write) -> tracked Type;
// Seen(at, id, part): the thread has seen the cell, and every access made
// through this part.
pub extern Seen: function (at: Ref(u64), id: Name, part: Part) -> tracked Type;
// Turn(at, id, w): `w` is the last write, its value is .Held, the thread has
// seen it, and nobody else writes next.
pub extern Turn: function (at: Ref(u64), id: Name, w: Write) -> tracked Type;
// Wrote(id, w, value): the write `w` of the cell `id` wrote `value`. Objective.
pub extern Wrote: function (id: Name, w: Write, value: u64) -> 0 Type;

// What a value leaves to the thread that wrote it.
pub TurnOf = function (at: Ref(u64), id: Name, rule: function (value: u64) -> Phase,
                       value: u64, w: Write) -> tracked Type {
    match rule(value) { .Held { Turn(at, id, w) } .Open { Unit } .Final { Unit } }
};

// The whole access to a cell makes it atomic, and publishes P by its first
// write. The cell is no longer read or written with no order, nor freed.
pub extern share: tracked function (
    at: Ref(u64), value: 0 u64, rule: function (value: u64) -> Phase, P: tracked Type,
    access: Access(at, value), publish: P,
) -> (id: Name, w: Write, cell: Cell(at, id, rule, value, w), seen: Seen(at, id, 1),
      saw: In(view(w)), published: At(P, view(w)), wrote: Wrote(id, w, value),
      turn: TurnOf(at, id, rule, value, w));

// The cell and the whole Seen give the access back, with the state in it.
pub extern unshare: tracked function (
    at: Ref(u64), id: Name, rule: function (value: u64) -> Phase, value: 0 u64, w: Write,
    cell: Cell(at, id, rule, value, w), seen: Seen(at, id, 1),
) -> (access: Access(at, value));

pub extern split_seen: tracked function (at: Ref(u64), id: Name, p: Part, q: Part,
                                         seen: Seen(at, id, part_sum(p, q)))
    -> (left: Seen(at, id, p), right: Seen(at, id, q));
pub extern join_seen: tracked function (at: Ref(u64), id: Name, p: Part, q: Part,
                                        left: Seen(at, id, p), right: Seen(at, id, q))
    -> (seen: Seen(at, id, part_sum(p, q)));

// The whole Seen has seen the last write.
pub extern whole_seen: tracked function (
    at: Ref(u64), id: Name, rule: function (value: u64) -> Phase, value: 0 u64, w: Write,
    cell: Cell(at, id, rule, value, w), seen: Seen(at, id, 1),
) -> (cell, seen, saw: In(view(w)));

// A write of a .Final value is the last write.
pub extern wrote_last: tracked function (
    at: Ref(u64), id: Name, rule: function (value: u64) -> Phase, value: 0 u64, w: Write,
    r: Write, got: 0 u64, cell: Cell(at, id, rule, value, w), wrote: Wrote(id, r, got),
) -> (cell, fact: function (final: Eq(rule(got), .Final)) -> (same: Eq(r, w), value: Eq(got, value)));

// A Turn is of the last write, whose value is .Held.
pub extern turn_last: tracked function (
    at: Ref(u64), id: Name, rule: function (value: u64) -> Phase, value: 0 u64, w: Write, r: Write,
    cell: Cell(at, id, rule, value, w), turn: Turn(at, id, r),
) -> (cell, turn, same: Eq(r, w), held: Eq(rule(value), .Held));

// ---- The instructions --------------------------------------------------------------
// Each takes the cell, a part of the Seen and a view the thread has seen. It
// gives `now`, the view of the thread after it, which is above `before`, and
// the part of the Seen at `now`.

// A load. `order` is .Relaxed, .Acquire or .Sequential. It gives the value of
// some write `r`. With .Acquire the thread has seen view(r); with .Relaxed it
// will have, once it acquires.
pub extern load: function (
    at: Ref(u64), order: const Order,
    id: Name, rule: function (value: u64) -> Phase, value: 0 u64, w: Write,
    part: Part, thread: ThreadId, before: View,
    cell: Cell(at, id, rule, value, w), seen: Seen(at, id, part), saw: In(before),
) -> (got: u64, r: Write, now: View,
      cell, seen: At(Seen(at, id, part), now), saw: In(now), after: ViewLe(before, now),
      wrote: Wrote(id, r, got),
      read: match order {
          .Relaxed { Acquires(view(r), thread) }
          .Acquire { ViewLe(view(r), now) }
          .Sequential { ViewLe(view(r), now) }
      });

// A store, by the holder of the Turn. `order` is .Relaxed, .Release or
// .Sequential. The new write is the last. With .Release its view is `now`;
// with .Relaxed it is above what the thread released.
pub extern store: function (
    at: Ref(u64), value: u64, order: const Order,
    id: Name, rule: function (value: u64) -> Phase, old: 0 u64, w: Write,
    part: Part, thread: ThreadId, before: View, released: View,
    cell: Cell(at, id, rule, old, w), seen: Seen(at, id, part), turn: Turn(at, id, w), saw: In(before),
    did: match order { .Relaxed { Releases(released, thread) } .Release { Unit } .Sequential { Unit } },
) -> (next: Write, now: View,
      cell: Cell(at, id, rule, value, next), seen: At(Seen(at, id, part), now), saw: In(now),
      turn: At(TurnOf(at, id, rule, value, next), now),
      wrote: Wrote(id, next, value), after: ViewLe(before, now), behind: ViewLe(view(next), now),
      carries: match order {
          .Relaxed { ViewLe(released, view(next)) }
          .Release { ViewLe(now, view(next)) }
          .Sequential { ViewLe(now, view(next)) }
      });

// A compare-and-exchange from an .Open value. It gives the value it found, and
// it succeeded where that is `expected`. Where it did, the value of the cell
// was `expected`, and the new write is the last. Its view is above the view of
// the write it read, at every order. `success` is any order; `failure` is
// .Relaxed, .Acquire or .Sequential.
pub Reads = function (order: Order) -> Bool {
    match order { .Relaxed { .No } .Release { .No } .Acquire { .Yes } .AcquireRelease { .Yes } .Sequential { .Yes } }
};
pub Writes = function (order: Order) -> Bool {
    match order { .Relaxed { .No } .Acquire { .No } .Release { .Yes } .AcquireRelease { .Yes } .Sequential { .Yes } }
};

pub extern compare_exchange: function (
    at: Ref(u64), expected: u64, desired: u64, success: const Order, failure: const Order,
    id: Name, rule: function (value: u64) -> Phase, value: 0 u64, w: Write,
    part: Part, thread: ThreadId, before: View, released: View,
    open: Eq(rule(expected), .Open),
    cell: Cell(at, id, rule, value, w), seen: Seen(at, id, part), saw: In(before),
    did: match Writes(success) { .No { Releases(released, thread) } .Yes { Unit } },
) -> (found: u64, now: View,
      seen: At(Seen(at, id, part), now), saw: In(now), after: ViewLe(before, now),
      outcome: match found == expected {
          .Yes { (same: Eq(value, expected), next: Write,
                  cell: Cell(at, id, rule, desired, next),
                  above: ViewLe(view(w), view(next)), wrote: Wrote(id, next, desired),
                  turn: At(TurnOf(at, id, rule, desired, next), now),
                  carries: match Writes(success) {
                      .No { ViewLe(released, view(next)) }
                      .Yes { ViewLe(now, view(next)) }
                  },
                  read: match Reads(success) {
                      .No { Acquires(view(next), thread) }
                      .Yes { ViewLe(view(next), now) }
                  }) }
          .No { (r: Write, cell, wrote: Wrote(id, r, found),
                 read: match Reads(failure) {
                     .No { Acquires(view(r), thread) }
                     .Yes { ViewLe(view(r), now) }
                 }) }
      });

// An add in place, one instruction, on a cell whose value is .Open and whose
// rule has no .Held value. It gives the value that was there, and what a
// compare-and-exchange that succeeds gives. fetch_sub is the same with a
// subtract.
pub extern fetch_add: function (
    at: Ref(u64), by: u64, order: const Order,
    id: Name, rule: function (value: u64) -> Phase, value: 0 u64, w: Write,
    part: Part, thread: ThreadId, before: View, released: View,
    open: Eq(rule(value), .Open),
    never_held: function (any: u64) -> Not(Eq(rule(any), .Held)),
    cell: Cell(at, id, rule, value, w), seen: Seen(at, id, part), saw: In(before),
    did: match Writes(order) { .No { Releases(released, thread) } .Yes { Unit } },
) -> (old: u64, same: Eq(old, value), next: Write, now: View,
      cell: Cell(at, id, rule, add(value, by), next),
      seen: At(Seen(at, id, part), now), saw: In(now), after: ViewLe(before, now),
      above: ViewLe(view(w), view(next)), wrote: Wrote(id, next, add(value, by)),
      carries: match Writes(order) { .No { ViewLe(released, view(next)) } .Yes { ViewLe(now, view(next)) } },
      read: match Reads(order) { .No { Acquires(view(next), thread) } .Yes { ViewLe(view(next), now) } });
```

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
| `load` | `.Sequential` | `Read SeqCst` | `cell_load` |
| `store` | `.Relaxed` | `Write Relaxed` | `cell_store` |
| `store` | `.Release` | `Write AcqRel` | `cell_store` |
| `store` | `.Sequential` | `Write SeqCst` | `cell_store` |
| `compare_exchange` | `success` `.Relaxed` | `CAS _ Relaxed Relaxed` | `cell_cas` |
| `compare_exchange` | `success` `.Acquire` | `CAS _ AcqRel Relaxed` | `cell_cas` |
| `compare_exchange` | `success` `.Release` | `CAS _ Relaxed AcqRel` | `cell_cas` |
| `compare_exchange` | `success` `.AcquireRelease` | `CAS _ AcqRel AcqRel` | `cell_cas` |
| `compare_exchange` | `success` `.Sequential` | `CAS _ SeqCst SeqCst` | `cell_cas` |
| `compare_exchange` | `failure` `.Relaxed`, `.Acquire`, `.Sequential` | the first order of `CAS`: `Relaxed`, `AcqRel`, `SeqCst` | `cell_cas` |
| `fetch_add` | `.Relaxed` | `Rmw PlusOp _ _ Relaxed Relaxed` | `cell_rmw` |
| `fetch_add` | `.Acquire` | `Rmw PlusOp _ _ AcqRel Relaxed` | `cell_rmw` |
| `fetch_add` | `.Release` | `Rmw PlusOp _ _ Relaxed AcqRel` | `cell_rmw` |
| `fetch_add` | `.AcquireRelease` | `Rmw PlusOp _ _ AcqRel AcqRel` | `cell_rmw` |
| `fetch_add` | `.Sequential` | `Rmw PlusOp _ _ SeqCst SeqCst` | `cell_rmw` |
| `fetch_sub` | every order | `Rmw MinusOp`, at the same orders | `cell_rmw` |

`unshare` is an update under a mask, as `thaw` is: it opens the invariant
of the machine's memory, which `vlwp_hist_inv` hands before any step.

What a lemma says less than its signature, or otherwise:

- **`compare_exchange` gives the value it found**, as `lang.md` 4.10 has
  it. `cell_cas` states the outcome by cases on whether that value is the
  one expected, which is how the program finds out.
- **`fetch_add` asks that the rule has no `.Held` value**, beside the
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
- **`fetch_add` leaves no `Turn`.** No value of its rule is `.Held`, so
  `TurnOf` of the extern is `Unit` at every value.
- **The integers have no width.** `add(value, by)` is the sum of two
  integers in the lemma.
- **`store` asks no `ViewLe(view(w), view(next))`.** A store does not read,
  so its write does not carry the view of the write before it. What the
  old value guarded stays at its old stamp.

### `invariant.lus` and `threads.lus`

The types are those of `lang.md` 4.8 and 4.2. Two statements change,
those of `create` and of `close`.

```
// invariant.lus

// The content is a family over the name, and so is what `fill` leaves. `fill`
// makes the content with the whole stake of the new invariant in hand: a
// content may keep parts of its own stake. A content of the kind .Atomic is
// objective.
pub extern create: tracked function (
    P: function (name: Name) -> tracked Type, Left: function (name: Name) -> tracked Type,
    kind: Kind, level: Nat, thread: ThreadId, bound: Nat,
    deep: function (name: Name) -> Lt(depth(P(name)), level), above: Lt(level, bound),
    objective: match kind {
        .Atomic { function (name: Name) -> Objective(P(name)) }
        .Local(thread = _) { Unit }
    },
    fill: tracked function (name: Name, stake: Stake(name, 1)) -> (inside: P(name), left: Left(name)),
    mask: Mask(thread, bound),
) -> (name: Name, handle: Invariant(name, P(name), kind, level), left: Left(name), mask);

pub extern open: tracked function (name: Name, P: tracked Type, kind: Kind, level: Nat,
                                   thread: ThreadId, bound: Nat,
                                   handle: Invariant(name, P, kind, level), above: Lt(level, bound),
                                   stake: Stake(name, part = _), mask: Mask(thread, bound))
    -> (inside: P, opened: Opened(name, kind, thread, bound), stake, mask: Mask(thread, level));

// Where the kind is .Atomic the content that goes back is objective.
pub extern close: tracked function (name: Name, P: tracked Type, kind: Kind, level: Nat,
                                    thread: ThreadId, bound: Nat,
                                    handle: Invariant(name, P, kind, level),
                                    objective: match kind { .Atomic { Objective(P) } .Local(thread = _) { Unit } },
                                    opened: Opened(name, kind, thread, bound),
                                    inside: P, mask: Mask(thread, level))
    -> (mask: Mask(thread, bound));

pub extern cancel: tracked function (name: Name, P: tracked Type, kind: Kind, level: Nat,
                                     thread: ThreadId, bound: Nat,
                                     handle: Invariant(name, P, kind, level), above: Lt(level, bound),
                                     stake: Stake(name, 1), mask: Mask(thread, bound))
    -> (inside: P, mask);

pub extern make_permanent: tracked function (name: Name, stake: Stake(name, 1)) -> Permanent(name);
```

```
// threads.lus

pub extern Thread: function (R: Type) -> 1 Type;

pub extern spawn: function (
    S: Type,
    R: function (state: S) -> Type,
    state: S,
    run: function (state: S, thread: ThreadId, host: Host, root: RootMask(thread))
        -> (host, root, result: R(state)),
) -> Result(Thread(R(state)), (back: S, same: Eq(back, state)));

pub extern join: function (R: Type, thread: Thread(R)) -> R;
```

| Extern | Lemma | File |
|---|---|---|
| `create`, kind `.Atomic` | `create_atomic`; with a content that names its invariant, `create_shared_named` | `masks.v`, `invariants/weak.v` |
| `create`, kind `.Local(thread)` | `create_local_masks`; with a content that names its invariant, `create_named` | `masks.v`, `invariants/world.v` |
| `open`, `close`, kind `.Atomic` | `open_atomic`, `close_atomic` | `masks.v` |
| `open`, `close`, kind `.Local(thread)` | `open_local_masks`, `close_local_masks` | `masks.v` |
| `cancel` | `cancel_atomic`, `cancel_local_masks` | `masks.v` |
| `make_permanent` | `make_permanent` | `invariants/world.v` |
| a `Stake` cut and joined by part | `stake_split` | `invariants/world.v` |
| `take_mask`, `give_mask` | `take_mask`, `give_mask`; as one wand, `root_mask_mask` | `std/invariant.v`, `threads/local.v` |
| the `Mask` of `.Atomic` invariants, lent by a step | `masks_atomic`, `masks_tracked` | `masks.v` |
| an `.Atomic` invariant is closed before the step ends | `opened_atomic_not_whole` | `masks.v` |
| `spawn` | `spawn_spec` | `threads/spawn.v` |
| `join` | `join_spec` | `threads/spawn.v` |
| a `Thread` is joined once | `thread_once` | `threads/spawn.v` |

**The masks.** In the library a thread holds one token,
`Mask(thread, bound)`, taken from its `RootMask`. In the model the masks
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
makes an invariant of each kind with the `Mask` it took from its
`RootMask`. It opens its `.Local` invariant, and while that one is open it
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
| `open`, `fetch_add`, the step, `close` | `shared_rmw`; `fetch_add_spec`, `fetch_sub_spec` |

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

```
// mutex.lus
// A flag and an invariant. The flag holds 0 where the mutex is free.

pub rule = function (value: u64) -> Phase {
    match is_zero(value) { .Yes { .Open } .No { .Held } }
};

// What the flag guards: the data, where it holds 0.
pub Held = function (T: Type, data: Ref(T), good: function (value: T) -> 0 Type, state: u64) -> tracked Type {
    match is_zero(state) {
        .Yes { (value: 0 T, access: Access(data, value), ok: good(value)) }
        .No { Unit }
    }
};

pub Inside = function (T: Type, flag: Ref(u64), id: Name, data: Ref(T),
                       good: function (value: T) -> 0 Type) -> tracked Type {
    (state: 0 u64, w: Write,
     cell: atomic.Cell(flag, id, rule, state, w),
     held: atomic.At(Held(T, data, good, state), atomic.view(w)))
};

// The guard of the mutex is the Turn of its flag.
pub Guard = function (flag: Ref(u64), id: Name) -> tracked Type {
    (w: Write, turn: atomic.Turn(flag, id, w))
};

pub make = tracked function (
    T: Type, flag: Ref(u64), data: Ref(T), good: function (value: T) -> 0 Type,
    level: Nat, thread: ThreadId, bound: Nat, value: 0 T,
    deep: Lt(depth(Held(T, data, good, 0)), level), above: Lt(level, bound),
    flag_access: Access(flag, 0), access: Access(data, value), ok: good(value),
    mask: Mask(thread, bound),
) -> (id: Name, name: Name,
      shared: Invariant(name, Inside(T, flag, id, data, good), .Atomic, level),
      stake: Stake(name, 1), seen: atomic.Seen(flag, id, 1), mask) {
    (id, w, cell, seen, published) =
        atomic.share(at = flag, rule = rule, publish = (value = value, access = access, ok = ok));
    (name, handle, left) =
        invariant.create(kind = .Atomic, level = level,
                         fill = function (name, stake) {
                             (inside = (state = 0, w = w, cell = cell, held = published), left = stake)
                         });
    (id = id, name = name, shared = handle, stake = left, seen = seen)
};

pub lock = function (
    T: Type, flag: Ref(u64), id: Name, data: Ref(T), good: function (value: T) -> 0 Type,
    name: Name, level: Nat, thread: ThreadId, bound: Nat, part: Part,
    shared: Invariant(name, Inside(T, flag, id, data, good), .Atomic, level),
    stake: Stake(name, part), seen: atomic.Seen(flag, id, part),
    mask: Mask(thread, bound), above: Lt(level, bound),
) -> (value: 0 T, access: Access(data, value), ok: good(value), guard: Guard(flag, id),
      stake, seen, mask) {
    loop () unbounded {
        (did) = atomic.released_none();                 // the write publishes nothing
        (saw) = atomic.in_none();
        invariant.open(handle = shared);                // state, w, cell and held are in scope
        (found, now, seen, outcome) =
            atomic.compare_exchange(at = flag, expected = 0, desired = 1,
                                    success = .Acquire, failure = .Relaxed);
        atomic.at_elim(kept = seen);                    // the part of the Seen is the thread's again
        match found == 0 {
            .Yes {
                (same, next, cell, above, turn, read) = outcome;
                // same: the state was 0, so `held` is the data. read and above: the
                // thread has seen view(next), and so view(w).
                (data_tokens) = atomic.at_elim(kept = held, saw = atomic.in_mono(le = above, saw = atomic.in_mono(le = read)));
                (turn) = atomic.at_elim(kept = turn);
                invariant.close(handle = shared,
                                inside = (state = 1, w = next, cell = cell,
                                          held = atomic.at_plain(held = (), v = atomic.view(next))));
                (guard = (w = next, turn = turn))       // the data tokens are found
            }
            .No {
                invariant.close(handle = shared);       // nothing changed
                self()
            }
        }
    }
};

pub unlock = function (
    T: Type, flag: Ref(u64), id: Name, data: Ref(T), good: function (value: T) -> 0 Type,
    name: Name, level: Nat, thread: ThreadId, bound: Nat, part: Part, value: 0 T,
    shared: Invariant(name, Inside(T, flag, id, data, good), .Atomic, level),
    stake: Stake(name, part), seen: atomic.Seen(flag, id, part), guard: Guard(flag, id),
    access: Access(data, value), ok: good(value),
    mask: Mask(thread, bound), above: Lt(level, bound),
) -> (stake, seen, mask) {
    (v, saw, kept) = atomic.at_intro(held = (value = value, access = access, ok = ok));
    invariant.open(handle = shared);
    atomic.turn_last(turn = guard.turn);                // the guard is of the last write
    (next, now, cell, seen, after, carries) =
        atomic.store(at = flag, value = 0, order = .Release, before = v);
    // after and carries: `v` is below view(next), so the data is at view(next).
    (kept) = atomic.at_mono(kept = kept, le = atomic.le_trans(left = after, right = carries));
    invariant.close(handle = shared, inside = (state = 0, w = next, cell = cell, held = kept));
    atomic.at_elim(kept = seen);
};

// The whole stake and the whole Seen end the mutex. The flag comes back, and
// the data where the flag holds 0.
pub cancel = tracked function (
    T: Type, flag: Ref(u64), id: Name, data: Ref(T), good: function (value: T) -> 0 Type,
    name: Name, level: Nat, thread: ThreadId, bound: Nat,
    shared: Invariant(name, Inside(T, flag, id, data, good), .Atomic, level),
    stake: Stake(name, 1), seen: atomic.Seen(flag, id, 1),
    mask: Mask(thread, bound), above: Lt(level, bound),
) -> (state: 0 u64, flag_access: Access(flag, state), held: Held(T, data, good, state), mask) {
    (inside) = invariant.cancel(handle = shared);
    (saw) = atomic.whole_seen(cell = inside.cell);
    (held) = atomic.at_elim(kept = inside.held);
    (access) = atomic.unshare(cell = inside.cell);
    (state = inside.state, flag_access = access, held = held)
};
```

| Function | Lemma, in `mutex.v` | What it uses of `shared.v` |
|---|---|---|
| `make` | `mutex_make` | `shared_create` |
| `lock` | `mutex_lock` | `shared_cas`, at `CAS _ AcqRel Relaxed` |
| `unlock` | `mutex_unlock` | `shared_store`, at `Write AcqRel` |
| `cancel` | `mutex_cancel` | `shared_cancel` |

The two programs of the model, `lock` and `unlock`, are the instructions
of the listing: a loop on one compare-and-exchange, whose result is
compared with 0, and one store. What is proved:

- `lock` gives what the mutex protects and the guard. `unlock` takes both.
  The guard is the `Turn`: only the thread that locked stores 0.
- `cancel` gives the flag back as a cell that is not atomic, with its
  state, and what the state guards: the data where the flag holds 0. A
  thread that holds the guard holds the data already.
- `mutex_client_safe`: two threads add to a cell under the mutex, by a
  load and a store that are not atomic. The first joins the second, locks,
  cancels, reads the cell with no order, and frees the block of the flag
  and the cell. No thread is ever stuck.

### `arc.lus`

```
// arc.lus
// A block of two cells: the count of the handles, and the value.

pub rule = function (value: u64) -> Phase { .Open };

// The part `q` of what it takes to end the Arc: of the stake of the invariant,
// of the Seen of the count, of the access to the value and of its Alloc.
pub Parts = function (T: * Type, block: Ref(Block(T)), id: Name, name: Name, value: T, q: Part) -> tracked Type {
    (stake: Stake(name, q), seen: atomic.Seen(block.count.ref, id, q),
     access: Access(block.value.ref, value, q), alloc: Alloc(block, part = q))
};

// What the count guards. Above zero: the handles, counted in ghost state with
// the sum `out` of their parts, and the parts that the handles dropped so far
// left. At zero there is no handle.
pub Guards = function (T: * Type, block: Ref(Block(T)), id: Name, handles: Name, value: T,
                       name: Name, state: u64) -> tracked Type {
    match is_zero(state) {
        .Yes { Own(count, handles, .None) }
        .No { (out: Part, units: Own(count, handles, .Some(out, state)),
               left: match is_one(out) {
                   .Yes { Unit }
                   .No { (q: Part, sum: Eq(part_sum(out, q), 1), parts: Parts(T, block, id, name, value, q)) }
               }) }
    }
};

pub Inside = function (T: * Type, block: Ref(Block(T)), id: Name, handles: Name, value: T,
                       name: Name) -> tracked Type {
    (state: 0 u64, w: Write,
     cell: atomic.Cell(block.count.ref, id, rule, state, w),
     held: atomic.At(Guards(T, block, id, handles, value, name, state), atomic.view(w)))
};

pub Block = type (T: * Type) { pub Block(count: u64, value: T) };

pub Arc = 1 type (T: * Type) {
    pub Arc(block: Ref(Block(T)), id: 0 Name, handles: 0 Name, name: 0 Name, value: 0 T, q: Part,
            shared: Invariant(name, Inside(T, block, id, handles, value, name), .Atomic, 0),
            unit: Own(count, handles, one(q)),
            parts: Parts(T, block, id, name, value, q)),
};

pub new = function (T: * Type, value: T, state: Heap, thread: ThreadId, bound: Nat,
                    mask: Mask(thread, bound), above: Lt(0, bound))
    -> (state, mask, made: Option(Arc(T))) {
    .Some(value = (at = block)) = memory.alloc(T = Block(T)) else { .None { (made = .None) } };
    mut block.count = 1;
    (handles, units, unit) = ghost.make(algebra = count, value = .Some(1, 1));    // the count, and one unit
    (id, w, cell, seen, published) = atomic.share(at = block.count.ref, rule = rule, publish = units);
    (name, handle, left) =
        invariant.create(kind = .Atomic, level = 0,
                         fill = function (name, stake) {
                             // `published` is the count of one handle whose part is 1: nothing is left yet.
                             (inside = (state = 1, w = w, cell = cell, held = published), left = stake)
                         });
    mut block.value = value;
    (made = .Some(.Arc(block = block, shared = handle)))    // the stake, the Seen, the access and the Alloc are found, whole
};

pub clone = function (T: * Type, arc: Arc(T), thread: ThreadId, bound: Nat,
                      mask: Mask(thread, bound), above: Lt(0, bound))
    -> (first: Arc(T), second: Arc(T), mask) {
    .Arc(block = block, shared = shared, unit = unit) = arc;
    (released) = atomic.released_objective(held = unit);        // ghost state needs no fence
    (v, did, kept) = atomic.released_view(released = released);
    (saw) = atomic.in_none();
    invariant.open(handle = shared);
    (old, next, now, cell, seen, above, carries) =
        atomic.fetch_add(at = block.count.ref, by = 1, order = .Relaxed);
    // above: what the count guarded is at view(next). carries: so is the unit.
    (both) = atomic.at_pair(left = atomic.at_mono(kept = held, le = above),
                            right = atomic.at_mono(kept = kept, le = carries));
    (both) = atomic.at_step(kept = both, step = one_more);      // the count of handles goes up, the unit is cut in two
    (held, units) = atomic.at_unpair(kept = both);
    invariant.close(handle = shared, inside = (state = old + 1, w = next, cell = cell, held = held));
    (left, right) = atomic.at_objective(kept = units);          // the two units are the thread's
    atomic.at_elim(kept = seen);
    // The parts are cut in two outside the invariant, each by part: the stake,
    // the Seen (split_seen), the access (split_part) and the Alloc (split_alloc).
    (first = .Arc(block = block, shared = shared, unit = left),
     second = .Arc(block = block, shared = shared, unit = right))
};

pub get = function (T: * Type, arc: Ref(Arc(T)), held: 0 Arc(T), access: Access(arc, held, part = _))
    -> (value: T, access) {
    arc.block.value                                             // any part of the access to the value reads
};

pub drop = function (T: * Type, arc: Arc(T), state: Heap, thread: ThreadId, bound: Nat,
                     mask: Mask(thread, bound), above: Lt(0, bound))
    -> (state, mask) {
    .Arc(block = block, shared = shared, unit = unit, parts = parts) = arc;
    (v, saw, kept) = atomic.at_intro(held = (unit = unit, access = parts.access, alloc = parts.alloc));
    invariant.open(handle = shared);                            // the stake comes back at once
    (old, next, now, cell, seen, above, carries, read) =
        atomic.fetch_sub(at = block.count.ref, by = 1, order = .Release, before = v);
    // carries: what the handle held, its stake and the part of its Seen are at
    // view(next), with what the count guarded.
    (all) = atomic.at_step(kept = (held, kept, stake, seen), step = one_less);
    // one_less: where `old` is 1 every part comes out, as `last`. Else the parts
    // of this handle stay in what the count guards.
    (held, last) = atomic.at_unpair(kept = all);
    invariant.close(handle = shared, inside = (state = old - 1, w = next, cell = cell, held = held));
    match old == 1 {
        .No { }
        .Yes {
            (pending) = atomic.pending_at(will = read, kept = last);   // the subtract did not acquire
            (whole) = atomic.fence(order = .Acquire, pending = pending);
            // The whole stake, the whole Seen, the access and the Alloc are the thread's.
            (inside) = invariant.cancel(handle = shared);
            atomic.unshare(cell = inside.cell);                 // the count is a cell that is not atomic again
            memory.free(at = block);
        }
    }
};
```

| Function | Lemma, in `arc.v` | What it uses of `shared.v` |
|---|---|---|
| `new` | `arc_new_spec` | `shared_create`, with a content that names its invariant |
| `clone` | `arc_clone_spec` | `fetch_add_spec`, at `Rmw PlusOp _ _ Relaxed Relaxed` |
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
- Without the fence the proof stops at `unshare` and at `free`: the parts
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
of their parts. `fetch_add` and `fetch_sub` are one instruction each.

### `prophecy.lus`

```
// prophecy.lus

// Prophecy(name, values): the values the prophecy `name` will be resolved
// with, in order. Each is the value an atomic instruction gave, with the
// value its resolve carried.
pub extern Prophecy: function (V: Type, name: Name, values: List(V)) -> tracked Type;

pub extern new: function () -> (name: Name, values: 0 List(V), prophecy: Prophecy(V, name, values));
```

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
| `seq_fetch_add`, `seq_fetch_sub` give `value` | `seqcell_rmw` |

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

- **The cell in a content is a `Cell`, not an `Access`.** An atomic cell is
  made from the access by `share`, and gives it back by `unshare`. A `Cell`
  is objective, and an `Access` is not.
- **One state needs a rule.** `Cell(at, id, rule, value, w)` has a state
  because its writes follow `rule`. A store asks the `Turn`. A
  compare-and-exchange expects an `.Open` value.
- **What a state guards is at the view of its write**:
  `At(R(state), view(w))`, and not `R(state)`. A read with `.Acquire`
  gives the `In` that takes it out.
- **Every instruction takes a part of the `Seen`.** It is the token that
  says the thread has seen the cell. It is not a fact: the whole of it
  ends the cell.
- **A `Stake` is objective**, and so is an `Alloc`. They are ghost state
  and the token of a block, so `.Relaxed` moves them. What `.Relaxed`
  does not move is what depends on what a thread has seen: an `Access`,
  a `Frozen`, an `In`, a `Seen`, a `Turn`.
- **`unlock` asks the guard.** With one state, the store of `unlock` is by
  the thread that locked.
- **`cancel` gives the content, and the content is stamped.** The thread
  takes it out with the whole `Seen`, which has seen the last write.
- **The fence of `Arc` is owed by `unshare` and `free`, not by `cancel`.**
  With no `fence(.Acquire)` the last handle still holds the whole stake.
  What it lacks is the whole `Seen` and the whole access.
- **`create` gives the name to the content.** `Arc` and `join` keep parts
  of the stake of an invariant in its own content.
- **`fetch_add` asks a rule with no `.Held` value.**
- **`.Sequential` is stronger than `seq_cst` of C11 in one case**, which
  the backend owes: the section "The machine" says which.
- **`fence(.Acquire)` takes one `Pending`.** Several are paired first.

### What it does not have

- A cell with no rule, as a token of the library. `threads/mutex.v` proves
  one use of it, over the tokens of the machine.
- A family of invariants for the kind `.Sequential(cells)`, and Peterson's
  lock.
- An algebra of the library in the signature of the theorems of soundness:
  `Own` over any algebra is in `std/ghost.v`, for a signature that has its
  camera.
- A width for an integer: `fetch_add` adds integers.
- A cell of another type than one integer.
