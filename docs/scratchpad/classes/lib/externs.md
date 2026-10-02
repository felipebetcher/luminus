# The externs that run

Every `extern` of `lib/std/{prelude,machine,memory,device,effects,ord,trade,ghost,prophecy,invariant,atomic,threads,mutex,arc,dlist,bytes}.lus`
that is in the program. A row has the binders in the program, in the order of the
declaration, each with its type, and what the call gives back in the program.
A binder declared `tracked` or `0` is not in a row: it is not passed. A field
of a result declared `tracked` or `0` is not in a row either.

`T` is a type argument. It is not passed: the instruction is lowered after
monomorphization, and uses the layout of `T`. `n` is erased.

A key, `order: const Order`, is not in a row either: nothing is passed, and its
value chooses the instruction (`lang.md` 2.15).

`cells: 0 Array(T, n)` is the content of an array, erased: it is not in a row.

## Declared types in the program

| Type | File | Class | Layout |
|---|---|---|---|
| `Integer(sign, width)` | `machine.lus` | `*` | as many bits as `width`, whatever `sign` is: one, two, four or eight bytes. `u8` to `i64` are its eight definitions, and `i32` is C's `int` |
| `Ref(T)` | `memory.lus` | `*` | one word, never zero, whatever `T` is |
| `Array(T, n)` | `prelude.lus` | `1`, and the class of `T` by a rule of the checker | `n` times the layout of `T`, at the alignment of `T` |
| `Str` | `effects.lus` | `*` | no size of its own: held behind a `Ref`, and `Ref(Str)` is `char *` |
| `Thread(R)` | `threads.lus` | `1` | one word: the address of the block that holds the state and the result of the thread |
| `Byte` | `bytes.lus` | `*` | one byte: `b8` where the LLVM in use has it, and `i8` with no `noundef` where it has not |
| `Unaligned(T)` | `bytes.lus` | `*` | the layout of `T`, at alignment 1 |

## `machine.lus`

Each has the keys `sign` and `width`, found from the type of an operand, and
is lowered once for each pair that the program reaches. `W` is `Integer(sign,
width)`, the type of that pair. A conversion has four keys, and is lowered once
for each two pairs that the program reaches: `F` is `Integer(from_sign,
from_width)`, the type of the source, and `G` is `Integer(sign, width)`, the
type of the target.

| Extern | Binders in the program | Gives back in the program | What runs |
|---|---|---|---|
| `add_exact` | `a: W`, `b: W` | `sum: W` | an add, marked as one that does not wrap |
| `sub_exact` | `a: W`, `b: W` | `diff: W` | a subtract, marked as one that does not wrap |
| `mul_exact` | `a: W`, `b: W` | `product: W` | a multiply, marked as one that does not wrap |
| `div_exact` | `a: W`, `b: W` | `quotient: W` | a divide: unsigned or signed by `sign` |
| `rem_exact` | `a: W`, `b: W` | `remainder: W` | a remainder: unsigned or signed by `sign` |
| `and` | `a: W`, `b: W` | `result: W` | an and |
| `or` | `a: W`, `b: W` | `result: W` | an or |
| `xor` | `a: W`, `b: W` | `result: W` | an exclusive or |
| `shl` | `a: W`, `b: W` | `result: W` | a shift left |
| `shr` | `a: W`, `b: W` | `result: W` | a shift right: logical on an unsigned type, arithmetic on a signed one |
| `lt` | `a: W`, `b: W` | `Dec(Less(sign, a, b))`: one tag | a compare: unsigned or signed by `sign` |
| `eq` | `a: W`, `b: W` | `Dec(Eq(a, b))`: one tag | a compare |
| `add_wrap` | `a: W`, `b: W` | `sum: W` | an add |
| `sub_wrap` | `a: W`, `b: W` | `diff: W` | a subtract |
| `mul_wrap` | `a: W`, `b: W` | `product: W` | a multiply |
| `add_checked` | `a: W`, `b: W` | `Result((sum: W), _)`: a tag, and `sum: W` under `.Ok`; `.Error` holds nothing in the program | an add with its overflow flag, unsigned or signed by `sign` |
| `sub_checked` | `a: W`, `b: W` | `Result((diff: W), _)`, as above | a subtract with its overflow flag |
| `mul_checked` | `a: W`, `b: W` | `Result((product: W), _)`, as above | a multiply with its overflow flag |
| `div_checked` | `a: W`, `b: W` | `Result((quotient: W), _)`, as above | a compare of `b` with zero, on a signed type a compare of `a` with the lowest value and of `b` with -1, and a divide |
| `rem_checked` | `a: W`, `b: W` | `Result((remainder: W), _)`, as above | the same compares, and a remainder |
| `shl_checked` | `a: W`, `b: W` | `Result((result: W), _)`, as above | a compare of `b` with the width, unsigned, and a shift left |
| `shr_checked` | `a: W`, `b: W` | `Result((result: W), _)`, as above | a compare of `b` with the width, unsigned, and a shift right |
| `convert` | `x: F` | `to: G` | to a wider `G`, a zero extension where `F` is unsigned and a sign extension where it is signed; to a narrower `G`, a truncation; to a `G` of the same width, nothing |
| `convert_checked` | `x: F` | `Option((to: G))`: a tag, and `to: G` under `.Some` | what `convert` runs, and the compares of `x` with the bounds of `G` that `F` may pass |
| `convert_wrap` | `x: F` | `to: G` | what `convert` runs: the bits of `x`, cut to the width of `G` or extended to it by the sign of `F` |

## `memory.lus`

| Extern | Type argument | Binders in the program | Gives back in the program | What runs |
|---|---|---|---|---|
| `read` | `T: * Type` | `at: Ref(T)` | `got: T` | a load |
| `move_out` | `T: 1 Type` | `at: Ref(T)` | `got: T` | a load |
| `write` | `T: 1 Type` | `at: Ref(T)`, `value: T` | nothing | a store |
| `set` | `T: * Type` | `at: Ref(T)`, `value: T` | nothing | a store |
| `read_at` | `T: * Type` | `at: Ref(Array(T, n))`, `i: u64` | `got: T` | a load at the offset of `i` cells |
| `move_out_at` | `T: 1 Type` | `at: Ref(Array(T, n))`, `i: u64` | `got: T` | a load at the offset of `i` cells |
| `write_at` | `T: 1 Type` | `at: Ref(Array(T, n))`, `i: u64`, `value: T` | nothing | a store at the offset of `i` cells |
| `set_at` | `T: * Type` | `at: Ref(Array(T, n))`, `i: u64`, `value: T` | nothing | a store at the offset of `i` cells |
| `index` | `T: 1 Type` | `at: Ref(Array(T, n))`, `i: u64` | `cell: Ref(T)` | an addition: `at` and `i` cells |
| `slice` | `T: 1 Type` | `at: Ref(Array(T, n))`, `from: u64`, `count: u64` | `piece: Ref(Array(T, nat(count)))` | an addition: `at` and `from` cells; `count` is not used |
| `eq_ref` | `T: Type` | `a: Ref(T)`, `b: Ref(T)` | `Dec(Eq(address(a), address(b)))`: one tag | a compare of two words |
| `address` | `T: Type` | `at: Ref(T)` | a `u64` | `ptrtoaddr` where the LLVM in use has it, and `ptrtoint` where it has not |
| `with_address` | `T: Type` | `at: Ref(T)`, `a: u64` | `to: Ref(T)` | a byte offset of `at` by `a` less the number of `at` |
| `expose` | `T: Type` | `at: Ref(T)` | `number: u64` | `ptrtoint` |
| `from_exposed` | `T: Type` | `a: u64` | `back: Ref(T)` | `inttoptr` |
| `alloc` | `T: 1 Type` | none | `made: Option((at: Ref(T)))`: one word, zero for `.None` | `malloc(size(T))` |
| `alloc_array` | `T: 1 Type` | `count: u64` | `made: Option((at: Ref(Array(T, nat(count)))))`: one word, zero for `.None` | `malloc` of `count` times `size(T)`; a product that does not fit is `.None` |
| `resize_array` | `T: 1 Type` | `at: Ref(Array(T, n))`, `count: u64` | `made: Result((to: Ref(Array(T, nat(count)))), _)`: one word, zero for `.Error`, which holds nothing in the program | `realloc` to `count` times `size(T)`; on failure the block stays where it was |
| `free` | `T: 1 Type` | `at: Ref(T)` | nothing | `free` |
| `free_array` | `T: 1 Type` | `at: Ref(Array(T, n))` | nothing | `free` |
| `free_libc` | `T: 1 Type` | `at: Ref(T)` | nothing | `free` |
| `move_array` | `T: 1 Type` | `count: u64`, `source: Ref(Array(T, n))`, `target: Ref(Array(T, n))` | nothing | `memmove(target, source, count * size(T))` |
| `alloca` | `T: 1 Type` | `count: u64` | `at: Ref(Array(T, nat(count)))` | a variable-length array of `count` cells; its block saves and restores the stack |

`made` of `resize_array` is one word by the rule of `lang.md` section 5 for a
type of two constructors, one with no field in the program and one whose one
leaf in the program is a `Ref`: the reason of `.Error` is a tuple of two
tokens.

## `device.lus`

| Extern | Type argument | Binders in the program | Gives back in the program | What runs |
|---|---|---|---|---|
| `read` | `T: * Type` | `at: Ref(T)` | `got: T` | a volatile load |
| `write` | `T: * Type` | `at: Ref(T)`, `value: T` | nothing | a volatile store |

## `effects.lus`

| Extern | Binders in the program | Gives back in the program | What runs |
|---|---|---|---|
| `puts` | `text: Ref(Str)` | nothing | a call to C's `puts` |
| `exit` | `status: u64` | nothing | a call to C's `exit` |

## `threads.lus`

| Extern | Type arguments | Binders in the program | Gives back in the program | What runs |
|---|---|---|---|---|
| `spawn` | `S: Type`, `R: function (state: S) -> Type` | `state: S`, `run`: a code address | `Result(Thread(R(state)), (back: S))`: a tag, the handle under `.Ok`, and the fields in the program of the state under `.Error` | a `malloc` of one block for the state and the result, and `pthread_create`; where either fails, the block is freed and the state comes back |
| `join` | `R: Type` | `thread: Thread(R)` | the fields in the program of `R` | `pthread_join`, a load of the result, and a `free` of the block |

The function that `spawn` runs takes `state: S` in the program and gives back
the fields in the program of `result: R(state)`. Its `thread` is erased, and
its `Host` and its `RootMask` are tokens.

## `atomic.lus`

Each is one instruction on the cell of a `u64` at `at`, at the order that its
key names. After the load of a `.Relaxed` instruction the compiler puts a
branch on the value loaded, on Arm, POWER and RISC-V (`lang.md` section 5).

| Extern | Keys | Binders in the program | Gives back in the program | What runs |
|---|---|---|---|---|
| `load` | `order` | `at: Ref(u64)` | `got: u64` | an atomic load |
| `store` | `order` | `at: Ref(u64)`, `value: u64` | nothing | an atomic store |
| `compare_exchange` | `success`, `failure` | `at: Ref(u64)`, `expected: u64`, `desired: u64` | `found: u64`, `ok: Dec(Eq(found, expected))`: one tag | one compare and exchange with its two orders, which exchanges whenever the value is the one expected |
| `fetch_add` | `order` | `at: Ref(u64)`, `by: u64` | `old: u64` | one add in place |
| `fetch_sub` | `order` | `at: Ref(u64)`, `by: u64` | `old: u64` | one subtract in place |
| `fence` | `order` | none | nothing | a fence |

## `prophecy.lus`

| Extern | Type argument | Binders in the program | Gives back in the program | What runs |
|---|---|---|---|---|
| `resolve` | `V: * Type` | `value: V` | nothing | nothing: the value is computed, and not used |

`resolve` is an instruction of the table that emits nothing. It runs so that
its `value` is one the program computed.

## `bytes.lus`

| Extern | Type argument | Binders in the program | Gives back in the program | What runs |
|---|---|---|---|---|
| `number` | none | `n: u8` | a `Byte` | nothing: the eight bits it is given |
| `value` | none | `b: Byte` | a `u8` | nothing for a number: the eight bits it is given; for a piece of an address, that byte of its number |
| `bytes_of` | `T: Type` | `at: Ref(T)` | a `Ref(Array(Byte, size(T)))` | nothing: the word it is given |
| `value_at` | `T: Type` | `raw: Ref(Array(Byte, size(T)))` | a `Ref(T)` | nothing: the word it is given |
| `copy_bytes` | none | `count: u64`, `source: Ref(Array(Byte, n))`, `target: Ref(Array(Byte, n))` | nothing | `memcpy(target, source, count)` |
| `freeze_bytes` | none | `count: u64`, `at: Ref(Array(Byte, n))` | nothing | for each of `count` bytes, a load, a `freeze` and a store |

## Externs with no row

- Erased functions: `depth` of `prelude.lus`; `nat`, `int`, `int_nat`,
  `nat_bound`, `int_bound_low`, `int_bound_high`, `nat_inj`, `int_inj` of
  `machine.lus`; `part_sum`, `part_half`, `part_of`, `array_len`, `at_cell`,
  `at_offset`, `offset_of_offset`, `cell_of_offset`, `offset_whole`,
  `with_address_same`, `with_address_twice`, `size`, `align` of `memory.lus`;
  `join`, `view` of `atomic.lus`; `piece`, `value_number`, `to_bytes`,
  `bytes_len`, `from_bytes`, `from_to_bytes`, `value_at_bytes_of`,
  `bytes_of_value_at`, `bytes_of_address`, `unaligned_size`,
  `unaligned_align` of `bytes.lus`.
- Tracked functions: `leak`, `split_alloc`, `join_alloc`, `forget`,
  `forget_at`, `spread`, `gather`, `split_part`, `join_part`, `cut`, `mend`,
  `as_cell`, `as_array`, `freeze`, `thaw`, `bounded`, `apart`,
  `apart_ranges`, `agree`, `below_frozen`, `placed` of `memory.lus`; `open_heap`,
  `close_heap` of `effects.lus`; `make`, `use` of `trade.lus`; `take_mask`,
  `give_mask`, `split_stake`, `join_stake`, `create`, `open`,
  `open_permanent`, `close`, `cancel`, `make_permanent` of `invariant.lus`;
  `le_refl`, `le_trans`, `in_none`, `in_mono`, `in_join`, `at_intro`,
  `at_elim`, `at_mono`, `at_pair`, `at_unpair`, `at_plain`, `at_objective`,
  `at_step`, `pending_at`, `pending_objective`, `pending_pair`,
  `pending_unpair`, `released_none`, `released_at`, `released_view`,
  `released_objective`, `released_pair`, `released_unpair`, `share`,
  `unshare`, `split_seen`, `join_seen`, `whole_seen`, `wrote_last`,
  `turn_last` of `atomic.lus`; `make`, `cut`, `join`, `valid`, `update`,
  `forget` of `ghost.lus`; `new` of `prophecy.lus`; `as_bytes`, `as_value`, `as_uninit`
  of `bytes.lus`.
- Functions that only the checker runs, since their result is `const`:
  `static`, `checker_heap`, `close_checker_heap` of `memory.lus`. A call of
  `static` leaves a data symbol that holds the value the cell starts with.
- Types and values with no bytes: `NoSize`, `Splits`, `Objective` of
  `prelude.lus`; `Part`, `PartLe`, `PartLt`, `Access`, `Frozen`, `Shell`,
  `Region`, `heap`, `libc`, `Heap`, `Alloc`, `Exposed` of `memory.lus`; `Device` of `device.lus`; `Host` of `effects.lus`; `Trade`
  of `trade.lus`; `Name`, `Own` of `ghost.lus`; `Prophecy` of
  `prophecy.lus`; `ThreadId`,
  `first`, `Invariant`, `Stake`, `Permanent`, `RootMask`, `Mask`, `Above`,
  `Opened` of `invariant.lus`; `View`, `none`, `ViewLe`, `In`, `Acquires`,
  `Releases`, `At`, `Pending`, `Released`, `Write`, `Cell`, `Seen`, `Turn`,
  `Wrote` of `atomic.lus`; `Valid` of `bytes.lus`.

`ord.lus`, `prelude.lus`, `trade.lus`, `ghost.lus`, `invariant.lus`,
`mutex.lus`, `arc.lus` and `dlist.lus` declare no function that runs, and the
last three declare nothing at all: the count of handles of `arc.lus` is a
definition over `Own` of `ghost.lus`. What `mutex.lus`, `arc.lus` and
`dlist.lus` run is the instructions of `atomic.lus` and of `memory.lus` that
their definitions call.
