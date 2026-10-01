# The externs that run

Every `extern` of `lib/std/{prelude,machine,memory,effects,ord,trade}.lus` that is
in the program. A row has the binders in the program, in the order of the
declaration, each with its type, and what the call gives back in the program.
A binder declared `tracked` or `0` is not in a row: it is not passed. A field
of a result declared `tracked` or `0` is not in a row either.

`T` is a type argument. It is not passed: the instruction is lowered after
monomorphization, and uses the layout of `T`. `n` is erased.

## Declared types in the program

| Type | File | Class | Layout |
|---|---|---|---|
| `u64` | `machine.lus` | `*` | eight bytes |
| `Ref(T)` | `memory.lus` | `*` | one word, never zero, whatever `T` is |
| `Array(T, n)` | `prelude.lus` | `1`, and the class of `T` by a rule of the checker | `n` times the layout of `T`, at the alignment of `T` |
| `Str` | `effects.lus` | `*` | no size of its own: held behind a `Ref`, and `Ref(Str)` is `char *` |

## `machine.lus`

| Extern | Binders in the program | Gives back in the program | What runs |
|---|---|---|---|
| `lt_u64` | `a: u64`, `b: u64` | `Dec(Lt(nat(a), nat(b)))`: one tag | an unsigned compare |
| `eq_u64` | `a: u64`, `b: u64` | `Dec(Eq(a, b))`: one tag | a compare |
| `succ_u64` | `x: u64` | `y: u64` | an add of 1 |
| `sub_u64` | `a: u64`, `b: u64` | `diff: u64` | a subtract |
| `half_u64` | `x: u64` | `h: u64` | a shift right by 1 |
| `add_u64` | `a: u64`, `b: u64` | `sum: u64` | an add |
| `add_u64_checked` | `a: u64`, `b: u64` | `Result((sum: u64), _)`: a tag, and `sum: u64` under `.Ok`; `.Error` holds nothing in the program | an add with its overflow flag |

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

## `effects.lus`

| Extern | Binders in the program | Gives back in the program | What runs |
|---|---|---|---|
| `puts` | `text: Ref(Str)` | nothing | a call to C's `puts` |
| `exit` | `status: u64` | nothing | a call to C's `exit` |

## Externs with no row

- Erased functions: `depth` of `prelude.lus`; `nat`, `u64_bound`, `nat_inj`
  of `machine.lus`; `part_sum`, `part_half`, `part_of`, `array_len`,
  `at_cell`, `at_offset`, `offset_of_offset`, `cell_of_offset`,
  `offset_whole`, `size` of `memory.lus`.
- Tracked functions: `leak`, `split_alloc`, `join_alloc`, `forget`,
  `forget_at`, `spread`, `gather`, `split_part`, `join_part`, `cut`, `mend`,
  `as_cell`, `as_array`, `freeze`, `thaw`, `bounded`, `apart`,
  `apart_ranges`, `agree`, `below_frozen` of `memory.lus`; `open_heap`,
  `close_heap` of `effects.lus`; `make`, `use` of `trade.lus`.
- Functions that only the checker runs, since their result is `const`:
  `checker_heap`, `close_checker_heap` of `memory.lus`.
- Types and values with no bytes: `NoSize`, `Splits` of `prelude.lus`; `Part`,
  `PartLe`, `PartLt`, `Access`, `Frozen`, `Shell`, `Region`, `heap`, `libc`,
  `Heap`, `Alloc` of `memory.lus`; `Host` of `effects.lus`; `Trade` of
  `trade.lus`.

`ord.lus`, `prelude.lus` and `trade.lus` declare no function that runs.
