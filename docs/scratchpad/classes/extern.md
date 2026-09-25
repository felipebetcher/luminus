# One word for what has no body

## The decision

`axiom` goes. `extern name: T;` declares a name with a type and no body, and
the type says what exists when the program runs. The tables below name
`memory.lus` as it was: read `Block`, `CellPerm` and `ArrayPerm` as gone
into `Ptr(T, id)`, and `split` and `join` as `cells.md` C7 has them.

- a `function` is a call or an instruction;
- a `0 function` produces no code;
- a type in the backend's table has that layout;
- any other type has no size.

Today (`lang.md` 2.2) two words carry that: `extern` for what exists at
runtime, `axiom` for what exists for the checker only. The text says the
types cannot tell them apart: `flush(host)` and `open_heap(host)` have
the same signature, and `u64` and `Heap` are both `Type`. With marks on
types (`marks.md`) the first pair is told apart by the class of the
function type, and the second by the backend's table, which is where the
layout of `u64` already comes from.

This depends on `marks.md`: a mark is a prefix of a type expression, and
the class of a function type is `0` when its result is of class `0` or is
`Type`, `1` otherwise, unless written.

## Rules

### E1. `0 function` is a function with no code

A function type marked `0` is not in the program that runs. A declaration
of that type produces nothing, is never a symbol, and is never an
instruction. It may be called in runtime code only when every runtime
binder and the result have no size (section 3.3), and then the call is
nothing: the arguments are counted at their classes, tokens move, and no
instruction is emitted. `open_heap` reads a `Host` and returns a `Heap`
this way: a lend of a type with no size has none (`lends.md` L2).

When a runtime binder or the result has a size, the function can only be
mentioned in erased positions, as a lemma or a specification function. A
call in runtime code is LUS4002, as for any erased definition.

A `0 function` used as a value in a runtime position is an error: it has no
address. In an erased position it is allowed, which is how `flat` is passed
to `pool.new`.

### E2. `function` is a symbol or an instruction

A declaration of a function type not marked `0` exists at runtime. The
backend's table says whether it is an instruction (`add_u64`); otherwise it
is an external symbol with the C calling convention, as in section 5 today.
Its C prototype has its runtime binders that have a size; tokens, lends of
tokens and erased binders are absent, and the C type of a lend or a `Ptr`
is `cells.md` C9's: `extern fill: function (n: u64, buf: mut [u64;
nat(n)], value: u64);` is `void fill(size_t, uint64_t *, uint64_t)`, so a
C function that writes through a pointer has a true prototype. One symbol
has one C type (LUS6006). A `0 function` is not a symbol and is exempt,
and so is an instruction of the backend's table, lowered per `T` as
`split` and `alloc_array` are.

### E3. A declared type is in the table or has no size

`extern u64: * Type`, `extern Ptr: function (T: 1 Type) -> * Type` and
`extern Str: * Type` get their layout from the backend. Every other
declared type has no size: `Heap`, `Host`, `Block`, `CellPerm`,
`ArrayPerm`, `Pools`, `Share`, `Opened` at `1 Type`, `Region` and `NoSize`
at `0`. A token and an opaque C type are the same thing: a type the checker
knows nothing about and none of whose bytes the program handles.

A type with a size is defined, not declared. Its layout is the C struct of
the target (section 5), so a C struct that crosses by value is a `type` with
the same fields in the same order, with a private constructor when it is a
resource:

```
pub Mutex = 1 type Mutex { mutex(word: u64, owner: u64, waiters: Ptr(Node)); };
pub extern mutex_new: function (host: Host) -> tuple (host: Host, m: Mutex);
```

An opaque C type is held behind a `Ptr`: `extern Handle: 1 Type` and
`Ptr(Handle)`, with the C side owning the memory. Declaring a real
`function` that returns an opaque type by value is a false prototype, of the
same kind as declaring `puts` without `text`. Every `extern` is the trust
boundary, and the prototype is part of what it asserts.

Today an `extern` type the backend does not know is an error (rationale 5).
That error caught one form of the false prototype and nothing else, and
made every token need a second word.

One declared type is neither a layout nor a token: `Str`, the bytes of a
string, ending in a zero byte. It has no size of its own, so it is never
a local or a field and is held behind `ref` or `Ptr`: `ref Str` is
`const char *`, `Ptr(Str, libc)` is what `strdup` returns and `free`
takes back. A string literal is a `ref Str` of class `*` that never dies,
static data (`lends.md` L8), so `puts(ref host, "hello")` takes `text:
ref Str`. Today `Str` is the address itself, a `*` word, which cannot say
who frees a string; the bytes can.

### E4. Declared values

`extern UART0: Ptr(u64, static);` is a symbol: a value with a size, of
class `*` (`cells.md` C5). A declared value of class `1`, `extern token:
Heap;`, is an error: it would be a token from nothing (4.2), and so would
a defined one (`const.md` K7). A declared value of class `0` is a ghost
constant: `extern heap: Region;`, the identity of the `malloc` allocator.

### E5. What does not change

- A declared type is not an inductive type with no constructors: a `match`
  on one is an error (2.2).
- A declaration whose result is `Empty` is always false (2.2).
- LUS6001 keeps its meaning with the new words: a `0 function` whose result
  is of class `1` or `*` was written to run, so a runtime binder of it with
  a size is an error at the declaration. `clear_cell` without `ptr: 0 Ptr(T)`
  is that error.
- The three sources of proofs that were axioms (section 3) are declarations
  whose type is a proposition. `u64_bound` and `nat_inj` stay as they are,
  spelled `extern`.

## The library, checked case by case

All 33 `axiom` of `std/`:

**Run without code, `0 function`, 16.** Their runtime binders have no size
once the `0` marks of `marks.md` are in place.

| Declaration | What it needs besides `0 function` |
|---|---|
| `open_heap`, `close_heap`, `open_pools`, `close_pools` | nothing: tokens only |
| `pool.new`, `pool.open`, `issue`, `close`, `dissolve` | nothing: `content: R(n)` is proved to have no size by `flat`, as today |
| `clear_cell` | `ptr: 0 Ptr(T)`, `stored: 0 T` |
| `split`, `join` | `base: 0 Ptr(T)`, `split_at: 0 u64` |
| `as_cell`, `as_array` | `ptr: 0 Ptr(T)` |
| `halve`, `rejoin` | `base: 0 Ptr(T)` |

**Propositions, 3.** `u64_bound`, `nat_inj`, `block_not_null`. The result
is of class `0`, the function type is `0` without a mark, nothing is
written.

**Specification, 2.** `nat: function (x: u64) -> Nat` has a `0` result and
is `0` by R1. `NoSize: function (T: Type) -> 0 Type` writes its class,
because a stuck application of a former is `1` unless the former says
otherwise (`marks.md` R1): `chain_flat: NoSize(...) = _;` is a binding
with no use.

**Types, 9.** `Host`, `Heap`, `Block`, `CellPerm`, `ArrayPerm`, `Pools`,
`Share`, `Opened` become `extern ...: 1 Type` or `-> 1 Type`. `Region`
becomes `extern Region: 0 Type`. None is in the table, so none has a size.

**Removed, 3.** `Copy`, `copy_u64`, `copy_ptr`, by `marks.md`.

## Cases at the edge

- `extern f: 0 function (x: u64) -> u64`: a specification function over
  machine integers. Erased positions only. Same as an unmarked axiom today.
- `extern flush: 0 function (host: Host) -> Host` by mistake: the effect
  is lost in silence. `axiom flush` does the same today. No regression.
- `extern open_heap: function (...)` with the `0` forgotten: a call to a
  symbol `open_heap` that nothing defines. A link error, loud.
- A `0 function`, declared or defined, is never a C symbol; a `pub`
  definition of the root module that is not one is (section 5).
- The frozen reader of 4.6 is not a declared type: it is `ref const e`
  (`lends.md` L8), so no declared type of class `*` lacks a size, and the
  table never has to know one.

## Examples

Before:

```
pub axiom Heap: Type;
pub axiom open_heap: function (1 host: Host) -> tuple (1 host: Host, 1 heap: Heap);
pub extern flush: function (1 host: Host) -> Host;
pub axiom clear_cell: function (T: Type, ptr: Ptr(T), stored: T, 1 perm: CellPerm(T, ptr, init(stored), whole), copy: Copy(T))
    -> CellPerm(T, ptr, uninit, whole);
pub axiom nat_inj: function (a: u64, b: u64, same: Eq(Nat, nat(a), nat(b))) -> Eq(u64, a, b);
pub axiom Region: Type;
```

After:

```
pub extern Heap: 1 Type;
pub extern open_heap: 0 function (host: Host) -> tuple (host: Host, heap: Heap);
pub extern flush: function (host: Host) -> Host;
pub extern clear_cell: 0 function (T: * Type, ptr: 0 Ptr(T), stored: 0 T, perm: CellPerm(T, ptr, init(stored), whole))
    -> CellPerm(T, ptr, uninit, whole);
pub extern nat_inj: function (a: u64, b: u64, same: Eq(Nat, nat(a), nat(b))) -> Eq(u64, a, b);
pub extern Region: 0 Type;
```

`open_heap` and `flush` now differ in the one place that matters, and it is
in the source.

## What each document has to do

`lang.md`:

- 0: "`axiom name: T;` is something only the checker sees" and "the
  `extern` and `axiom` declarations are the trust boundary" lose the word.
- 1.2: the "mention of an erased definition or of an axiom" error names a
  `0 function`.
- 2.1: `axiom` leaves the grammar and the reserved words.
- 2.2: the two words become one; the four bullets of the decision replace
  the two bullets of today. E3 and E4 are new text. E5 keeps its sentences.
- 2.4: "a declared former (`extern` or `axiom`)" loses the word.
- 3: "an `axiom` whose type is a proposition" becomes "a declaration whose
  type is a proposition".
- 3.3: "a type declared with `axiom` has no size, and a type declared with
  `extern` has one" becomes E3; the `NoSize` hypothesis text and the
  cycle text lose the word.
- 4.1, 4.2, 4.6: the words only.
- 5: a `0 function` is never a symbol; exempt from LUS6006; a `pub`
  definition of the root module is a symbol; "an `axiom` produces nothing"
  becomes "a `0 function` produces nothing".
- 6: "All of it is `extern` and `axiom` declarations" loses the word.
- 8: LUS6001 reworded as in E5; LUS2013 and LUS4002 lose the word.

`rationale.md`:

- 2.2: why one word: the type now says what the word said, except the size
  of a declared type, which is the table's and always was. Record what was
  rejected: `def` as a third word; `0 def` with the mark on the keyword,
  which would give `0` a meaning other than "not in the running program";
  keeping `axiom` for types only.
- 5: replace "an `extern` type the backend does not know has no layout" by
  E3, with the false-prototype argument; `Str` as the bytes.
- 0, 6, 8: the word only.

`CLAUDE.md`: "`extern` and `axiom` are the only trust boundary" becomes
"`extern` is the only trust boundary". `README.md` where it names `axiom`.

`std/`: every `axiom` becomes `extern`; the 16 of the first table get
`0 function`; the head comments of `memory.lus`, `pool.lus`,
`prelude.lus` and `machine.lus` lose the word; `Str` and `puts` as E3. `compiler/`: the parser drops `axiom`; the checker reads
"produces code" from the class of the function type and "has a size" from
the table.

## Open

- Nothing. `axiom` does not stay a reserved word: it is a name like any
  other, and `axiom x: T;` is the parse error it is. A message for the old
  spelling was considered and dropped; the reserved words are the words of
  the language, not of its history.
