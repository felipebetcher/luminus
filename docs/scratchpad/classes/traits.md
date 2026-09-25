# Traits: a record, an instance, and a call that says which

Depends on `calls.md` (a written default), `labels.md` (a named field of
class `0` is left out and found by the checker), `marks.md` (a function
type is `*`), `const.md` (a key), `lends.md` (`ref` and `mut` on the
type), `cells.md` (`Ptr(T, id)`) and `match.md` (`.Ctor`). Section 3 of
`lang.md` as it is: a function-typed hole to a goal form is decided under
its parameters. Which spelling the examples use is in the README.

## Decision

- A trait is a `type` with one constructor, over the type it constrains.
  Its relations and laws are fields of class `0`, left out and found; its
  operations are fields of function type, `*` by `marks.md` R1; a type it
  fixes, an allocator's `State`, is a field of type `Type`.
- An instance is a value of it, a definition of a module:
  `pub u64: Ord(u64) = .Ord(lt = lt_u64, eq = eq_u64);` in `ord.lus`,
  used as `ord.u64`. The fields the instance leaves out are found by the
  checker.
- A constrained function takes the instance as a key (`const.md` K6),
  `ord: const Ord(T)`, and a call passes it, left out and found or
  `ord = ord.u64`. The definition is compiled once per instance, and
  inside it every call through a field is direct.
- There is no instance search, and no `T: Ord` as a spelling of
  `T: Type, ord: const Ord(T)`.
- A function of a trait is a function of the module that takes the
  instance: `max(ord, a, b)`, written once for every instance.
- A type may fix an instance as an erased parameter with a default:
  `Vec(T, items, id: Region, A: Allocator(id) = allocator.malloc)`. The
  instance is then in the type, for good, and costs nothing.
- A trait whose operations hand out values tied to the instance,
  `Allocator`, is indexed by an erased identity, `Allocator(id: Region)`,
  and the values carry the identity, `Ptr(X, id)`.

## Why

`Copy(T)` was already this, in its smallest form: a type with no
operations, "instantiated only by the library", and 4.3 says "it is not a
type class; the checker never searches for it". Coq, Agda and Lean define
a class as a record and an instance as a value; what they add is the
search, which 2.1 leaves out for the reason `rationale.md` 2.14 gives
against `for`: a `next` that nobody wrote down.

What no search buys is real. There is no coherence rule and no orphan
rule: two instances of `Ord(u64)` may coexist, and the call says which one
runs. An instance lives where its author wants, in the trait's module as
`ord.u64` or in the type's as `point.ord`. A trait's operations are
reached through the value, so `ord.lt` and `partial.lt` never collide, and
the question Rust answers with `<T as Trait>::f` does not arise. The price
is one argument per constraint per call, and it is written where it runs.

The defaults are what make an instance short. `less` is solved from the
type of `lt_u64` by pattern unification, an unknown applied to two bound
variables; `trans` and `total` are holes of function type to `Lt` and are
decided by 3.1 under their parameters (section 3). An instance for a type
whose order is not arithmetic gives them by name.

**Why the instance is a key.** A field of function type is a code address
(section 5), and a call through it is indirect "unless the optimizer sees
the target", which the language does not promise. Rust promises a direct
call by monomorphizing on the `impl`. Here the parameter says it: `ord:
const Ord(T)` is a key of `const.md` K6, so the instance is closed at the
call, the definition is compiled once per instance, the fields are
immediates and every `ord.lt` is `lt_u64`. Without `const`, `ord: Ord(T)`
is a runtime record of addresses and a call through it is indirect, which
is what an instance chosen at runtime is; the signature says which. The
first version of this file made the direct call a rule on the argument,
"a named definition gives the callee an instance of its own": decided at
the call site, not in the signature, which `const.md` rejected for keys
in so many words. An `Allocator` is always a key, because `A.State` is
the type of a runtime binder and needs a layout, which only a key gives.

**Why the identity is an index.** `alloc` hands out a `Ptr` that only the
same instance's `free` takes back, so the `Ptr` has to name the instance.
A field's type cannot mention the record value being built: a `type` is a
telescope over its fields (2.4), and `self` names a function or a loop
(`recursion.md` S1), not a value. So the trait is indexed by an erased
identity, `Allocator(id: Region)`, its fields name `id`, and `Ptr(X, id)`
carries it. `Region` is the one erased identity type of the library, the
`0 Type` that `pool.lus` already declares and that moves to
`memory.lus`: nobody constructs one, it comes fresh from an extern or as
a declared constant, so two local allocators never unify; `malloc` is
`Allocator(heap)` with `heap` a declared ghost constant (`extern.md`
E4). The README's rejection of "allocators by region index alone" does
not reach this: the code is `A: Allocator(id)`, tied to the index, and
only an `A` at `id` frees a `Ptr(X, id)`. Two instances at one identity
are their author's, at the trust boundary.

**Why an arena is not an instance.** An arena is a block asked for once
and given back once, whose pieces are never freed one by one. Pieces as
`Ptr`s would be `1` values with no consumer, so the program could not
type, or a `close` that ignored them would free under live pieces. So an
arena hands out lends: `alloc(mut arena) -> Option(mut T)` is a `mut` on
a cell of its block, which dies at its last mention, and `close(arena)`
is `free` of the block, which `lends.md` L5 refuses while a piece is
alive and C1 refuses while a piece holds a `1`. Nothing new, and nothing
of it in the trait (`cells.md` C6). The alternative, an arena with a
`free` that keeps returned pieces in a list and joins them at `close`,
is a real allocator with a free list, an instance like any, and pays in
runtime for what an arena exists to avoid; `bumpalo` in Rust made the
same choice and takes only types with no destructor, which is "only `*`"
here.

## Rules

### T1. The trait

```
pub Ord = * type (T: Type) {
    Ord(
        less: function (a: T, b: T) -> Type,
        lt: function (a: T, b: T) -> Dec(less(a, b)),
        eq: function (a: T, b: T) -> Dec(Eq(T, a, b)),
        trans: function (a: T, b: T, c: T, ab: less(a, b), bc: less(b, c)) -> less(a, c),
        total: function (a: T, b: T, no_lt: Not(less(a, b)), no_eq: Not(Eq(T, a, b))) -> less(b, a),
    ),
};
```

A record, as any other: one constructor, a telescope, a later field
mentions an earlier one bare. `less`, `trans` and `total` are `0`, since
their results are; `lt` and `eq` are `*`, since a function type is
(`marks.md` R1); so `Ord` is `*` by its fields, and `* type` says so
(R2). At runtime it is its runtime fields, two code addresses. `Copy` is
gone with `marks.md`; a trait with no operations is a `0 type` with the
laws as fields.

### T2. The instance

```
// ord.lus
pub u64: Ord(u64) = .Ord(lt = lt_u64, eq = eq_u64);
pub str: Ord(Str) = .Ord(lt = lt_str, eq = eq_str, less = StrLess, trans = str_lt_trans, total = str_lt_total);
```

`Ord(T)` is a runtime type, its operations are functions, so the
constructor names its fields (`labels.md` N3); the erased fields the
instance leaves out are found, by unification first and by 3.1 to 3.3
next (`labels.md` N6), and given by name when that fails. An instance is a
definition like any other, used as `ord.u64` through its module,
`ord = std.ord;`. Two instances of one type are two values.

### T3. The use

```
pub binary_search = function (T: * Type, items: List(T), id: Region, A: Allocator(id), vector: ref Vec(T, items, id, A), key: T, ord: const Ord(T), sorted: Sorted(T, ord.less, items))
    -> Found(T, items, key) {
    ...
    match ord.eq(a = found, b = key) {
        .Yes(same) { .Some((mid, holds(trans(sym(found_eq), same)))) }
        .No(_) {
            match ord.lt(a = key, b = found) {
                .Yes(_) { self(lower, mid) }
                .No(_) { self(mid + 1, upper, upper_ok) }
            }
        }
    }
};

found = vec.binary_search(ref numbers, key, ord = ord.u64, sorted = numbers_sorted);
```

`ord: const Ord(T)` is the constraint, and `ord.lt(a = key, b = found)` is
a field of function type applied, as `fuel.below(p)` is today (2.10); the
binder names of the field's type are what the call writes (`labels.md`
N7), so a trait's binder names are its API, and `ord.lus` picks them
short. A proof parameter may mention the instance's relation, `Sorted(T,
ord.less, items)`, which is more than `T: Ord` can say; `Sorted` is no
goal form, so the call writes it. `T` is `* Type`: `key` is read on every
turn of the loop. The instance is a key: left out and found from the
expected type or from another argument's type, or written `ord =
ord.u64`; a term that is not closed is K6's error, "`ord` is a key: give
it an instance".

### T4. Functions of a trait

```
// ord.lus
pub max = function (T: Type, ord: const Ord(T), a: T, b: T) -> T {
    match ord.lt(a, b) {
        .Yes(_) { b }
        .No(_) { a }
    }
};

biggest = ord.max(ord = ord.u64, a = x, b = y);
biggest = max(ord = order, a = x, b = y);   // inside a function with `order: const Ord(T)`, after `max = std.ord.max;`
```

A function of the module that takes the instance. It is Rust's provided
method, written once, and it needs no search because the instance is an
argument. A key passed on is closed inside the instance, so `max` is
compiled per instance through `binary_search` as `A.resize` is through
`grow` (K6). A parameter named `ord` hides the definition `ord = std.ord;`
inside its function, as any local hides a top-level name (`modules.md`
M2); the constrained function names it `order`, or binds what it needs,
`max = std.ord.max;`.

### T5. A trait with a type in it: `Allocator`

```
// memory.lus, with cells.md; Region, Allocator, Ptr and malloc in one file, in this order
pub extern Region: 0 Type;
pub extern heap: Region;                                   // the identity of malloc, a ghost constant

pub Allocator = * type (id: Region) {
    Allocator(
        State: Type,
        alloc: function (X: 1 Type, state: mut State) -> Option((p: Ptr(X, id), empty: Eq(p.val, .Uninit))),
        alloc_array: function (T: 1 Type, state: mut State, count: u64)
            -> Option((p: Ptr([T; nat(count)], id), fresh: Eq(p.val, [.Uninit; nat(count)]))),
        resize: function (T: 1 Type, n: Nat, state: mut State, buf: Ptr([T; n], id), count: u64, spare: Eq(drop(nat(count), buf.val), [.Uninit; sub(n, nat(count))]))
            -> Result((p: Ptr([T; nat(count)], id), kept: Eq(p.val, append(take(nat(count), buf.val), [.Uninit; sub(nat(count), n)]))), Ptr([T; n], id)),
        free: function (X: 1 Type, state: mut State, ptr: Ptr(X, id), empty: Eq(ptr.val, .Uninit)),
    ),
};

pub malloc: Allocator(heap) = .Allocator(alloc = alloc, alloc_array = alloc_array, resize = resize_array, free = free);
```

`malloc` is the one instance of the library. `libc` and `files` are
identities with a `free` and nothing else, `free_libc` and `fclose`, and
are not instances: nothing allocates "in libc" from Luminus, and an
`alloc` that always returned `.None` would be a lie. `static` and
`stack` are identities with nothing. An arena is a type of the program,
not an instance (Why). A local allocator that is an instance, a pool
with a free list, is `pool.allocator(region): Allocator(region)`, written
by its author.

`State` is a field of type `Type`: erased, as every type is, found from
the type of `alloc` (`labels.md` N6). `alloc` and `alloc_array` hand out
a `Ptr(X, id)`, `.Uninit` inside, and the `Eq` on `p.val` says so in the
type, as section 0 asks of an `extern`; `cells.md` C6 has the content
rules and the reading of `.Uninit` for a `*` cell. The `Ptr` says which
allocator gave it, so only an `Allocator(id)` takes it back, and a `Ptr`
of a local allocator is another type than a `Ptr` of the heap (`cells.md`
C5).
There is no `Block` and no receipt type: the `Ptr` is the receipt, and it
is `1`. `resize` grows or shrinks in place and gives the same `Ptr` back
when it cannot, as Zig's `resize` does; Rust's `grow` may move the block,
which is what `grow` in `vec.lus` does by hand when `resize` says no.
Without it a `Vec` would allocate, move and free on every growth.

The state is `mut State`: `made = alloc(mut heap, X = u64);`, the write
said at the call and nothing rebound (`lends.md`). For `malloc` the state
is `Heap`, a token with no content, and a lend of it has no size
(`lends.md` L2). For a pool it is the pool's free list, written in
place. Rust's `Allocator` takes `&self` and mutates through `Cell` and
atomics; Zig's takes a `*anyopaque` to one struct whose type never
changes. Both hide the change; here it is written where it happens, and
the type is still one `State` for every collection the instance serves.

An instance gets memory from a cell it owns, by `split` and `join`, which
is checked, or from an `extern`, `mmap` or a C allocator, which is that
instance's trust boundary and nothing else's. `alloca` is not an
instance: its cells are not freed and it cannot fail, so it is a
standalone extern, C99's variable-length array, in `cells.md` C6.

```
// vec.lus
pub Vec = type (T: 1 Type, items: List(T), id: Region, A: Allocator(id) = allocator.malloc) {
    Vec(
        len: u64,
        cap: u64,
        buf: Ptr([T; nat(cap)], id),
        len_ok: Eq(Nat, nat(len), length(items)),
        cap_ok: Le(nat(len), nat(cap)),
        buf_ok: Eq(buf.val, append(items, [.Uninit; sub(nat(cap), nat(len))])),
    ),
};

pub new = function (T: 1 Type, id: Region, A: const Allocator(id) = allocator.malloc, state: mut A.State, cap: u64)
    -> Option(Vec(T, nil, id, A)) { ... };
pub grow = function (T: 1 Type, items: List(T), id: Region, A: const Allocator(id), state: mut A.State, vector: mut Vec(T, items, id, A))
    -> Option(Lt(nat(vector.len), nat(vector.cap))) { ... };
pub push = function (T: 1 Type, items: List(T), id: Region, A: const Allocator(id), vector: mut Vec(T, items, id, A) -> Vec(T, snoc(items, item), id, A), item: T, room: Lt(nat(vector.len), nat(vector.cap))) { ... };

made = vec.new(mut heap, cap = 16, T = u64);                              // A = allocator.malloc, id = heap, by default
scratch = vec.new(mut state, cap = 16, T = u64, A = pool.allocator(region));  // a local allocator of the program
```

`A` has a default in the type: the allocator of a `Vec` is in its type and
takes no word, and a `Vec` of a local allocator is another type than a
`Vec` of the heap, by its `id`. `id` is implicit everywhere, found from
`A`'s type (`labels.md` N4); `A.State = Heap` does not determine `A`, so
`A` is the default or is given by name. `pool.allocator(region)` is
closed when `region` is erased (`const.md` K2), so it is a key value: a
record of lambdas with `0` captures, which section 5 makes code
addresses. A `Vec` needs `resize` and `free`, so it never lives in an
arena; a fixed buffer lent by an arena is another type, which says what
its memory allows. `Heap`
is the `State` of `malloc`, a token with no index, as today. `grow` says
in its `mut` what it does not change, the `items`, and gives the proof of
room as its result; `push` says in its `mut` what it does change.

### T6. Fix or constrain

Bodies that differ only in the operations take the trait: one body, the
instance at the call. Bodies that differ are two definitions, `sum_u64`
and `sum_u32`, with nothing at the call. Integers are a third case, in the
README: with `Int(w)`, one `sum` for every width, and the operations are
the instructions generic in `w`.

## Before and after

```
// binary_search.lus, today: u64 only, the operators of machine.lus
pub binary_search = function (items: List(u64), 1 vector: Vec(u64, items), * key: u64)
    -> tuple (1 found: Found(items, key), 1 vector: Vec(u64, items)) { ... match found == key { ... } };

// with the trait: any T with an Ord, the same body, the same code at u64: T3
```

## What is in the library

| what changes                                   | where                              | how many |
|------------------------------------------------|------------------------------------|----------|
| `Ord`, with `ord.u64`                          | a new `ord.lus`                    | 1 type, 1 instance |
| `Region`, `Allocator`, `Ptr`, `heap`, `malloc`; the identities `libc`, `files`, `static`, `stack` with `free_libc`, `fclose`, `alloca` | `memory.lus`, in that order; `Region` leaves `pool.lus` | 1 type, 1 instance, 5 ghost constants |
| `Vec`, `Stack`, `Rc` take `id: Region, A: Allocator(id) = allocator.malloc` | `vec.lus`, `chain.lus`, `rc.lus`   | 3 types, every function of them |
| `binary_search` generic, `Found`, `Holds`, `Sorted` `pub` | `examples/`             | 1        |

## What each document does

- `lang.md` 2.4 or 4.3: the pattern, in place of `Copy`: a trait is a
  record, an instance is a value, a call passes it as a key; T4; a type
  fixing an instance as an erased parameter with a default, T5; the
  identity index.
- `lang.md` 2.3: an instance parameter is a key, with `const.md` K6.
- `lang.md` 5: the sentence "the optimizer makes it direct ... the
  language does not promise it" gains "except through a key, where the
  call is direct".
- `lang.md` 4.2: `Heap` is the state of one allocator; a `Ptr(T, id)` is
  the allocator's receipt.
- `rationale.md` 4.3: no search, and what that removes; rejected: `T: Ord`
  as sugar, instances found by name convention, the allocator as a
  runtime value (Zig), which lets a block be freed in the wrong allocator,
  the direct call as a rule on the argument, and `Ptr(X, self)` with the
  instance as its own index.
- `std/`, `examples/`: the table.
- Compiler: the checker treats a `const` instance as K6 says; the layout
  of `A.State` per instance.

## Open

- Nothing. The `close` of an arena and the name of the identity were open
  and are decided: an arena hands out lends and is not an instance (Why),
  and `Region` is the one identity type, in `memory.lus`.
