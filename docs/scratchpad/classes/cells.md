# Cells: a variable is memory with a content

Depends on `marks.md` (class by type), `labels.md` (a runtime callee
names its runtime binders), `tuples.md` (`(a: T, b: U(a))`), `match.md`
(`.Ctor`), `blocks.md`, `const.md` (`const e`), `traits.md` (`Allocator`
indexed by an identity) and `lends.md`, which is rewritten with this file
and gives `ref` and `mut` their meaning. Older files use the spelling of
`memory.lus`; the README says how to read them.

## Decision

- **Every binder of a type with a size is a cell.** Its content is a
  value of that type, or `.Uninit`. Reading a `*` copies and leaves the
  content. Reading a `1` moves it out and leaves `.Uninit`. `x = e;`
  writes. A local dies at `}`, where its content has to be `.Uninit` or
  of class `*` (C1).
- **The content is hidden.** The checker keeps, for every cell, a value
  of `Cell(T)`, `Uninit | Init(value)`. `.Init` is never written and
  never printed; `.Uninit` is the only word the program writes (C1, C3).
- **Paths are two steps**, `x.f` and `x[i]`; a `Ptr` has one field,
  `val`, the cell it points to, and one level of it is implied under
  `.f` and `[i]` (C2).
- **A write to a path leaves the whole well typed** (C2).
- **Four ways to hold a `T`, one verb each**: `x: T`, `p: Ptr(T, id)`,
  `r: ref T`, `m: mut T -> U`. `ref` and `mut` are `lends.md`'s; `Ptr` is
  a former of the library that the checker and the backend know, as `u64`
  is.
- **`[T; n]`** is `n` values of `T` side by side (C3). **`x[i]`** reads or
  writes cell `i` (C2). **One normalization step** decides the content at
  an index (C4).
- **Memory comes from an allocator and goes back to it.** `Ptr(T, id)`
  names the allocator by its identity, an erased index (`traits.md` T5);
  the right to free is the `Ptr` itself, which is `1`; a piece from
  `split` says its offset and its allocation's length, and only `join`
  takes it back (C5, C7). There is no `Block`.
- **The contents that an extern needs and leaves are in its type**, as
  `Eq` on paths (C6, C7): section 0 says the type is what the checker
  assumes.
- **`Option(Ptr(T, id))` is one word** (C5). **Every change is written
  where it happens**: `x = e`, `p[i] = e`, `f(mut x)` (`lends.md`).

## Why

**What was wrong.** Reading one element of a `Vec` was nine calls that
thread a permission by hand around one load; the permission and the
address were two variables for one thing, and the content of the memory
a third, in the type of the second.

**Value against place.** Where a value lives is the backend's. What the
checker needs is not where but *which*: two `u64` that are 7 are one
value, and two cells that hold 7 are two cells. The checker needs the
identity of a cell in four places: `join` has to know that `right`
starts where `left` ends, and in the same allocation; `free` has to know
the `Ptr` is over *this* allocation, from *this* allocator; a reader has
to know which cell it reads, so that the cell stays read-only while the
reader lives; a linked structure stores an address as data. Everything
else, read, write, path, pass, return, is about content. So a value of
type `T` is content, `Ptr(T, id)` is content held by an address, and
`ref T` and `mut T` are content held by an address for a while. The
variable names the identity; the program writes `join(left, right)` and
`free(mut state, p)` and never an address. This is `pts_to r v` of Pulse
and `PointsTo` of Verus with the assertion folded into the variable, and
`T @ l` of ATS with the `l` implicit.

**The two bookkeepings are one.** A `1` local is used exactly once; a
cell is emptied before it dies. "Used once" is "moved out", "may be used
any number of times" is "reading a `*` leaves it full", "never used" is
"still full at `}`". Rust's MIR calls a moved-out variable
*uninitialized*, and so does this file. 1.1 keeps its three classes and
gains their reading as states of a content; 2.10 stops saying its rule
twice, once for `v.field` and once for `perm.field`.

**Why the content is in the value and not the type.** `x: u64 = 7` is
what a local already is: a type and a value, the value transparent to
the checker. A cell of the heap is the same with `.Uninit` as a possible
value. At a boundary, a parameter, a field, a loop state, the value is
not known and a fact says it, `buf_ok: Eq(buf.val, append(items,
[.Uninit; spare]))`, as every other value is spoken of. Writing the
content as the type read as a singleton type; a former `X @ p` asked a
word nobody needed to see.

**Why `Cell` is the hidden sum and `Ptr` the pointer.** `Cell(T)` names
the state of a cell of `T`, which is what Verus calls `MemContents<T>`,
with the same two constructors `Uninit` and `Init(v)`, and what CompCert
keeps in `mem_contents`. Nobody writes it, so its name is for messages
and lemmas. `Ptr` is `memory.lus`'s word, with the permission now inside
it.

**Why the pointee is a field.** Every language has a step for "the cell
this points to". A coercion, "`p` is its content where a `T` is
expected", has no answer for `Ptr(Ptr(T))`: `pp` where a `Ptr(T)` is
expected is the word or the content, and nothing says which. A named
field has the precedent of OCaml, whose `ref` is literally `{ mutable
contents }` with `!r` as sugar, of Swift's `pointee`, of Ada's `.all`
and of Kotlin/Native's `pointed`, and it adds no syntax: `pp.val.val` is
two field steps. A postfix operator, Zig's `.*`, was rejected because `*`
is the mark of the copyable class. A prefix `*p` forces `->` and
`(*p)[i]`; Sethi's remark, in Ritchie's history of C, is that the
language would be simpler with indirection as a postfix.

**Why one implied `val` under `.f` and `[i]`.** Go, Zig, Odin, Nim, Ada
and Oberon all imply exactly one dereference under a field or an index,
and none stacks it. Rust implies any depth through `Deref`, and its
known troubles come from there: methods that collide along the chain,
`*` needed here and not there. The two arguments against the shortcut do
not reach here. "It hides a load": the binder says `Ptr`, and a `Ptr`
has no member but `val`, so `vector.buf[i]` can be nothing but a load;
no code is inserted, as `Deref` inserts. "The pointer may grow members":
`Ptr` has one field, fixed by the language, and Luminus has no methods
on values. `p[i]` reading as an offset, as in C, is settled as Zig and
Go settled it: a `Ptr` has no arithmetic, so `p[i]` can only be inside
the array. The shortcut can be removed later without touching anything
else; the opposite is not true.

**Why `[T; n]` and `Ptr(T)` and not one former.** `Cells(T, n)` with
the array in the former needs the elision of `[0]` for `n = 1` and mixes
"how many" with "how held". A single cell of the heap is `Ptr(Node)`,
an array is `Ptr([T; n])`, an array of pointers is `Ptr([Ptr(Node); 8])`,
and a stack array is a local `[T; n]`, with no special case among them.
`Array(T, 1) ≡ T` was rejected: it makes the former non-injective and
gives unification two solutions, which 3.1 and 3.2 forbid themselves.
`alloc` and `alloc_array` are two names because the backend does two
sums, and because a type whose size reads a runtime variable, C's
variably modified type or Ada's unconstrained array, has a hidden read
and, in C, an unchecked product.

**Why `.Uninit`.** It is `memory.lus`'s word and C's and Rust's. `()`
does not exist in the language (`tuples.md` T1) and would gain a third
meaning; `empty` costs a reserved word; `.Empty` collides in reading with
the type `Empty` of the prelude. `.Uninit` is a constructor found by the
expected type (`match.md`), costs nothing and collides with nothing. It is
never a runtime value: `x = .Uninit` would drop a resource. It appears in
facts and in `[.Uninit; n]`: what `alloc` gives, what `free` wants for a
`1`, the spare capacity of a `Vec`, a slot a callee is to fill, an array
being filled in order.

**Why the right to free is in the `Ptr`.** A separate `Block`, linear,
was kept for three reasons, and each is gone. It kept the `&mut` role,
"a `Ptr` without its `Block` can be written but not freed": `mut T` does
that now, and says it. It let `split` give two cells with one receipt:
`.Part(k, o)` in the type says the same. It named the allocator: `id` is
an index of `Ptr` now. What has to stay is the linearity, and it stays
because `Ptr` is `1`. A `Block` as a `0` fact was tried and is unsound: a
fact outlives the free. Allocate 10 cells at `b`, keep the fact, free,
allocate 20 cells at `w` with `b` inside, split off 10 cells at `b`, and
`free(b)` checks against the stale fact and frees an interior pointer.
Verus's `Dealloc`, lambda-rust's `†l…n` and Pulse's `Vec.free`, which
wants the whole vector, each keep the same thing linear or unique. A
`Ptr` is a word either way, so nothing is paid.

**Why a piece says its offset, and an allocation has an identity.** A
`join` that takes any two parts types `join(l1, r2)` for `l1` from one
`split` and `r2` from another: the checker then believes the joined
cell holds one content while memory holds another, and a `1` value is
read out of garbage and freed. And a `join` whose wholeness is a free
parameter mints `.Whole` from two parts of a larger allocation, and
`free` on it frees while the rest is alive. So a part carries the length
of its allocation and its offset, `.Part(k, o)`, `join` asks for `.Part(k,
o)` beside `.Part(k, add(o, m))`, and `whole` asks for `.Part(k, 0)` of
length `k`; and every `Ptr` carries the identity of its allocation as a
hidden erased index, exactly as a lend carries the identity of its cell
(`lends.md` L2), so pieces of two allocations never join. The offsets
are readable and make `join` a plain unification; the identity is what
the old `base` and `at(base, split_at)` did.

**Why the allocator is an identity in the type.** Rust's `Box<T, A>`
checks that a box is freed by the allocator that made it; Zig passes the
allocator at runtime and "freed with the wrong allocator" is a class of
bug. With the identity in the type it is a type error, across the FFI
too: a `Ptr(T, heap)` handed to a C function declared over `Ptr(T,
libc)` does not type. The identity is a `Region`, the one erased identity
type of the library, fresh for a local allocator; why it is an index and
not the instance is `traits.md`. The cost is that
every structure holding a `Ptr` carries the identity as an erased index,
`Node(id)`, `Vec(T, items, id, A)`; `Vec` already did, and the default,
`heap`, keeps `Ptr(T)` the common spelling. A C library's memory is an
allocator with a `free` and no `alloc`; MMIO and static data are an
identity with neither, whose `Ptr` is `*`.

**Why `Stack` is not an allocator.** A local `[T; n]` needs `n` known,
because the frame does. An array whose length arrives at runtime, on the
stack, is C99's variable-length array, and it is the one place where a
cell dies without a call: `Ptr(T, stack)` dies at the `}` of the block
that made it, as a local does, and the frame is restored there by the
instruction the block already has. It is not freed and its allocation
cannot fail, so it is not an instance of `Allocator`, whose `free` and
`.None` it would have to lie about; it is one extern (C6). Rust never
had a stable dynamic alloca, and Linux removed every VLA, for stack
overflow without warning; the language already promises no stack bound
outside recursion, so the feature is coherent, and a `Ptr(T, stack)`
cannot be a loop state, where the frame would grow on every turn, nor be
stored anywhere, where it would outlive its frame.

**Why no third cell state.** A `.Out` state for a cell taken out of an
array was tried and breaks `move_array`, which returns the source at
`[.Uninit; n]` whatever the source held: an `.Out` cell would come back
`.Uninit` while its taken-out permission is live, two owners of one
cell. Taking a cell out is `split` twice, and the rest is two arrays.

**Why the normalization step.** `nth(update(c, i, v), j)` is McCarthy's
read-over-write, the theory every verifier decides by an internal case
on `i = j`. 3.2 says no rule about `List` is built in; this is a rule
about `Cell` lists, which are the checker's, and it uses 3.1 as 3.2
already does for `Nat` arguments. Without it every store would need one
lemma instance per earlier store, which is today's cost with fewer
words. The step decides the state, "may I read", and leaves the value,
"what do I read", as the stuck term when the index is not decided, so
`parent[x] = parent[parent[x]]` and a swap need no `match i == j`.

**Why `Option(Ptr(T, id))` is one word.** Rust promises the niche for
`Box<T>` and `NonNull<T>` and for nothing proof-directed. `Ptr` is the
checker's and is never null: `alloc` says `.None` instead, and a
zero-sized allocation is a non-null dangling address, as in Rust. So the
promise is type-directed here too, and `Node = type (id: Region) {
Node(item: u64, next: Option(Ptr(Self(id), id))) }` is a linked list with
no `Chain`.

**Rejected**, for `rationale.md`: the README's list, "Rejected in this
round", under `cells.md`.

## Rules

### C1. A cell

A binder whose type has a size names a cell. The checker keeps its
**content**: a value of `Cell(T)`, `Uninit` or `Init(value)`. A binding
`x = e;` makes a full cell. `alloc` makes an `.Uninit` one. A
parameter's cell, and every cell reachable from it by `val`, is full on
entry unless a parameter states otherwise with an `Eq` on its path; a
content stated for a `1` cell is what `free` needs.

- `x` where a `T` is expected reads the content. It has to be full. If
  `T` is `*` the content stays. If `T` is `1` the content becomes
  `.Uninit`, and the erased shadow of 1.1 keeps the value for proofs.
- `x = e;` writes `e`. The content has to be `.Uninit`, or `T` is `*`.
  The type of `x` may change when the layout does not; a rebind that
  changes the layout is a new cell with the same name, and only a local
  may.
- A cell dies at the `}` of its scope, or in `free`. Its content has to
  be `.Uninit` or of class `*`. Otherwise: "`x` holds a `Vec`: it cannot
  be dropped", or "cannot be freed".
- A cell with a `ref` or `mut` alive on it, or on a path inside it, is
  not written, moved, consumed or freed (`lends.md` L4).
- In an erased position `x` is its content, as a local is its value
  today. `.Uninit` is a value of `Cell(T)` only; `x = .Uninit;` is an
  error. As an erased value, a `Ptr(T, id)` has a projection `val`, the
  content of the cell it names: computed when the cell is in scope, stuck
  otherwise, and equated by facts. Two `Ptr` values with equal contents
  are still not equal.

### C2. Paths

A path is a variable followed by steps. There are two steps:

- `x.f`, the field `f` of a record content, or the field `val` of a
  `Ptr`, which is the cell the pointer points to;
- `x[i]`, cell `i` of a content of type `[T; n]`.

A path names a cell and is read, written and lent as C1 says. Under a
`.f` or a `[i]` that a `Ptr` has not, one `val` is implied: `p.f` is
`p.val.f`, `p[i]` is `p.val[i]`. Only one: `pp.f` with `pp: Ptr(Ptr(Node))`
is the error "`pp.val` is a `Ptr`: it has no field `f`; write `pp.val.f`".
If the pointee has a field `val`, `p.val` is the `Ptr`'s and `p.val.val`
the pointee's: the own field comes first. `p` alone is the word.

After `x.f = e;` the content of `x` is the constructor applied to the
fields as they are now (2.10); after `x[i] = e;` it is
`update(content, nat(i), e)`. A whole use of `x` needs every field, or
every cell it reads, full. A write to a field has to leave the fields
after it well typed: when the type of a later field mentions `f`, as
`buf_ok` mentions `buf` in a `Vec`, and 3.1 does not decide that it
still holds, the write is the error "`buf_ok` depends on `buf`: take
`vector` apart". A `mut` on a path, `g(mut x.f)`, and a write to any path
under `f`, `x.f.val[i] = e`, is a write to `f` for this check.

`x[i]` with `i: u64` owes `Lt(nat(i), n)`, a hole of 3.1. The state at
`i` is `cell_at(content, nat(i))`, brought to a constructor by C4. `x[i]`
and `x[j]` are one cell unless 3.1 decides `Not(Eq(Nat, nat(i),
nat(j)))`: a lend on `x[i]` beside a write to `x[j]` is the error of L4
unless the two are decided apart.

### C3. `[T; n]` and the content of an array

`[T; n]` is a type: `n` values of `T` at consecutive addresses, `n: Nat`.
It has the class of `T`, and `[T; 0]` is `*`. Its layout is `n` times the
layout of `T`, so as a local, a field or a tuple entry `n` has to be a
closed term, or it is the layout error of section 5. Behind a `Ptr` it
may be anything: `alloc_array` gives `Ptr([T; nat(count)], id)`. Two
array types have the same layout when 3.1 decides their lengths equal;
this is what `mut [T; n] -> [T; m]` asks (`lends.md` L6).

The content of a `[T; n]` is a `List(Cell(T))` whose `length` is `n`;
the checker knows the equation. `[a, b, c]` is a literal of `List(T)` or
of `[T; 3]` by the expected type. `[e; n]` is `replicate(n, e)` and needs
`e` of class `*`, or `.Uninit`: `n` copies of a `1` would be `n` copies
of one resource.

A `v: T` where a `Cell(T)` is expected is `.Init(v)`. A `List(T)` where
a `List(Cell(T))` is expected is the list of full cells. The checker
reads it so with no term inserted: `cell_at(items, i)` is `nth(items,
i)`, full, and `length(items)` is `length(items)`. The printer shows
`v`, never `.Init(v)`. A `*` content may be forgotten, so a `*` cell is
`.Uninit` wherever `.Uninit` is asked.

### C4. The normalization step

In a type or a proof, the checker reduces:

- `cell_at(update(c, i, v), j)` to `v` when 3.1 decides `Eq(Nat, i, j)`,
  and to `cell_at(c, j)` when it decides `Not(Eq(Nat, i, j))`;
- when it decides neither, the goal is checked twice, once under each
  hypothesis, as 3.1 splits a `sub`. It holds when both sides give the
  constructor the goal needs. Otherwise the error shows the side that
  fails and its counterexample;
- `cell_at(append(l, r), i)` to `cell_at(l, i)` when 3.1 decides
  `Lt(i, length(l))` and to `cell_at(r, sub(i, length(l)))` when it
  decides `Le(length(l), i)`; `cell_at([e; n], i)` to `e` when it decides
  `Lt(i, n)`;
- `length(content)` to `n` for the content of a `[T; n]`;
- `cell_at(items, i)` to `nth(items, i)` and `length(items)` to itself
  for an `items: List(T)` read as contents (C3).

A cell at `i` is full when the 3.2 closure of `cell_at(content, i)`,
after these steps, contains a term `.Init(v)`, and `v` is what is read;
this is decidable and adds nothing to the trusted base beyond the steps.
`cell_at` and `update` are total: out of range, `cell_at` is `.Uninit`
and `update` is the identity. No proof stands inside them, so 3.2's
congruence applies at every position. Bounds are owed by C2, not by
these functions.

### C5. `Ptr(T, id)`

```
pub extern Ptr: function (T: 1 Type, id: Region = heap, whole: Whole = .Whole) -> 1 Type;
pub Whole = 0 type { Whole, Part(of: Nat, from: Nat) };
```

`Ptr(T, id)` is one word, the address of a cell of `T` that the
allocator with identity `id` gave. It has one field, `val`, that cell. It
is `1`: it is freed once, by an `Allocator(id)`'s `free`, or it is the
error "`p` holds a cell of `heap`: it cannot be dropped". `id` is an
erased index, a `Region` (`traits.md` T5): the declared constant `heap`,
or the fresh index of a local allocator, in which case the type mentions
it. `whole` is `.Whole` for what `alloc` gave and `.Part(k, o)` for a
piece of an allocation of `k` cells starting at cell `o`; a part is not
freed, it is joined (C7). Every `Ptr` carries the identity of its
allocation as a hidden erased index, never written, found by unification,
as a lend carries its cell (`lends.md` L2).

`Ptr(T, static)` is `*`: nothing frees static memory or a device
register. It needs `T: * Type`, or two copies would move one `1` out
twice, and the content of a `static` cell is never known: a read is a
stuck term and a write needs nothing, since hardware changes it without
a write. `Ptr` is declared `1 Type`; that `Ptr(T, static)` is `*` is a
rule the checker knows, as it knows `val`.

A `Ptr` moves as a word. Passing `p` passes the cell with its right to
free. `p.val` where a `T` is expected reads the cell; `p` where a `T` is
expected is a type error, never a coercion. `Ptr(Ptr(T, id), id)` is a
pointer to a pointer, and `Ptr([Ptr(Node(id), id); n], id)` an array of
them. `Option(Ptr(T, id))` is one word, `.None` the zero.

### C6. Allocation

```
// the fields of Allocator(id), traits.md T5
alloc: function (X: 1 Type, state: mut State) -> Option((p: Ptr(X, id), empty: Eq(p.val, .Uninit))),
alloc_array: function (T: 1 Type, state: mut State, count: u64)
    -> Option((p: Ptr([T; nat(count)], id), fresh: Eq(p.val, [.Uninit; nat(count)]))),
resize: function (T: 1 Type, n: Nat, state: mut State, buf: Ptr([T; n], id), count: u64, spare: Eq(drop(nat(count), buf.val), [.Uninit; sub(n, nat(count))]))
    -> Result((p: Ptr([T; nat(count)], id), kept: Eq(p.val, append(take(nat(count), buf.val), [.Uninit; sub(nat(count), n)]))), Ptr([T; n], id)),
free: function (X: 1 Type, state: mut State, ptr: Ptr(X, id), empty: Eq(ptr.val, .Uninit)),
```

`alloc` is `malloc(size_of(X))`, with `X` a key of monomorphization.
`alloc_array` is `malloc(count * size_of(T))`, the product checked.
`.None` is what a null from `malloc` becomes. What each leaves and wants
is in its type: a fresh cell is `.Uninit`, `free` wants `.Uninit`, which
a `*` cell always is (C3), `resize` wants the cells it may drop
`.Uninit` and gives back the kept prefix, or, when it cannot, the same
`Ptr` unchanged, and the caller decides. The state goes in as `mut` and
is written in place.

**`Stack`.** `pub extern alloca: function (T: 1 Type, count: u64) ->
(p: Ptr([T; nat(count)], stack), fresh: Eq(p.val, [.Uninit; nat(count)]));`
is C99's variable-length array, lowered with a stack save and restore at
the block. Its `Ptr` is not freed and cannot be a `.None`: it dies at
the `}` of the block that made it, as a local does, under the same
condition on its content, and that death is its one use. It is not
stored in a field, a result or a state, so it never outlives its frame.
`stack` is a declared identity with no `Allocator`.

**C's memory.** Each way C hands out memory is an identity, and an
instance where there is a `free`: `libc`, whose `free` is `free`;
`files`, whose `free` is `fclose`; `static`, with no `free`. An `extern`
that returns memory says which:

```
pub extern strdup: function (s: ref Str) -> Option(Ptr(Str, libc));
pub extern fopen: function (path: ref Str, mode: ref Str) -> Option(Ptr(File, files));
pub extern fclose: function (file: Ptr(File, files)) -> i32;
pub extern UART0: Ptr(u64, static);
```

`libc` and `files` are identities with a `free` and nothing else,
`extern free_libc: function (X: 1 Type, ptr: Ptr(X, libc), empty:
Eq(ptr.val, .Uninit));` and `fclose`; they are not instances of
`Allocator`, since nothing allocates in them from Luminus (`traits.md`
T5). An `extern` that returns a pointer *into* an argument, `strchr`, is
declared returning an offset, `Option(u64)`: no type says which cell it
points into, and the program would keep the offset anyway.

**An arena.** A block asked for once and given back once, whose pieces
are never freed one by one, is not an instance: its pieces are lends.

```
Arena = type (T: 1 Type, n: Nat) { Arena(block: Ptr([T; n], heap), next: u64, fits: Le(nat(next), n)) };
alloc = function (T: 1 Type, n: Nat, arena: mut Arena(T, n)) -> Option(mut T) { ... };   // mut arena.block[next], next + 1
close = function (T: 1 Type, n: Nat, heap: mut Heap, arena: Arena(T, n)) { free(mut heap, arena.block, ...) };
```

`alloc` hands out a `mut` on a cell of the block, which dies at its last
mention (`lends.md` L5); that two live pieces are two cells is the
arena's invariant, `next` only grows, and is its author's to state or to
trust as an `extern`, as `malloc`'s `alloc` is. `close` is `free` of the
block, which L5 refuses while a piece is alive, and C1 refuses while a
cell of the block holds a `1`: what goes into an arena is `*`, or is
taken out again before `close`. Nothing here is new, and none of it is
in the library.

### C7. Cutting and mending

```
pub extern split: function (T: 1 Type, n: Nat, id: Region, w: Whole, buf: Ptr([T; n], id, w), at: u64, fits: Le(nat(at), n))
    -> (left: Ptr([T; nat(at)], id, part_of(w, n, 0)), right: Ptr([T; sub(n, nat(at))], id, part_of(w, n, nat(at))),
        cut: Eq(left.val, take(nat(at), buf.val)), rest: Eq(right.val, drop(nat(at), buf.val)));
pub extern join: 0 function (T: 1 Type, m: Nat, n: Nat, id: Region, k: Nat, o: Nat, left: Ptr([T; m], id, .Part(k, o)), right: Ptr([T; n], id, .Part(k, add(o, m))))
    -> (p: Ptr([T; add(m, n)], id, .Part(k, o)), mended: Eq(p.val, append(left.val, right.val)));
pub extern whole: 0 function (T: 1 Type, k: Nat, id: Region, p: Ptr([T; k], id, .Part(k, 0))) -> (q: Ptr([T; k], id), same: Eq(q.val, p.val));
pub extern move_array: function (T: 1 Type, n: Nat, src: mut [T; n], dst: mut [T; n], room: Eq(dst, [.Uninit; n]))
    -> (moved: Eq(dst, src), emptied: Eq(src, [.Uninit; n]));
```

`part_of(w, n, o)` is `.Part(n, o)` when `w` is `.Whole` and `.Part(k,
add(o', o))` when `w` is `.Part(k, o')`: a piece of a piece names the
allocation and its own offset. `split` is an addition, one instruction;
`join` and `whole` are nothing: `join` checks by the types and the
allocation's identity that `right` starts where `left` ends, and `whole`
gives back the right to free when the piece is the whole allocation.
`move_array` is `memmove`, and its C prototype is `void move_array(T *,
T *)` by C9; in its result `src` and `dst` name the exit contents of the
two cells, and `src` in `moved` the entry content (`lends.md` L6). These
are the trust boundary of memory, together with `alloc`, `free` and the
equation of `length` in C3: the iterated separating conjunction of
`array_v` of ATS, stated once. The `join` of threads lives in another
module, and a file that uses both qualifies one, `memory.join`.

### C8. Threads and cells

A `Ptr`, a `ref` or a `mut` goes into a thread in its state, by move,
and comes back in `T`; a lend then dies in the parent at its last
mention (`lends.md` L5, L7). Writers get parts from `split`; readers get
`ref`. `host.md` A4 has the examples.

### C9. Section 5

- A `Ptr(T, id)` is one word, the address of its field `val`; a path
  through `val` is a load or a store at an offset from the word. A
  `ref T` and a `mut T` are one word each, or nothing for a type of no
  size. A `[T; n]` is `n` times `T`. `Option(Ptr(T, id))` is one word,
  `.None` the zero.
- A read is a load, a write a store, a path an offset; `x` as content in
  a register is the register. A local is a register or a stack slot, and
  gets an address when `ref x` or `mut x` is taken (`lends.md`).
- "An owned parameter that the function returns is updated in place"
  extends to a path: in `p = f(p, ...)` with `p` a path, `buf[i]` or
  `a.b.c`, the address of `p` is passed and nothing is copied. A
  `mut T -> U` parameter is the same passing, with no return.
- In the C prototype of an `extern`, a `ref T` is `const T *`, a `mut T`
  is `T *` and is not in the C result, a `Ptr(T, id)` is `T *`, and the
  identity is nowhere.
- `alloca` is a VLA; the frame is restored at the `}` of the block.
- `join`, `whole`, `Cell` and every fact produce nothing.

### C10. Errors

- "`x` is uninit since line 12, where it was moved", on a read.
- "`x` holds a `T`: it cannot be freed" and "cannot be dropped", at `free`
  and at `}`.
- "`p.val` is a `Ptr`: it has no field `f`; write `p.val.f`", for a
  stacked shortcut.
- "`buf_ok` depends on `buf`: take `vector` apart", for a write that
  breaks a later field.
- "`buf[i]` may be `buf[j]`, written at line 8: neither `i = j` nor
  `i ≠ j` is known", when C4 splits and the sides differ, with the
  counterexample.
- "cannot infer the type of `[1, 2]`", for a literal with no expected type.
- "`[u64; count]` has no layout here: `count` runs; allocate it", for a
  stack array of runtime size.
- "`p` is a `Ptr(Str, heap)`: `puts_owned` takes a `Ptr(Str, libc)`",
  for the wrong allocator, across the FFI or not.
- "`left` and `right` are pieces of two allocations", at `join`.
- "`[a, ..rest]` is not a pattern: write `cons(a, rest)`".

## Examples

```
y: u64 = 7;
z = y;                                        // copies; y is still 7
y = 8;                                        // writes

.Some((p, _)) = alloc(mut heap, X = u64) else { .None { ... } };   // p: Ptr(u64), p.val is .Uninit
p.val = 7;
seven = p.val;                                // 7
free(mut heap, p);                            // u64 is *: freed with its content

.Some((slot, _)) = alloc(mut heap, X = Vec(u64, items)) else { .None { ... } };
slot.val = numbers;                           // numbers moved in
numbers = slot.val;                           // moved out; slot.val is .Uninit
free(mut heap, slot);                         // ok: uninit

.Some((buf, _)) = alloc_array(mut heap, count = 4, T = u64) else { .None { ... } };   // buf: Ptr([u64; 4]), [.Uninit; 4]
buf[0] = 10;                                  // buf.val[0]
buf[1] = 20;
total = buf[0] + buf[1];                      // 30
x = buf[2];                                   // error: buf[2] is uninit

(left, right, _, _) = split(buf, at = 2);     // Ptr([u64; 2], heap, .Part(4, 0)) and .Part(4, 2)
fill(n = 2, mut right.val, value = 1);
(buf, _) = whole(join(left, right).p);

.Some((pp, _)) = alloc(mut heap, X = Ptr(u64)) else { .None { ... } };
pp.val = q;                                   // the inner word, another Ptr(u64)
pp.val.val = 9;                               // the u64

(scratch, _) = alloca(count = n, T = u64);    // Ptr([u64; nat(n)], stack): dies at }
```

```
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

pub get = function (
    T: * Type,
    items: List(T),
    id: Region,
    A: Allocator(id),
    vector: ref Vec(T, items, id, A),
    index: u64,
    in_bounds: Lt(nat(index), length(items)),
) -> (got: T, same: Eq(T, got, nth(items, nat(index), in_bounds))) {
    (got = vector.buf[index])
};

pub set = function (
    T: * Type,
    items: List(T),
    id: Region,
    A: Allocator(id),
    vector: mut Vec(T, items, id, A) -> Vec(T, set_nth(items, nat(index), value), id, A),
    index: u64,
    value: T,
    in_bounds: Lt(nat(index), length(items)),
) {
    .Vec(len, cap, buf, len_ok, cap_ok, buf_ok) = vector;
    buf[index] = value;
    vector = .Vec(len, cap, buf, len_ok = length_set_nth(len_ok, ...), cap_ok, buf_ok = set_nth_append(buf_ok, in_bounds, ...));
};

set(mut numbers, index = 2, value = 9);
```

`get` is one read: `cell_at(append(items, ...), nat(index))` reduces to
`cell_at(items, nat(index))` by C4 with `in_bounds`, then to
`nth(items, nat(index))`, full. `set` takes the `Vec` apart, because
`buf_ok` speaks of `buf.val`, writes once, and puts it back with two
lemmas: the content is `update(append(items, spare), index, value)`, and
`set_nth_append` says that is `append(set_nth(items, index, value),
spare)`. Taking apart and putting back is nothing; the write is one
store. `Vec` is three words, and its `mut` caller writes `mut numbers`
and reads nothing back.

```
Node = type (id: Region = heap) {
    Node(item: u64, next: Option(Ptr(Self(id), id))),
};

pub Stack = type (items: List(u64), id: Region = heap) {
    Stack(head: Option(Ptr(Node(id), id)), head_ok: Holds(head, items)),
};
```

`Holds` is the erased relation `Chain` used to be, with no permission
in it: a proposition over the content reachable from `head`, written
with the `val` projection of C1.

```
// C
pub extern fill: function (n: u64, buf: mut [u64; nat(n)], value: u64) -> Eq(buf, [value; nat(n)]);   // void fill(size_t, uint64_t *, uint64_t)
pub extern puts: function (text: ref Str) -> i32;                                                    // int puts(const char *)
pub extern give: function (n: u64, block: Ptr([u8; nat(n)], libc));                                  // void give(size_t, uint8_t *): C frees it
fill(n = 4, mut buf.val, value = 0);
fill(n = count, mut p.val, value = 0);
```

## What each document does

`lang.md`:

- 1.1: the three classes read as states of a content: `*` stays full
  when read, `1` is emptied, `0` has no cell. The tables stay.
- 1.3: rule 1 gains "a cell is its content in an erased position", and
  the `val` projection of an erased `Ptr`.
- 2.1: `[ expr ; expr ]`, `[ expr, ... ]`, `[ expr ; expr ]` as a type;
  `ref` and `mut` as reserved words (`lends.md`).
- 2.3: the `U` of a `mut T -> U` is elaborated with the result type,
  under every parameter (`lends.md` L6).
- 2.10: one text. A record is its fields, in a register or in a cell;
  paths are counted as states; `x[i]` beside `x.f`; `val` and the one
  implied level; a write leaves the whole well typed; the last
  paragraph, "the one fact about memory the checker knows", names `Ptr`
  and `[T; n]`.
- 2.11: `[a, b]` and `[e; n]` typed by the expected type; `.Uninit`.
- 2.14: a cell as a loop state; an array being filled as the invariant;
  no `Ptr(T, stack)` as a state.
- 3.2: the normalization step C4, as an exception to "no rule about `List`
  is built in": the lists are the checker's.
- 3.4: unchanged; note that `Ptr` and `[T; n]` are injective.
- 4.1: `Ptr`, `Heap`, `Host` and `Vec` are resources.
- 4.2: `alloc` and `free` on `Ptr(T, id)`; the two ways around; `alloca`.
- 4.6: rewritten by `lends.md`.
- 5: C9; `Option(Ptr(T, id))`; the instruction table gains `split` and
  `alloca`, loses `at`, `read`, `write`, `take_cell`; `alloc`,
  `alloc_array`, `resize`, `free`, `move_array` as calls; the C
  prototype of `ref`, `mut` and `Ptr`.
- 6: `memory.lus` as below.
- 8: C10.

`rationale.md`, the same sections: the Why above and the rejected list.

`std/`:

- `memory.lus`: `Region`, `Allocator`, `Ptr`, `Whole`, `Heap`, `heap`,
  `malloc` (`traits.md` T5), `alloc`, `alloc_array`, `resize`, `free`,
  `split`, `join`, `whole`, `move_array`, `alloca`, and the identities
  `libc`, `files`, `static`, `stack` with `free_libc` and `fclose`.
  Everything else goes; `Region` leaves `pool.lus` for here.
- `vec.lus`: the type and `get`, `set`, `push` above; `shape`,
  `contents`, `shape_at`, `shape_hole`, `shape_snoc` go; `set_nth_append`
  and `length_set_nth` come. `size`, `new`, `grow`, `free` with
  `state: mut A.State` and `vector: mut Vec(...) -> Vec(...)`.
- `chain.lus`: `Node(id)` with `Option(Ptr(Self(id), id))`, `Holds`,
  `Stack`; `Chain`, `chain_nil`, `chain_cons`, `IsCons` go.
- `rc.lus` and `pool.lus`: the one place a reader count is written.
  `Ptr(T, id, out = k)` is a `Ptr` with `k` counted handles out; `share`
  and `unshare` are `0 function` externs that take it to `succ(k)` and
  back and hand out a handle that is not a `ref`; `free` wants `k = 0`.
  A `count: u64` field and a fact `Eq(Nat, nat(count), k)` tie the
  runtime count to it. Rewritten on that shape when the file is written.
- `prelude.lus`: `Cell`, `cell_at`, `update`, `set_nth`, `take`, `drop`
  and their lemmas; `nth` stays for `List`.
- `examples/`: `binary_search.lus` reads `vector.buf[mid]` under `ref`.

Compiler: `Ptr`, `val` and `[T; n]` in the layout; C1 to C4 in the
checker; C4 as a normalization step in the elaborator over 3.1; the
implied `val` in the elaborator; the allocation identity beside the
lend identities; C9 in the backend, with the VLA and the C prototype
rule; the niche.

## Open

- `rc.lus` and `pool.lus` in text: the shape is decided above, the file
  is not written.
- `[a, ..rest]` and the rest of the list sugar: README, "Under
  discussion"; until then the error of C10.
