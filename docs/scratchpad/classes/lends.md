# Lends: `ref` reads, `mut` writes

Depends on `cells.md` (a variable is a cell; `Ptr(T, id)` holds by
address), `marks.md` (class by type), `labels.md` (a runtime callee
names its runtime binders), `const.md` (`const e`), `blocks.md` and
`match.md`. The README records the two earlier spellings of this file
and how to read them in older files.

## Decision

- **Two words, two verbs.** `ref x` lends the cell `x` to be read; its
  type is `ref T`. `mut x` lends it to be written; its type is
  `mut T -> U`, "it holds a `T` now and a `U` when the lend ends", and
  `mut T` alone is `mut T -> T`. Both are one word at runtime, the
  address. Both are written at the call and at the binding, `sum(ref
  buf)`, `fill(mut buf)`, `r = ref buf;`, so a reader of the code sees
  what is read and what is written. `x` is a variable or a path,
  `vector.buf`, `p.val`, `buf[i]`.
- **A cell lent by `ref` is read-only; a cell lent by `mut` is closed.**
  While a `ref` of a cell is alive, the cell and every cell inside it
  can be read by anyone and written, moved, consumed or freed by nobody.
  While a `mut` of a cell is alive, only the `mut` touches it. "Alive"
  is what the checker already knows: some variable in scope whose type
  mentions the cell is still mentioned at runtime in the rest of its
  block.
- **A lend is not counted.** A `ref` is mentioned and copied freely, like
  a `*` value. A `mut` is mentioned through its paths
  freely, re-lent, and stored or returned at most once, never copied.
  Neither is consumed by dying: a lend dies after the last statement
  that mentions it, in any order with the others. One stored in a value
  dies when the value is consumed and the name it comes out under dies.
  One passed to a parameter dies at the end of the callee's body, unless
  the body returned it or stored it, and then it lives in the result.
  Nothing is written, nothing is counted.
- **A lambda captures no lend.** A lambda captures erased variables only
  (`marks.md` R1); a lend it needs goes in as explicit state, a record
  whose type carries the cell's identity as any type former with a `ref`
  field does.
- **When a `mut T -> U` dies, the cell holds a `U`.** The body of a
  function with such a parameter is the owner of that cell for the
  body: it reads, writes and moves out, and at the `}` the content is a
  `U`. It does not store the cell and does not free it: the cell is the
  caller's. `T` and `U` have the same layout. In the result type the
  name of a `mut` parameter is the exit content of its cell, so a
  function says what it leaves: `fill -> Eq(buf, [value; nat(n)])`.
- **No `&mut`, no `mut` on a binder, no count.** Every write is written
  where it happens: `x = e`, `p[i] = e`, `f(mut x)`. A binder is never
  marked mutable, because the writes to it are visible. A reader count
  exists only in `rc.lus`, as an index of a `Ptr` that `share` and
  `unshare` move, and never in a program.
- **`ref const e` is the frozen reader**: a reader of content the checker
  computed, of class `*`, that never dies. It is static data, `.rodata`.
  A string literal is one already, a `ref Str` (`extern.md` E3).
- **Prefixes stand in one order**: mark, `ref` or `mut`, `const`, type.
  `0 ref T`, `ref const e`, `mut T -> U`. A prefix that says nothing is
  an error, and `marks.md` R2 says so.

## Why

**Why two words and not one `&`.** One `&`, to read, with consume and
return, `x = f(x)`, as the only way to change, covers every call from
Luminus to Luminus, and section 5 makes it free: an owned parameter that
comes back is updated in place. It does not cover an `extern`. A C
function that writes through a pointer and returns nothing, `void
fill(size_t, uint64_t *, uint64_t)`, has no honest declaration: `(buf:
Ptr) -> Ptr` claims a result C does not give, and nobody can check the
pointer that came back is the one that went in; `(buf: Ptr)` consumes
the caller's buffer. What C has is a parameter that is a cell of the
caller's, written by the callee, kept by the caller: `mut T`. Once it
exists for `extern` it exists for every function, and `vector = set(vector,
i, x)` becomes `set(mut vector, i, x)`. Then the call has to say which
lend it makes, because `sum(&buf)` and `fill(&buf)` would read alike and
only the signature would tell them apart, which is the C++ reference
problem: `f(x)` may or may not change `x`. Rust marks it, `&mut x`; C#
marks it, `ref x`; Hylo marks it, `&x`. Two words mark it here, and
`&`, which said "shared" and was going to have to say two things, goes.

**Why `ref` and `mut` are of the language, and `Ptr` is not.** A
function receives a value; `ref x` and `mut x` need the *place* of `x`,
to make a word that points at it and leave `x` where it is. No function
can do that with what it receives, so they are forms of the language, as
`&x` is in C, Rust and Zig and `ref x` in C#. Their types go with them:
a pair stands on one side, as `&x : &T` does, and `Ref(T)` in the library
with `ref x` in the grammar was tried and read wrong. `Ptr(T, id)` is a
word of runtime that an allocator gave, and stays a former of the
library, as `u64` is a type the backend knows.

**Why `mut` is a lend and not a binder mark.** `let mut` in Rust exists
because `v.push(1)` hides a write. Here no write is hidden: `x = e`,
`x.f = e`, `x[i] = e` are writes in the text, and `f(mut x)` is now
one too. A `mut` on the binder would say the same thing a second time,
in another place. The name `mut` on a lend is the one Rust is criticized
for, and the criticism does not reach here: it says `&mut` marks
uniqueness, not mutation, and that `let mut` lies in the presence of
interior mutability. `mut T` here is exactly a cell that will be
written, there is no interior mutability, and uniqueness is the plain
consequence of "one writer".

**Why `mut T -> U` says the type it leaves, and the result says the
content.** A `Vec` that is set has another `items`; a buffer that is
resized has another length behind its `Ptr`. The caller has to know, and
the callee's signature is where it learns it: this is `!T >> U` of ATS.
For a `Vec` the exit content rides in the indices of `U`; a `[u64; n]`,
a `u64` or a `Ptr` has no index, and without a way to say what a `fill`
leaves, every C function that writes through a pointer would leave a
buffer that can never be read again, since C1 wants a cell full to read
it. So in the result type the name of a `mut` parameter denotes the exit
content of its cell, and in the parameter list the entry content, which
is ATS's dependent `U` with no new syntax: `move_array -> (moved: Eq(dst,
src), emptied: Eq(src, [.Uninit; n]))`. `T` and `U` have the same
layout, because the cell is the caller's and has the size it has.

**Why a lend is not counted.** A reader is mentioned at every read
through it, `a = r[0]; b = r[1];`, re-lent, and dies unused when the
owner is done; none of that is "exactly once", and R4's tables have no
row for "dies". What protects the owner is not linearity but the alive
rule: while some variable whose type mentions the cell is alive, the
cell is read-only or closed. So a `ref` is copied like a `*` value, which
is what a comparator or a `fold` body reading through `ref vector`
inside a loop needs, since a loop body captures `*` and `0` only (2.14);
and a `mut` is unique, which is what one writer means. The one thing a
`*` reader must not do is outlive the alive rule's sight, and nothing
can hide it: a lambda captures erased variables only, so a reader a
function needs is in a record the function receives, and `Cursor(view:
ref [T; n])` carries the array `view` reads in its type.

**Why "alive" and not a count.** A reader count on the owner, as
Bornat's permission accounting does, lets readers go back in any order,
but it needed a spelling where a loop made a reader on every turn, `out
= k`, and a rule for moving an owner with readers out. None of that is
needed, because every `ref T` and `mut T` carries the identity of its
cell as an erased index, and a type former or a function type that
holds one carries it too. So the checker can ask the one question that
matters, "is some variable alive whose type mentions this cell?", at
every write, move and `free`. A `Vec(Thread(ref [u64; n]))` built in a
loop mentions the buffer as long as it lives; when `join_all` consumes
it, nothing does. Rust's NLL is this question with regions in place of
identities; the identities are exact here, one cell, so no region has to
be inferred. Two limits follow from exactness and are accepted: a lend
mentioned by a statement is alive in every branch of that statement, so
`match c { .A { x = r[0] } .B { buf[0] = 1 } }` refuses the write that
NLL accepts; and `r = match c { .A { ref x } .B { ref y } }` has two
identities and no type, so a lend is never conditional. The count that
remains is `rc.lus`'s, for handles that live in runtime structures the
checker cannot see, and there it is explicit.

**Why the owner does not move while a lend lives.** A local passed to
`self` in a loop, or moved into a record, becomes another cell, and a
`ref` of the old one would point at nothing; Rust refuses the same,
E0505, and refuses it for a `Box` too, whose cell stays put, because a
callee that received the `Box` could free it. So does this file: a `Ptr`
with a `ref` alive on `p.val` is not passed either. The only place a
pointer travels with readers out is `rc.lus`, where the count in the type
tells the receiver what it may not do.

**Why a lend given to a thread comes back in `T`.** `Thread(T)` is all
the parent sees of a `spawn` body, so a lend that went into the body's
state returns in `T`; then the parent's `Thread(T)` mentions the cell
until `join` gives it back under a name. `host.md` has the example.

**Why the last mention and not the end of the block.** A lend that
lives to the `}` blocks a write that comes after its last use for no
reason; Rust had that in 2015 and removed it with NLL. Here the last
mention is not an analysis: scanning the rest of the block for the name
is the whole computation, and a lend moved into a value that leaves the
block is consumed there and lives on in the value's type.

**Why `ref const`.** `const.md` says `const e` is content the checker
computes; a reader of it that never dies is `.rodata`. `const` says how
the content is known and `ref` says it is shared, and both are needed,
so the two prefixes meet here. The frozen reader is `*` because no owner
waits for it. `Fraction`'s `frozen` becomes this, and a `const` table of
many words is read in place through it instead of being copied at each
mention (`const.md` K3).

**Why one order of prefixes and errors for the redundant.** `0`, `1`,
`*` say how many times; `const` says when known; `ref` and `mut` say
how lent. Each composes with the others in exactly the cases the table
in L8 lists, and a prefix that adds nothing is a mark on the common
case, which `marks.md` set out to remove. A redundant prefix is an
error, so the library has one spelling.

**Rejected**, for `rationale.md` 4.6: the README's list, "Rejected in
this round", under `lends.md`.

## Rules

### L1. Grammar

```
expr   ::= ... | ref expr | mut expr
type   ::= ... | ref type | mut type [ -> type ]
binder ::= name : type [ = expr ]
```

`ref` and `mut` are reserved words. `ref x` and `mut x` take a variable
or a path, whose cell has a size, or is a `1` token; on a call, a
literal or an operator they are the error "a lend needs an owner". `ref`
on a `0` value is an error: nothing reads a ghost. `ref` on a `*` cell is
allowed and means what it says: the address is passed and the value is
not copied, which for `[u64; 1024]` is the point, and for `u64` is
`const uint64_t *` at an `extern`. `ref r` with `r: ref T` is a reader of
the same cell and its type is `ref T`; `ref ref T` and `mut mut T` are
errors. `mut r` with `r: ref T` is the error "`r` is a reader". `mut m`
with `m: mut T` lends the same cell on: `m` is not mentioned while the
lend lives, so nothing has to be said.

### L2. The type

`ref T` is copied like a `*` value and `mut T -> U` is unique; neither is
counted by R4 (Decision). `ref const e` has class `*` and never dies.
Their layout is one word, the address, and none for a `T` with no size,
where the lend is the token lent and is absent from a C prototype
(`extern.md` E2). Each carries one erased index: the identity of the
cell it lends, a variable or a path. It is never written; unification
finds it. A type former that holds a `ref` or a `mut` in a field has that
identity as an implicit index of its own, found the same way, as `Vec(T,
items)` finds `T`: `Cursor(view: ref [T; n])` mentions the array `view`
reads. A function type has none: a lambda captures no lend (`marks.md`
R1). `mut T -> U` may stand as the type of a
parameter, a binding, a field or a result; `T` is checked as the type of
a binder is, and `U` with the result type of the function, under every
parameter (2.3).

### L3. The call

For a parameter `p: ref T`, the argument is `ref x` or `ref x.path`, and
for `p: mut T -> U`, `mut x` or `mut x.path`, with `x` a variable in
scope whose cell at that path holds a `T`. A missing `ref` or `mut`, or
the wrong one, or an extra one, is an error. `f(ref x, ref x)` is two
readers of one cell and is allowed. `f(mut x, ref x)`, `f(mut x, mut x)`
and `f(x, ref x)` are errors: a `mut` or a move beside another lend of
the same cell in one call. After the call, `x` at `p`'s path holds a `U`
if `p` was `mut T -> U`, with the content the result states (L6), and
what it held if `p` was `ref T`, unless the body kept the lend (L4), and
then the result's type says so.

### L4. The body

A `p: ref T`, parameter or local, is a reader:

- reading `p`, `p.f`, `p[i]`, `p.val` is allowed and leaves the content;
- `p = e;`, `p.f = e;`, `p[i] = e;` are the error "`p` is a reader: it
  cannot be written";
- moving a `1` out of `p` is the error "cannot be moved out of";
- `free(mut state, p)` does not type: `free` takes a `Ptr`;
- passing `ref p` on is L3; passing `p` to a `q: T` or `q: Ptr(T, id)` is
  the error "`p` is a reader: it cannot be consumed";
- storing `p` in a field of type `ref T`, or returning it, keeps the cell
  lent while that value is alive (L2).

A `p: mut T -> U` is the owner of the cell for the body:

- reading, writing and moving out of `p`, `p.f`, `p[i]` are allowed as
  for an owned cell (`cells.md` C1, C2);
- `free(mut state, p)` and storing `p`'s cell are errors: the cell is the
  caller's. Storing the lend itself, `p`, in a field of type `mut T -> U`,
  or returning it, is allowed, once;
- `ref p` and `mut p` lend the cell on, for a call or a binding, and `p`
  is not touched while they live;
- at the `}`, if `p` was not stored or returned, the content is a `U`, or
  it is the error "`p` leaves with a `T`: it promised a `U`".

A pattern on a reader, `.Vec(len, cap, buf, ...) = vector;` or `match ref
vector { ... }`, binds `*` fields as values, `1` fields as readers and
`0` fields as values; nothing moves. A pattern on a `mut` moves every
runtime field out of the caller's cell, which becomes `.Uninit` field by
field, binds `0` fields as values, and `vector = .Vec(...)` writes the
whole back; section 5 makes the two nothing when the fields did not
move. That is `set` in `cells.md`.

A cell with a lend alive on it or on a path inside it is not written,
moved, consumed or freed by its owner; with a `mut` alive, it is not read
either. The error names the lend: "`buf` is lent to `r`, still used at
line N".

### L5. Dying

After every statement of a block, every lend bound in that block that is
not mentioned at runtime in the rest of the block, and was not stored or
returned, dies. A mention in a type or a proof does not count
(`marks.md` R4). A lend mentioned by a statement is alive in every branch
of that statement. Lends of one cell die in any order. When a `mut T ->
U` dies its cell holds a `U` with the content its result states (L6); if
the checker does not know the content it is the error "the content of
`m`'s cell is not known here: state it in the result". A lend stored in a
value lives while the value does; when the value is taken apart and the
lend is bound again, under any name, this rule applies to the new name.

A cell dies at `free` or at `}` only when no lend of it is alive. The
error is "`buf` is lent: `r`, left at line N, is still alive". It is the
only error needed: a lend that never dies is a value never consumed, and
the cell that cannot die says where it went.

### L6. Layout and content of a `mut`

`mut T -> U` needs `T` and `U` to have the same layout: the same type
once the erased indices are removed, with every array length in them
decided equal by 3.1. `mut Vec(T, items) -> Vec(T, set_nth(items, i, x))`,
`mut Ptr([T; n], id) -> Ptr([T; nat(count)], id)` and `mut Option(Ptr(Node,
id))` pass; `mut u64 -> Str`, `mut Ptr(T, id) -> T` and `mut [T; n] -> [T;
nat(count)]` are the error "`U` does not fit the cell of `T`".

In the result type of a function, the name of a `mut` parameter denotes
the exit content of its cell; in the parameter list it denotes the entry
content. So `fill: function (n: u64, buf: mut [u64; nat(n)], value: u64)
-> Eq(buf, [value; nat(n)])` says what it leaves, and `move_array ->
(moved: Eq(dst, src), emptied: Eq(src, [.Uninit; n]))` reads `src` on
the right of `moved` as the entry content, since a fact about an entry
content is written where the entry is: as a parameter. An out parameter
is a `mut T` with `Eq(p, .Uninit)` as a parameter and the content in the
result; a cell that is `.Uninit` has the layout of its type, so it fits.
A function with a `mut` parameter runs even when its result is a fact
(`marks.md` R1).

### L7. Loops, threads and lambdas

A lend made outside a loop and used inside it dies after the loop. A
lend made inside the body dies inside the body, on every turn, unless
the body stores it in a state; then the state's type mentions the cell,
and the cell is lent as long as the loop runs and the state lives after.
An owner with a lend alive is not a state that `self` moves (`cells.md`
C1). A loop body captures a `ref` as it captures any `*` variable.

A lambda captures no lend: what its body reads through goes in as state.
A body given to `spawn` takes its state as an argument, and a lend in
that state comes back in `T`, or the `Thread(T)` would hide it; `join`
gives it back under a name, and L5 ends it. `host.md` A4 writes the
example.

### L8. Prefixes

Order: mark, `ref` or `mut`, `const`, type. Out of order is a syntax
error. In order, each combination is one of these, and the rest are
errors:

| prefix | on | result |
|---|---|---|
| `0` | any type but `const T` and `Type` | erased |
| `0` | `const T` | error: a key is erased at the call already |
| `1` | a type of class `*`, `ref const e` | a copyable value consumed once |
| `1` | a type of class `1`, `ref T`, `mut T` | error: redundant |
| `1` | `function` | a function called exactly once (`marks.md` R1) |
| `*` | `Type`, `type` | a set of types (`marks.md` R3), a declared class |
| `*` | any other type | error: a type is `*` by itself or cannot be |
| `ref` | a cell of class `1` or `*`, a `Ptr(T, id)`, a `1` token | a reader |
| `ref` | `ref T`, `mut T`, `0 T` | error |
| `mut` | a cell of class `1` or `*`, a `1` token | a writer; `mut T -> U` when the type changes |
| `mut` | `ref T`, `mut T`, `0 T` | error |
| `const` | an expression the checker computes; the type of a binder, as a key | `const.md` |
| `const` | a `Ptr(T, id)` or a cell | error: a cell is allocated, never known |
| `ref const e` | computed content | the frozen reader, class `*` |
| `const ref e`, `mut const e` | | error: write `ref const e`; nothing computed is written |

### L9. Cost

A lend is one word, the address, or nothing for a token. `f(ref x)` and
`f(mut x)` pass the address, which is what `f(x)` passes today for an
owned value of more than two words that comes back (section 5); a `*`
value of any size is copied by `f(x)` and not by `f(ref x)`. `x = f(x)`
stays the register form for a value of at most two words, and `mut`
passes an address, so for a `u64` the consume-and-return form is the
faster one. Nothing is moved back and nothing is written. A local that
is lent gets an address, as in C. The identities, the dying: nothing.
The C prototype of a lend is `cells.md` C9's.

### L10. Removed

- `&`, in every position, and the row of `&` in the prefix table.
- `&` before the name of a binder. `binder ::= name : type [ = expr ]`.
- Writing through a lent value whose type hides content.
  `traits.md` T5 changes: the state of an allocator is `mut A.State`.
- The reader count on an owner and its spelling; `Cell(X, out = k)`.
- `Fraction`, `whole`, `half`, `frozen`, `halve`, `rejoin`.
- "References" leaves the list of 2.1 of what does not exist. A lend is
  a value that dies at its last mention.

## Examples

```
total = sum(ref buf.val, count = 4);   // buf: Ptr([u64; 4]); its cells are read by the call, then whole
fill(n = 4, mut buf.val, value = 0);   // written by the call, then whole and known: [0; 4]
buf[0] = total;

r = ref buf.val;
a = r[0];
b = buf[0];                            // the owner reads too
buf[0] = 5;                            // ok: r is not mentioned after line 2

r = ref buf.val;
buf[0] = 5;                            // error: buf is lent to r, still used at line 3
a = r[0];

r = ref buf.val;
s = ref buf.val;                       // two readers, fine
fill(n = 4, mut buf.val, value = 0);   // error: buf is lent to r and s

// k readers of one buffer, one per thread, kept in a fixed array of handles
pending: [Thread(ref [u64; 1024]); k] = loop (i: u64 = 0, pending: [Option(Thread(ref [u64; 1024])); k] = [.None; k]) {
    .Yes(_) = i < k else { .No(_) { all_some(pending) } };
    t = spawn(ref host, state = ref buf.val, body = function (r, host) { sum(ref r, count = 1024); r });   // -> ref [u64; 1024]
    pending[i] = .Some(t);
    self(i = i + 1, pending)
};                                     // pending mentions buf: buf is read-only
join_all(ref host, pending);           // pending consumed; every lend died inside
buf[0] = 9;                            // nothing alive mentions buf

pub Writer = type (T: 1 Type, n: Nat) {
    Writer(view: mut [T; n], index: u64),
};
w = .Writer(view = mut buf.val, index = 0);   // buf closed while w lives
w = put(w, item);
last = take(w);                        // w consumed: view dies, buf holds [T; n], the content take's result states
buf[0]                                 // ok

pub Cursor = type (T: * Type, n: Nat, items: List(T), seen: Nat) {
    Cursor(view: ref [T; n], index: u64, index_ok: Eq(Nat, nat(index), seen), fits: Le(length(items), n)),
};

cursor = .Cursor(view = ref vector.buf.val, index = 0);   // n = nat(cap), fits from cap_ok
(first, cursor = cursor) = next(cursor, in_bounds = _);
(second, cursor = cursor) = next(cursor, in_bounds = _);
.Cursor(view) = cursor;                // view is not mentioned again: vector.buf is whole

table = ref const crc_table();         // ref [u64; 256], class *, never dies, in .rodata
greeting = "hello";                    // ref Str, the same

// set and fill: cells.md, examples

pub binary_search = function (
    T: * Type,
    items: List(T),
    id: Region,
    A: Allocator(id),
    vector: ref Vec(T, items, id, A),
    key: T,
    ord: const Ord(T),
    sorted: Sorted(T, ord.less, items),
) -> Found(T, items, key) {
    count = vec.size(ref vector);
    loop (lower: u64 = 0, upper = count, upper_ok: Le(nat(upper), length(items))) {
        .Yes(_) = lower < upper else { .No(_) { .None } };
        mid = lower + { upper - lower } / 2;
        (got = found, same = found_eq) = vec.get(ref vector, index = mid);
        ...
    }
};
```

## What each document does

`lang.md`:

- 2.1: `ref expr`, `mut expr`, `ref type`, `mut type -> type` in the
  grammar; `ref` and `mut` reserved; "references" out of the list of
  what does not exist; the order of prefixes.
- 2.3: the `U` of a `mut` is elaborated with the result type; the name
  of a `mut` parameter in the result is its exit content.
- 2.5: `p: ref T` and `p: mut T -> U` in a signature; L3, L4; a lambda
  captures no lend; a loop body captures a `ref`.
- 2.7: L5, dying after a statement.
- 2.10: a pattern on a reader and on a writer (L4).
- 2.14: L7.
- 4.5: L7; the row "always calls it once" gains "a lend goes in by move
  and comes back in `T`".
- 4.6: rewritten: two lends instead of a fraction; alive instead of a
  count; `ref const` instead of `frozen`; the sentence on borrowing
  through a lambda goes.
- 5: L9; the C prototype of a lend.
- 8: the errors of L3 to L7.

`rationale.md` 4.6: "Why" above, and the rejected list.

`marks.md` R1 and R2, `const.md` K1 and K3, `traits.md` T5, `host.md`
A3 and A4, `extern.md` E1 and E2: as noted in each.

`std/`: `ref Heap` and `ref Host` on the type; `vec.get`, `vec.size`,
`binary_search` with `vector: ref Vec(...)`; `vec.set`, `vec.push`,
`vec.grow` with `vector: mut Vec(...) -> Vec(...)`; every allocator
operation with `state: mut A.State`; `Fraction`, `halve`, `rejoin` go
with `cells.md`; string literals as `ref Str`.

## Open

- Nothing of the rule.
