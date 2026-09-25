### 2.10 Cells and paths

**A cell.** A binder whose type has a size is a cell: a parameter, a
local, a loop state. So is what a `Ptr` points to, and each element of an
array. The checker keeps the **content** of every cell: a value of
`Cell(T)` of the prelude, which is `.Uninit` or `.Init(v)` with `v: T`. A
`0` binder has no cell.

```
pub Cell = 0 type (T: Type) { pub Uninit, pub Init(value: T) };
```

The program writes `.Uninit`, and the checker writes `.Init`: a `T` where a
`Cell(T)` is expected is its `.Init`, and so is a constructor `.C(...)` of
`T` where a `Cell(T)` is expected, so `Eq(p.val, .Node(item, next))` reads
`.Init(.Node(item, next))`. The printer shows `v`, never `.Init(v)`.

- A binding `x = e;` makes a full cell. `alloc` makes an empty one
  (section 4.2). A parameter's cell, and every cell reachable from it
  through `val`, is full on entry, with a value the checker does not know,
  unless a parameter states its content with an `Eq` on its path:
  `empty: Eq(ptr.val, .Uninit)`. A content stated for a `1` cell is what
  `free` needs.
- `x` where a `T` is expected reads the content, and the content has to be
  full. A read of a `*` copies and leaves it. A read of a `1` moves it out
  and leaves `.Uninit`, and the erased shadow of the value stays for proofs
  (rule 1 of 1.3). A read of a cell that is not full is the error "`x` is
  uninit since line 12, where it was moved" (LUS4005).
- `x = e;` writes `e`. The content has to be `.Uninit`, or of class `*`: a
  write over a full `1` would drop it. The type of the cell may change when
  its layout does not. A rebind that changes the layout is a new cell with
  the same name, and only a local may.
- A cell dies at the `}` of its scope, or at `free`. Its content has to be
  `.Uninit` or of class `*` then. Otherwise it is the error "`x` holds a
  `Vec`: it cannot be dropped", or "cannot be freed" (LUS4006).
- A cell with a lend alive on it, or on a path inside it, is not written,
  moved, consumed or freed (section 4.6).

In an erased position a cell is its content (rule 1 of 1.3). `.Uninit` is a
value of `Cell(T)` and nothing else: it stands in facts and in
`[.Uninit; n]`, never as a runtime value (section 2.11).

```
y: u64 = 7;
z = y;                                         // copies: y is still 7
y = 8;                                         // writes

.Some(value = (p, empty = empty)) = alloc(state = mut heap, X = u64) else {
    .None { ... }
};
p.val = 7;                                     // empty says p.val is .Uninit
seven = p.val;                                 // 7, and p.val stays 7: u64 is `*`
free(state = mut heap, ptr = p);               // the cell is forgotten, as free asks

.Some(value = (p = slot, empty = empty)) = alloc(state = mut heap, X = Vec(items)) else {
    .None { ... }
};
slot.val = numbers;                            // numbers moves in
numbers = slot.val;                            // and out: slot.val is .Uninit
free(state = mut heap, ptr = slot);            // .Uninit, as free asks
```

**Forgetting.** A content of class `*` may be forgotten. Where a fact or a
parameter asks `.Uninit` of a cell of class `*`, the checker empties the
cell first, and the fact then holds: that is the first `free` above. It is a
change of the content, as a write is, and not an equation. `Eq(.Init(v),
.Uninit)` is false and stays false.

**Paths.** A path is a variable followed by steps. There are two steps:

- `x.f`, the field `f` of a record content, or the field `val` of a `Ptr`,
  which is the cell the pointer points to;
- `x[i]`, cell `i` of a content of type `[T; n]`.

A path names a cell. It is read, written and lent as a variable is. A path
through a lend, `r.len` or `r[i]`, names a cell inside the cell the lend
lends (section 4.6).

A module is a value, and its fields are its `pub` names: `std.vec.push`,
and `vec.push` after `vec = std.vec;`, are field paths. A field path on a
definition whose value is a module reduces to the field (section 2.9).

**Records.** For a type with one constructor, and for a tuple, `v.field`
names one field of `v`. A path may go deeper: `v.inner.field`. It needs the
constructor to be visible (section 2.9), so outside its module a resource
still leaves only through an exported function.

**A record is its fields.** Usage is counted per path:

- `v.field` is a use of that path and of no other. A `*` or `0` field is read
  any number of times. An owned field is moved out, once.
- `v` by itself is one use of every field of `v`.
- Every owned path must reach exactly 1, and the branches of a `match` must
  agree path by path.

**Rebind.** A local of scalar or record type holds its value where the
backend wants, in registers or in a slot. `v.field = e;` on such a local
rebinds that path, and only that path. Like every rebind it may change the
type. A use of `v` as a whole is the constructor applied to the fields as
they are now, checked in one go, so fields that depend on each other may be
replaced one after the other and the error, if any, is at the whole use. A
field that was moved out and not put back makes the whole use an error that
names the path. A rebind inside a `match` branch or a `loop` body does not
reach the enclosing block (section 2.7).

What this adds to the core is projection: `v.field` is the field of a tuple
or of a constructor application, and is stuck on anything else. A type needs
it, since `Lt(nat(vector.len), nat(vector.cap))` has no block to bind the
fields in. There is no rule that makes `v` equal to its constructor applied
to its projections. A pattern binding, `.Vec(len, cap, buf) = vector;` or
`(first, second) = pair;`, is what teaches the checker that, and from there
on `vector.len` is `len`. A path is for a type with one constructor that
refines no index; any other value is taken apart with a binding. A lambda
that mentions `v.len` in a type captures that field and not `v`. At
runtime a path on a local is a register or a move.

A binding pattern may have a path where it has a name, and that position
writes the path, as `path = e;` does:
`(got = best.item, same = best_eq) = vec.get(ref vector, index = mid);`.

**A pattern on a lend.** A pattern on a reader, `.Vec(len, buf) = vector;`
with `vector: ref Vec(items)`, or `match ref` (section 2.6), binds the `*`
fields as values, the `1` fields as readers of their cells and the `0`
fields as values. Nothing moves. A pattern on a writer, with
`vector: mut Vec(items)`, moves every runtime field out of the cell, which
becomes `.Uninit` field by field, and binds the `0` fields as values.
`vector = .Vec(...)` writes the whole back. The same holds of `match mut`.
Section 5 makes the two nothing when the fields did not move.

**`val`.** A `Ptr` has one field, `val`, the cell it points to. Under a `.f`
or a `[i]` that a `Ptr` has not, one `val` is implied: `p.f` is `p.val.f`,
and `p[i]` is `p.val[i]`. Only one: `pp.f` with `pp: Ptr(Ptr(Node))` is the
error "`pp.val` is a `Ptr`: it has no field `f`; write `pp.val.f`"
(LUS2011). When the pointee has a field `val`, `p.val` is the `Ptr`'s and
`p.val.val` the pointee's: the pointer's own field comes first. `p` alone is
the word. `p` where a `T` is expected is a type error, never a coercion:
`p.val` reads the cell.

**A record in memory.** A record in a cell is its fields in cells: `p.f` is
the cell of the field `f` inside `p.val`, the address of `p` and an offset,
`&p->f` in C. Usage is counted per path exactly as above. A read of `p.f`
needs that field full, and a read of `p.val` as a whole needs every field
full. A read of a `1` field moves it out, and that field alone becomes
`.Uninit`. After `x.f = e;` the content of `x` is the constructor applied
to the fields as they are now. After `x[i] = e;` it is
`update(content, nat(i), e)`.

A write to a field has to leave the fields after it well typed. When the
type of a later field mentions `f`, as `buf_ok` mentions `buf` in a `Vec`,
and 3.1 does not decide that it still holds, the write is the error
"`buf_ok` depends on `buf`: take `vector` apart" (LUS4007). A `mut` on a
path, `g(h = mut x.f)`, and a write to any path under `f`,
`x.f.val[i] = e;`, are a write to `f` for this rule. A write to a field of
a record cell whose content is `.Uninit` is refused (LUS4005): the record
is written whole.

Erased fields and fields with no size occupy no cell. A path to one is a
projection of the content, in erased positions only, and never a load. A
variant has a tag and is read whole.

A record that a write would break is taken apart, written, and put back.
`set` in `vec.lus`:

```
pub set = function (
    T: * Type,
    items: List(T),
    id: Region,
    A: 0 Allocator(id),
    vector: mut Vec(items, A = A) -> Vec(set_nth(items, nat(index), value), A = A),
    index: u64,
    value: T,
    in_bounds: Lt(nat(index), length(items)),
) {
    .Vec(len, cap, buf, len_ok = len_ok, cap_ok = cap_ok, buf_ok = buf_ok) = vector;
    buf[index] = value;
    same_len = length_set_nth(items, nat(index), value);
    stored = set_nth_append(
        items,
        [.Uninit; sub(nat(cap), nat(len))],
        nat(index),
        value,
        in_bounds,
    );
    vector = .Vec(len, cap, buf);
};
```

`buf_ok` says `buf.val` is `append(items, [.Uninit; sub(nat(cap),
nat(len))])`. The store makes it `update` of that at `nat(index)` with
`value`, and `stored` says that is `append(items2, [.Uninit; sub(nat(cap),
nat(len))])` with `items2` the `set_nth`: the `buf_ok` of the new `Vec`.
`same_len` gives its `len_ok`. Taking apart and putting back is nothing;
the write is one store.

**Arrays.** `[T; n]` is a type: `n` values of `T` at consecutive addresses,
`n: Nat`. It has the class of `T`, and `[T; 0]` is `*`. Its layout is `n`
times the layout of `T`, so as a local, a field or a tuple entry `n` has to
be a closed term, or it is the layout error of section 5: "`[u64; count]`
has no layout here: `count` runs; allocate it". Behind a `Ptr` it may be
anything: `alloc_array` gives `Ptr([T; nat(count)], id)`. Two array types
have the same layout when 3.1 decides their lengths equal.

The content of a `[T; n]` is a `List(Cell(T))` of length `n`. The checker
knows that length, and it is the one equation of an array it takes on
trust, `array_len` of `memory.lus`:

```
pub extern array_len: 0 function (T: Type, n: Nat, a: 0 [T; n]) -> Eq(length(a), n);
```

A ghost of type `[T; n]`, as `a` is here, is its content, and so is an
array cell in an erased position. A `List(T)` where a `List(Cell(T))` is
expected is the list of its full cells, `cells(items)`, and the printer
shows `items`.

`x[i]` with `i: u64` owes `Lt(nat(i), n)`, a hole of 3.1. The state at `i`
is `cell_at(content, nat(i))`, brought to a constructor by the steps of 3.1.
`x[i]` and `x[j]` are one cell unless 3.1 decides
`Not(Eq(nat(i), nat(j)))`. A lend of `x[i]` beside a write to `x[j]`, or two
lends that it makes one cell, are then the error "`buf[i]` may be `buf[j]`,
written at line 8: neither is decided", with the counterexample (LUS4008).

```
.Some(value = (p = buf, fresh = fresh)) = alloc_array(state = mut heap, count = 4, T = u64) else {
    .None { ... }
};                                             // fresh: Eq(buf.val, [.Uninit; 4])
buf[0] = 10;                                   // buf.val[0]
buf[1] = 20;
total = buf[0] + buf[1];                       // 30
x = buf[2];                                    // error: buf[2] is uninit
```

**`Ptr(T, id)`.** The pointer of the library, which the checker and the
backend know, as they know `u64`:

```
pub extern Ptr: function (T: 1 Type, id: Region = heap, whole: Whole = .Whole) -> 1 Type;
pub Whole = 0 type { pub Whole, pub Part(of: Nat, from: Nat) };
```

`Ptr(T, id)` is one word, the address of a cell of `T` that the allocator
with identity `id` gave. It is never null: `Option(Ptr(T, id))` is one word
too, `.None` the zero (section 5). It is of class `1`: it is the right to
free, it is freed once, by the `free` of that allocator (section 4.2), or it
is the error "`p` holds a cell of `heap`: it cannot be dropped". `id` is an
erased index, a `Region`: the declared constant `heap`, or the identity of
another allocator, and the type then mentions it (section 4.7). `whole` is
`.Whole` for what an allocator gave, and `.Part(k, o)` for a piece of an
allocation of `k` cells that starts at cell `o`. A piece is not freed: it
is joined back.

Every `Ptr` also carries the identity of its allocation: an erased index
that is never written and that unification finds. `alloc`, `alloc_array`,
`alloca` and an `extern` that returns a `Ptr` make a fresh one at each call.
`split`, `join`, `whole` and `resize` keep it. So two pieces of two
allocations never join.

`Ptr(T, static)` is of class `*`, by a rule of the checker: nothing frees
static memory or a device register. It needs `T` of class `*`, or two
copies would move one `1` out twice (LUS2019). Its content is never known:
a read of it is never checked for fullness, gives a value the checker knows
nothing of, and no fact is read from it; a write needs nothing, since the
hardware may change the cell with no write. Its reads and writes are
`volatile` (section 5). `extern UART0: Ptr(u64, static);` is a value form,
and so is a constant offset on it (section 2.15).

A `Ptr` moves as a word. Passing `p` passes the cell with its right to free.
`Ptr(Ptr(T, id), id)` is a pointer to a pointer, and
`Ptr([Ptr(Node(id), id); n], id)` an array of them.

A `Ptr` that is a field of an erased value, or a ghost, names no cell of the
program: its `val` is stuck, and facts equate it (rule 1 of 1.3). `Holds`
in `chain.lus` says what a node holds this way:

```
Cons(
    p: Ptr(Node(id), id),
    item: u64,
    next: Option(Ptr(Node(id), id)),
    tail: List(u64),
    is: Eq(p.val, .Node(item, next)),
    rest: Self(next, tail),
): Self(.Some(value = p), .Cons(item, tail)),
```

**Cutting and mending.** An array behind a `Ptr` is cut in two and mended
by externs of `memory.lus`, and moved by one more:

```
pub extern split: function (
    T: 1 Type,
    n: Nat,
    id: Region,
    w: Whole,
    buf: Ptr([T; n], id, w),
    at: u64,
    fits: Le(nat(at), n),
) -> (
    left: Ptr([T; nat(at)], id, part_of(w, n, 0)),
    right: Ptr([T; sub(n, nat(at))], id, part_of(w, n, nat(at))),
    cut: Eq(left.val, take(nat(at), buf.val)),
    rest: Eq(right.val, drop(nat(at), buf.val)),
);

pub extern join: function (
    T: 1 Type,
    m: Nat,
    n: Nat,
    id: Region,
    k: Nat,
    o: Nat,
    left: Ptr([T; m], id, .Part(k, o)),
    right: Ptr([T; n], id, .Part(k, add(o, m))),
) -> (p: Ptr([T; add(m, n)], id, .Part(k, o)), mended: Eq(p.val, append(left.val, right.val)));

pub extern whole: function (T: 1 Type, k: Nat, id: Region, p: Ptr([T; k], id, .Part(k, 0)))
    -> (q: Ptr([T; k], id), same: Eq(q.val, p.val));

pub extern move_array: function (
    T: 1 Type,
    n: Nat,
    count: u64,
    same: Eq(nat(count), n),
    src: mut [T; n],
    dst: mut [T; n],
    room: Eq(dst, [.Uninit; n]),
) -> (moved: Eq(dst, src), emptied: Eq(src, [.Uninit; n]));
```

`part_of(w, n, o)` is `.Part(n, o)` when `w` is `.Whole`, and
`.Part(k, add(o', o))` when `w` is `.Part(k, o')`: a piece of a piece names
the allocation and its own offset. `split` is an addition, one instruction.
`join` asks `right` to start where `left` ends, in one allocation, and
gives back one piece; `whole` gives back the right to free when the piece
is the whole allocation. Both are instructions that emit nothing.
`move_array` is `memmove` of `count` cells: in its result `src` and `dst`
are the contents the two cells are left with, and `src` in `moved` the
content it had (section 2.3). These, `alloc`, `free` and `array_len` are
the trust boundary of memory: the iterated separating conjunction of
`array_v` of ATS, stated once.

```
// buf: Ptr([u64; 4]), as alloc_array gave it
(left, right) = split(buf, at = 2);            // Ptr([u64; 2], heap, .Part(4, 0)), and .Part(4, 2)
fill(n = 2, buf = mut right.val, value = 1);   // right.val is [1; 2]
(p = joined) = join(left, right);              // Ptr([u64; 4], heap, .Part(4, 0))
(q = buf) = whole(p = joined);                 // Ptr([u64; 4]): the right to free again
```

**Writes that memory keeps.** A write to a local of scalar or record type
is a rebind, scoped as section 2.7 says. A write to a cell that memory can
change, the cell a `Ptr` or a lend points to at any depth, or an array,
reaches memory, in a branch or a loop body as anywhere. After a `match` or
a `loop` statement, the content of such a cell is the one that every branch
that falls through leaves, when those are equal by conversion. Otherwise
the checker knows nothing of it after the statement, and a later write
makes it known again. An array that a loop fills carries its content as a
`0` state (section 2.14).

**A type that holds a lend.** A `ref T` and a `mut T` carry the identity of
the cell they lend (section 4.6). A `type` with a field of lend type has
that identity as an implicit index of its own, one per such field, never
written and found by unification: `Cursor(view: ref [T; n], ...)` mentions
the array that `view` reads, and while a `Cursor` is alive, so is the lend.

**The one fact about memory the checker knows.** A record in a cell
occupies the cells of its fields, and an array of `n` cells is `n` cells
side by side. `Ptr` and `[T; n]` are the two names it knows it for. It
cannot be a library: a library would state, for each record, where each
field is, in an `extern` written by hand, and a wrong offset there is a
memory bug inside the trusted base. Here a new record adds no `extern`. The
layout it relies on is the one of section 5: the runtime fields in the
order they are declared.

## 3. Proofs

A proposition is an inductive type. A proof is a value of it, in an erased
position. Proofs come from five places:

- library lemmas: total definitions, checked like any other code. The prelude
  proves every lemma it states;
- a runtime decision: a function returning `Dec(P)`, whose `.Yes` branch
  brings an erased proof of `P` into scope and whose `.No` branch brings an
  erased refutation. At runtime `Dec` is one tag;
- a `match`: each branch refines the context by the indices of the
  scrutinee's type, and has the hypothesis `Eq(e, .C(fields))` between the
  scrutinee and its constructor (section 2.6);
- a declaration whose type is a proposition: an assumption about the
  machine, such as `u64_bound`. These are the only unproved statements in a
  program;
- a hole `_`, for what the checker decides: linear arithmetic (section 3.1),
  `Empty` from the hypotheses (3.1), equalities (3.2) and `NoSize` (3.3). A
  hole whose type is a function type to one of those is decided the same
  way, under the parameters, which are hypotheses like the rest of the
  scope: the laws `trans` and `total` that `ord.of_u64` leaves out are found
  so (section 4.7).

Carrying a proof next to a value is a tuple with a `0` field:
`(got: T, same: Eq(got, stored))`. It erases to just the value.

Transport is `cast`: `match eq { .Refl { value } }` on an erased `Eq`,
allowed by rule 5 of 1.3, compiling to `value`.

### 3.1 Decided arithmetic

A hole `_` in an erased position (section 2.3) whose expected type is
`Eq(a, b)` over `Nat`, `Le(a, b)`, `Lt(a, b)`, `Not` of one of these, or
`Empty`, is decided by the checker instead of being read as a proof:
`mid_ok: Lt(nat(mid), length(items)) = _;`. A `Lex` over these (section 2.8)
is decided as its two cases.

- **Terms.** `Nat` literals, `.Zero`, `.Succ`, `add`, `sub` (truncated) and
  `half` are interpreted. Any other term of type `Nat` is an atom:
  `nat(len)`, `length(items)`.
- **Hypotheses.** Every erased variable in scope whose type has one of the
  goal forms; every such field that a pattern matched with `_` or left out
  (section 2.6); the erased fields of a record in scope (section 2.10); the
  equations that operators leave behind (section 2.12); the fact a
  statement `e;` leaves (section 2.7); and the hypotheses of each branch:
  its `Eq(e, .C(fields))` and the index equations that unification left
  open (section 2.6). An `Eq` between terms that are not `Nat` identifies
  atoms: with `Eq(a, b)` between two `u64` in scope, `nat(a)` and `nat(b)`
  are one atom. A `Not(Eq(a, b))` between two `u64`, which is what the
  `.No` branch of `==` gives, says that `nat(a)` and `nat(b)` differ.
  `nat_inj` in `machine.lus` is the assumption behind that reading.
- **Built in.** `Lt(nat(x), pow2_64)` for every atom `nat(x)`.
- **When.** The goal is decided last, after unification has fixed the
  expected type, so a hole can stand for a field or an argument whose type
  depends on its neighbours.

A fact that `_` matched, or that a pattern left out, is a hypothesis as a
named one is, with no name: it cannot be mentioned, and `_` still binds
nothing. A field whose type is not a goal form, a proof of `Acc` or a lemma
about `List`, is dropped: the procedure could not read it, and a fact
outside the fragment is used by name, through a lemma.

`Empty` has no atoms, so every hypothesis is set aside from it, and what is
decided is that the hypotheses contradict each other. `absurd()` asks it
(section 2.6). The certificate refutes the hypotheses alone, and the
counterexample is a model of them.

This fragment is linear integer arithmetic with division by a constant, which
is decidable. A hole of these types therefore has two outcomes and no third:
the goal holds, or the error is a counterexample, an assignment of numbers to
the atoms that satisfies the hypotheses and breaks the goal. There is no
timeout and no heuristic, and a goal outside the fragment (a product of two
variables, a fact about `List`) is rejected for that reason and proved by a
lemma as before.

The procedure always ends, and its cost is said here. `sub` is truncated, so
each `sub` in play is two cases, and in the worst case the work doubles
with each one. Two things keep it small, and neither loses a proof. A `sub`
is split only when the goal is not decided without it. And the hypotheses
that share no atom with the goal, directly or through other hypotheses, are
set aside and only checked for a contradiction among themselves. `half(n)`
costs one unknown `h` with `2h <= n <= 2h + 1`, and no case. A fact with no
name is a hypothesis like the others, so it is never free: a `Not(Eq)` or a
truncated `sub` in it is a case split in whichever group it lands. The
repair for a slow goal is a lemma, as for a named fact.

Atoms are opaque, so a counterexample may give `length(items)` and
`length(.Cons(item, items))` numbers that no list has. The goal is then true
and outside the fragment: the missing fact is a lemma, and once it is in
scope as a hypothesis the hole closes.

The error lists the hypotheses it read by name, and one with no name by
where it comes from: "the proof of `i < n` bound by `_` at line 12", "the
hypothesis of the branch `.Succ(n)` at line 30" (LUS3001).

The procedure does not build a term of `Le` and `Eq`: closed `Nat` values are
binary and a unary derivation about `2^64` cannot be written down. It builds
a **certificate**, and a separate small checker verifies it. A certificate
is a tree of four steps over the hypotheses and the negated goal, read as
inequalities between unknown numbers; for `Empty` there is no goal to
negate. Add inequalities, each multiplied by a number that is not negative.
Divide an inequality by a common factor of its coefficients and round the
constant. Split on `t <= c` or `t >= c + 1` for a term `t`, with one
subtree for each side. End a branch at `0 <= -1`. Two readings feed those
steps: a truncated `sub(a, b)` is an unknown `d` with two guarded facts,
`d = a - b` when `a >= b` and `d = 0` when `a < b`, and a step uses one once
its guard is an inequality in hand; `Not(Eq(a, b))` over `Nat` is
`a != b`, and a branch may end where `a <= b` and `a >= b` are both in
hand. Checking a certificate is multiplying and adding big integers, a page
of code, and that page is the trusted part. The search that finds it is not
trusted.

In the core the filled hole is a `decided` term: the goal, the hypotheses it
used and the certificate. The certificate speaks of the atoms as unknown
numbers, so it stays valid whatever the atoms turn out to be later. Two
`decided` terms with the same goal are the same term, whatever they used:
`nth(items, index, _)` written twice is one value. It produces no code, like
every other proof.

**Contents.** The content of an array is a list of cells (section 2.10),
and what a read needs is the cell at an index. Before a goal is decided,
and before a read is checked, the checker brings every `cell_at` and every
`length` of a content to a constructor where it can, by these steps. Each
asks 3.1 for its condition and uses the decided proof:

- `cell_at(update(c, i, v), j)` is `v` when 3.1 decides `Eq(i, j)` and
  `Lt(j, length(c))`, and `cell_at(c, j)` when it decides `Not(Eq(i, j))`;
- `cell_at(append(l, r), i)` is `cell_at(l, i)` when 3.1 decides
  `Lt(i, length(l))`, and `cell_at(r, sub(i, length(l)))` when it decides
  `Le(length(l), i)`;
- `cell_at([e; n], i)` is `e` when 3.1 decides `Lt(i, n)`;
- `cell_at(take(n, c), i)` is `cell_at(c, i)` when 3.1 decides `Lt(i, n)`,
  and `cell_at(drop(n, c), i)` is `cell_at(c, add(n, i))`;
- `cell_at(cells(items), i)` is `.Init(nth(items, i, p))` when 3.1 decides
  `p: Lt(i, length(items))`;
- `length(update(c, i, v))` is `length(c)`, `length(append(l, r))` is
  `add(length(l), length(r))`, `length([e; n])` is `n`,
  `length(cells(items))` is `length(items)`, `length(take(n, c))` is `n`
  when 3.1 decides `Lt(n, length(c))`, `length(drop(n, c))` is
  `sub(length(c), n)`, `length(set_nth(items, i, v))` is `length(items)`,
  and `length(a)` of the content of a `[T; n]` is `n` (section 2.10).

When 3.1 decides neither `Eq(i, j)` nor its negation, the goal is checked
twice, once under each, as 3.1 splits a `sub`. It holds when both sides
hold, or give the constructor it needs. Otherwise the error shows the side
that fails and its counterexample (LUS4008). A goal that needs more than
eight such splits is refused as a limit of the compiler, not of the
language (LUS9006, section 8).

A cell is **full** when the closure of 3.2 over `cell_at(content, i)`, after
these steps, holds a term `.Init(v)`, and then `v` is what a read gives.
`cell_at` and `update` are total: out of range, `cell_at` is `.Uninit` and
`update` changes nothing. No proof stands inside them, so the congruence of
3.2 applies at every position. The bound of an index is owed by the path
(section 2.10), not by these functions. Each step is a lemma of the prelude,
`cell_at_update_same`, `cell_at_append_left` and the others, so what the
checker builds is a term the core checks, and the trusted base gains
`array_len` alone.

`get` in `vec.lus` is one read:

```
pub get = function (
    T: * Type,
    items: List(T),
    id: Region,
    A: 0 Allocator(id),
    vector: ref Vec(items, A = A),
    index: u64,
    in_bounds: Lt(nat(index), length(items)),
) -> (got: T, same: Eq(got, nth(items, nat(index), in_bounds))) {
    any_bound = nth_same(items, nat(index), in_bounds, _);
    (got = vector.buf[index])
};
```

`vector.buf[index]` owes `Lt(nat(index), nat(vector.cap))`, which 3.1
decides from `in_bounds`, `len_ok` and `cap_ok`. Its cell is
`cell_at(vector.buf.val, nat(index))`, and `buf_ok` makes the content
`append(cells(items), [.Uninit; sub(nat(vector.cap), nat(vector.len))])`.
The `append` step goes left, since `length(cells(items))` is `length(items)` and
`in_bounds` says `nat(index)` is below it. The `cells` step gives
`.Init(nth(items, nat(index), p))` with the decided `p`: the cell is full,
and `got` is that element. `same` asks it with `in_bounds` in the place of
`p`, and `any_bound`, the lemma instance that says `nth` does not depend on
its bound, closes it by 3.2: its `_` is decided to the same `p`.

There is still no SMT solver.

### 3.2 Decided equality

A hole whose expected type is `Eq(a, b)`, at any type, is decided by
congruence closure over the `Eq` hypotheses in scope. The hypotheses are the
ones of 3.1: erased variables, the facts `_` kept, erased fields of records
in scope, equations left by operators, and the hypothesis `Eq(e,
.C(fields))` of each branch (section 2.6).

- Both sides and every hypothesis are first brought to normal form by
  computation. Computation includes the externs of `machine.lus` on
  literals, so `nat(add_u64(a = 1, b = 2).sum)` and `3` are equal by it
  (section 2.15), and the steps of the contents of 3.1. The closure itself
  does not compute.
- `a` and `b` are equal when the hypotheses say so up to symmetry,
  transitivity and congruence: equal functions applied to equal arguments.
- Two `Nat` arguments in the same position count as equal when 3.1 decides
  `Eq(x, y)`. It is asked, it never asks back.
- Congruence is taken at the argument positions that nothing depends on: no
  later parameter's type and not the result type mentions that parameter.
  `cong` of the prelude proves exactly these steps. At a position that
  something depends on, such as `items` and `index` of
  `nth(items, index, in_bounds)`, the two arguments have to be equal by
  computation. A lemma covers the rest, once for each such function:
  `nth_same`.

Ground congruence closure is decidable and needs no heuristic, so this too
is a proof or an error, and the error shows the two normal forms and the
first place where they differ. It emits a term, a chain of `trans`, `sym` and
`cong` that the core checks, so it adds nothing to the trusted base. Its
arithmetic leaves are the `decided` terms of 3.1.

A lemma is used by bringing the instance into scope:
`grown = length_append(items, .Cons(item, .Nil));` in `push` of `vec.lus`.
The program says which facts matter and the checker chains them. No rule
about `List` is built in, so there is no set of rewrite rules to choose or
to keep confluent. The one exception is the steps of the contents of 3.1:
they rewrite `cell_at` and `length` over the lists that are the contents of
cells, which the checker makes itself, and each of them is a lemma of the
prelude, so the chain stays a term the core checks.

### 3.3 No size

`NoSize(T)` in the prelude says that a `T` occupies nothing at runtime. A
hole of that type is decided by looking at `T`:

- a declared type has a size when it is in the backend's table, `u64` and
  `Ptr`, and none otherwise: `Heap`, `Host`, `Region`. `Str` has none of its
  own: its bytes are held behind a lend or a `Ptr` (section 2.2);
- a `Ptr` has a size, one word, whatever it points to. A `ref T` and a
  `mut T` are one word, and have no size when `T` has none: a lend of a
  token is nothing. A `[T; n]` has no size when `T` has none;
- a tuple type has no size when every runtime field has none;
- a `type` has no size when every runtime field of every constructor has
  none, `Self` counting as having none, and no two constructors have result
  types that unify. `Self` is the former at the same parameters of type
  `Type` or of a family type, whatever its value parameters and indices,
  since a size cannot depend on an erased value: `Self(T)` inside `.Cons`
  of `List`, `Self(next, tail)` inside `.Cons` of `Holds` in `chain.lus`.
  `Box(u64)` inside `Box(Box(u64))` is not `Self` and is read by the rules.
  `Eq`, `Acc`, `Unit`, `Empty` and `Holds` have no size. `Dec` and
  `Maybe` have one: `.Yes` and `.No` have the same result type, so it takes
  a tag to tell them apart;
- a function type has a size;
- a hypothesis `NoSize(T)` in scope counts. So does a hypothesis
  `function (x: A, ..) -> NoSize(S)`, for every type its parameters make
  from `S`: `flat: function (n: Nat) -> NoSize(R(n))` covers
  `R(.Succ(.Zero))`. Which `n` it is comes from matching `R(n)` against the
  type, first order, with the parameters of the hypothesis as the only
  unknowns: a name of the program is never solved by it. A parameter the
  matching does not bind leaves the hypothesis out: it may be one that
  nothing can supply. This is how a generic declaration states what it
  needs of its content.

Class and size are two questions. The class says how many times a value is
used, and the size how many bytes it takes. `Heap` is of class `1` and has
no size. `Unit` is of class `*` and has none. `u64` is `*` and has eight
bytes, and `stored: 0 u64` has none at that binder, since a `0` binder has
no bits.

Whether two result types unify is asked as in 2.6, with the fields of both
constructors as variables. An equation left open counts as "may unify", so
the type has a size and the error shows the equation. The types of a cycle
of forward declarations are taken to have no size while the cycle is looked
at, as `Self` is, and the answer stands when every one of them passes.

This is the judgment behind rule 5 of 1.3, behind the check on a
`0 function` (section 2.2), and behind the rule that such code produces
nothing (section 5). To pin a layout at the declaration, state it:
`holds_flat: NoSize(Holds(head, items)) = _;`.

### 3.4 Equal types

When a value of type `A` is used where `B` is expected, and the two are the
same type former applied to arguments that differ, the checker tries to
prove each pair of differing arguments equal by 3.1 and 3.2, and inserts the
`cast`. It does so only when both types are fully known, after the other
arguments of the call have been checked, and never for an argument of type
`Type`. On failure the error is the ordinary type mismatch, followed by the
equation it could not prove.

The cast goes one argument at a time, left to right. With `A` as
`F(a1, ..., an)` and `B` as `F(b1, ..., bn)`, the step for position `i` has
the family `function (x) { F(b1, ..., x, ..., an) }`: the arguments before
`i` already replaced, the ones after not yet. Each family has to be a type by
itself. When the type of a later argument depends on position `i` it is
not, and the checker tries nothing else: the error is the ordinary
mismatch, and the program writes the `cast` with its `Family`. `F` is a
`type`, a declared former, or a stuck call of a type former. Tuple types and
function types are compared as they are. `Ptr` and `[T; n]` are formers the
checker knows, and both are injective: unification takes `Ptr(a1, a2, a3)`
against `Ptr(b1, b2, b3)` apart into three equations, and `[T; m]` against
`[U; n]` into two, as it does a `type`.

```
(p = old_joined, mended = old_mended) = join(left = src, right = src_rest);
(q = spent, same = spent_same) = whole(p = old_joined);
```

In `grow` of `vec.lus`, `old_joined` is the old block mended after the move:
a `Ptr([T; add(nat(len), sub(nat(cap), nat(len)))], id, .Part(nat(cap), 0))`.
`whole` wants a `Ptr([T; k], id, .Part(k, 0))`. Unification takes `k` from
the array, and the two `Whole` arguments then differ: `.Part(nat(cap), 0)`
against `.Part(add(nat(len), sub(nat(cap), nat(len))), 0)`. That is
arithmetic with `cap_ok`, `Le(nat(len), nat(cap))`, in scope, and the
checker inserts the cast. Nothing runs either way: a `cast` compiles to its
argument, and the layout rule of section 5 is what makes that true. `cast`
is still written where the target type is written nowhere.

## 4. Resources

### 4.1 Private constructors

`Ptr`, `Heap`, `Host`, `Vec` and `Stack` are resources. Two things make one.
Its type is of class `1`, by declaration (`Ptr`, `Heap`, `Host`) or by a
field (`Vec` holds a `Ptr`, and `Stack` an `Option` of one), so every value
of it is used exactly once. And no constructor is reachable: either the type
is declared with `extern` and has no constructors, or its constructor is not
exported. Every value of such a type therefore comes out of a function, and
lands in a binder that the function's type controls.

A resource made of copyable data declares its class, and keeps its
constructor private: `Fd = 1 type { Fd(raw: u64) }`, taken apart only in
its module. A `* type` over a field of class `1` is an error at the
declaration (section 2.4), so a resource field cannot be made copyable by
mistake.

### 4.2 Tokens and capabilities

**`Host`.** `Host` is the root capability: the right to do anything
observable, and what every other capability opens from. It is a token, a
`1 Type` with no size, declared in `effects.lus`. `main` receives it lent
and has no value:

```
main = function (host: ref Host) { ... };
```

`main` has this type and no other (LUS6005). Everything the program can do
opens from `host`.

**Capabilities.** A capability is a `1 Type` with no size, and a lend of it
has none (section 3.3). It is lent to what reads it, and consumed by what
closes it. An effect is a function whose signature takes a capability. A
function whose signature takes none is one the checker may evaluate
(section 2.15). Which capability an effect takes is the library's choice:
the root, `puts(ref host, text = "hello")`, or one opened from it,
`vec.new(state = mut heap, cap = 16, T = u64)`. A branch opens from the
root or from another branch, by an `extern` or by a definition over one.
`effects.lus` declares the root and what opens from it:

```
pub extern Host: 1 Type;
pub extern puts: function (host: ref Host, text: ref Str);
pub extern exit: function (host: ref Host, status: u64);
pub extern open_heap: 0 function (host: ref Host) -> Heap;
pub extern close_heap: 0 function (host: ref Host, heap: Heap);
```

Order is the textual order of the statements (section 2.7). A capability is
lent and gives nothing back, so nothing is threaded.

**`Heap`.** `Heap` is the state of `malloc`, the allocator of the library
(section 4.7), and a token with no index. `main` opens one from the host
with `open_heap` and closes it with `close_heap`, and neither is code.
Allocating and freeing lend it, `state: mut Heap`, so a data-structure
library depends on `Heap` and not on the host. The state of another
allocator opens from what it is built on: a pool's from a `Heap`.

A resource never comes from nothing. A declared or top-level value of class
`1` is an error (section 2.2), and a function that returns one returns a
value of a type of class `1`, which its caller uses once, whatever it
consumed.

**Allocation.** An allocator gives and takes back cells by five operations,
the fields of `Allocator(id)` (section 4.7). For `malloc` they are the
externs of `memory.lus` over `Heap`:

```
pub extern alloc: function (X: 1 Type, state: mut Heap)
    -> Option((p: Ptr(X), empty: Eq(p.val, .Uninit)));

pub extern alloc_array: function (T: 1 Type, state: mut Heap, count: u64)
    -> Option((p: Ptr([T; nat(count)]), fresh: Eq(p.val, [.Uninit; nat(count)])));

pub extern resize_array: function (
    T: 1 Type,
    n: Nat,
    state: mut Heap,
    buf: Ptr([T; n]),
    count: u64,
    spare: Eq(drop(nat(count), buf.val), [.Uninit; sub(n, nat(count))]),
) -> Result(
    (
        p: Ptr([T; nat(count)]),
        kept: Eq(p.val, append(take(nat(count), buf.val), [.Uninit; sub(nat(count), n)])),
    ),
    (p: Ptr([T; n]), same: Eq(p.val, buf.val)),
);

pub extern free: function (X: 1 Type, state: mut Heap, ptr: Ptr(X), empty: Eq(ptr.val, .Uninit));

pub extern free_array: function (
    T: 1 Type,
    n: Nat,
    state: mut Heap,
    ptr: Ptr([T; n]),
    empty: Eq(ptr.val, [.Uninit; n]),
);
```

`alloc` is `malloc(size_of(X))`, with `X` known after monomorphization.
`alloc_array` is `malloc(count * size_of(T))`, the product checked. `.None`
is what a null from `malloc` becomes, and a count whose size does not fit.
What each leaves and wants is in its type, as `Eq` facts on its paths. A
fresh cell is `.Uninit`. `free` wants its cell `.Uninit`, and `free_array`
every cell of its array, which a cell of class `*` always is (section 2.10).
`resize` wants the cells it may drop `.Uninit`, grows or shrinks in place,
and gives back the kept prefix with the new cells `.Uninit`; when it cannot,
it gives back the same `Ptr` with the content it had, and the caller
decides. The state goes in as `mut` and is written in place.

Nothing drops an owned value, so nothing leaks. An allocation returns a
`Ptr`, the right to free it, and only a `free` consumes one; a piece from
`split` is joined back first (section 2.10). A `main` that returns has freed
every cell it allocated, and `close_heap` has nothing to count. The two ways
around that are visible in the source: an `unbounded` loop that never
leaves, and `abort`.

**The stack.** An array on the stack whose length arrives at runtime is
C99's variable-length array:

```
pub extern stack: Region;
pub extern alloca: function (T: 1 Type, count: u64)
    -> (p: Ptr([T; nat(count)], stack), fresh: Eq(p.val, [.Uninit; nat(count)]));
```

`stack` is an identity with no allocator. A `Ptr(T, stack)` is not freed and
cannot be `.None`: it dies at the `}` of the block that made it, as a local
does, under the same condition on its content, and that death is its one
use. It never leaves its frame: stored, returned, made a loop state or
passed to a tail call, it is an error (LUS4013). `alloca` inside a loop body
is an error (LUS4014): the frame would grow at every turn. The block that
calls `alloca` saves the stack pointer and restores it at its `}`
(section 5).

**C's memory.** Each way C hands out memory is an identity. `libc` is memory
that C allocated and C's `free` takes back. Nothing allocates in it from
Luminus, so it has a `free` and no `Allocator`. `static` is static data and
device registers, with no `free` at all (section 2.10):

```
pub extern libc: Region;
pub extern free_libc: function (X: 1 Type, ptr: Ptr(X, libc), empty: Eq(ptr.val, .Uninit));
pub extern static: Region;
```

An `extern` that returns memory says whose it is:
`extern strdup: function (s: ref Str) -> Option(Ptr(Str, libc));` is freed
with `free_libc`, and a `Ptr(Str, heap)` given where a `Ptr(Str, libc)` is
asked is a type error. An `extern` that returns a pointer into one of its
arguments, `strchr`, is declared returning an offset, `Option(u64)`: no type
says which cell it points into. An arena, a block asked for once and given
back once, is not an allocator: it is a type of the program whose pieces are
lends of cells of its block (section 4.6).

**Threads.** A thread is given a `Host` of its own by the extern that
starts it, and its handle is `1`:

```
pub extern Thread: function (T: Type) -> 1 Type;
pub extern spawn: function (
    T: Type,
    S: Type,
    host: ref Host,
    state: S,
    body: function (state: S, host: ref Host) -> T,
) -> Thread(T);
pub extern join: function (T: Type, host: ref Host, thread: Thread(T)) -> T;
```

A lambda captures erased variables only, so what the body needs at runtime
is its `state`, and the body is a plain function value. What goes into the
state goes by move: a `1` value, a piece from `split`, or a lend, which
comes back in `T` (section 4.6). The reader of the `spawn` call itself,
`ref host`, does not cross, because a reader made for a call ends with the
call. The body receives a `Host` of the same type as the parent's. A body
that allocates opens its own `Heap` from it: there is one `malloc` behind
every `Heap`, so a `Ptr(T, heap)` allocated in the child and returned in `T`
is freed under the parent's `Heap`. `Thread(T)` is joined, or stored in a
`1` field that carries the obligation, and never dropped: there is no
detached thread. Each `Host` is one sequence, and between two there is no
order until `join`, a mutex or a channel gives one. `spawn` and `join` are
instructions of the backend's table, lowered per `T` and `S`. The file that
declares them is not written yet.

**A runtime.** Who runs tasks is a trait with a `State`, as `Allocator` is.
A task is a state `S`, its first value and a `step`, which returns the next
state and what it waits for, or the result:

```
pub Runtime = * type {
    pub Runtime(
        State: Type,
        Task: function (S: Type, T: Type) -> Type,
        spawn: function (
            T: Type,
            S: Type,
            state: mut State,
            start: S,
            step: function (state: mut State, s: S, event: Event) -> Step(S, T),
        ) -> Task(S, T),
        join: function (T: Type, S: Type, state: mut State, task: Task(S, T)) -> T,
        cancel: function (T: Type, S: Type, state: mut State, task: Task(S, T)) -> Result(T, S),
    ),
};
```

The instance is a key, `R: const Runtime`, so `R.Task(S, T)` is another type
for every `R`, and only that runtime's `join` and `cancel` take it back.
`cancel` gives the result, or the state the task stopped in, which holds
what the task held, so nothing linear is dropped. The default instance's
state opens from the root, `rt = open_threads(ref host);`. The file is not
written yet, and `Event` and `Step` are not decided.

### 4.3 Copyable data

Machine integers are plain data, and so is every type of class `*`: `u64`,
a function type, a `ref T`, a `Ptr(T, static)`, and a `type` whose runtime
fields are all `*`. A `Vec` declares `len: u64, cap: u64,
buf: Ptr([T; nat(cap)], id)`, so taking a `Vec` apart yields copyable `len`
and `cap` alongside the owned `buf`.

Specification data is of class `0`: `Nat`, whose fields are all of class
`0`, and `List`, declared `0 type`. It exists in erased positions only.

A generic body copies a `T` only when its sort says so. `T: * Type` is a
type whose values are copied: `vec.get` reads an element and leaves it in
its cell, so it takes `T: * Type`, and `vec.get` at `T = Heap` is an error
at the call. The class of an applied type is computed after substitution,
so `Option(u64)` is `*` and a value that comes out of `.Some` at `u64` is
copied, with nothing written. There are no multiplicity variables.

### 4.4 Returning a token with a result

A function that gives back more than one thing returns a tuple
(section 2.13), and the class of each field's type says what the caller may
do with it:

| Returned | Type |
|---|---|
| a lent state and a resource result that may fail | `alloc: function (X: 1 Type, state: mut Heap) -> Option((p: Ptr(X), empty: Eq(p.val, .Uninit)))` |
| an address with its content | `(p: Ptr(X), empty: Eq(p.val, .Uninit))` |
| a copyable result and a fact about it | `get -> (got: T, same: Eq(got, nth(items, nat(index), in_bounds)))` |
| an owned result with a fact | `pop -> (got: u64, same: Eq(got, item), stack: Stack(rest, id))` |
| a witness and what depends on it | `size -> (count: u64, same: Eq(nat(count), length(items)))` |

A lent state is not in the result: `alloc` writes it in place.

### 4.5 Lambdas

A lambda captures erased variables only (section 2.5), so a function value
is a code address, owns nothing, and may be called any number of times or
none. What a function value needs at runtime goes in as explicit state,
an argument that the function takes and gives back: `fold` passes the
accumulator to its function with each item, and `unwrap_or_else` takes
`state: S` and `make: function (state: S) -> (state: S, value: T)` and
gives the state back on both paths. A fallback that consumes a resource the
other path does not use is not a library function: it is a `match` at the
use site, and both branches say where the resource goes.

### 4.6 Lends

`ref x` lends the cell `x` to be read, and `mut x` lends it to be written.
`x` is a variable or a path: `ref vector`, `mut p.val`, `ref buf[i]`. A
lend is one word at runtime, the address, and it is written at the call
and at the binding, so what is read and what is written is in the text
(section 2.5). There is no `&`, no reference type with a region, no
mutable binder: every write is written where it happens, `x = e`,
`p[i] = e`, `f(buf = mut x)`.

**The types.** `ref T` is a reader of a cell of `T`. `mut T -> U` is a
writer, which holds a `T` now and a `U` when the lend ends; `mut T` is
`mut T -> T`. `mut T -> U` with `U` different from `T` stands on a
parameter only. A field, a binding or a result of lend type is `ref T` or
`mut T`, and leaves what it found.

- `ref T` is of class `*`: a reader is copied and mentioned freely.
- `mut T -> U` is of class `1`, and unique: it is never copied, and it is
  used at most once whole, stored or returned, and any number of times
  through its paths. Unlike another `1`, it may die unused.
- Each carries one erased index, the identity of the cell it lends: a
  variable or a path. It is never written, and unification finds it. A
  `type` with a lend field carries it too (section 2.10). A function type
  carries none: a lambda captures no lend.
- A lend is one word, the address, and none for a `T` with no size, where
  the lend is the token lent and is absent from a C prototype.

**What may be lent.** `ref x` and `mut x` take a variable or a path whose
cell has a size, or is a `1` token. A lend of a call, a literal, an
operator or a ghost has no owner and is an error: "a lend needs an owner"
(LUS4015). `ref` on a cell of class `*` is allowed and passes the address
instead of copying the value, which for `[u64; 1024]` is the point. `ref r`
with `r: ref T` is a reader of the same cell, of type `ref T`. `mut m` with
`m: mut T` lends the same cell on, and `m` is not used while that lend
lives. `mut r` with `r: ref T` is the error "`r` is a reader" (LUS4015).
At a call the lend has to match the parameter, and two lends of one cell in
one call are two readers or an error (section 2.5, LUS4009).

**Alive.** A lend is **alive** at a statement when that statement, or one
after it in the block, mentions at runtime a variable whose type mentions
the cell it lends, or a cell inside it. A mention in a type or a proof does not
count. A lend that a statement mentions is alive in every branch of that
statement. A lend dies after the last statement that mentions it, in any
order with the others (section 2.7). A lend stored in a value lives while
the value does: when the value is taken apart and the lend is bound again,
under any name, the rule applies to the new name. A lend passed to a
parameter dies at the end of the callee's body, unless the body returned it
or stored it, and then it lives in the result.

**A cell lent by `ref` is read-only, and a cell lent by `mut` is closed.**
While a `ref` of a cell is alive, the cell and every cell inside it can be
read by anyone, and written, moved, consumed or freed by nobody. While a
`mut` of a cell is alive, only the `mut` touches it: the owner does not
read it either. The error names the lend: "`buf` is lent to `r`, still used
at line 3" (LUS4012). Places overlap by prefix: a lend of `buf` covers
`buf[i]`, and a lend of `buf[i]` is beside a write to `buf[j]` only when 3.1
decides `i` and `j` apart (section 2.10).

```
r = ref p.val;
p[0] = 5;                                      // error: p.val is lent to r, still used at line 3
a = r[0];

r = ref p.val;
s = ref p.val;                                 // two readers, fine
fill(n = 4, buf = mut p.val, value = 0);       // error: p.val is lent to r and s
b = r[0] + s[0];
```

A cell dies at `free` or at `}` only when no lend of it is alive: "`buf` is
lent: `r`, left at line 9, is still alive" (LUS4012). It is the only error
needed: a lend that never dies is a value never consumed, and the cell that
cannot die says where it went.

**The body.** A parameter or a local `p: ref T` is a reader:

- reading `p`, `p.f`, `p[i]`, `p.val` is allowed and leaves the content;
- `p = e;`, `p.f = e;` and `p[i] = e;` are the error "`p` is a reader: it
  cannot be written" (LUS4010);
- moving a `1` out of it is the error "cannot be moved out of", and passing
  `p` where a `T` or a `Ptr` is asked is "`p` is a reader: it cannot be
  consumed" (LUS4010);
- storing `p` in a field of type `ref T`, or returning it, keeps the cell
  lent while that value is alive.

A parameter `p: mut T -> U` is the owner of the cell for the body:

- reading, writing and moving out of `p`, `p.f`, `p[i]` are allowed as for
  an owned cell (section 2.10);
- freeing its cell, or storing the cell, is an error: the cell is the
  caller's (LUS4010). Storing the lend itself, `p`, in a field of type
  `mut T`, or returning it, is allowed, once;
- `ref p` and `mut p` lend the cell on, for a call or a binding, and `p` is
  not touched while they live;
- at the `}`, if `p` was not stored or returned, the cell holds a `U`, or
  it is the error "`p` leaves with a `T`: it promised a `U`" (LUS4011).

When a `mut T -> U` dies, its cell holds a `U` with the content the result
of its function states, where the name of the parameter is the exit
content (section 2.3). A local lent by `mut` in a block holds, when the
lend dies, the content the checker knows then; if it knows none, it is the
error "the content of `m`'s cell is not known here: state it in the
result" (LUS4011).

**Layout.** `mut T -> U` needs `T` and `U` of the same layout: the same
type once the erased indices are removed, with every array length in them
that is not behind a `Ptr` decided equal by 3.1.
`mut Vec(items) -> Vec(set_nth(items, i, x))`,
`mut Ptr([T; n], id) -> Ptr([T; nat(count)], id)` and
`mut Option(Ptr(Node(id), id))` pass. `mut u64 -> Str`, `mut Ptr(T, id) -> T`
and `mut [T; n] -> [T; nat(count)]` are the error "`U` does not fit the
cell of `T`" (LUS4016). An out parameter is a `mut T` with `Eq(p, .Uninit)`
as a parameter and the content in the result: a cell that is `.Uninit` has
the layout of its type, so it fits. A function with a `mut` parameter runs
even when its result is a fact (section 2.5).

**A lend stored in a value.** A value that holds a lend mentions its cell,
so the cell stays lent as long as the value lives:

```
Writer = type (T: 1 Type, n: Nat) {
    Writer(view: mut [T; n], index: u64),
};

// p: Ptr([u64; 4])
w: Writer(u64, 4) = .Writer(view = mut p.val, index = 0);   // p.val is closed while w lives
x = p[0];                                   // error: p.val is lent to w, still used at line 4
.Writer(view) = w;                          // the lend is bound again, as view
view[0] = 7;                                // the write reaches p.val
y = p[0];                                   // fine: view is not mentioned after line 5, and y is 7
```

**A returned lend.** A function returns a lend only when it has exactly one
lend parameter of that kind: a `ref` from one `ref` parameter, a `mut` from
one `mut` parameter. The result lends the cell that parameter lent, and the
caller's cell is lent while the result lives; its content after that is
what the result's lend leaves. A lend of a local of the function never
leaves its frame: returned, stored in what leaves, made a loop state by a
`self` that carries it out of the body that made it, or passed to a tail
call, it is an error (LUS4013), as a `Ptr(T, stack)` is (section 4.2).

**Loops and threads.** A loop body may mention a `ref` or a `mut` lend
made outside it: the uses of one turn come before those of the next, and
the loop is one statement for the rule of alive. A lend made outside the
loop and used inside dies after the loop; one made inside dies inside,
unless the body stores it in a state (section 2.14). A lend goes into a
thread in its state, by move, and comes back in `T`, or the `Thread(T)`
would hide it; `join` gives it back under a name, and it dies at its last
mention (section 4.2). Writers get pieces from `split`; readers get `ref`.

**The frozen reader.** `ref const e` is a reader of content the checker
computed (section 2.15). It is of class `*` and never dies: it is static
data, and no owner waits for it. A string literal is one, a `ref Str`.

**Prefixes.** Prefixes stand in one order: mark, `ref` or `mut`, `const`,
type (section 2.1). Each combination is one of these, and the rest are
errors (LUS2018):

| Prefix | On | Result |
|---|---|---|
| `0` | a type at the head of a binder's type, but `const T` and `Type` | erased (section 1.2) |
| `0` | `const T` | error: a key is erased at the call already |
| `0`, `1`, `*` | `Type` | a set of types (rule 2 of 1.3) |
| `0`, `1`, `*` | `type` | a declared class (section 2.4) |
| `0` | `function` | a function type of class `0` (section 2.5) |
| `1`, `*` | `function` | error: a function type is `*` already, and no function is used once |
| `1` | a type of class `*`, `ref const e` | a copyable value consumed once |
| `1` | a type of class `1`, `ref T`, `mut T` | error: redundant |
| `*` | any other type | error: a type is `*` by itself or cannot be |
| `ref` | a cell of class `1` or `*`, a `Ptr(T, id)`, a `1` token | a reader |
| `ref` | `ref T`, `mut T`, `0 T` | error |
| `mut` | a cell of class `1` or `*`, a `1` token | a writer; `mut T -> U` when the type changes |
| `mut` | `ref T`, `mut T`, `0 T` | error |
| `const` | an expression the checker computes; the type of a binder, as a key | section 2.15 |
| `const` | a `Ptr(T, id)` or a cell | error: a cell is allocated, never known |
| `ref const e` | computed content | the frozen reader, class `*` |
| `const ref e`, `mut const e` | | error: write `ref const e`; nothing computed is written |

### 4.7 Traits and instances

A trait is a `type` with one constructor, over the type it constrains. Its
relations and laws are fields of class `0`, left out and found. Its
operations are fields of function type, of class `*`. A type it fixes, an
allocator's `State`, is a field of type `Type`.

```
pub Ord = * type (T: Type) {
    pub Ord(
        less: function (a: T, b: T) -> 0 Type,
        lt: function (a: T, b: T) -> Dec(less(a, b)),
        eq: function (a: T, b: T) -> Dec(Eq(a, b)),
        trans: function (a: T, b: T, c: T, ab: less(a, b), bc: less(b, c)) -> less(a, c),
        total: function (a: T, b: T, no_lt: Not(less(a, b)), no_eq: Not(Eq(a, b))) -> less(b, a),
    ),
};
```

A relation that is a field writes `-> 0 Type`, so that `less(a, b)` is of
class `0` (rule 2 of 1.3). `lt` and `eq` are `*`, so `Ord` is `*`, and
`* type` says so. At runtime it is its runtime fields, two code addresses.
A trait with no operations is a `0 type` with the laws as fields.

**An instance** is a value of the trait, a definition of a module:

```
pub of_u64: Ord(u64) = .Ord(lt = lt_u64, eq = eq_u64);
```

`Ord(T)` is a runtime type, so the constructor names its operations
(section 2.3). The erased fields the instance leaves out are found:
`less` by unification with the type of `lt_u64`, and `trans` and `total`
as holes of function type to `Lt`, decided by 3.1 under their parameters.
An order that is not arithmetic gives them by name. An instance is named
`of_` and its type, `ord.of_u64`: a definition named `u64` would hide the
prelude's `u64` in its own signature (section 2.9). Two instances of one
type are two values, and there is no coherence rule: the call says which
one runs.

**A constrained function** takes the instance as a key, `ord: const
Ord(T)` (section 2.15). The call leaves it out when the other arguments'
types give it, or writes `ord = ord.of_u64`. The definition is compiled
once per instance, and every call through a field of it is direct. There is
no instance search, and no `T: Ord` for `T: Type, ord: const Ord(T)`.

```
pub binary_search = function (
    T: * Type,
    items: List(T),
    id: Region,
    A: 0 Allocator(id),
    vector: ref Vec(items, A = A),
    key: T,
    ord: const Ord(T),
    sorted: Sorted(ord.less, items),
) -> Found(items, key) { ... };

two = binary_search(ref vector, key = 2, ord = ord.of_u64, sorted = in_order);
```

`ord.lt(a = key, b = found)` is a field of function type applied, and the
names of the field's type are what the call writes, so a trait's binder
names are its interface. A proof parameter may mention the instance's
relation, `Sorted(ord.less, items)`, which `T: Ord` could not say.

**A function of a trait** is a function of its module that takes the
instance, written once for every instance:

```
pub max = function (T: * Type, ord: const Ord(T), a: T, b: T) -> T {
    match ord.lt(a, b) {
        .Yes { b }
        .No { a }
    }
};

biggest = ord.max(a = x, b = y, ord = ord.of_u64);
```

A key passed on is closed inside the instance, so `max` is compiled per
instance through a function that passes it. A parameter named `ord` hides
the module `ord` inside its function, as any local hides a top-level name
(section 2.9): such a function binds what it needs first, `max =
std.ord.max;`, or names its parameter `order`.

**A trait with a type in it.** `Allocator` hands out values tied to the
instance, so it is indexed by an erased identity, and the values carry it:

```
pub Allocator = * type (id: Region) {
    pub Allocator(
        State: Type,
        alloc: function (X: 1 Type, state: mut State)
            -> Option((p: Ptr(X, id), empty: Eq(p.val, .Uninit))),
        alloc_array: function (T: 1 Type, state: mut State, count: u64)
            -> Option((p: Ptr([T; nat(count)], id), fresh: Eq(p.val, [.Uninit; nat(count)]))),
        resize: function (
            T: 1 Type,
            n: Nat,
            state: mut State,
            buf: Ptr([T; n], id),
            count: u64,
            spare: Eq(drop(nat(count), buf.val), [.Uninit; sub(n, nat(count))]),
        ) -> Result(
            (
                p: Ptr([T; nat(count)], id),
                kept: Eq(p.val, append(take(nat(count), buf.val), [.Uninit; sub(nat(count), n)])),
            ),
            (p: Ptr([T; n], id), same: Eq(p.val, buf.val)),
        ),
        free: function (X: 1 Type, state: mut State, ptr: Ptr(X, id), empty: Eq(ptr.val, .Uninit)),
        free_array: function (
            T: 1 Type,
            n: Nat,
            state: mut State,
            ptr: Ptr([T; n], id),
            empty: Eq(ptr.val, [.Uninit; n]),
        ),
    ),
};

pub malloc: Allocator(heap) = .Allocator(alloc, alloc_array, resize = resize_array, free, free_array);
```

`malloc` is the one instance of the library, over the externs of section
4.2, and its identity is `heap`, a ghost constant. `State` is erased and
found from the type of `alloc`: for `malloc` it is `Heap`. A `Ptr(X, id)`
says which allocator gave it, so only an `Allocator(id)` takes it back, and
a `Ptr` of another allocator is another type (section 2.10). There is no
receipt beside the `Ptr`: the `Ptr` is the receipt, and it is `1`. The
state is `mut State`: the write is said at the call, and nothing is
rebound. An instance gets its memory from a cell it owns, by `split` and
`join`, which is checked, or from an `extern`, which is that instance's
trust boundary and nothing else's.

**Fixing an instance in a type.** A type may take an instance as a
parameter with a default, and the instance is then in the type, for good,
and costs nothing:

```
pub Vec = type (T: 1 Type, items: List(T), id: Region, A: Allocator(id) = memory.malloc) { ... };
```

`Vec(items)` is a `Vec` of `malloc`, and `Vec(items, A = mine)` one of
another allocator, which is another type by its `id`. `id` is implicit,
found from `A`'s type. A function that mentions `A` only in types takes it
erased, `A: 0 Allocator(id)`: `size`, `get`, `set`, `push`, `clear`. A
function that calls through `A` takes it as a key, `A: const
Allocator(id)`, and its state lent: `new`, `grow`, `free`. `Allocator` is
`*`, so `A: Allocator(id)` alone would be a runtime argument. An allocator
that is called through is always a key, because `A.State` is the type of a
runtime binder and needs a layout, which only a key gives.

```
pub new = function (
    T: 1 Type,
    id: Region,
    A: const Allocator(id) = memory.malloc,
    state: mut A.State,
    cap: u64,
) -> Option(Vec(.Nil, T = T, A = A)) { ... };

made = vec.new(state = mut heap, cap = 16, T = u64);   // A is malloc, and id is heap
```

`A.State` does not determine `A`, so `A` is the default or is given by
name.

**Fix or constrain.** Bodies that differ only in the operations take the
trait: one body, and the instance at the call. Bodies that differ are two
definitions, `sum_u64` and `sum_str`, with nothing at the call.
