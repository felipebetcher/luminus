# The proposal of the owner

The proposal the round started from, translated, before the decisions of
`README.md`. It is here for its examples, for the signatures of the externs
of threads, invariants, atomics, ghost state, prophecies, bytes and devices,
and for its list of what was rejected.

Where it and a D entry of `README.md` differ, the D entry holds. Its marks
are the provisional ones. Read them so:

| The proposal | Decided |
|---|---|
| `1 ghost Type` | `tracked Type` |
| `* ghost Type` | `0 Type` |
| `ghost type` | `0 type`, or `tracked type` when it holds a token |
| `ghost function` | `tracked function`, or `0 function` when it takes and gives no token |
| `Vec(T)`, `Ref(Vec(u64))` | `Vec(T = T)`, `Ref(Vec(T = u64))` (D36) |
| `x: 0 T` on a `T` of class `0` | no mark (D5) |
| `Trade = 1 type` | a `tracked type` (D75) |
| `Token(name, value)` and `Law(name)` built in | `Own` over an `Algebra`, and `Law` a record of the library (D72, D73) |
| a `Device` that may be `*` | `Device(at, part)`, a `tracked Type` (D59) |
| a mutable global, a variable of a thread | `memory.static` (D57); none of a thread (D58) |
| `noalias` from an access in a signature | worked out from the body (D83, D84) |
| the fake branch left out where a branch already follows | always put (D82) |
| `spawn` with a result type `R` | `R` is a family over the state (D62) |
| `with_address(p, a)` | owes `Not(Eq(nat(a), 0))` (D45) |

---

The whole model, with the form of each type and how each thing is used.

The marks are still under discussion. The provisional version here:

- `0`: only mentioned;
- `1`: linear;
- `*`: copyable;
- `ghost`: does not exist at runtime;
- `const`: computed by the checker.

All of them apply as functions on the type.

---

# 1. `Ref`: the address

```
pub extern Ref: function (T: Type) -> * Type;
```

- One machine word, copyable and never null.
- `T` is the **layout**; ghost indices are left out: `Ref(Vec(u64))`, not
  `Ref(Vec(u64, items, 4))`.
- Inside, a `Ref` is (allocation, offset), and the allocation never shows
  in the code. Two `Ref` of different allocations are never equal, even
  with the same number.
- A `Ref` alone gives no right. Reading or writing asks an `Access`
  (section 2).

### How a `Ref` is obtained

```
p = x.ref;                         // the address of a local variable (section 3)
q = point.ref;                     // of a struct
fx = point.x.ref;                  // of a field: Ref(u64)
e = buffer[i].ref;                 // of an element; asks Le(nat(i), n): one past the end is allowed
rest = slice(at = buffer, from = 4, count = 12);   // Ref(Array(T, 12)), same allocation
```

- `.ref` applies only to **places**: a variable, a field, an element or a
  `.deref`. `f(x).ref` is an error: "keep the value in a variable first".
- `.ref` only computes an address; it touches no access.
- There is no `+` on a `Ref`. Addresses are computed only with `.ref`,
  fields, indices and `slice`.

### Comparing and converting

```
same_place = p == q;               // compares the numbers; gives Eq(address(p), address(q)), never Eq(p, q)

a = address(p);                    // u64; does not expose the provenance
tagged = with_address(p, a | 1);   // same provenance, another number (tagged pointers, alignment)
(number, exposed) = expose(p);     // ptrtoint: the address is exposed
back = from_exposed(a = number, ...);   // extern: inttoptr, the only door from integer to pointer
```

### A `Ref` that outlives the cell

It is harmless. Nobody has access to the address, so nothing reads or
writes through it:

```
dangling = function () -> (at: Ref(u64)) {
    x: u64 = 1;
    (at = x.ref)                   // fine: only the address leaves
};
```

---

# 2. `Access`: the permission

```
pub extern Access: function (T: Type, at: Ref(T), content: Content(T), part: Part = 1) -> 1 ghost Type;
pub extern Part: * ghost Type;     // rationals in (0, 1], decided by 3.1
```

- **`1 ghost`:** does not exist at runtime and is counted exactly once,
  in proof code too.
- **`content`:** the value stored (`5`, `.Point(x = 1, y = 2)`), or
  `.Uninit`. A value `v` where a `Content(T)` is expected is `.Init(v)`.
  The content of a struct is field by field.
- **`part`:** `1` reads and writes; less than `1` only reads.

### Reading

```
show = function (at: Ref(u64), value: 0 u64, read: Access(at, value, part = _))
    -> (copy: u64, same: Eq(copy, value), read) {
    (copy = at.deref)              // any part is enough to read
};
```

### Writing

```
set = function (at: Ref(u64), old: 0 Content(u64), write: Access(at, old), value: u64)
    -> (write: Access(at, value)) {
    mut at.deref = value;          // asks part 1; the content becomes value
};
```

The new content has to have the same layout and alignment as the type of
the `Ref`.

### Fields and elements

```
Point = type { Point(x: u64, y: u64) };

move_right = function (p: Ref(Point), old: 0 Point, write: Access(p, old))
    -> (write: Access(p, .Point(x = old.x + 1, y = old.y))) {
    mut p.x = p.x + 1;             // p.x is p.deref.x
};

sum = function (n: Nat, buffer: Ref(Array(u64, n)), values: 0 Array(u64, n),
                read: Access(buffer, values, part = _), i: u64, inside: Lt(nat(i), n)) -> u64 {
    buffer[i]
};
```

### Moving out

Reading a linear content out asks `1`, and the cell is left `.Uninit`:

```
v = cell.deref;                    // cell held a Vec: now Access(cell, .Uninit)
```

### A struct field by field

```
mut header.length = 0;             // header started .Uninit
mut header.kind = 3;               // now Access(header, .Header(length = 0, kind = 3))
```

### Parts

```
total(values = data.ref);              // the function asks part = _: it gets all there is, and gives it back
equal(a = data.ref, b = data.ref);     // the same address twice: split and given back
keep_half(at = data.ref);              // the function asks part = 1/2: it keeps a half
                                       // data goes on with the other half and can only read
```

- A fixed part (`1`, `1/2`, or a declared `q`) takes exactly that.
- `_` takes all that is held.
- Parts of the same address join by themselves when someone asks more.

### How the access is found

- **At a call, an `Access` parameter is never written.** The checker finds
  in scope the access whose address is provably the one asked.
- **The address is the input.** Content and part are outputs, solved by
  unification.
- **The result of the search:**
  - exactly one candidate;
  - or pieces that together cover the range asked, and are joined;
  - or an error.
- **There is no backtracking, and the order of the tokens in scope does
  not matter.**
- **Automatic split:** by fraction, by field (the access to `p` becomes one
  per field when `p.x.ref` is asked) and by range (`Array(T, n)` becomes
  two ranges).
- **Ambiguity:** when two tokens fit, it is an error, and then it is
  written by name: `access = mine`.

Examples of messages:

```
"there is no access to `b` here: `read_b` went to `spawn` at line 12 and comes back at the `join`"
"`p` needs part 1: 1/2 is here, 1/2 went to the Iterator at line 8"
"I do not know that `p` is `q`: counterexample p = 16, q = 24"
```

### Facts the checker already knows

- Every part is in (0, 1].
- Two accesses that sum to more than `1`, on ranges that are not empty,
  are on disjoint ranges. So two `Access(_, _, 1)` prove that the addresses
  differ.
- Two halves that join have the same content.
- If a `Frozen` of a cell exists, every linear part of it is less than `1`.
- The address of an access is aligned, is not null and is inside the
  allocation.

---

# 3. Local variables

A variable is a value. It only gets an address with `.ref`, and then it
lives in the frame, with the access in scope:

```
fill = function (T: * Type, n: Nat, buffer: Ref(Array(T, n)), old: 0 Array(T, n),
                 access: Access(buffer, old), count: u64, same: Eq(nat(count), n), value: T)
    -> (access: Access(buffer, [value; n]));

demo = function () -> (total: u64, same: Eq(nat(total), 14)) {
    pair: Array(u64, 2) = [3, 4];
    fill(buffer = pair.ref, count = 2, value = 7);   // the access goes and comes back as [7, 7]
    (total = pair[0] + pair[1])                      // reads by name, with the same access
};
```

At the `}`, the access to the cell has to be **whole** and with a content
that is `.Uninit` or copyable:

```
escape = function () -> (at: Ref(u64), access: Access(at, 1)) {
    x: u64 = 1;
    (at = x.ref)          // error: the access of x has to be whole at the }
};
```

Moving is as always: `w = v` moves a linear and copies a copyable. There is
no special rule for `Ref`.

---

# 4. Signatures and calls

- Parameters are taken and results are given back.
- A parameter name alone in the result gives that parameter back as it is.
- `_` in a parameter type is a binder with no name, new at each occurrence.
  A binder used more than once is declared.
- A name in a type always refers to something declared.

```
swap = function (a: Ref(u64), b: Ref(u64), x: 0 u64, y: 0 u64,
                 left: Access(a, x), right: Access(b, y))
    -> (left: Access(a, y), right: Access(b, x)) {
    t = a.deref;
    mut a.deref = b.deref;
    mut b.deref = t;
};

first: u64 = 1;
second: u64 = 2;
swap(a = first.ref, b = second.ref);     // first = 2, second = 1
swap(a = first.ref, b = first.ref);      // error: two accesses 1 to the same address
```

---

# 5. Heap

```
pub extern Heap: 1 ghost Type;                                   // the state of the allocator
pub extern Alloc: function (T: Type, at: Ref(T), by: Region = heap) -> 1 ghost Type;   // the right to free

pub extern alloc: function (T: Type, state: Heap)
    -> (state, made: Option((at: Ref(T), access: Access(at, .Uninit), alloc: Alloc(at))));
pub extern free: function (T: Type, state: Heap, at: Ref(T), access: Access(at, .Uninit), alloc: Alloc(at))
    -> (state);
pub extern leak: function (T: Type, at: Ref(T), alloc: Alloc(at));    // to abandon on purpose
```

```
.Some(value = (at = cell)) = memory.alloc(T = u64) else { .None { ... } };   // Heap found
mut cell.deref = 7;                // Access(cell, 7)
seven = cell.deref;
memory.free(at = cell);            // a copyable content is forgotten to .Uninit; Alloc and Heap found
x = cell.deref;                    // error: nobody has access to cell (use after free)
memory.free(at = cell);            // error: Alloc was already consumed (double free)
```

If the `Alloc` is left at the end of the scope, it is a leak error.

---

# 6. Returning references (what a lifetime was)

The origin is a fact in the result:

```
longest = function (a: Ref(Str), b: Ref(Str), text_a: 0 Str, text_b: 0 Str,
                    read_a: Access(a, text_a, part = _), read_b: Access(b, text_b, part = _))
    -> (result: Ref(Str),
        same: Eq(result, match compare(size(text_a), size(text_b)) { .Less { b } _ { a } }),
        read_a, read_b);

(result) = longest(a = x.ref, b = y.ref);
print(text = result);              // the access is found by case: x or y
mut x[0] = 65;                     // fine: nobody froze x
```

A reference into a `Vec`, and the invalidation:

```
at = function (T: * Type, items: List(T), vector: Ref(Vec(T)), held: 0 Vec(T, items),
               read: Access(vector, held, part = _), index: u64, in_bounds: Lt(nat(index), length(items)))
    -> (element: Ref(T), same: Eq(element, held.buf[index].ref), read);

(element) = vec.at(vector = numbers.ref, index = 0);
mut element.deref = 7;                         // the access comes from numbers, through buf
vec.push(vector = numbers.ref, item = 1);      // push does not promise to keep buf
mut element.deref = 8;                         // error: element is the old buf, and nobody has access to it
```

When the permission has to leave with the reference, `Trade` is used
(section 13).

---

# 7. `Frozen`: read only, for ever

```
pub extern Frozen: function (T: Type, at: Ref(T), content: Content(T)) -> * ghost Type;
pub extern freeze: ghost function (T: Type, at: Ref(T), content: 0 Content(T),
                                   access: Access(at, content, part = _)) -> Frozen(at, content);
```

```
greeting = "hello";                // greeting: Ref(Str), and Frozen(greeting, "hello") in scope
first = greeting[0];               // a plain load

table = build_table(...);          // table: Ref(Table) on the heap, with Access and Alloc
memory.leak(at = table);
frozen = freeze(at = table);       // consumes the access; frozen is copyable
spawn(run = serve, state = (table, frozen));   // as many threads as wanted; nothing comes back
```

`Frozen` is the discarded fraction of Iris. Nobody joins the `1` again, so
nobody writes or frees.

---

# 8. Tokens inside values: `Vec`

```
Vec = type (T: Type, items: List(T), capacity: Nat, id: Region = heap) {
    Vec(
        len: u64,
        cap: u64,
        buf: Ref(Array(T, nat(cap))),
        buf_access: Access(buf, append(items, [.Uninit; sub(nat(cap), nat(len))])),   // items, then empty cells
        alloc: Alloc(buf, by = id),
        len_ok: Eq(nat(len), length(items)),
        cap_ok: Eq(nat(cap), capacity),
    ),
};

get = function (T: * Type, items: List(T), capacity: Nat, vector: Ref(Vec(T)),
                held: 0 Vec(T, items, capacity),
                read: Access(vector, held, part = _),
                index: u64, in_bounds: Lt(nat(index), length(items)))
    -> (got: T, same: Eq(got, nth(items, nat(index), in_bounds)), read) {
    (got = vector.buf[index])      // path: read gives held; held.buf_access gives the cell, at the same part
};

push = function (T: Type, items: List(T), capacity: Nat, vector: Ref(Vec(T)),
                 old: 0 Vec(T, items, capacity), access: Access(vector, old),
                 item: T, room: Lt(length(items), capacity))
    -> (new: 0 Vec(T, snoc(items, item), capacity), access: Access(vector, new)) {
    .Vec(len, cap, buf) = vector.deref;               // part 1: the fields come out; the tokens go into scope
    mut buf[len] = item;
    stored = snoc_append(items, item, ...);
    mut vector.deref = .Vec(len = len + 1, cap, buf); // the tokens are found back
};

free = function (T: Type, vector: Vec(T, _, _));      // by value: consumes
```

```
numbers = vec.with_capacity(T = u64, cap = 4) else { ... };
vec.push(vector = numbers.ref, item = 10);
(got) = vec.get(vector = numbers.ref, index = 0);
vec.free(vector = numbers);                           // if missing: leak error at the }
```

The rules of the tokens inside a content:

- **They are used by following the written path**, with the part of the
  outer access.
- **Below `1`**, only if every token inside is fractional (`Access`,
  `Alloc`, `Stake`). Otherwise it is an error: "cannot split `slot` below
  1: the content holds a `Prophecy`".

---

# 9. Doubly linked list

`prev` and `next` are plain addresses. The tokens stay in a ghost list in
the header, and the list is `1 ghost` because it holds tokens:

```
Node = type { Node(item: u64, prev: Option(Ref(Node)), next: Option(Ref(Node))) };

Entry = type { Entry(at: Ref(Node), value: 0 Node, access: Access(at, value), alloc: Alloc(at)) };

DList = type (items: List(u64)) {
    DList(
        head: Option(Ref(Node)),
        tail: Option(Ref(Node)),
        nodes: List(Entry),                            // real tokens, counted
        head_ok: Eq(head, start(nodes)),
        chain: Chain(before = .None, nodes, items, last = tail),
    )
};
```

`Chain` says that the `prev` and the `next` of each position point to the
position before and the one after. Since every node has access `1`, the
nodes are distinct, so there is no cycle and no repeated node. At runtime a
`DList` is two words, and a node is three.

---

# 10. Threads

```
pub extern Thread: function (R: Type) -> 1 Type;      // linear: needs a join
pub extern spawn: function (S: Type, R: Type, run: function (state: S) -> R, state: S) -> Thread(R);
pub extern join: function (R: Type, thread: Thread(R)) -> R;
```

```
count_zero = function (n: Nat, values: Ref(Array(u64, n)), content: 0 Array(u64, n),
                       read: Access(values, content, part = _))
    -> (count: u64, at_most: Le(nat(count), n), read);

data: Array(u64, 1000) = [0; 1000];
left = slice(at = data.ref, from = 0, count = 500);
right = slice(at = data.ref, from = 500, count = 500);
first = spawn(run = count_zero, state = (values = left));     // the access is split by range
second = spawn(run = count_zero, state = (values = right));
(count = a) = join(thread = first);
(count = b) = join(thread = second);    // the ranges come back and join
total = a + b;                          // no overflow: both are at most 500
mut data[0] = 7;
}                                       // without the joins: error, parts of data out at the }
```

---

# 11. Invariants

```
pub extern Invariant: function (name: Name, P: Type, kind: Kind, level: Nat) -> * ghost Type;
Kind = ghost type { Atomic, Local(thread: Thread), Sequential(cells: List(Ref(u64))) };
pub extern Stake: function (name: Name, part: Part) -> 1 ghost Type;     // ownership that can be cancelled
pub extern Permanent: function (name: Name) -> * ghost Type;
pub extern Mask: function (thread: ThreadId, bound: Nat) -> 1 ghost Type;
pub extern Opened: function (name: Name, kind: Kind) -> 1 ghost Type;

create = ghost function (P: Type, kind: Kind, level: Nat, deep: Lt(depth(P), level), inside: P)
    -> (name: 0 Name, handle: Invariant(name, P, kind, level), stake: Stake(name, 1));
open   = ghost function (..., handle: Invariant(name, P, kind, level),
                         stake: Stake(name, part = _), mask: Mask(thread, bound), above: Lt(level, bound))
    -> (inside: P, opened: Opened(name, kind), stake, mask: Mask(thread, level));
close  = ghost function (..., opened: Opened(name, kind), inside: P, mask: Mask(thread, level))
    -> (mask: Mask(thread, bound));
cancel = ghost function (..., handle: Invariant(name, P, kind, level), stake: Stake(name, 1), ...) -> P;
make_permanent = ghost function (name: 0 Name, stake: Stake(name, 1)) -> Permanent(name);
```

- **Opening** asks a part of the `Stake` (or the `Permanent`) and a `Mask`
  above the level.
- **An `.Atomic` that is open** admits, until it is closed, only calls
  with no code and at most one atomic operation.
- **A `.Local(thread)`** opens only with the `Mask` of that thread.
- **The depth of a type:** the largest `Mask` it reaches, through
  parameters, result or captures. An invariant costs nothing. The level of
  an invariant is above the depth of its content.
- **`main` and `spawn` give `RootMask(thread)`**, where the `Mask`s come
  from.
- **`Mask`, `RootMask` and `Opened`** are never stored or captured.
- **The `P` of an invariant** is at a fixed universe level.
- **A `Stake` left over is a leak.** Only `make_permanent` makes an
  invariant last for ever.

### `Mutex`

```
Inside = function (T: Type, flag: Ref(u64), data: Ref(T), good: function (value: T) -> * ghost Type) -> Type {
    (
        state: 0 u64,
        flag_access: Access(flag, state),
        held: match is_zero(state) {
            .Yes { (value: 0 T, access: Access(data, value), ok: good(value)) }
            .No { Unit }
        },
    )
};

lock = function (..., flag: Ref(u64), data: Ref(T), name: 0 Name,
                 handle: Invariant(name, Inside(T, flag, data, good), .Atomic, _),
                 stake: Stake(name, part = _))
    -> (value: 0 T, access: Access(data, value), ok: good(value), stake) {
    loop () unbounded {
        (inside, opened) = invariant.open(handle);
        (old) = atomic.compare_exchange(at = flag, expected = 0, desired = 1,
                                        success = .Acquire, failure = .Relaxed);
        (inside, taken) = settle(inside, old);     // ghost function: a case on old, no code
        invariant.close(opened, inside);
        match old == 0 {
            .Yes { }                               // taken becomes the tokens of the data
            .No { self() }
        }
    }
};
// unlock: opens, atomic.store(at = flag, value = 0, order = .Release) gives the tokens back, closes.
```

---

# 12. Atomics and memory order

```
Order = ghost type { Relaxed, Acquire, Release, AcquireRelease, Sequential };

atomic.load(at: Ref(u64), order: const Order) -> u64
atomic.store(at: Ref(u64), value: u64, order: const Order)
atomic.compare_exchange(at, expected, desired, success: const Order, failure: const Order) -> u64
atomic.fetch_add(at, by, order) -> u64      atomic.fetch_sub(at, by, order) -> u64
atomic.fence(order: const Order)
```

- **`.Release`** publishes accesses to cells that are not atomic, and
  **`.Acquire`** receives them.
- **`.Relaxed`** moves facts and ghost tokens, except `Stake` and accesses
  to cells that are not atomic.
- **A read with no `Acquire`** receives the published resources as
  `Pending(P, thread)`. `fence(.Acquire)` turns every `Pending` of the
  thread into its content. `fence(.Release)` lets a following `.Relaxed`
  write publish.
- **The content of an atomic invariant is objective.** Resources that
  depend on the view of the thread enter as `At(Q, w)`: "`Q`, published by
  the write `w`".
- **Compilation:** a `.Relaxed` load never passes a later store. On Arm,
  POWER and RISC-V the compiler puts a fake branch after it, left out when
  a branch, a dependency or an `Acquire`/`Release` is already there. The
  read part of a `.Relaxed` RMW (LSE) too. On x86, nothing.

### `Arc`

```
// clone: fetch_add(.Relaxed); only moves ghost tokens and halves the parts.

drop = function (T: * Type, arc: Arc(T), state: Heap) -> (state) {
    .Arc(block) = arc;
    (inside, opened) = invariant.open(handle);
    (old) = atomic.fetch_sub(at = block.count.ref, by = 1, order = .Release);
    (inside, last) = give_back(inside, old);    // the parts of this handle go in (Release allows it)
    invariant.close(opened, inside);
    match old == 1 {
        .No { }
        .Yes {
            atomic.fence(order = .Acquire);     // the Pending of the others become usable
            (whole) = invariant.cancel(handle); // whole Stake: the content comes back
            memory.free(at = block);
        }
    }
};
```

Without the `fence`, the `cancel` fails. Without the `cancel`, a `Stake`
is left, and it is a leak.

### Sequential consistency

`.Sequential(cells)` is an invariant over cells accessed with `.Sequential`
only, which the invariant guarantees by holding the whole access of each.
Its ghost state is synchronized. It is opened around an SC access to one of
the cells. Dekker and Peterson are proved with it.

`fence(.Sequential)` has a global history with coherence observations
(`Seen(cell, w)`), which is what hazard pointers and epoch reclamation use.
It is an assumption declared as an `extern`.

---

# 13. Ghost state, prophecies, `Trade`

```
pub extern Token: function (name: Name, value: V) -> 1 ghost Type;   // changes only as the Law allows
// Law(name): a state machine with fragments (variable, map, multiset, counter, constant),
// transitions and an invariant to keep.

pub extern Prophecy: function (name: Name, values: List(V)) -> 1 ghost Type;
// prophecy.new() makes one; an atomic extern marked as a resolver consumes the next value;
// it is resolved only with a runtime value, or with an erased value that reads no prophecy.

Trade = 1 type (Give: Type, Get: Type) {
    Trade(Kept: Type, kept: Kept, kept_size: NoSize(Kept), step: ghost function (kept: Kept, give: Give) -> Get),
};

lend = function (T: Type, items: List(T), vector: Ref(Vec(T)), held: 0 Vec(T, items, _),
                 access: Access(vector, held), index: u64, in_bounds: Lt(nat(index), length(items)))
    -> (element: Ref(T), piece: Access(element, nth(items, ...)),
        back: Trade(Give = Access(element, _), Get = Access(vector, _)));
```

`AtomicUpdate` is the same kind of package, for atomic specifications: look
several times, and give up or confirm once.

---

# 14. Bytes, unions, casts

```
Byte = ghost type { Uninit, Byte(n: u8), Piece(ref: Ref(u8), k: u64) };   // Piece: byte k of a pointer

to_bytes   = ghost function (T: Type, value: T) -> Array(Byte, size(T));      // always; padding is .Uninit
from_bytes = ghost function (T: Type, bytes: Array(Byte, size(T)), valid: Valid(T, bytes)) -> T;
copy_bytes = function (n: u64, target: Ref(Array(u8, nat(n))), source: Ref(Array(u8, nat(n))), ...);
                                   // memcpy; copies .Uninit and .Piece exactly
freeze_bytes = function (...);     // load, freeze, store: undefined bytes become some value, stable
Unaligned(T)                       // alignment 1, for packed data
```

The access to a cell of bytes becomes an access to a `T` when
`Valid(T, bytes)` and the alignment hold, and the other way too.

- **Pointer to integer:** through bytes, it gives the address, without
  exposing the provenance.
- **Integer to pointer:** it is not `Valid`. `with_address` or
  `from_exposed` is used.
- **A union** is a cell of bytes: read with `from_bytes` and written with
  `to_bytes`.

**What stays trusted:** the layout table, the byte order, the semantics of
LLVM for load, store, bitcast, memcpy and freeze, and IEEE-754.

---

# 15. Hardware, globals and compilation

```
pub extern Device: function (at: Ref(T), T: Type) -> * ghost Type;   // or 1, by the platform
status = device.read(at = uart.status);     // volatile; a value with no fact
device.write(at = uart.data, value = 65);
```

- **A mutable global** gives its access in the scope of `main`. A
  read-only one gives a `Frozen`.
- **Variables of a thread** give the access to each thread through `spawn`.
- **Compilation:** a parameter with access `1` becomes `noalias`, and one
  with a fraction becomes `noalias readonly`.

---

# 16. What was rejected

- the lends `ref`/`mut` and the types `Ref e`/`Mut e -> U`;
- `Owned`, `from`/`in`, `keep`;
- the arrow on parameters;
- `Ref(T, q)` with address and permission together, and the rule that
  `ref` takes a part;
- `address(...)` as the way to copy only the address;
- `Or(a, b)` and `Ref(T, at = e)`;
- implicit binders with no mark;
- `Frozen` built on an invariant;
- the level written by hand and the rule "+1 per nesting";
- `.Relaxed` moving a `Stake`;
- `ldapr` in the place of the fake branch.
