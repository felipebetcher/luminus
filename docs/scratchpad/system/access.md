# Ref and Access: the same token, written short

**Withdrawn.** The user chose to keep the long form: a sugar is a rule
more, and this one bought one `Access` in three (section 7, R14) at the
price of five rules of `lang.md` (section 8). The `Host` of `tasks.md` 2b
takes the same decision: no bare `host`, no implicit loop state, the hole
`_` of `Access(at, _)` where a function says nothing of its trace. What
follows is the record of what was tried and what the review found, kept
so that it is not tried again without this.


A proposal, not a decision. It stands beside `tasks.md` 2b, which gives the
`Host` the same treatment: the token stays, the writing shrinks, and what
is left out is what the checker finds today already. One round of review
went over the first draft, three readings by people who had not written
it: one attacking soundness, one rewriting the library with the short
form, one reading the compiler. Section 7 lists what they found; sections
3 and 4 are the proposal with every fix in.

Tags: **[P]** read in the primary source, **[S]** from a summary or
snippet, **[inference]** reasoning.

## 1. What costs, measured

A call costs nothing: `vec.push(vector = numbers.ref, item = 7)` finds the
access by its address (4.6). A signature costs three binders per cell:

```
show = function (at: Ref(u64), value: 0 u64, read: Access(at, value, part = _))
    -> (copy: u64, same: Eq(copy, value), read) { (copy = at.deref) };
```

In `std/` and `examples/` there are 174 mentions of `Access` in code and
about 104 erased content binders. Of the 174, the short form of section 3
covers 62, one in three; of the content binders, about 65, three in five.
What stays long, and why, is in section 7, item 14: a function that states
the content after, a content that is a `Content(T)` and may be `.Uninit`,
a part that is named or shared, an address that is computed. The gain is
almost all in the externs of `system.lus` and in readers: `fstat`, `poll`,
`accept`, `connect`, `getsockname`, `puts`, `vec.get`, `vec.size`,
`show`, `files.lus`, which give a cell back that nobody states anything
of.

## 2. What was rejected before, and why this is not that

The language had lends, `ref` and `mut` as prefixes of an expression with
types `Ref e` and `Mut e -> U`, "with their rule of what is alive and of
what a lend cites, about 2,700 lines in each checker" (rationale 2.10), and
the `Host` lent, "a rule of its own beside the one every token follows"
(rationale 4.2). They were a second mechanism. What follows adds no
mechanism: every token is still taken and given back (2.5), found by its
address (4.6), with its content and its part; only the spelling of a
binder and of a result changes, and the kernel sees the long form only.
Every "found" piece is a request or a hole the body is checked against,
never an assumption: a wrong short form is an error at the callee, not a
wrong program.

## 3. The rules

- **`x: own T`** in a binder list stands for four binders: `x: Ref(T)`,
  a content `c: 0 T`, a fact `Filled(c)`, and the whole access `a:
  Access(x, c)`. **`x: ref T`** stands for the same with `part = _`, any
  part. Part 1 is what a read at class `1`, a write and the end of the cell
  ask (2.10), so it is the ownership of the content, which is what `own`
  says; it is not the allocation, whose token is the `Alloc` and stays
  apart, found by `free` as today. `Filled` is in the expansion because the
  short form is for a full cell: for a scalar or a record with no array it
  holds by structure and costs nothing; for an array it says every cell is
  written, which is what a buffer handed to `write` or read by `sum_of`
  needs, and which a parameter alone cannot decide (3.1). A cell that may
  be `.Uninit`, in whole or in a cell of its array, is written long, as
  `alloc`, `fill` and `read` of `system.lus` are. The erased value
  parameters of a type, `own Vec(xs, T = T)`, go to the content binder
  only, since `Ref` leaves them out (2.10).
- **The content is named by the path, as a read is.** In an erased
  position, a type or a proof, `x.deref` is the whole content and `x.f` is
  the field `f` of it, the spelling 2.10 gives already for a local with an
  address, "in an erased position a path goes through no `Ref`: the
  content is named through the access", and `x.deref.f` is the error
  "write `x.f`" as it is today (LUS2011). In a binder list, a parameter
  list, a result, a tuple type or a constructor, it is the content binder
  of `x`'s expansion, the content at the entry, resolved by projection with
  no search, cut or mend: `push` writes its content after in terms of
  `vector.items`, the content before, as it writes `held.items` today. In
  a body it is the content of the access in scope at that point, after a
  write the value written, in a branch the branch's, after a `match` the
  `match` of the scrutinee over what each branch left (2.6), and where no
  access to `x` is in scope, after a `cut` that is not mended, the error a
  read gives (LUS4018); a mention that needs a mend writes the move in
  front (4.6). `p.f.deref` and `p.f.g`, where `p.f` is an `own` or `ref`
  field of a value, are that value's content field, lexically, in a type
  and in a body alike. Inside a lambda, `x.deref` of an outer binder is
  the entry content. A `Device` and an atomic `Cell` have no content
  (4.6), so `x.deref` at one is LUS4018.
- **A bare `x` in a result.** For a `ref` binder it is the access as it
  was, part and content, which is what a bare entry means today (2.5) and
  what the `Frozen` rule of 4.6 keys on, restated for a bare `ref x`. For
  an `own` binder it is the access back at a content the checker finds and
  decides full: three found fields, `v: 0 T`, `Filled(v)` and `Access(x,
  .Init(v))`, decided at each exit, so a body that moved the value out,
  cut the access and gave a part to a ticket or a thread, or left a cell
  of an array empty is refused there (LUS4005, LUS4019). The field has no
  name the program can write, as a found field, so it hides nothing: `->
  (at, same: Eq(copy, at.deref))` reads `at` as the address still. A
  function that states what the cell holds after writes the long form, as
  `swap`, `push` and `read` do; a function whose cell is whole and
  unchanged, and needs part 1 for it, writes long too, since the short
  `own` says less than today's bare access. This is the policy of
  `tasks.md` 2b for the `Host`: a bare `host` is `Host(append(did, done))`
  with `did` found, and a function that states a property writes `did`.
- **A bare entry inside a type argument of the result.** `Result((total:
  u64, values, host), Exited)` is not allowed today: "a tuple type has a
  bare entry nowhere else" (2.13). The rule is widened to a tuple type that
  is a type argument of the result, which `Result((host), Exited)` of
  `tasks.md` needs as well; until then such a result is written long.
- **A call is unchanged**, in every case the library has: the pun, `name =
  e`, the found content and access, a piece passed to a `ref` binder and
  cut by the search (4.6). What a call cannot do with a short-form callee
  is name the token or the content, `access = left`, `cells = x`, the
  spelling 2.3 gives for a search that would stop at an ambiguity
  (LUS4008); the two callees of the library that need it, both `cut`, stay
  long, and the rule is: a function a caller must disambiguate is written
  long.
- **An extern.** The same expansion. An extern with an `own` binder over a
  type that holds an array writes its result long: a bare result there
  would assert that C wrote every cell, and `extern` is the trust boundary.
- **Loops are as they are.** A captured cell whose content the body
  changes is still "carry it as a state" (LUS4023), written long, as
  `fill` and `table.lus` do. The first draft made it a found state; no
  written state of the library would have disappeared, a write that needs
  a fact of the content, `+ 1` on a found value, cannot be proved, and the
  error would move from the loop to a read far from it. The `Host` of
  `tasks.md` 2b keeps its implicit state, since a trace carries no
  obligation a write does.
- **Nothing else changes.** `x.deref` reads, `mut x.deref = e` and `mut
  x.f = e` write, `x[i]`, `x.f.ref`, `slice` and `cut` are as they are; a
  read still asks a full content and a write still asks part 1 (2.10); the
  errors LUS4005, LUS4018 and LUS4019 fire as they do; a `cut` by range or
  by field is written long, since it names parts. The checker prints a
  short binder with the names it has: the address by its name, the content
  as `x.deref`, the access as "the access to `x`", an unnamed found field
  as `_'N`, as LUS4019 prints `part = _` today.
- **Two reserved words.** `ref` is reserved already, "after a dot only"
  (1.5), and gains a place before the type of a binder. `own` is new;
  `ghost.lus` uses `own` as the name of a binder and a field, in `alloc`,
  `join`, `cut`, `valid`, `update` and `forget`, and `arc.lus`,
  `mutex.lus`, `slots.lus` and `mutex_counter.lus` write it at about 29
  sites: they are renamed, `held`, in the sweep. `Own` with a capital does
  not clash, names being case-sensitive. `mut` stays the head of a write.

## 4. Before and after

```
// show: shorter, equivalent; the access as it was
show = function (at: Ref(u64), value: 0 u64, read: Access(at, value, part = _))
    -> (copy: u64, same: Eq(copy, value), read) { (copy = at.deref) };
show = function (at: ref u64) -> (copy: u64, same: Eq(copy, at.deref), at) { (copy = at.deref) };

// swap: states the contents after, so the result is long; the parameters are short
swap = function (a: Ref(u64), b: Ref(u64), x: 0 u64, y: 0 u64, left: Access(a, x), right: Access(b, y))
    -> (left: Access(a, y), right: Access(b, x)) { ... };
swap = function (a: own u64, b: own u64) -> (left: Access(a, b.deref), right: Access(b, a.deref)) { ... };

// get of vec.lus: shorter, equivalent
get = function (T: * Type, id: Region, A: 0 Allocator(id), vector: Ref(Vec(T = T, A = A)), held: 0 Vec(T = T, A = A),
                read: Access(vector, held, part = _), index: usize, in_bounds: Lt(nat(index), length(held.items)), solid: Solid(T))
    -> (got: T, same: Eq(got, nth(held.items, nat(index), in_bounds)), read) { ... };
get = function (T: * Type, id: Region, A: 0 Allocator(id), vector: ref Vec(T = T, A = A),
                index: usize, in_bounds: Lt(nat(index), length(vector.items)), solid: Solid(T))
    -> (got: T, same: Eq(got, nth(vector.items, nat(index), in_bounds)), vector) { ... };

// push of vec.lus: the parameters short, the result long, since it states the content after
push = function (T: 1 Type, id: Region, A: 0 Allocator(id), vector: own Vec(T = T, A = A), item: T,
                 room: Lt(nat(vector.len), nat(vector.cap)))
    -> (after: 0 Vec(snoc(vector.items, item), A = A), access: Access(vector, after)) {
    held: 0 Vec(T = T, A = A) = vector.deref;     // the content before, named once, since the lemmas come after the writes
    ...
};

// sum_of of halves.lus: Filled comes with `own`; the nested bare entry needs the widened 2.13, else the long result
sum_of = function (n: Nat, items: List(u64), values: Ref(Array(u64, n)), long: Eq(length(items), n),
                   read: Access(values, items), count: u64, count_ok: Eq(nat(count), n), host: Host)
    -> Result((total: u64, read: Access(values, items), host: Host), Exited) { ... };
sum_of = function (n: Nat, values: own Array(u64, n), count: u64, count_ok: Eq(nat(count), n), host: Host(done))
    -> Result((total: u64, values, host), Exited) { ... };

// write of system.lus: shorter, equivalent; `Filled(cells)` is in the expansion
extern write: function (host: Host, descriptor: i32, n: Nat, at: Ref(Array(u8, n)), cells: 0 Array(u8, n), part: Part,
                        access: Access(at, cells, part), count: usize, within: Le(nat(count), n), full: Filled(cells))
    -> (host, access, got: i64, told: ...);
extern write: function (host: Host(done), descriptor: i32, n: Nat, at: ref Array(u8, n), count: usize, within: Le(nat(count), n))
    -> (host, at, got: i64, told: ...);

// fstat, and every extern that fills a record nobody states anything of
extern fstat: function (host: Host(done), descriptor: i32, at: own Status) -> (host, at, status: i32);

// a record with an own field, and the task state of tasks.md 2b
Half = (values: own Array(u64, 4));
Summed = function (state: Half) -> Type { Result((total: u64, read: Access(state.values, state.values.deref)), Exited) };
state: (socket: Descriptor, open: Open(socket, _), buffer: own Array(u8, 1024))

// read of system.lus, fill of 2.14, cut, mend, agree, lend's Rest, binary_search over items: List(T): long, as today
```

A call is unchanged in every case.

## 4b. Every position a binder stands in

The expansion is defined once, on a binder list, and a parenthesized list
is a binder list in every position (2.13); this table says what it comes
to in each place, and where it is an error.

| Position | `x: own T` and `x: ref T` mean | Why |
|---|---|---|
| a parameter of a function, an extern, a function type | the four binders; `x.deref` and `x.f` the entry content in the list, the flow content in the body | 2.5, 2.10 |
| a result, bare `x` | the access back, as it was (`ref`), or at a found full content (`own`); a field with no name | the bare entry of 2.5 |
| a result, `x: own T` written | a new cell given to the caller at a found full content, what a `move_in` of a library gives | a result is a binder list |
| a result at `.Uninit`, as `alloc` gives, or an array not all written | the long form: the short form is a full cell | `Filled` |
| a nested tuple type of a result, `Result((total, values, host), Exited)` | the bare entry, with 2.13 widened; long until then | 2.13 |
| a field of a tuple type or of a record, `Half = (values: own Array(u64, 4))` | the four fields; a pattern `(values) = state` names `values`, and the rest "go into scope with no name" (2.6); `state.values.deref` names the content where no access is in scope; a field with no name outside a result needs 2.13 widened too | 2.6, 2.13 |
| a field of a constructor, `Reading(socket, buffer: own Array(u8, 1024))` | the same | constructor fields are binders |
| a loop state, `loop (counter: own u64 = c)` | the address a state, the content a `0` state, `Filled` a `0` state and the access a tracked state, the three found at the entry and at every `self`; a body whose write needs a fact of the content writes the long state | 2.14 |
| a captured cell whose content the body changes | "carry it as a state" (LUS4023), as today | 2.14 |
| a lambda for a function type with an `own` binder | the lambda names `x`; "a found binder it does not bind is in scope with no name" (2.3); `x.deref` of an outer binder is the entry content | 2.3, 2.5 |
| a `0 function` or a `tracked function` | the same four binders, held at `0` as every binder there is | 1.3 |
| a parameter of a `type`, `Vec = type (T: 1 Type, items: List(T), ...)` | an error: a type's parameters are erased values, and a cell is none | 2.3 |
| a key, `x: const own T` | an error: a key is closed at compile time, and an address is not | 2.15 |
| a mark beside the word, `x: 0 own T` | an error: the expansion writes the marks itself | 1.2 |
| `own T` with `T` of class `0` or `tracked` | as `Ref(T)` is today: a cell with no bytes | 2.10 |
| `own Ref(U)` | one access, to the cell that holds the address; the cell `x.deref` points to needs its own | 2.10 |
| `own Array(U, n)` | the content is the array, every cell written; `x.deref` the array, `x[i]` reads as today, `content_at(x.deref, i)` a cell of it, `length(x.deref)` is `n` by `array_len`, and `nth` gives a `Content(U)`, as on any array | 2.10, 3.5 |
| a content that is a `List(T)` with a spec over it, `binary_search` | long: the cell's own type mentions the content, and `Sorted` is over the list of values | 2.10 |
| a content of type `Content(T)`, `read`, `move_out`, `freeze`, `agree`, 26 externs of `memory.lus` and `bytes.lus` | long: they may be `.Uninit` | 2.10 |
| a part named or shared, `cut`, `mend`, `as_value`, `arc.Parts`, two accesses at one address | long: `ref` names no part | 4.6 |
| a computed address, `at_offset`, `block.value.ref`, a global `counter` | long: the address is no binder | 2.10 |
| a `ref` binder where the body writes | LUS4019, "part 1 asked, less is held", as today | 2.10 |
| the long and the short form in one list | allowed, since the short is the long | the expansion |

## 5. How others write it

Rust's `&mut T` says nothing of the content after; Verus keeps `&mut` and
writes the content in a postcondition with `old(x)` [S], and uses an
explicit `PointsTo` token, the shape of `Access`, for raw pointers only
[S: a blog on Verus; the paper was not reread]. Creusot writes the final
content of a `&mut` as a prophecy, `^x` [S]. ATS, whose views `T @ L` are
what `Access` is (rationale 2.10), has the sugar exactly: "the special
symbol `&` in front of the type of a function argument indicates" call by
reference, "what is actually passed is the address of the left-value", and
`!p` "requires a proof of type `T @ L`" in scope [P: ATS2 book, "Left-Values
and Call-by-Reference"]; a view whose type changes across the call is
written `&T1 >> T2` [S]. Pulse writes `pts_to r v` long every time [S].
So the two shapes in use are Rust's, where the type says nothing of the
content and a spec says it, and ATS's, where the argument carries the view
and the result says the new one. This proposal is ATS's `&T` for the
binder, `>>` written as the long form, and Rust's silence as the default of
a result.

## 6. Rejected

- Lends as a mechanism, `ref e` and `mut e` in expressions with a rule of
  what is alive: rejected already, 2,700 lines per checker, and a second
  rule beside "every token is taken and given back".
- A content named by convention, `x_content` or `held`, instead of the
  path: a second name for one thing, which "one name per binder" refuses
  (rationale 2.3).
- `x.deref.f` for a field of the content: 2.10 spells it `x.f` for a
  local with an address already, and the erased path mirrors the running
  one, `mut x.f = e`.
- `x.deref` in a result meaning the content after: the content after of a
  bare `own x` is a found field with no name, and a result that names it
  defines it in terms of itself (`push`); the entry content is the one
  meaning a list can have, and the content after is a result binder, as
  `after` is today.
- A bare `own x` as a field named `x`: it would hide the address for the
  fields after it (2.13).
- A default content of `.Uninit`, or any content, without `Filled`: the
  caller could not read the cell again, and for an array the callee's
  `Filled` is exactly what a parameter cannot decide.
- The short form on an extern over an array, bare: a trusted claim that C
  wrote every cell.
- A captured cell as a found loop state: no state of the library would
  disappear, a write that needs a fact of the content cannot be proved on a
  found value, and the error moves away from its cause.
- `mut` as the word for the whole access, which the second reviewer
  proposed since `own` is a name of `ghost.lus`: `mut` says "writes", and
  part 1 is also what moves the value out and ends the cell; a rename of
  one binder of `ghost.lus` is the cost of the right word. The user's
  call.

## 7. The review

Three readings of the first draft; each finding was traced before it was
kept. The fix is in section 3.

**Soundness**

R1. *The bare `own` result promised `Full` and the parameter did not
    supply it*: an `own Array` with a bare result, or a callee that forgot
    a cell, would let the caller read bytes nothing defined if `Full` were
    assumed; and `id = function (x: own T) -> (x) { }` was refused, since
    `Filled` of a type variable is undecided (3.1). CONFIRMED. Fix:
    `Filled` in the expansion, decided at the exit; the short form is a
    full cell.
R2. *`x.deref` in a result was undefined*, and the draft's own `push`
    used it as the content before while section 6 rejected that reading;
    the content after is a later field, a forward reference in a
    telescope (2.13). CONFIRMED. Fix: in a list, the entry content; the
    content after is a result binder.
R3. *A bare `x` was a field named `x` of type `Access`* and hid the address
    for the fields after it (2.13); and a bare entry is not allowed in a
    nested tuple of a result, so the draft's `sum_of` was ill-formed.
    CONFIRMED. Fix: a nameless found field; 2.13 widened for a type
    argument of the result.
R4. *The array content binder was undefined*: the draft's `sum_of` lost
    `contents(items)`, so `values[i]` owed a `Full` nothing decided, and
    `long` became vacuous by `array_len`. CONFIRMED. Fix: R1.
R5. *The found loop state could not leave a loop that is a statement*, and
    `bump`'s `+ 1` owed an overflow bound on a found value (2.12).
    CONFIRMED. Fix: no found cell state; loops as today.
R6. *`x.deref` in an erased position contradicted 2.10 as written*: "a
    path goes through no `Ref`" and "`p.deref.x` is the error 'write
    `p.x`'". CONFIRMED. Fix: the erased spelling is `x.f` and `x.deref`,
    as 2.10 has it; two sentences of 2.10 are amended, "a type speaks of
    what a cell holds through the content of its access, never through the
    address" and "a read stands in code only".
R7. *A path through a value with an `own` field had two readings*: the
    field's content lexically, or the flow content of an access found at
    that address. CONFIRMED. Fix: `p.f.deref` is the field's content,
    lexically; the flow reading is for a variable whose expansion put the
    access in scope.
R8. *A lambda's outer `x.deref`* had no access in scope. PLAUSIBLE. Fix:
    the entry content.
R9. *The bare `own` says less than today's bare access*, which gives the
    content back unchanged; a mechanical sweep would drop `Eq(after,
    before)` silently, and 4.6's `Frozen` rule keys on the bare name.
    CONFIRMED. Fix: whole-and-unchanged stays long or becomes `ref`;
    `Frozen` restated for a bare `ref x`.
R10. *`own Vec(xs, T = T)`* was undefined: `Ref` leaves erased value
     parameters out. CONFIRMED. Fix: they go to the content binder.
R11. *The draft's `push` was ill-typed*: `snoc_spare` is an `Eq` lemma.
     CONFIRMED. Fixed in section 4.
R12. Sound as written: two binders to one cell, `own` plus `ref`, two
     `ref`, `own` of a cell plus `ref` of a field, each refused or halved
     by the rules of 4.6 as today; a `ref` result keeps its part exactly;
     a callee that leaves the cell not full is refused at the callee in
     every case, moved out, cut, forgotten; `Exited` paths excuse as 2.6
     says; records with `own` fields read their long fields for `Splits`,
     `depth`, `Objective` and `NoThread`; two mentions of `x.deref` in one
     type denote one content.

**Expressiveness**

R13. *`own` is a name*: `ghost.lus` binds `own` in six functions and four
     files write it at about 29 sites. CONFIRMED. Fix: renamed in the
     sweep, or `mut`; section 6.
R14. *The count*: 174 mentions of `Access` in code; 42 short under the
     draft, 62 with the fixes, 112 long: `memory.lus` 64 of 71
     (`Content(T)` or a part 24, a stated content 26, cut and mend 8, a
     computed address 4), `system.lus` 4 of 39, `vec.lus` 15 of 22
     (`Rest`, the `Trade` of `lend`, results after), `bytes.lus` 10 of 13,
     `halves.lus` 2 of 4 without the widened 2.13. Of the content binders,
     about 65 of 104 disappear. "Four in five" was wrong; one in three and
     three in five are the numbers. PLAUSIBLE as a classification.
R15. *A call cannot name the token of a short-form callee*, `access =
     left`, the spelling 2.3 gives where the search is ambiguous
     (LUS4008); two callees of `memory.lus`, both `cut`, need it.
     CONFIRMED. Fix: such a callee is written long.
R16. *A bare `own` on an extern over an array* asserts what C wrote.
     PLAUSIBLE. Fix: long.
R17. *The 2.10 row on `.Uninit`* was false for arrays, which convert from
     `.Uninit` by `spread`. CONFIRMED. Fix: the rule is `Filled`.
R18. *`nth` on an array content gives a `Content(T)`*, so `Eq(got,
     nth(...))` on an `own Array` mismatches; `content_at` and
     `Eq(.Init(got), ...)` as `read_at` writes. CONFIRMED. In the table.
R19. Writes short: `show`, `vec.get`, `vec.size` (as `ref`), `vec.clear`,
     `system.write`, `fstat`, `poll`, `accept`, `connect`, `bind`,
     `getsockname`, `setsockopt`, `open`, `getenv`, `puts`,
     `error_cell_of_*`, `files.lus`, `slots.lus`; the parameters of `swap`,
     `push`, `set`, `grow`, `lend`, `read`, `recv`, `sum_of`, `arc.get`
     with a long result. Writes long: `fill`, `cut`, `mend`, `agree`,
     `Rest`, `binary_search`, `counter.lus`, `table.lus`, `arc.Parts`,
     `atomic.share`.

**The compiler, read and probed**

R20. Binder lists are read in five places of `lus_elab` (signatures,
     tuple types, `type` parameters, constructor fields, loop states) and
     one parser rule; one AST binder makes one core binder today, and the
     one one-to-many hook pushes erased binders in front, so the access
     after `x` needs the hook to give a list. About 250 lines. Roles need
     no change: the content is implicit and the access found by the rules
     that exist. A `0` mark written by hand on a type of class `0` is
     LUS2018, so the expansion writes the marks itself.
R21. `x.deref` in an erased position: a local with an address already
     means its content there (`erased_content` in `memory.rs`), and a
     `Ref` path ends in LUS2011 today; sending it to the same lookup with
     `x` as the address is about 50 lines, and the list reading about 100
     more.
R22. A found content at a result, `-> (a: Access(at, .Init(_)))`, checks
     today, the `_` a hidden field found by unification; a body that
     leaves `.Uninit` is refused (LUS3002), with a message that prints the
     unknown raw and wants tidying. One limit: a `Full` hypothesis in
     scope does not let a read through (LUS4005); with `own`, contents at
     the edges are `.Init(v)` by construction.
R23. Patterns: fields a tuple pattern leaves out stay reachable as paths
     of the scrutinee, which is why `(values) = state;` works today; a
     field with no name exists only in a result (`tuple.rs`), so a record
     such as `Half` needs the expansion to make one outside results.
R24. Printing: types print by binder name, an unnamed one as `_'N`; the
     content prints as `x.deref` since its local has no name; the access
     needs a text, "the access to `x`". No reverse mapping. The kernel
     sees core terms only, nothing to change.
R25. Size: about 750 lines in `lus_elab`, 100 in `lus_syntax`, 500 of
     tests, none in `lus_core` or `lus_kernel`. The sweep: 22 of 100
     triples mechanical, the rest by hand with the parameter short and
     the result long; in the compiler's fixtures, many test the long form
     on purpose and stay.

## 8. What changes where

- `lang.md` 1.5: `own` reserved; `ref` and `own` before the type of a
  binder. 2.5: the expansion, the bare `x` of an `own` and of a `ref`,
  the nameless field, an extern over an array. 2.10: `x.deref` and `x.f`
  in an erased position for a `Ref` binder; "a type speaks of what a cell
  holds through the content of its access, never through the address"
  and "a read stands in code only" amended; a line that the short form
  is a full cell. 2.13: a bare entry in a tuple type that is a type
  argument of the result; a field with no name outside a result. 4.6: the
  `Frozen` rule for a bare `ref x`. `rationale.md` in the same places,
  with section 6.
- `ghost.lus`: the binder `own` renamed; `arc.lus`, `mutex.lus`,
  `slots.lus`, `mutex_counter.lus` with it.
- `std/` and `examples/`: the sweep of section 7, R19, keeping the 112
  long.
- Compiler: R20 to R25; `tasks.md` 2b's `ran` state of a loop shares the
  loop path only.
