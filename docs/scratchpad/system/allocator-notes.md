# Allocator notes: the token on the record

Branch `research/allocator`, from `d72bff75`.

- `be4fbc8b` fix(kernel): a fact matches a former reached through a projection.
- `1daa0417` feat(std): an allocator names the token of its cells.

## The record as committed

```
pub Allocator = * type {
    pub Allocator(
        State: tracked Type,
        Owned: function (T: Type, at: Ref(T), part: Part) -> tracked Type,
        alloc, alloc_array, resize, free, free_array: as before, with `Owned(at, 1)` where `Alloc(at, id)` was,
        split: tracked function (T, at, p, q, alloc: Owned(at, part_sum(p, q))) -> (left: Owned(at, p), right: Owned(at, q)),
        join: tracked function (T, at, p, q, left: Owned(at, p), right: Owned(at, q)) -> (alloc: Owned(at, part_sum(p, q))),
        leak: tracked function (T, at, part, alloc: Owned(at, part)),
    ),
};
pub HeapAlloc = function (T: Type, at: Ref(T), part: Part) -> tracked Type { Alloc(at, heap, part) };
pub malloc: Allocator = .Allocator(alloc, alloc_array, resize = resize_array, free, free_array,
                                   Owned = HeapAlloc, split = heap_split, join = heap_join, leak = heap_leak);
```

- `heap_split`, `heap_join` and `heap_leak` are private tracked functions over
  the externs at `heap`. They are proved; no extern was added.
- The binder of the token stays `alloc` in every field, as in the externs,
  so `malloc`'s five externs fill the record as they are.
- `Vec = type (T, items, A: Allocator = memory.malloc)`, with `alloc:
  A.Owned(buf, 1)`. `Stack(items, A = malloc)` and `DList(items, A =
  malloc)` the same, and their `Holds` and `Entry` are indexed by `A`.
- No `id: Region` is left outside memory.lus.
- The names `Owned`, `split`, `join`, `leak` and `HeapAlloc` are provisional.

## Region survived, inside memory.lus

- It is the kind of memory C gave: malloc's (`heap`, which a Heap counts)
  or another C function's (`libc`, freed by `free_libc`).
- Its comment no longer calls it an identity of an allocator.
- It stays `pub`: `Alloc`'s signature is `pub` and names it, and a `pub`
  signature that mentions a private name is LUS1011.
- Rejected: two extern tokens, one for malloc and one for C.
  - That adds a trusted former, a split, a join and a leak, and a new
    entry in the compiler's parted tokens (`lus_elab::moves::by_part`,
    `lus_core` `scaled`, kernel `forms::scaled`).
  - A closed enum indexing one extern trusts less.
  - `libc` has no user in std; lang.md 4.2 uses it for `strdup`.

## The arena was not written

Two rules stop a bump allocator over a block of bytes from filling the
record's `alloc` for any `T: 1 Type`. Both were checked with the compiler:

1. **No run-time size of a type.** A bump moves its top by `size(T)`
   bytes, and `size(T)` is a `Nat` of the checker:
   ```
   width = function (T: 1 Type) -> u64 { size(T) };
   ```
   gives `LUS2001 type mismatch: expected u64, found Nat`. `align(T)` is the
   same. Only the externs (`alloc`, `index`, `slice`) get the size, which the
   backend fills in after monomorphization (memory.lus, header).
2. **An empty cell from bytes asks a whole layout.** `as_uninit` owes
   `whole(layout(T))` (lang.md 3.5, 4.6; rationale "`as_uninit` asks a whole
   layout"):
   ```
   cell_of = tracked function (T: 1 Type, raw: Ref(Array(Byte, size(T))),
       aligned: Aligned(T, raw), access: Access(raw, [.Uninit; size(T)]))
       -> (cell: Access(value_at(raw, T = T), .Uninit)) {
       bytes.as_uninit(raw, aligned = aligned);
   };
   ```
   gives `LUS3002 an equality hole fails: this hole has to prove
   bytes.whole(layout(T)) equal to Yes`. The record's `alloc` has no such
   premise, and its callers (`Vec`'s `new` and `grow`) are generic.

Two more things stand behind those two, and are not reached because of them:

3. **Counting what is out.** `State` is one type of the record, with no
   index, and `close` of an arena is outside the record. A count or a part
   held in `State` is existential after every call through the record. So
   no type of `close` can say that nothing is out.
   - The driver has the same need and solves it outside the record:
     `close` asks `Handle(D, inst, 1)`, whose part is in its type.
   - An allocator would need `State` and `Owned` indexed by an instance:
     a `Name`, as `Right(inst, part)` is, or a static cell as the identity.
     That is a change of the record's shape, so it was not made.
   - A ghost name made at run time cannot tie the two: a `Name` inside
     `State` and one inside `Owned` are two existentials, and nothing says
     they are one.
4. **A free that is a no-op still holds the access.** The access to the
   cell is a token, so a no-op `free` has to keep it in `State`. Freeing
   the block asks the whole access back, mended by position from the cells
   given back and the tail. That needs `Owned` and `State` to agree on where
   each cell is: a ghost map, authority in `State` and a fragment in `Owned`.
   The library has the pieces (`ghost.Map`, `cut`, `mend`, `apart`), but it
   is a large proof, and points 1 to 3 come first.

What would make it writable, from how Zig, Rust and C++ shape this:

- **A word for the size and alignment of a type**, as Zig's `@sizeOf` and
  Rust's `size_of`: an extern of memory.lus that the backend fills after
  monomorphization, `size_word(T) -> (n: usize, same: Eq(nat(n),
  size(T)))`. It trusts nothing beyond the table of layouts, which is
  trusted already.
- **An allocator of bytes**, as Zig's `rawAlloc(len, alignment)` and Rust's
  `Allocator::allocate(Layout)`. Typed cells become a function of the
  library over it, which asks `whole` where it makes the cell. That moves
  `whole` to the generic callers, `Vec`'s `new` and `grow` among them.
- **An allocator of one type**, as C++'s `allocator<T>`: an arena of cells
  of `T` over `Array(T, n)` needs neither the size word nor `whole`, since
  `index` and `slice` carry the size. The record would be indexed by its
  element type, and `Vec`, `Stack` and `DList` would each name the
  allocator of their cell type.
- **An index on `State` and `Owned`**, for point 3, as the driver's
  `Handle(D, inst, part)`.

Not decided: which of these. Each is a change to the record or to the
library's trust base, so it is the user's to choose.

## What was written instead

`compiler/tests/build/an_allocator_with_a_token_of_its_own`:

- A program declares an allocator over malloc whose `Owned` is its own
  tracked type, `Mine`, which holds the malloc `Alloc`.
- Its seven functions are proved and use no extern.
- A `Vec(u64)` on it grows twice, takes 7 and 9, reads both back with
  `get` and is freed.
- It builds and runs, printing `7 and 9 came back`, exit 0.

`compiler/tests/check/fail/a_cell_freed_by_another_allocator` has the
allocator in its own module, `kept.lus`:

- `memory.free` of a cell of `kept` is LUS4022: the `Alloc` inside a `Mine`
  is opened only in `kept.lus`.
- `kept.take_back` of a malloc cell is LUS4018: no `kept.Mine(theirs, 1)`
  is in scope.

In one file the checker opens `Mine` to reach the `Alloc` inside it. So a
token that holds another keeps its constructor private, and memory.lus
says so.

## Rules that got in the way of a Vec over any allocator

None of these appeared with `Alloc(at, id)`, a declared former that the
checker knows by name. Each appears with `A.Owned(...)`, a former of an
instance that is not known.

1. **A read below part 1 (LUS4019).**
   - The refusal: `access asks a field of vector, whose access is below
     part 1: the content holds a token, which has no part`, at
     `vector.buf[index]` in `get`.
   - The cause: the cut gives each token at a scaled part only for
     `Access`, `Alloc`, `Device`, `Stake` and `Seen` (lang.md 2.10;
     `lus_core::check::tokens` `scaled`, kernel `forms::scaled`).
   - What was done: `get` takes the whole access.
   - The fix that keeps shared reads: a rule that the `Owned` of an
     `Allocator` has a part, its last argument, with the record's `split`
     and `join` as its moves. It would go in core, elab and kernel, and in
     3.7 for `Splits`.
2. **Depth (LUS3006).**
   - The refusal: `Rest(...) reaches A.Owned(Array(T, nat(cap)), buf, 1),
     in the field shell.self.alloc, whose bound a field gives`.
   - The cause: `depth(A.Owned(...))` is an atom, and one at a binder inside
     the type is never below a level (3.6).
   - What was done: `lend` takes `shallow: Lt(depth(Rest(...)),
     .Succ(depth(T)))` and `plain: NoMask(Rest(...))`, and passes them to
     `trade.make`. A call decides both at its `A`. `Rest` became `pub`, since
     it is in `lend`'s signature.
   - The alternative: a rule that the token of an allocator reaches nothing,
     backed by a `NoMask` law in the record.
3. **Objective (LUS4028).**
   - `lend`'s lambda captures `held`, whose field `A.Owned(...)` is not
     known to be objective.
   - What was done: `lend` takes `owned: function (U: Type, at: Ref(U),
     part: Part) -> Objective(A.Owned(at, part))`, decided at the call.
4. **A layout of an erased instance (LUS6002, backend).**
   - The refusal: `Vec(_, A) has no layout here: it is stuck on
     #51.Owned(...)`, in `get`, `push`, `clear` and `lend`.
   - The cause: the backend folds every variable of the scope into one
     placeholder of unknown class, so `A.Owned(...)` counts as `1` and is
     asked for a layout (`lus_backend` `lower/types.rs`, `lower/erase.rs`
     `open_with`).
   - What was done: every function of vec.lus takes `A` as a key. Calls find
     it from the type of the Vec, as `grow` did before. It costs one copy of
     each function per allocator and nothing at runtime.
   - The alternative: keep the types of the folded variables, so that a
     projection's sort gives its class (rule 2 of 1.3). A former ending in
     `tracked Type` has no bytes at any instance (1.3: membership of `c
     Type` is by class).
   - lang.md 4.7 says "A function that mentions `A` only in types takes it
     erased". That no longer holds for a function that reads the Vec's
     fields.
5. **Two checkers read a fact on a whole type apart.**
   - Found with `kept: Objective(Vec(T = T, A = A))` as a parameter of
     `lend`. The core accepts it and the kernel refuses (LUS7001).
   - The core settles a fact `J(X)` at every node of its walk
     (`lus_core::walk`, "a fact of the judgment's own form in scope settles
     the whole type"). The kernel reads facts only at the leaves the rules do
     not decide (`lus_kernel::formation::Walk::open`).
   - lang.md 3 says "the part of the type that is asked", which reads both
     ways.
   - Not fixed: `lend` does not use that form. Repro:
     ```
     Box = type (A: Allocator) { Box(at: Ref(u8), alloc: A.Owned(at, 1)) };
     fact_of_the_type = function (A: 0 Allocator, held: 0 Box(A), kept: Objective(Box(A))) -> u64 {
         f: 0 function (u: Unit) -> Box(A) = function (u) { held };
         0
     };
     ```
6. **Fixed: a fact on a former reached through a projection** (`be4fbc8b`).
   - `lus_kernel::formation::spine_pairs` paired spines of applications
     only. So `function (n: Nat) -> Objective(K.Gate(n))` never fitted
     `K.Gate(1)`, and the kernel refused what the core accepted.
   - A projection of one field on both sides now pairs nothing.
   - Fixture `build/a_fact_on_the_former_of_a_record`. It fails with LUS7001
     without the fix (checked).

## lang.md changes

- **1.3, rule 6** (the paragraph "A constructor application is no call"):
  "`malloc` of `memory.lus` is the constructor `.Allocator` applied to the
  names of five functions" becomes "applied to the names of the functions
  that fill it". In rule 4's list, "`A.alloc(T = Node)` with `A: const
  Allocator(id)`" becomes "with `A: const Allocator`".
- **1.x, the example of `vec.get`** (the block around "T, id, A, held, read,
  in_bounds and solid are left out"):
  - drop `id: Region,`;
  - `A: 0 Allocator(id)` becomes `A: const Allocator`;
  - `read: Access(vector, held, part = _)` becomes `read: Access(vector, held)`;
  - the comment reads "T, A, held, read, in_bounds and solid are left out".
- **2.3, defaults** ("`Vec` declares `id: Region, A: Allocator(id) =
  memory.malloc`"): "`Vec` declares `A: Allocator = memory.malloc`
  (section 4.7), so `Vec(items)` takes `malloc`, and a `Vec` of another
  allocator writes it, `Vec(items, mine)` or `Vec(items, A = mine)`."
- **2.3, some-types** ("with `Pool = type (id: Region = heap)`"): the
  example becomes `Pool = type (A: Allocator = memory.malloc) { ... }`, and
  "`Pool` is `Pool(memory.malloc)`".
- **2.6, a default on a parameter**: "with `A: Allocator = memory.malloc` in
  the parameters of `Vec`".
- **2.15, function types with a key binder** ("as through `A: const
  Allocator(id)`"): "as through `A: const Allocator`".
- **3.3, `NoSize`**: `Region` stays in the list of types with no size. It is
  still data of class `0`.
- **4.2, `Alloc`.** The paragraph after the code block becomes:
  > `Alloc(at, by, part)` is the right to free the allocation at `at`, which
  > C gave. `by` is the kind of that memory, a `Region`: erased data whose
  > constructors are not exported. `heap` is memory that malloc gave, which a
  > `Heap` counts, and `libc` memory that another function of C gave, which
  > C's `free` takes back and no `Heap` counts. A `Region` is no identity of
  > an allocator: an allocator written in Luminus declares the token of its
  > own cells (section 4.7). An `Alloc` has a part, as an access has. …
  > (the rest as it is)
- **4.2, "Allocation"**: "the fields of `Allocator(id)`" becomes "the fields
  of `Allocator`".
- **4.2, "C's memory"**: "`libc` is the identity of memory that C allocated"
  becomes "`libc` is the kind of memory that another function of C gave".
- **4.7, "A trait with a type in it"**, in place of the paragraph and the
  code block:
  > `Allocator` hands out cells and takes them back, over two formers it
  > chooses: `State`, its state, and `Owned(at, part)`, the right to free a
  > cell it gave. Its five operations have the types of the externs of
  > section 4.2, with `State` in the place of `Heap` and `Owned` in the
  > place of `Alloc`. `split`, `join` and `leak` are the moves of
  > `split_alloc`, `join_alloc` and `leak` over `Owned`.

  The code block becomes the record as committed (above). `malloc`'s line
  is the one in memory.lus.

  The prose after the block:
  - "and its identity is `heap`, an erased constant" becomes "and its token
    is `HeapAlloc`, an `Alloc` of `heap`".
  - "An `Alloc(at, id)` says which allocator gave the cell, so only an
    `Allocator(id)` takes it back" becomes:
    > The one who writes an allocator declares its `Owned` beside the record,
    > a `tracked type` of its own or a function to one. The `Owned` of two
    > records are two formers, so the token of one does not answer a request
    > of the other (section 4.6). A token that holds another, as one over
    > malloc holds an `Alloc`, keeps its constructor private: in its own
    > module the checker opens it to reach the token inside (section 4.1),
    > and nowhere else (LUS4022).
- **4.7, "Fixing an instance in a type"**:
  - `Vec`'s block becomes `type (T: 1 Type, items: List(T), A: Allocator =
    memory.malloc)` with `alloc: A.Owned(buf, 1)`.
  - "which is another type by its `id`. `id` is implicit, found from the
    type of `A`." becomes "which is another type by its token".
  - The sentence "A function that mentions `A` only in types takes it
    erased, `A: 0 Allocator(id)` … `clear`, `lend`" is replaced by:
    > A function of `vec.lus` takes `A` as a key, found from the type of its
    > vector, even where it only reads or writes the vector. The field
    > `A.Owned(buf, 1)` of an erased `A` does not reduce, and a layout does
    > not depend on an erased value (section 5). A key is compiled once per
    > allocator and costs nothing at runtime. A function that calls through
    > `A` takes its state as a token too: `new`, `grow`, `free`.
  - `new`'s block: drop `id: Region,` and write `A: const Allocator =
    memory.malloc`. The comment reads "`A` is `malloc`, and the `Heap` in
    scope is found".
- **4.9, `lend`'s block**:
  - drop `id: Region,`; `A: 0 Allocator(id)` becomes `A: const Allocator`;
  - add the three parameters `shallow`, `plain: NoMask(Rest(…))` and
    `owned`, as vec.lus has them;
  - one sentence: "The token of `A` is not known in `lend`, so the depth,
    the `NoMask` and the `Objective` that the trade owes of what it keeps
    are parameters, which a call decides at its `A` (sections 3.6, 3.8,
    4.8)."
- **The table of modules** (the `memory.lus` row): "`Region`, `heap`,
  `Heap`, `Alloc`; the trait `Allocator(id)` and its one instance `malloc`"
  becomes "`Region`, `heap`, `Heap`, `Alloc`; the trait `Allocator`, its
  one instance `malloc` and its token `HeapAlloc`".
- **3, "The `decided` term"**: no change of text for the kernel fix. The
  sentence "It is read at the instance that matching its result against the
  part of the type that is asked finds" already covers a former reached
  through a projection. Point 5 above asks which parts are "asked": every
  node, as the core reads it, or the leaves only, as the kernel does.

## rationale.md entry, for 4.7

**The token of an allocator is the record's.**

- The decision: an `Allocator` carries `Owned(at, part)`, a former the one
  who writes the allocator declares beside the record, and the moves
  `split`, `join` and `leak` over it. It is no longer indexed by a
  `Region`.
- The reason:
  - `Region` had the library's two constructors, and only an extern made
    an `Alloc`. So no program could make an identity or a token of its own,
    and two records declared `Allocator(heap)` freed each other's cells.
    The identity was a convention.
  - A former on the record makes the one who writes the allocator the one
    who makes its token. Two records have two formers, which do not unify,
    so the invariant Rust states in prose for `Allocator::deallocate` ("the
    allocator that gave it") is checked here.
  - It is the driver's shape: `Right` and `Handle` are declared beside
    `Driver` and named by it.
- Rejected:
  - Keeping `Allocator(id)` with an exported `Region`. A constant is no
    token, and only an extern makes an `Alloc`.
  - An `Alloc(at, by)` indexed by the allocator's `State` type. It needs a
    trusted extern to mint an `Alloc` for any state, and it keeps the
    allocator's token outside the language.
  - Two extern tokens for malloc and C. They trust more than one former
    over a closed `Region`.
- What it costs, each written in vec.lus at its place:
  - The cut below part 1, `depth`, `Objective`, `NoMask` and the backend's
    layout know the library's tokens by name, and not `A.Owned`.
  - So `get` reads through the whole access.
  - `lend` takes the trade's facts as parameters.
  - Every function of vec.lus takes `A` as a key.
  - The rules that would lift these are in "Rules that got in the way"
    above, and are not decided.

## Tests run, each one filter

- `lus check --root std=std std`: exit 0. `lus check` of `examples`: exit 0.
  `lus check` runs the kernel too.
- `cargo test --profile checked -p lus_cli --test build --`:
  - `an_allocator_with_a_token_of_its_own`: 2 passed;
  - `a_fact_on_the_former_of_a_record`: 2 passed;
  - `lend`: 2 passed;
  - `heap`: 2 passed.

  No other build fixture uses `Vec`, `chain` or `dlist`.
- `--test check_fail --`:
  - `a_cell_freed_by_another_allocator`: 3 passed;
  - `a_constructor_its_module_does_not_export`: 3 passed.
- `--test holes -- a_branch_that_aborts_with_a_cell_that_cannot_die_in_scope`:
  3 passed.
- `--test work -- a_definition_with_many_facts_in_scope_stays_within_the_work_of_one`:
  1 passed.
- `--test library --
  every_file_of_the_library_dumps_and_checks_to_its_snapshots_with_no_error::<name>`,
  with `LUS_BLESS=1`, for chain, dlist, memory, vec, heap and lend: 1 passed
  each.
- `--test kernel -- the_kernel_refuses_nothing_the_checker_accepts`: 186
  passed.
- `--test kernel_library -- the_kernel_refuses_nothing_of_the_library`: 45
  passed.
- `cargo test -p lus_testkit --test sections`: 7 passed.
- `rustfmt --check` of the two Rust files changed: clean.

## Open, outside this work

- The library dumps of 25 files differ from their snapshots, from the
  driver work: arc_shared, binary_search, bits, counter, driver, effects,
  exposed, files, flag, floating, halves, hello, inline, mutex_counter,
  register, same_cell, seq_cell, slots, system, table, tagged, threads,
  widths, words and workers.
  - driver, inline and workers have no snapshot at all.
  - Recorded again in a scratch run, the other 22 differ in 113 lines, 253
    mentions of `Blocking` and none of the allocator. That run was then
    restored.
  - They were not recorded again here. Only the six files this work changes
    were.
- Not run: `check.sh`, clippy, `cargo doc`, the full suite.
