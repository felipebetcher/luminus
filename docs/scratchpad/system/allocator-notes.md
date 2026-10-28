# Allocator notes: the token on the record, an arena in Luminus

Branch `research/allocator`, from `d72bff75`. Commits of this work, oldest
first:

- `be4fbc8b` fix(kernel): a fact matches a former reached through a projection.
- `1daa0417` feat(std): an allocator names the token of its cells.
- `04f91caf` backend: a field of an erased instance has its declared class.
- `e6b7617f` the laws of the token, and the depth fact.
- `0f342097` the token of an allocator has a part.
- `44197785` `size_word`, `align_word`, `Fits`, an instance, the number at 0.
- `92dc7262` fix(model): the size and the alignment as words take no step.
- `7616bd4f` an allocator's state is a value; the elab rule of a key's former.
- `34f7d17b` the instance is of a type the allocator chooses.
- `4b7ace93` feat(std): `map_join_singletons`.
- `3fd07f81` feat(std): `address_offset`, the number of a range at any offset.
- `d679e1b2` test(build): an arena written in Luminus.
- `7be101ab` docs(std): the comment of `Allocator` names its instance, state and `Fits`.

Merged from `research/driver`: `b7eb0aa7` and `1be2e040`.

## The record as committed

```
pub Allocator = * type {
    pub Allocator(
        Instance: 0 Type,
        State: function (inst: Instance) -> 1 Type,
        Owned: function (inst: Instance, T: Type, at: Ref(T), part: Part) -> tracked Type,
        Fits: function (T: Type) -> 0 Type,
        alloc, alloc_array, resize: the externs' types, with `inst`, `state: State(inst)`,
            `fits: Fits(T)`, and `Owned(inst, at, 1)` where `Alloc(at, heap)` was,
        free, free_array: the same, with no `fits`,
        split, join, leak: the moves of `split_alloc`, `join_alloc` and `leak` over `Owned`,
        plain: function (inst, T, at, part, plain: NoMask(T)) -> NoMask(Owned(inst, at, part)),
        objective: function (inst, T, at, part) -> Objective(Owned(inst, at, part)),
        shallow: function (inst, T, at, part) -> Lt(depth(Owned(inst, at, part)), .Succ(depth(T))),
        objective_instance: Objective(Instance),
        home: function (here: Unit) -> Instance,
    ),
};
```

- malloc: `Instance = Name`, `State = HeapState` (`Heap(inst)`), `Owned =
  HeapAlloc` (`Alloc(at, heap, part)`), `Fits = HeapFits` (`Unit`), and
  `home` gives `heap_instance`. `Heap = tracked type (inst: Name =
  heap_instance)`, so a program of malloc writes no name and no state.
- The five externs fill the record as they are, each with the erased
  `inst`, `state` and `fits`. `heap_split`, `heap_join` and `heap_leak` are
  proved; no extern was added for them.
- `Vec`, `Stack` and `DList` take `A: Allocator = memory.malloc` and `inst:
  A.Instance = A.home(.Unit)`. Generic code passes `state` and binds the one
  that comes back.
- `lend` keeps its signature: it binds the laws in its body.
- No `id: Region` is left outside memory.lus.

## Region survived, inside memory.lus

- It is the kind of memory C gave: malloc's (`heap`, which a Heap counts)
  or another C function's (`libc`, freed by `free_libc`).
- Its comment no longer calls it an identity of an allocator.
- It stays `pub`: `Alloc`'s signature is `pub` and names it, and a `pub`
  signature that mentions a private name is LUS1011.
- Rejected: two extern tokens, one for malloc and one for C. That adds a
  trusted former, a split, a join and a leak, and a new entry in the
  compiler's parted tokens. A closed enum indexing one extern trusts less.

## The arena

`compiler/tests/build/an_arena/main.lus`. No extern and no unproved lemma.
It builds and runs, with and without the facts:

```
7 and 9 came back
the arena is closed
exit 0
```

The shape:

- `open(count)` takes `count` words from malloc. Its instance is `Id(name,
  words, block)`: the ghost state's name and the block.
- `State(inst)` is a `type` with bytes: the base, the top, the count of cells
  out and the size, each a word. Beside them are the list of chunks, the
  `Holds` of the words before the top, the access to the tail, the `Alloc`
  of the block, and the ghost authority.
- A cell of `T` is the front of the fewest words that hold it, one at least.
  The rest of its last word, the slack, stays in `Holds`.
- `Owned(inst, T, at, part)` holds the slot, the place agreed on, where the
  cell is, its size, and a fragment of the ghost state at its slot at
  `part`.
- `free` joins the fragment at part 1 to the authority. `valid` says the slot
  is out, `give_back` puts the bytes and the slack back as words, the move
  `Give` sets the chunk back, and `out` goes down by one.
- `resize` always gives `.Error`: an arena never moves a cell. `vec.grow`
  then takes a new cell and copies, as it does for malloc when realloc fails.
- `close` checks `out == 0` at run time. Then every chunk is back (`outs ==
  0`), `mend_all` gives the whole block, and malloc frees it. Where a cell is
  out, the state comes back.
- `home` is `.Id(heap_instance, nowhere)` with `nowhere =
  memory.static(value = [], T = Array(u64, 0))`. The empty array types and
  builds, so no one-word static was needed, and the block is no `Option`.
- `main` opens an arena of 64 words, puts a `Vec(u64)` of capacity 0 on it,
  grows it twice, pushes 7 and 9, reads them back, clears and frees it, and
  closes the arena.

What made it writable, each decided and committed:

1. `size_word` and `align_word` (`44197785`). The backend writes each as a
   constant of the instance. `alloc_array` multiplies `size_word(T)` by the
   count with `mul_checked`: the size of `Array(T, nat(count))` is no
   constant (see "Compiler findings").
2. `Fits` (`44197785`), the arena's premise on `T`: a whole layout, a size
   above 0, and an alignment that divides 8. A hole computes it on a closed
   `T`. Size above 0 is there because an array of cells of no size is not
   whole (`bytes.whole_array`).
3. An instance of a type the allocator chooses (`34f7d17b`), and a state that
   is a value (`7616bd4f`). The arena's state and every token name one block,
   and nothing is agreed on at run time.
4. `address_offset` (`3fd07f81`), the number of a range at any offset. The
   arena uses it twice:
   - `aligned_cell`: a cell carved at the front of aligned words is aligned
     (offset 0);
   - `cell_number`: a cell's number is the block's plus 8 times its place, so
     in `join` two slots at one address are at one place. `Laid`, a data
     invariant in `Sound`, says that each chunk starts where the ones before
     it end and has a word at least, so two slots at one place are one
     (`one_slot`).

Rejected routes, kept here with their reason:

- **An axiom of the arena's own**: there is no decidable equality of `Ref`,
  so a ghost map keyed by the cell's address cannot be built. Choice (b),
  the instance of the allocator's type, replaced it.
- **Cells of exactly `size(T)` bytes**: they need no law of numbers only
  where every cell has alignment 1. The arena serves alignments up to 8, so
  cells are rounded to words and the law is the one at offset 0, now
  `address_offset`.
- **No law for `join`, (b)**: one run-time compare per alloc, `address >
  last`, and fragments keyed by the number. It pays a branch that never
  fails at run time for a fact the model already holds.
- **No `join`, (c)**: the record asks for one, so there would be no arena at
  all.

## Rules that got in the way of a Vec over any allocator, and how each was closed

Each appeared with `A.Owned(...)`, a former of an instance not known, where
`Alloc(at, id)` had been a former the checker knows by name. All are closed
in the compiler, and vec.lus has its old signatures.

1. **A layout of an erased instance (LUS6002, backend)** — `04f91caf`.
   The fields of a constructor are also read under the parameters of their
   type as it declares them (`lus_backend::lower::erase`,
   `open_ctor_fields`, `declared_classes`). A field whose class is not
   known at the arguments takes its declared class when that is `tracked`
   or `0`: membership of `c Type` is by class, at every argument (1.3).
2. **Depth (LUS3006)** — `e6b7617f`. The law `shallow`, and the depth walk
   reads a fact in scope `Le(depth(P), depth(Q))` or `Lt(depth(P),
   .Succ(depth(Q)))`, or a function type ending in one
   (`lus_core::check::nosize::depth_bound_by`, `lus_core::depth::bounded`,
   `lus_kernel::formation::bound_by`). The decided term holds each fact the
   walk used whose bound is a `depth(Q)`.
3. **NoMask and Objective (LUS4025, LUS4028)** — `e6b7617f`, library only.
   The laws `plain` and `objective`. Both matchers gained an array case
   (`lus_core::check::nosize::Matcher::pattern`,
   `lus_kernel::formation::fit_heads`).
4. **A read below part 1 (LUS4019)** — `0f342097`. The token of an
   allocator has a part, its last argument. The cut scales it as it scales
   an `Alloc`, and `Splits` holds of it (`allocator_token` in
   `lus_core::check::tokens` and `lus_kernel::forms`). `Owned` is found by its
   place in the record, now the third field.
5. **The state at every call** — `7616bd4f`. With `State -> 1 Type`, every
   malloc call wrote its state. `lus_elab::call::former_of_a_key`: a binder
   whose type is a former of a key, `state: A.State(inst)` with `A: const
   Allocator`, is a token or a value by the key a call fixes. A call that
   leaves it out asks the tokens in scope where it ends, after the key's
   default. `vec.new(cap = 16, T = u64)` writes nothing.
6. **`home` and objectivity** — `34f7d17b`. `home: Instance` made the record
   non-objective at every `Instance`. `home` is a function of `Unit`, and the
   law `objective_instance` says it of the instance, which a lambda that
   captures one reads.

### Disagreements of the two checkers, not fixed

7. **A fact on a whole type.** `kept: Objective(Vec(T = T, A = A))` as a
   parameter: the core accepts it and the kernel refuses (LUS7001). The
   core settles a fact at every node of its walk, and the kernel only at
   the leaves the rules do not decide. lang.md 3, "the part of the type that
   is asked", reads both ways. Repro:
   ```
   Box = type (A: Allocator) { Box(at: Ref(u8), alloc: A.Owned(A.home(.Unit), at, 1)) };
   fact_of_the_type = function (A: 0 Allocator, held: 0 Box(A), kept: Objective(Box(A))) -> u64 {
       f: 0 function (u: Unit) -> Box(A) = function (u) { held };
       0
   };
   ```
8. **A call whose argument holds the token of a record at a concrete
   instance.** The kernel refuses (LUS7001), the base kernel `d72bff75` too:
   ```
   Kit = * type { Kit(Gate: function (n: Nat) -> tracked Type) };
   Open = tracked type (n: Nat) { Open };
   kit: Kit = .Kit(Gate = Open);
   Held = type (items: Nat, K: Kit = kit) { Held(n: u64, m: u64, gate: K.Gate(nat(n))) };
   last = function (K: 0 Kit, at: Ref(Held(K = K)), held: 0 Held(K = K), read: Access(at, held))
       -> (m: u64, read) { (m = at.m) };
   main = function (host: Host) -> (host) {
       box: Held(3) = .Held(n = 3, m = 9, gate = .Open);
       (m) = last(at = box.ref);
       .Held(gate = .Open) = box;
   };
   ```
   The arena does not meet it: its `main` builds no type holding an
   `arena.Owned`; `vec.new` does, generically.
9. **`depth(P)` in a goal of 3.1, where a part of `P` is an atom.** The core
   reads `depth(Alloc(at, heap, part))`, with `T` a variable, as
   `depth(T)`; the kernel reads it as an atom, as lang.md 3.6 says. The core
   is the one to fix.
10. **A `0` written on the binding of a lambda that calls a law.** The core
   accepts it, the kernel refuses ("a class written on a type does not fit
   the type"). With no class written, both accept it.

- **Fixed: a fact on a former reached through a projection** (`be4fbc8b`),
  `lus_kernel::formation::spine_pairs`. Fixture
  `build/a_fact_on_the_former_of_a_record`.

### Compiler findings from the arena, not fixed

11. **A type that holds a former that holds itself at new parameters is
    slow to declare.** `State` held `Holds(block, 0, chunks)`, whose `more`
    is `Self(block, add(lo, k), after)`. `lus_elab::top::never_stored` runs
    `lus_core::depth::stored` (lang.md 4.8) on `State`. The walk meets
    `Holds` at a new `lo` at every level, so never at `Self`. It goes to
    `MAX_FORMERS` (256) and gives `TooDeep`, which `stored` reads as no
    mention. On the way, `is_self` compares each level with every open one
    by conversion, on growing `add(add(…))` terms: about 3 minutes for one
    declaration, with no error.
    - Fixed in the arena by making `lo` an index that each constructor binds
      (`End(at)`, `Back(at, …)`). The parameters `(words, block)` are then
      the same in `more`, and the walk stops at `Self` at once. `Laid` is
      written the same way.
    - The compiler could compare only the parameters a judgment reads, or
      stop `stored` at the first former it has read at all. std's
      `chain.lus:58` and `dlist.lus:82` have the same shape, and their
      fields are cheap, so they do not show it.
12. **A token search that goes too deep, with no note.** In `open`, a field
    `tail: Access(at_offset(block, nat(top), count = sub(words, nat(top))),
    …)` at `top = 0`, found from the `Access(block, …)` of `alloc_array`
    with `offset_whole` in scope, is LUS9002 on the whole definition, with
    no note of a limit. A `cast` along `offset_whole`, written by hand,
    checks at once.
13. **A stuck `match` is compared by the environment it captured.**
    `held_of(state) = match state.book {…}` does not convert between
    `held_of(rest)` and `held_of(.Pieces(variable_join(.Free, rest.book),
    …))`, though both books are `rest.book`. The difference the core shows
    is "captured 0": `rest` against the constructor. With `held_of(book)`
    over the book, the two convert. The core and the kernel were not
    compared on it.
14. **`size_word` of a type whose layout waits on a run-time count is an
    internal error at build.** `size_word(T = Array(T, nat(count)))` checks,
    and the build gives LUS9003, "the size or the alignment of a closed type
    does not compute". A user error (LUS6002, "has no layout here") at the
    instance would say what to do: multiply by the count.

## lang.md changes

Part A, as before, with the record's new shape:

- **1.3, rule 6**: "`malloc` of `memory.lus` is the constructor
  `.Allocator` applied to the names of five functions" becomes "applied to
  the names of the functions that fill it". In rule 4's list, "`A.alloc(T =
  Node)` with `A: const Allocator(id)`" becomes "with `A: const Allocator`".
- **1.x, the example of `vec.get`**: drop `id: Region,`; `A: 0
  Allocator(id)` becomes `A: 0 Allocator`, and `inst: A.Instance` is added
  after it; the comment reads "T, A, inst, held, read, in_bounds and solid
  are left out".
- **2.3, defaults**: "`Vec` declares `A: Allocator = memory.malloc` and
  `inst: A.Instance = A.home(.Unit)` (section 4.7), so `Vec(items)` takes
  `malloc` and its one instance, and a `Vec` of another allocator writes it,
  `Vec(items, A = mine, inst = place)`."
- **2.3, some-types**: the example becomes `Pool = type (A: Allocator =
  memory.malloc) { ... }`, and "`Pool` is `Pool(memory.malloc)`".
- **2.6, a default on a parameter**: "with `A: Allocator = memory.malloc` in
  the parameters of `Vec`".
- **2.15, function types with a key binder**: "as through `A: const
  Allocator`".
- **3.3, `NoSize`**: `Region` stays in the list of types with no size.
- **4.2, `Alloc`**, the paragraph after the code block:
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
- **4.9, `lend`'s block**: drop `id: Region,`; `A: 0 Allocator(id)` becomes
  `A: 0 Allocator` with `inst: A.Instance`. After the block: "`lend` binds
  the laws `plain`, `objective` and `shallow` of `A` in its body: they say
  of the right to free the block what the trade owes of what it keeps
  (sections 3.6, 3.8, 4.8)."
- **2.10, the cut by field below part 1**: the list "an `Access`, an
  `Alloc`, a `Device`, a `Stake` or a `Seen` at its own part scaled" adds
  "or the token of an allocator, `A.Owned(inst, T, at, part)` with `A` an
  `Allocator` (section 4.7)".
- **3.7, `Splits`**: the first item adds "and the token of an allocator,
  `A.Owned(inst, T, at, part)`, whose `split` and `join` are in its record
  (section 4.7)".
- **3.6, depth**: after "a type variable, an application of a variable and
  a call that does not reduce reach `depth` of themselves", add:
  > unless a fact in scope bounds them: `Le(depth(P), depth(Q))`,
  > `Lt(depth(P), .Succ(depth(Q)))`, or a function type that ends in one.
  > Where `P` is that part at an instance that matching finds, as for a fact
  > of 3.7, the part reaches what `Q` reaches there. A fact whose bound is
  > not a `depth(Q)` is a fact of 3.1 and bounds no part. The decided term
  > of the hole holds each fact that bounded a part.
- **1.3 or section 5, layout**: where the layout reads the class of a field:
  > A field whose type is not known at the arguments, where it waits on an
  > erased value, has the class it has under the parameters of its type as
  > they are declared, where that class is `tracked` or `0`: such a type is
  > a member of `tracked Type` or `0 Type` at every argument, so it has no
  > byte at any. `A.Owned(inst, buf, 1)` with `A` erased is such a field.
- **3, "The `decided` term"**: no change of text. Disagreement 7 asks which
  parts are "asked".

Part B:

- **4.7, "A trait with a type in it"**, in place of the paragraph and the
  code block:
  > `Allocator` hands out cells and takes them back. It chooses the type of
  > its instances, `Instance`, and three formers over an instance: `State`,
  > what a program holds to reach it, `Owned(inst, at, part)`, the right to
  > free a cell it gave, and `Fits(T)`, what it asks of the type of a cell.
  > Its five operations have the types of the externs of section 4.2, with
  > `State(inst)` in the place of `Heap`, `Owned(inst, …)` in the place of
  > `Alloc`, and `fits: Fits(T)` where they make a cell. `split`, `join` and
  > `leak` are the moves of `split_alloc`, `join_alloc` and `leak` over
  > `Owned`. `home` gives the instance a type names where it names none.

  The code block is the record as committed (above), and `malloc`'s lines
  are the ones in memory.lus. After it:
  > A state is a value of class `1`: an arena's is the words of its top and
  > its count, with the tokens of its block beside them. malloc's is a
  > `Heap(inst)`, a token with no byte, which stands where `1 Type` is asked,
  > since membership of a class is by class (1.3). malloc's instance is a
  > `Name`, `heap_instance`, which is the default of `Heap`, and its `Fits`
  > is `Unit`. So a program of malloc writes neither.
  >
  > `plain`, `objective` and `shallow` are laws on the token, as `trans`
  > and `total` are laws of `Ord`: it mentions no `Mask` where the type of
  > its cell mentions none, it is objective, and it reaches no more than the
  > type of its cell (sections 3.6, 3.8, 4.8). `objective_instance` says
  > that an instance is objective, for a lambda that captures one. An
  > instance leaves the four out, and a hole decides each at its types. A
  > generic function that holds the token where a judgment is asked binds
  > them, and they are facts in scope.
  >
  > The token of an allocator has a part, its last argument, and the
  > record's `split` and `join` are its moves. So a cut below part 1 gives it
  > at its part scaled, as it gives an `Alloc`, and `Splits` holds of it
  > (sections 2.10, 3.7). A token whose part says nothing has no `split` of
  > that type, so no instance of such a token is written.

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
    memory.malloc, inst: A.Instance = A.home(.Unit))` with `alloc:
    A.Owned(inst, buf, 1)`.
  - "which is another type by its `id`. `id` is implicit, found from the
    type of `A`." becomes "which is another type by its token, and by its
    instance".
  - "`A: 0 Allocator(id)`" becomes "`A: 0 Allocator`", and "`A: const
    Allocator(id)`" becomes "`A: const Allocator`".
  - `new`'s block: drop `id: Region,`; write `A: const Allocator =
    memory.malloc, inst: A.Instance = A.home(.Unit), state: A.State(inst)`,
    and `fits: A.Fits(T)`. The comment reads "`A` is `malloc`, its instance
    is `heap_instance`, and the `Heap` in scope is the state".
- **2.3 and 4.7, a binder whose type is a former of a key**, after the
  rule of a binder found at the call:
  > A binder whose type is a former of a key, `state: A.State(inst)` with
  > `A: const Allocator`, is a token or a value by the key the call fixes. A
  > call that leaves it out asks the tokens in scope for it where the call
  > ends, after the key and its defaults are known. Where it is a value,
  > the call writes it. So `vec.new(cap = 16, T = u64)` writes nothing, and
  > `vec.new(state = mine, cap = 16, T = u64, A = arena, inst = place)`
  > writes the state of an arena.
- **4.2, the sizes as words**, in the list of `memory.lus`:
  > `size_word(T)` and `align_word(T)` give `size(T)` and `align(T)` as a
  > `usize`, with the equation to the number: `(n: usize, same:
  > Eq(nat(n), size(T)))`. The backend writes each as a constant of the
  > instance, from its table of layouts. A type whose layout waits on a
  > count that runs has no constant, and `size_word` of it is refused there:
  > the size of `Array(T, nat(count))` is the count times `size_word(T)`.
- **2.10, the laws of `address`**, a row in the table after
  `address_retype`:
  > | `address_offset` | `nat(address(at = at_offset(at, i, count = k)))`
  > is `add(nat(address(at)), mul(i, size(T)))`, with `at: Ref(Array(T,
  > n))` and `within: Le(add(i, k), n)` |

  and after the table:
  > The number of a range is its array's and its offset, the arithmetic of
  > offsets on numbers, as `offset_of_offset` is on addresses. Only the
  > number is said, since the two addresses are of two types. `within`
  > keeps the sum below `2^64`. An allocator that carves cells from one
  > block reads the number of each cell off its place: its alignment, and
  > that two cells at two places are two addresses.

  #494 named 4.2 for it. The laws of `address` are in 2.10 (the table
  with `address_retype`), and 4.2 lists the tokens of the library, so it
  goes in 2.10.
- **The table of modules** (the `memory.lus` row): "`Region`, `heap`,
  `Heap`, `Alloc`; the trait `Allocator(id)` and its one instance `malloc`"
  becomes "`Region`, `heap`, `heap_instance`, `Heap`, `Alloc`; the trait
  `Allocator`, its one instance `malloc`, with `HeapState`, `HeapAlloc` and
  `HeapFits`; `size_word`, `align_word` and `address_offset`".

## rationale.md entries

**4.7. The token of an allocator is the record's.**

- The decision: an `Allocator` carries `Owned(inst, at, part)`, a former the
  one who writes the allocator declares beside the record, and the moves
  `split`, `join` and `leak` over it. It is no longer indexed by a `Region`.
- The reason:
  - `Region` had the library's two constructors, and only an extern made an
    `Alloc`. So no program could make an identity or a token of its own, and
    two records declared `Allocator(heap)` freed each other's cells.
  - A former on the record makes the one who writes the allocator the one
    who makes its token. Two records have two formers, which do not unify,
    so the invariant Rust states in prose for `Allocator::deallocate` ("the
    allocator that gave it") is checked here.
  - It is the driver's shape: `Right` and `Handle` are declared beside
    `Driver` and named by it.
- Rejected: keeping `Allocator(id)` with an exported `Region` (a constant
  is no token); an `Alloc(at, by)` indexed by the allocator's `State` (a
  trusted extern mints it); two extern tokens for malloc and C.

**4.7. The instance is of a type the allocator chooses, and its state is a
value.**

- The decision: `Instance: 0 Type`, with `State(inst)` of class `1` and
  `Owned(inst, …)` indexed by it, and `home` for the default instance.
- The reason:
  - An arena's cells are cells of its block. The state and each token have
    to name that block, and a `Name` made at run time inside each is two
    existentials that nothing ties. An instance of the arena's own type,
    `Id(name, words, block)`, is named by both.
  - An arena's state is words: the top and the count. Zig's allocator is a
    pointer and Rust's a `&A`. A `tracked` state could hold no word.
  - `home` is a function of `Unit`, so the record stays objective whatever
    `Instance` is (3.8). `objective_instance` gives the fact back where a
    lambda captures an instance.
- Rejected:
  - A static cell as the identity, and "one arena at a time": nothing
    global, and a program may hold many arenas.
  - An axiom keying the arena's ghost state by the address of a cell: there
    is no decidable equality of `Ref`, so no `Agreed` of a `Ref` and no map
    keyed by one.
  - The block as an `Option` in the instance, so that `home` has one: `home`
    names a static of `Array(u64, 0)`.

**4.7. What an allocator asks of a type is its own.**

- The decision: `Fits(T)`, a former of the record. malloc's is `Unit`.
- The reason: an arena carves a cell from words, and so asks a whole layout
  (3.5, to make an empty cell from bytes), a size, and an alignment that
  divides a word. malloc asks nothing. A premise of the record would make
  every allocator ask what one asks.
- Rejected: an allocator of bytes, `rawAlloc(len, align)` as Zig has, with
  typed cells over it. It moves `whole` to every generic caller, `Vec`'s
  `new` and `grow` among them, also for malloc.

**4.2. The sizes as words.**

- The decision: `size_word` and `align_word`, written by the backend as
  constants of the instance.
- The reason: an allocator in the language moves its top by the size of a
  cell, and `size(T)` is a `Nat` of the checker. Zig's `@sizeOf` and Rust's
  `size_of` are the same constant. It trusts nothing beyond the table of
  layouts, which is trusted already.

**2.10. The number of a range is its array's and its offset.**

- The decision: `address_offset`, at any offset, with the bound. It
  replaces `address_offset_zero`, which was its case at 0.
- The reason: it is the arithmetic of offsets on numbers, which is what the
  laws of `memory.lus` say they are, and the model proves it from
  `addr_shift`. An arena needs it twice: a cell at the front of aligned
  words is aligned, and two parts of one right are of one slot, since two
  slots at two places have two numbers. It erases to nothing.
- Rejected:
  - A compare at run time on every `alloc`, the new number above the last,
    with fragments keyed by the number: a branch that never fails, for a
    fact the model already holds.
  - No `join`: the record asks for one, so there would be no arena.
  - Cells of exactly `size(T)` bytes, which need no law of numbers only
    where every cell has alignment 1.

**2.3, 4.7. A binder whose type is a former of a key is found or written by
what the key makes it.**

- The decision: a call that leaves out `state: A.State(inst)` asks the
  tokens in scope for it, after the key is fixed. Where the state is a
  value, the call writes it.
- The reason: malloc's state is a `Heap`, a token, and programs of malloc
  wrote no state before the state became a value. Asking for it at the end
  of the call, after the key, keeps that, and costs nothing where the state
  is a value, since there it is written.
- Rejected: writing `state` at every call of malloc; and two records, one
  for a token state and one for a value.

## Tests run, each one filter

Of this round of the arena (Part B):

- `lus check` of `compiler/tests/build/an_arena/main.lus`: both checkers,
  about 11 s.
- `cargo test --profile checked -p lus_cli --test build an_arena`, with
  `LUS_BLESS=1` once and then without: 2 passed.
- `--test model`, with `LUS_BLESS=1`: 3 passed. `statements.txt` has the
  new statement of `address_offset`.
- `--test library memory`, with `LUS_BLESS=1`: 1 passed. The `memory`
  dump has `address_offset`.
- `make` of the model, in the `luminus-model` switch: every file built,
  no error.

Of the earlier parts, as reported then:

- `lus check --root std=std std` and of `examples`: exit 0.
- `--test build`: `an_allocator_with_a_token_of_its_own`,
  `a_fact_on_the_former_of_a_record`, `lend`, `heap`,
  `the_size_and_the_alignment_of_a_type_as_words`: 2 passed each.
- `--test check_fail`: `a_cell_freed_by_another_allocator`,
  `an_allocator_without_a_split_of_its_token`: passed.
- `--test kernel -- the_kernel_refuses_nothing_the_checker_accepts` and
  `--test kernel_library`: passed.
- `cargo test -p lus_testkit --test sections`: 7 passed. No compiler routine
  changed in this round.

Not run: `check.sh`, clippy, `cargo doc`, the full suite.

## Open, outside this work

- The library dumps of 25 files differ from their snapshots, from the
  driver work, in `Blocking` only. They were not recorded again here.
- Findings 11 to 14 and disagreements 7 to 10 above.
