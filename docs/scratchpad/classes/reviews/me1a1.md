# Review of ME1a1 (`23847b1`) and ME1a1b item 1 (`e37ad5b`): places and twins in the elaborator

The probes are in the orchestrator's scratchpad,
`/tmp/claude-0/-home-user-luminus/8b19b44f-cf1d-5e3f-a13b-b7f941d77da9/scratchpad/c1`
to `c6`, each with a cut-down `std/` (`prelude`, `machine`, and a
`memory.lus` with only `Region`, `heap`, `static`, `Ptr`), run with
`run.sh cN` there. Each finding ends with the orchestrator's decision.

1. **Soundness: a twin rebind made inside a nested scope is lost to the
   outside.** `check_block` (`block.rs:46-58`) passes outward only the
   rebinds still queued at the end of the inner block; `statements`
   (`block.rs:87-95`) binds the earlier ones around the rest of the inner
   block, and `truncate_locals` drops them. With `Held = 1 type { pub
   Held(item: u64) }` and `is: Eq(q.deref, .Init(n))`: `a = { y =
   q.deref; y }; wrong: Eq(q.deref, .Init(n)) = .Refl;` is accepted,
   kernel included (in sequence it is refused, rightly); the same with a
   write in a block used as a value (`a: u64 = { mut q.deref = 5; 0 };`),
   a `1` read in one branch of a `match`, and a `match q.deref { .Held(item
   = i) { wrong .. } }` whose branch sees the twin from before the
   scrutinee moved the content out.
   **Decided**: the twin after a block is the one the block left, every
   rebind inside it included; the twin inside the branches of a `match`
   is the one after its scrutinee ran; a `1` read or a write inside a
   `match` branch that the block reads after the `match` is LUS9001 "a
   change in a branch that reaches the block is not built yet", like a
   write, until the twin after a `match` is the `match` over what each
   branch left (`c5.md` 3.1, ME1b).

2. **Soundness: a field write into an `.Uninit` record cell makes the
   whole cell full.** `places.rs` `rebind_written` (field arm) builds
   `.Init(Node(3, Proj(Read(..), 1)))` from an `.Uninit` content:
   `mut p.item = 3; n = p.next;` with `empty: Eq(p.deref, .Uninit)` is
   accepted, checker and kernel. **Decided** (`lang.md` 2.10, `c3.md`
   1.4): a write to a field of a record cell needs the cell's twin full,
   decided by 3.2 (`lus_decide`'s `full`); otherwise LUS4005 "a write to
   a field of a record cell that is `.Uninit`: write the record whole".

3. **Wrong behaviour: the kernel refuses every array read and write the
   elaborator accepts** (LUS7001): `places.rs:91` writes the index as the
   `u64` value, and the kernel (`lus_kernel/src/cells.rs:157-163`) checks
   it against `Nat`; the core accepts either. `x = buf[2]` and `mut
   buf[1] = 5` with `buf: Array(u64, 4)` are LUS7001. **Decided**: a
   place carries the runtime index as written, a `u64` (the backend
   computes the address from it); the checkers compare indices, and ask
   for bounds and apartness, through `nat(i)`; the kernel takes an index
   of type `u64` in a place that runs, and a `Nat` in an erased one.

4. **Wrong behaviour: LUS9003 on valid programs that read a cell in a
   call argument or state an equation about a read.** `unify/rename.rs:133`
   returns `Malformed` for `Value::Rigid(Head::Memory(_))`: `take(x =
   q.deref)`, `Eq(pp.item, 3)` after a write, and `std/chain.lus:28` all
   hit it. **Decided**: renaming, unification and occurs checks treat a
   stuck memory head as a rigid term whose places' variables are renamed
   like any other variable.

5. **Missing tests**: no test of these runs the kernel; none reads or
   writes an array cell through the kernel; none covers 1, 2 or a cell
   read as a call argument; `a_read_of_a_pointee_is_a_read_of_its_cell`
   accepts either `.deref` or `.val`. **Decided**: each finding gets a
   `holes/ok` or `check/fail` fixture (the harnesses run the kernel), and
   the dump test pins `.deref`.

Found right: places through pointers at any depth, and the LUS2011
messages; parameter twins with a stated content at any depth, none for
`Ptr(T, static)`; a `1` read in sequence rebinds to `.Uninit`, and a
false fact after it is refused; writes in branches give LUS9001; the
`Content` coercions wrap nothing twice and `.Uninit` outside a content is
LUS2024; no plan words.
