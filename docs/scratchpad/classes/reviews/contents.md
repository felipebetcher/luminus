# Review of the content discipline phase, both checkers

Commits MC3 `d22fc5f`, MC4 `0443fd4`, MK1b/MK1b2 `150cff3`, MK3
`b3de3d1`, MK4 `8535584`. The probes are in the orchestrator's
scratchpad, `/tmp/claude-0/-home-user-luminus/8b19b44f-cf1d-5e3f-a13b-b7f941d77da9/scratchpad/rv_contents/`
(`zz_probe.rs` elaborates each `.lus` and prints `elab=`, `passes=` (the
core) and `kernel=` (the kernel alone); `run.sh gen*.py`, `fz.sh seed
n`). Each finding ends with the orchestrator's decision.

1. **Soundness, both: a loop whose body moves a cell inside a nested
   block or `match`** (q04, q02): the move is lost at `self`, so turn 2
   reads the entry content. **Decided**: the elaborator carries a change
   made anywhere in the body, nested blocks and branches included, as a
   hidden state (ME1b); both checkers refuse, at a loop's `self`, an
   outer cell's twin that differs from the one the loop was entered with
   unless it is a carried state (MC5, MK5).
2. **Soundness, both: a callee moves the content out of a `Ptr`
   parameter's cell and returns the pointer** (m01: two `Held` from
   one). **Decided** (`lang.md` 2.10, "full on entry", read both ways):
   at every exit of a function, the cell behind each `Ptr` of a
   parameter still held and of the result is full, unless the result
   states its content; both checkers (MC5, MK5), the elaborator's side
   with ME1b.
3. **Soundness, kernel: a field write over a full `1` field** (g02,
   g04, g06, g07): the `Proj` branch of `write` skips the "linear and
   not empty" check. **Decided**: checked as a whole write (MK5).
4. **Soundness, kernel: a nested block's twin not handed out by the
   outer block** (r01, r05). **Decided**: fixed (MK5).
5. **Soundness, both: a `Mut T` parameter may end empty** (o01, o03).
   **Decided** (`lang.md` 4.6): at the end of the lend the cell holds a
   `T` (or the `U` of `Mut e -> U`), full; both checkers, with the out
   twins of ME1a3 (MC5, MK5).
6. **Kernel false refusal, LUS7001: a read after a `match` whose
   branches each leave the cell full** (d01, d03, d04, d05): the core
   has MC4's per-exit decision, the kernel not. **Decided**: the same
   per-exit decision in the kernel (MK5).
7. **LUS9003 on a block nested in a block that moves a cell** (z022,
   z045, z088, z020), from the core. **Decided**: fixed (MC5).
8. **False refusal, both: a loop that reads a cell and writes it back
   in one turn** (k01, c07, z075, k06): the carried twin state has no
   fact. **Decided**: a twin that is full at the loop's entry and full
   at every `self` is carried as the value, a hidden `0` state `v` with
   the twin `.Init(v)`, so it is full by its shape; one empty at both is
   not carried; any other keeps a twin state with no fact. The
   elaborator (ME1b) and both checkers accept it (MC5, MK5 after it).
9. **False refusal, both: array cells at a variable index** (e10: two
   `update`s at one index; e07: a read at an index apart after a move;
   f10: a swap with apartness in scope). **Decided**: `update` peeling
   and fullness use the index decided equal or apart (by a proof in
   scope or 3.1), in both (MC5, MK5).
10. **Kernel: wrong `Why` for a stack pointer with a running count**
    (g01: `Limit`, not `Frame`). **Decided**: fixed (MK5).
11. **`lang.md` 2.10's `alloc` example does not check** (i03, i05): the
    record forget. **Decided**: ME1b.
12. **Tests**: each finding gets its pair in both checkers.

Found right: read after a move, a write over a full `1` cell in every
shape, a read of an `.Uninit` parameter or array; a direct loop move; a
move or write in one branch then a use; stack pointers leaving in every
shape; constant-index arrays; no panics, no hash maps, no plan words.
