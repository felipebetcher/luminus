# Review of MC1a (`0bdef7f`): the core's memory terms

1. **Soundness: a twin of the old pointee survives a write of the
   pointer.** `lus_core/src/value.rs` `Env::twin`, `PlaceValue::same_cell`;
   `eval.rs` `full_content` and the `Term::Val` arm. The twin map is keyed
   by the path: a newer twin of a prefix place does not hide an older
   twin of a longer place. Scope `[pp, q0, q1]`, twins `pp.val := .Init(q0)`,
   `pp.val.val := .Init(7)`, `pp.val := .Init(q1)`, then
   `Read(Val(Val(Cell pp)))` gives `U64(7)`; it must be stuck. The same
   for `Val(Index(Val(p), i))` after `p[i] = q` and a `Ptr` field of a
   pointee after `p.f = q`. Fix: `Env::twin` stops with `None` when it
   meets a twin of a strict prefix of the place (through `Val`, `Proj`,
   `Index`) before a twin of the place itself.
2. **Soundness (lend identity): places convert and quote by the value
   the cell holds.** `conv.rs` `places` compares `PlaceValue::Cell(_, v)`
   by `values`; `quote.rs` `quote_place_parts`; the comment on
   `place_value` in `eval.rs`. With `y = x;` (a `Let`), `Ref(u64, Cell x)`
   and `Ref(u64, Cell y)` convert, `Lend(Mut, x)` and `Lend(Mut, y)` too;
   `ref x` with `x = 5` quotes to `Err(Malformed)`; `mut y` with `y = x`
   quotes back as `mut x`. Places compare by the cell (its level), never
   by its value. `places_convert_by_their_structure` builds places on
   bare variables only.
3. **The class of a type holding `[T; n]` ignores `n` at the instance**
   (`class.rs`, the `Value::Array` arm under the cached formula):
   `Buf = type (T: 1 Type, n: Nat) { Buf(items: [T; n]) }` gives
   `Buf(Heap, 0)` class `One`, `[Heap; 0]` `Many`.
4. **A twin field bound by a `match` branch is not a twin** (`eval.rs`
   `take_branch`, `env.extend(fields)`; the branch walks of `conv.rs` and
   `quote.rs`): `match .Box(64, .Init(3)) { .Box(p, p_in) { p.val } }` is
   stuck, where a lambda over the same telescope gives `.Init(3)`.
5. **The printer** (`print.rs` `shown`, `slots`, `path`,
   `is_place_type`): a twin argument at a call is printed (`f(q, 5)`); a
   lend's twin prints as `r.val` where the source writes the lend bare
   (`Eq(src, items)`); a `Place` binder the program wrote is hidden
   (`function (who: Place, x: u64) -> u64` prints as
   `function (x: u64) -> u64`). Hide only what the elaborator made.
6. **An erased read at a large index is `TooDeep`** (`eval.rs`
   `nth_item`: each step counts against `MAX_DEPTH`): a read near index
   10,000 of `cells(replicate(..))` is an error instead of a value or
   stuck. Found by reading.
7. **Tests missing**: places on let-bound cells; a newer twin of a prefix
   place; a twin field in a branch; an index given as a variable in
   `same_index`; the printer on a twin argument and on a lend twin.

Notes for the next work: the core checker's `Locals::push` and
`push_defined` (`check/typing.rs`) push no `twin_of`; `strict.rs` ignores
twins; `TermStore::flat_parts` drops the variables of places (the
kernel's `ending.rs` uses it: it will miss a place variable once MK1a
types these terms); `lus_elab/src/roles.rs` `occurs` (N6) does not look
under `Array`, `Ref`, `Mut`.

Found right: `Term` 16 bytes; twins read under the scope before their
binder everywhere; the innermost twin wins; `Val` stuck without a twin;
`Read` reduces only on `.Init` and at a closed index; `List`, `Repeat`,
`Const` evaluate right; lend kinds, fields, indices and `Ptr`'s fourth
argument as a variable convert right; `class_of` of each new former;
every not-built arm refuses.
