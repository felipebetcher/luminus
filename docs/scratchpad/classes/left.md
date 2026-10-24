# What Luminus still lacks

Tree: `classes-atkt1t` at 6684baea. I used a release build of `lus` from
this tree for about 45 small repro programs, and read the code and notes.
I ran no test suite. "repro" means I ran it today. "read" means I only read
it. Notes paths are relative to `docs/scratchpad/classes/`.

## Missing, by area

### lang.md rules not implemented

The LUS9001 sites below are forms of `lang.md` that the compiler refuses as
"not built". The `lang.md` row says LUS9001 "goes away when the compiler is
complete". `docs/compiler.md:748-794` lists them.

- A call that is no term, a read through an address, or the address of an element, inside an expression that no statement stands in front of, is LUS9001. compiler.md:750; `lus_elab/src/call.rs:364`, `memory.rs:1278`, `:1579`, `:3368`. lus_elab. **medium**
- A loop inside an expression that gives back a token, or that changes a local the block reads after, is LUS9001. compiler.md:753; `lus_elab/src/loops.rs:718`. lus_elab. **medium**
- Changes to an outer local are LUS9001 in four cases: made in a branch and read after the block; made inside an expression and read by a later part; a non-name, non-literal value written in a block; a change that leaves a block with a type naming a block local. compiler.md:755-759; `block.rs:521`, `:1390`, `ctx.rs:1740`. lus_elab. **medium**
- The address of a local bound where no cell is made for it is LUS9001. `lus_elab/src/memory.rs:3325`. lus_elab. **medium**
- A write to a place that is not a local, a path, an address or an index is LUS9001. `lus_elab/src/block.rs:1921`. lus_elab. **small**
- A mark on a pattern binding is LUS9001. `lus_elab/src/block.rs:1821`. lus_elab and lus_syntax. **small**
- A `type` that mentions a name bound outside it is LUS9001. `lus_elab/src/inductive.rs:1072`. lus_elab. **medium** (my repro `Color = type { Red(x: T) }` in a body passed, see Unsure)
- An address that is a `match` on a call or on a name with a value: lang.md 4.6 answers it under each constructor, but the compiler does so only for a local that nothing defined. `memory.rs:4003`; rationale.md:1142 says "not built"; language-left.md:212. lus_elab (`cases.rs`, `tokens.rs`). **medium**
- Four lowering sites are LUS9001: an array value whose length is not closed; an array of empty cells outside a cell; a C struct holding a value kept in memory; a declared value with a size whose type is not a `Ref` (probably unreachable since LUS2031). compiler.md:784-789. `lus_backend/src/lower/leaves.rs`, `lower/externs.rs`, `lower/body/memory.rs`, `lus_cli/src/lowering.rs`. **small to medium each**
- LUS4026, an order its instruction does not admit (lang.md 4.10 and 9620), is checked only in the elaborator (`lus_elab/src/call.rs:286`). `lus_core` and `lus_kernel` do not check it. So the kernel would accept a load at `.Release` built by a wrong elaborator, and the backend would print it as LLVM `load atomic release`. Read. lus_core, lus_kernel. **medium**
- Open parts at a field and at the whole block in one call, `both(p, q, one: Device(BLOCK.status.ref, p), all: Device(BLOCK, q))`, are LUS4018 for both `Access` and `Device`. A local `Access` split by such a call is LUS4019 at its `}`. open-backend.md:48-54 says "a change to the search". lus_elab (`tokens.rs`, `moves.rs`). **medium**
- `.ref` of a key works one level deep, but `pair.rest[1].ref` is LUS9002 after 64 moves. open-data.md:29 (L547d, L644a); repro. `lus_elab/src/memory.rs` (`bind`, `in_constant`, `frozen_fact`, `bind_address`). **medium**
- The `Frozen` of a constant names only the outer array. `r = m[1]; r[1]` on a nested top-level constant is LUS9003. A runtime index into a local `Array(Array(u64, 2), 2)` is LUS4005. open-data.md:22 (L651b); repro. lus_core `At::constant` and `At::closed_value`, lus_kernel `Form::ConstantFrozen`, lus_elab. **medium**
- L644e, a top-level constant kept folded in a type (2.10). It is built on lane `classes-atkt1t-3vnbt3` (8dc0e901 core, cc1ecd36 and df98a4a9 kernel, 464f67dc tests) and not merged into the trunk. open-data.md:19; open-walk.md on `classes-atkt1t-6ga50z`. lus_core, lus_kernel. **medium** (a merge plus the core side)

### Decisions not written

- L471b: a definition whose only action is a call through a parameter or a key field, whose type takes or gives a value used once, is not marked an action. Rule 6 of 1.3 needs a clause on the callee's type. Nothing is decided or written yet. open-data.md:10-18; findings-pass.md:57-66 calls it "moved to the next round". lang.md 1.3, the lus_core action walk, lus_kernel, lus_elab, lus_backend. **large**, needs the owner.
- D73, the kinds of field of a `Law`: decided 2026-10-24, see D73 in README.md. `ghost.lus` gives three joins of one value (exclusive, sum, idempotent), a canonical binary trie `Map(K, F)`, and from them the map, set, multiset and the persistent kinds; a constant is a parameter of the `Law`. To write: lang.md 4.9 and its table in section 6, rationale 4.9 (the entry at rationale.md:1282 is edited in place), `std/ghost.lus` with every law proved. **medium**

### Open defects

- `x = const { memory.index(at = table.ref, i = 1) };` at the top level is LUS9003, "an id that this store does not hold". findings-pass.md:71; repro. lus_core strict evaluator or lus_elab constant path. **small**
- A block that writes an outer local with a value that owes a hole passes the checker and is refused by the kernel (LUS7001): `x: u64 = 0; { mut x = a + b; }; x` with `ok: Lt(add(nat(a), nat(b)), pow2(64))`. language-left.md:364-366; repro. lus_elab (block writes) or lus_kernel. **small to medium**
- LUS2028 names a non-maximal subterm: for `b: u64 = { x: u64 = 3; x + 1 }` it names `x + 1`, not the closed block. findings-pass.md:29 (L318d); repro. `lus_core/src/check/closed.rs`. **small**
- L566: a field that a pattern binds is classed by its declared class alone (`ctx.rs`, `holding`), so a `*` field of a value held `tracked` gets the wrong class. findings.md:566; findings-pass.md:35. Read. lus_elab `ctx.rs`. **small**
- L640: no direct test for the stale unknown behind the LUS9003 of `clone` in `arc.lus`. findings.md:640; findings-pass.md:38. lus_elab tests. **small**
- L657c: no test of two nested sequential invariants. findings.md:661; findings-pass.md:40. lus_elab and lus_kernel tests. **small**
- R1853a: a tuple index compared with a tuple index is not split, and a let-bound tuple is still defined as `(x, y)` in the kernel. README.md:1855; findings-pass.md:43. Read. lus_decide, lus_kernel. **small**
- L148b: a count spelled another way than the cut leaves it (`sub(sub(n, k), 1)`) is an error that says nothing of why. findings.md:148-154; findings-pass.md:44. lus_elab messages, or one normal form for cut counts. **small to medium**
- L1123d: a read whose two sides give two values, or a side that fails, gets the wrong code. My repro: a read of a cell not known to be full after a write at another index is LUS4008 "two addresses neither the same nor apart". findings.md:1137; findings-pass.md:47. lus_elab (`tokens.rs`, lus_decide `contents`). **small**
- The LUS4005 of a split read is misleading. With `inside: Lt(nat(j), n)` and `full: Full(content_at(cells, nat(j)))`, the read `at[j]` says "not known to be full where `cells` is `.Nil`", a side that `Lt(nat(j), n)` excludes. Repro; open-loops.md:57-60 judges the refusal right by lang.md. lus_elab messages. **small**
- L1143a: the checker does not mend a cut of a range whose base is itself an `at_offset`, so `apart_ranges` mends by hand. findings.md:1148; findings-pass.md:48. `lus_elab/src/moves.rs`. **medium**
- Kernel items closed only on lanes and not merged. L832a (c8fd5d3), L760d and L807c (9da4012), L785d (8aafe61), L832c (8f0d09f, which also removes the unused kernel `size::in_table`), L837e (2d7150d). The trunk has no `open-kernel.md`; it is on `classes-atkt1t-cf59qc`, `-3vnbt3`, `-6ga50z`, `classes-k16wfw` and `classes-t39y0f`. lus_kernel. **small** (merge)
- A `.Vec(..)` written outside `std.vec` says "a tuple type has no constructors" where the constructor is not `pub`. It is fixed as LUS1005 by 899e3890 on `classes-atkt1t-g2hjyr`, not on the trunk. open-messages.md:38-41. lus_elab. **small** (merge)

### std/ and examples/

- Dekker under a `.Sequential` invariant, a step-17 test, has no program. README.md:1774. examples or `compiler/tests/build`. **small to medium**
- Three examples abort where `spawn` gives the state back: `examples/mutex_counter.lus:91`, `arc_shared.lus:50`, `halves.lus:43` and `:98`. language-left.md:653. examples. **small**
- The kinds of field of D73 in `ghost.lus`, as decided above, and one example that uses a map and a persistent kind. std, examples. **medium**

### Markers

- `compiler/crates/lus_cli/tests/check_fail.rs:42-45`: `LATER` holds `a_runtime_match_on_a_record_with_a_runtime_field`, "waits for … lang.md 1.3". The checker accepts the case (exit 0). By rule 5 of 1.3 (lang.md:412-421), one constructor whose fields are held at `0` is allowed, so the fixture may be stale rather than the checker wrong. **small** (flip the fixture or change the rule)
- `lus_elab/src/matching.rs:2360`: "The memory terms of `lang.md` 2.10 are not built here yet". `Term::Array`, `List` and `Repeat` give `Malformed` in the rewrite of a branch term. **small to medium**
- Stale comments, **small**: `lus_core/tests/zonk.rs:418` "Conversion is not built yet"; `lus_elab/tests/elab.rs:976` header "forms not yet implemented"; `lus_cli/tests/elab_fail.rs:117` comment on cases "refused as not built yet" while `WAITS_FOR_A_FORM` is empty.
- `docs/rationale.md:894`: "Rejected for now" (hints in 3.2). **small** (a decision: rejected, or open)
- `docs/rationale.md:1282`: "no form under `Eq` yet" (map and multiset). Goes with D73, which gives them one. **small**
- `model/theories/gpfsl/**`: 25 TODO and FIXME comments in 14 files, inherited from upstream gpfsl (for example `base_lifting.v:1123`, `:1820`). model. **small** (keep as upstream, or strip)
- LUS9001 itself, lang.md:9639 and compiler.md:719 ("does not build yet"), stays until the LUS9001 items above are gone. No `TODO`, `FIXME`, `todo!()`, `unimplemented!()` or `#[ignore]` is in `compiler/`, `std/`, `examples/` or `docs/` outside the scratchpad. Every other `LATER` and `WAITS` list is empty. No `Admitted` or `Axiom` is in `model/`. `invariants/paradox.v` has `Hypothesis` entries, but they are inside a Section for the counterexample proof, not axioms.

### Model

- The `.Sequential` of the model is stronger than RC11's `seq_cst` in one case, so on arm64 the backend puts a full barrier after every `.Sequential` store. The barrier can go once the model states RC11's order and the weaker statement is proved. README.md:266-271; model/README.md:780-797, 3004. model, then lus_backend `llvm/atomic.rs`. **large** (a runtime cost, not compile speed)
- The model reads an invariant's content as a code, and "a record, an erased value and a token inside a content are not there yet". lang.md 4.8 allows any `tracked Type` of the lowest level as a content. model/README.md:2119-2121. model `tokens.v`, `props.v`. **large**

## Unsure

- `lus_kernel/tests/agree.rs:34`, `KNOWN`: decided 2026-10-24, see D86 in README.md. The core's `type_of` infers by design; the eight cases become refusals of the kernel, each with its source fixture where one exists, and `KNOWN` goes. lus_kernel tests, `tests/check/fail`, `tests/elab/fail`. **small**
- arith-3.1.md:186-191: `lus_core`'s rational step also reads a derived integer fact with no unknown, which the text refuses. It was to be fixed "when parts are wired to the core". I did not find whether it was.
- `lus_core/src/valid.rs:696` keeps a layout walk of its own beside `layout.rs`. S2 step 1 (language-left.md:475-479, reflection.md step 1) said the core's extra layouts go. It may be needed to build `Valid` proofs.
- L456i, 64 moves in a statement (findings-pass.md:30): the Device and Access case that met the limit is closed (open-backend.md:37-42), and the limit is in compiler.md's table. I cannot tell whether any valid program still meets it besides L547d.
- My repro of "a `type` that mentions an outer name" passed (`f = function (T: Type) -> Type { Color = type { Red(x: T) }; Color }`), while compiler.md lists it as LUS9001. Either the list is stale or my repro misses the case.
- The step-17 refusals "`drop` with no fence" and "a `Stake` moved by a `.Relaxed` write" (README.md:1773-1774): I found no test with those names. The type rules (`Pending`, `Objective`) may cover them under other names.
- Peterson's lock "is a program of the library that is not written" (model/README.md:2993, 3018). No plan in the notes asks for it.
- rationale.md:1278 says a program function whose body is `add` is an atom of 3.1. lang.md 3.1 (4734-4745) and the checker (my `double` repro passes) read such a call through its definition. Either the entry is stale, or it means a lambda field.
- `model/theories/gpfsl/lang/lang.v:30-33` says "a number counts cells: a cell of this machine is one word". model/README.md:800-803 says "a number counts bytes … a cell of the machine is a byte". One of the two is stale. model/README.md:1137 says step 5 of bytes is "done in part", and step 7 "closes that"; I cannot tell whether anything of step 5 is left.
- Outside the five points, left by the notes, not language: the field `nat_of_u64` of `Builtins` (66 uses; language-left.md:452); the type of a `Fix` self-name built by hand in the kernel's `typing.rs` and `class.rs`; `Fact::name` and `memory::gives_back` as strings (language-left.md:509-526); whether `matching.rs` `as_on_as` is reachable; M4 (one path of an address) and M7 (`Builtins` as a lookup); the round close itself (compiler.md sections 3, 4, 6 and 7 against the code, this folder deleted).
- The notes also leave items "Under discussion", undecided and so not counted: variable of a thread (D58), lazy iterators, `rc.lus` and `pool.lus`, a runtime library, types from data, a typed `print`, freezing the heap, instance by value as expansion, unfolding in the closure of 3.2, `pop` for `Vec` and a lint, leaving out the branch of D82. README.md:1871-1903.

## Moved (speed)

- The check of `std` and `examples` in under a second in release (README.md:24-27): today 11-12 s, almost all in "types and holes" (language-left.md:594).
- Statement and hole time grows with the scope (L248a, L254a, L739b). open-elab.md on `classes-atkt1t-g2hjyr`; findings-pass.md:27-28.
- `Ctx::site_here` and `hypotheses::in_scope` re-gather the scope at every hole (9.5%): a per-local cache in `Reads`. open-messages.md on `classes-51pr6c`.
- `moves::step_of` scans every local for address equations (4.9%): an index by forced side. open-messages.md on `classes-51pr6c`.
- Unknowns applied to the spine of the whole scope (`apply_spine`, 25%). open-messages.md on `classes-51pr6c`.
- Hole state kept along a body (undo trail, `Reads` prefix), with two patches. It "bought nothing" so far; option (a) is left to try. open-layout.md on `classes-atkt1t-tfmz4j`.
- One environment frame per call in the kernel (estimated 2-3%). open-walk.md on `classes-atkt1t-6ga50z`.
- Native integer operations in the kernel's strict evaluator, and a cache of "is a type" or of inferred types. Same file. Also R1857b, `const count_down(n = 100000)`, half of it in the kernel. findings-pass.md:67-70.
- The core's `may_not_end` walk: a seen set was slower and was reverted (98c06cd). open-walk.md on `-6ga50z`.
- Delayed parts of the core's strict evaluator keep only the variables they mention. Same file.
- No memo of compared pairs in the kernel's `conv.rs`, and the profile patch on `lane/core`. language-left.md:594-598.
- Perf commits on lanes, not on the trunk: kernel batch 6e65b6cd to c376f3e4 and 6960d4a3 (`-6ga50z`, `-3vnbt3`, `k16wfw`, `-cf59qc`, `t39y0f`); a6485ce8 core (`-3vnbt3`); 12b3de6c and eb895aba elab (`51pr6c`, `-g2hjyr`).
- Test-suite time, "group D": one test per corpus case, libtest-mimic, a nextest slow-timeout of 60 s. Before: 5905 tests in 2992 s. open-walk.md on `-6ga50z`.

## Already done

About 520 items. That is 334 claims closed in findings-pass.md, 33 judged no defect by lang.md, about 75 more closures in the `open-*.md` files of the trunk and the lanes (counted once where two files cite one L-line), the 85 D-entries now in lang.md and rationale.md, and about 25 items of language-left.md that I ran again and found fixed. All five draft patches have landed in some form:

- `address-match` as `lus_elab/src/cases.rs`, now 938 lines.
- `two-readings` as the "value in hand" rule (lang.md 2.10) and the reflected `Filled`.
- `two-readings-cell` as `filled_at` (lang.md 3.1), `lus_kernel/tests/in_hand.rs` and `elab_in_hand.rs`, but with no build case named `array_value`.
- `model-bytes` as `LitPiece` and `LitPart` with byte cells.
- `model-alloc` superseded: `AllocFailS` and `alloc_fits` with an aligned allocation and freed numbers given again, while `place` stays `Z.pos b`.
