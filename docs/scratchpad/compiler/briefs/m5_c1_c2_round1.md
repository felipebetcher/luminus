# WP M5.C1 and M5.C2, round 1: what their reviews found

You are the implementer of one work package of the Luminus compiler. You work in a git worktree. FIRST: run
`git reset --hard refs/heads/compiler` in your worktree (worktrees are cut
from `main`, which has no `compiler/`; a bare `compiler` is ambiguous there,
since the branch and the directory share the name). Then
`cd compiler && cargo build`.

## The rules

1. Read `CLAUDE.md`, the milestone file, and the sections of `lang.md` that your
   WP names. Read the code that exists in `compiler/` before you add to it.
2. You own the paths your WP lists. Do not edit any other file. Never edit
   `lang.md`, `compiler.md`, `docs/`, `std/` or `examples/`.
3. When the milestone file and `lang.md` disagree, or something you need is not
   decided, stop and report the question. Do not guess and do not pick.
   A wrong guess costs more than a pause.
4. No new dependency. The milestone file lists every crate that may be used.
5. No `unsafe`. No `unwrap`, `expect`, indexing that can panic, or `panic!` on
   a path that user input can reach. A malformed source file gives
   diagnostics, never a crash.
6. No hash map iteration may reach any output. Use a `Vec`, a `BTreeMap`, or
   sort before you print.
7. Every public item has a doc comment of one or two plain sentences. Code
   comments say why, not what. English, short sentences. Neither code, nor
   comments, nor tests, nor fixtures ever mention this plan: no file under
   `docs/scratchpad/`, no `compiler.md`, no milestone, package, wave, round,
   review, orchestrator or agent. Say why in terms of the language and the
   code, and cite `lang.md` by section when a rule of the language is the
   reason. Your brief cites the plan so that you can read it; the code you
   write does not.
8. Tests come with the code, in the same WP. The WP lists the least that must
   be tested; add what you need to be sure.
9. Before you report, run `compiler/check.sh` and paste its last lines. It must
   pass: format, clippy with warnings as errors, all tests.
10. Do not commit. Report: what you built, what you tested, anything the
    milestone file got wrong or left out, and every place you were unsure.

(Exception to rule 10, for this package only: when everything passes, run
`git add -A` and make ONE commit in your worktree with a Conventional Commits
message that names what changed in the language and the code, e.g.
`fix(compiler): a key folds the variables of a type, a family binder is part
of an instance, a variant is one per shape, and a field's presence in a
branch is asked above every field`. The message follows rule 7. Do not add any attribution line.)

## What to read first

- `CLAUDE.md`; `docs/lang.md` 5 in full as it reads now (the three shapes
  with no layout; a type that holds itself at a larger type; an `extern`
  type the backend does not know; every `Type` or family binder
  monomorphized; the variables of a type not part of an instance;
  polymorphic recursion pointwise or by the depth of the chain), 3.3
  (`Self` at the same type parameters), 1.2, 1.3, section 8 (LUS6002,
  LUS6003, LUS6004, LUS9002); `docs/rationale.md` 3.3 and 5.
- `docs/scratchpad/compiler/m5.md` part C: C3, C4 (with "Settled by the
  review of M5.C2"), C5, C6, C7.
- Code: everything under `lus_backend/src/lower/` and `lower.rs`,
  `lus_backend/tests/{leaves,erase,instance}.rs`; `lus_core/src/check/nosize.rs`
  (as fixed: a `match` on an axiom value has a size; `Self` at the same
  type parameters), `signature.rs` (`Builtins`), `lus_elab/src/top.rs` or
  wherever `Builtins` is filled from `effects.lus` (find `str_type` or
  `world`-like names: `grep -rn "str_type" compiler/crates`).

## What you build

Every item below, in one commit. The two reviews that found them are
summarized here; every decision is in `m5.md` and `lang.md`.

## From the review of M5.C1 (`leaves.rs`)

1. One existence rule, shared with `erase.rs`: a field of a family type
   (`* F: function (* x: u64) -> Type`) is `Erased`, never a `Code` leaf.
   `leaves.rs` calls `erase.rs::field_exists`/`presence` (or the two are
   made one function in `erase.rs` that both use); tuple fields open at the
   right depth in both.
2. Keys fold every free variable of the type into one placeholder
   (`m5.md` C4), in `types.rs::key`, which takes the depth the type stands
   at: a variable of the scope becomes the placeholder, and a variable
   bound inside the type (a tuple's `self`, a `Pi`'s binder) stays. The open
   types of `leaves.rs` (claim 7) are then closed for the key too, the
   open-variant table goes, and `Option(Rec)` with an open field of the
   same former is no longer `HoldsItself`.
3. `types.rs::key` quotes folded: a stuck call of a recursive definition
   (`half(nat(x))`) is kept as written and the key is decided by
   conversion on the values, as now.
4. A `VariantDef` is keyed by `(TypeConId, [(ctor, leaves)])` and a
   `StructDef` by `(TypeConId or tuple, [Lay])`; the `TypeKey` maps to that
   entry; the name is the former's name when no constructor has a leaf
   (`Dec`), otherwise the former plus its rewritten leaves (`Option_i64`),
   then `_N` while taken. `Dec(Eq(u64, 1, 2))` and `Dec(Eq(u64, 3, 4))` are
   one variant.
5. The `Type` field rule as `lang.md` 5 reads now: a `Type` or family field
   is `Erased` and a runtime field is refused (`TypeInAField`) only when its
   type mentions such a field of the same telescope (free variables of the
   field's type against the `Type`/family binders); `tagged(T: Type, * n:
   u64)` is `[I64]`; `anyptr(T: Type, * p: Ptr(T))` and `anyfn(T: Type, * f:
   function (* x: T) -> T)` are refused.
6. `HoldsItself` by growth (`lang.md` 5, "holds itself at a larger type"):
   the former met again on the stack at a `Type` argument that strictly
   contains the earlier one (quoted terms, as LUS6004) is `HoldsItself`;
   `MAX_SAME_FORMER` goes; `Down(k)` with a `Nat` index that ends is laid
   out; `MAX_NESTING` becomes `LowerError::TooDeep` (LUS9002, a new
   variant of `LowerError` with `code() == 9002`), not `Internal`.
7. An `extern` type the backend does not know is `NoLayout::UnknownExtern(GlobalId)`
   (LUS6002), not `Internal`.
8. The stuck-before-size workaround goes (the size judgment is fixed on
   `compiler`: a `match` waiting on an axiom value has a size; `Self` is the
   former at the same parameters). Keep the stuck check itself.
9. `field_index` of a record of one leaf: the doc comment says the caller
   uses the base itself. The module header and the old wording ("a `Type`
   that a field binds") say what `lang.md` 5 says now.
10. Tests for each: `Box(Box(u64))` is `[I64]`; a family field; the open
    types above keyed and named; `half_u64`'s result keyed; the two `Dec`s
    one variant; `tagged`, `anyptr`, `anyfn`; `Nest(T)` refused, `Down(70)`
    laid out; an unknown extern type.

## From the review of M5.C2 (`erase.rs`, `instance.rs`)

11. `Scope::enter_branch` asks each field's presence at the depth above
    every field of the branch, after all are pushed, never at the field's
    own level. Test: `T = type T(n: Nat) { a(p: Nat): T(p); b: T(zero); };
    W = type W(x: T(zero)) { w(* t: T(zero)): W(t); }; get = function (* v:
    W(b)) -> T(zero) { match v { w(t) => t, }; };` gives `t` the presence
    `Leaves` (T has a tag).
12. A capture of function type carries its own `ClosureKey` in the `Lambda`
    key (`ClosureKey::Lambda { term: TermId, origin, captures:
    Vec<CaptureKey> }` with `CaptureKey { Type(TypeKey), Closure(ClosureKey)
    }`, or an equivalent you document); the key carries the body's `TermId`.
    `lower.rs` changes for this. `LowerError::LambdaOverAFunctionValue`
    (LUS6003, `code() == 6003`) exists with the call and the captured
    value's origin; who raises it is M5.C5, but the variant and the check
    in `enter` (a `Lambda` key whose captures hold a `Closure` key, asked
    from inside a cycle) are yours, with a unit test on hand-written terms.
13. `captures` goes from `erase.rs`; the body walk (M5.C5) finds them.
    `erase.rs` keeps the presence rule, `match_kind`,
    `runtime_position_check`, and gains `call_presences(cx, levels, callee)
    -> Result<Vec<Presence>>` for an instance of a global and for the `Pi`
    of a function value.
14. Family binders (`function (..) -> Type`) are `InstanceArg::Type(key)`
    like `Type` binders; a type argument or a capture type that names a
    variable of the caller's scope is keyed with every free variable
    folded into one placeholder (`types.rs::key` takes the depth and does
    the folding; one binder over the whole type, or an equivalent you
    document; `Vec(u64, items)` and `Vec(u64, other)` are one key). Then
    `cast`'s instance at `Family := function (cells) { ArrayPerm(..) }` has
    a key, and `dep(* p: Ptr(Vec(u64, items)))` is no `Internal`.
15. LUS6004 as `lang.md` 5 reads now: pointwise (every position
    contains-or-equal, one strictly, on quoted terms) with the two
    instances; and a chain of more than 256 instances of one cycle, with
    the call and the instance the chain started at. `f(A, B) -> f(B, A)`
    is accepted; `f(A, B) -> f(B, List(A))` is refused by the bound; `f(T)
    -> f(List(T))` by the pointwise test. Tests for the three.
16. Names: `global_name: &dyn Fn(GlobalId) -> String` gives the qualified
    name (`vec.new`); `lower/names.rs` (new, with its `pub mod` line in
    `lower.rs`) holds the one injective rewriting to what the text form
    accepts (`rir/build.rs::is_name`), used by instances, variants and
    structs; `instance.rs::name` and `leaves.rs::rewrite_name` both call
    it. Document the rewriting (say why it is injective) and test that
    `f.1` and a global named `f_1` do not meet.
17. `main_of` finds `World` through `Builtins.world`, which you add to
    `lus_core/src/signature.rs` and fill where the other names of
    `effects.lus` are filled in `lus_elab` (the one edit of `lus_elab` you
    may make, beside its tests). A program that declares its own `axiom
    World: Type;` is refused.
18. `match_kind` on a scrutinee whose binding is `Erased` and whose type
    has a size is `Internal` there, as C3 says, not later at the `Var`.

## Tests, the least

Every test named above; the existing 17 + 12 + 9 tests kept or changed
with a reason; the acceptance walks of `leaves.rs` and `erase.rs` over
`std/` and `examples/` still find no `Internal`.

## Files you own

`compiler/crates/lus_backend/src/lower.rs`, `lower/*.rs` (`names.rs` new),
`lus_backend/tests/*`, `lus_core/src/signature.rs` (only `Builtins.world`),
`lus_elab/src/*` (only the filling of `Builtins.world`, one place),
`lus_elab/tests/*` if a test of the builtins needs it, `compiler/Cargo.lock`
if a manifest changes (it should not). Nothing under `std/`, `examples/`,
`docs/`, and nothing in `lus_core/src/check/`.

## Acceptance (the orchestrator runs these)

- `compiler/check.sh` passes.
- The acceptance walks over `std/` and `examples/` find no `Internal`; the
  three LUS6004 programs and the swap behave as item 15 says.
- `lus check --root std std examples` still reports nothing.

## Report

What you built; what you chose where the text left room; every place
`m5.md` part C or `lang.md` was wrong or incomplete, with the argument;
every place you were unsure; the last lines of `compiler/check.sh`; the
commit hash; the path of your worktree and the name of its branch.
