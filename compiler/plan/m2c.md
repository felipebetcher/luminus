# M2, part C: what the rest of the library needs

Goal: every `.lus` file of the repository elaborates to core terms, with the
proof holes left open for M4. After this part only three things stand
between the library and "checks": the decided holes (M4), `decreases _` (M4),
and the paths of `Ptr` and `CellPerm` (M4, because they need "no size" of
`lang.md` 3.3).

It is built in `lus_elab` next to M3, which works in `lus_core`.

Read first: `m2.md` part B, and `lang.md` sections 2.7, 2.8, 2.10, 2.11, 2.12,
2.14 and 3 (the first page: what a hole is).

Status of this file: the rules are final. File names and signatures are set
against part B as built, before the first package opens.

| Wave | Packages | Files |
|---|---|---|
| C-1 | M2.11 the `Decided` node and open holes | `lus_core`: `term.rs`, `store.rs`, `eval.rs`, `quote.rs`, `conv.rs`, `print.rs`; `lus_elab/src/holes.rs` |
| C-2 | M2.12 operators, `u64` and string literals | `lus_elab/src/operator.rs`, `hoist.rs`; `top.rs` for the hoist point of a definition |
| C-2 | M2.13 `loop` and `decreases` (review) | `lus_elab/src/loops.rs`, `measure.rs` |
| C-2 | M2.14 rebinding by path, the opened record (review) | `lus_elab/src/opened.rs`, `path.rs`, `pattern.rs`, `matching.rs` (the `Pat::Path` arms), `expr.rs` (`value_of`, the local arm) |
| C-2 | M2.15 failing files for the codes of this part, from this file and `lang.md` only | `compiler/tests/elab/fail/`, `lus_cli/tests/elab_fail.rs` |
| C-3 | M2.16 the library: every file elaborates; snapshots of `dump core` (review) | everything in `lus_elab` |

## C0. The plug points (M2.11 makes them)

Set against part B as built. Today the forms of this part are refused in
line: `expr.rs` (`Expr::Binary`, `Expr::Str`, `Expr::Loop`), `function.rs`
(`decreases`), `block.rs` and `matching.rs` (`Pat::Path`). A rebind `v.f = e;`
is a `Stmt::Let` whose pattern is `Pat::Path`. M2.11 moves each refusal into
the file of the package that will build it, and puts the calls where they
belong, so that each package of wave C-2 edits only its own files. M2.11
fits the parameter lists to the code and reports them; the orchestrator
writes them here before wave C-2 opens.

| File (owner) | Entry point | Called from | The stub of M2.11 |
|---|---|---|---|
| `operator.rs` (M2.12) | `binary(ctx, expr)`, `string(ctx, expr, expected)` | `expr.rs`, in `infer` and `check` | LUS9001 as today |
| `hoist.rs` (M2.12) | `point(ctx, roots, expected, body)`: runs `body` with every operator under `roots` bound in front of it, and wraps the term `body` made | `block.rs`: around each statement and the rest of the block after it, in the way `pattern::bind_pattern` takes the rest as a closure; `matching.rs`: around a branch body and an `else` body that is no block | calls `body` and nothing else |
| `loops.rs` (M2.13) | `infer_loop`, `check_loop`, `function_with_decreases`, `call_of_self` | `expr.rs`; `function.rs` where `decreases` is refused today; `call.rs` when the callee is a local of kind `SelfLoop` or the self name of a function with `decreases` | LUS9001 as today |
| `measure.rs` (M2.13) | none from outside `loops.rs` | | an empty file |
| `opened.rs` (M2.14) | `rebind(ctx, stmt, ..)` for the statement; `bind_path(ctx, pat, ..)` for a path inside a pattern; `read_field(ctx, local, field)` and `read_whole(ctx, local)`, which answer `None` when nothing of that local was rebound | `block.rs`, `matching.rs` and `pattern.rs` at `Pat::Path`; `path.rs` before it makes a `Proj`; `expr.rs` where a name resolves to a local | LUS9001 for the first two, `None` for the two reads |
| `holes.rs` (M2.11) | `OpenHoles` | `ctx.rs::end_of_definition`, in place of `NoHoles` | built |

The signatures as M2.11 fitted them to the code (wave C-2 builds behind
these; a change needs a reason in the report):

```rust
// operator.rs (M2.12)
pub fn binary(ctx: &mut Ctx, expr: ExprId, expected: Option<&Value>) -> Elab<(TermId, Value)>;
pub fn string(ctx: &mut Ctx, expr: ExprId, expected: Option<&Value>) -> Elab<(TermId, Value)>;
// hoist.rs (M2.12)
pub fn point(ctx: &mut Ctx, roots: &[ExprId], expected: Option<&Value>,
             body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>) -> Elab<TermId>;
// loops.rs (M2.13)
pub fn infer_loop(ctx: &mut Ctx, expr: ExprId, id: LoopId) -> Elab<(TermId, Value)>;
pub fn check_loop(ctx: &mut Ctx, expr: ExprId, id: LoopId, expected: &Value) -> Elab<TermId>;
pub fn function_with_decreases(ctx: &mut Ctx, expr: ExprId, id: FunctionId) -> Elab<(TermId, Value)>;
pub fn call_of_self(ctx: &mut Ctx, expr: ExprId, callee: ExprId, args: Range<Arg>,
                    expected: Option<&Value>) -> Elab<(TermId, Value)>;
// opened.rs (M2.14)
pub fn rebind(ctx: &mut Ctx, stmt: StmtId, pat: PatId, value: TermId, expected: &Value,
              body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>) -> Elab<TermId>;
pub fn bind_path(ctx: &mut Ctx, pat: PatId, ty: Option<&Value>) -> Elab<Lvl>;
pub fn read_field(ctx: &Ctx, local: Lvl, field: Name) -> Option<(Lvl, Value)>;
// Set again before C-2: a whole read is a constructor call in `infer`, or a
// tuple value in `check`, so it needs the context, the expected type and
// the expression, and it answers with a term and its type. `None` when
// nothing of the local was rebound.
pub fn read_whole(ctx: &mut Ctx, expr: ExprId, local: Lvl, expected: Option<&Value>)
    -> Elab<Option<(TermId, Value)>>;
// ctx.rs
pub enum LocalKind { .., SelfLoop }   // binds, and is an argument of a meta, as a local self name is
pub struct Opened { pub local: Lvl, pub fields: Vec<OpenedField> }
pub enum OpenedField { Original, Rebound(Lvl), Nested(Opened) }
pub fn open_record(&mut self, opened: Opened); opened_record(&self, Lvl) -> Option<&Opened>; opened_record_mut
pub fn set_operator(&mut self, expr: ExprId, local: Lvl); operator(&self, ExprId) -> Option<Lvl>;
pub fn swap_operators(&mut self, BTreeMap<ExprId, Lvl>) -> BTreeMap<ExprId, Lvl>;
// lus_cli
pub struct Settings { pub open_holes: bool }   // LUS_OPEN_HOLES=1; run_with(args, settings, out, err)
// ctx.rs, before C-2
pub fn push_self_loop(&mut self, sym: Option<Symbol>, name: Name, ty: Value) -> Lvl;
```

Before C-2 opened, `Builtins` (`lus_core/src/signature.rs`) grew by
`add_u64`, `sub_u64`, `half_u64`, `lt_u64`, `eq_u64` of `machine`, by
`acc_type` (`Acc`), `acc`, `wf_nat`, `wf_lex` of the prelude, and `str_type`
is set from `effects`. `top::note_builtin` and `inductive::builtins` fill
them. No package of C-2 edits `signature.rs`, `top.rs` (M2.12 excepted, for
one wrap) or `ctx.rs`.

`path.rs::projection` reads `opened::read_field` and drops the type it
answers; `expr.rs::value_of` reads `read_whole`. Both call sites are
M2.14's, with the arms of `Pat::Path` in `pattern.rs` and `matching.rs`.
`bind_path` may change its signature with a reason in the report: the three
call sites are M2.14's too.

`block.rs::statements` is a recursion now, so that `hoist::point` wraps a
statement with the rest of the block. The `what` of a rebind by path is "a
rebind of a path" from `opened::rebind`. A goal form is read twice: folded
(to see `Not` and `Lt`, which are functions) and in head normal form (to
see `Le`, `Eq`, `Lex` under their definitions, and `NoSize`, an axiom). The
hypotheses are the binders of the meta's `Pi` whose type is a goal form,
with no filter by mark (marks are mostly not inferred yet in M2). One
diagnostic for each open hole, not one for each definition: an open hole
is no failure of the definition. `lus dump holes` prints the open holes of
a file in the order found. Over the whole library one hole is open,
`vec.lus:152` `Le(0, nat(cap))`.

What the context gains, in `ctx.rs`, all made by M2.11 with nothing behind
them yet: the table from the `ExprId` of an operator to the local that holds
its value; `LocalKind::SelfLoop`; the opened records, scoped like the
locals (`truncate_locals` drops them). `Session::open_holes`.

`Term::Decided` is a new case of every `match` on a term. M2.11 adds it
everywhere in `lus_core`, the passes of `check/` included: its type is the
goal, evaluated; it may not end: no; positivity and recursion find nothing
in it. `check/usage.rs` is being written by M3.6 at the same time and is
not touched: the orchestrator adds that case at the merge (nothing is
counted: a decided hole stands in an erased position by construction).

## C1. Holes that stay open (M2.11)

A hole `_` whose type is a proposition is not for unification to solve. M4
decides it. Until then the elaborator has to be able to go on.

- A *goal form* is a type that, forced, is `Le`, `Lt`, `Eq`, `Not` of a goal
  form, `Lex`, or `NoSize`, of the prelude (`Builtins` grows by these). This is
  the list of `lang.md` section 3 and M4 owns its final shape.
- `Term::Decided(DecidedId)`, with `DecidedData { goal: TermId, certificate:
  Option<CertificateId> }`. The goal is a closed type: the meta's whole `Pi`
  type, quoted `Folded`, so its binders are the hypotheses. It evaluates to
  `Value::Rigid(Head::Decided(id), [])`: a rigid HEAD, so that a `match` on
  it or an application of it is a stuck spine (M2.11: `Value::Decided` as
  first written could not be stuck). The elaborator's call applies the
  solved meta to the locals, so a decided hole in a term is
  `App(Decided, locals)`, printed as a bare `_`. Two `Decided` values are always convertible: conversion runs on
  values whose types already agree, and `lang.md` 3.1 says two decided holes
  with one goal are equal. A `Decided` against anything else is `Different`.
  A `match` on it is stuck. It prints as `_`.
- At the end of a definition, after the pinned step of B5 and before the
  errors: every unsolved meta in `Erased` mode whose type is a goal form goes
  to the `HoleSolver`. The solver of M4 answers with a certificate or an
  error. The solver of this part is `OpenHoles`: it solves the meta with
  `Decided { goal, certificate: None }` and records the hole in
  `Ctx::open_holes` (origin, goal printed, the hypotheses in scope by name;
  `Session` is shared by reference during a run, so the list lives on the
  context and the command reads it through `Elaboration`). It is how part C is tested before M4 exists.
- `lus check` refuses a program with open holes unless the environment has
  `LUS_OPEN_HOLES=1`: each open hole is then a line `open hole: FILE:LINE:COL
  GOAL` on standard error and the status is still 0. Without the variable
  each is LUS3001 or LUS3002 with the note "this build cannot decide holes
  yet". M4 removes `OpenHoles` and the variable, and the core checker rejects
  a `Decided` with no certificate from then on.
- `lus dump holes FILE` prints every hole of a file with its goal and its
  hypotheses. It stays after M4: it is what the writer of a proof wants to
  see.

## C2. Literals and strings (M2.12)

Numbers are in `m2.md` B4. A string literal: `Term::Str`, of the type `Str` of
the module `effects` (`Builtins.str_type`, set when that module defines it).
When no module of the run is `effects`, the error is LUS1004 for the name
`Str` with the note "a string literal has the type `Str` of the module
`effects`".

## C3. Operators (M2.12)

`lang.md` 2.12. The five externs are `Builtins` of the module `machine`.

- **Hoist points.** A statement of a block, the body of a `match` branch, a
  branch after `else`, and the value of a top-level definition, which is a
  statement too (`top.rs::define` and its `elaborate_value`; the declared
  type is not under it, as in `block.rs::roots_of`). `hoist::operators(ast,
  expr)` lists the operator nodes under `expr` that are not under a nearer
  hoist point (a nested block, a lambda body, a loop body, a branch body),
  operands before their operator, left before right. The list does not
  descend into a declared type, a state type of a `loop`, its `-> R` or its
  measure: those are erased positions, where `binary` is LUS2016.
- Before a hoist point is elaborated, each listed operator is, in order:
  its two operands checked against `u64` (an operand that is an earlier
  operator of the list is the variable that one made); then the binding that
  `lang.md` shows, as if the source had it: `(t, e) = add_u64(a, b, _);` for
  `+`, `sub_u64` for `-`, `half_u64(a)` for `/`, and `t = lt_u64(a, b);`,
  `t = eq_u64(a, b);` for `<` and `==`. `t` and `e` have no surface name. `e` is
  an erased local, so M4 finds it among the hypotheses. Then the hoist point
  is elaborated with a side table from the operator's `ExprId` to `t`.
- A branch body that gets bindings in front becomes a block. When nothing is
  hoisted the term is what it was.
- LUS2016, "an operator cannot be used here", with data `reason`: `in a type
  or an erased argument, where there is no statement to put it in front of`
  (the position is `Erased`, which `binary` tests before it reads the side
  table; the same words when no hoist point covers the node, which no form
  of the grammar can reach), or `` `/` takes only the literal `2` ``.
- `binary` answers the local of the side table as a `Var` with the local's
  type; a `Dec` for `<` and `==`, `u64` for the other three. `string` is
  `Term::Str` at the type `Str`.
- The state list of a `loop`, the measure, and the first values belong to
  the statement the `loop` stands in. The measure is erased, so an operator
  in it is LUS2016.

What M2.12 settled. A binding of `+`, `-` or `/` is `Let(pair = extern(..));
Match(pair) { (value, eq) => rest }`: the scrutinee of a `Match` is always a
path, so the call is bound first; the fields keep the extern's names (`sum`,
`diff`, `h`, `eq`) with no surface symbol, so a hole reads `eq: Eq(Nat,
nat(sum), add(nat(a), nat(b)))`. `<` and `==` are one `Let`. The statement's
own name is one more `Let` (`mid: u64 = sum;`). The motive of that `Match`
is the type of the rest of the point, so a point with no expected type needs
one: `top.rs::value_of_definition` makes a type unknown for a definition with
no declared type only when `hoist::has_operator` says the value has one. `/`
with a right side that is not `2` is refused before the operands are
checked. A missing `u64` is LUS1004 for `u64`; an extern of `machine` whose
type is not the shape of 2.12 is a core error. The message of LUS2016 is
its reason. The two stub cases `a_string_literal` and
`an_operator_in_an_expression` went away with the stubs. The nine cases of
M2.15 on operators and strings agreed with the code with no change. Found
and left to M2.16: `vec.lus:234` gives LUS2001 with two types that print the
same, once `fill` gets past `len1 = vector.len + 1;`; the same error comes
from the extern call written by hand, so it is in the unifier's end of
definition and not in the translation.

## C4. `loop` (M2.13)

`lang.md` 2.14, the translation at its end.

1. **State.** Left to right. `x: T = e`: `T` is elaborated in `Erased` position
   with the state variables before it in scope as `Bound` locals, and `e` is
   checked, in the scope outside the loop, against `T` under the first values
   of those variables. Without `: T`: `infer e`, and `T` is that type quoted
   `Folded`; it must not mention a state variable, and it cannot, since `e` is
   outside. Without `= e`: `e` is the name `x`, looked up outside. The binders
   get the mark `Erased` as a placeholder: `FixKind::Loop` tells every reader
   that M3 infers them (`m3.md` 6.7). Metas made for an argument of a call of
   the loop are in `Runtime` mode, the stricter one.
2. **Result.** `-> R` elaborated with the state in scope; else the expected
   type in `check`, which must not mention the state; else a fresh meta.
3. **How it ends.**
   - `unbounded`: a `Fix` with `unfold: Opaque`, no fuel.
   - `decreases m`: `m` is elaborated in `Erased` position with the state in
     scope. One measure is checked against `Nat`. A tuple `(a, b)` is two
     measures, and `(a, (b, c))` nests. The `Fix` gets one more binder, last,
     erased and explicit: `fuel: Acc(Nat, Lt, m)`, or over pairs under `Lex`
     with `Lt` at every leaf, as `wf_lex` of the prelude builds it
     (`measure.rs` builds the type and the first fuel from the shape of the
     tuple). The body is opened with the binding `acc(below) = fuel;`, which
     is a `Match` on `fuel`.
   - `decreases _`: LUS3004 with the note "this build cannot infer a measure
     yet". M4.
4. **The name.** A local of kind `SelfLoop`. It is only legal as the callee of
   a call. The call takes the state positionally, with `decreases: p` as the
   one argument by name it knows: LUS2009 for any other. The elaborated call
   is `App(self, args ++ [below(y, p)])`, where `y` is a meta that the type of
   `fuel` at the new arguments solves, and `p` is the named proof, or a hole
   of type `less(y, m)` when none is given, which C1 leaves open. With
   `unbounded` there is no last argument and `decreases:` is LUS2009.
5. **The body** is a block checked against the result type, in a scope where
   a rebind does not reach outside (as a `match` branch).
6. **The value** of the `loop` expression is `App(Fix, firsts ++ [wf])`, with
   `wf` the term `wf_nat(m first)` or the `wf_lex` term of `measure.rs`.
   Tail position and capture are M3.

A `function` with `decreases` (`lang.md` 2.8): the declared function is a `Lam`,
or the body of the `Global`, over the declared binders. Its body is the inner
`Fix` with the same binders plus `fuel`, `FixKind::Function`, applied to the
binders and the first fuel. The self name is the inner `Fix`, with the rule of
point 4 for its calls. Marks are the declared ones.

`Builtins` grows by `Acc`, `acc`, `wf_nat`, `Lex`, `wf_lex`, `Lt`. When the
prelude of the run does not define one that a `decreases` needs, the error is
LUS1004 for that name.

What M2.13 settled. `LocalKind::SelfLoop(SelfLoopData { state:
TelescopeId, below: Option<Lvl>, fuel: Option<TermId> })`: the state
telescope a call matches, the level of `below` (the binder right after the
name), and the fuel binder's type quoted under the `Fix`'s own binders (the
review found it stored under the source scope, which is wrong for a
`function` with `decreases` whose measure mentions an enclosing variable).
`call_of_self` unifies the type of `below(y, p)` with the fuel binder at the
new arguments and `applied_fix` the type of the first fuel with the binder at
the first values, so a wrong translation is an error and never silent core.
The arguments of a call of the loop stand in `Runtime` position, as C4.1
says, except a state variable whose type is a goal form, which takes its
argument at `Erased`: a proof is erased wherever it is written (`lang.md`
section 3). For the same reason `Ctx::hole` makes an `Erased` meta for a `_`
whose forced type is a goal form whatever the position, which is what leaves
`upper_ok: Le(..) = _`, `search(vector, lower, mid, _)` and `mid_ok: Lt(..)
= _;` open (before, a hole in a runtime position never reached `OpenHoles`).
A self call of a `function` with `decreases` uses `call::match_arguments`
on a copy of the state telescope, so implicit binders get metas and may be
passed by name. A measure tuple with a named element is LUS2009; with three
or more elements LUS2008 (nest them). A `function` with `decreases` and no
body is a function type. A state with no `= e` resolves its name in
`loops.rs`. `n` of `wf_nat` and the pair of `wf_lex` are implicit
(`wf_nat()` checks). The twelve cases of M2.15 on loops agreed with the code
with no change. The stub cases `a_decreases_clause` and `a_loop_in_a_body`
went away with the stubs.

## C5. Rebinding by path (M2.14)

`lang.md` 2.10, "A record is its fields" and "Rebind". Memory paths are M4.

- The context keeps, for a local `v` of record or tuple type, an *opened
  record* once a path of it is rebound: for each field, `Original` (the value
  is `Proj(v, i)`), `Rebound(local)`, or a nested opened record. It is scoped
  like the locals: what a branch or a loop body rebinds is gone at its end.
- `v.f = e;`: `infer e`, a `Let` with no surface name, and the field becomes
  `Rebound`. A path in a binding pattern, `(found, same, v.f) = call;`, binds
  a fresh variable in the match and then does the same.
- Reading `v.f`: the rebound local with its own type, or `Proj(v, i)` with the
  type of `m2.md` B9, in which the fields before it are the *original*
  projections. An original field keeps its original type whatever was
  rebound around it.
- Reading `v` whole, when something in it is rebound:
  - a record: the constructor of its type applied to the fields as they are
    now, elaborated as a constructor call in `infer` (`m2.md` B10) with the
    parameters as metas, so the result may be the type at other parameters:
    `Vec(T, items)` comes back as `Vec(T, append(items, one))`. A field that
    does not fit is LUS2001 at this use, with the field's path in the data.
  - a tuple: `check` only, against the expected tuple type, as the tuple
    value of the current fields. In `infer` it is LUS2002 as for any tuple
    value.
- A field that was moved out and not put back is not seen here. It is a
  `Proj(v, i)` used twice, and M3 reports it with the path.

What M2.14 settled. `rebind(ctx, stmt, pat, value, value_ty, body)`: the
type of `e` comes from `block.rs::binding`. `bind_path(ctx, pat, local)`:
the caller bound the variable (a `Bound` field of a tuple or constructor
pattern, or the `Defined` local a catch-all makes) and this opens the
record. `read_field(ctx, origin, base, base_value, (field, expected))` and
`read_place` for the base of a longer path: a record under a path stays the
variable (putting it together to read one field would use every field). A
rebind pushes a new `Opened` copied from the innermost one for that local;
`opened_record_mut` is unused. A `Rebound(level)` whose local has a record
of its own is read as that record put together again, at every depth. The
scope stamp of a record is `locals.len()` after the rebind's local, and
`truncate_locals` keeps `outer <= len`, so a scope that starts right after
the rebind does not drop it (the review found it dropped). `Expr::Path` has
a `check` arm now (`expr::check_path`, `path::check_path`), so a nested
tuple read whole through a path takes the type of its place. A path with
`else` goes through `bind_pattern` as a catch-all, and LUS2003 prints the
whole path. A `Pat::Path` as a `match` branch or a lambda parameter is a
parse error. A path on `Ptr` or `CellPerm` is LUS2011 for a read and for a
rebind alike (`path.rs` never had the "not built yet" of C7; it is owed by
M4's memory paths). The head of a rebind that is no local is LUS1004 with
the message that a path rebinds a field of a variable in scope, with
`closest` from the locals. The seven cases of M2.15 on rebinding agreed
with the code with no change. Owed to M2.16: a state variable of a `loop`
with no `= e` resolves its name in `loops.rs` without `read_whole`.

## C5a. The failing files (M2.15)

They are written from this file and `lang.md` alone, at the same time as the
code, so their run in the tree they are written in still gives LUS9001. The
harness lists them in `NEEDS_PART_C` with the form each needs, and its
snapshot test skips a case on that list. At the merge of C-2 the
orchestrator empties the list, writes the snapshots with `LUS_BLESS=1`, and
reads every one against its markers: a disagreement is a misread of the
specification by the case or by the code, or a gap in the specification,
and all three are worth finding.

What M2.15 settled. 28 cases; the marker stands on the operator for
LUS2016, on the operand for LUS2001 of an operand, on the whole use for the
whole-use LUS2001 and LUS2002, on the name after the dot for LUS2011, on the
argument by name for LUS2009, on the call for LUS2008, on the `loop` for
LUS3004 and for "cannot infer" of a loop, on the first value for a state
that is a bare literal, on the measure for a measure that is not a `Nat`,
on the literal for `Str` with no `effects`, on the name before the dot for a
rebind of a definition (LUS1004, whose message says no variable of that
name is in scope). A rebind elaborates its value before its path
(`block.rs::binding` runs first), so a value that fails hides the LUS2011 of
the path. The harness runs with holes closed, and a definition whose value
fails never reaches `end_of_definition`, so it reports no hole.

## C6. Codes this part adds

LUS2016 (C3). It is in `lang.md` section 10 and in `codes.rs`.

## C6a. Where the library stands after C-2 (input of M2.16)

`LUS_OPEN_HOLES=1 lus check --root examples FILE`, one file at a time:

- `prelude`, `machine`, `memory`, `pool`, `effects`: no diagnostic.
- `chain.lus`: one LUS2011 at line 128, a path on `Ptr` (a memory path, M4);
  `free` is not checked because it mentions `pop`. C7 asks for "not built
  yet" there, and `path.rs` gives LUS2011 because `Builtins` has no `Ptr`
  and no `CellPerm`: M2.16 adds them (from `memory`) and the refusal.
- `vec.lus`: three LUS2001. Line 234, `split(perm, vector.len, _)` in `fill`,
  prints two types that are the same text (M2.12 found it; the extern call
  written by hand gives the same). Lines 295 and 338, in `grow` and `free`.
  `push` is not checked because it mentions `fill`. One open hole,
  line 152.
- `rc.lus`: three LUS2002 and one LUS2001. The LUS2002s are holes whose type
  is a function type to `NoSize`, `pool.open(.., _)`, which no goal form
  takes (M2.14 found them; C1's list has `NoSize` but not a `Pi` to one).
  Eight open holes with the goals a reader expects.
- `hello.lus`, `rc_main.lus`: only what `vec` and `rc` owe.
- `comparison/binary_search.lus`: only what `vec` owes; its own eight holes
  are exactly the ones the header comment of the file lists, with one blemish:
  the value of `mid = lower + (upper - lower) / 2;` prints as `sum`, the
  field name of `add_u64`, because `mid` is a `Let` of that binder. M2.16
  names the value field after the binding when the operator is the whole
  value of `x = ...;`.

## C6b. What M2.16 builds (wave C-3)

Everything in `lus_elab`, and `lus_core` where a rule below names it. One
implementer, reviewed. Its job is the goal at the top of this file: every
file of the repository elaborates, with the holes left open, and what does
not is exactly the list in C7.

1. **A hole of a function type to a goal form** (`lang.md` section 3, the
   row of section 7): `holes::goal_kind` looks under a `Pi`, so that the
   meta's whole `Pi` type is the goal and the parameters of the written type
   are hypotheses with the rest of the scope. `Ctx::hole` erases it as it
   erases any goal-form hole. This is what `pool.open(.., _)` in `rc.lus`
   needs.
2. **An equation that waits on `nat`.** `rc.lus:83`: `refl` is checked
   against `Eq(Nat, nat(?count), 1)` before the argument that solves
   `?count` is read, and the unifier answers `Different` for `nat(?count)`
   against `1`. A rigid application of a global with no body (an `extern` or
   `axiom`) whose spine holds an unsolved meta, against a term that is not
   convertible now, waits (`Stuck`), as a stuck `match` does (`m2.md` B5),
   and is tried again when the meta is solved: `nat(1)` then reduces to `1`
   (`lang.md` 2.11). An equation that still waits at the end of the
   definition is LUS2002 as today.
3. **Memory paths are refused as not built yet.** `Builtins` grows by `Ptr`
   and `CellPerm` of `memory`; a path (a read or a rebind) whose base is one
   of those is LUS9001 with `what` "a path on a pointer" or "a path on a
   permission" (`lang.md` 2.10, M4). Today `path.rs` gives LUS2011 there.
4. **`vec.lus:234`** prints two types with one text and no difference. Find
   what differs (a solved meta printed through its solution, a `Let`-bound
   local, a `Decided`, a difference under a binder that the path does not
   show) and fix the unifier, the printer or the term, whichever is wrong.
   The extern call written by hand (`(len1, len1_eq) = add_u64(vector.len,
   1, _);`) gives the same error, so it is not the hoisting.
5. **`vec.lus:295` and `:338`** are LUS2001 that section 3.4 (equal types
   under arithmetic) owes, which is M4: `length(contents(items))` against
   `nat(vector.len)` under `vector.len_ok`. They stay. The message of such a
   LUS2001 gets the note "this build cannot decide equal types yet
   (`lang.md` 3.4)" when both sides have the same head and differ only in an
   argument of type `Nat`; if that test is hard to state, report the shape
   and leave the note out.
6. **The name of an operator's value.** When an operator is the whole value
   of `x = a + b;`, the value field of its binding is named `x` and the
   statement's own `Let` goes (`mid` and not `sum` in the goals of
   `binary_search.lus`). When the operator is part of a larger expression,
   the field keeps the extern's name.
7. **A state variable with no `= e`** goes through `expr.rs` (a
   `value_of`-like entry that takes the `Ident` and the expected type), so
   that a rebound record read as a first value is put together again.
8. **The wording** "takes 1 arguments" (`call.rs::wrong_count`,
   `matching.rs::wrong_count`) becomes "takes 1 argument"; the three
   `.expected` files that show it are written again.
9. **Snapshots of `dump core`** for every file of `examples/` and
   `comparison/`, in `compiler/tests/elab/dump/FILE.core`, one test in
   `lus_cli/tests/` that runs `lus dump core --root examples FILE` for each
   and compares with `lus_testkit::snapshot`; and one test that runs
   `LUS_OPEN_HOLES=1 lus check` on each file and pins its status and the
   list of its errors and open holes, as `lus_testkit::expectations` or a
   snapshot of the text. The M3.5 cases marked `//~ NEEDS m2c` stay marked:
   the driver that runs the passes of M3 is M3.7.

What M2.16 settled. `vec.lus:234` was the pinned step blaming its own
equation, made true by then, for the failure of `248` (B5 amended).
`force_at_with` re-runs the rules of 2.11 on a rigid call of `nat`, `add`,
`sub`, `half` when its arguments are closed numbers now, and runs the rest of
the spine on the result. An equation whose difference is a call of a global
with no body with an unsolved meta among its arguments waits
(`unify::waits_on_an_argument`), in `unify` and in `round`. A hole's goal is
the meta's type with the locals peeled and the written type kept, so a hole
of a function type prints as that type; the hypotheses are still the locals
whose type is a goal form. `Builtins` has `ptr` and `cell_perm`; a path on
one is LUS9001 for a read and a rebind. `x = a + b;` names the value field
`x` and has no `Let` of its own; `<`, `==`, a declared type, an `else`, or
an operator inside an expression keep the statement. A state variable with
no `= e` goes through `expr::value_of_bare_name`. `PrintOptions::meta_base`
numbers the unknowns of a diagnostic from the first meta of the definition
(`Ctx::begin_definition` records it; `OpenHole` carries it). "takes 1
argument" (four files, not three). The note for 3.4 was not added: the three
LUS2001 of `vec.lus` differ at a `List` argument, and a test on "same former,
one argument differs" would fire on other fixtures; M4 owns 3.4 and its
message. `lus_cli/tests/library.rs` pins, per file, the codes and lines that
still report. Two `.core` snapshots are empty (`hello`, `rc_main`: every
definition of those files is not checked).

## C7. Done

- `LUS_OPEN_HOLES=1 lus check --root examples examples comparison` exits with
  status 0 for every file that has no memory path and no equation that
  section 3.4 owes; the files that have one fail only with the "not built
  yet" of those paths (`chain.lus`) or with the LUS2001 of 3.4 (`vec.lus`
  248 in `fill`, 295 in `grow`, 338 in `free`, and `push`, which mentions
  `fill`; 234 was the pinned step blaming its own equation for 248, which
  M2.16 found). The test that pins which files still report names those
  lines. An open hole of a function type prints as that type, `function
  (shares: Nat) -> NoSize(..)`, so the parameters are read with the goal.
- `lus dump holes` on `comparison/binary_search.lus` was read by the reviewer
  against the source: every operator and every call of the loop owes what
  `lang.md` says it owes, with the hypotheses a reader expects.
- Every code this part can raise has a failing file.
