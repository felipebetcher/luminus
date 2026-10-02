//! Memory where an address is a value (`lang.md` 2.10 and 2.11): the
//! literals of a `Part`, the steps `.ref` and `.deref`, a local with an
//! address, and a read and a write through an address.
//!
//! Everything here is taken where the library declares `Ref` in
//! `std.memory`. A library that declares none keeps the cells, the lends and
//! the twins of `places.rs`.
//!
//! An address gives no right: a read and a write through it are calls of the
//! externs of `memory.lus`, written here as any call is, whose access is a
//! request that the search of `tokens.rs` answers. What the search does not
//! do yet to answer one has one place each at the end of this file, and
//! each refuses with LUS9001.

use std::rc::Rc;

use lus_core::class::Class4;
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, Lvl, Mark, Name, Origin, TermId};
use lus_core::nat::BigUint;
use lus_core::term::{
    Binder, BranchData, CELL_AT, CELL_FRAME, Form, LetData, MatchData, Term, Written,
};
use lus_core::value::{Elim, FormValue, Head, Lazy, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{BinOp, Expr, ExprId, NodeId, Stmt};
use lus_syntax::intern::Symbol;

use crate::call::{Applied, Entry, apply_named};
use crate::ctx::{Ctx, ErasedAs, LocalKind, Position};
use crate::error::{Elab, ElabError};
use crate::expr::{check, infer};
use crate::holes::Asked;
use crate::hypotheses::Anonymous;
use crate::tokens::Request;

/// Whether the library declares `Ref`: an address is then a value, and the
/// right to use it a token (`lang.md` 2.10).
pub fn addresses_are_values(ctx: &Ctx) -> bool {
    ctx.cx().signature().builtins().ref_type.is_some()
}

// ---- the literals of a `Part` ----------------------------------------------------

/// Whether a type is `Part` of `memory.lus`.
fn is_part(ctx: &Ctx, ty: &Value) -> Elab<bool> {
    let Some(part) = ctx.cx().signature().builtins().part else {
        return Ok(false);
    };
    Ok(matches!(
        ctx.force(ty)?,
        Value::Rigid(Head::Global(id), ref spine) if id == part && spine.is_empty()
    ))
}

/// The two numbers of `m/n`, when an expression is a division of two number
/// literals.
fn fraction_of(ctx: &Ctx, expr: ExprId) -> Option<(BigUint, BigUint)> {
    let Expr::Binary {
        op: BinOp::Div,
        lhs,
        rhs,
    } = ctx.expr(expr)
    else {
        return None;
    };
    let number = |expr: ExprId| match ctx.expr(expr) {
        Expr::Number(digits) => ctx.text(digits).parse::<BigUint>().ok(),
        _ => None,
    };
    Some((number(lhs)?, number(rhs)?))
}

/// Whether an expression is `m/n` with two number literals, which is one
/// literal where a `Part` is expected and no operator (`lang.md` 2.11). A
/// library that declares no `Part` has no such literal.
pub fn is_fraction(ctx: &Ctx, expr: ExprId) -> bool {
    ctx.cx().signature().builtins().part.is_some() && fraction_of(ctx, expr).is_some()
}

/// A literal of `Part`, where one is expected: `1`, or `m/n` with two
/// numbers that are not zero (`lang.md` 2.11). A zero in either place is
/// LUS2039. `None` for anything else, which is checked as it always is.
pub fn part_literal(ctx: &mut Ctx, expr: ExprId, expected: &Value) -> Elab<Option<TermId>> {
    if !is_part(ctx, expected)? {
        return Ok(None);
    }
    let one = BigUint::from(1u32);
    let zero = BigUint::from(0u32);
    let (numerator, denominator) = match ctx.expr(expr) {
        Expr::Number(digits) => match ctx.text(digits).parse::<BigUint>() {
            Ok(number) if number == one || number == zero => (number, one),
            _ => return Ok(None),
        },
        Expr::Binary { .. } => match fraction_of(ctx, expr) {
            Some(found) => found,
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    if numerator == zero || denominator == zero {
        let loc = ctx.expr_loc(expr);
        let text = match ctx.expr(expr) {
            Expr::Number(_) => numerator.to_string(),
            _ => format!("{numerator}/{denominator}"),
        };
        return Err(ElabError::of(
            Diagnostic::new(
                codes::PART_WRITTEN_WITH_A_ZERO,
                loc,
                format!("`{text}` is no part: in `m/n` neither number is zero"),
            )
            .with_data("literal", Data::str(text)),
        ));
    }
    let origin = ctx.origin_of_expr(expr);
    let numerator = ctx.cx_mut().store_mut().add_nat(numerator);
    let denominator = ctx.cx_mut().store_mut().add_nat(denominator);
    let form = ctx
        .cx_mut()
        .store_mut()
        .add_form(Form::Part(numerator, denominator));
    Ok(Some(ctx.add(Term::Form(form), origin)))
}

// ---- the content of an array -------------------------------------------------------

/// `List(Content(T))` and `n` for an `Array(T, n)` that is expected in an
/// erased position: there an array is the list of the contents of its
/// cells, a list of length `n` (`lang.md` 2.10). `None` for any other type
/// and where the program runs.
pub fn content_of_array(ctx: &mut Ctx, expected: &Value) -> Elab<Option<(Value, Value)>> {
    if ctx.position() != Position::Erased {
        return Ok(None);
    }
    let Value::Array(parts) = ctx.force(expected)? else {
        return Ok(None);
    };
    let builtins = *ctx.cx().signature().builtins();
    let (Some(list), Some(content)) = (builtins.list, builtins.content) else {
        return Ok(None);
    };
    let cell = Value::TypeCon(content, Rc::from(vec![parts.0.clone()]));
    let cells = Value::TypeCon(list, Rc::from(vec![cell]));
    Ok(Some((cells, parts.1.clone())))
}

/// `List(Content(T))` for an erased value of type `Array(T, n)` that is
/// given where no array is asked: it is the list of the contents of its
/// cells there (`lang.md` 2.10). A local that runs is no list.
pub fn array_as_content(ctx: &mut Ctx, term: TermId, found: &Value) -> Elab<Option<Value>> {
    if ctx.position() != Position::Erased {
        return Ok(None);
    }
    let Value::Array(parts) = ctx.force(found)? else {
        return Ok(None);
    };
    if let Some(Term::Var(index)) = ctx.cx().store().term(term)
        && let Some(level) = ctx.depth().0.checked_sub(index.0 + 1)
        && let Some(local) = ctx.local_at(Lvl(level))
        && local.mark != Some(Mark::Erased)
    {
        return Ok(None);
    }
    let builtins = *ctx.cx().signature().builtins();
    let (Some(list), Some(content)) = (builtins.list, builtins.content) else {
        return Ok(None);
    };
    let cell = Value::TypeCon(content, Rc::from(vec![parts.0.clone()]));
    Ok(Some(Value::TypeCon(list, Rc::from(vec![cell]))))
}

/// Whether a list given where an `Array(T, n)` is asked has `n` items
/// (`lang.md` 2.10): the items of a list written out, the count of
/// `[e; n]`, or `length` of it, which converts with `n` or is equal to it by
/// a proof in scope. `cells` is the type of the list.
pub fn has_the_length(ctx: &mut Ctx, term: TermId, cells: &Value, len: &Value) -> Elab<bool> {
    let origin = Origin::CHECKER;
    let mut lengths = Vec::new();
    match ctx.cx().store().term(term) {
        Some(Term::List(_, items)) => {
            let count = ctx.cx().store().terms(items).len();
            lengths.push(Value::Nat(BigUint::from(count)));
        }
        Some(Term::Repeat(_, _, count)) => lengths.push(ctx.eval(count)?),
        _ => {}
    }
    let builtins = *ctx.cx().signature().builtins();
    if let Some(length) = builtins.length
        && let Some(item) = crate::twins::list_elem(ctx, cells)?
    {
        let of = |ctx: &mut Ctx, item: TermId, list: TermId| -> Elab<Value> {
            let head = ctx.add(Term::Global(length), origin);
            let range = ctx.cx_mut().store_mut().add_terms(&[item, list]);
            let call = ctx.add(Term::App(head, range), origin);
            ctx.eval(call)
        };
        let item = ctx.quote(&item)?;
        lengths.push(of(ctx, item, term)?);
        // The contents of some items are as many as the items.
        if let Some(Term::App(head, args)) = ctx.cx().store().term(term)
            && let Some(Term::Global(id)) = ctx.cx().store().term(head)
            && Some(id) == builtins.contents
            && let [elem, items] = *ctx.cx().store().terms(args)
        {
            lengths.push(of(ctx, elem, items)?);
        }
    }
    // A length still unknown is the length of the list given.
    if let Value::Flex(..) = ctx.force(len)? {
        return match lengths.first() {
            Some(first) => ctx.unify(origin, first, len).map(|()| true),
            None => Ok(false),
        };
    }
    let mut equations = Vec::new();
    if let Some(eq) = builtins.eq {
        let types: Vec<Value> = ctx.locals().iter().map(|local| local.ty.clone()).collect();
        for ty in types {
            if let Value::TypeCon(id, args) = ctx.force(&ty)?
                && id == eq
                && let [_, left, right] = args.as_ref()
            {
                equations.push((left.clone(), right.clone()));
            }
        }
    }
    let at = ConvAt {
        depth: ctx.depth(),
        mode: ConvMode::Full,
        origin,
    };
    let same = |ctx: &mut Ctx, one: &Value, other: &Value| -> Elab<bool> {
        let (cx, levels) = ctx.core_mut();
        Ok(convert(cx, levels, at, one, other, &mut NoSolving)?.is_equal())
    };
    for length in &lengths {
        if same(ctx, length, len)? {
            return Ok(true);
        }
        for (left, right) in &equations {
            if (same(ctx, left, length)? && same(ctx, right, len)?)
                || (same(ctx, left, len)? && same(ctx, right, length)?)
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

// ---- the locals with an address ----------------------------------------------------

/// The locals with an address in scope, innermost last, and where each
/// access that a read emptied was emptied.
#[derive(Clone, Default)]
pub struct State {
    cells: Vec<CellLocal>,
    moved: Vec<(Lvl, Loc)>,
}

/// A local with an address (`lang.md` 2.10): it is a cell of the frame from
/// its binding to the `}` of its scope.
#[derive(Clone)]
pub struct CellLocal {
    /// The name the source gave it.
    name: Name,
    /// The local as it was bound: the value its cell is first written with.
    value: Lvl,
    /// What the cell of the local gave: its address, its access and its
    /// frame mark.
    cell: Lvl,
    /// The type of the cell.
    ty: Value,
    /// The expressions that give the value of its scope: the cell ends in
    /// front of each.
    leaves: Rc<[ExprId]>,
}

/// How a message names the end of the cell of a local, before its name.
const END_OF: &str = "} of ";

/// The names the fields of what a cell gives are written with.
const CELL_FIELDS: [&str; 3] = ["ref", "access", "frame"];

/// What a field of the cell of a local is written as in a message, when
/// the local at that level is what a cell gave.
pub fn cell_field_text(ctx: &Ctx, root: Lvl, field: u32) -> Option<&'static str> {
    let state = ctx.memory_now();
    state.cells.iter().find(|cell| cell.cell == root)?;
    CELL_FIELDS.get(field as usize).copied()
}

/// The local with an address that a name of the source reaches.
fn cell_of_name(ctx: &Ctx, expr: ExprId) -> Option<CellLocal> {
    let Expr::Name(name) = ctx.expr(expr) else {
        return None;
    };
    let level = ctx.local(ctx.lookup_local(name.sym)?)?.level;
    cell_at(ctx, level)
}

/// The local with an address whose value was bound at that level.
fn cell_at(ctx: &Ctx, level: Lvl) -> Option<CellLocal> {
    let state = ctx.memory_now();
    state
        .cells
        .iter()
        .rev()
        .find(|cell| cell.value == level)
        .cloned()
}

/// A field of what the cell of a local gave.
fn cell_field(ctx: &mut Ctx, cell: Lvl, field: u32, origin: Origin) -> Elab<TermId> {
    let ix = cell
        .to_index(ctx.depth())
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let var = ctx.add(Term::Var(ix), origin);
    let name = ctx.made_name(CELL_FIELDS.get(field as usize).copied().unwrap_or("_"));
    Ok(ctx.add(Term::Proj(var, field, name), origin))
}

/// The variable at a level, where the checker stands.
fn var(ctx: &mut Ctx, level: Lvl, origin: Origin) -> Elab<TermId> {
    let ix = level
        .to_index(ctx.depth())
        .ok_or(ElabError::Core(CoreError::BadId))?;
    Ok(ctx.add(Term::Var(ix), origin))
}

/// What an address of this type points to, when it is a `Ref(T)`.
pub fn pointee(ctx: &Ctx, ty: &Value) -> Elab<Option<Value>> {
    let forced = ctx.force(ty)?;
    Ok(lus_core::check::tokens::pointee(ctx.cx(), &forced, 0)?)
}

/// `Ref(ty)`.
fn ref_of(ctx: &Ctx, ty: Value) -> Elab<Value> {
    Ok(lus_core::check::tokens::ref_of(ctx.cx(), ty, 0)?)
}

/// A declared name of the library applied to these arguments.
fn applied(ctx: &mut Ctx, global: GlobalId, args: Vec<Value>) -> Elab<Value> {
    let head = ctx.add(Term::Global(global), Origin::CHECKER);
    let head = ctx.eval(head)?;
    Ok(lus_core::eval::apply(ctx.cx(), head, args.into())?)
}

/// The arguments of a type that is this declared former applied to as many.
fn arguments_of(ctx: &Ctx, ty: &Value, former: GlobalId, arity: usize) -> Elab<Option<Vec<Value>>> {
    let Value::Rigid(Head::Global(id), spine) = ctx.force(ty)? else {
        return Ok(None);
    };
    Ok(match spine.as_slice() {
        [Elim::App(args)] if id == former && args.len() == arity => Some(args.to_vec()),
        _ => None,
    })
}

/// The type of a built-in form of memory where the checker stands.
fn form_type(ctx: &mut Ctx, form: Form) -> Elab<Value> {
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    lus_core::check::tokens::form_type(cx, levels, &mut locals, form, 0)?
        .map_err(|_| ElabError::Core(CoreError::Malformed))
}

/// `u64` of `machine.lus`, the type of an index.
fn u64_type(ctx: &mut Ctx) -> Elab<Value> {
    let global = ctx
        .cx()
        .signature()
        .builtins()
        .u64_type
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let term = ctx.add(Term::Global(global), Origin::CHECKER);
    ctx.eval(term)
}

/// The expressions that give the value of a block (`lang.md` 2.10): its
/// last expression, through a block and the branches of a `match`, the
/// branches after an `else`, and a block with no value itself. A `loop` in
/// that place is one of them: its body is a scope of its own.
pub fn scope_leaves(ctx: &Ctx, block: ExprId) -> Rc<[ExprId]> {
    let mut leaves = Vec::new();
    let mut todo = vec![block];
    while let Some(expr) = todo.pop() {
        match ctx.expr(expr) {
            Expr::Block { stmts, tail } => {
                for stmt in ctx.stmt_list(stmts) {
                    if let Stmt::Let {
                        exits: Some(exits), ..
                    } = ctx.stmt(stmt)
                    {
                        let bodies = ctx.ast().map_or(Vec::new(), |ast| {
                            ast.branches(exits).iter().map(|one| one.body).collect()
                        });
                        todo.extend(bodies);
                    }
                }
                match tail {
                    Some(tail) => todo.push(tail),
                    None => leaves.push(expr),
                }
            }
            Expr::Match { branches, .. } => {
                let bodies = ctx.ast().map_or(Vec::new(), |ast| {
                    ast.branches(branches).iter().map(|one| one.body).collect()
                });
                todo.extend(bodies);
            }
            _ => leaves.push(expr),
        }
    }
    leaves.into()
}

/// The local a path starts at, and whether the path is the local alone,
/// when it goes through no `.deref`.
fn root_of(ctx: &Ctx, expr: ExprId) -> Option<(Symbol, bool)> {
    let mut at = expr;
    let mut alone = true;
    for _ in 0..crate::path::MAX_PATH {
        match ctx.expr(at) {
            Expr::Name(name) => return Some((name.sym, alone)),
            Expr::Path { base, .. } | Expr::Index { base, .. } => {
                alone = false;
                at = base;
            }
            _ => return None,
        }
    }
    None
}

/// Whether `.ref` is taken of the local, or of a part of it, under these
/// nodes. A local that is an address is only gone through by a longer path.
fn address_taken(ctx: &Ctx, sym: Symbol, is_ref: bool, nodes: &[NodeId]) -> bool {
    let Some(ast) = ctx.ast() else {
        return false;
    };
    let mut todo = nodes.to_vec();
    while let Some(node) = todo.pop() {
        if let NodeId::Expr(expr) = node
            && let Expr::AddressOf(inner) = *ast.expr(expr)
            && let Some((root, alone)) = root_of(ctx, inner)
            && root == sym
            && (alone || !is_ref)
        {
            return true;
        }
        todo.extend(ast.children(node));
    }
    false
}

/// Whether a type holds an `Array` that is not behind a `Ref`.
fn holds_array(ctx: &mut Ctx, ty: &Value, rec: u32) -> Elab<bool> {
    if rec > 16 {
        return Ok(false);
    }
    let forced = ctx.force(ty)?;
    if matches!(forced, Value::Array(_)) {
        return Ok(true);
    }
    let stand_in = Value::var(Lvl(u32::MAX));
    let Some(fields) = crate::path::fields_of(ctx, &forced, &stand_in)? else {
        return Ok(false);
    };
    for field in fields {
        if holds_array(ctx, &field.ty, rec.saturating_add(1))? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// What the rest of a scope makes.
pub type Rest<'a> = &'a mut dyn FnMut(&mut Ctx) -> Elab<TermId>;

/// Makes a cell of each local bound since `first` that has an address
/// (`lang.md` 2.10): one whose `.ref` is taken under `nodes`, its scope, or
/// whose type holds an `Array` not behind a `Ref`. The cell is bound in
/// front of what `body` makes and written with the value of the local, so
/// its whole access is in scope from there with no name. `leaves` are the
/// expressions that give the value of the scope.
pub fn with_cells(
    ctx: &mut Ctx,
    first: usize,
    nodes: &[NodeId],
    scope: ExprId,
    origin: Origin,
    body: Rest<'_>,
) -> Elab<TermId> {
    if !addresses_are_values(ctx) || ctx.position() != Position::Runtime {
        return body(ctx);
    }
    let mut found = Vec::new();
    for at in first..ctx.locals_len() {
        let Some(local) = ctx.local(at).cloned() else {
            continue;
        };
        let Some(sym) = local.sym else {
            continue;
        };
        let bound = matches!(local.kind, LocalKind::Bound | LocalKind::Defined(_));
        if !bound || !local.in_program && !matches!(local.kind, LocalKind::Defined(_)) {
            continue;
        }
        if local.mark == Some(Mark::Erased) || local.tracked || cell_at(ctx, local.level).is_some()
        {
            continue;
        }
        if matches!(
            crate::roles::class_here(ctx, &local.ty)?,
            Class4::Zero | Class4::Tracked
        ) {
            continue;
        }
        let is_ref = pointee(ctx, &local.ty)?.is_some();
        if address_taken(ctx, sym, is_ref, nodes) || holds_array(ctx, &local.ty, 0)? {
            found.push((local.name, local.level, local.ty.clone()));
        }
    }
    if found.is_empty() {
        return body(ctx);
    }
    let leaves = scope_leaves(ctx, scope);
    cells(ctx, &found, &leaves, origin, body)
}

/// What the target of a write runs before its cell is reached, in order:
/// its indices, and the value its first address is (`lang.md` 2.10). The
/// operators in them are bound in front of the statement.
pub fn target_parts(ctx: &mut Ctx, target: ExprId) -> Vec<ExprId> {
    let mut parts = Vec::new();
    if !is_memory(ctx, target) {
        return parts;
    }
    let mut at = target;
    for _ in 0..crate::path::MAX_PATH {
        let base = match ctx.expr(at) {
            Expr::Deref(base) | Expr::Path { base, .. } => base,
            Expr::Index { base, index } => {
                parts.push(index);
                base
            }
            _ => break,
        };
        if !is_memory(ctx, base) {
            parts.push(base);
            break;
        }
        at = base;
    }
    parts.reverse();
    parts
}

/// The cells of these locals, one inside the other, around what `body`
/// makes.
fn cells(
    ctx: &mut Ctx,
    found: &[(Name, Lvl, Value)],
    leaves: &Rc<[ExprId]>,
    origin: Origin,
    body: Rest<'_>,
) -> Elab<TermId> {
    let Some(((name, level, ty), rest)) = found.split_first() else {
        return body(ctx);
    };
    let builtins = *ctx.cx().signature().builtins();
    let write = builtins.write.ok_or(ElabError::Core(CoreError::BadId))?;
    let here = ctx.locals_len();
    let known = ctx.memory_now().cells.len();
    let made: Elab<_> = (|ctx: &mut Ctx| {
        // The cell has the type of the local with its erased value
        // parameters left out, so `x.ref` is a `Ref` of that some-type, and
        // the cell takes any value of it (`lang.md` 2.10).
        let held = match crate::some::of_type(ctx, ty, origin)? {
            Some(some) => some,
            None => ty.clone(),
        };
        let ty_term = ctx.quote(&held)?;
        let form = Form::Cell(ty_term);
        let cell_ty = form_type(ctx, form)?;
        let form = ctx.cx_mut().store_mut().add_form(form);
        let cell_term = ctx.add(Term::Form(form), origin);
        let cell_ty_term = ctx.quote(&cell_ty)?;
        let cell = ctx.push_bound(None, *name, cell_ty, None);
        // The cell is written with the value of the local, which moves in,
        // packed where the cell leaves parameters out.
        let at = cell_field(ctx, cell, CELL_AT, origin)?;
        let at_ty = ref_of(ctx, held.clone())?;
        let value = var(ctx, *level, origin)?;
        crate::tokens::used(ctx, value, ctx.loc(origin));
        let text = ctx.text_of(*name);
        let floor = ctx.request_floor();
        let wrote = apply_named(
            ctx,
            write,
            &[
                ("at", Entry::Term(at, at_ty)),
                ("value", Entry::Term(value, ty.clone())),
            ],
            origin,
            &format!("the binding of `{text}`"),
        )?;
        crate::tokens::settle_statement(ctx, floor)?;
        let wrote_ty = ctx.quote(&wrote.result)?;
        ctx.push_bound(None, *name, wrote.result.clone(), None);
        ctx.memory().cells.push(CellLocal {
            name: *name,
            value: *level,
            cell,
            ty: held,
            leaves: Rc::clone(leaves),
        });
        let inner = cells(ctx, rest, leaves, origin, body)?;
        let inner = binding(
            ctx,
            *name,
            wrote_ty,
            Written::None,
            wrote.term,
            inner,
            origin,
        );
        Ok(binding(
            ctx,
            *name,
            cell_ty_term,
            Written::None,
            cell_term,
            inner,
            origin,
        ))
    })(ctx);
    ctx.memory().cells.truncate(known);
    ctx.truncate_locals(here);
    made
}

/// One binding around what follows it.
fn binding(
    ctx: &mut Ctx,
    name: Name,
    ty: TermId,
    written: Written,
    value: TermId,
    body: TermId,
    origin: Origin,
) -> TermId {
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name,
        ty,
        written,
        twin_of: None,
        value,
        body,
    });
    ctx.add(Term::Let(id), origin)
}

/// Ends the cell of each local whose scope gives its value at `leaf`, in
/// front of what `body` makes (`lang.md` 2.10): the innermost first. The
/// access is asked whole, with a content that is `.Uninit` or of class `*`
/// (LUS4019, LUS4006), and the end uses it.
pub fn end_cells(ctx: &mut Ctx, leaf: ExprId, body: Rest<'_>) -> Elab<TermId> {
    let ending: Vec<CellLocal> = ctx
        .memory_now()
        .cells
        .iter()
        .rev()
        .filter(|cell| cell.leaves.contains(&leaf))
        .cloned()
        .collect();
    if ending.is_empty() {
        return body(ctx);
    }
    let here = ctx.locals_len();
    let made = ends(ctx, &ending, leaf, body);
    ctx.truncate_locals(here);
    made
}

fn ends(ctx: &mut Ctx, ending: &[CellLocal], leaf: ExprId, body: Rest<'_>) -> Elab<TermId> {
    let Some((cell, rest)) = ending.split_first() else {
        return body(ctx);
    };
    let origin = ctx.origin_of_expr(leaf);
    let loc = ctx.expr_loc(leaf);
    let text = ctx.text_of(cell.name);
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(content), Some(part)) =
        (builtins.access, builtins.content, builtins.part)
    else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let at = cell_field(ctx, cell.cell, CELL_AT, origin)?;
    let at = ctx.eval(at)?;
    // The request: the access at the address of the cell, whatever it holds
    // and whatever its part, which the token found fixes.
    let was = ctx.set_erased(ErasedAs::Argument);
    let made: Elab<_> = (|ctx: &mut Ctx| {
        let held = Value::TypeCon(content, Rc::from(vec![cell.ty.clone()]));
        let (_, held) = ctx.fresh_meta(&held, origin)?;
        let part = applied(ctx, part, Vec::new())?;
        let (_, part) = ctx.fresh_meta(&part, origin)?;
        let asked = applied(
            ctx,
            access,
            vec![cell.ty.clone(), at.clone(), held.clone(), part.clone()],
        )?;
        let (node, stands_for) = ctx.fresh_meta(&asked, origin)?;
        Ok((held, part, asked, node, stands_for))
    })(ctx);
    ctx.set_position(was);
    let (held, part, asked, node, stands_for) = made?;
    let own: Vec<_> = [&held, &part]
        .into_iter()
        .filter_map(|value| match value {
            Value::Flex(meta, _) => Some(*meta),
            _ => None,
        })
        .collect();
    let request = Request {
        name: "access".to_string(),
        callee: Some(format!("{END_OF}{text}")),
        ty: asked,
        stands_for,
        node,
        origin,
        limit: ctx.locals_len(),
        depth: ctx.depth(),
        builds: ctx.builds(),
        within: None,
        own: own.into(),
        fact: false,
    };
    match crate::tokens::ask_last(ctx, &request) {
        Ok(()) => {}
        Err(ElabError::Plain(found)) if found.code == codes::NO_ACCESS_HERE => {
            let went = found
                .message
                .split_once("`access`: ")
                .map(|(_, went)| format!(": {went}"))
                .unwrap_or_default();
            return Err(ElabError::of(
                Diagnostic::new(
                    codes::ACCESS_NOT_WHOLE,
                    loc,
                    format!("the access of `{text}` is not whole at the `}}` of its scope{went}"),
                )
                .with_data("local", Data::str(text)),
            ));
        }
        Err(other) => return Err(other),
    }
    if !is_whole(ctx, &part)? {
        let names = ctx.names();
        let shown = ctx.show(&part, &names);
        return Err(ElabError::of(
            Diagnostic::new(
                codes::ACCESS_NOT_WHOLE,
                loc,
                format!("`{text}` needs part 1 at the `}}` of its scope: {shown} is here"),
            )
            .with_data("local", Data::str(text))
            .with_data("part", Data::str(shown)),
        ));
    }
    if !is_uninit(ctx, &held)? && crate::roles::class_here(ctx, &cell.ty)? != Class4::Many {
        return Err(cannot_die(ctx, loc, &text, &cell.ty, "dropped"));
    }
    let frame = cell_field(ctx, cell.cell, CELL_FRAME, origin)?;
    crate::tokens::used(ctx, frame, loc);
    let form = ctx.cx_mut().store_mut().add_form(Form::End(frame, node));
    let end = ctx.add(Term::Form(form), origin);
    let (unit, _) = crate::block::unit_of(ctx, loc)?;
    let unit_ty = Value::TypeCon(unit, Rc::from(Vec::new()));
    let unit_term = ctx.quote(&unit_ty)?;
    let hidden = ctx.no_name();
    ctx.push_bound(None, hidden, unit_ty, None);
    let inner = ends(ctx, rest, leaf, body)?;
    Ok(binding(
        ctx,
        hidden,
        unit_term,
        Written::None,
        end,
        inner,
        origin,
    ))
}

/// Whether a part is 1, by conversion.
fn is_whole(ctx: &mut Ctx, part: &Value) -> Elab<bool> {
    let whole = lus_core::check::tokens::whole();
    crate::call::converts_as_is(ctx, part, &whole)
}

/// Whether a content is `.Uninit`.
fn is_uninit(ctx: &Ctx, content: &Value) -> Elab<bool> {
    let uninit = ctx.cx().signature().builtins().uninit;
    Ok(matches!(ctx.force(content)?, Value::Ctor(id, _) if Some(id) == uninit))
}

/// What a full content holds: `v` of `.Init(v)`.
fn held_value(ctx: &Ctx, content: &Value) -> Elab<Option<Value>> {
    let init = ctx.cx().signature().builtins().init;
    Ok(match ctx.force(content)? {
        Value::Ctor(id, args) if Some(id) == init => args.get(1).cloned(),
        _ => None,
    })
}

/// LUS4006: a cell that holds a value used once would drop it.
fn cannot_die(ctx: &mut Ctx, loc: Loc, text: &str, ty: &Value, how: &str) -> ElabError {
    let names = ctx.names();
    let shown = ctx.show(ty, &names);
    ElabError::of(
        Diagnostic::new(
            codes::CELL_CANNOT_DIE,
            loc,
            format!("`{text}` holds a `{shown}`: it cannot be {how}"),
        )
        .with_data("cell", Data::str(text))
        .with_data("type", Data::str(shown)),
    )
}

// ---- paths -----------------------------------------------------------------------

/// What a path of the source is, read without elaborating it.
enum Probe {
    /// It names a cell in memory.
    Cell,
    /// It is a value: with what it is and its type, when both are read off
    /// the locals.
    Value(Option<(Value, Value)>),
}

fn probe(ctx: &mut Ctx, expr: ExprId, rec: u32) -> Elab<Probe> {
    if rec >= crate::path::MAX_PATH {
        return Ok(Probe::Value(None));
    }
    if let Some((level, ty)) = ctx.bound_part(expr) {
        return Ok(Probe::Value(Some((Value::var(level), ty))));
    }
    let next = rec.saturating_add(1);
    Ok(match ctx.expr(expr) {
        Expr::Name(name) => {
            if cell_of_name(ctx, expr).is_some() {
                return Ok(Probe::Cell);
            }
            let local = ctx
                .lookup_local(name.sym)
                .and_then(|at| ctx.local(at))
                .cloned();
            match local {
                Some(local) => match &local.kind {
                    LocalKind::Bound => Probe::Value(Some((Value::var(local.level), local.ty))),
                    LocalKind::Defined(value) => Probe::Value(Some((value.clone(), local.ty))),
                    _ => Probe::Value(None),
                },
                None => Probe::Value(None),
            }
        }
        Expr::Deref(_) => Probe::Cell,
        Expr::Index { base, .. } => match probe(ctx, base, next)? {
            Probe::Cell => Probe::Cell,
            Probe::Value(Some((_, ty))) if pointee(ctx, &ty)?.is_some() => Probe::Cell,
            _ => Probe::Value(None),
        },
        Expr::Path { base, field } => {
            if crate::names::module_of(ctx, base)?.is_some() {
                return Ok(Probe::Value(None));
            }
            match probe(ctx, base, next)? {
                Probe::Cell => Probe::Cell,
                Probe::Value(Some((value, ty))) => {
                    if pointee(ctx, &ty)?.is_some() {
                        return Ok(Probe::Cell);
                    }
                    // On a some-type a step that names no parameter left
                    // out goes through to the value (`lang.md` 2.3).
                    let wanted = ctx.name(field.sym);
                    let (value, ty) = match crate::some::inner(ctx, &ty, &value)? {
                        Some(inner)
                            if inner.name != wanted
                                && !crate::some::left_out(ctx, &ty)?.contains(&wanted) =>
                        {
                            (
                                lus_core::eval::project(ctx.cx(), value, inner.number, inner.name)?,
                                inner.ty,
                            )
                        }
                        _ => (value, ty),
                    };
                    match crate::path::field_by_name(ctx, &ty, &value, field) {
                        Ok(found) => {
                            let value =
                                lus_core::eval::project(ctx.cx(), value, found.number, found.name)?;
                            Probe::Value(Some((value, found.ty)))
                        }
                        Err(_) => Probe::Value(None),
                    }
                }
                Probe::Value(None) => Probe::Value(None),
            }
        }
        _ => Probe::Value(None),
    })
}

/// Whether a path names a cell in memory: a local with an address, the
/// `.deref` of an address, or a step that goes through a `Ref`
/// (`lang.md` 2.10).
pub fn is_memory(ctx: &mut Ctx, expr: ExprId) -> bool {
    addresses_are_values(ctx) && matches!(probe(ctx, expr, 0), Ok(Probe::Cell))
}

/// A place in memory: the address of its cell, and for an element of an
/// array the address of the array and the index.
#[derive(Clone)]
struct Place {
    /// The address: of the cell, or of the array when `index` is there.
    at: TermId,
    /// The type of that address.
    at_ty: Value,
    /// The type of the cell.
    cell: Value,
    /// The index of the cell in the array at `at`.
    index: Option<TermId>,
    /// The path, as a message writes it.
    text: String,
}

/// What takes what a step of a path made, and gives the term of the rest.
type Then<'a, T> = &'a mut dyn FnMut(&mut Ctx, T) -> Elab<TermId>;

/// Where a path stands: in front of a statement, where a read is bound,
/// with the type of what follows; or where nothing is bound, and then only
/// an address is computed.
type Front<'a> = Option<&'a Value>;

/// LUS9001 for a read that no statement binds.
fn no_statement(ctx: &Ctx, origin: Origin, text: &str) -> ElabError {
    ElabError::not_built_yet(
        ctx.loc(origin),
        &format!(
            "a read of `{text}` through its address where no statement stands in front of it: keep the value in a variable first"
        ),
    )
}

/// The place a path names, given to `then`. Each read on the way, of an
/// address held in memory, is bound in front of what `then` makes.
fn with_place(
    ctx: &mut Ctx,
    expr: ExprId,
    front: Front<'_>,
    then: Then<'_, Place>,
) -> Elab<TermId> {
    let origin = ctx.origin_of_expr(expr);
    let text = crate::places::text_of(ctx, expr);
    match ctx.expr(expr) {
        Expr::Name(_) => {
            let Some(cell) = cell_of_name(ctx, expr) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            let at = cell_field(ctx, cell.cell, CELL_AT, origin)?;
            let at_ty = ref_of(ctx, cell.ty.clone())?;
            then(
                ctx,
                Place {
                    at,
                    at_ty,
                    cell: cell.ty,
                    index: None,
                    text,
                },
            )
        }
        Expr::Deref(base) => with_value(ctx, base, front, &mut |ctx, (at, at_ty)| {
            let Some(cell) = pointee(ctx, &at_ty)? else {
                return Err(points_to_nothing(ctx, base, expr, &at_ty));
            };
            then(
                ctx,
                Place {
                    at,
                    at_ty,
                    cell,
                    index: None,
                    text: text.clone(),
                },
            )
        }),
        Expr::Path { base, field } => {
            if let Expr::Deref(pointer) = ctx.expr(base) {
                let path = crate::places::text_of(ctx, pointer);
                let name = ctx.text(field.sym).to_string();
                let span = crate::path::deref_span(
                    ctx.ast()
                        .map_or(lus_diag::span::Span::empty(0), |ast| ast.expr_span(base)),
                );
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::NO_SUCH_FIELD,
                        ctx.loc_of_span(span),
                        format!("write `{path}.{name}`: the step goes through the address"),
                    )
                    .with_data("name", Data::str("deref")),
                ));
            }
            with_base(ctx, base, front, &mut |ctx, place| {
                materialized(ctx, place, origin, front, &mut |ctx, place| {
                    let stand_in = Value::var(Lvl(u32::MAX));
                    // The cell of a some-type is the cell of its value: its
                    // fields are those of the value, and the core numbers
                    // them so (`lang.md` 2.10).
                    let record = match crate::some::inner(ctx, &place.cell, &stand_in)? {
                        Some(inner) => inner.ty,
                        None => place.cell.clone(),
                    };
                    let found = crate::path::field_by_name(ctx, &record, &stand_in, field)?;
                    let depth = ctx.depth();
                    let cell = lus_core::check::tokens::cell_type(
                        ctx.cx_mut(),
                        depth,
                        &place.cell,
                        found.number,
                        0,
                    )?
                    .ok_or(ElabError::Core(CoreError::Malformed))?;
                    let form = Form::Field(place.at, found.number, found.name);
                    let form = ctx.cx_mut().store_mut().add_form(form);
                    let at = ctx.add(Term::Form(form), origin);
                    let at_ty = ref_of(ctx, cell.clone())?;
                    then(
                        ctx,
                        Place {
                            at,
                            at_ty,
                            cell,
                            index: None,
                            text: text.clone(),
                        },
                    )
                })
            })
        }
        Expr::Index { base, index } => with_base(ctx, base, front, &mut |ctx, place| {
            materialized(ctx, place, origin, front, &mut |ctx, place| {
                let Value::Array(parts) = ctx.force(&place.cell)? else {
                    let names = ctx.names();
                    let shown = ctx.show(&place.cell, &names);
                    return Err(ElabError::of(
                        Diagnostic::new(
                            codes::NO_SUCH_FIELD,
                            ctx.expr_loc(expr),
                            format!("this value has no cells to index: its type is `{shown}`"),
                        )
                        .with_data("type", Data::str(shown)),
                    ));
                };
                let word = u64_type(ctx)?;
                let number = check(ctx, index, &word)?;
                then(
                    ctx,
                    Place {
                        at: place.at,
                        at_ty: place.at_ty,
                        cell: parts.0.clone(),
                        index: Some(number),
                        text: text.clone(),
                    },
                )
            })
        }),
        _ => Err(ElabError::Core(CoreError::BadId)),
    }
}

/// LUS2011: `.deref` on what is no address.
fn points_to_nothing(ctx: &mut Ctx, base: ExprId, deref: ExprId, ty: &Value) -> ElabError {
    let span = crate::path::deref_span(
        ctx.ast()
            .map_or(lus_diag::span::Span::empty(0), |ast| ast.expr_span(deref)),
    );
    let path = crate::places::text_of(ctx, base);
    let names = ctx.names();
    let shown = ctx.show(ty, &names);
    ElabError::of(
        Diagnostic::new(
            codes::NO_SUCH_FIELD,
            ctx.loc_of_span(span),
            format!("`{path}` points to nothing: its type is `{shown}`"),
        )
        .with_data("name", Data::str("deref"))
        .with_data("type", Data::str(shown)),
    )
}

/// The value of an expression: a read when it names a cell in memory, and
/// the expression as it is otherwise.
fn with_value(
    ctx: &mut Ctx,
    expr: ExprId,
    front: Front<'_>,
    then: Then<'_, (TermId, Value)>,
) -> Elab<TermId> {
    if !is_memory(ctx, expr) {
        let made = infer(ctx, expr)?;
        return then(ctx, made);
    }
    let origin = ctx.origin_of_expr(expr);
    with_place(ctx, expr, front, &mut |ctx, place| {
        with_read(ctx, place, origin, front, &mut |ctx, (level, ty)| {
            let term = var(ctx, level, origin)?;
            then(ctx, (term, ty))
        })
    })
}

/// The place the base of a step names: the cell a `Ref` points to, at any
/// depth. A `Ref` held in memory is read on the way (`lang.md` 2.10).
fn with_base(ctx: &mut Ctx, base: ExprId, front: Front<'_>, then: Then<'_, Place>) -> Elab<TermId> {
    let origin = ctx.origin_of_expr(base);
    if is_memory(ctx, base) {
        return with_place(ctx, base, front, &mut |ctx, place| {
            through(ctx, place, origin, front, &mut *then)
        });
    }
    let text = crate::places::text_of(ctx, base);
    let (at, at_ty) = infer(ctx, base)?;
    let Some(cell) = pointee(ctx, &at_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let place = Place {
        at,
        at_ty,
        cell,
        index: None,
        text,
    };
    through(ctx, place, origin, front, then)
}

/// A place whose cell holds an address is gone through: the address is
/// read, and the place is the cell it points to.
fn through(
    ctx: &mut Ctx,
    place: Place,
    origin: Origin,
    front: Front<'_>,
    then: Then<'_, Place>,
) -> Elab<TermId> {
    // The cell of a field whose type names other fields holds the address
    // with those fields in front of it, a some-type (`lang.md` 2.10).
    let stand_in = Value::var(Lvl(u32::MAX));
    let held = match crate::some::inner(ctx, &place.cell, &stand_in)? {
        Some(inner) => inner.ty,
        None => place.cell.clone(),
    };
    if pointee(ctx, &held)?.is_none() {
        return then(ctx, place);
    }
    let text = place.text.clone();
    with_read(ctx, place, origin, front, &mut |ctx, (level, ty)| {
        let got = var(ctx, level, origin)?;
        let (at, at_ty) = match crate::some::inner(ctx, &ty, &Value::var(level))? {
            Some(inner) => (
                ctx.add(Term::Proj(got, inner.number, inner.name), origin),
                inner.ty,
            ),
            None => (got, ty),
        };
        let Some(cell) = pointee(ctx, &at_ty)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let place = Place {
            at,
            at_ty,
            cell: cell.clone(),
            index: None,
            text: text.clone(),
        };
        through(ctx, place, origin, front, &mut *then)
    })
}

/// A place with an address of its own: an element of an array is given the
/// address `index` of `memory.lus` makes, bound in front with the equation
/// it gives (`lang.md` 2.10).
fn materialized(
    ctx: &mut Ctx,
    place: Place,
    origin: Origin,
    front: Front<'_>,
    then: Then<'_, Place>,
) -> Elab<TermId> {
    let Some(number) = place.index else {
        return then(ctx, place);
    };
    let Some(expected) = front else {
        return Err(ElabError::not_built_yet(
            ctx.loc(origin),
            "the address of an element where no statement stands in front of it",
        ));
    };
    let index = ctx
        .cx()
        .signature()
        .builtins()
        .index
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let word = u64_type(ctx)?;
    let floor = ctx.request_floor();
    let made = apply_named(
        ctx,
        index,
        &[
            ("at", Entry::Term(place.at, place.at_ty.clone())),
            ("i", Entry::Term(number, word)),
        ],
        origin,
        "index",
    )?;
    crate::tokens::settle_statement(ctx, floor)?;
    let name = ctx.made_name(&format!("{}.ref", place.text));
    let at_ty = ref_of(ctx, place.cell.clone())?;
    with_tuple(
        ctx,
        (made.term, made.result),
        name,
        origin,
        expected,
        &mut |ctx, levels| {
            let Some(level) = levels.first().copied() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let at = var(ctx, level, origin)?;
            then(
                ctx,
                Place {
                    at,
                    at_ty: at_ty.clone(),
                    cell: place.cell.clone(),
                    index: None,
                    text: place.text.clone(),
                },
            )
        },
    )
}

/// Binds what a call gives, a tuple, in front of what `then` makes, and
/// takes it apart: each field is a local of its own, so a token among them
/// is in scope with no name and a fact is a hypothesis (`lang.md` 2.7).
/// `expected` is the type of what follows.
fn with_tuple(
    ctx: &mut Ctx,
    (value, ty): (TermId, Value),
    name: Name,
    origin: Origin,
    expected: &Value,
    then: Then<'_, Vec<Lvl>>,
) -> Elab<TermId> {
    let here = ctx.locals_len();
    let made: Elab<_> = (|ctx: &mut Ctx| {
        let at = ctx.loc(origin);
        let ty_term = ctx.quote(&ty)?;
        let bound = ctx.push_bound(None, name, ty.clone(), None);
        let scrutinee = var(ctx, bound, origin)?;
        // The motive stands under one binder, the tuple, and says nothing
        // about it.
        let motive_name = ctx.no_name();
        let before = ctx.locals_len();
        ctx.push_bound(None, motive_name, ty.clone(), None);
        let motive = ctx.quote(expected);
        ctx.truncate_locals(before);
        let motive = motive?;
        let Value::TupleTy(fields, _) = ctx.force(&ty)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let list = ctx
            .cx()
            .store()
            .telescope(fields.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        // The fields are the tuple from here on: it is taken apart.
        crate::tokens::taken_apart(ctx, bound, &[], at);
        let text = ctx.text_of(name);
        let mut env = fields.env.clone();
        let mut names = Vec::with_capacity(list.len());
        let mut values = Vec::with_capacity(list.len());
        let mut levels = Vec::with_capacity(list.len());
        for binder in &list {
            let field_ty = ctx.eval_in(&env, binder.ty)?;
            let field = ctx.text_of(binder.name);
            let field_name = ctx.made_name(&format!("{text}.{field}"));
            let level = ctx.push_bound(None, field_name, field_ty, Some(binder.mark_shim()));
            ctx.set_anonymous(Anonymous::Operator {
                field: binder.name,
                at,
            });
            env = env.push(Value::var(level));
            values.push(Value::var(level));
            names.push(field_name);
            levels.push(level);
        }
        let hypotheses = match ctx.cx().signature().builtins().eq {
            Some(eq) => {
                let tuple = Value::Tuple(Lazy::ready(ty.clone()), values.into());
                let args = vec![ty.clone(), Value::var(bound), tuple];
                let equation = Value::TypeCon(eq, args.into());
                let term = ctx.quote(&equation)?;
                let hidden = ctx.no_name();
                ctx.push_bound(None, hidden, equation, Some(Mark::Erased));
                vec![Binder::new(hidden, term, Written::Ghost, false)]
            }
            None => Vec::new(),
        };
        facts(ctx);
        let rest = then(ctx, levels)?;
        let names = ctx.cx_mut().store_mut().add_names(&names);
        let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
        let branches = ctx.cx_mut().store_mut().add_branches(&[BranchData {
            ctor: None,
            names,
            hypotheses,
            body: rest,
        }]);
        let id = ctx.cx_mut().store_mut().add_match(MatchData {
            scrutinee,
            type_con: None,
            motive_name,
            motive,
            branches,
            default: None,
        });
        let taken = ctx.add(Term::Match(id), origin);
        Ok(binding(
            ctx,
            name,
            ty_term,
            Written::None,
            value,
            taken,
            origin,
        ))
    })(ctx);
    ctx.truncate_locals(here);
    made
}

// ---- reads and writes --------------------------------------------------------------

/// A read of a place, bound in front of what `then` makes, which is given
/// the local that holds the value and its type (`lang.md` 2.10): a call of
/// `read` at a type of class `*` and of `move_out` at any other, and of
/// their forms at an index. The access is a request of that call.
///
/// The equation the read gives is taken apart where the value is bound, so
/// the value is the content read, by conversion.
fn with_read(
    ctx: &mut Ctx,
    place: Place,
    origin: Origin,
    front: Front<'_>,
    then: Then<'_, (Lvl, Value)>,
) -> Elab<TermId> {
    let Some(expected) = front else {
        return Err(no_statement(ctx, origin, &place.text));
    };
    let builtins = *ctx.cx().signature().builtins();
    let copies = crate::roles::class_here(ctx, &place.cell)? == Class4::Many;
    let (global, name) = match (copies, place.index.is_some()) {
        (true, false) => (builtins.read, "read"),
        (false, false) => (builtins.move_out, "move_out"),
        (true, true) => (builtins.read_at, "read_at"),
        (false, true) => (builtins.move_out_at, "move_out_at"),
    };
    let global = global.ok_or(ElabError::Core(CoreError::BadId))?;
    let mut entries = vec![("at", Entry::Term(place.at, place.at_ty.clone()))];
    if let Some(number) = place.index {
        entries.push(("i", Entry::Term(number, u64_type(ctx)?)));
    }
    let floor = ctx.request_floor();
    let made = apply_named(ctx, global, &entries, origin, name)?;
    crate::tokens::settle_statement(ctx, floor)?;
    full(ctx, &made, &place.text, origin)?;
    let loc = ctx.loc(origin);
    let bound = ctx.made_name(&place.text);
    let cell = place.cell.clone();
    let text = place.text.clone();
    with_tuple(
        ctx,
        (made.term, made.result),
        bound,
        origin,
        expected,
        &mut |ctx, levels| {
            let [got, same, access] = levels.as_slice() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            if !copies {
                ctx.memory().moved.push((*access, loc));
            }
            let (got, same) = (*got, *same);
            knowing(ctx, same, &text, origin, expected, &mut |ctx| {
                then(ctx, (got, cell.clone()))
            })
        },
    )
}

/// The proof that the cell a read asks is full, which the steps of the
/// contents decide where the read stands (`lang.md` 3.1). A cell that is
/// `.Uninit`, or that nothing says holds a value, is LUS4005.
fn full(ctx: &mut Ctx, made: &Applied, text: &str, origin: Origin) -> Elab<()> {
    let Some((unknown, goal)) = made.argument(ctx, "full") else {
        return Ok(());
    };
    // A content that is `.Init(v)` is full by its one constructor.
    if let Value::TypeCon(_, args) = ctx.force(&goal)?
        && let [cell, content] = args.as_ref()
        && let Some(value) = held_value(ctx, content)?
        && let Some(full_of) = ctx.cx().signature().builtins().full_of
    {
        let proof = Value::Ctor(full_of, Rc::from(vec![cell.clone(), value]));
        return ctx.unify(origin, &proof, &unknown);
    }
    let names = lus_decide::cells::ContentNames::from_builtins(ctx.cx().signature().builtins());
    let proof = match names {
        Some(names) => {
            let facts = crate::places::facts_in_scope(ctx)?;
            let mut locals = ctx.scope_locals();
            let (cx, levels) = ctx.core_mut();
            let mut scope = lus_decide::cells::Scope::new(cx, &names, levels, &mut locals, &facts)?;
            lus_decide::full::decide(cx, &mut scope, &goal)?
        }
        None => None,
    };
    if let Some(proof) = proof {
        let proof = ctx.eval(proof)?;
        return ctx.unify(origin, &proof, &unknown);
    }
    let loc = ctx.loc(origin);
    let empty = match made.argument(ctx, "content") {
        Some((content, _)) => is_uninit(ctx, &content)?,
        None => false,
    };
    // The access that answered says where it was emptied.
    let since = made.argument(ctx, "access").and_then(|(access, _)| {
        let Ok(Value::Rigid(Head::Var(level), _)) = ctx.force(&access) else {
            return None;
        };
        let state = ctx.memory_now();
        state
            .moved
            .iter()
            .find(|(moved, _)| *moved == level)
            .map(|(_, at)| crate::hypotheses::line_of(ctx, *at))
    });
    let message = match (empty, since) {
        (_, Some(line)) => format!("`{text}` is uninit since line {line}, where it was moved"),
        (true, None) => format!("`{text}` is uninit: nothing was written to it"),
        (false, None) => format!("`{text}` is not known to be full"),
    };
    Err(ElabError::of(
        Diagnostic::new(codes::CELL_NOT_FULL, loc, message).with_data("path", Data::str(text)),
    ))
}

/// Reading is knowing (`lang.md` 2.10): the equation a read gives, at the
/// local `same`, is taken apart as `.Refl = same;` is, around what `then`
/// makes.
fn knowing(
    ctx: &mut Ctx,
    same: Lvl,
    text: &str,
    origin: Origin,
    expected: &Value,
    then: Rest<'_>,
) -> Elab<TermId> {
    let Some(ty) = ctx.local_at(same).map(|local| local.ty.clone()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let eq = ctx.cx().signature().builtins().eq;
    let refl = match ctx.force(&ty)? {
        Value::TypeCon(id, _) if Some(id) == eq => {
            ctx.cx()
                .signature()
                .type_con(id)
                .and_then(|decl| match decl.ctors.as_slice() {
                    [only] => Some(*only),
                    _ => None,
                })
        }
        _ => None,
    };
    let Some(refl) = refl else {
        return then(ctx);
    };
    let term = var(ctx, same, origin)?;
    crate::matching::open_token(ctx, (term, &ty, text), refl, origin, expected, then)
}

/// `mut path = e;` where the path names a cell in memory (`lang.md` 2.10):
/// a call of `write` over `.Uninit` and of `set` over a content of class
/// `*`, and of their forms at an index, bound around the rest of the block.
/// A write over a full content of class `1` would drop it (LUS4006). `None`
/// when the target is no cell in memory.
pub fn write_statement(
    ctx: &mut Ctx,
    target: ExprId,
    value: ExprId,
    origin: Origin,
    expected: &Value,
    rest: Rest<'_>,
) -> Elab<Option<TermId>> {
    if !is_memory(ctx, target) {
        return Ok(None);
    }
    let builtins = *ctx.cx().signature().builtins();
    let access = builtins.access.ok_or(ElabError::Core(CoreError::BadId))?;
    with_place(ctx, target, Some(expected), &mut |ctx, place| {
        let copies = crate::roles::class_here(ctx, &place.cell)? == Class4::Many;
        let (global, name) = match (copies, place.index.is_some()) {
            (true, true) => (builtins.set_at, "set_at"),
            (false, true) => (builtins.write_at, "write_at"),
            (_, false) => {
                // What the access in scope says the cell holds chooses the
                // call: `write` over `.Uninit`, `set` over a content of
                // class `*`.
                let at = ctx.eval(place.at)?;
                let held = match crate::tokens::token_at(ctx, access, &at, origin)? {
                    Some(held) => arguments_of(ctx, &held, access, 4)?,
                    None => None,
                };
                let content = held.and_then(|args| args.get(2).cloned());
                let empty = match &content {
                    Some(content) => is_uninit(ctx, content)?,
                    None => !copies,
                };
                let full = match &content {
                    Some(content) => held_value(ctx, content)?.is_some(),
                    None => false,
                };
                if full && !copies {
                    let loc = ctx.expr_loc(target);
                    return Err(cannot_die(ctx, loc, &place.text, &place.cell, "dropped"));
                }
                match empty {
                    true => (builtins.write, "write"),
                    false => (builtins.set, "set"),
                }
            }
        };
        let global = global.ok_or(ElabError::Core(CoreError::BadId))?;
        let mut entries = vec![("at", Entry::Term(place.at, place.at_ty.clone()))];
        if let Some(number) = place.index {
            entries.push(("i", Entry::Term(number, u64_type(ctx)?)));
        }
        entries.push(("value", Entry::Expr(value)));
        let floor = ctx.request_floor();
        let made = apply_named(ctx, global, &entries, origin, name)?;
        crate::tokens::settle_statement(ctx, floor)?;
        let here = ctx.locals_len();
        let bound = ctx.made_name(&place.text);
        let ty = ctx.quote(&made.result)?;
        ctx.push_bound(None, bound, made.result.clone(), None);
        facts(ctx);
        let body = rest(ctx);
        ctx.truncate_locals(here);
        Ok(binding(
            ctx,
            bound,
            ty,
            Written::None,
            made.term,
            body?,
            origin,
        ))
    })
    .map(Some)
}

/// Whether `mut x = e;` writes the cell of a local with an address, and so
/// is no rebinding (`lang.md` 2.10).
pub fn writes_a_cell(ctx: &Ctx, target: ExprId) -> bool {
    cell_of_name(ctx, target).is_some()
}

// ---- what the hoist points bind ------------------------------------------------------

/// Whether a hoist point binds this expression in front of its statement as
/// a form of memory: a read through an address, an address that a call or a
/// read makes, or a string literal with its `Frozen` (`lang.md` 2.10, 2.11).
pub fn binds(ctx: &mut Ctx, expr: ExprId) -> bool {
    if !addresses_are_values(ctx) {
        return false;
    }
    match ctx.expr(expr) {
        Expr::Str(_) => ctx.cx().signature().builtins().frozen.is_some(),
        Expr::AddressOf(inner) => {
            !matches!(ctx.expr(inner), Expr::Name(_)) && is_memory(ctx, inner)
        }
        Expr::Name(_) | Expr::Path { .. } | Expr::Deref(_) | Expr::Index { .. } => {
            is_memory(ctx, expr)
        }
        _ => false,
    }
}

/// Binds a form of memory in front of what `rest` makes, and says which
/// local holds its value (`lang.md` 2.10). `expected` is the type of what
/// follows.
pub fn bind(ctx: &mut Ctx, expr: ExprId, expected: &Value, rest: Rest<'_>) -> Elab<TermId> {
    let origin = ctx.origin_of_expr(expr);
    match ctx.expr(expr) {
        Expr::Str(_) => frozen_literal(ctx, expr, rest),
        Expr::AddressOf(inner) => with_place(ctx, inner, Some(expected), &mut |ctx, place| {
            materialized(ctx, place, origin, Some(expected), &mut |ctx, place| {
                let here = ctx.locals_len();
                let name = ctx.made_name(&format!("{}.ref", place.text));
                let value = ctx.eval(place.at)?;
                let ty = ctx.quote(&place.at_ty)?;
                let level = ctx.push_defined(None, name, place.at_ty.clone(), value);
                ctx.set_bound_part(expr, Some((level, place.at_ty.clone())));
                let body = rest(ctx);
                ctx.truncate_locals(here);
                Ok(binding(
                    ctx,
                    name,
                    ty,
                    Written::None,
                    place.at,
                    body?,
                    origin,
                ))
            })
        }),
        _ => with_place(ctx, expr, Some(expected), &mut |ctx, place| {
            let text = place.text.clone();
            with_read(
                ctx,
                place,
                origin,
                Some(expected),
                &mut |ctx, (level, ty)| {
                    // A local read by its name is the value its cell holds:
                    // where the type of the cell leaves parameters out, the
                    // value of that some-type (`lang.md` 2.10).
                    let unpacked = match cell_of_name(ctx, expr) {
                        Some(_) => crate::some::inner(ctx, &ty, &Value::var(level))?,
                        None => None,
                    };
                    let Some(inner) = unpacked else {
                        ctx.set_bound_part(expr, Some((level, ty)));
                        return rest(ctx);
                    };
                    let got = var(ctx, level, origin)?;
                    let value = ctx.add(Term::Proj(got, inner.number, inner.name), origin);
                    let ty_term = ctx.quote(&inner.ty)?;
                    let here = ctx.locals_len();
                    let name = ctx.made_name(&text);
                    let held = ctx.eval(value)?;
                    let bound = ctx.push_defined(None, name, inner.ty.clone(), held);
                    ctx.set_bound_part(expr, Some((bound, inner.ty.clone())));
                    let body = rest(ctx);
                    ctx.truncate_locals(here);
                    Ok(binding(
                        ctx,
                        name,
                        ty_term,
                        Written::None,
                        value,
                        body?,
                        origin,
                    ))
                },
            )
        }),
    }
}

/// A string literal has `Frozen(literal, bytes)` (`lang.md` 2.11): the fact
/// is bound in front of the statement the literal stands in, where the
/// search reads it.
fn frozen_literal(ctx: &mut Ctx, expr: ExprId, rest: Rest<'_>) -> Elab<TermId> {
    let origin = ctx.origin_of_expr(expr);
    let Some(id) = crate::operator::literal(ctx, expr) else {
        return rest(ctx);
    };
    let form = Form::Frozen(id);
    let ty = form_type(ctx, form)?;
    let form = ctx.cx_mut().store_mut().add_form(form);
    let term = ctx.add(Term::Form(form), origin);
    let value = ctx.eval(term)?;
    let ty_term = ctx.quote(&ty)?;
    let here = ctx.locals_len();
    let name = ctx.no_name();
    let was = ctx.set_erased(ErasedAs::Binding);
    ctx.push_defined(None, name, ty, value);
    ctx.set_position(was);
    ctx.set_anonymous(Anonymous::Statement(ctx.expr_loc(expr)));
    let body = rest(ctx);
    ctx.truncate_locals(here);
    Ok(binding(
        ctx,
        name,
        ty_term,
        Written::Ghost,
        term,
        body?,
        origin,
    ))
}

// ---- where nothing is bound ------------------------------------------------------------

/// `place.ref` (`lang.md` 2.10): the address of a place. `.ref` of what is
/// no place is LUS2038.
pub fn address(ctx: &mut Ctx, expr: ExprId, inner: ExprId) -> Elab<(TermId, Value)> {
    let loc = ctx.expr_loc(expr);
    if !addresses_are_values(ctx) {
        return Err(ElabError::not_built_yet(loc, "the step `.ref`"));
    }
    let is_path = matches!(
        ctx.expr(inner),
        Expr::Name(_) | Expr::Path { .. } | Expr::Index { .. } | Expr::Deref(_)
    );
    if !is_path {
        return Err(ElabError::of(
            Diagnostic::new(
                codes::REF_OF_NO_PLACE,
                loc,
                "this is no place, so it has no address: keep the value in a variable first",
            )
            .with_data("what", Data::str("a value")),
        ));
    }
    if !is_memory(ctx, inner) {
        let text = crate::places::text_of(ctx, inner);
        // A local of the program whose `.ref` is taken is a cell from its
        // binding. One that is none is held at `0`, or is bound where no
        // cell is made for it.
        let in_program = match root_of(ctx, inner) {
            Some((sym, _)) => ctx
                .lookup_local(sym)
                .and_then(|at| ctx.local(at))
                .is_some_and(|local| local.in_program),
            None => false,
        };
        if in_program {
            return Err(ElabError::not_built_yet(
                loc,
                "the address of a local that a branch of a `match` or a lambda binds",
            ));
        }
        return Err(ElabError::of(
            Diagnostic::new(
                codes::REF_OF_NO_PLACE,
                loc,
                format!("`{text}` is no place, so it has no address: a place is a variable held at `1` or `*`, a field or an element of a place, or the `.deref` of an address"),
            )
            .with_data("what", Data::str(text)),
        ));
    }
    let mut found = None;
    let term = with_place(ctx, inner, None, &mut |ctx, place| {
        if place.index.is_some() {
            return Err(ElabError::not_built_yet(
                ctx.expr_loc(expr),
                "the address of an element where no statement stands in front of it",
            ));
        }
        found = Some(place.at_ty.clone());
        Ok(place.at)
    })?;
    let ty = found.ok_or(ElabError::Core(CoreError::Malformed))?;
    Ok((term, ty))
}

/// A path that names a cell in memory, where no hoist point bound its read.
/// In an erased position a local with an address is the content of its
/// cell, and a path goes through no `Ref` (`lang.md` 2.10). `None` for a
/// path that names no cell, and for one that the rules of a value read.
pub fn read(ctx: &mut Ctx, expr: ExprId) -> Elab<Option<(TermId, Value)>> {
    if !is_memory(ctx, expr) {
        return Ok(None);
    }
    let origin = ctx.origin_of_expr(expr);
    let text = crate::places::text_of(ctx, expr);
    if ctx.position() != Position::Erased {
        return Err(no_statement(ctx, origin, &text));
    }
    if let Some(cell) = cell_of_name(ctx, expr) {
        return erased_content(ctx, &cell, origin).map(Some);
    }
    // A projection of the content of a local with an address is read as a
    // path on a value is.
    if root_is_a_cell(ctx, expr) {
        return Ok(None);
    }
    Err(ElabError::of(
        Diagnostic::new(
            codes::NO_SUCH_FIELD,
            ctx.expr_loc(expr),
            format!("`{text}` goes through an address, which says nothing of what its cell holds: in an erased position the content is named through the access"),
        )
        .with_data("name", Data::str(text)),
    ))
}

/// Whether a path is fields of a local with an address and nothing else.
fn root_is_a_cell(ctx: &Ctx, expr: ExprId) -> bool {
    let mut at = expr;
    for _ in 0..crate::path::MAX_PATH {
        match ctx.expr(at) {
            Expr::Name(_) => return cell_of_name(ctx, at).is_some(),
            Expr::Path { base, .. } => at = base,
            _ => return false,
        }
    }
    false
}

/// The local at this level read by its name, when it has an address and no
/// hoist point bound the read: its content in an erased position.
pub fn name_read(ctx: &mut Ctx, origin: Origin, level: Lvl) -> Elab<Option<(TermId, Value)>> {
    let Some(cell) = cell_at(ctx, level) else {
        return Ok(None);
    };
    if ctx.position() != Position::Erased {
        let text = ctx.text_of(cell.name);
        return Err(no_statement(ctx, origin, &text));
    }
    erased_content(ctx, &cell, origin).map(Some)
}

/// The content of the cell of a local, where it is only mentioned: what the
/// access in scope says it holds (`lang.md` 2.10).
fn erased_content(ctx: &mut Ctx, cell: &CellLocal, origin: Origin) -> Elab<(TermId, Value)> {
    let access = ctx
        .cx()
        .signature()
        .builtins()
        .access
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let at = cell_field(ctx, cell.cell, CELL_AT, origin)?;
    let at = ctx.eval(at)?;
    let text = ctx.text_of(cell.name);
    let loc = ctx.loc(origin);
    let held = match crate::tokens::token_at(ctx, access, &at, origin)? {
        Some(held) => arguments_of(ctx, &held, access, 4)?,
        None => None,
    };
    let Some(content) = held.and_then(|args| args.get(2).cloned()) else {
        return Err(ElabError::of(
            Diagnostic::new(
                codes::NO_ACCESS_HERE,
                loc,
                format!("there is no access to `{text}` here, so nothing says what it holds"),
            )
            .with_data("binder", Data::str(text)),
        ));
    };
    match held_value(ctx, &content)? {
        // The local is the value its cell holds: where the type of the cell
        // leaves parameters out, the value of that some-type.
        Some(value) => match crate::some::inner(ctx, &cell.ty, &value)? {
            Some(inner) => {
                let value = lus_core::eval::project(ctx.cx(), value, inner.number, inner.name)?;
                Ok((ctx.quote(&value)?, inner.ty))
            }
            None => Ok((ctx.quote(&value)?, cell.ty.clone())),
        },
        None => Err(ElabError::of(
            Diagnostic::new(
                codes::CELL_NOT_FULL,
                loc,
                format!("`{text}` is not known to be full"),
            )
            .with_data("path", Data::str(text)),
        )),
    }
}

// ---- the search meets addresses --------------------------------------------------------

/// Whether two arguments of a request and of a candidate are the same,
/// beyond conversion.
pub enum Same {
    /// The goal `Eq` of the two is proved: the token is cast along the
    /// proof.
    Proved(TermId),
    /// They are proved apart.
    Apart,
    /// Neither is proved: what the checker has to say of it.
    NotKnown(Doubt),
    /// One of them still mentions an unknown.
    Waits,
}

/// Two addresses that are neither proved the same nor proved apart.
#[derive(Clone)]
pub struct Doubt {
    /// The address of the candidate.
    pub held: String,
    /// The address that is asked.
    pub asked: String,
    /// The counterexample, as the arithmetic of `lang.md` 3.1 writes it.
    pub counterexample: Option<String>,
}

/// Whether an address that is asked is the address of a candidate, where
/// conversion does not say (`lang.md` 4.6): the goal `Eq` of the two is
/// asked where the statement stands, and then that they are apart. `ty` is
/// their type, a `Ref`.
pub fn same_address(
    ctx: &mut Ctx,
    asked: &Value,
    held: &Value,
    ty: &Value,
    origin: Origin,
) -> Elab<Same> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(eq) = builtins.eq else {
        return Ok(Same::Apart);
    };
    let goal = Value::TypeCon(eq, Rc::from(vec![ty.clone(), held.clone(), asked.clone()]));
    let failed = match ctx.ask(&goal, origin)? {
        Asked::Proved(proof) => return Ok(Same::Proved(proof)),
        Asked::Waits(_) => return Ok(Same::Waits),
        Asked::Refuted(failed) => failed,
    };
    if let Some(not) = builtins.not {
        let apart = applied(ctx, not, vec![goal])?;
        if let Asked::Proved(_) = ctx.ask(&apart, origin)? {
            return Ok(Same::Apart);
        }
    }
    // The arithmetic of `lang.md` 3.1 says how the two may differ: it is
    // asked of the innermost arguments where they do.
    let _ = failed;
    let (inner_held, inner_asked) = innermost(ctx, held, asked, 0)?;
    let counterexample = match type_of_value(ctx, &inner_held) {
        Some(inner) => {
            // Two words are the same when their numbers are.
            let word = matches!(
                ctx.force(&inner)?,
                Value::Rigid(Head::Global(id), ref spine)
                    if Some(id) == builtins.u64_type && spine.is_empty()
            );
            let (inner, inner_held, inner_asked) = match (word, builtins.nat_of_u64, builtins.nat) {
                (true, Some(number), Some(nat)) => (
                    Value::TypeCon(nat, Rc::from(Vec::new())),
                    applied(ctx, number, vec![inner_held])?,
                    applied(ctx, number, vec![inner_asked])?,
                ),
                _ => (inner, inner_held, inner_asked),
            };
            let goal = Value::TypeCon(
                eq,
                Rc::from(vec![inner, inner_held.clone(), inner_asked.clone()]),
            );
            match ctx.ask(&goal, origin) {
                Ok(Asked::Refuted(failed)) => {
                    failed.data.iter().find_map(|(name, data)| match data {
                        Data::Map(numbers) if *name == "counterexample" => Some(
                            numbers
                                .iter()
                                .filter_map(|(atom, number)| match number {
                                    Data::Str(number) => Some(format!("`{atom} = {number}`")),
                                    _ => None,
                                })
                                .collect::<Vec<String>>()
                                .join(", "),
                        ),
                        _ => None,
                    })
                }
                _ => None,
            }
        }
        None => None,
    };
    let names = ctx.names();
    Ok(Same::NotKnown(Doubt {
        held: ctx.show(held, &names),
        asked: ctx.show(asked, &names),
        counterexample,
    }))
}

/// The innermost arguments at which two values differ: both are one name of
/// the library applied to as many arguments, of which exactly one pair does
/// not convert, and so on inwards.
fn innermost(ctx: &mut Ctx, one: &Value, other: &Value, rec: u32) -> Elab<(Value, Value)> {
    let whole = (one.clone(), other.clone());
    if rec > 16 {
        return Ok(whole);
    }
    let (
        Value::Rigid(Head::Global(left), left_spine),
        Value::Rigid(Head::Global(right), right_spine),
    ) = (ctx.force(one)?, ctx.force(other)?)
    else {
        return Ok(whole);
    };
    let ([Elim::App(left_args)], [Elim::App(right_args)]) =
        (left_spine.as_slice(), right_spine.as_slice())
    else {
        return Ok(whole);
    };
    if left != right || left_args.len() != right_args.len() {
        return Ok(whole);
    }
    let mut differ = Vec::new();
    for (mine, theirs) in left_args.iter().zip(right_args.iter()) {
        if !crate::call::converts_as_is(ctx, mine, theirs)? {
            differ.push((mine.clone(), theirs.clone()));
        }
    }
    match differ.as_slice() {
        [(mine, theirs)] => innermost(ctx, mine, theirs, rec.saturating_add(1)),
        _ => Ok(whole),
    }
}

/// The type of a value where the checker stands, when the core reads it.
fn type_of_value(ctx: &mut Ctx, value: &Value) -> Option<Value> {
    let term = ctx.quote(value).ok()?;
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    lus_core::check::typing::type_of(cx, levels, &mut locals, term).ok()
}

/// Whether a use of an access gave it back at the same address: a read, a
/// write and a move of the checker do, and so does a pattern that takes
/// apart what holds it. Such a use is not where the access went.
pub fn gives_back(by: Option<&str>) -> bool {
    match by {
        None => true,
        Some(by) => {
            by.starts_with("the binding of")
                || [
                    "read",
                    "read_at",
                    "set",
                    "set_at",
                    "write",
                    "write_at",
                    "move_out",
                    "move_out_at",
                    "forget",
                ]
                .contains(&by)
        }
    }
}

/// LUS4008: no candidate is proved at the address that is asked, and one is
/// not proved apart from it (`lang.md` 4.6).
pub fn not_known(ctx: &Ctx, request: &Request, doubt: &Doubt) -> ElabError {
    let Doubt {
        held,
        asked,
        counterexample,
    } = doubt;
    let message = match counterexample {
        Some(found) => format!("I do not know that `{held}` is `{asked}`: {found}"),
        None => format!("I do not know that `{held}` is `{asked}`"),
    };
    let mut diagnostic = Diagnostic::new(
        codes::INDICES_NEITHER_EQUAL_NOR_APART,
        ctx.loc(request.origin),
        message,
    )
    .with_data("binder", Data::str(&request.name))
    .with_data("asked", Data::str(asked))
    .with_data("held", Data::str(held));
    if let Some(found) = counterexample {
        diagnostic = diagnostic.with_data("counterexample", Data::str(found));
    }
    ElabError::of(diagnostic)
}

/// What stands between a request for an `Access` and the candidate that its
/// address chose (`lang.md` 4.6).
#[derive(Clone)]
pub enum Trouble {
    /// `.Uninit` is asked and the candidate holds a content of class `*`:
    /// the content is forgotten first.
    Forget,
    /// The contents differ: the two, as a message writes them.
    Content(String, String),
    /// Part 1 is asked and less is held: the part that is here.
    NotWhole(String),
    /// A part is asked that is not the part held.
    Part,
}

/// An argument of a request for an `Access` after its address, the content
/// or the part, against the candidate's: the same by conversion, open, or
/// proved equal, and then the token is cast. `None` when it still mentions
/// an unknown.
pub enum Rest4 {
    /// The candidate has it.
    Yes,
    /// It is proved equal: the proof.
    Cast(TermId),
    /// It still mentions an unknown.
    Waits,
    /// It differs.
    Differs,
}

/// Compares one argument that a request fixes with the candidate's, by
/// conversion and then by the goal `Eq` of the two.
pub fn same_by_proof(
    ctx: &mut Ctx,
    asked: &Value,
    held: &Value,
    ty: &Value,
    origin: Origin,
) -> Elab<Rest4> {
    if crate::call::converts_as_is(ctx, asked, held)? {
        return Ok(Rest4::Yes);
    }
    if !crate::equal_types::is_known(ctx, asked)? || !crate::equal_types::is_known(ctx, held)? {
        return Ok(Rest4::Waits);
    }
    let Some(eq) = ctx.cx().signature().builtins().eq else {
        return Ok(Rest4::Differs);
    };
    let goal = Value::TypeCon(eq, Rc::from(vec![ty.clone(), held.clone(), asked.clone()]));
    Ok(match ctx.ask(&goal, origin)? {
        Asked::Proved(proof) => Rest4::Cast(proof),
        Asked::Waits(_) => Rest4::Waits,
        Asked::Refuted(_) => Rest4::Differs,
    })
}

/// What stands between a request and the candidate its address chose, for
/// the content: forgetting where `.Uninit` is asked of a content of class
/// `*`, and LUS3002 with the two contents otherwise.
pub fn content_trouble(ctx: &mut Ctx, cell: &Value, asked: &Value, held: &Value) -> Elab<Trouble> {
    if is_uninit(ctx, asked)?
        && held_value(ctx, held)?.is_some()
        && crate::roles::class_here(ctx, cell)? == Class4::Many
    {
        return Ok(Trouble::Forget);
    }
    let names = ctx.names();
    Ok(Trouble::Content(
        ctx.show(held, &names),
        ctx.show(asked, &names),
    ))
}

/// The same for the part: part 1 that finds less is LUS4019, and any other
/// part is a split.
pub fn part_trouble(ctx: &mut Ctx, asked: &Value, held: &Value) -> Elab<Trouble> {
    if is_whole(ctx, asked)? {
        let names = ctx.names();
        return Ok(Trouble::NotWhole(ctx.show(held, &names)));
    }
    Ok(Trouble::Part)
}

/// A content of class `*` that is forgotten in front of the statement that
/// asks its cell `.Uninit` (`lang.md` 2.10): the token that holds it.
#[derive(Clone)]
pub struct Forgetting {
    /// The local the path of the token starts at.
    pub root: Lvl,
    /// The fields of the path, from the local inwards.
    pub steps: Vec<(u32, Name)>,
    /// The request that asks.
    pub at: Origin,
    /// The error of the request where no statement stands around it.
    pub otherwise: Diagnostic,
}

/// The error of a request whose address chose a candidate that something
/// else keeps from answering.
pub fn in_the_way(
    ctx: &mut Ctx,
    request: &Request,
    (root, steps): (Lvl, &[(u32, Name)]),
    text: &str,
    trouble: &Trouble,
) -> ElabError {
    let loc = ctx.loc(request.origin);
    let name = &request.name;
    match trouble {
        Trouble::Forget => ElabError::Forget(Box::new(Forgetting {
            root,
            steps: steps.to_vec(),
            at: request.origin,
            otherwise: Diagnostic::new(
                codes::NO_ACCESS_HERE,
                loc,
                format!("`{text}` holds a value, and `{name}` asks its cell `.Uninit`"),
            )
            .with_data("binder", Data::str(name)),
        })),
        Trouble::Content(held, asked) => ElabError::of(
            Diagnostic::new(
                codes::EQUALITY_HOLE_FAILS,
                loc,
                format!(
                    "`{name}` asks the cell to hold `{asked}`, and `{text}` says it holds `{held}`"
                ),
            )
            .with_data("left", Data::str(held))
            .with_data("right", Data::str(asked)),
        ),
        Trouble::NotWhole(held) => ElabError::of(
            Diagnostic::new(
                codes::ACCESS_NOT_WHOLE,
                loc,
                format!("`{name}` needs part 1: {held} is here, in `{text}`"),
            )
            .with_data("binder", Data::str(name))
            .with_data("part", Data::str(held)),
        ),
        Trouble::Part => split_by_part(ctx, request),
    }
}

/// Forgets the content of a token in front of what `body` makes: a call of
/// `forget` of `memory.lus`, which takes the access and gives it back empty
/// (`lang.md` 2.10 and 4.6).
pub fn forget(ctx: &mut Ctx, forgetting: &Forgetting, body: Rest<'_>) -> Elab<TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(forget), Some(access)) = (builtins.forget, builtins.access) else {
        return Err(ElabError::of(forgetting.otherwise.clone()));
    };
    let origin = forgetting.at;
    let Some(local) = ctx.local_at(forgetting.root).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let mut term = var(ctx, forgetting.root, origin)?;
    let mut value = Value::var(forgetting.root);
    let mut ty = local.ty.clone();
    for (number, name) in &forgetting.steps {
        let forced = ctx.force(&ty)?;
        let found = crate::path::fields_of(ctx, &forced, &value)?
            .and_then(|fields| fields.into_iter().find(|field| field.number == *number))
            .ok_or(ElabError::Core(CoreError::BadId))?;
        term = ctx.add(Term::Proj(term, *number, *name), origin);
        value = lus_core::eval::project(ctx.cx(), value, *number, *name)?;
        ty = found.ty;
    }
    let Some(args) = arguments_of(ctx, &ty, access, 4)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let [cell, at, content, _] = args.as_slice() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    crate::tokens::used_by(ctx, term, ctx.loc(origin), "forget");
    let mut written = Vec::with_capacity(4);
    for part in [cell, at, content] {
        written.push(ctx.quote(part)?);
    }
    written.push(term);
    let head = ctx.add(Term::Global(forget), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&written);
    let call = ctx.add(Term::App(head, range), origin);
    let result = applied(
        ctx,
        forget,
        vec![cell.clone(), at.clone(), content.clone(), value],
    )?;
    // The result of a declared function is read off its type.
    let result = match ctx.force(&result)? {
        Value::Rigid(..) => {
            let mut locals = ctx.scope_locals();
            let (cx, levels) = ctx.core_mut();
            lus_core::check::typing::type_of(cx, levels, &mut locals, call)?
        }
        other => other,
    };
    let here = ctx.locals_len();
    let name = local.name;
    let result_term = ctx.quote(&result)?;
    ctx.push_bound(None, name, result, None);
    let made = body(ctx);
    ctx.truncate_locals(here);
    Ok(binding(
        ctx,
        name,
        result_term,
        Written::None,
        call,
        made?,
        origin,
    ))
}

// ---- what the search does not do yet ---------------------------------------------------
//
// Each of the following is one thing the checker does to the tokens in scope
// to answer a request (`lang.md` 4.6), with the one place it is done from.
// None is built: a program that needs one is refused with LUS9001.

/// Looks at a request for an `Access` that no candidate answers, and says
/// which move of the checker would answer it: a cut or a mend by field, by
/// range or by cell, or a read through a `Frozen`. `types` are the types of
/// the tokens in scope that were not used.
pub fn pieces(ctx: &mut Ctx, request: &Request, asked: &Value, types: &[Value]) -> Elab<()> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(access) = builtins.access else {
        return Ok(());
    };
    let Some(args) = arguments_of(ctx, asked, access, 4)? else {
        return Ok(());
    };
    let Some(at) = args.get(1).cloned() else {
        return Ok(());
    };
    let at = ctx.force(&at)?;
    let mut held = Vec::new();
    for ty in types {
        for former in [Some(access), builtins.shell].into_iter().flatten() {
            if let Some(found) = arguments_of(ctx, ty, former, 4)?
                && let Some(address) = found.get(1)
            {
                held.push((former, ctx.force(address)?));
            }
        }
    }
    // A request at the address of a field cuts the access to the record, and
    // a request at the address of a record mends it from its fields.
    if let Some(base) = field_base(&at) {
        for (_, address) in &held {
            if crate::call::converts_as_is(ctx, &base, address)? || field_base(address).is_some() {
                return Err(cut_by_field(ctx, request));
            }
        }
    }
    for (former, address) in &held {
        let of_record = match field_base(address) {
            Some(base) => crate::call::converts_as_is(ctx, &base, &at)?,
            None => false,
        };
        let shell =
            Some(*former) == builtins.shell && crate::call::converts_as_is(ctx, address, &at)?;
        if of_record || shell {
            return Err(mend_by_field(ctx, request));
        }
    }
    // A request at a cell or at a range of an array cuts the access to the
    // array, and a request at the array mends its pieces.
    let inside = |value: &Value| {
        matches!(value, Value::Rigid(Head::Global(id), _)
            if Some(*id) == builtins.at_cell || Some(*id) == builtins.at_offset)
    };
    if inside(&at) || held.iter().any(|(_, address)| inside(address)) {
        return Err(cut_by_range(ctx, request));
    }
    // A request that only reads is answered by a `Frozen` at its address.
    // The end of a cell is no read.
    let ends = request
        .callee
        .as_deref()
        .is_some_and(|callee| callee.starts_with(END_OF));
    if let Some(frozen) = builtins.frozen
        && !ends
    {
        let locals: Vec<Value> = ctx
            .locals()
            .iter()
            .filter(|local| local.kind.binds())
            .map(|local| local.ty.clone())
            .collect();
        for ty in locals {
            if let Some(found) = arguments_of(ctx, &ty, frozen, 3)?
                && let Some(address) = found.get(1)
                && crate::call::converts_as_is(ctx, address, &at)?
            {
                return Err(through_a_frozen(ctx, request));
            }
        }
    }
    Ok(())
}

/// The address of the record, when an address is that of a field of it.
fn field_base(at: &Value) -> Option<Value> {
    let Value::Rigid(Head::Form(form), spine) = at else {
        return None;
    };
    match (&**form, spine.is_empty()) {
        (FormValue::Field(base, ..), true) => Some(base.clone()),
        _ => None,
    }
}

/// LUS9001 for one move of the checker that is not built.
fn not_built(ctx: &Ctx, request: &Request, what: &str) -> ElabError {
    ElabError::not_built_yet(
        ctx.loc(request.origin),
        &format!("{what}, which `{}` asks here", request.name),
    )
}

/// The cut of the access to a record into the accesses to its fields and
/// its shell (`Form::Cut`), where a request asks the cell of a field.
fn cut_by_field(ctx: &Ctx, request: &Request) -> ElabError {
    not_built(ctx, request, "cutting an access by field")
}

/// The mend of the access to a record from its shell and its fields
/// (`Form::Mend`), where a request asks the record.
fn mend_by_field(ctx: &Ctx, request: &Request) -> ElabError {
    not_built(ctx, request, "mending an access from its fields")
}

/// The cut of the access to an array by range and by cell, and its mend:
/// `cut`, `mend`, `as_cell`, `as_array`, `spread` and `gather` of
/// `memory.lus`, with the laws of addresses stated where it cuts.
fn cut_by_range(ctx: &Ctx, request: &Request) -> ElabError {
    not_built(ctx, request, "cutting an access by range or by cell")
}

/// The split of a token by part and the join of two parts: `split_part`,
/// `join_part`, `split_alloc` and `join_alloc` of `memory.lus`.
fn split_by_part(ctx: &Ctx, request: &Request) -> ElabError {
    not_built(ctx, request, "splitting an access by part")
}

/// A request that only reads, answered by a `Frozen` at its address: `thaw`
/// in front of the call and `freeze` after it.
fn through_a_frozen(ctx: &Ctx, request: &Request) -> ElabError {
    not_built(ctx, request, "reading through a `Frozen`")
}

/// The five facts the checker knows of the tokens it holds (`lang.md` 4.6):
/// `bounded`, `apart`, `apart_ranges`, `agree`, `below_frozen` and `placed`
/// are stated here, where a token comes into scope beside the others. None
/// is stated yet.
fn facts(_ctx: &mut Ctx) {}
