//! The forget (`lang.md` 2.10): a content of class `*` may be let go.
//!
//! Where a callee's fact asks `.Uninit` of a cell, `Eq(ptr.deref, .Uninit)`
//! or `Eq(ptr.deref, [.Uninit; n])`, and the program leaves that fact to the
//! checker, the twin of the cell the caller gives is bound to `.Uninit`
//! right before the statement, so the fact holds by `.Refl`. It is a change
//! of the content, as a write is, and not an equation: only a content of
//! class `*` is let go so, and a record is let go field by field, its `*`
//! fields forgotten and each `1` field moved out already.

use lus_core::class::Class4;
use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::term::{Binder, Place, Term};
use lus_core::value::{PlaceValue, Value};
use lus_syntax::ast::{Expr, ExprId, NodeId};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::places::{CellPath, PlacePath, Step};
use crate::twins::{HIDDEN, Rebind, Twinned};

/// Binds, in front of what `body` makes, the forget of every cell a call
/// of the statement gives to a fact that asks it `.Uninit` and that the
/// program leaves to the checker (`lang.md` 2.10, "Forgetting").
///
/// A write of a whole record over a cell whose `1` fields were all moved
/// out lets the `*` fields left in it go first, as the write-back of a
/// record taken apart does (`lang.md` 2.10, "A pattern on a lend").
pub fn forgets_before(
    ctx: &mut Ctx,
    roots: &[ExprId],
    target: Option<ExprId>,
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    // Where an address is a value, the search forgets a content where a
    // request asks its cell empty (`lang.md` 4.6).
    if crate::memory::addresses_are_values(ctx) {
        return body(ctx);
    }
    let mut calls = Vec::new();
    if let Some(ast) = ctx.ast() {
        for root in roots {
            calls_in(ast, *root, &mut calls);
        }
    }
    let mut rebinds: Vec<Rebind> = Vec::new();
    if let Some(target) = target
        && let Some(cell) = written_record(ctx, target)?
        && let Some(rebind) = forget(ctx, &cell)?
    {
        rebinds.push(rebind);
    }
    for call in calls {
        for cell in asked_empty(ctx, call)? {
            if rebinds.iter().any(|rebind| {
                rebind
                    .place
                    .as_ref()
                    .is_some_and(|path| same_cell(ctx, path, &cell.path))
            }) {
                continue;
            }
            if let Some(rebind) = forget(ctx, &cell)? {
                rebinds.push(rebind);
            }
        }
    }
    if rebinds.is_empty() {
        return body(ctx);
    }
    crate::twins::bind_rebinds(ctx, rebinds, origin, body)
}

/// The record cell in memory a write goes to whole, when a field of it was
/// moved out before: the write needs it empty.
fn written_record(ctx: &mut Ctx, target: ExprId) -> Elab<Option<CellPath>> {
    let checkpoint = ctx.checkpoint();
    let marks = ctx.changes_mark();
    let found = crate::places::resolve(ctx, target);
    ctx.rewind(checkpoint);
    ctx.changes_back(marks);
    let Ok(Some(cell)) = found else {
        return Ok(None);
    };
    if cell.path.pointer().is_none() || !has_field_twins(ctx, &cell.path) {
        return Ok(None);
    }
    Ok(Some(cell))
}

fn same_cell(ctx: &Ctx, one: &PlacePath, other: &PlacePath) -> bool {
    let one = ctx.resolved_place(crate::twins::place_value(one));
    let other = ctx.resolved_place(crate::twins::place_value(other));
    one.same_cell(&other)
}

/// The calls a statement makes where it stands: not those inside a block,
/// a `match`, a loop or a function of it, whose statements are their own.
fn calls_in(ast: &lus_syntax::ast::Ast, root: ExprId, found: &mut Vec<ExprId>) {
    let mut todo = vec![NodeId::Expr(root)];
    while let Some(node) = todo.pop() {
        if let NodeId::Expr(expr) = node {
            match ast.expr(expr) {
                Expr::Block { .. }
                | Expr::Loop(_)
                | Expr::Match { .. }
                | Expr::Lambda { .. }
                | Expr::Function(_) => continue,
                Expr::Call { .. } => found.push(expr),
                _ => {}
            }
        }
        todo.extend(ast.children(node));
    }
}

/// The cells a call gives to a binder that a later fact of the callee asks
/// `.Uninit` of, where the call leaves that fact out.
fn asked_empty(ctx: &mut Ctx, call: ExprId) -> Elab<Vec<CellPath>> {
    let Expr::Call { head, args } = ctx.expr(call) else {
        return Ok(Vec::new());
    };
    if matches!(ctx.expr(head), Expr::SelfFn) {
        return Ok(Vec::new());
    }
    let written = ctx.args(args);
    // The callee's type is read and the reading undone: the statement
    // elaborates the call for good.
    let checkpoint = ctx.checkpoint();
    let marks = ctx.changes_mark();
    let found = crate::expr::infer(ctx, head).and_then(|(_, ty)| ctx.force(&ty));
    let binders = match found {
        Ok(Value::Pi(closure, _)) => ctx
            .cx()
            .store()
            .telescope(closure.telescope)
            .map(|list| (list.to_vec(), closure.env.clone())),
        _ => None,
    };
    ctx.rewind(checkpoint);
    ctx.changes_back(marks);
    let Some((binders, env)) = binders else {
        return Ok(Vec::new());
    };
    let names: Vec<Option<lus_core::ids::Name>> = written
        .iter()
        .map(|arg| match (arg.name, ctx.expr(arg.value)) {
            (Some(name), _) => Some(name.sym),
            (None, Expr::Name(name)) => Some(name.sym),
            _ => None,
        })
        .collect::<Vec<_>>()
        .into_iter()
        .map(|sym| sym.map(|sym| ctx.name(sym)))
        .collect();
    let mut cells = Vec::new();
    for (at, binder) in binders.iter().enumerate() {
        if !is_eq(ctx, &env, at, binder.ty)? {
            continue;
        }
        let Some(position) = empty_fact(ctx, &binders, at, binder.ty) else {
            continue;
        };
        if names.contains(&Some(binder.name)) {
            continue;
        }
        let Some(of) = binders.get(position) else {
            continue;
        };
        let Some(arg) = names
            .iter()
            .position(|name| *name == Some(of.name))
            .and_then(|position| written.get(position))
        else {
            continue;
        };
        let checkpoint = ctx.checkpoint();
        let marks = ctx.changes_mark();
        let pointee = crate::places::pointee_of(ctx, arg.value);
        ctx.rewind(checkpoint);
        ctx.changes_back(marks);
        if let Ok(Some(cell)) = pointee {
            cells.push(cell);
        }
    }
    Ok(cells)
}

/// Whether the type of binder `at` is `Eq` applied, read with a fresh
/// variable for each binder before it: a module may name `Eq` through a
/// definition of its own.
fn is_eq(ctx: &mut Ctx, env: &lus_core::value::Env, at: usize, ty: TermId) -> Elab<bool> {
    let eq = ctx.cx().signature().builtins().eq;
    if !matches!(ctx.cx().store().term(ty), Some(Term::App(..))) {
        return Ok(false);
    }
    let depth = ctx.depth().0;
    let fresh = (0..at).map(|k| Value::var(lus_core::ids::Lvl(depth.saturating_add(k as u32))));
    let env = env.extend(fresh);
    let value = ctx.eval_in(&env, ty)?;
    Ok(matches!(ctx.force(&value)?, Value::TypeCon(id, _) if Some(id) == eq))
}

/// The position of the binder before binder `at` whose cell the fact of
/// type `ty` asks `.Uninit` of: `Eq(_, p.deref, .Uninit)` or `Eq(_,
/// p.deref, [.Uninit; n])`, with `p.deref` written as the content of `p`'s
/// cell or as the twin binder of it.
fn empty_fact(ctx: &Ctx, binders: &[Binder], at: usize, ty: TermId) -> Option<usize> {
    let builtins = *ctx.cx().signature().builtins();
    let store = ctx.cx().store();
    let Some(Term::App(_, args)) = store.term(ty) else {
        return None;
    };
    let [_, left, right] = store.terms(args) else {
        return None;
    };
    let back =
        |from: usize, ix: lus_core::ids::Ix| from.checked_sub((ix.0 as usize).checked_add(1)?);
    let pointer = match store.term(*left) {
        Some(Term::Val(place)) => match store.place(place) {
            Some(Place::Cell(ix)) => back(at, ix)?,
            _ => return None,
        },
        Some(Term::Var(ix)) => {
            let twin = back(at, ix)?;
            let Some(Place::Val(inner)) = binders.get(twin)?.twin_of else {
                return None;
            };
            match store.place(inner) {
                Some(Place::Cell(ix)) => back(twin, ix)?,
                _ => return None,
            }
        }
        _ => return None,
    };
    let is_uninit = |term: TermId| match store.term(term) {
        Some(Term::Ctor(id)) => Some(id) == builtins.uninit,
        Some(Term::App(head, _)) => {
            matches!(store.term(head), Some(Term::Ctor(id)) if Some(id) == builtins.uninit)
        }
        _ => false,
    };
    let empty = match store.term(*right) {
        Some(Term::Repeat(_, item, _)) => is_uninit(item),
        Some(Term::App(head, items)) => match store.term(head) {
            Some(Term::Global(id)) if Some(id) == builtins.replicate => store
                .terms(items)
                .last()
                .is_some_and(|item| is_uninit(*item)),
            _ => is_uninit(*right),
        },
        _ => is_uninit(*right),
    };
    empty.then_some(pointer)
}

/// The forget of a cell, as the twin bound before the statement: `.Uninit`
/// for a content of class `*`, every cell `.Uninit` for an array of `*`,
/// and `.Uninit` for a record whose `1` fields were all moved out. `None`
/// when the cell is empty already or is not let go so; the fact is then
/// left to the checker as it is.
fn forget(ctx: &mut Ctx, cell: &CellPath) -> Elab<Option<Rebind>> {
    // A record with a field moved out has a twin of that field, newer than
    // the record's; a cell with neither is a parameter's, full on entry.
    let now = crate::twins::twin_now(ctx, &cell.path);
    if now.is_none() && !has_field_twins(ctx, &cell.path) {
        return Ok(None);
    }
    let uninit = ctx.cx().signature().builtins().uninit;
    match crate::twins::twin_kind(ctx, &cell.ty)? {
        Twinned::One(elem) => {
            if let Some(now) = &now
                && matches!(ctx.force(now)?, Value::Ctor(id, _) if Some(id) == uninit)
            {
                return Ok(None);
            }
            let class = crate::roles::class_here(ctx, &elem)?;
            if class != Class4::Many && !moved_out_field_by_field(ctx, cell, &elem)? {
                return Ok(None);
            }
            let value = crate::twins::uninit(ctx, elem.clone())?;
            let ty = crate::twins::content_type(ctx, elem)?;
            Ok(Some(rebind(cell, ty, value)))
        }
        Twinned::Many(elem) => {
            if crate::roles::class_here(ctx, &elem)? != Class4::Many {
                return Ok(None);
            }
            let Some((_, len)) = crate::places::array_parts(ctx, &cell.ty)? else {
                return Ok(None);
            };
            let Some(replicate) = ctx.cx().signature().builtins().replicate else {
                return Ok(None);
            };
            let item = crate::twins::uninit(ctx, elem.clone())?;
            let content = crate::twins::content_type(ctx, elem.clone())?;
            let value = applied(ctx, replicate, &[content, len, item])?;
            let ty = Twinned::Many(elem).twin_type(ctx)?;
            Ok(Some(rebind(cell, ty, value)))
        }
    }
}

fn rebind(cell: &CellPath, ty: Value, value: Value) -> Rebind {
    Rebind {
        name: HIDDEN,
        ty,
        value,
        place: Some(cell.path.clone()),
        branch: None,
        local: None,
        from: None,
    }
}

/// A global applied to values, evaluated.
fn applied(ctx: &mut Ctx, global: GlobalId, args: &[Value]) -> Elab<Value> {
    let head = ctx.add(Term::Global(global), Origin::CHECKER);
    let mut terms = Vec::with_capacity(args.len());
    for arg in args {
        terms.push(ctx.quote(arg)?);
    }
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    let app = ctx.add(Term::App(head, range), Origin::CHECKER);
    ctx.eval(app)
}

/// Whether a twin of a field of the record at the place is in scope.
fn has_field_twins(ctx: &Ctx, path: &PlacePath) -> bool {
    let key = ctx.resolved_place(crate::twins::place_value(path));
    ctx.locals().iter().any(|local| {
        local
            .twin_of
            .as_ref()
            .is_some_and(|of| matches!(of, PlaceValue::Proj(inner, ..) if inner.same_cell(&key)))
    })
}

/// Whether every field of class `1` of the record in the cell was moved
/// out: its twin is `.Uninit` (`lang.md` 2.10, "Forgetting"). A record with
/// no such field is of class `*` and is let go whole.
fn moved_out_field_by_field(ctx: &mut Ctx, cell: &CellPath, elem: &Value) -> Elab<bool> {
    let forced = ctx.force(elem)?;
    let content = crate::places::content_value(ctx, &cell.path)?;
    let Some(fields) = crate::path::fields_of(ctx, &forced, &content)? else {
        return Ok(false);
    };
    let uninit = ctx.cx().signature().builtins().uninit;
    let mut any = false;
    for field in fields {
        match crate::roles::class_here(ctx, &field.ty)? {
            Class4::Zero | Class4::Many => continue,
            _ => {}
        }
        any = true;
        let path = cell.path.with(Step::Proj(field.number, field.name));
        let moved = match crate::twins::twin_now(ctx, &path) {
            Some(twin) => matches!(ctx.force(&twin)?, Value::Ctor(id, _) if Some(id) == uninit),
            None => false,
        };
        if !moved {
            return Ok(false);
        }
    }
    Ok(any)
}

/// The text of a cell whose content is `.Uninit` by its twin, or by the
/// twin of a `1` field moved out of it, where a runtime read of it stands:
/// the read is LUS4005 (`lang.md` 2.10).
pub fn empty_here(ctx: &mut Ctx, path: &PlacePath) -> Elab<Option<String>> {
    let uninit = ctx.cx().signature().builtins().uninit;
    let key = ctx.resolved_place(crate::twins::place_value(path));
    let empty = match crate::twins::twin_now(ctx, path) {
        Some(twin) => matches!(ctx.force(&twin)?, Value::Ctor(id, _) if Some(id) == uninit),
        None => {
            let mut moved = false;
            let twins: Vec<(PlaceValue, Value)> = ctx
                .locals()
                .iter()
                .filter_map(|local| {
                    let of = local.twin_of.as_ref()?;
                    let PlaceValue::Proj(inner, ..) = of else {
                        return None;
                    };
                    inner
                        .same_cell(&key)
                        .then(|| (of.clone(), Value::var(local.level)))
                })
                .collect();
            for (of, _) in twins {
                if let Some(twin) = ctx.env().twin(&of).cloned()
                    && matches!(ctx.force(&twin)?, Value::Ctor(id, _) if Some(id) == uninit)
                {
                    moved = true;
                }
            }
            moved
        }
    };
    if !empty {
        return Ok(None);
    }
    Ok(Some(
        ctx.text_of_place(&key)
            .unwrap_or_else(|| "the cell".to_string()),
    ))
}

/// Whether a content of type `to` fits the cell of a `from`: the two have one
/// layout (`lang.md` 4.6), as 3.1 decides the lengths of their arrays. A type
/// that still holds an unknown fits, and its check is left to the core.
pub fn fits(ctx: &mut Ctx, from: &Value, to: &Value) -> Elab<bool> {
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    match lus_core::check::typing::same_layout(cx, levels, &mut locals, from, to) {
        Ok(answer) => Ok(answer),
        Err(lus_core::error::CoreError::Malformed | lus_core::error::CoreError::BadId) => Ok(true),
        Err(error) => Err(error.into()),
    }
}

/// LUS4016: a content that does not fit the cell of the type it replaces
/// (`lang.md` 4.6).
pub fn does_not_fit(ctx: &mut Ctx, at: lus_diag::span::Loc, from: &Value, to: &Value) -> ElabError {
    let names = ctx.names();
    let from = ctx.show(from, &names);
    let to = ctx.show(to, &names);
    ElabError::of(
        lus_diag::diagnostic::Diagnostic::new(
            lus_diag::codes::MUT_TYPE_DOES_NOT_FIT,
            at,
            format!("`{to}` does not fit the cell of `{from}`"),
        )
        .with_data("from", lus_diag::diagnostic::Data::str(from))
        .with_data("to", lus_diag::diagnostic::Data::str(to)),
    )
}

/// The first field after `field` of a record whose type reads differently
/// once `field` is written: `old` and `new` are the record before and after
/// (`lang.md` 2.10). A fact that would still hold is not looked for: the
/// record is taken apart, written and put back.
pub fn breaks_a_later_field(
    ctx: &mut Ctx,
    record_ty: &Value,
    old: &Value,
    new: &Value,
    field: u32,
) -> Elab<Option<lus_core::ids::Name>> {
    let forced = ctx.force(record_ty)?;
    let (Some(before), Some(after)) = (
        crate::path::fields_of(ctx, &forced, old)?,
        crate::path::fields_of(ctx, &forced, new)?,
    ) else {
        return Ok(None);
    };
    let at = lus_core::conv::ConvAt {
        depth: ctx.depth(),
        mode: lus_core::conv::ConvMode::Full,
        origin: Origin::CHECKER,
    };
    for (one, other) in before.iter().zip(&after) {
        if one.number <= field {
            continue;
        }
        let (cx, levels) = ctx.core_mut();
        let same = lus_core::conv::convert(
            cx,
            levels,
            at,
            &one.ty,
            &other.ty,
            &mut lus_core::conv::NoSolving,
        )?;
        if same.is_equal() {
            continue;
        }
        return Ok(Some(one.name));
    }
    Ok(None)
}

/// Two lends at one call of cells of one array, a writer among them: the
/// cells are one unless 3.1 decides the indices apart (`lang.md` 2.10). Two
/// indices decided neither equal nor apart are LUS4008; two decided equal
/// are one cell, which the lends pass reports (LUS4009).
pub fn lends_of_one_array(
    ctx: &mut Ctx,
    args: lus_syntax::ast::Range<lus_syntax::ast::Arg>,
) -> Elab<()> {
    let written = ctx.args(args);
    let mut lent: Vec<(bool, ExprId)> = Vec::new();
    for arg in &written {
        let (writes, inner) = match ctx.expr(arg.value) {
            Expr::Mut { inner } => (true, inner),
            Expr::Ref(inner) => (false, inner),
            _ => continue,
        };
        if matches!(ctx.expr(inner), Expr::Index { .. }) {
            lent.push((writes, inner));
        }
    }
    if lent.len() < 2 || !lent.iter().any(|(writes, _)| *writes) {
        return Ok(());
    }
    let checkpoint = ctx.checkpoint();
    let marks = ctx.changes_mark();
    let mut cells = Vec::new();
    for (writes, inner) in &lent {
        if let Ok(Some(cell)) = crate::places::resolve(ctx, *inner) {
            cells.push((*writes, *inner, cell));
        }
    }
    let mut found = None;
    'pairs: for (at, (one_writes, one_expr, one)) in cells.iter().enumerate() {
        for (other_writes, other_expr, other) in cells.iter().skip(at + 1) {
            if !one_writes && !other_writes {
                continue;
            }
            let (Some((one_array, one_index)), Some((other_array, other_index))) =
                (one.path.array(), other.path.array())
            else {
                continue;
            };
            if !same_cell(ctx, &one_array, &other_array) {
                continue;
            }
            if crate::twins::converts(ctx, &one_index, &other_index)?
                || crate::twins::decided_apart(ctx, &one_index, &other_index)?
            {
                continue;
            }
            found = Some((*one_expr, *other_expr));
            break 'pairs;
        }
    }
    ctx.rewind(checkpoint);
    ctx.changes_back(marks);
    let Some((one, other)) = found else {
        return Ok(());
    };
    let first = crate::hypotheses::quoted(ctx, ctx.expr_loc(one))
        .unwrap_or_else(|| crate::places::text_of(ctx, one));
    let second = crate::hypotheses::quoted(ctx, ctx.expr_loc(other))
        .unwrap_or_else(|| crate::places::text_of(ctx, other));
    let line = crate::hypotheses::line_of(ctx, ctx.expr_loc(one));
    Err(ElabError::of(
        lus_diag::diagnostic::Diagnostic::new(
            lus_diag::codes::INDICES_NEITHER_EQUAL_NOR_APART,
            ctx.expr_loc(other),
            format!("`{second}` may be `{first}`, lent at line {line}: neither equal nor apart is decided"),
        )
        .with_data("one", lus_diag::diagnostic::Data::str(first))
        .with_data("other", lus_diag::diagnostic::Data::str(second)),
    ))
}
