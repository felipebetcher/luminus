//! Lends as values and as types (`lang.md` 4.6).
//!
//! `ref place` and `mut place` are `Lend` terms of the cell the place names,
//! of type `Ref(T, place)` or `Mut(T, place)`: the type names the cell. A
//! variable that holds a lend is a cell like any other, so `ref r` lends
//! `r` itself, and `r.deref` is the cell `r` lends.
//!
//! The operand of `Ref` and `Mut` is a type or a place. A type as the
//! operand is any cell of that content: in a parameter each such type is a
//! hidden `Place` binder in front of the parameter, found at the call by
//! unification; in a binding it is an unknown the value solves. A place as
//! the operand names the cell. `Ref Const T` is the frozen reader, whose
//! place is static data.

use std::rc::Rc;

use lus_core::error::CoreError;
use lus_core::ids::{Lvl, Mark, Origin, TermId};
use lus_core::term::{LendKind, Place, SortClass, Term};
use lus_core::value::{Head, PlaceValue, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Ast, Expr, ExprId, NodeId};

use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::twins::Twinned;

/// What a lend in a library with no `Place` is refused as: it has no type
/// for the cell a lend names.
pub const NO_PLACE: &str = "a lend in a library with no `Place`";

/// The word a lend is written with.
fn word(kind: LendKind) -> &'static str {
    kind.as_str()
}

/// LUS4015 with its message and the lend it stands on.
fn no_cell(ctx: &Ctx, at: ExprId, message: String) -> ElabError {
    let loc = ctx.expr_loc(at);
    ElabError::of(
        Diagnostic::new(codes::LEND_OF_NO_CELL, loc, message.clone())
            .with_data("reason", Data::str(message)),
    )
}

/// What the cell of a lend of that content and place has as its twin:
/// nothing for static data, whose content is never known, and nothing for a
/// content with no size, a token, which is lent and holds nothing
/// (`lang.md` 2.10 and 3.3). An array has one content per cell.
pub fn lent_twin(ctx: &mut Ctx, content: &Value, place: &PlaceValue) -> Elab<Option<Twinned>> {
    if matches!(place, PlaceValue::Static) {
        return Ok(None);
    }
    if has_no_size(ctx, content)? {
        return Ok(None);
    }
    Ok(Some(match ctx.force(content)? {
        Value::Array(parts) => Twinned::Many(parts.0.clone()),
        _ => Twinned::One(content.clone()),
    }))
}

/// Whether a type is known to occupy nothing at runtime (`lang.md` 3.3). A
/// type that is not known to have no size has one.
pub fn has_no_size(ctx: &mut Ctx, ty: &Value) -> Elab<bool> {
    let depth = ctx.depth();
    let (cx, levels) = ctx.core_mut();
    let answer = lus_core::check::nosize::no_size(cx, levels, depth, ty, &[], &[])?;
    Ok(answer.is_yes())
}

// ---- lends as values ------------------------------------------------------

/// `ref e` and `mut e`: a lend of the cell the path `e` names, of the type
/// that names it (`lang.md` 4.6).
pub fn infer_lend(
    ctx: &mut Ctx,
    expr: ExprId,
    kind: LendKind,
    inner: ExprId,
) -> Elab<(TermId, Value)> {
    let origin = ctx.origin_of_expr(expr);
    match ctx.expr(inner) {
        Expr::Ref(_) | Expr::Mut { .. } => {
            let first = word(kind);
            return Err(no_cell(
                ctx,
                expr,
                format!(
                    "a lend is no cell: bind it first, `r = {first} x; {first} r`, and lend `r`"
                ),
            ));
        }
        Expr::Const(value) => return frozen(ctx, expr, kind, inner, value),
        _ => {}
    }
    let Some(found) = crate::places::resolve(ctx, inner)? else {
        return Err(no_cell(
            ctx,
            expr,
            "a lend needs an owner: lend a variable or a path, not a value that is made here"
                .to_string(),
        ));
    };
    if kind == LendKind::Mut
        && let Some(reader) = &found.reader
    {
        return Err(no_cell(
            ctx,
            expr,
            format!("`{reader}` is a reader: its cell is not written"),
        ));
    }
    if found.path.steps.is_empty()
        && let Some(local) = ctx
            .locals()
            .iter()
            .find(|local| local.level == found.path.head)
    {
        if local.mark == Some(Mark::Erased) {
            let name = ctx.text_of(local.name);
            return Err(no_cell(
                ctx,
                expr,
                format!("a lend needs an owner: `{name}` is erased and has no cell"),
            ));
        }
        if local.key && ctx.position() == Position::Runtime {
            let name = ctx.text_of(local.name);
            let loc = ctx.expr_loc(expr);
            let message = format!("`{name}` is a key: write `ref const {name}`");
            return Err(ElabError::of(
                Diagnostic::new(
                    codes::COMPUTED_VALUE_CANNOT_REACH_RUNTIME,
                    loc,
                    message.clone(),
                )
                .with_data("reason", Data::str(message)),
            ));
        }
    }
    let key = crate::twins::place_value(&found.path);
    ctx.read_of_cell(&key, found.origin, kind == LendKind::Mut)?;
    let place = found.path.place(ctx)?;
    let term = ctx.add(Term::Lend(kind, place), origin);
    let place = lus_core::eval::eval_place(ctx.cx(), ctx.env(), place, 0)?;
    let ty = Value::Lent(kind, Rc::new((found.ty, place)));
    Ok((term, ty))
}

/// `ref const e`: a reader of what the checker computed, `Ref Const T`, of
/// static data (`lang.md` 2.15 and 4.6). A string literal is the one that has
/// static data to point to; any other is accepted here and has no emitter.
fn frozen(
    ctx: &mut Ctx,
    expr: ExprId,
    kind: LendKind,
    inner: ExprId,
    value: ExprId,
) -> Elab<(TermId, Value)> {
    if kind == LendKind::Mut {
        return Err(no_cell(
            ctx,
            expr,
            "nothing computed is a cell that runtime code writes: write `ref const e`".to_string(),
        ));
    }
    if let Expr::Str(_) = ctx.expr(value) {
        return crate::operator::string(ctx, value, None);
    }
    let (term, ty) = crate::expr::infer(ctx, inner)?;
    Ok((
        term,
        Value::Lent(LendKind::Ref, Rc::new((ty, PlaceValue::Static))),
    ))
}

/// The type a string literal has: `Ref Const Str`, a reader of static data
/// (`lang.md` 2.11).
pub fn string_type(str_type: Value) -> Value {
    Value::Lent(LendKind::Ref, Rc::new((str_type, PlaceValue::Static)))
}

// ---- where a lend meets the type its place asks for ------------------------

/// The value a variable of type `Place` stands for, when it is an unknown or
/// a place it was solved to.
fn place_unknown(ctx: &Ctx, place: &PlaceValue) -> Elab<Option<Value>> {
    let (PlaceValue::Abstract(value) | PlaceValue::Term(value)) = place else {
        return Ok(None);
    };
    let forced = ctx.force(value)?;
    Ok(match forced {
        Value::Flex(..) | Value::Place(_) => Some(forced),
        _ => None,
    })
}

/// A lend type asked for whose cell is an unknown takes the cell of the lend
/// type found: the unknown is solved with that place, and the type asked for
/// is written again with it (`lang.md` 4.6). A place solved already is that
/// place. Anything else is the type asked for, as it is.
pub fn settled_expected(
    ctx: &mut Ctx,
    found: &Value,
    expected: &Value,
    origin: Origin,
) -> Elab<Value> {
    let (Value::Lent(_, mine), Value::Lent(kind, theirs)) =
        (ctx.force(found)?, ctx.force(expected)?)
    else {
        return Ok(expected.clone());
    };
    let Some(unknown) = place_unknown(ctx, &theirs.1)? else {
        return Ok(expected.clone());
    };
    let place = match unknown {
        Value::Place(solved) => (*solved).clone(),
        flex => {
            if place_unknown(ctx, &mine.1)?.is_some() {
                return Ok(expected.clone());
            }
            ctx.unify(origin, &flex, &Value::Place(Rc::new(mine.1.clone())))?;
            mine.1.clone()
        }
    };
    Ok(Value::Lent(kind, Rc::new((theirs.0.clone(), place))))
}

/// A writer the caller holds, passed bare where a lend type is asked for, is
/// lent on: it is `mut w.deref`, and the writer itself stays (`lang.md` 4.6,
/// "Passing a lend on"). `None` for anything else.
pub fn lent_on(ctx: &mut Ctx, expr: ExprId, expected: &Value) -> Elab<Option<(TermId, Value)>> {
    if !matches!(
        ctx.expr(expr),
        Expr::Name(_) | Expr::Path { .. } | Expr::Deref(_)
    ) {
        return Ok(None);
    }
    if !matches!(ctx.force(expected)?, Value::Lent(LendKind::Mut, _)) {
        return Ok(None);
    }
    let checkpoint = ctx.checkpoint();
    let Some(found) = crate::places::resolve(ctx, expr)? else {
        ctx.rewind(checkpoint);
        return Ok(None);
    };
    let Value::Lent(LendKind::Mut, parts) = ctx.force(&found.ty)? else {
        ctx.rewind(checkpoint);
        return Ok(None);
    };
    let origin = ctx.origin_of_expr(expr);
    let path = found.path.with(crate::places::Step::Val);
    let key = crate::twins::place_value(&path);
    ctx.read_of_cell(&key, origin, true)?;
    let place = path.place(ctx)?;
    let term = ctx.add(Term::Lend(LendKind::Mut, place), origin);
    let place = lus_core::eval::eval_place(ctx.cx(), ctx.env(), place, 0)?;
    let ty = Value::Lent(LendKind::Mut, Rc::new((parts.0.clone(), place)));
    Ok(Some((term, ty)))
}

// ---- lends as types -------------------------------------------------------

/// `Ref e` and `Mut e`, the types of a reader and of a writer of the cell
/// `e` names (`lang.md` 4.6).
pub fn lend_type(
    ctx: &mut Ctx,
    expr: ExprId,
    operand: ExprId,
    kind: LendKind,
    to: Option<ExprId>,
) -> Elab<(TermId, Value)> {
    let origin = ctx.origin_of_expr(expr);
    let level = ctx.fresh_level();
    let sort = Value::Sort(level, SortClass::Any);
    if kind == LendKind::Mut && matches!(ctx.expr(operand), Expr::ConstType(_)) {
        return Err(no_cell(
            ctx,
            expr,
            "nothing computed is a cell that runtime code writes".to_string(),
        ));
    }
    if ctx.cx().signature().builtins().place.is_none() {
        return Err(ElabError::not_built_yet(ctx.expr_loc(expr), NO_PLACE));
    }
    if let Expr::ConstType(inner) = ctx.expr(operand) {
        let content = crate::expr::check(ctx, inner, &sort)?;
        let place = ctx.cx_mut().store_mut().add_place(Place::Static);
        return Ok((ctx.add(Term::Ref(content, place), origin), sort));
    }
    if let Some(to) = to
        && ctx.operator(expr).is_none()
    {
        return Err(ElabError::not_built_yet(
            ctx.expr_loc(to),
            "a `Mut` that changes the type of its cell outside a parameter",
        ));
    }
    let made = match operand_is_type(ctx, operand)? {
        Some(content) => {
            let place = match ctx.operator(expr) {
                // A parameter: the hidden binder in front of it.
                Some(level) => {
                    let ix = level
                        .to_index(ctx.depth())
                        .ok_or(ElabError::Core(CoreError::BadId))?;
                    Place::Abstract(ix)
                }
                // A binding: the value it is given names the cell.
                None => {
                    let place_ty = place_type(ctx)?;
                    let was = ctx.set_position(Position::Erased);
                    let made = ctx.fresh_term_meta(&place_ty, origin);
                    ctx.set_position(was);
                    Place::Term(made?.0)
                }
            };
            let place = ctx.cx_mut().store_mut().add_place(place);
            (content, place)
        }
        None => cell_operand(ctx, expr, operand)?,
    };
    let (content, place) = made;
    let term = match kind {
        LendKind::Ref => Term::Ref(content, place),
        LendKind::Mut => Term::Mut(content, place),
    };
    Ok((ctx.add(term, origin), sort))
}

/// `Place` of the prelude, as a type.
pub fn place_type(ctx: &mut Ctx) -> Elab<Value> {
    let id = ctx
        .cx()
        .signature()
        .builtins()
        .place
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let term = ctx.add(Term::Global(id), Origin::CHECKER);
    ctx.eval(term)
}

/// The operand as a type, elaborated, when its type is a sort. Anything
/// else leaves nothing behind and is read as a place.
fn operand_is_type(ctx: &mut Ctx, operand: ExprId) -> Elab<Option<TermId>> {
    if ctx
        .ast()
        .is_some_and(|ast| crate::function::is_place_form(ast, operand))
    {
        return Ok(None);
    }
    let checkpoint = ctx.checkpoint();
    let marks = ctx.changes_mark();
    let was = ctx.set_position(Position::Erased);
    let made = crate::expr::infer(ctx, operand);
    ctx.set_position(was);
    if let Ok((term, ty)) = made
        && matches!(ctx.force(&ty)?, Value::Sort(..))
    {
        return Ok(Some(term));
    }
    ctx.rewind(checkpoint);
    ctx.changes_back(marks);
    Ok(None)
}

/// A place as the operand: the type of what its cell holds, and the cell
/// (`lang.md` 4.6). A ghost reader alone has no cell of its own.
fn cell_operand(
    ctx: &mut Ctx,
    expr: ExprId,
    operand: ExprId,
) -> Elab<(TermId, lus_core::ids::PlaceId)> {
    let Some(found) = crate::places::resolve(ctx, operand)? else {
        return Err(no_cell(
            ctx,
            expr,
            "a lend type names a type or a cell: write a type, a path or `.deref` of a lend"
                .to_string(),
        ));
    };
    if found.path.steps.is_empty()
        && let Some(local) = ctx
            .locals()
            .iter()
            .find(|local| local.level == found.path.head)
        && local.mark == Some(Mark::Erased)
    {
        let name = ctx.text_of(local.name);
        return Err(no_cell(
            ctx,
            expr,
            format!("`{name}` is erased and has no address: write `{name}.deref`"),
        ));
    }
    let content = ctx.quote(&found.ty)?;
    let place = found.path.place(ctx)?;
    Ok((content, place))
}

/// The lend types in a written type whose operand is a type, each of which
/// is a cell of its own in a parameter (`lang.md` 4.6), in the order they
/// are written. A function type, a lambda and a `type` inside are types of
/// their own, and `Ref Const T` names static data.
pub fn type_operands(ctx: &mut Ctx, ty: ExprId) -> Elab<Vec<ExprId>> {
    // A library with no `Place` names no cell: its lends are refused where
    // they are elaborated.
    if ctx.cx().signature().builtins().place.is_none() {
        return Ok(Vec::new());
    }
    let Some(ast) = ctx.ast() else {
        return Ok(Vec::new());
    };
    let mut written = Vec::new();
    lend_forms(ast, ty, &mut written);
    let mut found = Vec::new();
    for (lend, operand) in written {
        if matches!(ctx.expr(operand), Expr::ConstType(_)) {
            continue;
        }
        let checkpoint = ctx.checkpoint();
        let marks = ctx.changes_mark();
        let is_type = operand_is_type(ctx, operand)?.is_some();
        ctx.rewind(checkpoint);
        ctx.changes_back(marks);
        if is_type {
            found.push(lend);
        }
    }
    Ok(found)
}

/// Every `Ref e` and `Mut e` under a written type, with its operand, outside
/// the types of their own inside it and the `U` of `Mut e -> U`.
fn lend_forms(ast: &Ast, ty: ExprId, found: &mut Vec<(ExprId, ExprId)>) {
    let mut todo = vec![NodeId::Expr(ty)];
    // The walk is bounded by the size of the tree the parser made.
    let mut left = 1usize << 20;
    while let Some(node) = todo.pop() {
        left = left.saturating_sub(1);
        if left == 0 {
            return;
        }
        let NodeId::Expr(at) = node else {
            let mut children: Vec<NodeId> = ast.children(node).collect();
            children.reverse();
            todo.extend(children);
            continue;
        };
        match *ast.expr(at) {
            Expr::RefType(inner) | Expr::MutType { inner, .. } => {
                found.push((at, inner));
                todo.push(NodeId::Expr(inner));
            }
            Expr::Function(_) | Expr::Lambda { .. } | Expr::TypeDef(_) => {}
            _ => {
                let mut children: Vec<NodeId> = ast.children(node).collect();
                children.reverse();
                todo.extend(children);
            }
        }
    }
}

/// LUS4017: a result or a field whose lend type has a type as its operand,
/// which names no cell (`lang.md` 4.6).
pub fn names_no_cell(ctx: &mut Ctx, lend: ExprId) -> ElabError {
    let loc = ctx.expr_loc(lend);
    let message =
        "a lend here names its cell: write the place, `Ref p.deref`, or `Ref Const T` for static data"
            .to_string();
    ElabError::of(
        Diagnostic::new(codes::LEND_TYPE_NAMES_NO_CELL, loc, message.clone())
            .with_data("reason", Data::str(message)),
    )
}

/// A place with each `.deref` of a local that holds a lend replaced by the
/// cell that lend's type names (`lang.md` 4.6). A lend whose type names an
/// unknown cell, or a variable of type `Place`, is left as it is.
pub fn through_lends(ctx: &mut Ctx, place: &PlaceValue) -> Elab<PlaceValue> {
    through_lends_at(ctx, place, 0)
}

fn through_lends_at(ctx: &mut Ctx, place: &PlaceValue, rec: u32) -> Elab<PlaceValue> {
    if rec >= crate::path::MAX_PATH {
        return Ok(place.clone());
    }
    let next = rec.saturating_add(1);
    Ok(match place {
        PlaceValue::Val(inner) => {
            let inner = through_lends_at(ctx, inner, next)?;
            if let PlaceValue::Cell(level) = inner
                && let Some(ty) = ctx
                    .locals()
                    .iter()
                    .find(|local| local.level == level && local.kind.binds())
                    .map(|local| local.ty.clone())
                && let Value::Lent(_, parts) = ctx.force(&ty)?
                && matches!(
                    parts.1,
                    PlaceValue::Cell(_)
                        | PlaceValue::Val(_)
                        | PlaceValue::Proj(..)
                        | PlaceValue::Index(..)
                )
            {
                return through_lends_at(ctx, &parts.1, next);
            }
            PlaceValue::Val(Rc::new(inner))
        }
        PlaceValue::Proj(inner, field, name) => {
            PlaceValue::Proj(Rc::new(through_lends_at(ctx, inner, next)?), *field, *name)
        }
        PlaceValue::Index(inner, index) => {
            PlaceValue::Index(Rc::new(through_lends_at(ctx, inner, next)?), index.clone())
        }
        other => other.clone(),
    })
}

/// Whether a type is the prelude's `Place`.
pub fn is_place_type(ctx: &Ctx, ty: &Value) -> Elab<bool> {
    let Some(place) = ctx.cx().signature().builtins().place else {
        return Ok(false);
    };
    Ok(
        matches!(ctx.force(ty)?, Value::Rigid(Head::Global(id), spine) if id == place && spine.is_empty()),
    )
}

// ---- what a writer leaves --------------------------------------------------

/// The writers of a parameter list whose cell has a content, each with its
/// written binder: the ones whose content the call changes.
fn content_writers<'a>(
    ctx: &mut Ctx,
    list: &'a [lus_syntax::ast::Binder],
    params: &[Lvl],
) -> Elab<Vec<&'a lus_syntax::ast::Binder>> {
    let mut found = Vec::new();
    for (written, level) in list.iter().zip(params) {
        let Some(ty) = ctx
            .locals()
            .iter()
            .find(|local| local.level == *level)
            .map(|local| local.ty.clone())
        else {
            continue;
        };
        let Value::Lent(LendKind::Mut, parts) = ctx.force(&ty)? else {
            continue;
        };
        if lent_twin(ctx, &parts.0, &parts.1)?.is_some() {
            found.push(written);
        }
    }
    Ok(found)
}

/// The content a writer leaves in its cell, its out twin, is not built
/// (`lang.md` 4.6): a writer whose `-> U` changes the type of its cell, and a
/// result that names a writer, whose `.deref` there is that content, are
/// refused until it is. A writer of a token leaves nothing.
pub fn no_exit_content(
    ctx: &mut Ctx,
    list: &[lus_syntax::ast::Binder],
    params: &[Lvl],
    result: Option<ExprId>,
) -> Elab<()> {
    for written in content_writers(ctx, list, params)? {
        let to = ctx.ast().and_then(|ast| {
            let prefix = crate::function::read_prefix(ast, written.ty);
            match prefix.lend.map(|(_, lend)| ast.expr(lend)) {
                Some(Expr::MutType { to, .. }) => *to,
                _ => None,
            }
        });
        if let Some(to) = to {
            return Err(ElabError::not_built_yet(
                ctx.expr_loc(to),
                WHAT_A_WRITER_LEAVES,
            ));
        }
        if let (Some(result), Some(ast)) = (result, ctx.ast())
            && let Some(at) = mention_of(ast, result, written.name.sym)
        {
            return Err(ElabError::not_built_yet(
                ctx.expr_loc(at),
                WHAT_A_WRITER_LEAVES,
            ));
        }
    }
    Ok(())
}

/// What a writer leaves in its cell, as the refusals of it name it.
pub const WHAT_A_WRITER_LEAVES: &str = "the content a writer leaves in its cell";

/// Where a written type mentions a name, outside the types of their own in
/// it.
fn mention_of(ast: &Ast, expr: ExprId, sym: lus_syntax::intern::Symbol) -> Option<ExprId> {
    let mut todo = vec![NodeId::Expr(expr)];
    let mut left = 1usize << 20;
    while let Some(node) = todo.pop() {
        left = left.saturating_sub(1);
        if left == 0 {
            return None;
        }
        if let NodeId::Expr(at) = node {
            match *ast.expr(at) {
                Expr::Name(name) if name.sym == sym => return Some(at),
                Expr::Function(_) | Expr::Lambda { .. } | Expr::TypeDef(_) => continue,
                _ => {}
            }
        }
        todo.extend(ast.children(node));
    }
    None
}

/// A call that lends a cell with a content to a writer: what the callee
/// leaves in it is not built, so the call is refused rather than read as
/// leaving the cell as it was (`lang.md` 4.6). A writer of a token changes
/// no content.
pub fn writes_a_content(ctx: &mut Ctx, ty: &Value, at: ExprId) -> Elab<()> {
    let Value::Lent(LendKind::Mut, parts) = ctx.force(ty)? else {
        return Ok(());
    };
    if lent_twin(ctx, &parts.0, &parts.1)?.is_some() {
        return Err(ElabError::not_built_yet(
            ctx.expr_loc(at),
            WHAT_A_WRITER_LEAVES,
        ));
    }
    Ok(())
}
