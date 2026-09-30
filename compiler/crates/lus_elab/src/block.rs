//! Blocks and the bindings in them.
//!
//! The statements are elaborated in order, each in the context the ones before
//! it left, and the term is the nesting of what they make. The expression
//! after the last statement is the value of the block; a block with none has
//! no value, which is the `Unit` of the prelude (`lang.md` 2.7).
//!
//! A block is checked against one of two things: a value of some type, or no
//! value, which is `Unit`. A block that ends with `;`, a binding or nothing
//! where a value is asked for is LUS2012, and a last expression that has a
//! value where none is asked for is LUS2027 (`lang.md` 2.7). Only `x = e;` and
//! `x: T = e;` are here, and `_ = e;` of a fact, which is `e;`: any other
//! pattern, and any binding with an `else`, is a `match`, which `pattern.rs`
//! builds.
//!
//! A statement `e;` whose value is a fact of a goal form leaves it in scope
//! with no name, and a hole reads it (`lang.md` 2.7 and 3.1).

use lus_core::ids::{Name, Origin, TermId, TypeConId};
use lus_core::term::{Binder, LetData, Term, Written};
use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{Loc, Span};
use lus_syntax::ast::{Ast, BinOp, Expr, ExprId, Ident, NodeId, Pat, Range, Stmt, StmtId};
use lus_syntax::intern::Symbol;

use crate::ctx::{Ctx, Position, Stale, StaleKind, StaleWhat};
use crate::error::{Elab, ElabError};
use crate::expr::{check, check_against, infer};
use crate::hoist;
use crate::holes::decides_a_hole;
use crate::hypotheses::Anonymous;
use crate::opened;
use crate::operator;
use crate::path::Selector;
use crate::pattern;
use crate::twins::Branched;
use lus_core::ids::Lvl;

/// `{ stmts tail }` against the type its place asks for. The expected type
/// goes to the tail, or to the `Unit` of a block with no tail.
pub fn check_block(
    ctx: &mut Ctx,
    expr: ExprId,
    stmts: Range<StmtId>,
    tail: Option<ExprId>,
    expected: &Value,
) -> Elab<TermId> {
    if let Some((term, found)) = in_front_value(ctx, expr)? {
        let origin = ctx.origin_of_expr(expr);
        return check_against(ctx, term, &found, expected, origin);
    }
    let list = ctx.stmt_list(stmts);
    let outer = ctx.locals_len();
    let depth = ctx.depth();
    // The twins a statement outside rebinds are bound after that statement,
    // so the block sets them aside. What that statement changed before the
    // block stays unbound for the whole block, past its own statements.
    let aside = ctx.take_rebinds(0);
    let aside_stale = ctx.take_stale(StaleKind::Statement);
    for stale in &aside_stale {
        let mut kept = stale.clone();
        kept.kind = StaleKind::Block(expr);
        ctx.note_stale(kept);
    }
    let made = statements(ctx, expr, &list, tail, expected);
    let left = ctx.take_rebinds(0);
    ctx.take_stale(StaleKind::Statement);
    ctx.take_stale(StaleKind::Block(expr));
    let written = match &made {
        Ok(_) => written_outside(ctx, (outer, depth), &left, ctx.expr_loc(expr))?
            .into_iter()
            .map(|(rebind, _)| rebind)
            .collect(),
        Err(_) => Vec::new(),
    };
    // What the tuple of the block carries out is bound by the statement
    // that holds it, from the fields of that tuple.
    let carried = ctx
        .tuple_frames()
        .last()
        .filter(|frame| frame.block == expr)
        .and_then(|frame| frame.made.as_ref())
        .map(|made| made.fields.clone())
        .unwrap_or_default();
    ctx.truncate_locals(outer);
    for rebind in aside {
        ctx.note_rebind(rebind);
    }
    for stale in aside_stale {
        ctx.note_stale(stale);
    }
    let made = made?;
    // The twin of a cell after the block is the one the block left, every
    // rebind inside it included, and so is the value of a local from
    // outside it the block wrote (`lang.md` 2.7 and 2.10): they go on to
    // the statement that holds the block, which binds them after it.
    let looped = innermost_loop(ctx);
    let at = ctx.expr_loc(expr);
    for mut rebind in written.into_iter().chain(left) {
        if in_the_tuple(ctx, &carried, &rebind) {
            continue;
        }
        let head = match (&rebind.place, rebind.local) {
            (Some(path), _) => path.head,
            (None, Some(sym)) => match local_level(ctx, sym) {
                Some(level) => level,
                None => continue,
            },
            (None, None) => {
                ctx.note_rebind(rebind);
                continue;
            }
        };
        // A cell of the block is gone with it.
        if head >= depth {
            continue;
        }
        if rebind.branch.is_none() && looped.is_some_and(|level| head < level) {
            // A loop body runs again and again, and which run is the last
            // is decided at run time: its change is one path of several,
            // as a branch's is.
            rebind.branch = Some(Branched {
                at,
                root: rebind.local.or_else(|| crate::twins::root_of(ctx, head)),
                why: crate::twins::IN_A_BRANCH,
            });
        }
        if rebind.branch.is_none() && !reads_outside(ctx, &rebind)? {
            // The new content names a local of the block, which the
            // statement after it cannot bind: the cell or the local after
            // the block is not read until that is built.
            rebind.branch = Some(Branched {
                at,
                root: rebind.local.or_else(|| crate::twins::root_of(ctx, head)),
                why: if rebind.local.is_some() {
                    NOT_A_COPY
                } else {
                    "a twin after a block that names a local of the block"
                },
            });
        }
        // The rest of the statement around the block runs before the
        // statement binds the change (`lang.md` 2.7).
        let what = match &rebind.place {
            Some(path) => {
                let key = ctx.resolved_place(crate::twins::place_value(path));
                StaleWhat::Cell(key)
            }
            None => StaleWhat::Local(head),
        };
        ctx.note_stale(Stale {
            what,
            kind: StaleKind::Statement,
            why: "a change inside an expression that a later part of the statement reads",
        });
        ctx.note_rebind(rebind);
    }
    Ok(made)
}

/// A block whose changes to locals and twins from outside it leave it in a
/// hidden tuple beside its value, which the statement that holds it binds
/// (`lang.md` 2.7).
#[derive(Clone)]
pub struct TupleFrame {
    /// The block.
    pub block: ExprId,
    /// The locals in scope where it starts.
    outer: usize,
    /// The depth where it starts: a cell under it is the block's own.
    depth: Lvl,
    /// The twins of cells from outside the block that its statements
    /// rebound, in order.
    twins: Vec<crate::twins::Rebind>,
    /// What its value made, once it is reached.
    made: Option<Tupled>,
}

/// The tuple a block left: its type, and what each field after the value
/// is the new content of.
#[derive(Clone)]
struct Tupled {
    ty: Value,
    fields: Vec<crate::twins::Rebind>,
}

/// The type a block in front of its statement is checked against.
enum Front {
    /// The type a binding declares.
    Declared(ExprId),
    /// The type its place asks for.
    Expected(Value),
    /// None: the block gives it.
    Inferred,
}

/// The block that is the whole value of a statement: it runs first, so it
/// can be bound in front of the statement with no change of order
/// (`lang.md` 2.7).
fn front_of(ctx: &Ctx, stmt: StmtId) -> Option<(ExprId, Front)> {
    let (value, front) = match ctx.stmt(stmt) {
        Stmt::Let {
            pat,
            ty,
            value,
            exits: None,
        } if matches!(ctx.pat(pat), Pat::Name(_) | Pat::Wildcard) => {
            (value, ty.map_or(Front::Inferred, Front::Declared))
        }
        Stmt::Write { target, value } if matches!(ctx.expr(target), Expr::Name(_)) => {
            (value, Front::Inferred)
        }
        Stmt::Expr(value) => (value, Front::Inferred),
        _ => return None,
    };
    matches!(ctx.expr(value), Expr::Block { .. } | Expr::Loop(_)).then_some((value, front))
}

/// Elaborates a block in front of what `body` makes, which stands where the
/// block is written. When the block changes locals or twins from outside
/// it, its term is the tuple of its value and of those, bound to a hidden
/// local; each is then bound again from its field, so it runs once, and the
/// use of the block is the first field (`lang.md` 2.7 and 2.10). When it
/// changes none, it is elaborated where it stands.
fn block_in_front(
    ctx: &mut Ctx,
    (block, whole): (ExprId, &Value),
    front: Front,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    // The operators in the start values of a loop are bound in front of the
    // statement before the loop is (`lang.md` 2.12), and the statement's own
    // point finds them bound.
    if matches!(ctx.expr(block), Expr::Loop(_)) {
        let mut front = Some(front);
        let mut inner = |ctx: &mut Ctx| {
            let front = front
                .take()
                .ok_or(ElabError::Core(lus_core::error::CoreError::BadId))?;
            in_front(ctx, block, front, body)
        };
        return hoist::point(ctx, &[block], None, Some(whole), &mut inner);
    }
    in_front(ctx, block, front, body)
}

/// The block or the loop in front of its statement, once the operators of
/// a loop are bound.
fn in_front(
    ctx: &mut Ctx,
    block: ExprId,
    front: Front,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let shape = match ctx.expr(block) {
        Expr::Block { stmts, tail } => Some((stmts, tail)),
        Expr::Loop(_) => None,
        _ => return body(ctx),
    };
    if let Some((stmts, _)) = shape {
        let list = ctx.stmt_list(stmts);
        // A binding with exits gives the block a value in each of its
        // branches too, so its changes leave as they did.
        let exits = list
            .iter()
            .any(|stmt| matches!(ctx.stmt(*stmt), Stmt::Let { exits: Some(_), .. }));
        if list.is_empty() || exits {
            return body(ctx);
        }
    }
    if ctx.position() == Position::Erased {
        return body(ctx);
    }
    let checkpoint = ctx.checkpoint();
    let changes = ctx.changes_mark();
    let origin = ctx.origin_of_expr(block);
    let expected = match front {
        Front::Declared(declared) => {
            let (ty, written) = crate::function::binding_type(ctx, declared)?;
            if written == Written::Ghost {
                ctx.rewind(checkpoint);
                ctx.changes_back(changes);
                return body(ctx);
            }
            ctx.eval(ty)?
        }
        Front::Expected(ty) => ty,
        Front::Inferred => ctx.fresh_type_meta(origin)?.1,
    };
    let frame = TupleFrame {
        block,
        outer: ctx.locals_len(),
        depth: ctx.depth(),
        twins: Vec::new(),
        made: None,
    };
    ctx.tuple_frames().push(frame);
    let made = match shape {
        Some((stmts, tail)) => check_block(ctx, block, stmts, tail, &expected),
        None => check(ctx, block, &expected),
    };
    let frame = ctx.tuple_frames().pop();
    let term = made?;
    let Some(Tupled { ty, fields }) = frame.and_then(|frame| frame.made) else {
        // Nothing leaves the block: it is elaborated again where it stands.
        ctx.rewind(checkpoint);
        ctx.changes_back(changes);
        return body(ctx);
    };
    let ty_term = match ctx.quote(&ty) {
        Ok(term) => term,
        Err(ElabError::Core(lus_core::error::CoreError::BadId)) => {
            return Err(ElabError::not_built_yet(
                ctx.expr_loc(block),
                "a change that leaves a block with a type that names a local of the block",
            ));
        }
        Err(error) => return Err(error),
    };
    let value = ctx.eval(term)?;
    let locals = ctx.locals_len();
    // What a loop leaves is opaque: after it, a local or a cell it changed
    // has no fact (`lang.md` 2.14 "Writes").
    let tuple = match ctx.expr(block) {
        Expr::Loop(_) => ctx.push_bound(None, crate::twins::HIDDEN, ty, None),
        _ => ctx.push_defined(None, crate::twins::HIDDEN, ty, value),
    };
    ctx.set_block_value(block, Some((tuple, expected)));
    let mut rebinds = Vec::with_capacity(fields.len());
    for (at, mut rebind) in fields.into_iter().enumerate() {
        let field = u32::try_from(at + 1).unwrap_or(u32::MAX);
        let var = ctx.add(Term::Var(lus_core::ids::Ix(0)), origin);
        let name = ctx.no_name();
        let read = ctx.add(Term::Proj(var, field, name), origin);
        rebind.value = ctx.eval(read)?;
        rebind.from = Some((tuple, field));
        rebinds.push(rebind);
    }
    let made = crate::twins::bind_rebinds(ctx, rebinds, origin, body);
    ctx.set_block_value(block, None);
    ctx.truncate_locals(locals);
    let rest = made?;
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: crate::twins::HIDDEN,
        ty: ty_term,
        written: Written::None,
        twin_of: None,
        value: term,
        body: rest,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// The use of a block or a loop that was elaborated in front of its
/// statement: the first field of its hidden tuple, and its type.
pub fn in_front_value(ctx: &mut Ctx, block: ExprId) -> Elab<Option<(TermId, Value)>> {
    let Some((level, ty)) = ctx.block_value(block) else {
        return Ok(None);
    };
    let origin = ctx.origin_of_expr(block);
    let ix = level
        .to_index(ctx.depth())
        .ok_or(ElabError::Core(lus_core::error::CoreError::BadId))?;
    let var = ctx.add(Term::Var(ix), origin);
    let name = ctx.no_name();
    Ok(Some((ctx.add(Term::Proj(var, 0, name), origin), ty)))
}

/// The value of a block whose changes leave in a tuple: the tuple of `value`
/// and of the locals and twins from outside it as it leaves them, the twins
/// as erased fields (`lang.md` 2.7 and 2.10). Any other block's value is
/// `value` itself.
fn tupled(ctx: &mut Ctx, block: ExprId, value: TermId, expected: &Value) -> Elab<TermId> {
    let Some(frame) = ctx
        .tuple_frames()
        .last()
        .filter(|frame| frame.block == block && frame.made.is_none())
        .cloned()
    else {
        return Ok(value);
    };
    let origin = ctx.origin_of_expr(block);
    let at = ctx.expr_loc(block);
    let mut fields: Vec<(crate::twins::Rebind, TermId)> = Vec::new();
    for (mut rebind, term) in written_outside(ctx, (frame.outer, frame.depth), &[], at)? {
        // A record left invalid in the middle of a change is no value: it
        // leaves as before, and a read of it after is refused.
        let Some(term) = term else {
            continue;
        };
        rebind.branch = None;
        fields.push((rebind, term));
    }
    // The twins the value itself rebinds are the block's last change.
    let mut twins = frame.twins;
    for rebind in ctx.take_rebinds(0) {
        let outside = rebind
            .place
            .as_ref()
            .is_some_and(|path| path.head < frame.depth);
        if rebind.branch.is_none() && outside {
            twins.push(rebind.clone());
        }
        ctx.note_rebind(rebind);
    }
    let mut seen: Vec<lus_core::value::PlaceValue> = Vec::new();
    for mut rebind in twins.into_iter().rev() {
        let Some(path) = rebind.place.clone() else {
            continue;
        };
        if path.head >= frame.depth {
            continue;
        }
        let key = ctx.resolved_place(crate::twins::place_value(&path));
        if seen.iter().any(|other| other.same_cell(&key)) {
            continue;
        }
        seen.push(key);
        if let Some(now) = crate::twins::twin_now(ctx, &path) {
            rebind.value = now;
        }
        rebind.branch = None;
        let term = ctx.quote(&rebind.value)?;
        fields.push((rebind, term));
    }
    if fields.is_empty() {
        return Ok(value);
    }
    let locals = ctx.locals_len();
    let mut binders = Vec::with_capacity(fields.len() + 1);
    let mut terms = Vec::with_capacity(fields.len() + 1);
    let first = ctx.quote(expected)?;
    binders.push(Binder::new(ctx.no_name(), first, Written::None, false));
    terms.push(value);
    ctx.push_bound(None, crate::twins::HIDDEN, expected.clone(), None);
    // Each field's type is read under the fields before it, as a telescope's
    // binder is.
    let mut made = Ok(());
    for (rebind, term) in &fields {
        let ty = match ctx.quote(&rebind.ty) {
            Ok(ty) => ty,
            Err(error) => {
                made = Err(error);
                break;
            }
        };
        let written = match rebind.local {
            Some(_) => Written::None,
            None => Written::Ghost,
        };
        binders.push(Binder::new(rebind.name, ty, written, false));
        terms.push(*term);
        ctx.push_bound(None, rebind.name, rebind.ty.clone(), None);
    }
    ctx.truncate_locals(locals);
    made?;
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    let tuple_ty = ctx.add(Term::TupleTy(telescope, None), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    let tuple = ctx.add(Term::Tuple(tuple_ty, range), origin);
    let ty = ctx.eval(tuple_ty)?;
    let fields = fields.into_iter().map(|(rebind, _)| rebind).collect();
    if let Some(frame) = ctx.tuple_frames().last_mut() {
        frame.made = Some(Tupled { ty, fields });
    }
    Ok(tuple)
}

/// Gives the frame of a loop in front of its statement the tuple the loop
/// leaves: its type, and what each field after the value is the new
/// content of. False when the loop is not in front of its statement.
pub fn front_made(
    ctx: &mut Ctx,
    expr: ExprId,
    ty: Value,
    fields: Vec<crate::twins::Rebind>,
) -> bool {
    match ctx
        .tuple_frames()
        .last_mut()
        .filter(|frame| frame.block == expr && frame.made.is_none())
    {
        Some(frame) => {
            frame.made = Some(Tupled { ty, fields });
            true
        }
        None => false,
    }
}

/// Whether a change a block leaves is one its tuple carries.
fn in_the_tuple(
    ctx: &Ctx,
    carried: &[crate::twins::Rebind],
    rebind: &crate::twins::Rebind,
) -> bool {
    carried
        .iter()
        .any(|field| match (&field.place, &rebind.place) {
            (Some(one), Some(other)) => {
                let one = ctx.resolved_place(crate::twins::place_value(one));
                let other = ctx.resolved_place(crate::twins::place_value(other));
                one.same_cell(&other)
            }
            (None, None) => field.local.is_some() && field.local == rebind.local,
            _ => false,
        })
}

/// What a read after a value written inside a block to a local from
/// outside it says is not built, when that value cannot be bound again
/// after the statement.
const NOT_A_COPY: &str =
    "a value written inside a block to a local from outside it that is not a name or a literal";

/// The level of the local of that name in scope, when it binds one.
fn local_level(ctx: &Ctx, sym: Symbol) -> Option<Lvl> {
    let local = ctx.local(ctx.lookup_local(sym)?)?;
    local.kind.binds().then_some(local.level)
}

/// The new values of the locals from outside a block that the block
/// wrote, as rebinds of those locals, read where the block ends. A value
/// the block's last statement left for its statement to bind is in `left`
/// already, and newer.
fn written_outside(
    ctx: &mut Ctx,
    (outer, depth): (usize, Lvl),
    left: &[crate::twins::Rebind],
    at: Loc,
) -> Elab<Vec<(crate::twins::Rebind, Option<TermId>)>> {
    let mut found: Vec<Symbol> = Vec::new();
    let inner = ctx.locals().get(outer..).unwrap_or_default().to_vec();
    for local in inner.iter().rev() {
        let Some(sym) = local.sym else {
            continue;
        };
        if !local.kind.binds() || found.contains(&sym) {
            continue;
        }
        let outside = ctx
            .locals()
            .get(..outer)
            .unwrap_or_default()
            .iter()
            .rev()
            .find(|there| there.sym == Some(sym))
            .is_some_and(|there| there.kind.binds());
        if outside {
            found.push(sym);
        }
    }
    // A record from outside the block with a field written in it.
    let opened = ctx.opened_since(outer);
    let mut made = Vec::new();
    for sym in found.into_iter().rev() {
        if left.iter().any(|rebind| rebind.local == Some(sym)) {
            continue;
        }
        let Some(index) = ctx.lookup_local(sym) else {
            continue;
        };
        let origin = Origin::CHECKER;
        let (term, _) = ctx.local_use(index, origin)?;
        let value = ctx.eval(term)?;
        let ty = ctx.local(index).map(|local| local.ty.clone());
        let Some(ty) = ty else {
            continue;
        };
        made.push((local_rebind(ctx, sym, (ty, value), depth, at), Some(term)));
    }
    for level in opened {
        if level >= depth {
            continue;
        }
        let Some(sym) = ctx
            .locals()
            .iter()
            .find(|local| local.level == level)
            .and_then(|local| local.sym)
        else {
            continue;
        };
        if made
            .iter()
            .map(|(rebind, _)| rebind)
            .chain(left)
            .any(|rebind| rebind.local == Some(sym))
        {
            continue;
        }
        // A record may be invalid in the middle of a change (`lang.md` 2.7):
        // one that is not a value of a type here is not bound after the
        // block, and a read of it there is refused.
        let checkpoint = ctx.checkpoint();
        let whole = crate::opened::rebound_value(ctx, Origin::CHECKER, level, None)
            .and_then(|(term, ty)| Ok((ty, ctx.eval(term)?, term)));
        let (ty, value, copy) = match whole {
            Ok((ty, value, term)) => (ty, value, Some(term)),
            Err(_) => {
                ctx.rewind(checkpoint);
                let ty = ctx
                    .locals()
                    .iter()
                    .find(|local| local.level == level)
                    .map(|local| local.ty.clone())
                    .ok_or(ElabError::Core(lus_core::error::CoreError::BadId))?;
                (ty, Value::var(level), None)
            }
        };
        let mut rebind = local_rebind(ctx, sym, (ty, value), depth, at);
        if copy.is_none() {
            rebind.branch = Some(Branched {
                at,
                root: Some(sym),
                why: NOT_A_COPY,
            });
        }
        made.push((rebind, copy));
    }
    Ok(made)
}

/// The rebind of a local from outside a block to the value the block left
/// in it. It runs again after the statement, so only a value that copies
/// with no effect and names nothing of the block is bound there; any other
/// is not built, and a read of the local after it is refused.
fn local_rebind(
    ctx: &mut Ctx,
    sym: Symbol,
    (ty, value): (Value, Value),
    depth: Lvl,
    at: Loc,
) -> crate::twins::Rebind {
    let name = ctx.name(sym);
    let branch = (!copies(&value, depth)).then_some(Branched {
        at,
        root: Some(sym),
        why: NOT_A_COPY,
    });
    crate::twins::Rebind {
        name,
        ty,
        value,
        place: None,
        branch,
        local: Some(sym),
        from: None,
    }
}

/// Whether a value is a copy of what is in scope outside the block, which
/// runs again at no cost and with no effect: a variable from outside, a
/// literal, a type, or a constructor or a tuple of those.
fn copies(value: &Value, depth: Lvl) -> bool {
    match value {
        Value::Rigid(lus_core::value::Head::Var(level), spine) => {
            *level < depth && spine.is_empty()
        }
        // A top-level definition read whole is a constant.
        Value::Rigid(lus_core::value::Head::Global(_), spine)
        | Value::Unfold(lus_core::value::UnfoldHead::Global(_), spine, _) => spine.is_empty(),
        Value::U64(_) | Value::Nat(_) | Value::Str(_) => true,
        Value::Sort(..) | Value::TypeCon(..) | Value::Pi(..) | Value::TupleTy(..) => true,
        Value::Ctor(_, items) | Value::Tuple(_, items) => {
            items.iter().all(|item| copies(item, depth))
        }
        _ => false,
    }
}

/// Whether the type and the value of a twin read only what is in scope
/// here: a twin a block left can name a local of that block, which the
/// statement after it cannot bind.
fn reads_outside(ctx: &mut Ctx, rebind: &crate::twins::Rebind) -> Elab<bool> {
    let fits = |ctx: &mut Ctx, value: &Value| match ctx.quote(value) {
        Ok(_) => Ok(true),
        Err(ElabError::Core(lus_core::error::CoreError::BadId)) => Ok(false),
        Err(error) => Err(error),
    };
    Ok(fits(ctx, &rebind.ty)? && fits(ctx, &rebind.value)?)
}

/// The level of the name of the innermost `loop` in scope, if any.
fn innermost_loop(ctx: &Ctx) -> Option<lus_core::ids::Lvl> {
    ctx.locals()
        .iter()
        .rev()
        .find(|local| matches!(local.kind, crate::ctx::LocalKind::SelfLoop(_)))
        .map(|local| local.level)
}

/// `{ stmts }` with no type to go by: the block gets a fresh unknown for its
/// type, and the statements are checked against it.
pub fn infer_block(
    ctx: &mut Ctx,
    expr: ExprId,
    stmts: Range<StmtId>,
    tail: Option<ExprId>,
) -> Elab<(TermId, Value)> {
    if let Some(found) = in_front_value(ctx, expr)? {
        return Ok(found);
    }
    let origin = ctx.origin_of_expr(expr);
    let (_, ty) = ctx.fresh_type_meta(origin)?;
    let term = check_block(ctx, expr, stmts, tail, &ty)?;
    Ok((term, ty))
}

/// The statements of a block, in order. Each one is a hoist point: the
/// operators under it are bound in front of it and of everything that follows
/// it, so the point wraps the statement and the rest together.
///
/// The tail is a hoist point of its own, after the last statement.
fn statements(
    ctx: &mut Ctx,
    block: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    expected: &Value,
) -> Elab<TermId> {
    // The twins the statement before rebinds, and the proofs it owes, are
    // bound right after it (`lang.md` 2.10), and what it changed is read
    // again from here.
    ctx.take_stale(StaleKind::Statement);
    let rebinds = ctx.take_rebinds(0);
    if !rebinds.is_empty() {
        let mut bound = Vec::with_capacity(rebinds.len());
        let mut passed = Vec::new();
        for rebind in rebinds {
            let Some(branched) = rebind.branch else {
                if rebind.place.is_some() {
                    passed.push(rebind.clone());
                }
                bound.push(rebind);
                continue;
            };
            // A branch changed the cell, and which branch ran is known at run
            // time only (`lang.md` 2.10).
            match (branched.root, ctx.ast()) {
                (Some(root), Some(ast)) => {
                    if mentioned_after(ast, root, stmts, tail) {
                        return Err(ElabError::not_built_yet(branched.at, branched.why));
                    }
                }
                // No name the source can write starts the place: the rest of
                // the block may reach the cell by another, so a read of it is
                // refused where it stands.
                _ => {
                    if let Some(path) = &rebind.place {
                        let key = ctx.resolved_place(crate::twins::place_value(path));
                        ctx.note_stale(Stale {
                            what: StaleWhat::Cell(key),
                            kind: StaleKind::Block(block),
                            why: branched.why,
                        });
                    }
                }
            }
            passed.push(rebind);
        }
        if let Some(frame) = ctx
            .tuple_frames()
            .last_mut()
            .filter(|frame| frame.block == block)
        {
            frame.twins.extend(
                passed
                    .iter()
                    .filter(|rebind| rebind.branch.is_none() && rebind.place.is_some())
                    .cloned(),
            );
        }
        let origin = ctx.origin_of_expr(block);
        let made = if bound.is_empty() {
            statements(ctx, block, stmts, tail, expected)
        } else {
            crate::twins::bind_rebinds(ctx, bound, origin, &mut |ctx| {
                statements(ctx, block, stmts, tail, expected)
            })
        };
        // The twins stay the cell's past the end of the block, before the
        // ones the statements after rebind.
        let later = ctx.take_rebinds(0);
        for rebind in passed.into_iter().chain(later) {
            ctx.note_rebind(rebind);
        }
        return made;
    }
    let Some((&stmt, rest)) = stmts.split_first() else {
        let Some(tail) = tail else {
            let mut unit = |ctx: &mut Ctx, expected: &Value| no_value(ctx, block, expected);
            if let Some(made) = crate::loops::exit_no_value(ctx, block, &mut unit)? {
                return Ok(made);
            }
            let made = no_value(ctx, block, expected)?;
            return tupled(ctx, block, made, expected);
        };
        let origin = ctx.origin_of_expr(tail);
        let mut inner = |ctx: &mut Ctx| {
            crate::places::bounds_before(ctx, &[tail], origin, &mut |ctx| {
                let made = tail_value(ctx, tail, expected)?;
                tupled(ctx, block, made, expected)
            })
        };
        let mut body = |ctx: &mut Ctx| hoist::point(ctx, &[tail], None, Some(expected), &mut inner);
        let mut whole =
            |ctx: &mut Ctx| crate::places::bounds_before(ctx, &[tail], origin, &mut body);
        let front = Front::Expected(expected.clone());
        return block_in_front(ctx, (tail, expected), front, &mut whole);
    };
    written_local(ctx, stmt)?;
    created_local(ctx, stmt)?;
    write_that_reaches_the_block(ctx, stmt, rest, tail)?;
    let roots = roots_of(ctx, stmt);
    let names = operator_binding(ctx, stmt);
    let runs = runs_of(ctx, stmt);
    let origin = ctx.origin_of_stmt(stmt);
    // The bound of an index runs in front of the statement (`lang.md`
    // 2.10): an index that is a name or a number is bound before the
    // operators of the statement, which may read it, and an index that is
    // an operator right after that operator.
    let mut inner = |ctx: &mut Ctx| {
        crate::places::bounds_before(ctx, &runs, origin, &mut |ctx| {
            one_statement(ctx, block, stmt, rest, tail, expected)
        })
    };
    let mut body = |ctx: &mut Ctx| hoist::point(ctx, &roots, names, Some(expected), &mut inner);
    let mut whole = |ctx: &mut Ctx| crate::places::bounds_before(ctx, &runs, origin, &mut body);
    match front_of(ctx, stmt) {
        Some((value, front)) => block_in_front(ctx, (value, expected), front, &mut whole),
        None => whole(ctx),
    }
}

/// A local array is a row of cells, and its twin is bound right after it:
/// the contents of the value it was made with, each cell full (`lang.md`
/// 2.10). Its cells are then read and written as a parameter's are.
fn local_array_twin(ctx: &mut Ctx, level: lus_core::ids::Lvl, ty: &Value, made: Value) -> Elab<()> {
    let Some(crate::twins::Twinned::Many(elem)) = crate::twins::twinned_content(ctx, ty)? else {
        return Ok(());
    };
    let builtins = ctx.cx().signature().builtins();
    if builtins.content.is_none() || builtins.contents.is_none() {
        return Ok(());
    }
    let twinned = crate::twins::Twinned::Many(elem.clone());
    let twin_ty = twinned.twin_type(ctx)?;
    let value = crate::twins::contents(ctx, elem, made)?;
    ctx.note_rebind(crate::twins::Rebind {
        name: crate::twins::HIDDEN,
        ty: twin_ty,
        value,
        place: Some(crate::places::PlacePath::of(level)),
        branch: None,
        local: None,
        from: None,
    });
    Ok(())
}

/// What a statement runs: its value, and the target of a write.
fn runs_of(ctx: &Ctx, stmt: StmtId) -> Vec<ExprId> {
    match ctx.stmt(stmt) {
        Stmt::Write { target, value } => vec![target, value],
        _ => roots_of(ctx, stmt),
    }
}

/// The value of a block with no tail: the one value of the `Unit` of the
/// prelude. A place that asks for a value of another type gets LUS2012
/// (`lang.md` 2.7).
fn no_value(ctx: &mut Ctx, block: ExprId, expected: &Value) -> Elab<TermId> {
    let origin = ctx.origin_of_expr(block);
    let (unit, ctor) = unit_of(ctx, ctx.expr_loc(block))?;
    if asks_for_a_value(ctx, expected, unit)? {
        return Err(block_has_no_value(ctx, block, expected));
    }
    let term = ctx.add(Term::Ctor(ctor), origin);
    let ty = ctx.add(Term::TypeCon(unit), origin);
    let found = ctx.eval(ty)?;
    check_against(ctx, term, &found, expected, origin)
}

/// The `Unit` of the prelude and its one constructor. A run whose prelude
/// declares none has no type for what gives no value (`lang.md` 2.7).
pub fn unit_of(ctx: &Ctx, at: Loc) -> Elab<(TypeConId, lus_core::ids::CtorId)> {
    let unit = ctx.cx().signature().builtins().unit;
    let ctor = unit.and_then(|unit| {
        let decl = ctx.cx().signature().type_con(unit)?;
        match decl.ctors.as_slice() {
            [only] => Some(*only),
            _ => None,
        }
    });
    match (unit, ctor) {
        (Some(unit), Some(ctor)) => Ok((unit, ctor)),
        _ => Err(operator::unknown_builtin(
            at,
            "Unit",
            "prelude",
            "what gives no value has the type `Unit` of the prelude",
        )),
    }
}

/// Whether the place asks for a value: its type is known and is not `Unit`.
/// An unknown is settled by what the block gives.
fn asks_for_a_value(ctx: &mut Ctx, expected: &Value, unit: TypeConId) -> Elab<bool> {
    Ok(match ctx.force(expected)? {
        Value::Flex(..) => false,
        Value::TypeCon(id, args) => id != unit || !args.is_empty(),
        _ => true,
    })
}

/// Whether the place asks for no value: its type is `Unit`.
fn asks_for_no_value(ctx: &mut Ctx, expected: &Value) -> Elab<bool> {
    let unit = ctx.cx().signature().builtins().unit;
    Ok(match ctx.force(expected)? {
        Value::TypeCon(id, args) => Some(id) == unit && args.is_empty(),
        _ => false,
    })
}

/// Whether a type is `Unit`: what a function with no `->` gives.
fn is_unit(ctx: &mut Ctx, ty: &Value) -> Elab<bool> {
    asks_for_no_value(ctx, ty)
}

/// LUS2012: the block ends with `;`, a binding or nothing, and the place
/// asks for a value (`lang.md` 2.7). The error points at what the block ends
/// with.
fn block_has_no_value(ctx: &mut Ctx, block: ExprId, expected: &Value) -> ElabError {
    let ends = match ctx.expr(block) {
        Expr::Block { stmts, .. } => ctx.stmt_list(stmts).last().copied(),
        _ => None,
    };
    let (loc, fix) = match ends {
        Some(last) => {
            let origin = ctx.origin_of_stmt(last);
            let fix = match ctx.stmt(last) {
                Stmt::Expr(_) => "drop the `;` of the last expression",
                _ => "add an expression after the binding",
            };
            (ctx.loc(origin), fix)
        }
        None => (ctx.expr_loc(block), "add an expression"),
    };
    let names = ctx.names();
    let text = ctx.show(expected, &names);
    ElabError::of(
        Diagnostic::new(
            codes::BLOCK_ENDS_WITH_BINDING,
            loc,
            format!("`{text}` is expected here: {fix}"),
        )
        .with_data("expected", Data::str(text))
        .with_data("fix", Data::str(fix)),
    )
}

/// The last expression of a block against the type the place asks for.
/// Where the place asks for no value, an expression that has one is LUS2027
/// (`lang.md` 2.7). A `match`, a `loop`, a block and a constructor are checked
/// against `Unit` and answer for their own parts.
fn tail_value(ctx: &mut Ctx, tail: ExprId, expected: &Value) -> Elab<TermId> {
    if !asks_for_no_value(ctx, expected)? {
        return check(ctx, tail, expected);
    }
    match ctx.expr(tail) {
        Expr::Number(_) | Expr::Str(_) | Expr::Tuple(_) | Expr::Lambda { .. } => {
            Err(block_has_a_value(ctx, tail, None))
        }
        Expr::Block { .. }
        | Expr::Match { .. }
        | Expr::Loop(_)
        | Expr::Ctor(_)
        | Expr::Hole
        | Expr::Error => check(ctx, tail, expected),
        Expr::Call { head, .. } if matches!(ctx.expr(head), Expr::Ctor(_)) => {
            check(ctx, tail, expected)
        }
        _ => {
            let (term, found) = infer(ctx, tail)?;
            if !is_unit(ctx, &found)? && !matches!(ctx.force(&found)?, Value::Flex(..)) {
                return Err(block_has_a_value(ctx, tail, Some(&found)));
            }
            let origin = ctx.origin_of_expr(tail);
            check_against(ctx, term, &found, expected, origin)
        }
    }
}

/// LUS2027: the last expression has a value where none is asked for
/// (`lang.md` 2.7).
fn block_has_a_value(ctx: &mut Ctx, tail: ExprId, found: Option<&Value>) -> ElabError {
    let loc = ctx.expr_loc(tail);
    let fix = "add a `;`, or write `-> T` on the function";
    let found = found.map(|found| {
        let names = ctx.names();
        ctx.show(found, &names)
    });
    let message = match &found {
        Some(text) => format!("this is a `{text}`: {fix}"),
        None => format!("this is a value: {fix}"),
    };
    let mut diagnostic =
        Diagnostic::new(codes::BLOCK_HAS_A_VALUE, loc, message).with_data("fix", Data::str(fix));
    if let Some(text) = found {
        diagnostic = diagnostic.with_data("found", Data::str(text));
    }
    ElabError::of(diagnostic)
}

/// LUS2027: a binding of a call of a function with no `->`, which has no
/// value to bind (`lang.md` 2.5).
fn binding_of_no_value(ctx: &mut Ctx, value: ExprId, ty: &Value) -> Elab<()> {
    let Expr::Call { head, .. } = ctx.expr(value) else {
        return Ok(());
    };
    if matches!(ctx.expr(head), Expr::Ctor(_)) || !is_unit(ctx, ty)? {
        return Ok(());
    }
    let loc = ctx.expr_loc(value);
    let fix = "write the call as a statement, `f(...);`";
    Err(ElabError::of(
        Diagnostic::new(
            codes::BLOCK_HAS_A_VALUE,
            loc,
            format!("this call has no value: {fix}"),
        )
        .with_data("fix", Data::str(fix)),
    ))
}

/// The value of a binding and the name it binds, when the whole value is one
/// arithmetic operator: `mid = lower + (upper - lower) / 2;` is bindings whose
/// last one is `(mid, e3) = add_u64(lower, t2, _);` (`lang.md` 2.12), so the
/// operator's own binding is the binding of the source and the statement adds
/// nothing.
///
/// A declared type, an `else`, or a pattern that is no plain name each make the
/// statement more than the operator, and `<` and `==` give a `Dec`, whose
/// binding may take the value apart. Those keep the statement of their own.
fn operator_binding(ctx: &Ctx, stmt: StmtId) -> Option<(ExprId, Ident)> {
    let (name, value) = match ctx.stmt(stmt) {
        Stmt::Let {
            pat,
            ty: None,
            value,
            exits: None,
        } => {
            let Pat::Name(name) = ctx.pat(pat) else {
                return None;
            };
            (name, value)
        }
        // `mut x = a + b;` gives `x` a new value as `x = a + b;` binds it
        // (`lang.md` 2.7).
        Stmt::Write { target, value } => {
            let Expr::Name(name) = ctx.expr(target) else {
                return None;
            };
            (name, value)
        }
        _ => return None,
    };
    let Expr::Binary { op, .. } = ctx.expr(value) else {
        return None;
    };
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Div => Some((value, name)),
        BinOp::Lt | BinOp::EqEq => None,
    }
}

/// The expressions of a statement that a hoist point covers. The declared type
/// of a binding is not one of them: it stands in an erased position, where an
/// operator is LUS2016.
fn roots_of(ctx: &Ctx, stmt: StmtId) -> Vec<ExprId> {
    match ctx.stmt(stmt) {
        Stmt::Let { value, .. } | Stmt::Write { value, .. } | Stmt::Expr(value) => vec![value],
        _ => Vec::new(),
    }
}

/// One statement and the rest of the block under it.
fn one_statement(
    ctx: &mut Ctx,
    block: ExprId,
    stmt: StmtId,
    rest: &[StmtId],
    tail: Option<ExprId>,
    expected: &Value,
) -> Elab<TermId> {
    let origin = ctx.origin_of_stmt(stmt);
    match ctx.stmt(stmt) {
        Stmt::Let {
            pat,
            ty,
            value,
            exits,
        } => {
            // The whole value is one operator, whose own binding already binds
            // this name (`lang.md` 2.12), so nothing is left of the statement.
            if operator_binding(ctx, stmt).is_some() {
                return statements(ctx, block, rest, tail, expected);
            }
            // A binding of a module, or of names of a module, is for the
            // resolver only: no term holds a module (`lang.md` 2.9).
            if ty.is_none()
                && exits.is_none()
                && let Some(target) = crate::names::module_of(ctx, value)?
            {
                crate::names::bind_module(ctx, pat, value, target)?;
                return statements(ctx, block, rest, tail, expected);
            }
            let (scrutinee, scrutinee_ty, written) = binding(ctx, ty, value)?;
            binding_of_no_value(ctx, value, &scrutinee_ty)?;
            if let Pat::Wildcard = ctx.pat(pat)
                && exits.is_none()
                && is_fact(ctx, &scrutinee_ty)
            {
                let value = (value, scrutinee, scrutinee_ty);
                return fact_of_statement(ctx, value, origin, &mut |ctx| {
                    statements(ctx, block, rest, tail, expected)
                });
            }
            // A bare name is never a constructor: a constructor is written
            // `.Name` (`lang.md` 2.1).
            let name = match ctx.pat(pat) {
                Pat::Name(name) if exits.is_none() => Some(name),
                _ => None,
            };
            if name.is_none() && written != Written::None {
                let loc = ctx.loc(origin);
                return Err(ElabError::not_implemented(
                    loc,
                    "a mark on a pattern binding",
                ));
            }
            let Some(bound) = name else {
                // Any other pattern, and any `else`, is a `match` around the
                // rest of the block.
                let mut body = |ctx: &mut Ctx| statements(ctx, block, rest, tail, expected);
                return pattern::bind_pattern(
                    ctx,
                    scrutinee,
                    &scrutinee_ty,
                    pat,
                    exits,
                    expected,
                    &mut body,
                );
            };
            let text = ctx.name(bound.sym);
            let ty = ctx.quote(&scrutinee_ty)?;
            let made = ctx.eval(scrutinee)?;
            // A runtime read of a cell has no value the checker knows: the
            // name stands for what was read (`lang.md` 2.10).
            if crate::twins::is_memory(&made) {
                ctx.push_bound(Some(bound.sym), text, scrutinee_ty, None);
            } else {
                let level =
                    ctx.push_defined(Some(bound.sym), text, scrutinee_ty.clone(), made.clone());
                if written != Written::Ghost {
                    local_array_twin(ctx, level, &scrutinee_ty, made)?;
                }
            }
            let body = statements(ctx, block, rest, tail, expected)?;
            Ok(binding_term(
                ctx, text, ty, written, scrutinee, body, origin,
            ))
        }
        // A statement is never the value of its block: that is the tail
        // (`lang.md` 2.1).
        Stmt::Expr(value) => {
            let (term, ty) = infer(ctx, value)?;
            fact_of_statement(ctx, (value, term, ty), origin, &mut |ctx| {
                statements(ctx, block, rest, tail, expected)
            })
        }
        // `mut path = e;` is read as `path = e;` is: the local takes the new
        // value from here on, and a field of a record opens it (`lang.md`
        // 2.7 and 2.10).
        Stmt::Write { target, value } => {
            // The operator's own binding gave the name its new value.
            if operator_binding(ctx, stmt).is_some() {
                return statements(ctx, block, rest, tail, expected);
            }
            // A path that goes through a `Ptr` or into an array names a cell
            // in memory, and the write is a `Write` of it (`lang.md` 2.10).
            if let Some(found) = crate::places::resolve(ctx, target)?
                && found.path.in_memory()
            {
                let write = crate::places::write_cell(ctx, &found, value)?;
                let loc = ctx.loc(origin);
                let (unit, _) = unit_of(ctx, loc)?;
                let unit_ty = Value::TypeCon(unit, lus_core::value::Args::from(Vec::new()));
                let ty = ctx.quote(&unit_ty)?;
                let made = ctx.eval(write)?;
                ctx.push_defined(None, crate::twins::HIDDEN, unit_ty, made);
                let body = statements(ctx, block, rest, tail, expected)?;
                let name = crate::twins::HIDDEN;
                return Ok(binding_term(
                    ctx,
                    name,
                    ty,
                    Written::None,
                    write,
                    body,
                    origin,
                ));
            }
            let loc = ctx.loc(origin);
            let (base, steps) = match write_target(ctx, target) {
                Target::Path(base, steps) => (base, steps),
                Target::Indexed => {
                    return Err(ElabError::not_implemented(loc, "a write through an index"));
                }
                Target::Other => {
                    return Err(ElabError::not_built_yet(loc, "a write to this place"));
                }
            };
            let (scrutinee, scrutinee_ty) = infer(ctx, value)?;
            binding_of_no_value(ctx, value, &scrutinee_ty)?;
            if !steps.is_empty() {
                let mut body = |ctx: &mut Ctx| statements(ctx, block, rest, tail, expected);
                let written = (scrutinee, &scrutinee_ty);
                return opened::rebind_target(ctx, stmt, (base, &steps), written, &mut body);
            }
            let text = ctx.name(base.sym);
            let ty = ctx.quote(&scrutinee_ty)?;
            let made = ctx.eval(scrutinee)?;
            ctx.push_defined(Some(base.sym), text, scrutinee_ty, made);
            let body = statements(ctx, block, rest, tail, expected)?;
            Ok(binding_term(
                ctx,
                text,
                ty,
                Written::None,
                scrutinee,
                body,
                origin,
            ))
        }
        // The parser leaves nothing else in a block, and a file it could not
        // read is not checked.
        _ => {
            let loc = ctx.loc(origin);
            Err(ElabError::not_built_yet(
                loc,
                "a statement the parser could not read",
            ))
        }
    }
}

/// The head and the steps of the path a write names.
enum Target {
    /// A local and the fields, from the outside in.
    Path(Ident, Vec<Selector>),
    /// A path with an index in it, which writes a cell of an array.
    Indexed,
    /// Anything else, which the parser does not give.
    Other,
}

/// Reads the target of a write: a name followed by field, index and `.deref`
/// steps.
fn write_target(ctx: &Ctx, target: ExprId) -> Target {
    let mut steps = Vec::new();
    let mut at = target;
    // A path is as deep as the parser allows, which is far less than this.
    for _ in 0..crate::path::MAX_PATH {
        match ctx.expr(at) {
            Expr::Name(base) => {
                steps.reverse();
                return Target::Path(base, steps);
            }
            Expr::Path { base, field } => {
                steps.push(Selector::Field(field));
                at = base;
            }
            Expr::Deref(base) => {
                let whole = ctx.ast().map_or(Span::empty(0), |ast| ast.expr_span(at));
                steps.push(Selector::Deref(crate::path::deref_span(whole)));
                at = base;
            }
            Expr::Index { .. } => return Target::Indexed,
            _ => return Target::Other,
        }
    }
    Target::Other
}

/// The name a write gives a new value must be a local that is in scope
/// already: `mut x = e;` writes and never creates (`lang.md` 2.7). Any other
/// name is what a read of it would say.
fn written_local(ctx: &mut Ctx, stmt: StmtId) -> Elab<()> {
    let Stmt::Write { target, .. } = ctx.stmt(stmt) else {
        return Ok(());
    };
    let Expr::Name(name) = ctx.expr(target) else {
        return Ok(());
    };
    let local = ctx
        .lookup_local(name.sym)
        .and_then(|at| ctx.local(at))
        .is_some_and(|local| local.kind.binds());
    if local {
        return Ok(());
    }
    infer(ctx, target)?;
    let loc = ctx.expr_loc(target);
    Err(ElabError::not_built_yet(
        loc,
        "a write to what is not a local",
    ))
}

/// A binding only creates: a name it binds that is already a local in scope
/// is LUS2032, since there is no shadowing and a change is a write (`lang.md`
/// 2.7).
fn created_local(ctx: &mut Ctx, stmt: StmtId) -> Elab<()> {
    let Stmt::Let { pat, .. } = ctx.stmt(stmt) else {
        return Ok(());
    };
    let Some(ast) = ctx.ast() else {
        return Ok(());
    };
    let mut todo = vec![pat];
    let mut bound = Vec::new();
    // A pattern is as deep as the parser allows, so the walk ends.
    while let Some(at) = todo.pop() {
        match *ast.pat(at) {
            Pat::Name(name) => bound.push(name),
            Pat::As { pat, name } => {
                bound.push(name);
                todo.push(pat);
            }
            Pat::Ctor { fields, .. } | Pat::Tuple(fields) => {
                todo.extend(ast.field_pats(fields).iter().map(|field| field.pat));
            }
            Pat::Wildcard | Pat::Error => {}
        }
    }
    let Some(name) = bound
        .into_iter()
        .find(|name| ctx.lookup_local(name.sym).is_some())
    else {
        return Ok(());
    };
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    Err(ElabError::of(
        Diagnostic::new(
            codes::NAME_ALREADY_BOUND,
            loc,
            format!("`{text}` already exists: write `mut {text} = e`"),
        )
        .with_data("name", Data::str(&text)),
    ))
}

/// A write inside a `match` branch to a local from outside the `match`
/// reaches the block, which then reads what each branch left (`lang.md`
/// 2.7). The checker keeps a write to the branch it stands in, so a block
/// that mentions the local after the statement is LUS9001.
fn write_that_reaches_the_block(
    ctx: &mut Ctx,
    stmt: StmtId,
    rest: &[StmtId],
    tail: Option<ExprId>,
) -> Elab<()> {
    let Some(ast) = ctx.ast() else {
        return Ok(());
    };
    let mut todo = vec![(NodeId::Stmt(stmt), false)];
    let mut found = None;
    while let Some((node, in_branch)) = todo.pop() {
        match node {
            NodeId::Expr(expr) => match *ast.expr(expr) {
                Expr::Match {
                    scrutinee,
                    branches,
                } => {
                    todo.push((NodeId::Expr(scrutinee), in_branch));
                    for branch in ast.branches(branches) {
                        todo.push((NodeId::Expr(branch.body), true));
                    }
                    continue;
                }
                // A function has locals of its own, and what it writes stays
                // in it.
                Expr::Function(_) | Expr::Lambda { .. } | Expr::TypeDef(_) => continue,
                _ => {}
            },
            NodeId::Stmt(inner) if in_branch => {
                if let Stmt::Write { target, .. } = *ast.stmt(inner)
                    && let Some(root) = root_of_target(ast, target)
                    && ctx.lookup_local(root.sym).is_some()
                    && mentioned_after(ast, root.sym, rest, tail)
                {
                    found = Some(target);
                    break;
                }
            }
            _ => {}
        }
        todo.extend(ast.children(node).map(|child| (child, in_branch)));
    }
    let Some(target) = found else {
        return Ok(());
    };
    Err(ElabError::not_built_yet(
        ctx.expr_loc(target),
        "a write in a branch that reaches the block",
    ))
}

/// The name at the head of the path a write names.
fn root_of_target(ast: &Ast, target: ExprId) -> Option<Ident> {
    let mut at = target;
    for _ in 0..crate::path::MAX_PATH {
        match *ast.expr(at) {
            Expr::Name(name) => return Some(name),
            Expr::Path { base, .. } | Expr::Deref(base) | Expr::Index { base, .. } => at = base,
            _ => return None,
        }
    }
    None
}

/// Whether the rest of a block names the local.
fn mentioned_after(ast: &Ast, name: Symbol, rest: &[StmtId], tail: Option<ExprId>) -> bool {
    let mut todo: Vec<NodeId> = rest.iter().map(|&stmt| NodeId::Stmt(stmt)).collect();
    todo.extend(tail.map(NodeId::Expr));
    while let Some(node) = todo.pop() {
        if let NodeId::Expr(expr) = node
            && let Expr::Name(found) = *ast.expr(expr)
            && found.sym == name
        {
            return true;
        }
        todo.extend(ast.children(node));
    }
    false
}

/// A statement `e;`: its value is bound with no name around the rest of the
/// block. When the value is a fact of a goal form, that binding is the fact in
/// scope, as `_ = e;` would be (`lang.md` 2.7 and 3.1), and an error names it
/// by the statement.
fn fact_of_statement(
    ctx: &mut Ctx,
    value: (ExprId, TermId, Value),
    origin: Origin,
    rest: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let (expr, term, ty) = value;
    let ty_term = ctx.quote(&ty)?;
    let made = ctx.eval(term)?;
    let name = ctx.no_name();
    ctx.push_defined(None, name, ty, made);
    let at = ctx.expr_loc(expr);
    ctx.set_anonymous(Anonymous::Statement(at));
    let body = rest(ctx)?;
    Ok(binding_term(
        ctx,
        name,
        ty_term,
        Written::None,
        term,
        body,
        origin,
    ))
}

/// Whether `_ = e;` binds a fact: its value is of a goal form of 3.1. Such a
/// value is erased, so the pattern takes nothing apart, and the statement is
/// `e;` (`lang.md` 2.7).
fn is_fact(ctx: &Ctx, ty: &Value) -> bool {
    decides_a_hole(ctx.cx(), ty, 0).is_some()
}

/// One binding around the rest of the block.
fn binding_term(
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

/// The value of a binding, its type and the mark written on it: with a
/// declared type the type comes first and the value is checked against it.
/// The value of a ghost binding is not in the running program (`lang.md`
/// 1.2).
fn binding(ctx: &mut Ctx, ty: Option<ExprId>, value: ExprId) -> Elab<(TermId, Value, Written)> {
    let Some(declared) = ty else {
        let (term, ty) = infer(ctx, value)?;
        return Ok((term, ty, Written::None));
    };
    let (ty, written) = crate::function::binding_type(ctx, declared)?;
    let ty = ctx.eval(ty)?;
    let was = match written {
        Written::Ghost => Some(ctx.set_position(Position::Erased)),
        _ => None,
    };
    let term = check(ctx, value, &ty);
    if let Some(was) = was {
        ctx.set_position(was);
    }
    Ok((term?, ty, written))
}
