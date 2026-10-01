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

use crate::ctx::{Ctx, ErasedAs, Position, Stale, StaleKind, StaleWhat};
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
    // The requests for a token that this block makes are its own: the ones
    // that wait around it belong to the statement that holds it.
    let floor = ctx.set_request_floor(ctx.requests_len());
    let made = statements(ctx, expr, &list, tail, expected);
    ctx.set_request_floor(floor);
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
            why: STALE_IN_A_STATEMENT,
        });
        ctx.note_rebind(rebind);
    }
    Ok(made)
}

/// What a read in a statement of what a block inside it changed says is
/// not built, where the statement cannot be rebuilt in textual order.
const STALE_IN_A_STATEMENT: &str =
    "a change inside an expression that a later part of the statement reads";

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
    /// For a `match` and for each of its branches: the locals and twins
    /// every branch leaves in its tuple, in order.
    fixed: Option<Vec<crate::loops::Carried>>,
    /// For a `match`: the bodies of its branches.
    branches: Vec<ExprId>,
    /// For a `match`: what each branch left in each field after the value.
    left: Vec<Vec<Value>>,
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
    // A `match` on a lent scrutinee takes one record apart, and its changes
    // leave it as a statement's do (`lang.md` 2.10).
    if let Expr::Match { scrutinee, .. } = ctx.expr(value)
        && matches!(ctx.expr(scrutinee), Expr::Ref(_) | Expr::Mut { .. })
    {
        return None;
    }
    matches!(
        ctx.expr(value),
        Expr::Block { .. } | Expr::Loop(_) | Expr::Match { .. }
    )
    .then_some((value, front))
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
    // The operators in the start values of a loop, and in the scrutinee of
    // a `match`, are bound in front of the statement before the loop or the
    // `match` is (`lang.md` 2.12), and the statement's own point finds them
    // bound.
    if matches!(ctx.expr(block), Expr::Loop(_) | Expr::Match { .. }) {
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
        Expr::Loop(_) | Expr::Match { .. } => None,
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
    if ctx.position() == Position::Erased || crate::loops::leaves_a_loop(ctx, block) {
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
    let mut frame = TupleFrame {
        block,
        outer: ctx.locals_len(),
        depth: ctx.depth(),
        twins: Vec::new(),
        made: None,
        fixed: None,
        branches: Vec::new(),
        left: Vec::new(),
    };
    // Each branch of a `match` leaves the same tuple: its value and every
    // local and twin from outside that any branch changes, as it leaves
    // them (`lang.md` 2.6 and 2.7).
    let mut asked = expected.clone();
    let mut carried = None;
    // Whether the branches are held to the tokens the first one leaves
    // (`lang.md` 2.6).
    let mut meets = false;
    if let Expr::Match { branches, .. } = ctx.expr(block) {
        let bodies: Vec<ExprId> = ctx.ast().map_or(Vec::new(), |ast| {
            ast.branches(branches).iter().map(|one| one.body).collect()
        });
        let (changed, mut found) = match_changes(ctx, block, &bodies, &expected)?;
        if let Some(found) = found.as_mut() {
            crate::meets::contents_by_branch(ctx, block, found)?;
        }
        let leaving = found
            .as_ref()
            .map_or(Vec::new(), |found| found.leaving.clone());
        if changed.is_empty() && leaving.is_empty() {
            ctx.rewind(checkpoint);
            ctx.changes_back(changes);
            // Nothing leaves the branches beside their value: each is still
            // held to leave what the first one does.
            let Some(found) = found else {
                return body(ctx);
            };
            crate::meets::start_branches(ctx, bodies, found, Vec::new(), false);
            let made = body(ctx);
            crate::meets::end_branches(ctx);
            return made;
        }
        let first = ctx.quote(&expected)?;
        let tuple_ty = crate::loops::carried_tuple(ctx, first, &changed, &leaving, origin)?;
        asked = ctx.eval(tuple_ty)?;
        frame.made = Some(Tupled {
            ty: asked.clone(),
            fields: changed.iter().map(crate::loops::Carried::rebind).collect(),
        });
        match found {
            // Each end of a branch gives the tuple: its value, what it
            // changed, and the tokens it leaves.
            Some(found) => {
                crate::meets::start_branches(ctx, bodies, found, changed.clone(), true);
                meets = true;
            }
            None => {
                frame.branches = bodies;
                frame.fixed = Some(changed.clone());
            }
        }
        carried = Some(changed);
    }
    let pending = ctx.changes_mark().0;
    ctx.tuple_frames().push(frame);
    let made = match shape {
        Some((stmts, tail)) => check_block(ctx, block, stmts, tail, &expected),
        None => check(ctx, block, &asked),
    };
    if meets {
        crate::meets::end_branches(ctx);
    }
    let mut frame = ctx.tuple_frames().pop();
    if let Some(frame) = frame.as_mut() {
        agreed(ctx, frame)?;
    }
    // A change the tuple carries is bound from it, and from nothing else.
    if let Some(carried) = &carried {
        let left = ctx.take_rebinds(pending);
        for rebind in left {
            if !crate::loops::is_carried(ctx, carried, &rebind) {
                ctx.note_rebind(rebind);
            }
        }
    }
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
    // A `match` or a block that runs an action gives a new value, which
    // only its type speaks of (rule 6 of `lang.md` 1.3).
    let tuple = match ctx.expr(block) {
        Expr::Loop(_) => ctx.push_bound(None, crate::twins::HIDDEN, ty, None),
        _ => bring(ctx, None, crate::twins::HIDDEN, ty, term, value)?,
    };
    ctx.set_block_value(block, Some((tuple, expected)));
    let mut rebinds = Vec::with_capacity(fields.len());
    for (at, mut rebind) in fields.into_iter().enumerate() {
        // Every branch of a `match` left the same content: it is that
        // content after the `match` (`lang.md` 2.10).
        if rebind.from.is_some() {
            rebind.from = None;
            rebinds.push(rebind);
            continue;
        }
        let field = u32::try_from(at + 1).unwrap_or(u32::MAX);
        let var = ctx.add(Term::Var(lus_core::ids::Ix(0)), origin);
        let name = ctx.no_name();
        let read = ctx.add(Term::Proj(var, field, name), origin);
        rebind.value = ctx.eval(read)?;
        rebind.from = Some((tuple, field));
        rebinds.push(rebind);
    }
    // A twin the tuple hands out is a change of the block that holds the
    // statement too, as a twin a statement rebinds is: a loop body carries
    // it to the next turn, and a block around hands it out in its own tuple
    // (`lang.md` 2.10 and 2.14).
    let passed: Vec<crate::twins::Rebind> = rebinds
        .iter()
        .filter(|rebind| rebind.place.is_some())
        .cloned()
        .collect();
    if let Some(frame) = ctx.tuple_frames().last_mut() {
        frame.twins.extend(passed.iter().cloned());
    }
    let pending = ctx.changes_mark().0;
    let made = crate::twins::bind_rebinds(ctx, rebinds, origin, body);
    let later = ctx.take_rebinds(pending);
    for rebind in passed.into_iter().chain(later) {
        ctx.note_rebind(rebind);
    }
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

/// Marks each field of a `match`'s tuple that every branch left the same,
/// written in scope here, with that content: the field needs no read.
fn agreed(ctx: &mut Ctx, frame: &mut TupleFrame) -> Elab<()> {
    let Some(made) = frame.made.as_mut() else {
        return Ok(());
    };
    if frame.left.is_empty() {
        return Ok(());
    }
    let at = lus_core::conv::ConvAt {
        depth: ctx.depth(),
        mode: lus_core::conv::ConvMode::Full,
        origin: Origin::CHECKER,
    };
    for (place, rebind) in made.fields.iter_mut().enumerate() {
        // A value of class `1` moves into the tuple, and only the field
        // holds it after.
        if rebind.local.is_some()
            && !matches!(
                crate::roles::class_here(ctx, &rebind.ty)?,
                lus_core::class::Class4::Many | lus_core::class::Class4::Zero
            )
        {
            continue;
        }
        let mut values = frame.left.iter().map(|left| left.get(place).cloned());
        let Some(Some(first)) = values.next() else {
            continue;
        };
        match ctx.quote(&first) {
            Ok(_) => {}
            Err(ElabError::Core(lus_core::error::CoreError::BadId)) => continue,
            Err(error) => return Err(error),
        }
        let mut same = true;
        for other in values {
            let Some(other) = other else {
                same = false;
                break;
            };
            let (cx, levels) = ctx.core_mut();
            let equal = lus_core::conv::convert(
                cx,
                levels,
                at,
                &first,
                &other,
                &mut lus_core::conv::NoSolving,
            )?;
            if !equal.is_equal() {
                same = false;
                break;
            }
        }
        if same {
            rebind.value = first;
            rebind.from = Some((Lvl(0), 0));
        }
    }
    Ok(())
}

/// The locals and twins from outside a `match` that its branches change, found
/// by elaborating it once and undoing that (`lang.md` 2.7 and 2.10).
///
/// The same walk finds the tokens the branches leave (`lang.md` 2.6), where
/// there is a token to leave: one in scope where the `match` starts, or one
/// that a branch brings into scope. A `match` with neither is walked as it
/// was before there were tokens.
fn match_changes(
    ctx: &mut Ctx,
    block: ExprId,
    bodies: &[ExprId],
    expected: &Value,
) -> Elab<(Vec<crate::loops::Carried>, Option<crate::meets::Found>)> {
    let around = crate::meets::tokens_around(ctx)?;
    let (carried, found, made) = match_walk(ctx, block, bodies, expected, around)?;
    if around || !made {
        return Ok((carried, found));
    }
    let (carried, found, _) = match_walk(ctx, block, bodies, expected, true)?;
    Ok((carried, found))
}

/// One walk of a `match` that is then undone: the locals and twins it
/// changes, what its branches leave when `probes` asks, and whether it
/// brought a token into scope.
fn match_walk(
    ctx: &mut Ctx,
    block: ExprId,
    bodies: &[ExprId],
    expected: &Value,
    probes: bool,
) -> Elab<(
    Vec<crate::loops::Carried>,
    Option<crate::meets::Found>,
    bool,
)> {
    let checkpoint = ctx.checkpoint();
    let marks = ctx.changes_mark();
    let depth = ctx.depth();
    let tokens = ctx.tokens_made();
    if probes {
        crate::meets::start_probe(ctx, bodies.to_vec())?;
    }
    let made = check(ctx, block, expected);
    let found = match probes {
        true => crate::meets::end_probe(ctx),
        false => None,
    };
    let changes = ctx.take_rebinds(marks.0);
    let carried = match made {
        Ok(_) => crate::loops::carried_changes(ctx, depth, &[], &changes),
        Err(_) => Ok(Vec::new()),
    };
    let brought = ctx.tokens_made() != tokens;
    ctx.rewind(checkpoint);
    ctx.changes_back(marks);
    // A walk that failed says nothing: the `match` is elaborated where it
    // stands, and gives its error there.
    let found = match made.is_ok() {
        true => found,
        false => None,
    };
    Ok((carried?, found, brought))
}

/// Enters the body of a branch of a `match` whose branches leave a tuple:
/// the body is then checked against the type of the value, the first field
/// of what `expected` asks for, which this gives.
pub fn enter_branch(ctx: &mut Ctx, body: Option<ExprId>, expected: &Value) -> Elab<Option<Value>> {
    let Some(body) = body else {
        return Ok(None);
    };
    let Some(fixed) = ctx
        .tuple_frames()
        .last()
        .filter(|frame| frame.branches.contains(&body))
        .and_then(|frame| frame.fixed.clone())
    else {
        return Ok(None);
    };
    let Value::TupleTy(fields, _) = ctx.force(expected)? else {
        return Err(ElabError::Core(lus_core::error::CoreError::Malformed));
    };
    let first = ctx
        .cx()
        .store()
        .telescope(fields.telescope)
        .and_then(|list| list.first().map(|binder| binder.ty))
        .ok_or(ElabError::Core(lus_core::error::CoreError::BadId))?;
    let value = ctx.eval_in(&fields.env, first)?;
    let frame = TupleFrame {
        block: body,
        outer: ctx.locals_len(),
        depth: ctx.depth(),
        twins: Vec::new(),
        made: None,
        fixed: Some(fixed),
        branches: Vec::new(),
        left: Vec::new(),
    };
    ctx.tuple_frames().push(frame);
    Ok(Some(value))
}

/// Leaves the body of a branch that [`enter_branch`] entered.
pub fn leave_branch(ctx: &mut Ctx) {
    ctx.tuple_frames().pop();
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

/// The use of a part of a statement bound in front of it: its local, and
/// its type.
pub fn bound_part_use(ctx: &mut Ctx, expr: ExprId) -> Elab<Option<(TermId, Value)>> {
    let Some((level, ty)) = ctx.bound_part(expr) else {
        return Ok(None);
    };
    // A call that is no term stands in code only: one written in an erased
    // argument runs nowhere, though a binding in front of the statement
    // holds it (rule 6 of `lang.md` 1.3).
    if ctx.position() == Position::Erased && ctx.stands_in_code(expr) {
        return Err(crate::call::action_not_in_code(ctx, expr));
    }
    let origin = ctx.origin_of_expr(expr);
    let ix = level
        .to_index(ctx.depth())
        .ok_or(ElabError::Core(lus_core::error::CoreError::BadId))?;
    Ok(Some((ctx.add(Term::Var(ix), origin), ty)))
}

/// One part of a statement's value, in the order it runs (`lang.md` 2.7).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    /// A value that runs or reads a local: a call, a read, a name.
    Value(ExprId),
    /// A block with statements, a `match` or a `loop`, which may change
    /// locals and cells from outside it.
    Nested(ExprId),
}

/// Elaborates what `body` makes, and when a block, a `match` or a `loop`
/// deeper in the value of the statement changes a local or a twin from
/// outside it that a later part reads, elaborates it again in textual
/// order (`lang.md` 2.7): each part written before that block is bound in
/// front of the statement, then the block, whose changes are bound after
/// it, then the rest. The parts before it read what was there before it,
/// and the parts after it what it left. The whole value of a statement is
/// in front of it already.
fn nested_in_front(
    ctx: &mut Ctx,
    roots: &[ExprId],
    done: &[ExprId],
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    if ctx.position() == Position::Erased {
        return body(ctx);
    }
    let parts = statement_parts(ctx, roots);
    let nested: Vec<ExprId> = parts
        .iter()
        .filter_map(|part| match part {
            Part::Nested(expr) if !done.contains(expr) && ctx.block_value(*expr).is_none() => {
                Some(*expr)
            }
            _ => None,
        })
        .collect();
    // A call that writes a cell is found where it is elaborated, and a part
    // with no call holds none.
    if nested.is_empty() && !parts.iter().any(|part| holds_a_call(ctx, *part)) {
        return body(ctx);
    }
    let checkpoint = ctx.checkpoint();
    let marks = ctx.changes_mark();
    let wanted = ctx.want_types(&nested);
    let made = body(ctx);
    let heard = ctx.heard_types(&nested, wanted);
    let error = match made {
        Ok(term) => return Ok(term),
        Err(error) => error,
    };
    if !is_a_stale_read(&error) {
        return Err(error);
    }
    // The types are read before the run is taken back, as far as they need
    // nothing that run made.
    let depth = ctx.depth();
    let mut types = Vec::new();
    for (expr, ty) in heard {
        if let Some(ty) = settled(ctx, &ty, depth, 0)? {
            types.push((expr, ty));
        }
    }
    ctx.rewind(checkpoint);
    ctx.changes_back(marks);
    // A call this run found to write a cell is a part of its own now.
    let parts = statement_parts(ctx, roots);
    let mut before = Vec::new();
    for part in parts {
        let expr = match part {
            Part::Value(expr) => {
                before.push(expr);
                continue;
            }
            Part::Nested(expr) => expr,
        };
        if crate::writers::is_known(ctx, expr) {
            if done.contains(&expr) {
                before.push(expr);
                continue;
            }
            let ty = types
                .iter()
                .find(|(found, _)| *found == expr)
                .map(|(_, ty)| ty.clone());
            let mut done = done.to_vec();
            done.push(expr);
            return bind_in_order(ctx, &before, (expr, ty.as_ref()), (roots, &done), body);
        }
        let ty = types
            .iter()
            .find(|(found, _)| *found == expr)
            .map(|(_, ty)| ty.clone());
        let Some(ty) = ty else {
            before.push(expr);
            continue;
        };
        if !nested.contains(&expr) || !changes_outside(ctx, expr, &ty)? {
            before.push(expr);
            continue;
        }
        let mut done = done.to_vec();
        done.push(expr);
        return bind_in_order(ctx, &before, (expr, Some(&ty)), (roots, &done), body);
    }
    Err(error)
}

/// The parts of the value of a statement, in the order they run. A root
/// that is a block, a `match` or a loop is in front of its statement
/// already.
fn statement_parts(ctx: &mut Ctx, roots: &[ExprId]) -> Vec<Part> {
    let mut parts = Vec::new();
    if let Some(ast) = ctx.ast() {
        for root in roots {
            if is_nested(ast, *root) {
                continue;
            }
            parts_of(ctx, ast, *root, &mut parts);
        }
    }
    parts
}

/// Whether a part holds a call where its statement runs it: only a call
/// may write a cell (`lang.md` 4.6).
fn holds_a_call(ctx: &Ctx, part: Part) -> bool {
    let (Part::Value(expr) | Part::Nested(expr)) = part;
    let Some(ast) = ctx.ast() else {
        return false;
    };
    let mut todo = vec![NodeId::Expr(expr)];
    // The walk is bounded by the size of the tree the parser made.
    let mut left = 1usize << 20;
    while let Some(node) = todo.pop() {
        left = left.saturating_sub(1);
        if left == 0 {
            return false;
        }
        if let NodeId::Expr(at) = node {
            match *ast.expr(at) {
                Expr::Lambda { .. } | Expr::Function(_) => continue,
                Expr::Call { head, .. } if !matches!(ast.expr(head), Expr::Ctor(_)) => {
                    return true;
                }
                _ => {}
            }
        }
        todo.extend(ast.children(node));
    }
    false
}

/// Whether an error is the refusal of a read of what a block, a `match` or
/// a `loop` inside an expression changed.
fn is_a_stale_read(error: &ElabError) -> bool {
    let ElabError::Plain(diagnostic) = error else {
        return false;
    };
    [
        STALE_IN_A_STATEMENT,
        crate::twins::IN_A_BRANCH,
        crate::loops::LOOP_INSIDE,
        crate::writers::WRITER_IN_PLACE,
    ]
    .iter()
    .any(|why| diagnostic.message.ends_with(why))
}

/// A type as it stands once every unknown in it is solved, when it is made
/// of type formers, constructors, numbers, globals, and locals below `depth`
/// and their fields only: such a value outlives the run that found it.
pub(crate) fn settled(ctx: &mut Ctx, ty: &Value, depth: Lvl, rec: u32) -> Elab<Option<Value>> {
    use lus_core::value::{Elim, Head};
    if rec > 64 {
        return Ok(None);
    }
    let forced = ctx.force(ty)?;
    Ok(match &forced {
        Value::TypeCon(id, list) => {
            settled_all(ctx, list, depth, rec)?.map(|made| Value::TypeCon(*id, made.into()))
        }
        Value::Ctor(id, list) => {
            settled_all(ctx, list, depth, rec)?.map(|made| Value::Ctor(*id, made.into()))
        }
        Value::Nat(_) | Value::U64(_) | Value::Str(_) => Some(forced.clone()),
        Value::Rigid(head, spine) => {
            let below = match head {
                Head::Var(level) => *level < depth,
                Head::Global(_) => true,
                _ => false,
            };
            if !below {
                return Ok(None);
            }
            let mut made = Vec::with_capacity(spine.len());
            for elim in spine {
                let list = match elim {
                    Elim::App(list) => list,
                    Elim::Proj(number, name) => {
                        made.push(Elim::Proj(*number, *name));
                        continue;
                    }
                    _ => return Ok(None),
                };
                match settled_all(ctx, list, depth, rec)? {
                    Some(list) => made.push(Elim::App(list.into())),
                    None => return Ok(None),
                }
            }
            Some(Value::Rigid(head.clone(), made))
        }
        Value::Array(parts) => {
            let elem = settled(ctx, &parts.0, depth, rec + 1)?;
            let len = settled(ctx, &parts.1, depth, rec + 1)?;
            match (elem, len) {
                (Some(elem), Some(len)) => Some(Value::Array(std::rc::Rc::new((elem, len)))),
                _ => None,
            }
        }
        _ => None,
    })
}

/// [`settled`] of each value of a list, or `None` when one is not.
fn settled_all(ctx: &mut Ctx, list: &[Value], depth: Lvl, rec: u32) -> Elab<Option<Vec<Value>>> {
    let mut made = Vec::with_capacity(list.len());
    for one in list {
        match settled(ctx, one, depth, rec + 1)? {
            Some(one) => made.push(one),
            None => return Ok(None),
        }
    }
    Ok(Some(made))
}

/// Binds each part in front, in order, then the block, then the rest.
fn bind_in_order(
    ctx: &mut Ctx,
    before: &[ExprId],
    (nested, ty): (ExprId, Option<&Value>),
    (roots, done): (&[ExprId], &[ExprId]),
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let Some((&first, rest)) = before.split_first() else {
        let mut after = |ctx: &mut Ctx| nested_in_front(ctx, roots, done, body);
        // A call that writes a cell leaves its changes in its tuple, as a
        // block does (`lang.md` 2.7).
        if crate::writers::is_known(ctx, nested) {
            return crate::writers::call_in_front(ctx, nested, ty, &mut after);
        }
        let Some(ty) = ty else {
            return Err(ElabError::Core(lus_core::error::CoreError::BadId));
        };
        return block_in_front(ctx, (nested, ty), Front::Expected(ty.clone()), &mut after);
    };
    if ctx.bound_part(first).is_some() {
        return bind_in_order(ctx, rest, (nested, ty), (roots, done), body);
    }
    let origin = ctx.origin_of_expr(first);
    let (term, found) = infer(ctx, first)?;
    let ty_term = ctx.quote(&found)?;
    let value = ctx.eval(term)?;
    let locals = ctx.locals_len();
    let level = bring(ctx, None, crate::twins::HIDDEN, found.clone(), term, value)?;
    ctx.set_bound_part(first, Some((level, found)));
    let made = bind_in_order(ctx, rest, (nested, ty), (roots, done), body);
    ctx.set_bound_part(first, None);
    ctx.truncate_locals(locals);
    let inner = made?;
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: crate::twins::HIDDEN,
        ty: ty_term,
        written: Written::None,
        twin_of: None,
        value: term,
        body: inner,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// Whether a block, a `match` or a `loop` changes a local or a twin from
/// outside it, found by elaborating it once and undoing that.
fn changes_outside(ctx: &mut Ctx, expr: ExprId, ty: &Value) -> Elab<bool> {
    let checkpoint = ctx.checkpoint();
    let marks = ctx.changes_mark();
    let made = check(ctx, expr, ty);
    let changed = !ctx.take_rebinds(marks.0).is_empty();
    ctx.rewind(checkpoint);
    ctx.changes_back(marks);
    Ok(made.is_ok() && changed)
}

/// A block with statements, a `match` or a `loop`.
fn is_nested(ast: &Ast, expr: ExprId) -> bool {
    match ast.expr(expr) {
        Expr::Block { stmts, .. } => !stmts.is_empty(),
        Expr::Match { .. } | Expr::Loop(_) => true,
        _ => false,
    }
}

/// Whether an expression holds one of [`is_nested`], or a call known to
/// write a cell, where its statement runs it: not in a lambda or a
/// function, which run elsewhere.
fn holds_nested(ctx: &Ctx, ast: &Ast, expr: ExprId) -> bool {
    let mut todo = vec![NodeId::Expr(expr)];
    // The walk is bounded by the size of the tree the parser made.
    let mut left = 1usize << 20;
    while let Some(node) = todo.pop() {
        left = left.saturating_sub(1);
        if left == 0 {
            return false;
        }
        if let NodeId::Expr(at) = node {
            if is_nested(ast, at) || ctx.writer_is_known(at) {
                return true;
            }
            if matches!(ast.expr(at), Expr::Lambda { .. } | Expr::Function(_)) {
                continue;
            }
        }
        todo.extend(ast.children(node));
    }
    false
}

/// The parts of an expression in the order they run: a part that holds no
/// block is one value, and one that holds a block is taken apart down to
/// it. A literal, a constructor, a name of no runtime local and a hoisted
/// operator read nothing a block changes, and a lambda runs elsewhere.
fn parts_of(ctx: &Ctx, ast: &Ast, expr: ExprId, found: &mut Vec<Part>) {
    if is_nested(ast, expr) {
        found.push(Part::Nested(expr));
        return;
    }
    if ctx.operator(expr).is_some() {
        return;
    }
    // A call that writes a cell runs its arguments, then is bound in front
    // of its statement as a block is (`lang.md` 2.7).
    if ctx.writer_is_known(expr) {
        if let Expr::Call { args, .. } = *ast.expr(expr) {
            for arg in ast.args(args) {
                if holds_nested(ctx, ast, arg.value) {
                    parts_of(ctx, ast, arg.value, found);
                }
            }
        }
        found.push(Part::Nested(expr));
        return;
    }
    match *ast.expr(expr) {
        // A lend reads nothing: it names a cell.
        Expr::Ref(_) | Expr::Mut { .. } => {}
        Expr::Number(_)
        | Expr::Str(_)
        | Expr::Ctor(_)
        | Expr::Hole
        | Expr::Lambda { .. }
        | Expr::Function(_) => {}
        Expr::Name(name) => {
            let runs = ctx
                .lookup_local(name.sym)
                .and_then(|at| ctx.local(at))
                .is_some_and(|local| local.mark != Some(lus_core::ids::Mark::Erased));
            if runs {
                found.push(Part::Value(expr));
            }
        }
        Expr::Call { head, args } if matches!(ast.expr(head), Expr::Ctor(_)) => {
            for arg in ast.args(args) {
                parts_of(ctx, ast, arg.value, found);
            }
        }
        Expr::Tuple(elems) => {
            for elem in ast.args(elems) {
                parts_of(ctx, ast, elem.value, found);
            }
        }
        Expr::Block {
            stmts,
            tail: Some(tail),
        } if stmts.is_empty() => parts_of(ctx, ast, tail, found),
        _ if !holds_nested(ctx, ast, expr) => found.push(Part::Value(expr)),
        Expr::Call { args, .. } => {
            for arg in ast.args(args) {
                parts_of(ctx, ast, arg.value, found);
            }
        }
        Expr::Path { base, .. } | Expr::Deref(base) => parts_of(ctx, ast, base, found),
        Expr::Index { base, index } => {
            parts_of(ctx, ast, base, found);
            parts_of(ctx, ast, index, found);
        }
        // Anything else that holds a block is taken whole: the block stays
        // where it stands.
        _ => found.push(Part::Value(expr)),
    }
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
    if let Some(fixed) = &frame.fixed {
        return branch_tuple(ctx, value, expected, fixed, origin);
    }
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
    let tuple = crate::loops::value_first(
        ctx,
        (tuple_ty, expected),
        value,
        terms.get(1..).unwrap_or(&[]),
        origin,
    )?;
    let ty = ctx.eval(tuple_ty)?;
    let fields = fields.into_iter().map(|(rebind, _)| rebind).collect();
    if let Some(frame) = ctx.tuple_frames().last_mut() {
        frame.made = Some(Tupled { ty, fields });
    }
    Ok(tuple)
}

/// The tuple a branch of a `match` leaves: its value, then each local and
/// twin the branches change as this one leaves it (`lang.md` 2.7).
fn branch_tuple(
    ctx: &mut Ctx,
    value: TermId,
    expected: &Value,
    fixed: &[crate::loops::Carried],
    origin: Origin,
) -> Elab<TermId> {
    let mut terms = Vec::with_capacity(fixed.len() + 1);
    terms.push(value);
    for one in fixed {
        terms.push(crate::loops::carried_now(ctx, one, origin)?);
    }
    let first = ctx.quote(expected)?;
    let tuple_ty = crate::loops::carried_tuple(ctx, first, fixed, &[], origin)?;
    let mut left = Vec::with_capacity(fixed.len());
    for term in terms.iter().skip(1) {
        left.push(ctx.eval(*term)?);
    }
    let tuple = crate::loops::value_first(
        ctx,
        (tuple_ty, expected),
        value,
        terms.get(1..).unwrap_or(&[]),
        origin,
    )?;
    let ty = ctx.eval(tuple_ty)?;
    let fields = fixed.iter().map(crate::loops::Carried::rebind).collect();
    let frames = ctx.tuple_frames();
    if let Some(frame) = frames.last_mut() {
        frame.made = Some(Tupled { ty, fields });
    }
    // The `match` the branch is in hears what it left.
    let below = frames.len().checked_sub(2);
    if let Some(frame) = below.and_then(|at| frames.get_mut(at)) {
        frame.left.push(left);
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
pub(crate) fn innermost_loop(ctx: &Ctx) -> Option<lus_core::ids::Lvl> {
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

/// The statements of a block, in order.
///
/// A request of the first statement may need a token in scope taken apart
/// (`lang.md` 4.6). That is a pattern binding in front of the statement, so
/// the statement is elaborated again under it, from the scope as it stood
/// before the first attempt.
fn statements(
    ctx: &mut Ctx,
    block: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    expected: &Value,
) -> Elab<TermId> {
    if !crate::tokens::holds_any(ctx) {
        return statements_in_scope(ctx, block, stmts, tail, expected);
    }
    let checkpoint = ctx.checkpoint();
    let changes = ctx.changes_mark();
    match statements_in_scope(ctx, block, stmts, tail, expected) {
        Err(ElabError::Open(opening)) => {
            ctx.rewind(checkpoint);
            ctx.changes_back(changes);
            crate::tokens::open(ctx, &opening, expected, &mut |ctx| {
                statements(ctx, block, stmts, tail, expected)
            })
        }
        // A content that a request asks empty is forgotten in front of the
        // statement, which is elaborated again after it (`lang.md` 2.10).
        Err(ElabError::Forget(forgetting)) => {
            ctx.rewind(checkpoint);
            ctx.changes_back(changes);
            crate::memory::forget(ctx, &forgetting, &mut |ctx| {
                statements(ctx, block, stmts, tail, expected)
            })
        }
        other => other,
    }
}

/// The statements of a block, in the scope as it stands. Each one is a
/// hoist point: the operators under it are bound in front of it and of
/// everything that follows it, so the point wraps the statement and the
/// rest together.
///
/// The tail is a hoist point of its own, after the last statement.
fn statements_in_scope(
    ctx: &mut Ctx,
    block: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    expected: &Value,
) -> Elab<TermId> {
    // The statement before ends here: a token it asks that waited on an
    // unknown is found now (`lang.md` 4.6).
    let floor = ctx.request_floor();
    crate::tokens::settle_statement(ctx, floor)?;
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
            // The cells of the locals whose scope ends here end before the
            // block gives what it gives (`lang.md` 2.10).
            return crate::memory::end_cells(ctx, block, &mut |ctx| {
                let mut unit = |ctx: &mut Ctx, expected: &Value| no_value(ctx, block, expected);
                if let Some(made) = crate::loops::exit_no_value(ctx, block, expected, &mut unit)? {
                    return Ok(made);
                }
                if let Some(made) = crate::writers::exit_no_value(ctx, block, &mut unit)? {
                    return Ok(made);
                }
                let made = no_value(ctx, block, expected)?;
                crate::tokens::settle_statement(ctx, floor)?;
                tupled(ctx, block, made, expected)
            });
        };
        let origin = ctx.origin_of_expr(tail);
        let mut inner = |ctx: &mut Ctx| {
            crate::places::bounds_before(ctx, &[tail], origin, &mut |ctx| {
                nested_in_front(ctx, &[tail], &[], &mut |ctx| {
                    // The cells of the locals whose scope gives its value
                    // here end before it is given (`lang.md` 2.10).
                    crate::memory::end_cells(ctx, tail, &mut |ctx| {
                        let made = tail_value(ctx, tail, expected)?;
                        // The value of the block is an exit: what it asks is
                        // found here (`lang.md` 2.5 and 4.6).
                        let floor = ctx.request_floor();
                        crate::tokens::settle_statement(ctx, floor)?;
                        tupled(ctx, block, made, expected)
                    })
                })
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
    let mut roots = roots_of(ctx, stmt);
    // What the target of a write through an address runs comes first.
    if let Stmt::Write { target, .. } = ctx.stmt(stmt) {
        let mut parts = crate::memory::target_parts(ctx, target);
        parts.append(&mut roots);
        roots = parts;
    }
    let names = operator_binding(ctx, stmt);
    let runs = runs_of(ctx, stmt);
    let origin = ctx.origin_of_stmt(stmt);
    // The bound of an index runs in front of the statement (`lang.md`
    // 2.10): an index that is a name or a number is bound before the
    // operators of the statement, which may read it, and an index that is
    // an operator right after that operator.
    let mut inner = |ctx: &mut Ctx| {
        crate::places::bounds_before(ctx, &runs, origin, &mut |ctx| {
            nested_in_front(ctx, &roots, &[], &mut |ctx| {
                one_statement(ctx, block, stmt, rest, tail, expected)
            })
        })
    };
    let own = own_value(ctx, stmt);
    let mut body =
        |ctx: &mut Ctx| hoist::point_of(ctx, &roots, names, own, Some(expected), &mut inner);
    let mut bounded = |ctx: &mut Ctx| crate::places::bounds_before(ctx, &runs, origin, &mut body);
    let target = match ctx.stmt(stmt) {
        Stmt::Write { target, .. } => Some(target),
        _ => None,
    };
    let mut whole =
        |ctx: &mut Ctx| crate::cells::forgets_before(ctx, &runs, target, origin, &mut bounded);
    match front_of(ctx, stmt) {
        Some((value, front)) => block_in_front(ctx, (value, expected), front, &mut whole),
        None => whole(ctx),
    }
}

/// A local array is a row of cells, and its twin is bound right after it:
/// the contents of the value it was made with, each cell full (`lang.md`
/// 2.10). Its cells are then read and written as a parameter's are.
fn local_array_twin(ctx: &mut Ctx, level: lus_core::ids::Lvl, ty: &Value, made: Value) -> Elab<()> {
    // Where an address is a value, a local array is a local with an address.
    if crate::memory::addresses_are_values(ctx) {
        return Ok(());
    }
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
    // A result with no field in the program has nothing to write: the body
    // has no value, and the result is found at this exit (`lang.md` 2.5).
    if let Some(found) = crate::tokens::found_result(ctx, origin, expected)? {
        return Ok(found);
    }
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
pub(crate) fn tail_value(ctx: &mut Ctx, tail: ExprId, expected: &Value) -> Elab<TermId> {
    // The end of a path is asked what the path leaves, whatever the place
    // asks of its value (`lang.md` 2.6 and 2.14).
    if let Some(term) = crate::loops::exit_leaf(ctx, tail, expected)? {
        return Ok(term);
    }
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
            // A local with an address is written through its access.
            if crate::memory::writes_a_cell(ctx, target) {
                return None;
            }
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
        // Not read yet: `hoist::extern_of` refuses them where they stand.
        BinOp::Mul
        | BinOp::Rem
        | BinOp::Shl
        | BinOp::Shr
        | BinOp::BitAnd
        | BinOp::BitXor
        | BinOp::BitOr => None,
    }
}

/// The value a statement binds itself: the whole value of `x = e;`, of
/// `mut x = e;` and of `e;`. A call of an action there is the binding of
/// the source (`lang.md` 2.7). The value of a binding with a pattern or
/// with exits is the scrutinee of a `match`, which is a path, so a call
/// there is bound in front like any other.
fn own_value(ctx: &Ctx, stmt: StmtId) -> Option<ExprId> {
    match ctx.stmt(stmt) {
        Stmt::Let {
            pat,
            value,
            exits: None,
            ..
        } => match ctx.pat(pat) {
            Pat::Name(_) => Some(value),
            _ => None,
        },
        Stmt::Write { target, value } => match ctx.expr(target) {
            Expr::Name(_) if !crate::memory::writes_a_cell(ctx, target) => Some(value),
            _ => None,
        },
        Stmt::Expr(value) => Some(value),
        _ => None,
    }
}

/// Brings the value of a binding into scope. A binding is transparent: its
/// name stands for its value. One whose value is a call that is no term has
/// no definition: its name is a new value, which only the result type of the
/// call speaks of (`lang.md` 2.7 and rule 6 of 1.3).
pub(crate) fn bring(
    ctx: &mut Ctx,
    sym: Option<Symbol>,
    name: lus_core::ids::Name,
    ty: Value,
    term: TermId,
    made: Value,
) -> Elab<Lvl> {
    if lus_core::eval::gives_a_new_value(ctx.cx(), ctx.env(), term, 0)? {
        return Ok(ctx.push_bound(sym, name, ty, None));
    }
    Ok(ctx.push_defined(sym, name, ty, made))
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
                let name = ctx.no_name();
                return fact_of_statement(ctx, value, (origin, name), &mut |ctx| {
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
                // rest of the block. The value is a statement of its own
                // before it, so what it asks is found first (`lang.md` 4.6).
                let floor = ctx.request_floor();
                crate::tokens::settle_statement(ctx, floor)?;
                let first = ctx.locals_len();
                let nodes = scope_nodes(rest, tail);
                let mut body = |ctx: &mut Ctx| {
                    crate::memory::with_cells(ctx, first, &nodes, block, origin, &mut |ctx| {
                        statements(ctx, block, rest, tail, expected)
                    })
                };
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
                let level = bring(
                    ctx,
                    Some(bound.sym),
                    text,
                    scrutinee_ty.clone(),
                    scrutinee,
                    made.clone(),
                )?;
                if written != Written::Ghost {
                    local_array_twin(ctx, level, &scrutinee_ty, made)?;
                }
            }
            // A local whose address is taken in the rest of the block, or
            // that holds an array, is a cell from here (`lang.md` 2.10).
            let first = ctx.locals_len().saturating_sub(1);
            let nodes = scope_nodes(rest, tail);
            let body = crate::memory::with_cells(ctx, first, &nodes, block, origin, &mut |ctx| {
                statements(ctx, block, rest, tail, expected)
            })?;
            Ok(binding_term(
                ctx, text, ty, written, scrutinee, body, origin,
            ))
        }
        // A statement is never the value of its block: that is the tail
        // (`lang.md` 2.1).
        Stmt::Expr(value) => {
            let asked = ctx.asked_tokens();
            let (term, ty) = infer(ctx, value)?;
            // What a call gives and nothing names stays in scope
            // (`lang.md` 2.7). A result that holds a token is written as
            // the call that gave it, which is how an error names the token.
            let name = match crate::tokens::gives_tokens(ctx, &ty)? {
                true => crate::tokens::name_of_call(ctx, value, term, asked),
                false => ctx.no_name(),
            };
            fact_of_statement(ctx, (value, term, ty), (origin, name), &mut |ctx| {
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
            // A write through an address is a call of `memory.lus`
            // (`lang.md` 2.10).
            if let Some(made) =
                crate::memory::write_statement(ctx, target, value, origin, expected, &mut |ctx| {
                    statements(ctx, block, rest, tail, expected)
                })?
            {
                return Ok(made);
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
            let (scrutinee, scrutinee_ty) = written_value(ctx, target, value)?;
            binding_of_no_value(ctx, value, &scrutinee_ty)?;
            if !steps.is_empty() {
                let mut body = |ctx: &mut Ctx| statements(ctx, block, rest, tail, expected);
                let written = (scrutinee, &scrutinee_ty);
                return opened::rebind_target(ctx, stmt, (base, &steps), written, &mut body);
            }
            // The type of a cell may change by a write, and its layout may
            // not (`lang.md` 2.7 and 4.6).
            let before = ctx
                .lookup_local(base.sym)
                .and_then(|at| ctx.local(at))
                .filter(|local| {
                    local.kind.binds() && local.mark != Some(lus_core::ids::Mark::Erased)
                })
                .map(|local| local.ty.clone());
            if let Some(before) = before
                && crate::roles::class_here(ctx, &before)? != lus_core::class::Class4::Zero
                && !crate::cells::fits(ctx, &before, &scrutinee_ty)?
            {
                let at = ctx.expr_loc(value);
                return Err(crate::cells::does_not_fit(ctx, at, &before, &scrutinee_ty));
            }
            let text = ctx.name(base.sym);
            let ty = ctx.quote(&scrutinee_ty)?;
            let made = ctx.eval(scrutinee)?;
            bring(ctx, Some(base.sym), text, scrutinee_ty, scrutinee, made)?;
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

/// The rest of a block after one of its statements: the scope of what the
/// statement binds.
fn scope_nodes(rest: &[StmtId], tail: Option<ExprId>) -> Vec<NodeId> {
    let mut nodes: Vec<NodeId> = rest.iter().map(|stmt| NodeId::Stmt(*stmt)).collect();
    nodes.extend(tail.map(NodeId::Expr));
    nodes
}

/// The value of `mut path = e;` on a local or a field of one. A value with
/// no type of its own, a number or a constructor, takes the type the
/// target has now; any other value keeps its own, which may differ from
/// the target's where the layout does not (`lang.md` 2.7 "Writes").
fn written_value(ctx: &mut Ctx, target: ExprId, value: ExprId) -> Elab<(TermId, Value)> {
    if !takes_the_target_type(ctx, value) {
        return infer(ctx, value);
    }
    let (_, ty) = infer(ctx, target)?;
    let term = check(ctx, value, &ty)?;
    Ok((term, ty))
}

/// Whether an expression has no type of its own, so a write gives it the
/// type of the target (`lang.md` 2.3).
fn takes_the_target_type(ctx: &Ctx, expr: ExprId) -> bool {
    match ctx.expr(expr) {
        Expr::Number(_) | Expr::Ctor(_) | Expr::Tuple(_) | Expr::Lambda { .. } => true,
        Expr::Call { head, .. } => matches!(ctx.expr(head), Expr::Ctor(_)),
        _ => false,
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
    (origin, name): (Origin, Name),
    rest: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let (expr, term, ty) = value;
    let ty_term = ctx.quote(&ty)?;
    let made = ctx.eval(term)?;
    bring(ctx, None, name, ty, term, made)?;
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
        Written::Ghost => Some(ctx.set_erased(ErasedAs::Binding)),
        _ => None,
    };
    let term = check(ctx, value, &ty);
    if let Some(was) = was {
        ctx.set_position(was);
    }
    Ok((term?, ty, written))
}
