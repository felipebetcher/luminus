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

use lus_term::error::CoreError;

use lus_core::quote::{QuoteMode, quote};
use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{Loc, Span};
use lus_syntax::ast::{Ast, Expr, ExprId, Ident, NodeId, Pat, Range, Stmt, StmtId};
use lus_syntax::intern::Symbol;
use lus_term::ids::{Ix, Name, Origin, TermId, TypeConId};
use lus_term::term::{Binder, LetData, MatchData, Term, Written};

use crate::changes::Branched;
use crate::ctx::{Ctx, ErasedAs, InFront, LocalKind, Position, Stale, StaleKind};
use crate::error::{Elab, ElabError};
use crate::expr::{check, check_against, infer};
use crate::hoist;
use crate::holes::decides_a_hole;
use crate::hypotheses::Anonymous;
use crate::opened;
use crate::operator;
use crate::path::Selector;
use crate::pattern;
use lus_term::ids::Lvl;
use lus_term::library::Known;

/// `{ stmts tail }` against the type its place asks for. The expected type
/// goes to the tail, or to the `Unit` of a block with no tail.
///
/// # Cost
///
/// The statements are elaborated in order, each with the rest of the block
/// elaborated inside it ([`statements`] nests them), so the recursion is as deep as
/// the block is long, and each statement is a hoist point, a retry point and a
/// point where the facts of the tokens in scope are stated (see
/// [`crate::moves::statement`], [`crate::facts::stated`],
/// [`crate::hoist::point_of`]), each once per statement.
///
/// Work done on more than the statement, once per statement:
///
/// - [`made_type`] runs three times for each statement, and when the block ends
///   in a hidden tuple it quotes the expected type and the tuple type each time:
///   the size of that type, for every statement.
/// - A binding that may be a cell passes the rest of the block to
///   `crate::memory::with_cells`, which reads the rest of the block for the use of
///   its address ([`scope_nodes`] copies the list of what remains, and the scan
///   of it is the rest of the block): a block of `n` bindings reads the square of
///   `n` statements.
/// - A rebind that no statement binds is looked up in the rest of the block
///   ([`mentioned_after`]), also a read of all that remains.
///
/// Work done on the statement and the rest of it together: when a statement
/// holds a call that is no term, or a block, a `match` or a loop inside an
/// expression, or a request that needs a move, the statement is undone and
/// elaborated again with that part bound in front
/// ([`crate::moves::statement`]), and since the rest of the block is inside it, the
/// rest is elaborated again too. A statement that retries `k` times costs the
/// rest of the block `k + 1` times, and a block in which each of `m` statements
/// retries once costs the last of them `2^m` times.
///
/// A block that is the whole value of a statement is elaborated first to find
/// the locals it changes and the tokens it leaves, and that elaboration is undone
/// ([`in_front`]); it is then elaborated again where it stands. Each level of
/// such blocks doubles the work of the ones inside: a nest of `d` of them
/// elaborates the innermost `2^d` times.
///
/// # Called by
///
/// [`infer_block`], `crate::expr::check_form`.
pub fn check_block<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    stmts: Range<StmtId>,
    tail: Option<ExprId>,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    if let Some((term, found)) = in_front_value(ctx, expr)? {
        let origin = ctx.origin_of_expr(expr);
        return check_against(ctx, term, &found, expected, origin);
    }
    // A block in front of its statement is the body of a branch: each
    // expression in tail position ends a path (`lang.md` 2.6, 2.7).
    if ctx.own_path() == Some(expr) {
        ctx.set_own_path(None);
        let path = crate::meets::enter_path(ctx, Some(expr), expected)?;
        let made = match enter_branch(ctx, Some(expr), expected) {
            Ok(Some(value)) => {
                let made = check_block(ctx, expr, stmts, tail, &value);
                leave_branch(ctx);
                made
            }
            Ok(None) => check_block(ctx, expr, stmts, tail, expected),
            Err(error) => Err(error),
        };
        if path {
            crate::meets::leave_path(ctx);
        }
        return made;
    }
    let list = ctx.stmt_list(stmts);
    let outer = ctx.locals_len();
    let depth = ctx.depth();
    // What a statement outside rebinds is bound after that statement, so
    // the block sets it aside. What that statement changed before the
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
    ctx.block_ends().push(BlockEnd {
        block: expr,
        outer,
        written: Vec::new(),
        left: list.len(),
    });
    let made = statements(ctx, expr, &list, tail, expected);
    let at_end = ctx
        .block_ends()
        .pop()
        .map(|end| end.written)
        .unwrap_or_default();
    ctx.set_request_floor(floor);
    let left = ctx.take_rebinds(0);
    ctx.take_stale(StaleKind::Statement);
    ctx.take_stale(StaleKind::Block(expr));
    let written: Vec<crate::changes::Rebind> = match &made {
        Ok(_) => {
            let at = ctx.expr_loc(expr);
            let mut written: Vec<crate::changes::Rebind> =
                written_outside(ctx, (outer, depth), &left, at)?
                    .into_iter()
                    .map(|(rebind, _)| rebind)
                    .collect();
            // A local the block wrote that is not in scope here any more:
            // its value is the block's, read where the block's tuple is
            // built, and nowhere else.
            // Its type is the one it had where that end was reached: a write
            // may have changed it (`lang.md` 2.7).
            for (sym, ty) in at_end {
                let known = written.iter().chain(&left).any(|had| had.local == sym);
                let Some(level) = local_level(ctx, sym) else {
                    continue;
                };
                if known || level >= depth {
                    continue;
                }
                written.push(crate::changes::Rebind {
                    name: ctx.name(sym),
                    ty,
                    value: Value::var(level),
                    branch: Some(Branched {
                        at,
                        why: NOT_A_COPY,
                    }),
                    local: sym,
                    from: None,
                });
            }
            written
        }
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
    // The value of a local from outside the block that the block wrote is
    // the one the block left (`lang.md` 2.7): it goes on to the statement
    // that holds the block, which binds it after it.
    let looped = innermost_loop(ctx);
    let at = ctx.expr_loc(expr);
    for mut rebind in written.into_iter().chain(left) {
        if in_the_tuple(&carried, &rebind) {
            continue;
        }
        let Some(head) = local_level(ctx, rebind.local) else {
            continue;
        };
        // A local of the block is gone with it.
        if head >= depth {
            continue;
        }
        if rebind.branch.is_none() && looped.is_some_and(|level| head < level) {
            // A loop body runs again and again, and which run is the last
            // is decided at run time: its change is one path of several,
            // as a branch's is.
            rebind.branch = Some(Branched {
                at,
                why: crate::changes::IN_A_BRANCH,
            });
        }
        if rebind.branch.is_none() && !reads_outside(ctx, &rebind)? {
            // The new value names a local of the block, which the
            // statement after it cannot bind: the local after the block is
            // not read until that is built.
            rebind.branch = Some(Branched {
                at,
                why: NOT_A_COPY,
            });
        }
        // The rest of the statement around the block runs before the
        // statement binds the change (`lang.md` 2.7).
        ctx.note_stale(Stale {
            local: head,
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

/// A block whose changes to locals from outside it leave it in a
/// hidden tuple beside its value, which the statement that holds it binds
/// (`lang.md` 2.7).
///
/// # Invariants
///
/// At most one frame stands for a block or a `match` being elaborated, and
/// frames are pushed and popped around that elaboration only, so the last frame
/// is the innermost. `made` is set once the value of the construct is reached;
/// for a branch, `owner` is the place in the stack of the frame that lists its
/// body, which `left` of that frame hears. `outer` and `depth` are the number of
/// locals and the depth where it started: anything past them is its own.
#[derive(Clone)]
pub struct TupleFrame<'r> {
    /// The block.
    pub block: ExprId,
    /// The locals in scope where it starts.
    outer: usize,
    /// The depth where it starts: a local under it is the block's own.
    depth: Lvl,
    /// What its value made, once it is reached.
    made: Option<Tupled<'r>>,
    /// For a `match` and for each of its branches: the locals every branch
    /// leaves in its tuple, in order.
    fixed: Option<Vec<crate::loops::Carried<'r>>>,
    /// For a `match`: the bodies of its branches. For a block: the block,
    /// and the branches after `else` of its bindings with exits.
    branches: Vec<ExprId>,
    /// For a `match`: what each branch left in each field after the value.
    left: Vec<Vec<Value<'r>>>,
    /// For a branch: the place in the stack of the frame that lists it,
    /// which hears what the branch left.
    owner: Option<usize>,
}

/// The ends of a block that each give a value of it: the block itself, its
/// last expression, and each branch after `else` of a binding with exits
/// among its statements (`lang.md` 2.7).
fn block_ends<'r>(ctx: &Ctx<'_, 'r>, block: ExprId, stmts: Range<StmtId>) -> Vec<ExprId> {
    let mut ends = vec![block];
    let Some(ast) = ctx.ast() else {
        return ends;
    };
    for stmt in ctx.stmt_list(stmts) {
        if let Stmt::Let {
            exits: Some(exits), ..
        } = ctx.stmt(stmt)
        {
            ends.extend(ast.branches(exits).iter().map(|branch| branch.body));
        }
    }
    ends
}

/// A block being elaborated: where it starts, and the locals from outside
/// it that it wrote, read where it ends. Its statements are elaborated each
/// around the rest of the block, so a change a statement binds around what
/// follows it, a hoisted operator's or an inner block's, is in scope only
/// there, at the end, and gone when the block's statements return
/// (`lang.md` 2.7).
///
/// # Invariants
///
/// `written` holds each local from outside the block once, with the type it has
/// where an end of the block was reached; the entry of a block is on the stack
/// only while its statements are elaborated, and the last entry is the
/// innermost.
pub struct BlockEnd<'r> {
    block: ExprId,
    outer: usize,
    written: Vec<(Symbol, Value<'r>)>,
    /// How many statements are left from the one being elaborated, that
    /// one included: none for the value of the block.
    left: usize,
}

/// The innermost block whose statements are being elaborated.
///
/// # Called by
///
/// `crate::memory::bind_alloca`, `crate::hoist::cells_of_binding`.
pub fn innermost_block<'r>(ctx: &mut Ctx<'_, 'r>) -> Option<ExprId> {
    ctx.block_ends().last().map(|end| end.block)
}

/// The innermost block whose statements are being elaborated, and how many
/// of them are left from the one being elaborated, that one included.
///
/// # Called by
///
/// [`Ctx::wait_on`].
pub fn innermost_statement<'r>(ctx: &mut Ctx<'_, 'r>) -> Option<(ExprId, usize)> {
    ctx.block_ends().last().map(|end| (end.block, end.left))
}

/// Notes, at an end of `block`, the locals from outside it that it wrote,
/// with the type each has there. Not what it holds: that is read where the
/// block's tuple is built, and reading it here would count a use of it.
fn note_block_end<'r>(ctx: &mut Ctx<'_, 'r>, block: ExprId) {
    let Some(outer) = ctx
        .block_ends()
        .last()
        .filter(|end| end.block == block)
        .map(|end| end.outer)
    else {
        return;
    };
    let mut found = Vec::new();
    for sym in names_written(ctx, outer) {
        let ty = ctx
            .lookup_local(sym)
            .and_then(|index| ctx.local(index))
            .map(|local| local.ty);
        if let Some(ty) = ty {
            found.push((sym, ty));
        }
    }
    if let Some(end) = ctx.block_ends().last_mut() {
        for (sym, ty) in found {
            if !end.written.iter().any(|(had, _)| *had == sym) {
                end.written.push((sym, ty));
            }
        }
    }
}

/// The names of the locals in scope from `outer` on that are a local from
/// before it written again: a binding never takes a name in scope
/// (LUS2032), so each is a write, the newest first. A token the checker
/// gave back under the name of the one it took is no write
/// ([`crate::ctx::Local::given_back`]).
fn names_written<'r>(ctx: &Ctx<'_, 'r>, outer: usize) -> Vec<Symbol> {
    let mut found: Vec<Symbol> = Vec::new();
    let inner = ctx.locals().get(outer..).unwrap_or_default();
    for local in inner.iter().rev() {
        let Some(sym) = local.sym else {
            continue;
        };
        // A token the checker gave back under its name was not written.
        if !local.kind.binds() || local.given_back || found.contains(&sym) {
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
    found
}

/// The tuple a block left: its type, and what each field after the value
/// is the new content of.
#[derive(Clone)]
struct Tupled<'r> {
    ty: Value<'r>,
    fields: Vec<crate::changes::Rebind<'r>>,
}

/// The type a block in front of its statement is checked against.
#[derive(Clone)]
enum Front<'r> {
    /// The type a binding declares.
    Declared(ExprId),
    /// The type its place asks for.
    Expected(Value<'r>),
    /// None: the block gives it.
    Inferred,
}

/// The block that is the whole value of a statement: it runs first, so it
/// can be bound in front of the statement with no change of order
/// (`lang.md` 2.7).
fn front_of<'r>(ctx: &Ctx<'_, 'r>, stmt: StmtId) -> Option<(ExprId, Front<'r>)> {
    let (value, front) = match ctx.stmt(stmt) {
        // A pattern takes the value apart after the block gave it, and the
        // `else` branches run after it too.
        Stmt::Let { ty, value, .. } => (value, ty.map_or(Front::Inferred, Front::Declared)),
        Stmt::Write { target, value } if matches!(ctx.expr(target), Expr::Name(_)) => {
            (value, Front::Inferred)
        }
        Stmt::Expr(value) => (value, Front::Inferred),
        _ => return None,
    };
    matches!(
        ctx.expr(value),
        Expr::Block { .. } | Expr::Loop(_) | Expr::Match { .. }
    )
    .then_some((value, front))
}

/// Elaborates a block in front of what `body` makes, which stands where the
/// block is written. When the block changes locals from outside it, its
/// term is the tuple of its value and of those, bound to a hidden local;
/// each is then bound again from its field, so it runs once, and the use of
/// the block is the first field (`lang.md` 2.7). When it
/// changes none, it is elaborated where it stands.
fn block_in_front<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (block, whole): (ExprId, &Value<'r>),
    front: Front<'r>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    // The operators in the start values of a loop, and in the scrutinee of
    // a `match`, are bound in front of the statement before the loop or the
    // `match` is (`lang.md` 2.12), and the statement's own point finds them
    // bound.
    if matches!(ctx.expr(block), Expr::Loop(_) | Expr::Match { .. }) {
        // The point may be elaborated again, with a call bound in front.
        let mut inner = |ctx: &mut Ctx<'_, 'r>| in_front(ctx, block, front.clone(), body);
        return hoist::point(ctx, &[block], None, Some(whole), &mut inner);
    }
    in_front(ctx, block, front, body)
}

/// The block or the loop in front of its statement, once the operators of
/// a loop are bound.
fn in_front<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    front: Front<'r>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let shape = match ctx.expr(block) {
        Expr::Block { stmts, tail } => Some((stmts, tail)),
        Expr::Loop(_) | Expr::Match { .. } => None,
        _ => return body(ctx),
    };
    if let Some((stmts, _)) = shape
        && ctx.stmt_list(stmts).is_empty()
    {
        return body(ctx);
    }
    if crate::loops::leaves_a_loop(ctx, block) {
        return body(ctx);
    }
    let checkpoint = ctx.checkpoint();
    let origin = ctx.origin_of_expr(block);
    let inferred = matches!(front, Front::Inferred);
    let expected = match front {
        Front::Declared(declared) => {
            let (ty, written) = crate::function::binding_type(ctx, declared)?;
            if written == Written::Ghost {
                ctx.rewind(checkpoint);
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
        made: None,
        fixed: None,
        branches: Vec::new(),
        left: Vec::new(),
        owner: None,
    };
    // Each branch of a `match` leaves the same tuple: its value and every
    // local from outside that any branch changes, as it leaves
    // them (`lang.md` 2.6 and 2.7).
    let mut asked = expected;
    let mut carried = None;
    // Whether the branches are held to the tokens the first one leaves
    // (`lang.md` 2.6).
    let mut meets = false;
    // A block is a `match` of one branch, whose body is the block
    // (`lang.md` 2.7): what it changes and the tokens it leaves leave as a
    // branch's do. The branches after `else` of a binding with exits in it
    // end it too, each with a value of the block.
    let bodies: Option<Vec<ExprId>> = match ctx.expr(block) {
        Expr::Match { branches, .. } => Some(ctx.ast().map_or(Vec::new(), |ast| {
            ast.branches(branches).iter().map(|one| one.body).collect()
        })),
        Expr::Block { stmts, .. } => Some(block_ends(ctx, block, stmts)),
        _ => None,
    };
    if let Some(bodies) = bodies {
        let Walked {
            carried: changed,
            mut found,
            kept,
            ..
        } = match_changes(ctx, block, &bodies, &expected)?;
        if let Some(found) = found.as_mut() {
            crate::meets::contents_by_branch(ctx, block, found)?;
        }
        let leaving = found
            .as_ref()
            .map_or(Vec::new(), |found| found.leaving.clone());
        if changed.is_empty() && leaving.is_empty() {
            // The walk is the elaboration: the statement reads its term.
            if let Some(term) = kept {
                ctx.set_in_front(block, Some(InFront::Made(term, expected)));
                let made = body(ctx);
                ctx.set_in_front(block, None);
                return made;
            }
            ctx.rewind(checkpoint);
            // Nothing leaves the branches beside their value: each is still
            // held to leave what the first one does. A block has one.
            let Some(found) = found.filter(|_| matches!(ctx.expr(block), Expr::Match { .. }))
            else {
                return body(ctx);
            };
            let meet = matches!(ctx.expr(block), Expr::Match { .. }) && !ctx.is_made(block);
            crate::meets::start_branches(ctx, bodies, found, Vec::new(), (false, meet));
            let made = body(ctx);
            crate::meets::end_branches(ctx);
            return made;
        }
        let first = ctx.quote(&expected)?;
        let tuple_ty = crate::loops::carried_tuple(ctx, first, &changed, &leaving, origin)?;
        asked = ctx.eval(tuple_ty)?;
        frame.made = Some(Tupled {
            ty: asked,
            fields: changed.iter().map(crate::loops::Carried::rebind).collect(),
        });
        match found {
            // Each end of a branch gives the tuple: its value, what it
            // changed, and the tokens it leaves.
            Some(found) => {
                let meet = matches!(ctx.expr(block), Expr::Match { .. }) && !ctx.is_made(block);
                crate::meets::start_branches(ctx, bodies, found, changed.clone(), (true, meet));
                meets = true;
            }
            None => {
                frame.branches = bodies;
                frame.fixed = Some(changed.clone());
            }
        }
        carried = Some(changed);
    }
    let pending = ctx.changes_mark();
    ctx.tuple_frames().push(frame);
    let made = match shape {
        Some(_) => one_branch(ctx, block, &asked),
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
            if !crate::loops::is_carried(carried, &rebind) {
                ctx.note_rebind(rebind);
            }
        }
    }
    let term = made?;
    // A construct whose value nothing reads and no path gives, one whose
    // every branch never returns, has no value: the `Unit` of a block with
    // no tail (`lang.md` 2.6, 2.7).
    let defaulted = inferred && matches!(ctx.force(&expected)?, Value::Flex(..));
    if defaulted {
        let (unit, _) = unit_of(ctx, ctx.expr_loc(block))?;
        let none = ctx.cx().region().run(Vec::new());
        ctx.unify(
            origin,
            &expected,
            &lus_core::make::type_con_value(ctx.cx(), unit, none),
        )?;
    }
    let Some(Tupled { ty, fields }) = frame.and_then(|frame| frame.made) else {
        // A loop that changes no local from outside, where the statement
        // binds nothing in front of it, was elaborated as it would be where
        // it stands: the statement reads its term, as it reads a quiet walk
        // of a `match` (`lang.md` 2.7). The `Unit` given above to a value
        // whose type nothing says holds in front only: where it stands the
        // type is found, or is an error, so such a loop is elaborated again.
        if !defaulted
            && matches!(ctx.expr(block), Expr::Loop(_))
            && !crate::hoist::binds_before(ctx, block)
        {
            ctx.set_in_front(block, Some(InFront::Made(term, expected)));
            let made = body(ctx);
            ctx.set_in_front(block, None);
            return made;
        }
        // Nothing leaves the block: it is elaborated again where it stands.
        ctx.rewind(checkpoint);
        return body(ctx);
    };
    // Each field names only what is in scope here: the value's type is
    // asked here, a local leaves with a type `left_types` settled here, and
    // a token with one the branches were held to (`lang.md` 2.6).
    let ty_term = ctx.quote(&ty)?;
    let value = ctx.eval(term)?;
    let locals = ctx.locals_len();
    // What a loop leaves is opaque: after it, a local it changed has no
    // fact (`lang.md` 2.14 "Writes").
    // A `match` or a block that runs an action gives a new value, which
    // only its type speaks of (rule 6 of `lang.md` 1.3).
    let tuple = match ctx.expr(block) {
        Expr::Loop(_) => ctx.push_bound(None, crate::content::HIDDEN, ty, None),
        _ => bring(ctx, None, crate::content::HIDDEN, ty, term, value)?,
    };
    ctx.set_in_front(block, Some(InFront::Block(tuple, expected)));
    let mut rebinds = Vec::with_capacity(fields.len());
    for (at, mut rebind) in fields.into_iter().enumerate() {
        // Every branch of a `match` left the same value: it is that value
        // after the `match` (`lang.md` 2.7).
        if rebind.from.is_some() {
            rebind.from = None;
            rebinds.push(rebind);
            continue;
        }
        let field = u32::try_from(at + 1).unwrap_or(u32::MAX);
        let var = ctx.add(Term::Var(lus_term::ids::Ix(0)), origin);
        let name = ctx.no_name();
        let read = ctx.add(Term::Proj(var, field, name), origin);
        rebind.value = ctx.eval(read)?;
        rebind.from = Some((tuple, field));
        rebinds.push(rebind);
    }
    let made = crate::changes::bind_rebinds(ctx, rebinds, origin, body);
    ctx.set_in_front(block, None);
    ctx.truncate_locals(locals);
    let rest = made?;
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: crate::content::HIDDEN,
        ty: ty_term,
        written: Written::None,
        value: term,
        body: rest,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// Marks each field of a `match`'s tuple that every branch left the same,
/// written in scope here, with that content: the field needs no read.
fn agreed<'r>(ctx: &mut Ctx<'_, 'r>, frame: &mut TupleFrame<'r>) -> Elab<'r, ()> {
    let Some(made) = frame.made.as_mut() else {
        return Ok(());
    };
    // With one branch, a block's, the field holds what that branch left,
    // and reading it says as much: writing the value again would run it
    // again (`lang.md` 2.7).
    if frame.left.len() < 2 {
        return Ok(());
    }
    let at = lus_core::conv::ConvAt {
        depth: ctx.depth(),
        mode: lus_core::conv::ConvMode::Full,
        origin: Origin::CHECKER,
    };
    for (place, rebind) in made.fields.iter_mut().enumerate() {
        // A value of class `linear` moves into the tuple, and only the field
        // holds it after.
        if !matches!(
            crate::roles::class_here(ctx, &rebind.ty)?,
            lus_core::class::Class4::Many | lus_core::class::Class4::Zero
        ) {
            continue;
        }
        let mut values = frame.left.iter().map(|left| left.get(place).cloned());
        let Some(Some(first)) = values.next() else {
            continue;
        };
        match ctx.quote(&first) {
            Ok(_) => {}
            Err(ElabError::Core(lus_term::error::CoreError::BadId)) => continue,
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

/// A block with statements, a `match` or a loop inside an expression
/// (`lang.md` 2.7). It is elaborated where it stands. Where it changes a
/// local from outside it, uses a token from outside it, gives a new value,
/// or fails there, it is bound in front of its statement instead: the
/// statement is elaborated again with it bound there, as a call that is no
/// term is, and it is checked there against the type its place asks for
/// here, where that type stands outside what is undone.
///
/// # Cost
///
/// One call of `make` for the construct. When the construct is bound in front
/// of its statement (it changed a local, used a token from outside, gave a new
/// value, or failed), it is undone by the error this returns, and the statement
/// around it is elaborated again with it bound there, so the construct and the
/// rest of the statement and of the block are elaborated again: see the cost of
/// [`check_block`]. The test of whether it gives a new value evaluates the term
/// (`lus_core::eval::gives_a_new_value`), and the settling of the expected type
/// walks it once ([`settled`]).
///
/// # Called by
///
/// `crate::expr::infer`, `crate::expr::check_form`.
pub fn nested<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: Option<&Value<'r>>,
    make: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, (TermId, Value<'r>)>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let bindable = !ctx.binds_first(expr)
        && ctx.point_binds(expr)
        && !ctx.is_point_root(expr)
        && !matches!(ctx.in_front(expr), Some(InFront::Block(..)));
    if !bindable {
        return make(ctx);
    }
    let marks = ctx.changes_mark();
    let uses = ctx.token_uses_len();
    let depth = ctx.depth();
    let made = make(ctx);
    let failed = match made {
        Ok((term, ty)) => {
            let changed = ctx.changes_mark() > marks;
            let used = ctx
                .token_uses()
                .iter()
                .skip(uses)
                .any(|one| one.root < depth);
            let new = lus_core::eval::gives_a_new_value(ctx.cx(), ctx.env(), term, 0)?;
            if !changed && !used && !new {
                return Ok((term, ty));
            }
            None
        }
        Err(error) if error.passes_on() => {
            return Err(error);
        }
        Err(error) => Some(Box::new(error)),
    };
    if let Some(expected) = expected
        && let Some(ty) = settled(ctx, expected, depth, 0)?
    {
        ctx.note_bind_type(expr, ty);
    }
    // The point of the statement binds the construct, and the retry of the
    // statement writes it in front (`moves::statement`). Every expression
    // that runs stands under a statement, so one that no statement binds is
    // the compiler's own fault.
    let otherwise = Diagnostic::new(
        codes::INTERNAL_ERROR,
        ctx.expr_loc(expr),
        format!("the compiler found its own data wrong: {NESTED_UNBOUND}"),
    )
    .with_data("what", Data::str(NESTED_UNBOUND));
    Err(ElabError::Bind(Box::new(crate::error::Unbound {
        call: expr,
        otherwise,
        failed,
        owned: false,
        operator: false,
    })))
}

/// What LUS9003 says of a construct inside an expression that has to be
/// bound in front of a statement where none stands.
const NESTED_UNBOUND: &str =
    "a block, a `match` or a loop inside an expression that no statement stands in front of";

/// A construct the point binds in front of its statement: elaborated there
/// against the type noted where it was found, or one it gives, and what it
/// changed and the tokens it leaves bound after it (`lang.md` 2.7).
///
/// # Cost
///
/// As [`in_front`]: the construct is elaborated to find what it changes and
/// undone, then elaborated again under what it binds.
///
/// # Called by
///
/// `crate::hoist::bindings`.
pub fn bound_in_front<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let front = match ctx.bind_type(expr) {
        Some(ty) => Front::Expected(ty),
        None => Front::Inferred,
    };
    in_front(ctx, expr, front, body)
}

/// A name or a call that runs before a construct bound in front: bound in
/// front of it, so that it reads what was there before the construct
/// (`lang.md` 2.7).
///
/// # Cost
///
/// One [`infer`] of the expression, one `quote` of its type and one evaluation
/// of its term.
///
/// # Called by
///
/// `crate::hoist::bindings`.
pub fn read_in_front<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    let (term, found) = infer(ctx, expr)?;
    let ty_term = ctx.quote(&found)?;
    let value = ctx.eval(term)?;
    let locals = ctx.locals_len();
    let level = bring(ctx, None, crate::content::HIDDEN, found, term, value)?;
    ctx.set_in_front(expr, Some(InFront::Part(level, found)));
    let made = body(ctx);
    ctx.set_in_front(expr, None);
    ctx.truncate_locals(locals);
    let inner = made?;
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: crate::content::HIDDEN,
        ty: ty_term,
        written: Written::None,
        value: term,
        body: inner,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// A block in front of its statement, elaborated as the one branch of a
/// `match` whose body it is (`lang.md` 2.7): its ends give what the branch
/// gives.
fn one_branch<'r>(ctx: &mut Ctx<'_, 'r>, block: ExprId, expected: &Value<'r>) -> Elab<'r, TermId> {
    let was = ctx.set_own_path(Some(block));
    let made = check(ctx, block, expected);
    ctx.set_own_path(was);
    made
}

/// The locals from outside a `match` that its branches change, found by
/// elaborating it once and undoing that (`lang.md` 2.7).
///
/// The same walk finds the tokens the branches leave (`lang.md` 2.6), where
/// there is a token to leave: one in scope where the `match` starts, or one
/// that a branch brings into scope. A `match` with neither is walked as it
/// was before there were tokens.
fn match_changes<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    bodies: &[ExprId],
    expected: &Value<'r>,
) -> Elab<'r, Walked<'r>> {
    let around = crate::meets::tokens_around(ctx)?;
    let walked = match_walk(ctx, block, bodies, expected, around)?;
    if walked.kept.is_some() || around || !walked.brought {
        return Ok(walked);
    }
    match_walk(ctx, block, bodies, expected, true)
}

/// What one walk of a `match` found.
struct Walked<'r> {
    /// The locals from outside that the branches change.
    carried: Vec<crate::loops::Carried<'r>>,
    /// What the branches leave, when the walk probed.
    found: Option<crate::meets::Found<'r>>,
    /// Whether the walk brought a token into scope.
    brought: bool,
    /// The term of the `match`, when the walk was kept as its elaboration.
    kept: Option<TermId>,
}

/// One walk of a `match` that is then undone: the locals it changes, what
/// its branches leave when `probes` asks, and whether it brought a token
/// into scope. A walk of a `match` that changes nothing, with no token
/// around and none brought, is the elaboration the `match` would get where
/// it stands: it is kept, with its term. So is a walk that probed, where
/// the branches leave nothing beside their value, no end of a path holds
/// what the branches, held to that, would refuse (`lang.md` 2.6), and the
/// statement binds nothing in front of the `match`.
fn match_walk<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    bodies: &[ExprId],
    expected: &Value<'r>,
    probes: bool,
) -> Elab<'r, Walked<'r>> {
    ctx.counts_mut().walks += 1;
    let checkpoint = ctx.checkpoint();
    let marks = ctx.changes_mark();
    let depth = ctx.depth();
    let tokens = ctx.tokens_made();
    // What the point of the statement binds in front of it runs before the
    // `match`, which is elaborated again under it (`lang.md` 2.7): a walk
    // that probed stands for that elaboration only where there is none.
    let bare = probes && !crate::hoist::binds_before(ctx, block);
    if probes {
        crate::meets::start_probe(ctx, bodies.to_vec())?;
    }
    let made = match ctx.expr(block) {
        Expr::Block { .. } => one_branch(ctx, block, expected),
        _ => check(ctx, block, expected),
    };
    let found = match probes {
        true => crate::meets::end_probe(ctx),
        false => None,
    };
    let changes = ctx.take_rebinds(marks);
    let carried = match made {
        Ok(_) => crate::loops::carried_changes(ctx, depth, &[], &changes)
            .and_then(|carried| left_types(ctx, block, depth, carried, &changes)),
        Err(_) => Ok(Vec::new()),
    };
    let brought = ctx.tokens_made() != tokens;
    let quiet = match &found {
        Some(found) => bare && found.leaving.is_empty() && found.quiet,
        None => !probes && !brought,
    };
    if quiet
        && matches!(ctx.expr(block), Expr::Match { .. })
        && let Ok(term) = made
        && let Ok(carried) = &carried
        && carried.is_empty()
    {
        ctx.counts_mut().walks_kept += 1;
        return Ok(Walked {
            carried: Vec::new(),
            found: None,
            brought,
            kept: Some(term),
        });
    }
    // A content the branches leave may be a `match` that a `match` inside
    // a branch left (`lang.md` 2.6), and the type a local leaves with may
    // be read off its term: what the walk found of them outlives the walk.
    // A walk that failed says nothing: the `match` is elaborated where it
    // stands, and gives its error there.
    let found = match made.is_ok() {
        true => found,
        false => None,
    };
    // What the walk found may name the instance of a mention it wrote: what
    // it stands on stays.
    if found.is_some() {
        ctx.note_kept_terms();
    }
    ctx.rewind(checkpoint);
    Ok(Walked {
        carried: carried?,
        found,
        brought,
        kept: None,
    })
}

/// Each local the branches change, with the type a branch leaves it with:
/// a write may change the type of a local (`lang.md` 2.7), and the field
/// of the tuple that carries it out has that type. It names only what is
/// in scope where the `match` starts; one that names what only a branch
/// has does not leave it (`lang.md` 2.6). Every branch gives that type,
/// which [`branch_tuple`] checks.
fn left_types<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    depth: Lvl,
    mut carried: Vec<crate::loops::Carried<'r>>,
    changes: &[crate::changes::Rebind<'r>],
) -> Elab<'r, Vec<crate::loops::Carried<'r>>> {
    for one in &mut carried {
        let Some(rebind) = changes.iter().find(|rebind| rebind.local == one.sym) else {
            continue;
        };
        // A type the write did not change stays as it was written.
        if crate::call::converts_as_is(ctx, &rebind.ty, &one.ty)? {
            continue;
        }
        // A type that names a local of a branch that has ended is no type
        // here.
        let left = match settled(ctx, &rebind.ty, depth, 0)? {
            Some(ty) => Some(ty),
            None => match settled_match(ctx, &rebind.ty, depth) {
                Err(ElabError::Core(lus_term::error::CoreError::BadId)) => None,
                made => made?,
            },
        };
        match left {
            Some(ty) => one.ty = ty,
            None => return Err(type_names_the_branch(ctx, block, one)),
        }
        // The type outlives the walk, and may name the instance of a mention
        // the walk wrote: what it stands on stays.
        ctx.note_kept_terms();
    }
    Ok(carried)
}

/// LUS4023: a local whose type, as a branch or a block leaves it, names
/// what only that branch has (`lang.md` 2.6).
fn type_names_the_branch<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    one: &crate::loops::Carried<'r>,
) -> ElabError<'r> {
    let text = ctx.text(one.sym).to_string();
    let message = format!(
        "`{text}` leaves with a type that names what only the branch has: give it in the value of the branch"
    );
    ElabError::of(
        Diagnostic::new(
            codes::TOKENS_DIFFER_WHERE_PATHS_MEET,
            ctx.expr_loc(block),
            message,
        )
        .with_data("local", Data::str(text))
        .with_data("fix", Data::str("give it in the value of the branch")),
    )
}

/// Enters the body of a branch of a `match` whose branches leave a tuple:
/// the body is then checked against the type of the value, the first field
/// of what `expected` asks for, which this gives.
///
/// # Cost
///
/// A scan of the frame stack for the one that lists the body, linear in its
/// depth, with a copy of the locals that frame fixes; one evaluation of the type of
/// the first field of the tuple.
///
/// # Called by
///
/// `crate::matching::body_of`.
pub fn enter_branch<'r>(
    ctx: &mut Ctx<'_, 'r>,
    body: Option<ExprId>,
    expected: &Value<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    let Some(body) = body else {
        return Ok(None);
    };
    // The frame that lists the body: the `match` it is a branch of, or the
    // block a branch after `else` ends, which may stand below the frames of
    // what the branch is written in.
    let frames = ctx.tuple_frames();
    let Some((owner, fixed)) = frames
        .iter()
        .enumerate()
        .rev()
        .find(|(_, frame)| frame.branches.contains(&body))
        .and_then(|(at, frame)| Some((at, frame.fixed.clone()?)))
    else {
        return Ok(None);
    };
    let Value::TupleTy(fields, _) = ctx.force(expected)? else {
        return Err(ElabError::Core(lus_term::error::CoreError::Malformed));
    };
    let first = ctx
        .cx()
        .store()
        .telescope(fields.telescope)
        .and_then(|list| list.first().map(|binder| binder.ty))
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let value = ctx.eval_in(&fields.env, first)?;
    let frame = TupleFrame {
        block: body,
        outer: ctx.locals_len(),
        depth: ctx.depth(),
        made: None,
        fixed: Some(fixed),
        branches: Vec::new(),
        left: Vec::new(),
        owner: Some(owner),
    };
    ctx.tuple_frames().push(frame);
    Ok(Some(value))
}

/// Leaves the body of a branch that [`enter_branch`] entered.
///
/// # Called by
///
/// `crate::matching::body_of`.
pub fn leave_branch<'r>(ctx: &mut Ctx<'_, 'r>) {
    ctx.tuple_frames().pop();
}

/// The use of a block or a loop that was elaborated in front of its
/// statement: the first field of its hidden tuple, and its type.
///
/// # Cost
///
/// Constant time: one projection term.
///
/// # Called by
///
/// [`check_block`], [`infer_block`], `crate::matching::infer_match`,
/// `crate::matching::check_match`, `crate::loops::infer_loop`,
/// `crate::loops::check_loop`.
pub fn in_front_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let (level, ty) = match ctx.in_front(block) {
        Some(InFront::Block(level, ty)) => (level, ty),
        Some(InFront::Made(term, ty)) => return Ok(Some((term, ty))),
        _ => return Ok(None),
    };
    let origin = ctx.origin_of_expr(block);
    let ix = level
        .to_index(ctx.depth())
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let var = ctx.add(Term::Var(ix), origin);
    let name = ctx.no_name();
    let value = ctx.add(Term::Proj(var, 0, name), origin);
    // The value moves out of the tuple here, so a token in it is found
    // through what takes it and no longer through the tuple (`lang.md` 4.6).
    crate::tokens::used(ctx, value, ctx.expr_loc(block));
    Ok(Some((value, ty)))
}

/// The use of a part of a statement bound in front of it: its local, and
/// its type.
///
/// # Cost
///
/// Constant time: one variable term.
///
/// # Called by
///
/// `crate::expr::infer`, `crate::expr::check`.
pub fn bound_part_use<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let Some(InFront::Part(level, ty)) = ctx.in_front(expr) else {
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
        .ok_or(ElabError::Core(CoreError::BadId))?;
    Ok(Some((ctx.add(Term::Var(ix), origin), ty)))
}

/// A type as it stands once every unknown in it is solved, when it is made
/// of type formers, constructors, numbers, globals, and locals below `depth`
/// and their fields only: such a value outlives the run that found it.
///
/// # Cost
///
/// Walks the type once, forcing each part, so linear in its size (bounded by
/// `MAX_DEPTH`). A call of a global is evaluated and applied part by part, and a
/// stuck `match` is quoted whole, checked for unknowns and for the variables it
/// names (`lus_core::strict::variables_named`), and evaluated again.
///
/// # Called by
///
/// [`nested`], [`left_types`], `crate::meets::end_of_probed_path`,
/// `crate::meets::held_at_this_end`, `crate::meets::end_of_branch`,
/// `crate::memory::side_not_full_by_case`.
pub(crate) fn settled<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    depth: Lvl,
    rec: u32,
) -> Elab<'r, Option<Value<'r>>> {
    use lus_core::value::{Elim, Head, Spine};
    if rec >= lus_term::error::MAX_DEPTH {
        return Err(ElabError::Core(CoreError::TooDeep));
    }
    // A call of a global whose arguments are settled is settled as it is
    // written. Unfolding it would only write its value out, and a content
    // such as `replicate(n, x)` would become a list of `n` cells.
    if let Value::Unfold(lus_core::value::UnfoldHead::Global(id, ..), spine, _) = ty
        && let Some(made) = settled_call(ctx, *id, spine, depth, rec)?
    {
        return Ok(Some(made));
    }
    let forced = ctx.force(ty)?;
    Ok(match &forced {
        Value::TypeCon(id, list, ..) => settled_all(ctx, list, depth, rec)?
            .map(|made| lus_core::make::type_con_value(ctx.cx(), *id, ctx.cx().region().run(made))),
        Value::Ctor(id, list, ..) => settled_all(ctx, list, depth, rec)?
            .map(|made| lus_core::make::ctor_value(ctx.cx(), *id, ctx.cx().region().run(made))),
        Value::Nat(_) | Value::Integer(..) | Value::Str(_) => Some(forced),
        // A part is a number, and the bytes of a literal are a constant: a
        // built-in form that holds no value names nothing (`lang.md` 2.10).
        Value::Rigid(Head::Form(form), spine) if spine.is_empty() && form.values().is_empty() => {
            Some(forced)
        }
        Value::Rigid(head, spine) => {
            let below = match head {
                Head::Var(level) => *level < depth,
                Head::Global(..) => true,
                _ => false,
            };
            if !below {
                return Ok(None);
            }
            if spine.iter().any(|elim| matches!(elim, Elim::Match(..))) {
                return settled_match(ctx, &forced, depth);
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
                    Some(list) => made.push(Elim::App(ctx.cx().region().run(list))),
                    None => return Ok(None),
                }
            }
            Some(Value::Rigid(*head, Spine::of(ctx.cx().region(), &made)))
        }
        Value::Array(parts) => {
            let elem = settled(ctx, &parts.0, depth, rec + 1)?;
            let len = settled(ctx, &parts.1, depth, rec + 1)?;
            match (elem, len) {
                (Some(elem), Some(len)) => Some(Value::Array(ctx.cx().region().alloc((elem, len)))),
                _ => None,
            }
        }
        _ => None,
    })
}

/// A `match` stuck on a local below `depth`, as the content a `match`
/// leaves by branch is (`lang.md` 2.6), when every unknown in it is solved
/// and it names locals below `depth` only.
///
/// It is made again from its quoted term, which holds the solutions and no
/// unknown, so that nothing in it reads a metavariable the walk that found
/// it made. Its terms are in the store, and [`Ctx::rewind_keeping_terms`]
/// keeps them when that walk is undone: [`Ctx::kept_terms`] counts each
/// such value.
fn settled_match<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value: &Value<'r>,
    depth: Lvl,
) -> Elab<'r, Option<Value<'r>>> {
    let here = ctx.depth();
    let term = ctx.quote(value)?;
    if lus_core::zonk::has_unsolved_meta(ctx.cx(), term).is_some() {
        return Ok(None);
    }
    for ix in lus_core::strict::variables_named(ctx.cx(), term, here)? {
        let below = here
            .0
            .checked_sub(ix.saturating_add(1))
            .is_some_and(|level| level < depth.0);
        if !below {
            return Ok(None);
        }
    }
    let made = ctx.eval(term)?;
    ctx.note_kept_terms();
    Ok(Some(made))
}

/// A call of the global `id` with the arguments of `spine`, each
/// [`settled`], or `None` when one is not or the spine is no list of calls.
fn settled_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    id: lus_term::ids::GlobalId,
    spine: &[lus_core::value::Elim<'r>],
    depth: Lvl,
    rec: u32,
) -> Elab<'r, Option<Value<'r>>> {
    let head = ctx.add_mention(lus_core::make::Head::Global(id), Origin::CHECKER);
    let mut made = ctx.eval(head)?;
    for elim in spine {
        let lus_core::value::Elim::App(list) = elim else {
            return Ok(None);
        };
        let Some(list) = settled_all(ctx, list, depth, rec)? else {
            return Ok(None);
        };
        made = lus_core::eval::apply(ctx.cx(), made, ctx.cx().region().run(list))?;
    }
    Ok(Some(made))
}

/// [`settled`] of each value of a list, or `None` when one is not.
fn settled_all<'r>(
    ctx: &mut Ctx<'_, 'r>,
    list: &[Value<'r>],
    depth: Lvl,
    rec: u32,
) -> Elab<'r, Option<Vec<Value<'r>>>> {
    let mut made = Vec::with_capacity(list.len());
    for one in list {
        match settled(ctx, one, depth, rec + 1)? {
            Some(one) => made.push(one),
            None => return Ok(None),
        }
    }
    Ok(Some(made))
}

/// The value of a block whose changes leave in a tuple: the tuple of `value`
/// and of the locals from outside it as it leaves them (`lang.md` 2.7). Any
/// other block's value is `value` itself.
fn tupled<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    value: TermId,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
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
    let mut fields: Vec<(crate::changes::Rebind, TermId)> = Vec::new();
    for (mut rebind, term) in written_outside(ctx, (frame.outer, frame.depth), &[], at)? {
        // A record left invalid in the middle of a change is no value: it
        // leaves as before, and a read of it after is refused.
        let Some(term) = term else {
            continue;
        };
        rebind.branch = None;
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
    ctx.push_bound(None, crate::content::HIDDEN, *expected, None);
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
        binders.push(Binder::new(rebind.name, ty, Written::None, false));
        terms.push(*term);
        ctx.push_bound(None, rebind.name, rebind.ty, None);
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

/// The tuple a branch of a `match` leaves: its value, then each local the
/// branches change as this one leaves it (`lang.md` 2.7).
fn branch_tuple<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value: TermId,
    expected: &Value<'r>,
    fixed: &[crate::loops::Carried<'r>],
    origin: Origin,
) -> Elab<'r, TermId> {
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
    let owner = frames.last().and_then(|frame| frame.owner);
    if let Some(frame) = owner.and_then(|at| frames.get_mut(at)) {
        frame.left.push(left);
    }
    Ok(tuple)
}

/// Gives the frame of a loop in front of its statement the tuple the loop
/// leaves: its type, and what each field after the value is the new
/// value of. False when the loop is not in front of its statement.
///
/// # Cost
///
/// Constant time: it sets the tuple of the innermost frame.
///
/// # Called by
///
/// `crate::loops::loop_term`.
pub fn front_made<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    ty: Value<'r>,
    fields: Vec<crate::changes::Rebind<'r>>,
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

/// Forgets what [`front_made`] noted for `expr`, which is read again: a
/// rewind leaves the frames of the statements around as they are.
///
/// # Cost
///
/// Constant time: it clears the tuple of the innermost frame.
pub fn front_unmade<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) {
    if let Some(frame) = ctx
        .tuple_frames()
        .last_mut()
        .filter(|frame| frame.block == expr)
    {
        frame.made = None;
    }
}

/// Whether a change a block leaves is one its tuple carries.
fn in_the_tuple<'r>(
    carried: &[crate::changes::Rebind<'r>],
    rebind: &crate::changes::Rebind<'r>,
) -> bool {
    carried.iter().any(|field| field.local == rebind.local)
}

/// What a read after a value written inside a block to a local from
/// outside it says is not built, when that value cannot be bound again
/// after the statement.
const NOT_A_COPY: &str =
    "a value written inside a block to a local from outside it that is not a name or a literal";

/// The level of the local of that name in scope, when it binds one.
fn local_level<'r>(ctx: &Ctx<'_, 'r>, sym: Symbol) -> Option<Lvl> {
    let local = ctx.local(ctx.lookup_local(sym)?)?;
    local.kind.binds().then_some(local.level)
}

/// The new values of the locals from outside a block that the block
/// wrote, as rebinds of those locals, read where the block ends. A value
/// the block's last statement left for its statement to bind is in `left`
/// already, and newer.
fn written_outside<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (outer, depth): (usize, Lvl),
    left: &[crate::changes::Rebind<'r>],
    at: Loc,
) -> Elab<'r, Vec<(crate::changes::Rebind<'r>, Option<TermId>)>> {
    let found = names_written(ctx, outer);
    // A record from outside the block with a field written in it.
    let opened = ctx.opened_since(outer);
    let mut made = Vec::new();
    for sym in found.into_iter().rev() {
        if left.iter().any(|rebind| rebind.local == sym) {
            continue;
        }
        let Some(index) = ctx.lookup_local(sym) else {
            continue;
        };
        let origin = Origin::CHECKER;
        let (term, _) = ctx.local_use(index, origin)?;
        let value = ctx.eval(term)?;
        let ty = ctx.local(index).map(|local| local.ty);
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
            .find(|local| local.kind.binds() && local.level == level)
            .and_then(|local| local.sym)
        else {
            continue;
        };
        if made
            .iter()
            .map(|(rebind, _)| rebind)
            .chain(left)
            .any(|rebind| rebind.local == sym)
        {
            continue;
        }
        // A record may be invalid in the middle of a change (`lang.md` 2.7):
        // one that is not a value of a type here is not bound after the
        // block, and a read of it there is refused.
        let whole = ctx.attempt(|ctx| {
            let (term, ty) = crate::opened::rebound_value(ctx, Origin::CHECKER, level, None)?;
            Ok((ty, ctx.eval(term)?, term))
        });
        let (ty, value, copy) = match whole {
            Ok((ty, value, term)) => (ty, value, Some(term)),
            Err(_) => {
                let ty = ctx
                    .locals()
                    .iter()
                    .find(|local| local.kind.binds() && local.level == level)
                    .map(|local| local.ty)
                    .ok_or(ElabError::Core(CoreError::BadId))?;
                (ty, Value::var(level), None)
            }
        };
        let mut rebind = local_rebind(ctx, sym, (ty, value), depth, at);
        if copy.is_none() {
            rebind.branch = Some(Branched {
                at,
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
fn local_rebind<'r>(
    ctx: &mut Ctx<'_, 'r>,
    sym: Symbol,
    (ty, value): (Value<'r>, Value<'r>),
    depth: Lvl,
    at: Loc,
) -> crate::changes::Rebind<'r> {
    let name = ctx.name(sym);
    let branch = (!copies(&value, depth)).then_some(Branched {
        at,
        why: NOT_A_COPY,
    });
    crate::changes::Rebind {
        name,
        ty,
        value,
        branch,
        local: sym,
        from: None,
    }
}

/// Whether a value is a copy of what is in scope outside the block, which
/// runs again at no cost and with no effect: a variable from outside, a
/// literal, a type, or a constructor or a tuple of those.
fn copies<'r>(value: &Value<'r>, depth: Lvl) -> bool {
    match value {
        Value::Rigid(lus_core::value::Head::Var(level), spine) => {
            *level < depth && spine.is_empty()
        }
        // A top-level definition read whole is a constant.
        Value::Rigid(lus_core::value::Head::Global(..), spine)
        | Value::Unfold(lus_core::value::UnfoldHead::Global(..), spine, _) => spine.is_empty(),
        Value::Integer(..) | Value::Nat(_) | Value::Str(_) => true,
        Value::Sort(..) | Value::TypeCon(..) | Value::Pi(..) | Value::TupleTy(..) => true,
        Value::Ctor(_, items, ..) | Value::Tuple(_, items) => {
            items.iter().all(|item| copies(item, depth))
        }
        _ => false,
    }
}

/// Whether the type and the value of a change read only what is in scope
/// here: a value a block left can name a local of that block, which the
/// statement after it cannot bind.
fn reads_outside<'r>(ctx: &mut Ctx<'_, 'r>, rebind: &crate::changes::Rebind<'r>) -> Elab<'r, bool> {
    let fits = |ctx: &mut Ctx<'_, 'r>, value: &Value<'r>| match ctx.quote(value) {
        Ok(_) => Ok(true),
        Err(ElabError::Core(lus_term::error::CoreError::BadId)) => Ok(false),
        Err(error) => Err(error),
    };
    Ok(fits(ctx, &rebind.ty)? && fits(ctx, &rebind.value)?)
}

/// The level of the name of the innermost `loop` in scope, if any.
///
/// # Cost
///
/// A scan of the locals from the innermost out, linear in their number.
///
/// # Called by
///
/// [`check_block`], `crate::checker_call::stand`.
pub(crate) fn innermost_loop<'r>(ctx: &Ctx<'_, 'r>) -> Option<lus_term::ids::Lvl> {
    ctx.locals()
        .iter()
        .rev()
        .find(|local| matches!(local.kind, crate::ctx::LocalKind::SelfLoop(_)))
        .map(|local| local.level)
}

/// `{ stmts }` with no type to go by: the block gets a fresh unknown for its
/// type, and the statements are checked against it.
///
/// # Cost
///
/// One fresh type unknown and one [`check_block`].
///
/// # Called by
///
/// `crate::expr::infer`.
pub fn infer_block<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    stmts: Range<StmtId>,
    tail: Option<ExprId>,
) -> Elab<'r, (TermId, Value<'r>)> {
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
/// A request of the first statement may need a token in scope taken apart,
/// or a move of the checker (`lang.md` 4.6). That is written in front of
/// the statement, so the statement is elaborated again under it, from the
/// scope as it stood before the first attempt.
fn statements<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    // What holds of the tokens in scope is stated in front of the statement
    // (`lang.md` 4.6), at the place of what comes next.
    let origin = match (stmts.first(), tail) {
        (Some(first), _) => ctx.origin_of_stmt(*first),
        (None, Some(tail)) => ctx.origin_of_expr(tail),
        (None, None) => ctx.origin_of_expr(block),
    };
    // An index that the statement before built over another is named here,
    // outside the moves of this statement, so what follows writes it as one
    // name and a move in front of the statement sees it (`lang.md` 4.2).
    if let Some(named) = crate::indices::name_the_indices(ctx, origin, &mut |ctx| {
        statements(ctx, block, stmts, tail, expected)
    })? {
        return Ok(named);
    }
    let made = made_type(ctx, block, expected)?;
    // A statement is no end of a path, whatever end holds the block
    // (`lang.md` 2.6).
    let was = ctx.set_stopping(false);
    let made = crate::facts::stated(ctx, origin, &made, &mut |ctx| {
        crate::moves::statement(ctx, Some(&made), &mut |ctx| {
            statements_in_scope(ctx, block, stmts, tail, expected)
        })
    });
    ctx.set_stopping(was);
    made
}

/// The type of what the statements of a block make. Where the block ends in
/// the tuple of its value and of the locals from outside it that it
/// changed, that tuple: a binding that wraps the rest of the block gives it
/// (`lang.md` 2.7). Any other block makes its value.
///
/// # Cost
///
/// Constant time when the block ends in no hidden tuple. Otherwise one `quote` of
/// `expected` and one `carried_tuple` (a quote of the type of each carried local),
/// and an evaluation of the result: the size of the tuple type, every call.
///
/// # Called by
///
/// [`statements`], [`statements_in_scope`], [`one_statement`],
/// `crate::matching::branch_body`.
pub(crate) fn made_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    expected: &Value<'r>,
) -> Elab<'r, Value<'r>> {
    let fixed = ctx
        .tuple_frames()
        .last()
        .filter(|frame| frame.block == block && frame.made.is_none())
        .and_then(|frame| frame.fixed.clone());
    let Some(fixed) = fixed else {
        return Ok(*expected);
    };
    let origin = ctx.origin_of_expr(block);
    let first = ctx.quote(expected)?;
    let tuple_ty = crate::loops::carried_tuple(ctx, first, &fixed, &[], origin)?;
    ctx.eval(tuple_ty)
}

/// The statements of a block, in the scope as it stands. Each one is a
/// hoist point: the operators under it are bound in front of it and of
/// everything that follows it, so the point wraps the statement and the
/// rest together.
///
/// The tail is a hoist point of its own, after the last statement.
fn statements_in_scope<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    // The statement before ends here: a token it asks that waited on an
    // unknown is found now (`lang.md` 4.6).
    if let Some(end) = ctx.block_ends().last_mut()
        && end.block == block
    {
        end.left = stmts.len();
    }
    let floor = ctx.request_floor();
    crate::tokens::settle_statement(ctx, floor)?;
    // What waited on that statement takes its default (`compiler.md` 3.3).
    let ending = crate::ctx::Ending::Statement(block, stmts.len());
    ctx.settle_waiting(ending)?;
    // What the statement before rebinds is bound right after it
    // (`lang.md` 2.7), and what it changed is read again from here.
    ctx.take_stale(StaleKind::Statement);
    let rebinds = ctx.take_rebinds(0);
    if !rebinds.is_empty() {
        let mut bound = Vec::with_capacity(rebinds.len());
        let mut passed = Vec::new();
        for rebind in rebinds {
            let Some(branched) = rebind.branch else {
                bound.push(rebind);
                continue;
            };
            // A change no statement binds after it. None is read: a block, a
            // `match` or a loop that changes a local from outside it is bound
            // in front of its statement, in an erased position too, and its
            // tuple carries the change (`in_front`, `nested`); one in tail
            // position ends a path, whose tuple carries it, or a body; a
            // write in an erased position changes only what that position
            // binds (`erased_write`); and a loop carries no write of a local
            // from outside it (LUS4023). A read of such a change is the
            // compiler's own fault (LUS9003).
            if let Some(ast) = ctx.ast()
                && mentioned_after(ast, rebind.local, stmts, tail)
            {
                return Err(unbound_change(branched.at, branched.why));
            }
            passed.push(rebind);
        }
        let origin = ctx.origin_of_expr(block);
        let made = if bound.is_empty() {
            statements(ctx, block, stmts, tail, expected)
        } else {
            crate::changes::bind_rebinds(ctx, bound, origin, &mut |ctx| {
                statements(ctx, block, stmts, tail, expected)
            })
        };
        // The changes of a branch stay past the end of the block, before
        // the ones the statements after rebind.
        let later = ctx.take_rebinds(0);
        for rebind in passed.into_iter().chain(later) {
            ctx.note_rebind(rebind);
        }
        return made;
    }
    let rest_ty = made_type(ctx, block, expected)?;
    let Some((&stmt, rest)) = stmts.split_first() else {
        let Some(tail) = tail else {
            // The cells of the locals whose scope ends here end before the
            // block gives what it gives (`lang.md` 2.10).
            return crate::memory::end_cells(ctx, block, expected, &mut |ctx| {
                note_block_end(ctx, block);
                let mut unit =
                    |ctx: &mut Ctx<'_, 'r>, expected: &Value<'r>| no_value(ctx, block, expected);
                if let Some(made) = crate::loops::exit_no_value(ctx, block, expected, &mut unit)? {
                    return Ok(made);
                }
                let made = no_value(ctx, block, expected)?;
                crate::tokens::settle_statement(ctx, floor)?;
                ctx.settle_waiting(crate::ctx::Ending::Block(block))?;
                tupled(ctx, block, made, expected)
            });
        };
        let mut inner = |ctx: &mut Ctx<'_, 'r>| {
            // The cells of the locals whose scope gives its value here end
            // before it is given (`lang.md` 2.10).
            crate::memory::end_cells(ctx, tail, expected, &mut |ctx| {
                note_block_end(ctx, block);
                let made = ctx.make_end(&mut |ctx| {
                    let made = tail_value(ctx, tail, expected)?;
                    // The value of the block is an exit: what it asks is
                    // found here (`lang.md` 2.5 and 4.6).
                    let floor = ctx.request_floor();
                    crate::tokens::settle_statement(ctx, floor)?;
                    ctx.settle_waiting(crate::ctx::Ending::Block(block))?;
                    Ok(made)
                })?;
                tupled(ctx, block, made, expected)
            })
        };
        // The bindings in front of the tail wrap the tuple the block ends
        // in, and an operator of two literals there is still of the type of
        // the value (`lang.md` 2.12).
        let mut whole = |ctx: &mut Ctx<'_, 'r>| {
            hoist::tail_point_of(ctx, tail, (Some(&rest_ty), expected), &mut inner)
        };
        let front = Front::Expected(*expected);
        return block_in_front(ctx, (tail, &rest_ty), front, &mut whole);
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
    let mut inner = |ctx: &mut Ctx<'_, 'r>| one_statement(ctx, block, stmt, rest, tail, expected);
    let own = own_value(ctx, stmt);
    // The value of a binding that declares its type has that type.
    let root = match ctx.stmt(stmt) {
        Stmt::Let {
            ty: Some(declared), ..
        } => hoist::Root::Declared(declared),
        _ => hoist::Root::None,
    };
    let mut whole = |ctx: &mut Ctx<'_, 'r>| {
        hoist::point_of(ctx, &roots, (names, root), own, Some(&rest_ty), &mut inner)
    };
    match front_of(ctx, stmt) {
        Some((value, front)) => block_in_front(ctx, (value, &rest_ty), front, &mut whole),
        None => whole(ctx),
    }
}

/// The value of a block with no tail: the one value of the `Unit` of the
/// prelude. A place that asks for a value of another type gets LUS2012
/// (`lang.md` 2.7).
fn no_value<'r>(ctx: &mut Ctx<'_, 'r>, block: ExprId, expected: &Value<'r>) -> Elab<'r, TermId> {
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
    let term = ctx.add_mention(lus_core::make::Head::Ctor(ctor), origin);
    let ty = ctx.add_mention(lus_core::make::Head::Former(unit), origin);
    let found = ctx.eval(ty)?;
    check_against(ctx, term, &found, expected, origin)
}

/// The `Unit` of the prelude and its one constructor. A run whose prelude
/// declares none has no type for what gives no value (`lang.md` 2.7).
///
/// # Cost
///
/// Constant time: three lookups in the signature.
///
/// # Called by
///
/// [`in_front`], `crate::memory::ends`, `crate::function::unit_type`.
pub fn unit_of<'r>(ctx: &Ctx<'_, 'r>, at: Loc) -> Elab<'r, (TypeConId, lus_term::ids::CtorId)> {
    let unit = ctx.cx().signature().builtins().type_con(Known::PreludeUnit);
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
fn asks_for_a_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expected: &Value<'r>,
    unit: TypeConId,
) -> Elab<'r, bool> {
    Ok(match ctx.force(expected)? {
        Value::Flex(..) => false,
        Value::TypeCon(id, args, ..) => id != unit || !args.is_empty(),
        _ => true,
    })
}

/// Whether the place asks for no value: its type is `Unit`.
fn asks_for_no_value<'r>(ctx: &mut Ctx<'_, 'r>, expected: &Value<'r>) -> Elab<'r, bool> {
    let unit = ctx.cx().signature().builtins().type_con(Known::PreludeUnit);
    Ok(match ctx.force(expected)? {
        Value::TypeCon(id, args, ..) => Some(id) == unit && args.is_empty(),
        _ => false,
    })
}

/// Whether a type is `Unit`: what a function with no `->` gives.
fn is_unit<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    asks_for_no_value(ctx, ty)
}

/// LUS2012: the block ends with `;`, a binding or nothing, and the place
/// asks for a value (`lang.md` 2.7). The error points at what the block ends
/// with.
fn block_has_no_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    expected: &Value<'r>,
) -> ElabError<'r> {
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
///
/// # Cost
///
/// One [`crate::loops::exit_leaf`], which costs the exit tuple when the tail is
/// an end of a loop or of branches that leave something, and otherwise one
/// [`check`] of the tail (or an [`infer`] when no value is asked) and one
/// [`exited_end`].
///
/// # Called by
///
/// [`statements_in_scope`], [`in_front`], `crate::loops::exit_leaf`.
pub(crate) fn tail_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    tail: ExprId,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    // The end of a path is asked what the path leaves, whatever the place
    // asks of its value (`lang.md` 2.6 and 2.14).
    if let Some(term) = crate::loops::exit_leaf(ctx, tail, expected)? {
        return Ok(term);
    }
    if !asks_for_no_value(ctx, expected)? {
        let term = checked_tail(ctx, tail, expected)?;
        let origin = ctx.origin_of_expr(tail);
        return Ok(exited_end(ctx, term, expected, expected, origin)?.unwrap_or(term));
    }
    match ctx.expr(tail) {
        Expr::Number(_)
        | Expr::Negative(_)
        | Expr::Str(_)
        | Expr::Tuple(_)
        | Expr::Lambda { .. } => Err(block_has_a_value(ctx, tail, None)),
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

/// The last expression of a block checked against the type the place asks
/// for. A call whose `Host` that check does not find, where the place hides
/// its trace, is called as it stands and given back with what it did
/// behind what came before it (`lang.md` 4.2): an effect in tail position
/// after another needs no binding.
///
/// # Cost
///
/// One [`check`]; where the tail is a call and the place hides a trace, one
/// [`Ctx::checkpoint`] before it, and on the failure that it reads, one
/// [`Ctx::rewind`] and one [`crate::trace::tail_call`].
fn checked_tail<'r>(ctx: &mut Ctx<'_, 'r>, tail: ExprId, expected: &Value<'r>) -> Elab<'r, TermId> {
    if !crate::trace::is_tail_call(ctx, tail, expected)? {
        return check(ctx, tail, expected);
    }
    let checkpoint = ctx.checkpoint();
    let failed = match check(ctx, tail, expected) {
        Err(ElabError::Plain(diagnostic)) if diagnostic.code == codes::NO_ACCESS_HERE => diagnostic,
        other => return other,
    };
    ctx.rewind(checkpoint);
    let checkpoint = ctx.checkpoint();
    let origin = ctx.origin_of_expr(tail);
    match crate::trace::tail_call(ctx, tail, expected, origin) {
        Ok(Some(term)) => Ok(term),
        // A request a move answers, or a call to bind in front, stands on
        // what was made: the statement is elaborated again with it.
        Err(error @ (ElabError::Move(_) | ElabError::Bind(_))) => Err(error),
        Ok(None) | Err(_) => {
            ctx.rewind(checkpoint);
            Err(ElabError::Plain(failed))
        }
    }
}

/// The end of a path that gives an `Exited`, bare or as a field of a
/// constructor, written as the `match` with no branch on it: `exit` never
/// returns and nothing else gives one, so control never gets there, and the
/// path agrees with any usage and with any tokens (`lang.md` 2.6). `ty` is
/// the type of the value, and `stated` the type of the place, which holds
/// more where the path gives a tuple around its value. `None` for any other
/// end.
///
/// # Cost
///
/// Reads the bindings in front of the value (linear in their number, copied by
/// `lets_of`, which is called twice), walks the fields of a constructor or a tuple
/// for an `Exited` ([`exited_inside`]), and for a variable scans the locals down
/// to its level. It builds one `match` with no branch.
///
/// # Called by
///
/// [`tail_value`], `crate::loops::exit_leaf`, `crate::memory::end_cells`,
/// `crate::ctx::Ctx::make_end`.
pub(crate) fn exited_end<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    ty: &Value<'r>,
    stated: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let Some(exited) = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::EffectsExited)
    else {
        return Ok(None);
    };
    let bare = matches!(ctx.force(ty)?, Value::TypeCon(id, ..) if id == exited);
    let depth = ctx.depth();
    // The calls bound in front of the value run first.
    let store = ctx.cx().store();
    let mut at = term;
    let mut inner = depth.0;
    while let Some(Term::Let(id)) = store.term(at) {
        at = store.let_data(id).ok_or(CoreError::BadId)?.body;
        inner = inner.saturating_add(1);
    }
    let stop = match store.term(at) {
        // An end written so already, at the type of its value, is written
        // again at the type of the place.
        Some(Term::Match(id)) => store
            .match_data(id)
            .filter(|data| data.type_con == Some(exited) && data.branches.is_empty())
            .map(|data| data.scrutinee),
        Some(Term::Var(_) | Term::Proj(..)) if bare => Some(at),
        // A call is bound first, as a scrutinee that runs is (`lang.md`
        // 2.6).
        _ if bare => {
            let ty = ctx.quote(&lus_core::make::type_con_value(
                ctx.cx(),
                exited,
                ctx.cx().region().run(Vec::new()),
            ))?;
            let var = ctx.add(Term::Var(lus_term::ids::Ix(0)), origin);
            let body = no_branch_on(
                ctx,
                (exited, var),
                Lvl(depth.0.saturating_add(1)),
                stated,
                origin,
            )?;
            let id = ctx.cx_mut().store_mut().add_let(LetData {
                name: crate::content::HIDDEN,
                ty,
                written: Written::None,
                value: term,
                body,
            });
            return Ok(Some(ctx.add(Term::Let(id), origin)));
        }
        Some(Term::App(..) | Term::Tuple(..)) => {
            let lets = lets_of(ctx, term)?;
            exited_inside(ctx, at, (exited, &lets))?
        }
        _ => None,
    };
    let Some(scrutinee) = stop else {
        return Ok(None);
    };
    let lets = lets_of(ctx, term)?;
    let mut made = no_branch_on(ctx, (exited, scrutinee), Lvl(inner), stated, origin)?;
    for mut data in lets.into_iter().rev() {
        data.body = made;
        let id = ctx.cx_mut().store_mut().add_let(data);
        made = ctx.add(Term::Let(id), origin);
    }
    Ok(Some(made))
}

/// The bindings in front of a value, the outermost first.
fn lets_of<'r>(ctx: &Ctx<'_, 'r>, term: TermId) -> Elab<'r, Vec<LetData>> {
    let store = ctx.cx().store();
    let mut lets = Vec::new();
    let mut at = term;
    while let Some(Term::Let(id)) = store.term(at) {
        let data = store.let_data(id).ok_or(CoreError::BadId)?;
        at = data.body;
        lets.push(data);
    }
    Ok(lets)
}

/// A variable of type `Exited` among the fields of a value, through its
/// tuples and its constructors at any depth: the value holds what `exit`
/// gave. `lets` are the bindings in front of the value, under which it
/// stands.
fn exited_inside<'r>(
    ctx: &Ctx<'_, 'r>,
    term: TermId,
    (exited, lets): (TypeConId, &[LetData]),
) -> Elab<'r, Option<TermId>> {
    let store = ctx.cx().store();
    let fields = match store.term(term) {
        Some(Term::Var(ix)) => {
            return Ok(is_exited_var(ctx, ix, (exited, lets))?.then_some(term));
        }
        Some(Term::App(fun, args)) if matches!(store.term(fun), Some(Term::Ctor(..))) => args,
        Some(Term::Tuple(_, fields)) => fields,
        _ => return Ok(None),
    };
    for &field in store.terms(fields) {
        if let Some(found) = exited_inside(ctx, field, (exited, lets))? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// Whether the variable `ix`, under the bindings `lets` in front of the
/// value, is of type `Exited`: a binding of them by the type it is written
/// with, a local of the scope by its type.
fn is_exited_var<'r>(
    ctx: &Ctx<'_, 'r>,
    ix: Ix,
    (exited, lets): (TypeConId, &[LetData]),
) -> Elab<'r, bool> {
    let store = ctx.cx().store();
    let Some(from_inner) = (ix.0 as usize).checked_add(1) else {
        return Ok(false);
    };
    if let Some(at) = lets.len().checked_sub(from_inner) {
        let ty = lets.get(at).ok_or(CoreError::BadId)?.ty;
        let head = match store.term(ty) {
            Some(Term::App(fun, args)) if store.terms(args).is_empty() => store.term(fun),
            other => other,
        };
        return Ok(matches!(head, Some(Term::TypeCon(id, ..)) if id == exited));
    }
    let outer = from_inner - lets.len();
    let Some(level) = (ctx.depth().0 as usize).checked_sub(outer) else {
        return Ok(false);
    };
    for local in ctx.locals().iter().rev() {
        if local.level.0 as usize == level
            && matches!(local.kind, LocalKind::Bound | LocalKind::Defined(_))
        {
            return Ok(matches!(ctx.force(&local.ty)?, Value::TypeCon(id, ..) if id == exited));
        }
        if (local.level.0 as usize) < level {
            break;
        }
    }
    Ok(false)
}

/// Whether a term is the end of a path that gives an `Exited`, as
/// [`exited_end`] writes it: the `match` with no branch on one, after the
/// bindings in front of it.
///
/// # Cost
///
/// Walks the bindings in front of the term, linear in their number.
///
/// # Called by
///
/// `crate::memory::end_cells`, `crate::ctx::Ctx::make_end`.
pub(crate) fn is_exited_end<'r>(ctx: &Ctx<'_, 'r>, term: TermId) -> bool {
    let exited = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::EffectsExited);
    let store = ctx.cx().store();
    let mut at = term;
    loop {
        match store.term(at) {
            Some(Term::Let(id)) => match store.let_data(id) {
                Some(data) => at = data.body,
                None => return false,
            },
            Some(Term::Match(id)) => {
                return exited.is_some()
                    && store
                        .match_data(id)
                        .is_some_and(|data| data.type_con == exited && data.branches.is_empty());
            }
            _ => return false,
        }
    }
}

/// The `match` with no branch on an `Exited`, at the type `stated`, under
/// `depth` binders.
fn no_branch_on<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (exited, scrutinee): (TypeConId, TermId),
    depth: Lvl,
    stated: &Value<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    let under = Lvl(depth.0.saturating_add(1));
    let motive = quote(ctx.cx_mut(), under, stated, QuoteMode::Folded)?;
    let motive_name = ctx.no_name();
    let store = ctx.cx_mut().store_mut();
    let branches = store.add_branches(&[]);
    let id = store.add_match(MatchData {
        omitted: lus_term::term::Range::empty(),
        scrutinee,
        type_con: Some(exited),
        motive_name,
        motive,
        branches,
        default: None,
        place: None,
        of: None,
        respects: None,
    });
    Ok(ctx.add(Term::Match(id), origin))
}

/// LUS2027: the last expression has a value where none is asked for
/// (`lang.md` 2.7).
fn block_has_a_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    tail: ExprId,
    found: Option<&Value<'r>>,
) -> ElabError<'r> {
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
fn binding_of_no_value<'r>(ctx: &mut Ctx<'_, 'r>, value: ExprId, ty: &Value<'r>) -> Elab<'r, ()> {
    let Expr::Call { head, .. } = ctx.expr(value) else {
        return Ok(());
    };
    if matches!(ctx.expr(head), Expr::Ctor(_)) || !is_unit(ctx, ty)? {
        return Ok(());
    }
    // A function with no `->` is declared with the result `Unit` as it is
    // written: a lemma whose proposition computes to `Unit`, an order of two
    // closed numbers, has a value all the same (`lang.md` 2.5, 3.1).
    if let Some(global) = crate::names::global_named(ctx, head)
        && !declared_unit(ctx, global)
    {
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

/// Whether a global's declared type is a function whose result is written
/// `Unit` as it stands, with nothing to compute: a function with no `->`.
fn declared_unit<'r>(ctx: &Ctx<'_, 'r>, global: lus_term::ids::GlobalId) -> bool {
    let store = ctx.cx().store();
    let Some(ty) = ctx.cx().signature().global(global).map(|decl| decl.ty) else {
        return true;
    };
    let Some(Term::Pi(_, result, _)) = store.term(ty) else {
        return true;
    };
    let unit = ctx.cx().signature().builtins().type_con(Known::PreludeUnit);
    matches!(store.term(result), Some(Term::TypeCon(id, ..)) if Some(id) == unit)
}

/// Whether the operator that is the whole value of a binding was bound in
/// front under the binding's name, which leaves the statement nothing to
/// bind. One that stands where it is written, where a number or a type is
/// expected, leaves the binding to the statement (`lang.md` 2.12).
fn bound_by_its_operator<'r>(ctx: &Ctx<'_, 'r>, stmt: StmtId) -> bool {
    operator_binding(ctx, stmt).is_some_and(|(value, _)| {
        matches!(ctx.in_front(value), Some(crate::ctx::InFront::Operator(..)))
    })
}

/// The value of a binding and the name it binds, when the whole value is one
/// operator: `mid = lower + (upper - lower) / 2;` is bindings whose last one
/// is `(mid, e3) = fixed_integer_sum(lower, t2);` (`lang.md` 2.12), so the
/// operator's own binding is the binding of the source and the statement adds
/// nothing.
///
/// A declared type, an `else`, or a pattern that is no plain name each make the
/// statement more than the operator, and a comparison gives a `Decision`, whose
/// binding may take the value apart. Those keep the statement of their own.
fn operator_binding<'r>(ctx: &Ctx<'_, 'r>, stmt: StmtId) -> Option<(ExprId, Ident)> {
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
        // `mutable x = a + b;` gives `x` a new value as `x = a + b;` binds it
        // (`lang.md` 2.7).
        Stmt::Write { target, value } => {
            let Expr::Name(name) = ctx.expr(target) else {
                return None;
            };
            // A local with an address is written through its access, and a
            // constant takes a value the checker computes.
            if crate::memory::writes_a_cell(ctx, target) || writes_a_constant(ctx, target) {
                return None;
            }
            (name, value)
        }
        _ => return None,
    };
    // `m = minimum(a, b);` of an integer type is bound as an operator is, and
    // its binding is `(m, e) = fixed_integer_minimum(a, b);` (`lang.md` 2.12).
    let whole = match ctx.expr(value) {
        Expr::Binary { op, .. } => !op.compares(),
        Expr::Call { .. } => crate::extremes::operands(ctx, value).is_some(),
        _ => false,
    };
    whole.then_some((value, name))
}

/// The whole value of a binding that a tuple pattern takes apart, where it
/// is an operator of arithmetic or a call of `minimum` or `maximum`:
/// `(sum = s, same = e) = a + b;` binds the value and the equation of the
/// extern, as `(result = high) = shift_right(a = y, b = 56);` does, and
/// nothing of the operator is bound in front (`lang.md` 2.12).
fn tuple_of_call<'r>(ctx: &Ctx<'_, 'r>, stmt: StmtId) -> Option<ExprId> {
    let Stmt::Let {
        pat,
        ty: None,
        value,
        ..
    } = ctx.stmt(stmt)
    else {
        return None;
    };
    if !matches!(ctx.pat(pat), Pat::Tuple(_)) {
        return None;
    }
    hoist::taken_whole(ctx, value).map(|_| value)
}

/// The value a statement binds itself: the whole value of `x = e;`, of
/// `mutable x = e;` and of `e;`. A call of an action there is the binding of
/// the source (`lang.md` 2.7). The value of a binding with a pattern or
/// with exits is the scrutinee of a `match`, which is a path, so a call
/// there is bound in front like any other.
fn own_value<'r>(ctx: &Ctx<'_, 'r>, stmt: StmtId) -> Option<ExprId> {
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
///
/// # Cost
///
/// One `lus_core::eval::gives_a_new_value` of the term, which evaluates it, and
/// one new local.
///
/// # Called by
///
/// [`in_front`], [`read_in_front`], [`one_statement`], [`fact_of_statement`].
pub(crate) fn bring<'r>(
    ctx: &mut Ctx<'_, 'r>,
    sym: Option<Symbol>,
    name: lus_term::ids::Name,
    ty: Value<'r>,
    term: TermId,
    made: Value<'r>,
) -> Elab<'r, Lvl> {
    if lus_core::eval::gives_a_new_value(ctx.cx(), ctx.env(), term, 0)? {
        return Ok(ctx.push_bound(sym, name, ty, None));
    }
    // A path from a local held at `ghost` is no value of the program: it holds
    // no token to move, and its tokens stay where they are (`lang.md` 4.6).
    let erased = crate::tokens::path_of(ctx, term)
        .and_then(|(root, _)| ctx.local_at(root))
        .is_some_and(|local| local.mark == Some(lus_term::ids::Mark::Erased));
    let level = ctx.push_defined(sym, name, ty, made);
    // The core binds it too, so a value that is a path moves into it.
    if !erased {
        ctx.mark_moved_in();
    }
    Ok(level)
}

/// The expressions of a statement that a hoist point covers. The declared type
/// of a binding is not one of them: it stands in an erased position, where an
/// operator is LUS2016.
fn roots_of<'r>(ctx: &Ctx<'_, 'r>, stmt: StmtId) -> Vec<ExprId> {
    // A tuple pattern names the equation of the operator that is the whole
    // value, which is its extern called in place: only its operands are
    // bound in front.
    if let Some(operands) =
        tuple_of_call(ctx, stmt).and_then(|value| hoist::taken_whole(ctx, value))
    {
        return operands.to_vec();
    }
    match ctx.stmt(stmt) {
        // The value of a constant is computed by the checker, and is a point
        // of its own, as a `constant` is (`lang.md` 2.15).
        Stmt::Let {
            ty: Some(declared), ..
        } if ctx
            .ast()
            .is_some_and(|ast| crate::function::binds_a_constant(ast, declared)) =>
        {
            Vec::new()
        }
        Stmt::Write { target, .. } if writes_a_constant(ctx, target) => Vec::new(),
        Stmt::Let { value, .. } | Stmt::Write { value, .. } | Stmt::Expr(value) => vec![value],
        _ => Vec::new(),
    }
}

/// One statement and the rest of the block under it.
fn one_statement<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    stmt: StmtId,
    rest: &[StmtId],
    tail: Option<ExprId>,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_stmt(stmt);
    // What a statement wraps around the rest of the block is of the type the
    // rest makes.
    let rest_ty = made_type(ctx, block, expected)?;
    match ctx.stmt(stmt) {
        Stmt::Let {
            pat,
            ty,
            value,
            exits,
        } => {
            // The whole value is one operator, whose own binding already binds
            // this name (`lang.md` 2.12), so nothing is left of the statement.
            if bound_by_its_operator(ctx, stmt) {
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
            // A local function whose result is `constant U`, or one with a key
            // or a `Type` binder, is a definition at the top level, and the
            // name stands for it (`lang.md` 2.15).
            if ty.is_none()
                && exits.is_none()
                && let Pat::Name(name) = ctx.pat(pat)
                && let Some(function) = ctx.ast().and_then(|ast| {
                    let erased =
                        ctx.stands_erased() || !crate::function::names_only_erased(ctx, value);
                    crate::function::local_lifted_function(ast, value, erased)
                })
            {
                crate::function::lift_local_function(ctx, (name, value, function))?;
                return statements(ctx, block, rest, tail, expected);
            }
            // The step of an async function binds a local to its cell in
            // the task's frame (`lang.md` 2.10, 4.11).
            if let Expr::InFrame(address) = ctx.expr(value)
                && let Pat::Name(name) = ctx.pat(pat)
                && ty.is_none()
                && exits.is_none()
            {
                return crate::memory::in_frame(ctx, name.sym, address, origin, &mut |ctx| {
                    statements(ctx, block, rest, tail, expected)
                });
            }
            // A local bound to a constructor with fields left
            // `.Uninitialized` is a cell from the start, and the constructor
            // is started in it (`lang.md` 2.10).
            if let Pat::Name(name) = ctx.pat(pat)
                && exits.is_none()
                && let Some(declared) = ty
                && crate::memory::leaves_cells_empty(ctx, value)
            {
                return crate::memory::start_local(
                    ctx,
                    (name.sym, declared, value),
                    (block, origin),
                    &rest_ty,
                    &mut |ctx| statements(ctx, block, rest, tail, expected),
                );
            }
            let named = match ctx.pat(pat) {
                Pat::Name(name) => Some(name.sym),
                _ => None,
            };
            let (scrutinee, scrutinee_ty, written) = match tuple_of_call(ctx, stmt) {
                Some(call) => {
                    let (term, made) = hoist::whole_call(ctx, call)?;
                    (term, made, Written::None)
                }
                None => binding(ctx, named, ty, value)?,
            };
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
            // A mark is written at the head of a declared type, and only a
            // name declares one: a pattern binding and a binding with exits
            // take no type, so no mark (`lang.md` 2.1 and 2.7). The parser
            // reads no other form.
            if name.is_none() && written != Written::None {
                return Err(ElabError::Core(lus_term::error::CoreError::Malformed));
            }
            let Some(bound) = name else {
                // Any other pattern, and any `else`, is a `match` around the
                // rest of the block. The value is a statement of its own
                // before it, so what it asks is found first (`lang.md` 4.6).
                let floor = ctx.request_floor();
                crate::tokens::settle_statement(ctx, floor)?;
                let first = ctx.locals_len();
                let nodes = scope_nodes(rest, tail);
                let mut body = |ctx: &mut Ctx<'_, 'r>| {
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
                    &rest_ty,
                    &mut body,
                );
            };
            let text = ctx.name(bound.sym);
            let ty = ctx.quote(&scrutinee_ty)?;
            let written_value = ctx.eval(scrutinee)?;
            // A binding is its value, and a literal where a type names it
            // is the list of its full cells (`lang.md` 2.10).
            let made = crate::content::as_named(ctx, &scrutinee_ty, written_value)?;
            bring(ctx, Some(bound.sym), text, scrutinee_ty, scrutinee, made)?;
            if written == Written::Ghost {
                ctx.mark_erased();
            }
            // A constant has no cell in code that runs: each mention is its
            // value (`lang.md` 2.15).
            if ty_declares_a_constant(ctx, stmt) {
                ctx.mark_constant(written_value);
                let body = statements(ctx, block, rest, tail, expected)?;
                return Ok(binding_term(
                    ctx, text, ty, written, scrutinee, body, origin,
                ));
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
            let (term, ty) = infer(ctx, value)?;
            // What a call gives and nothing names stays in scope
            // (`lang.md` 2.7). A result that holds a token is written as
            // the call that gave it, which is how an error names the token.
            let name = match crate::tokens::gives_tokens(ctx, &ty)? {
                true => crate::tokens::name_of_call(ctx, value, term),
                false => ctx.no_name(),
            };
            fact_of_statement(ctx, (value, term, ty), (origin, name), &mut |ctx| {
                statements(ctx, block, rest, tail, expected)
            })
        }
        // `mutable path = e;` is read as `path = e;` is: the local takes the new
        // value from here on, and a field of a record opens it (`lang.md`
        // 2.7 and 2.10).
        Stmt::Write { target, value } => {
            erased_write(ctx, target)?;
            // The operator's own binding gave the name its new value.
            if bound_by_its_operator(ctx, stmt) {
                return statements(ctx, block, rest, tail, expected);
            }
            // A write through an address is a call of `memory.lus`
            // (`lang.md` 2.10).
            if let Some(made) =
                crate::memory::write_statement(ctx, target, value, origin, &rest_ty, &mut |ctx| {
                    statements(ctx, block, rest, tail, expected)
                })?
            {
                return Ok(made);
            }
            let loc = ctx.loc(origin);
            let (base, steps) = match write_target(ctx, target) {
                Target::Path(base, steps) => (base, steps),
                Target::Indexed => {
                    // An index of what has no cells is the error a read of
                    // it is (`lang.md` 2.10). One of what has cells is a call
                    // of `memory.lus` at a `Pointer`, which the run has not got
                    // (section 8, LUS1004).
                    infer(ctx, target)?;
                    return Err(crate::operator::unknown_builtin(
                        loc,
                        "Pointer",
                        "memory",
                        "a write through an index is a call of the module `memory` at a `Pointer`",
                    ));
                }
                // The target of a write is a name and its steps, and the
                // parser reads nothing else after `mutable` (`lang.md` 2.1).
                Target::Other => {
                    return Err(ElabError::Core(lus_term::error::CoreError::Malformed));
                }
            };
            let constant = steps.is_empty() && writes_a_constant(ctx, target);
            let (scrutinee, scrutinee_ty) = match constant {
                true => constant_value(ctx, target, value)?,
                false => written_value(ctx, target, value)?,
            };
            binding_of_no_value(ctx, value, &scrutinee_ty)?;
            if !steps.is_empty() {
                let mut body = |ctx: &mut Ctx<'_, 'r>| statements(ctx, block, rest, tail, expected);
                let written = (scrutinee, &scrutinee_ty);
                return opened::rebind_target(ctx, stmt, (base, &steps), written, &mut body);
            }
            // The type of a local may change by a write, and its layout may
            // not (`lang.md` 2.7 and 2.10).
            let before = ctx
                .lookup_local(base.sym)
                .and_then(|at| ctx.local(at))
                .filter(|local| {
                    local.kind.binds() && local.mark != Some(lus_term::ids::Mark::Erased)
                })
                .map(|local| local.ty);
            if let Some(before) = before
                && crate::roles::class_here(ctx, &before)? != lus_core::class::Class4::Zero
                && !fits(ctx, &before, &scrutinee_ty)?
            {
                let at = ctx.expr_loc(value);
                return Err(does_not_fit(ctx, at, &before, &scrutinee_ty));
            }
            let text = ctx.name(base.sym);
            let ty = ctx.quote(&scrutinee_ty)?;
            let made = ctx.eval(scrutinee)?;
            bring(ctx, Some(base.sym), text, scrutinee_ty, scrutinee, made)?;
            if constant {
                ctx.mark_constant(made);
            }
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
            Err(ElabError::never_reached(
                loc,
                "a statement the parser could not read",
            ))
        }
    }
}

/// Whether a value of type `to` fits a local of type `from`: the two have one
/// layout (`lang.md` 2.10), as 3.1 decides the lengths of their arrays. A type
/// that still holds an unknown fits, and its check is left to the core.
fn fits<'r>(ctx: &mut Ctx<'_, 'r>, from: &Value<'r>, to: &Value<'r>) -> Elab<'r, bool> {
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    match lus_core::check::typing::same_layout(cx, levels, &mut locals, from, to) {
        Ok(answer) => Ok(answer),
        Err(lus_term::error::CoreError::Malformed | lus_term::error::CoreError::BadId) => Ok(true),
        Err(error) => Err(error.into()),
    }
}

/// LUS4016: a value written to a local whose type has another layout
/// (`lang.md` 2.10).
fn does_not_fit<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: Loc,
    from: &Value<'r>,
    to: &Value<'r>,
) -> ElabError<'r> {
    let names = ctx.names();
    let from = ctx.show(from, &names);
    let to = ctx.show(to, &names);
    ElabError::of(
        Diagnostic::new(
            codes::MUT_TYPE_DOES_NOT_FIT,
            at,
            format!("`{to}` has another layout than `{from}`, the type of the local"),
        )
        .with_data("from", Data::str(from))
        .with_data("to", Data::str(to)),
    )
}

/// The rest of a block after one of its statements: the scope of what the
/// statement binds.
fn scope_nodes(rest: &[StmtId], tail: Option<ExprId>) -> Vec<NodeId> {
    let mut nodes: Vec<NodeId> = rest.iter().map(|stmt| NodeId::Stmt(*stmt)).collect();
    nodes.extend(tail.map(NodeId::Expr));
    nodes
}

/// The value of `mutable path = e;` on a local or a field of one. A value with
/// no type of its own, a number or a constructor, takes the type the
/// target has now; any other value keeps its own, which may differ from
/// the target's where the layout does not (`lang.md` 2.7 "Writes").
/// Whether a binding statement declares a type `constant T`.
fn ty_declares_a_constant<'r>(ctx: &Ctx<'_, 'r>, stmt: StmtId) -> bool {
    let Stmt::Let {
        ty: Some(declared), ..
    } = ctx.stmt(stmt)
    else {
        return false;
    };
    ctx.ast()
        .is_some_and(|ast| crate::function::binds_a_constant(ast, declared))
}

/// Whether a write names a constant: a local of type `constant T`, or a key
/// (`lang.md` 2.15).
fn writes_a_constant<'r>(ctx: &Ctx<'_, 'r>, target: ExprId) -> bool {
    let Expr::Name(name) = ctx.expr(target) else {
        return false;
    };
    ctx.lookup_local(name.sym)
        .and_then(|at| ctx.local(at))
        .is_some_and(|local| local.constant.is_some() || local.key)
}

/// The new value of a constant: closed, and computed by the checker, on a
/// path the checker decides, and not in the body of a loop that runs
/// (`lang.md` 2.15).
fn constant_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    target: ExprId,
    value: ExprId,
) -> Elab<'r, (TermId, Value<'r>)> {
    let text = crate::path::text_of(ctx, target);
    let around = if crate::block::innermost_loop(ctx).is_some() {
        Some("in the body of a loop that runs: write it before the loop")
    } else if ctx.branches_on_input() > 0 {
        Some("in a branch of a `match` on a value of the program: write it before the `match`")
    } else {
        None
    };
    if let Some(around) = around {
        let loc = ctx.expr_loc(target);
        return Err(ElabError::of(
            Diagnostic::new(
                codes::CONSTANT_WRITTEN_ON_A_RUNTIME_PATH,
                loc,
                format!("`{text}` is a constant, and this write stands {around}"),
            )
            .with_data("name", Data::str(text)),
        ));
    }
    let (_, ty) = infer(ctx, target)?;
    let term = crate::expr::computed_value(ctx, value, &ty, text)?;
    Ok((term, ty))
}

fn written_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    target: ExprId,
    value: ExprId,
) -> Elab<'r, (TermId, Value<'r>)> {
    if !takes_the_target_type(ctx, value) {
        return infer(ctx, value);
    }
    let (_, ty) = infer(ctx, target)?;
    let term = check(ctx, value, &ty)?;
    Ok((term, ty))
}

/// Whether an expression has no type of its own, so a write gives it the
/// type of the target (`lang.md` 2.3).
fn takes_the_target_type<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    match ctx.expr(expr) {
        Expr::Number(_)
        | Expr::Negative(_)
        | Expr::Ctor(_)
        | Expr::Tuple(_)
        | Expr::Lambda { .. } => true,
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
    /// Anything else, which the parser does not give: a path is at most as
    /// deep as the parser nests, which is less than the walk goes.
    Other,
}

/// Reads the target of a write: a name followed by field, index and `.dereference`
/// steps.
fn write_target<'r>(ctx: &Ctx<'_, 'r>, target: ExprId) -> Target {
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

/// LUS4030: a write in an erased position to a local bound outside it.
/// Nothing in an erased position runs, so a write there changes nothing
/// after it; a change the program wants is a statement of its own (`lang.md`
/// 2.7). A local bound in the erased position is the position's own.
fn erased_write<'r>(ctx: &Ctx<'_, 'r>, target: ExprId) -> Elab<'r, ()> {
    if ctx.position() != Position::Erased {
        return Ok(());
    }
    let mut at = target;
    for _ in 0..crate::path::MAX_PATH {
        match ctx.expr(at) {
            Expr::Path { base, .. } | Expr::Deref(base) | Expr::Index { base, .. } => at = base,
            _ => break,
        }
    }
    let Expr::Name(name) = ctx.expr(at) else {
        return Ok(());
    };
    let Some(local) = ctx
        .lookup_local(name.sym)
        .and_then(|index| ctx.local(index))
    else {
        return Ok(());
    };
    if !local.kind.binds() || local.bound_erased {
        return Ok(());
    }
    let text = ctx.text(name.sym).to_string();
    Err(ElabError::of(
        Diagnostic::new(
            codes::WRITE_IN_AN_ERASED_POSITION,
            ctx.expr_loc(target),
            format!(
                "`{text}` is bound outside this erased position, where nothing runs: write the change as a statement, `mutable {text} = ...;`"
            ),
        )
        .with_data("local", Data::str(text)),
    ))
}

/// LUS9003 for a read of a change that no statement bound, which the
/// elaborator never leaves (see `statements_in_scope`).
///
/// # Cost
///
/// Constant time: one diagnostic.
///
/// # Called by
///
/// [`statements_in_scope`], `crate::ctx::Ctx::read_of_local`.
pub(crate) fn unbound_change<'r>(at: Loc, why: &str) -> ElabError<'r> {
    ElabError::at(
        codes::INTERNAL_ERROR,
        at,
        format!("the compiler found its own data wrong: {why}, with no statement that binds it"),
    )
}

/// The name a write gives a new value must be a local that is in scope
/// already: `mutable x = e;` writes and never creates (`lang.md` 2.7). Any other
/// name is what a read of it would say.
fn written_local<'r>(ctx: &mut Ctx<'_, 'r>, stmt: StmtId) -> Elab<'r, ()> {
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
    // What is no local and still a name is a top-level definition, which no
    // write changes (`lang.md` 2.7).
    let text = ctx.text(name.sym).to_string();
    Err(ElabError::of(
        Diagnostic::new(
            codes::WRITE_TO_A_TOP_LEVEL_NAME,
            loc,
            format!(
                "`{text}` is a top-level definition, and nothing writes it: bind a local, `{text}_now = {text};`"
            ),
        )
        .with_data("name", Data::str(text)),
    ))
}

/// A binding only creates: a name it binds that is already a local in scope
/// is LUS2032, since there is no shadowing and a change is a write (`lang.md`
/// 2.7).
fn created_local<'r>(ctx: &mut Ctx<'_, 'r>, stmt: StmtId) -> Elab<'r, ()> {
    let Stmt::Let { pat, .. } = ctx.stmt(stmt) else {
        return Ok(());
    };
    let Some(ast) = ctx.ast() else {
        return Ok(());
    };
    let Some(name) = ast
        .pattern_names(pat)
        .into_iter()
        .find(|name| ctx.lookup_local(name.sym).is_some())
    else {
        return Ok(());
    };
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    let mut diagnostic = Diagnostic::new(
        codes::NAME_ALREADY_BOUND,
        loc,
        format!("`{text}` already exists: write `mutable {text} = e`"),
    )
    .with_data("name", Data::str(&text));
    // A statement `name = e;` that binds the name alone is the write
    // `mutable name = e;`, which is what it says where there is no
    // shadowing (`lang.md` 2.7).
    let source = ctx.session().sources.text(loc.file);
    let before = source
        .get(..name.span.start as usize)
        .and_then(|text| text.trim_end().chars().last());
    let after = source
        .get(name.span.end as usize..)
        .map(str::trim_start)
        .unwrap_or_default();
    if matches!(before, None | Some(';' | '{' | '}'))
        && after.starts_with('=')
        && !after.starts_with("==")
    {
        let at = lus_diag::span::Span::empty(name.span.start);
        diagnostic = diagnostic.with_edit(ctx.loc_of_span(at), "mutable ");
    }
    Err(ElabError::of(diagnostic))
}

/// Whether the rest of a block names the local.
fn mentioned_after(ast: &Ast, name: Symbol, rest: &[StmtId], tail: Option<ExprId>) -> bool {
    let mut nodes: Vec<NodeId> = rest.iter().map(|&stmt| NodeId::Stmt(stmt)).collect();
    nodes.extend(tail.map(NodeId::Expr));
    ast.bare_names(nodes).any(|found| found.sym == name)
}

/// A statement `e;`: its value is bound with no name around the rest of the
/// block. When the value is a fact of a goal form, that binding is the fact in
/// scope, as `_ = e;` would be (`lang.md` 2.7 and 3.1), and an error names it
/// by the statement.
fn fact_of_statement<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value: (ExprId, TermId, Value<'r>),
    (origin, name): (Origin, Name),
    rest: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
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
fn is_fact<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> bool {
    decides_a_hole(ctx.cx(), ty, 0).is_some()
}

/// One binding around the rest of the block.
fn binding_term<'r>(
    ctx: &mut Ctx<'_, 'r>,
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
        value,
        body,
    });
    ctx.add(Term::Let(id), origin)
}

/// The value of a binding, its type and the mark written on it: with a
/// declared type the type comes first and the value is checked against it.
/// The value of a ghost binding is not in the running program (`lang.md`
/// 1.2).
fn binding<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: Option<Symbol>,
    ty: Option<ExprId>,
    value: ExprId,
) -> Elab<'r, (TermId, Value<'r>, Written)> {
    // A `type` bound to a name is named after it (`lang.md` 2.4).
    if let Some(name) = name {
        crate::inductive::note_binding_name(ctx, value, name);
    }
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
    let constant = ctx
        .ast()
        .is_some_and(|ast| crate::function::binds_a_constant(ast, declared));
    let term = match constant {
        true => {
            let name = name.map_or_else(|| "_".to_string(), |name| ctx.text(name).to_string());
            crate::expr::computed_value(ctx, value, &ty, name)
        }
        false => check(ctx, value, &ty),
    };
    if let Some(was) = was {
        ctx.set_position(was);
    }
    Ok((term?, ty, written))
}
