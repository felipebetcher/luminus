//! Hoist points.
//!
//! An operator is a call that leaves an equation behind, so it cannot stand
//! inside an expression: `lang.md` 2.12 says it is bound in front of the
//! statement it is written in. A hoist point is a place where such a binding
//! can go: a statement of a block, the last expression of a block after its
//! statements, the body of a `match` branch, a branch after `else`, and the
//! value of a top-level definition.
//!
//! A block with no statement inside an expression is no point of its own: it
//! only groups, so its operators belong to the point around it and are bound
//! in front of the statement it stands in (`lang.md` 2.12).
//!
//! [`point`] elaborates one. It lists the operators under it, binds each one
//! as `lang.md` 2.12 writes it, and wraps what the rest of the point makes in
//! those bindings. The list is by `ExprId`, so the use of an operator inside
//! the point is the variable its binding made, which `operator::binary`
//! answers.
//!
//! An operator of arithmetic, of bits or a shift gives a tuple of the value
//! and an equation, so its binding is a `Match` on that tuple: the equation has to be a binder of the
//! term, because the holes after it are functions of what is in scope and
//! `lang.md` 2.12 says the equations are hypotheses for every later hole.
//! `<` and `==` give one value, so theirs is a `Let`. A call of `minimum` or
//! `maximum` of an integer type is the extern of the machine, which gives
//! a value and its equation too, and is bound as an operator of arithmetic
//! is (`extremes.rs`).
//!
//! Where a tuple pattern takes the whole value of a binding apart, an
//! operator or such a call there is the call of its extern itself, and the
//! pattern names its value and its equation: only its operands are bound in
//! front (`taken_whole`).
//!
//! A call that is no term is bound the same way (`lang.md` 2.7 and rule 6 of
//! 1.3): it stands in code only, and what it gives is a new value. Its
//! binding is a `Let` with no definition, in front of the statement, in the
//! same order as the operators. So such a call may be an argument, the head
//! of a path or the scrutinee of a `match`. The call a statement binds
//! itself, the value of `x = f(a);` and of `f(a);`, stays where it is.
//!
//! A call of an action is known before it is read, by the name or by the
//! type of its callee. Any other call that is no term, one through a
//! function value that is not known or one that is given a code address
//! that is not closed, is known once it is read: the point is then read
//! again with that call among its bindings.

use std::collections::BTreeMap;

use lus_core::class::Class4;
use lus_core::integer::keys_at;
use lus_core::value::{Closure, Lazy, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Ast, BinOp, Expr, ExprId, Ident, NodeId, Stmt, StmtId};
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, Lvl, Mark, Name, Origin, TermId};
use lus_term::integer::Operation;
use lus_term::library::Known;
use lus_term::term::{Binder, BranchData, LetData, MatchData, Term, Written};

use crate::call::{Applied, Entry};
use crate::ctx::{Ctx, InFront, LocalKind, Position, SelfFunction};
use crate::error::{Elab, ElabError};
use crate::hypotheses::Anonymous;
use crate::names::Resolved;
use crate::operator;

/// Elaborates a hoist point: every operator under `roots` is bound in front of
/// what `body` makes, and the term is the bindings around it.
///
/// `roots` are the expressions the point is made of, which is one for a
/// statement and the value for a definition. `expected` is the type the point
/// is checked against, when the place has one, because a binding in front of
/// it does not change that type.
///
/// `names` is the expression the point stands for and the name the source
/// bound it to, when the whole value of a binding is one operator: `lang.md`
/// 2.12 writes `mid = lower + (upper - lower) / 2;` as bindings whose last one
/// is `(mid, e3) = fixed_integer_sum(lower, t2);`, so the value of that operator is
/// the binding of the source and there is no second one. Every other operator
/// keeps the name its extern gives the field.
pub fn point<'r>(
    ctx: &mut Ctx<'_, 'r>,
    roots: &[ExprId],
    names: Option<(ExprId, Ident)>,
    expected: Option<&Value<'r>>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    point_of(ctx, roots, (names, Root::Expected), None, expected, body)
}

/// The same for an expression in tail position: the last expression of a
/// block or the body of a branch, through blocks with no statement. A call
/// there is in code where it stands, as the call a statement binds itself
/// is: what it gives is the value of the block. So it is not bound in front,
/// and the cells that end before the value is given end before the call
/// (`lang.md` 2.10, 2.14). What `body` makes need not be the value of the
/// tail alone: `made` is the type of what it makes, and `value` the type of
/// the value, which an operator of two literals that is the value takes.
pub fn tail_point_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    tail: ExprId,
    (made, value): (Option<&Value<'r>>, &Value<'r>),
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    tail_point_with(ctx, tail, (made, Root::Given(value)), body)
}

/// [`tail_point_of`], and the same where what `body` makes is the value.
fn tail_point_with<'r>(
    ctx: &mut Ctx<'_, 'r>,
    tail: ExprId,
    (expected, root): (Option<&Value<'r>>, Root<'_, 'r>),
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let mut own = tail;
    for _ in 0..lus_term::error::MAX_DEPTH {
        match ctx.expr(own) {
            Expr::Block {
                stmts,
                tail: Some(inner),
            } if ctx.stmt_list(stmts).is_empty() => own = inner,
            _ => break,
        }
    }
    point_of(ctx, &[tail], (None, root), Some(own), expected, body)
}

/// What gives the type of the value of a point, which an arithmetic operator
/// that is that value, or an operand of one that is, is expected to have
/// (`lang.md` 2.12).
#[derive(Clone, Copy)]
pub enum Root<'a, 'r> {
    /// The type the point is checked against.
    Expected,
    /// This type, where the point makes more than the value.
    Given(&'a Value<'r>),
    /// The type a binding declares, written here.
    Declared(ExprId),
    /// Nothing: the point is a statement whose value has no type of its own.
    None,
}

/// The same for a statement. `own` is the value the statement binds itself,
/// the whole value of `x = e;` or of `e;`: a call of an action there is the
/// binding of the source, so it stays where it is (`lang.md` 2.7).
pub fn point_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    roots: &[ExprId],
    (names, root): (Option<(ExprId, Ident)>, Root<'_, 'r>),
    own: Option<ExprId>,
    expected: Option<&Value<'r>>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    // A point is a statement, or the last expression of a block, wherever
    // it stands: one inside a block that is erased binds in front of it as
    // any does (`lang.md` 2.7). An operator is bound there too, and is the
    // error of 2.12 only where it stands in an erased position and the
    // point runs (`operator::binary`). A call of an action in an erased
    // position is LUS4021, which the passes over the core report.
    let Some(ast) = ctx.ast() else {
        return body(ctx);
    };
    // Every call under the point: one that turns out to be no term where it
    // stands is bound in front of the point too (`lang.md` 2.7).
    let mut calls: Vec<ExprId> = Vec::new();
    for root in roots {
        operators(ctx, ast, *root, Walk::Calls, &mut calls);
    }
    calls.retain(|expr| is_a_call(ast, *expr) || is_nested(ast, *expr));
    if calls.is_empty() {
        return again(ctx, ast, roots, &mut |ctx| {
            once(ctx, ast, roots, (names, root), own, expected, &mut *body)
        });
    }
    ctx.enter_point(calls, roots);
    let made = again(ctx, ast, roots, &mut |ctx| {
        once(ctx, ast, roots, (names, root), own, expected, &mut *body)
    });
    // A part this point binds is bound by the retry of its statement, which
    // elaborates the statement again with it in front (`lang.md` 2.7).
    let made = match made {
        Err(ElabError::Bind(mut unbound))
            if !ctx.binds_first(unbound.call) && ctx.point_binds(unbound.call) =>
        {
            unbound.owned = true;
            Err(ElabError::Bind(unbound))
        }
        other => other,
    };
    ctx.leave_point();
    made
}

/// Reads a point once, and again for each operator it bound in front that
/// turns out to stand where a number or a type is expected, which then
/// stands where it is written (`lang.md` 2.12).
fn again<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ast: &Ast,
    roots: &[ExprId],
    read: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    loop {
        let checkpoint = ctx.checkpoint();
        match read(ctx) {
            Err(ElabError::Bind(unbound))
                if unbound.operator
                    && !ctx.left_operator(unbound.call)
                    && binds_operator(ctx, ast, roots, unbound.call) =>
            {
                ctx.rewind(checkpoint);
                ctx.leave_operator(unbound.call);
                ctx.note_left_error(unbound.call, unbound.otherwise);
            }
            other => return other,
        }
    }
}

/// Whether an operator is one of those under the roots of a point.
fn binds_operator<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ast: &Ast,
    roots: &[ExprId],
    operator: ExprId,
) -> bool {
    let mut found: Vec<ExprId> = Vec::new();
    for root in roots {
        operators(ctx, ast, *root, Walk::Operators, &mut found);
    }
    found.contains(&operator)
}

/// One reading of a point: the operators and the calls known to be no term
/// are bound in front of what `body` makes.
fn once<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ast: &Ast,
    roots: &[ExprId],
    (names, root): (Option<(ExprId, Ident)>, Root<'_, 'r>),
    own: Option<ExprId>,
    expected: Option<&Value<'r>>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    // Where the value of the point is a number or a type, an operator that
    // is that value is no operator of the machine, and nothing of it is
    // bound in front (`lang.md` 2.12).
    let numbers = match root {
        Root::Expected => match expected {
            Some(expected) => crate::numbers::expects_no_machine(ctx, expected)?,
            None => false,
        },
        Root::Given(value) => crate::numbers::expects_no_machine(ctx, value)?,
        Root::Declared(declared) => crate::numbers::written_no_machine(ctx, declared)?,
        Root::None => false,
    };
    let mut found = bound_by(ctx, ast, roots, numbers);
    // The call the statement binds itself is in code where it stands, but
    // for `alloca`, whose cell is bound in front of it (`lang.md` 4.2), and
    // for `minimum` and `maximum` of an integer type, bound as an operator
    // is (`lang.md` 2.12).
    let own = own.filter(|own| {
        is_a_call(ast, *own)
            && !crate::memory::binds(ctx, *own)
            && !crate::extremes::binds_in_front(ctx, *own)
    });
    // The value of a top-level definition is the checker's and nothing of it
    // runs (`lang.md` 2.2), so a call that is no term has no code to stand
    // in there. A `constant` says what is stuck in it itself (`lang.md` 2.15).
    if ctx.at_top_level() && ctx.inside_const() == 0 {
        let action = found
            .iter()
            .chain(own.iter())
            .copied()
            .find(|expr| runs_as_code(ctx, ast, *expr));
        if let Some(call) = action {
            return Err(crate::call::action_at_top_level(ctx, call));
        }
    }
    found.retain(|expr| Some(*expr) != own);
    if let Some(own) = own {
        ctx.stand_in_code(own);
    }
    if found.is_empty() {
        let made = body(ctx);
        if let Some(own) = own {
            ctx.leave_code(own);
        }
        return made;
    }
    // A point inside this one sees the bindings of the points around it, which
    // are in scope there; the table as it was is back when this one ends.
    let outer = ctx.swap_in_front(BTreeMap::new());
    ctx.swap_in_front(outer.clone());
    let here = ctx.locals_len();
    // What a binding of the point defines its fields to be leaves with them.
    let defs = ctx.cx().def_count();
    // A move that what follows the bindings asks is written after them,
    // where the tokens they gave back are in scope (`lang.md` 4.6).
    let mut after = |ctx: &mut Ctx<'_, 'r>| match expected {
        Some(expected) => crate::moves::retried(ctx, expected, &mut *body),
        None => body(ctx),
    };
    let made = bindings(
        ctx,
        (ast, roots),
        &found,
        (names, root),
        expected,
        &mut after,
    );
    ctx.truncate_locals(here);
    ctx.cx_mut().truncate_defs(defs);
    ctx.swap_in_front(outer);
    for expr in found.iter().chain(own.iter()) {
        let operator = matches!(ast.expr(*expr), Expr::Binary { .. })
            || crate::extremes::binds_in_front(ctx, *expr);
        if !operator {
            ctx.set_in_front(*expr, None);
            ctx.leave_code(*expr);
        }
    }
    made
}

/// What the point made of `roots` binds in front of its statement, as it
/// stands now: its operators and the reads that run before a construct.
/// With `numbers`, a root that is an operator stands where a number or a
/// type is expected, and none of it is bound.
fn bound_by<'r>(ctx: &mut Ctx<'_, 'r>, ast: &Ast, roots: &[ExprId], numbers: bool) -> Vec<ExprId> {
    let mut found: Vec<ExprId> = Vec::new();
    for root in roots {
        if numbers && is_an_operator(ast, *root) {
            continue;
        }
        operators(ctx, ast, *root, Walk::Actions, &mut found);
    }
    // A point around this one already bound the operators of a block with no
    // statement that this point is the last expression of.
    found.retain(|expr| {
        !matches!(
            ctx.in_front(*expr),
            Some(InFront::Operator(..) | InFront::Part(..) | InFront::Block(..))
        )
    });
    // A name or a call that runs before a block, a `match` or a loop bound
    // in front is bound in front before it, so that it reads what was there
    // before the construct ran (`lang.md` 2.7). Any other is read where it
    // stands.
    let mut later = false;
    let mut kept: Vec<ExprId> = Vec::with_capacity(found.len());
    for expr in found.into_iter().rev() {
        if is_nested(ast, expr) {
            later = true;
        } else if is_read(ctx, ast, expr) && !later {
            continue;
        }
        kept.push(expr);
    }
    kept.reverse();
    kept
}

/// Whether the point of a statement whose value is `value` binds anything
/// in front of it, as it stands now.
pub fn binds_before<'r>(ctx: &mut Ctx<'_, 'r>, value: ExprId) -> bool {
    let Some(ast) = ctx.ast() else {
        return false;
    };
    !bound_by(ctx, ast, &[value], false).is_empty()
}

/// Whether an expression is an operator, through blocks that only group.
fn is_an_operator(ast: &Ast, expr: ExprId) -> bool {
    let mut own = expr;
    for _ in 0..lus_term::error::MAX_DEPTH {
        match *ast.expr(own) {
            Expr::Block {
                stmts,
                tail: Some(inner),
            } if stmts.is_empty() => own = inner,
            Expr::Binary { .. } => return true,
            _ => return false,
        }
    }
    false
}

/// What a walk over a hoist point lists beside its operators.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Walk {
    /// Nothing.
    Operators,
    /// Each call known to be no term: a call of an action by its name or by
    /// the type of its callee, and one found to be no term where it stood.
    Actions,
    /// Every call.
    Calls,
}

/// Whether an expression is a call of a function: a constructor is no
/// function (`lang.md` 2.3).
fn is_a_call(ast: &Ast, expr: ExprId) -> bool {
    match *ast.expr(expr) {
        Expr::Call { head, .. } => !matches!(ast.expr(head), Expr::Ctor(_)),
        _ => false,
    }
}

/// Whether a call names an action as its callee: a name or a path that
/// reaches a definition the table of actions holds, or the self name of one
/// (rule 6 of `lang.md` 1.3). The callee is read as a call reads it, and
/// what it does not reach is the call's own error.
fn calls_an_action<'r>(ctx: &mut Ctx<'_, 'r>, ast: &Ast, call: ExprId) -> bool {
    let Expr::Call { head, .. } = *ast.expr(call) else {
        return false;
    };
    // A definition called by its name is an action when the table says so.
    if let Some(global) = callee_global(ctx, ast, call) {
        return ctx.cx().signature().is_action(global);
    }
    // A call through a variable, or through a field of one, is read by the
    // type of its callee, whatever its head.
    if !matches!(*ast.expr(head), Expr::Name(_) | Expr::Path { .. }) {
        return false;
    }
    let Some((_, ty)) = variable_path(ctx, ast, head) else {
        return false;
    };
    acts_by_type(ctx, &ty)
}

/// Whether a call stands in code only: it names an action, or it was found
/// to be no term where it stood, and it is no call of a function whose
/// result is `constant`, which the checker runs (`lang.md` 2.15).
fn runs_as_code<'r>(ctx: &mut Ctx<'_, 'r>, ast: &Ast, call: ExprId) -> bool {
    if !is_a_call(ast, call) {
        return false;
    }
    if callee_global(ctx, ast, call)
        .is_some_and(|global| ctx.cx().signature().runs_in_checker(global))
    {
        return false;
    }
    ctx.binds_first(call) || calls_an_action(ctx, ast, call)
}

/// The definition a call names as its callee: by a name or a path, or as the
/// self name of one.
fn callee_global<'r>(ctx: &mut Ctx<'_, 'r>, ast: &Ast, call: ExprId) -> Option<GlobalId> {
    let Expr::Call { head, .. } = *ast.expr(call) else {
        return None;
    };
    let local = match *ast.expr(head) {
        Expr::SelfFn => ctx.lookup_self(),
        Expr::Name(name) => ctx.lookup_local(name.sym),
        _ => None,
    };
    if let Some(at) = local
        && let Some(LocalKind::SelfFunction(SelfFunction::Definition(global))) =
            ctx.local(at).map(|local| &local.kind)
    {
        return Some(*global);
    }
    crate::names::global_named(ctx, head)
}

/// The names of the keys of the definition a call names by its callee, and
/// of its binders written `ghost`, bare or through a module (`lang.md` 1.2 and
/// 2.15), each with whether it is a key. A callee of any other form has
/// none here.
fn key_names<'r>(ctx: &mut Ctx<'_, 'r>, ast: &Ast, call: ExprId) -> Vec<(String, bool)> {
    let Expr::Call { head, .. } = *ast.expr(call) else {
        return Vec::new();
    };
    let Some(global) = crate::names::global_named(ctx, head) else {
        return Vec::new();
    };
    let Some(ty) = ctx.cx().signature().global(global).map(|decl| decl.ty) else {
        return Vec::new();
    };
    let store = ctx.cx().store();
    let Some(Term::Pi(telescope, _, _)) = store.term(ty) else {
        return Vec::new();
    };
    store
        .telescope(telescope)
        .unwrap_or_default()
        .iter()
        .filter(|binder| binder.key || binder.written == lus_term::term::Written::Ghost)
        .map(|binder| (ctx.text_of(binder.name), binder.key))
        .collect()
}

/// The value and the type of a callee that is a variable in scope, a
/// definition, or a path of fields on one: a parameter, a field of a key,
/// a field of an instance. `None` for any other callee, and for a path
/// with no such field, which is the call's own error.
fn variable_path<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ast: &Ast,
    expr: ExprId,
) -> Option<(Value<'r>, Value<'r>)> {
    match *ast.expr(expr) {
        Expr::Name(name) => match crate::names::resolve(ctx, name).ok()? {
            Resolved::Local(at) => {
                let local = ctx.local(at)?;
                match local.kind {
                    LocalKind::Bound => Some((Value::var(local.level), local.ty)),
                    _ => None,
                }
            }
            // An instance of a trait: its fields are what it was built with
            // (`lang.md` 4.7).
            Resolved::Global(global) => {
                let ty = ctx.cx().signature().global(global)?.ty;
                let ty = ctx.eval_in(&lus_core::value::Env::empty(), ty).ok()?;
                let term = lus_core::make::add_global(ctx.cx_mut(), global, Origin::CHECKER);
                let value = ctx.eval(term).ok()?;
                Some((value, ty))
            }
        },
        Expr::Path { base, field } => {
            let (value, ty) = variable_path(ctx, ast, base)?;
            let found = crate::path::field_by_name(ctx, &ty, &value, field).ok()?;
            let value = lus_core::eval::project(ctx.cx(), value, found.number, found.name).ok()?;
            Some((value, found.ty))
        }
        _ => None,
    }
}

/// Whether a type is a function type that acts, under the variables in
/// scope (rule 6 of `lang.md` 1.3).
pub(crate) fn acts_by_type<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> bool {
    let types = |level: Lvl| ctx.local_at(level).map(|local| local.ty);
    lus_core::check::action::acts_by_type(ctx.cx(), ctx.depth(), &types, ty).unwrap_or(false)
}

/// Whether a hoist point over this expression has anything to bind. A caller
/// with no type for the point needs one when it has, because the binding of
/// an operator that gives an equation is a `match`, whose type is written
/// out.
pub fn has_operator<'r>(ctx: &mut Ctx<'_, 'r>, root: ExprId) -> bool {
    let Some(ast) = ctx.ast() else {
        return false;
    };
    let mut found: Vec<ExprId> = Vec::new();
    // The binding of a call is a `Let`, whose type is the call's own.
    operators(ctx, ast, root, Walk::Operators, &mut found);
    !found.is_empty()
}

/// The operators of one hoist point, operands before their operator and left
/// before right, which is the order `lang.md` 2.12 binds them in.
///
/// The walk stops at the nearer hoist point: a nested block with statements,
/// the body of a lambda, of a function or of a `loop`, and a branch body are
/// none of this point's. A block with no statement only groups, so the walk
/// goes into its last expression (`lang.md` 2.12). It stops at every type as well, and at the measure of a `loop`,
/// which are erased and hold no statement.
///
/// With [`Walk::Actions`], a call that is no term is one of them, after its
/// arguments (`lang.md` 2.7).
fn operators<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ast: &Ast,
    expr: ExprId,
    actions: Walk,
    found: &mut Vec<ExprId>,
) {
    // A read through an address is a call of `memory.lus` that takes the
    // access to the cell, so it is bound in front as an operator is, after
    // what its path runs (`lang.md` 2.10). So is an address that a call or
    // a read makes, and the `Frozen` of a string literal (`lang.md` 2.11).
    if crate::memory::binds(ctx, expr) {
        match *ast.expr(expr) {
            Expr::AddressOf(inner) => place_parts(ctx, ast, inner, actions, found),
            // The arguments of `alloca` run before its cell is made.
            Expr::Call { args, .. } => {
                for arg in ast.args(args) {
                    operators(ctx, ast, arg.value, actions, found);
                }
            }
            _ => place_parts(ctx, ast, expr, actions, found),
        }
        found.push(expr);
        return;
    }
    match *ast.expr(expr) {
        // `m/n` of two literals is one literal where a `Part` is expected
        // (`lang.md` 2.11), so nothing binds it in front: where a `u64` is
        // expected it is read where it stands (`operator::binary`).
        Expr::Binary { .. } if crate::memory::is_fraction(ctx, expr) => {}
        // An operator where a number or a type is expected stands where it
        // is written, and so does one with a constructor of `Natural` or of
        // `Integer` as an operand, which no integer type has (`lang.md` 2.12).
        Expr::Binary { lhs, rhs, .. }
            if ctx.left_operator(expr)
                || crate::numbers::number_constructor(ctx, lhs)
                || crate::numbers::number_constructor(ctx, rhs) => {}
        Expr::Binary { lhs, rhs, .. } => {
            operators(ctx, ast, lhs, actions, found);
            operators(ctx, ast, rhs, actions, found);
            found.push(expr);
        }
        // `minimum(a, b)` or `maximum(a, b)` that leaves the order to the
        // table may be the extern of the machine, which leaves an equation as
        // an operator does: it is listed as one, after its operands, and is
        // read as the prelude's function where its operands turn out to be
        // of no integer type (`lang.md` 2.12).
        Expr::Call { .. } if crate::extremes::binds_in_front(ctx, expr) => {
            for operand in crate::extremes::operands(ctx, expr).into_iter().flatten() {
                operators(ctx, ast, operand, actions, found);
            }
            found.push(expr);
        }
        // A name read where the statement runs, which a construct after it
        // may change.
        Expr::Name(_) if actions == Walk::Actions && runs_here(ctx, ast, expr) => {
            found.push(expr);
        }
        // The argument of `decide(P)` is a proposition, read where a sort is
        // expected: an operator in it is its claim, and nothing in it runs
        // (`lang.md` 2.12).
        Expr::Call { head, .. } if crate::decide::is_form(ctx, head) => {}
        Expr::Call { head, args } => {
            operators(ctx, ast, head, actions, found);
            let keys = key_names(ctx, ast, expr);
            let numbers = crate::numbers::number_arguments(ctx, ast, expr);
            for (at, arg) in ast.args(args).iter().enumerate() {
                // An operator given to a binder of a number or of a type is
                // no operator of the machine, and is erased with the
                // argument (`lang.md` 2.12).
                if numbers.get(at).copied().unwrap_or(false) && is_an_operator(ast, arg.value) {
                    continue;
                }
                // The argument of a key is computed by the checker, and is a
                // point of its own, as a `constant` is (`lang.md` 2.15). The
                // argument of a binder written `ghost` is only mentioned, and
                // nothing in it runs (`lang.md` 1.2, 2.12): no call and no
                // read through an access. A bare name there is still read
                // where the statement runs, before a cell ends in front of a
                // tail.
                let skipped = arg.name.and_then(|name| {
                    keys.iter()
                        .find(|(key, _)| key == ctx.text(name.sym))
                        .map(|(_, is_key)| *is_key)
                });
                match skipped {
                    Some(true) => continue,
                    Some(false) if !matches!(ast.expr(arg.value), Expr::Name(_)) => continue,
                    _ => {}
                }
                operators(ctx, ast, arg.value, actions, found);
            }
            let binds = match actions {
                Walk::Operators => false,
                // A constructor builds a value of what it is given, and reads
                // nothing of its own.
                Walk::Actions => !matches!(ast.expr(head), Expr::Ctor(_)),
                Walk::Calls => true,
            };
            if binds {
                found.push(expr);
            }
        }
        Expr::Tuple(elems) => {
            for elem in ast.args(elems) {
                operators(ctx, ast, elem.value, actions, found);
            }
        }
        // The elements of a list literal run left to right where the
        // statement runs (`lang.md` 2.7, 2.11). The count of `[value;
        // count]` is erased, and nothing in it runs.
        Expr::List(elems) => {
            for elem in ast.expr_list(elems) {
                operators(ctx, ast, *elem, actions, found);
            }
        }
        Expr::Repeat { value, .. } => operators(ctx, ast, value, actions, found),
        Expr::Path { base, .. } => operators(ctx, ast, base, actions, found),
        Expr::Block {
            stmts,
            tail: Some(tail),
        } if stmts.is_empty() => operators(ctx, ast, tail, actions, found),
        Expr::Match { scrutinee, .. } => {
            operators(ctx, ast, scrutinee, actions, found);
            nested_part(ctx, expr, actions, found);
        }
        Expr::Loop(id) => {
            // The first values of the state stand outside the loop, so they
            // belong to the statement the loop stands in (`lang.md` 2.14).
            if let Some(data) = ast.loop_data(id) {
                for state in ast.loop_states(data.states) {
                    if let Some(start) = state.start {
                        operators(ctx, ast, start, actions, found);
                    }
                }
            }
            nested_part(ctx, expr, actions, found);
        }
        Expr::Block { .. } => nested_part(ctx, expr, actions, found),
        _ => {}
    }
}

/// A block with statements, a `match` or a loop, which a point binds in
/// front of its statement once it is found to need it (`lang.md` 2.7): every
/// one is the point's own, and one found so is bound.
fn nested_part<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId, actions: Walk, found: &mut Vec<ExprId>) {
    let listed = match actions {
        Walk::Operators => false,
        Walk::Actions => ctx.binds_first(expr),
        Walk::Calls => true,
    };
    if listed {
        found.push(expr);
    }
}

/// A block with statements, a `match` or a loop.
pub(crate) fn is_nested(ast: &Ast, expr: ExprId) -> bool {
    match ast.expr(expr) {
        Expr::Block { stmts, .. } => !stmts.is_empty(),
        Expr::Match { .. } | Expr::Loop(_) => true,
        _ => false,
    }
}

/// Whether a part of a point only reads: a name, or a call that the point
/// does not have to bind. It is bound in front only before a construct that
/// is.
fn is_read<'r>(ctx: &mut Ctx<'_, 'r>, ast: &Ast, expr: ExprId) -> bool {
    // A read through an address takes the access to the cell, and is bound
    // as an operator is.
    if crate::memory::binds(ctx, expr) {
        return false;
    }
    // `minimum` or `maximum` of an integer type leaves an equation, and is
    // bound as an operator is (`lang.md` 2.12).
    if crate::extremes::binds_in_front(ctx, expr) {
        return false;
    }
    match *ast.expr(expr) {
        Expr::Name(_) => true,
        Expr::Call { .. } => !ctx.binds_first(expr) && !calls_an_action(ctx, ast, expr),
        _ => false,
    }
}

/// Whether a name is a local of the program in scope: a read of it runs.
fn runs_here<'r>(ctx: &Ctx<'_, 'r>, ast: &Ast, expr: ExprId) -> bool {
    let Expr::Name(name) = *ast.expr(expr) else {
        return false;
    };
    ctx.lookup_local(name.sym)
        .and_then(|at| ctx.local(at))
        .is_some_and(|local| {
            local.kind.binds()
                && local.in_program
                && local.mark != Some(lus_term::ids::Mark::Erased)
        })
}

/// What a path that names a cell in memory runs before the cell is reached:
/// its indices, and the value its first address is. A read on the way, of
/// an address held in memory, is bound with the path itself.
fn place_parts<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ast: &Ast,
    expr: ExprId,
    actions: Walk,
    found: &mut Vec<ExprId>,
) {
    let base = match *ast.expr(expr) {
        Expr::Deref(base) | Expr::Path { base, .. } => base,
        Expr::Index { base, index } => {
            operators(ctx, ast, index, actions, found);
            base
        }
        _ => return,
    };
    match crate::memory::is_memory(ctx, base) {
        true => place_parts(ctx, ast, base, actions, found),
        false => operators(ctx, ast, base, actions, found),
    }
}

/// The bindings of the point, in order, around what the rest of it makes.
/// `at` is the tree and the expressions the point is made of.
fn bindings<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: (&Ast, &[ExprId]),
    found: &[ExprId],
    (names, root): (Option<(ExprId, Ident)>, Root<'_, 'r>),
    expected: Option<&Value<'r>>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let Some((&first, rest)) = found.split_first() else {
        return body(ctx);
    };
    let from = ctx.locals_len();
    if crate::memory::binds(ctx, first) {
        let whole = match expected {
            Some(value) => *value,
            None => {
                let origin = ctx.origin_of_expr(first);
                ctx.fresh_type_meta(origin)?.1
            }
        };
        return crate::memory::bind(ctx, first, &whole, &mut |ctx| {
            let floor = ctx.request_floor();
            crate::tokens::settle_statement(ctx, floor)?;
            after_one(ctx, from, (at, rest), (names, root), expected, body)
        });
    }
    // A construct bound in front gives its value, and binds what it changed
    // and the tokens it leaves after it (`lang.md` 2.7).
    if is_nested(at.0, first) {
        return crate::block::bound_in_front(ctx, first, &mut |ctx| {
            let floor = ctx.request_floor();
            crate::tokens::settle_statement(ctx, floor)?;
            after_one(ctx, from, (at, rest), (names, root), expected, body)
        });
    }
    if is_read(ctx, at.0, first) {
        return crate::block::read_in_front(ctx, first, &mut |ctx| {
            after_one(ctx, from, (at, rest), (names, root), expected, body)
        });
    }
    let bound = names.filter(|(expr, _)| *expr == first).map(|(_, it)| it);
    let operator = matches!(ctx.expr(first), Expr::Binary { .. });
    let binding = match operator || crate::extremes::binds_in_front(ctx, first) {
        true => {
            let made = match operator {
                true => one_operator(ctx, first, bound, expected, (at.0, at.1, root)),
                false => one_extreme(ctx, first, bound, expected),
            };
            match made {
                Ok(binding) => binding,
                // The machine's reading failed: the operator may stand where
                // a number is expected, which an argument of a former the
                // walk cannot read says, and `minimum` may be of a type the
                // reading did not see. It is read again where it stands,
                // and the error is the one where it is the machine's.
                Err(error) if error.passes_on() => {
                    return Err(error);
                }
                Err(error) => {
                    let at = ctx.expr_loc(first);
                    let otherwise = match ctx.diagnostic(&error, at) {
                        Some(diagnostic) => diagnostic,
                        None => return Err(error),
                    };
                    return Err(ElabError::Bind(Box::new(crate::error::Unbound {
                        call: first,
                        otherwise,
                        failed: None,
                        owned: false,
                        operator: true,
                    })));
                }
            }
        }
        false => one_call(ctx, first)?,
    };
    // The binding in front is a statement of its own, and the tokens its
    // call asks are found where it ends (`lang.md` 2.7 and 4.6).
    let floor = ctx.request_floor();
    crate::tokens::settle_statement(ctx, floor)?;
    // What holds of a token the call gave is stated right after its
    // binding (`lang.md` 4.6).
    let whole = match (&binding.how, expected) {
        (How::Tuple { .. }, _) => None,
        (How::One, _) if !reads_a_copied_field(ctx, at, first)? => None,
        (How::One, Some(value)) => Some(*value),
        (How::One, None) => {
            let origin = ctx.origin_of_expr(first);
            Some(ctx.fresh_type_meta(origin)?.1)
        }
    };
    let inner = match whole {
        Some(whole) => crate::facts::stated(ctx, binding.origin, &whole, &mut |ctx| {
            after_one(ctx, from, (at, rest), (names, root), expected, body)
        })?,
        // An operator gives a number and its equation, and no token. The one
        // that is the whole value of a binding binds the name of the source.
        None if bound.is_some() => cells_of_binding(ctx, from, first, &mut |ctx| {
            after_one(ctx, from, (at, rest), (names, root), expected, &mut *body)
        })?,
        None => after_one(ctx, from, (at, rest), (names, root), expected, body)?,
    };
    wrap(ctx, &binding, inner)
}

/// The cell of the local an operator binds as the whole value of `name =
/// a + b;`, when the rest of its block takes its `.pointer`: it is a local with
/// an address, a cell from its binding to the end of its scope, as the local
/// of any other binding is (`lang.md` 2.10 and 2.12). `from` is where the
/// locals of the binding start.
fn cells_of_binding<'r>(
    ctx: &mut Ctx<'_, 'r>,
    from: usize,
    value: ExprId,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let Some(block) = crate::block::innermost_block(ctx) else {
        return body(ctx);
    };
    let Expr::Block { stmts, tail } = ctx.expr(block) else {
        return body(ctx);
    };
    let list = ctx.stmt_list(stmts);
    let binds =
        |stmt: &StmtId| matches!(ctx.stmt(*stmt), Stmt::Let { value: bound, .. } if bound == value);
    let Some((at, &stmt)) = list.iter().enumerate().find(|(_, stmt)| binds(stmt)) else {
        return body(ctx);
    };
    let mut nodes: Vec<NodeId> = list
        .iter()
        .skip(at.saturating_add(1))
        .map(|stmt| NodeId::Stmt(*stmt))
        .collect();
    nodes.extend(tail.map(NodeId::Expr));
    let origin = ctx.origin_of_stmt(stmt);
    crate::memory::with_cells(ctx, from, &nodes, block, origin, body)
}

/// The bindings after one in front of the statement, which brought the
/// locals from `from` on. That one is a statement of its own (`lang.md`
/// 2.7), so where it gave a token, a move that a later binding asks is
/// written right after it, where that token is in scope, and not in front
/// of the whole statement (`lang.md` 4.6). In front of the whole, the mend a
/// later call asks would undo the cut an earlier call asked, and the two
/// would be written in turn until the limit of moves. A binding that gave
/// no token, an address or a number, changes nothing a move reads, so a
/// move is written in front of it.
fn after_one<'r>(
    ctx: &mut Ctx<'_, 'r>,
    from: usize,
    (at, rest): ((&Ast, &[ExprId]), &[ExprId]),
    (names, root): (Option<(ExprId, Ident)>, Root<'_, 'r>),
    expected: Option<&Value<'r>>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    match expected {
        // What follows the last binding is retried already, by the point.
        Some(expected) if !rest.is_empty() && crate::tokens::holds_any_from(ctx, from) => {
            crate::moves::retried(ctx, expected, &mut |ctx| {
                bindings(ctx, at, rest, (names, root), Some(expected), body)
            })
        }
        _ => bindings(ctx, at, rest, (names, root), expected, body),
    }
}

/// Whether the statement reads a field of what this call gave that holds no
/// token, as `source(at).to` does: the tokens of the result then stay in
/// scope with no name, and no path of the statement reaches them. Where the
/// statement binds the result itself or reads a token of it, a call that
/// states a fact would take that token from under the path (`lang.md` 4.6).
fn reads_a_copied_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (ast, roots): (&Ast, &[ExprId]),
    call: ExprId,
) -> Elab<'r, bool> {
    let Some(field) = roots
        .iter()
        .find_map(|root| field_read(ast, *root, call, 0))
    else {
        return Ok(false);
    };
    let Some(InFront::Part(level, result)) = ctx.in_front(call) else {
        return Ok(false);
    };
    let found =
        ctx.attempt(|ctx| crate::path::field_by_name(ctx, &result, &Value::var(level), field));
    let Ok(found) = found else {
        return Ok(false);
    };
    Ok(matches!(
        crate::roles::class_here(ctx, &found.ty)?,
        Class4::Zero | Class4::Many
    ))
}

/// The field that a path reads of a call under these roots, when the call
/// is the base of a path.
fn field_read(ast: &Ast, expr: ExprId, call: ExprId, rec: u32) -> Option<Ident> {
    if rec >= crate::path::MAX_PATH {
        return None;
    }
    let next = rec.saturating_add(1);
    match *ast.expr(expr) {
        Expr::Path { base, field } if base == call => Some(field),
        Expr::Path { base, .. } => field_read(ast, base, call, next),
        Expr::Binary { lhs, rhs, .. } => {
            field_read(ast, lhs, call, next).or_else(|| field_read(ast, rhs, call, next))
        }
        Expr::Call { head, args } => field_read(ast, head, call, next).or_else(|| {
            ast.args(args)
                .iter()
                .find_map(|arg| field_read(ast, arg.value, call, next))
        }),
        Expr::Tuple(elems) => ast
            .args(elems)
            .iter()
            .find_map(|elem| field_read(ast, elem.value, call, next)),
        _ => None,
    }
}

/// One binding of the source `lang.md` 2.12 writes out, as far as it is built
/// before the rest of the point: the call, its type, and what takes it apart.
struct Binding {
    /// Where the operator is written. Every term of the binding points here.
    origin: Origin,
    /// The name of the binding, which no program can write.
    name: Name,
    /// The call of the extern.
    value: TermId,
    /// The type of the call, written out where the binding stands.
    ty: TermId,
    /// How the value is bound.
    how: How,
}

/// The two shapes of a binding of `lang.md` 2.12.
enum How {
    /// `t = less(a, b);`: one value, bound by the `Let` every binding has.
    One,
    /// `(t, e) = fixed_integer_sum(a, b);`: a tuple of the value and its equation,
    /// taken apart by a `match` with one branch.
    Tuple {
        /// The scrutinee, which is the variable the `Let` bound.
        scrutinee: TermId,
        /// The name of the motive's binder.
        motive_name: Name,
        /// The type of everything after the binding, under that binder.
        motive: TermId,
        /// One name for each field, in order.
        names: Vec<Name>,
        /// The hypothesis of the branch, after the fields.
        hypotheses: Vec<Binder>,
    },
}

/// Wraps the rest of the point in one binding.
fn wrap<'r>(ctx: &mut Ctx<'_, 'r>, binding: &Binding, rest: TermId) -> Elab<'r, TermId> {
    let body = match &binding.how {
        How::One => rest,
        How::Tuple {
            scrutinee,
            motive_name,
            motive,
            names,
            hypotheses,
        } => {
            let names = ctx.cx_mut().store_mut().add_names(names);
            let hypotheses = ctx.cx_mut().store_mut().add_telescope(hypotheses);
            let branch = BranchData {
                trace: lus_term::term::Range::empty(),
                ctor: None,
                names,
                hypotheses,
                body: rest,
            };
            let branches = ctx.cx_mut().store_mut().add_branches(&[branch]);
            let id = ctx.cx_mut().store_mut().add_match(MatchData {
                omitted: lus_term::term::Range::empty(),
                scrutinee: *scrutinee,
                type_con: None,
                motive_name: *motive_name,
                motive: *motive,
                branches,
                default: None,
                place: None,
                of: None,
                respects: None,
                invert: None,
            });
            ctx.add(Term::Match(id), binding.origin)
        }
    };
    // The scrutinee of a `match` is always a path, so the call is bound first
    // whatever takes it apart.
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: binding.name,
        ty: binding.ty,
        written: Written::None,
        value: binding.value,
        body,
    });
    Ok(ctx.add(Term::Let(id), binding.origin))
}

/// One call of an action: the call is elaborated where the statement
/// starts, and what it gives is brought into scope for the rest of the
/// point as a new value, with no definition, under the text of the call,
/// which no program can write as a name (`lang.md` 2.7).
fn one_call<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, Binding> {
    let origin = ctx.origin_of_expr(expr);
    ctx.stand_in_code(expr);
    let (value, result) = crate::expr::infer(ctx, expr)?;
    // The type of the binding is written with the names in force, so an
    // index built over many statements is one name here (`lang.md` 4.2).
    let ty = ctx.quote_named(&result)?;
    let name = crate::tokens::name_of_call(ctx, expr, value);
    let level = ctx.push_bound(None, name, result, None);
    ctx.set_in_front(expr, Some(InFront::Part(level, result)));
    Ok(Binding {
        origin,
        name,
        value,
        ty,
        how: How::One,
    })
}

/// One operator: the extern it stands for is called on its operands, and
/// the value it gives is brought into scope for the rest of the point under
/// a name no program can write.
fn one_operator<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    bound: Option<Ident>,
    expected: Option<&Value<'r>>,
    (ast, roots, root): (&Ast, &[ExprId], Root<'_, 'r>),
) -> Elab<'r, Binding> {
    let Expr::Binary { op, lhs, rhs } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    // Two operands with no type of their own take it from what is expected
    // of the operator: the type of the value of the point, through every
    // arithmetic operator between it and the point (`lang.md` 2.12).
    let untyped = no_type_of_its_own(ctx, lhs) && no_type_of_its_own(ctx, rhs);
    let asked = match untyped && reached(ast, roots, expr) {
        false => None,
        true => match root {
            Root::Expected => expected.cloned(),
            Root::Given(value) => Some(*value),
            Root::Declared(declared) => {
                let (ty, _) = crate::function::binding_type(ctx, declared)?;
                Some(ctx.eval(ty)?)
            }
            Root::None => None,
        },
    };
    // An operand of `Natural` or of `Integer` makes the operator the function of
    // that number, which gives one value and no equation (`lang.md` 2.12).
    let read = match crate::numbers::bound_operator(ctx, expr)? {
        // One that no binding names is a term with nothing to bind, and is
        // read again where it stands: `match a + b` matches the call, as
        // `match natural_sum(a, b)` does.
        crate::numbers::Bound::Number(..) if bound.is_none() => {
            return Err(crate::operator::read_again(ctx, expr));
        }
        crate::numbers::Bound::Number(term, result) => {
            let ty = ctx.quote(&result)?;
            let how = one_value(ctx, expr, &result, term, bound)?;
            return Ok(Binding {
                origin,
                name: ctx.no_name(),
                value: term,
                ty,
                how,
            });
        }
        crate::numbers::Bound::Machine(read) => read,
    };
    let applied = operation_call(ctx, expr, (lhs, rhs), asked.as_ref(), read)?;
    let ty = ctx.quote(&applied.result)?;
    let how = match op.compares() {
        true => one_value(ctx, expr, &applied.result, applied.term, None)?,
        false => {
            let (result, call) = (&applied.result, applied.term);
            tuple_of_value_and_equation(ctx, (expr, call), bound, result, origin, expected)?
        }
    };
    Ok(Binding {
        origin,
        name: ctx.no_name(),
        value: applied.term,
        ty,
        how,
    })
}

/// `minimum(a, b)` or `maximum(a, b)` of an integer type: the extern of the
/// machine is called on the operands, and its value and its equation are
/// bound as those of an operator of arithmetic are (`lang.md` 2.12). Where
/// the operands are of no integer type, the call is read again where it
/// stands, as the prelude's function.
fn one_extreme<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    bound: Option<Ident>,
    expected: Option<&Value<'r>>,
) -> Elab<'r, Binding> {
    let origin = ctx.origin_of_expr(expr);
    let Some(applied) = crate::extremes::machine_call(ctx, expr)? else {
        return Err(operator::read_again(ctx, expr));
    };
    let ty = ctx.quote(&applied.result)?;
    let (result, call) = (&applied.result, applied.term);
    let how = tuple_of_value_and_equation(ctx, (expr, call), bound, result, origin, expected)?;
    Ok(Binding {
        origin,
        name: ctx.no_name(),
        value: applied.term,
        ty,
        how,
    })
}

/// The operands of the whole value of a binding that a tuple pattern takes
/// apart, where that value is an operator of arithmetic or a call of
/// `minimum` or `maximum` that leaves the order to the table: the pattern
/// names the value and the equation of its extern, so the value is the call
/// itself and only its operands are bound in front (`lang.md` 2.12).
///
/// # Called by
///
/// `crate::block::roots_of`, `crate::block::one_statement`.
pub(crate) fn taken_whole<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<[ExprId; 2]> {
    match ctx.expr(expr) {
        Expr::Binary { op, lhs, rhs } if !op.compares() => Some([lhs, rhs]),
        Expr::Call { .. } => crate::extremes::operands(ctx, expr),
        _ => None,
    }
}

/// The value of a binding that [`taken_whole`] found: the call of the
/// extern, whose type is the tuple of the value and its equation, as the
/// call of `shift_right` is (`lang.md` 2.12). An operator of `Natural` or of
/// `Integer` is the function of that number, which gives one value, and a
/// call of `minimum` at a type that is no integer type is the prelude's
/// function: the pattern says what it does not fit.
///
/// # Called by
///
/// `crate::block::one_statement`.
pub(crate) fn whole_call<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, (TermId, Value<'r>)> {
    if let Expr::Binary { lhs, rhs, .. } = ctx.expr(expr) {
        let read = match crate::numbers::bound_operator(ctx, expr)? {
            crate::numbers::Bound::Number(term, result) => return Ok((term, result)),
            crate::numbers::Bound::Machine(read) => read,
        };
        let applied = operation_call(ctx, expr, (lhs, rhs), None, read)?;
        return Ok((applied.term, applied.result));
    }
    let checkpoint = ctx.checkpoint();
    if let Some(applied) = crate::extremes::machine_call(ctx, expr)? {
        return Ok((applied.term, applied.result));
    }
    ctx.rewind(checkpoint);
    crate::expr::infer(ctx, expr)
}

/// True when the operator is the value of one of the roots, or an operand of
/// an arithmetic operator that is, through blocks that only group.
fn reached(ast: &Ast, roots: &[ExprId], operator: ExprId) -> bool {
    let mut todo: Vec<ExprId> = roots.to_vec();
    while let Some(expr) = todo.pop() {
        if expr == operator {
            return true;
        }
        match *ast.expr(expr) {
            Expr::Block {
                stmts,
                tail: Some(tail),
            } if stmts.is_empty() => todo.push(tail),
            Expr::Binary { op, lhs, rhs } if !op.compares() => {
                todo.extend([lhs, rhs]);
            }
            _ => {}
        }
    }
    false
}

/// `t = less(a, b);`: the value is a transparent binding, as `x = e;` in a
/// block is. An operator that is the whole value of a binding of the source
/// binds its name.
fn one_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    result: &Value<'r>,
    value: TermId,
    bound: Option<Ident>,
) -> Elab<'r, How> {
    let made = ctx.eval(value)?;
    let (sym, name) = match bound {
        Some(ident) => (Some(ident.sym), ctx.name(ident.sym)),
        None => (None, ctx.no_name()),
    };
    let level = ctx.push_defined(sym, name, *result, made);
    let erased = ctx.position() == Position::Erased;
    ctx.set_in_front(expr, Some(InFront::Operator(level, erased)));
    Ok(How::One)
}

/// `(t, e) = fixed_integer_sum(a, b);`: the tuple is taken apart, so that the value
/// and the equation are both binders of the term.
///
/// A binding is its value (`lang.md` 2.7). Where the call computes to a
/// tuple, as an operator on two literals does (2.15), each field is that
/// field of the tuple: the branch defines it so, and `4000 + 96` is `4096`
/// wherever its name stands.
fn tuple_of_value_and_equation<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (expr, call): (ExprId, TermId),
    written_as: Option<Ident>,
    result: &Value<'r>,
    origin: Origin,
    expected: Option<&Value<'r>>,
) -> Elab<'r, How> {
    let made = ctx.eval(call)?;
    let given = match ctx.force(&made)? {
        Value::Tuple(_, elements) => Some(elements),
        _ => None,
    };
    // The type of the whole binding is the type of what comes after it. A
    // point with no type to go by leaves an unknown, which its caller settles.
    let whole = match expected {
        Some(value) => *value,
        None => ctx.fresh_type_meta(origin)?.1,
    };
    let name = ctx.no_name();
    let bound = ctx.push_bound(None, name, *result, None);
    let Some(ix) = bound.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let scrutinee = ctx.add(Term::Var(ix), origin);
    // The motive stands under one binder, the scrutinee, and says nothing
    // about it: what follows the binding is no function of the tuple.
    let motive_name = ctx.no_name();
    let before = ctx.locals_len();
    ctx.push_bound(None, motive_name, *result, None);
    let motive = ctx.quote(&whole);
    ctx.truncate_locals(before);
    let motive = motive?;
    let Value::TupleTy(fields, _) = ctx.force(result)? else {
        // An operator that is no comparison gives the value and its
        // equation (`lang.md` 2.12).
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let list = binders_of(ctx, &fields)?;
    let mut env = fields.env;
    let mut names: Vec<Name> = Vec::with_capacity(list.len());
    let mut fields: Vec<Value> = Vec::with_capacity(list.len());
    let mut value: Option<Lvl> = None;
    for binder in &list {
        let ty = ctx.eval_in(&env, binder.ty)?;
        // The value of the whole binding is the name the source wrote; every
        // other field binds no name, because a program cannot write the value
        // or the equation of an operator inside an expression
        // (`lang.md` 2.12). The declared name rides along for printing.
        let written = match written_as {
            Some(ident) if value.is_none() => Some(ident.sym),
            _ => None,
        };
        let name = match written {
            Some(sym) => ctx.name(sym),
            None => binder.name,
        };
        let level = ctx.push_bound(written, name, ty, Some(binder.mark_shim()));
        // The equation is a fact every later hole reads, and a program has
        // no name for it, so an error names it by the operator
        // (`lang.md` 2.12 and 3.1).
        if written.is_none() {
            let at = ctx.expr_loc(expr);
            ctx.set_anonymous(Anonymous::Operator {
                field: binder.name,
                at,
            });
        }
        if let Some(element) = given.as_ref().and_then(|given| given.get(fields.len())) {
            ctx.cx_mut().push_def(level, *element);
        }
        env = env.push(ctx.cx().region(), Value::var(level));
        fields.push(Value::var(level));
        names.push(name);
        if value.is_none() {
            value = Some(level);
        }
    }
    let Some(level) = value else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let erased = ctx.position() == Position::Erased;
    ctx.set_in_front(expr, Some(InFront::Operator(level, erased)));
    // The branch that takes the tuple apart has the hypothesis
    // `Equal(v, (value, equation))` after its fields, as every branch has
    // (`lang.md` 2.6). What it says is in scope by the fields already, so it
    // is no fact a hole lists.
    let hypotheses = match ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
    {
        Some(eq) => {
            let tuple = Value::Tuple(
                Lazy::ready(ctx.cx().region(), *result),
                ctx.cx().region().run(fields),
            );
            let args = vec![*result, Value::var(bound), tuple];
            let ty = lus_core::make::type_con_value(ctx.cx(), eq, ctx.cx().region().run(args));
            let term = ctx.quote(&ty)?;
            let name = ctx.no_name();
            ctx.push_bound(None, name, ty, Some(Mark::Erased));
            // In the branch the scrutinee is its constructor, a name refined
            // in the whole context (`lang.md` 2.6), as the kernel reads the
            // `match`: a fact read off a field of the binding is the fact of
            // that field. The hypothesis above speaks of the binding before
            // the branch refines it.
            if ctx.cx().def(bound).is_none() {
                ctx.cx_mut().push_def(bound, tuple);
            }
            vec![Binder::new(name, term, Written::Ghost, false)]
        }
        None => Vec::new(),
    };
    Ok(How::Tuple {
        scrutinee,
        motive_name,
        motive,
        names,
        hypotheses,
    })
}

/// The binders of a function type or of a tuple type.
fn binders_of<'r>(ctx: &Ctx<'_, 'r>, closure: &Closure<'r>) -> Elab<'r, Vec<Binder>> {
    let list = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?;
    Ok(list.to_vec())
}

/// The operation an operator of the machine stands for (`lang.md` 2.12),
/// and whether its operands are given to the extern the other way round:
/// `a > b` is `less` of `b` and `a`, and `a >= b` is `less_or_equal` of them. The
/// operands are bound in the order they are written before the operator
/// is, so what runs first is still the left one.
fn operation_of(op: BinOp) -> (Operation, bool) {
    match op {
        BinOp::Add => (Operation::Add, false),
        BinOp::Sub => (Operation::Sub, false),
        BinOp::Mul => (Operation::Mul, false),
        BinOp::Div => (Operation::Div, false),
        BinOp::Rem => (Operation::Rem, false),
        BinOp::Lt => (Operation::Lt, false),
        BinOp::Le => (Operation::Le, false),
        BinOp::Gt => (Operation::Lt, true),
        BinOp::Ge => (Operation::Le, true),
        BinOp::EqEq => (Operation::Eq, false),
        BinOp::Ne => (Operation::Ne, false),
    }
}

/// The call an operator is sugar for: the extern of its operation, with the
/// sign and the width found from the type of an operand, and with what the
/// operation owes left out, which is a hole (`lang.md` 2.12 and 3.1).
///
/// An operand with no type of its own takes the type of the other, so the
/// operand that has one is read first, whichever side it stands on. `asked`
/// is the type the place asks for, which gives the keys where neither has
/// one; with none asked, the left one is read first.
///
/// `==` and `!=` on two addresses are `decide_address_equal` and `decide_address_not_equal` of
/// `memory.lus`, which take the type they point to and no key.
///
/// `read` is an operand read already, with its term and its type.
pub(crate) fn operation_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    operands: (ExprId, ExprId),
    asked: Option<&Value<'r>>,
    reads: [Option<(TermId, Value<'r>)>; 2],
) -> Elab<'r, Applied<'r>> {
    let Expr::Binary { op, .. } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let [left_read, right_read] = reads;
    let read = match (left_read, right_read) {
        (Some(one), _) => Some((operands.0, one)),
        (None, Some(other)) => Some((operands.1, other)),
        (None, None) => None,
    };
    // The other operand, where it was read too.
    let other_read = match (left_read, right_read) {
        (Some(_), Some(other)) => Some(other),
        _ => None,
    };
    let (operation, swapped) = operation_of(op);
    let origin = ctx.origin_of_expr(expr);
    let at = ctx.expr_loc(expr);
    let (lhs, rhs) = operands;
    // The binder of the extern each operand is given to.
    let (left, right) = match swapped {
        true => ("b", "a"),
        false => ("a", "b"),
    };
    let typed = match (no_type_of_its_own(ctx, lhs), no_type_of_its_own(ctx, rhs)) {
        _ if read.is_some_and(|(operand, _)| operand == rhs) => Some((right, rhs, left, lhs)),
        _ if read.is_some() => Some((left, lhs, right, rhs)),
        (false, _) => Some((left, lhs, right, rhs)),
        (true, false) => Some((right, rhs, left, lhs)),
        (true, true) if asked.is_some() || is_literal(ctx, lhs) => None,
        (true, true) => Some((left, lhs, right, rhs)),
    };
    let mut entries: Vec<(&str, Entry)> = Vec::with_capacity(4);
    let mut address = false;
    let mut float = None;
    match typed {
        Some((name, operand, other_name, other)) => {
            let (term, ty) = match read {
                Some((_, read)) => read,
                None => crate::expr::infer(ctx, operand)?,
            };
            let compares_addresses = matches!(operation, Operation::Eq | Operation::Ne);
            address = compares_addresses && is_address(ctx, &ty)?;
            float = float_entries(ctx, &ty, &mut entries)?;
            if !address && float.is_none() {
                key_entries(ctx, &ty, &mut entries)?;
                // A type that is known and is no integer type has no
                // operator: the table is fixed.
                if entries.is_empty() && !matches!(ctx.force(&ty)?, Value::Flex(..)) {
                    return Err(no_integer(ctx, operand, operation, &ty));
                }
            }
            entries.push((name, Entry::Term(term, ty)));
            match other_read {
                Some((term, ty)) => entries.push((other_name, Entry::Term(term, ty))),
                None => entries.push((other_name, Entry::Expr(other))),
            }
        }
        None => {
            if let Some(asked) = asked {
                float = float_entries(ctx, asked, &mut entries)?;
                if float.is_none() {
                    key_entries(ctx, asked, &mut entries)?;
                }
            }
            entries.push((left, Entry::Expr(lhs)));
            entries.push((right, Entry::Expr(rhs)));
        }
    }
    let builtins = *ctx.cx().signature().builtins();
    // The operators of floats are those of their arithmetic and two of their
    // comparisons (`lang.md` 2.12); the others take integers alone.
    if float.is_some() {
        let Some(known) = float_known(operation) else {
            let operand = typed.map_or(lhs, |(_, operand, _, _)| operand);
            let ty = crate::expr::infer(ctx, operand)?.1;
            return Err(no_integer(ctx, operand, operation, &ty));
        };
        let Some(global) = builtins.global(known) else {
            let written = operation.written();
            let (name, module) = (known.name(), known.module());
            let note = format!("`{written}` of floats is `{name}` of the module `{module}`");
            return Err(operator::unknown_builtin(at, name, module, &note));
        };
        return crate::call::apply_named(ctx, global, &entries, origin, known.name());
    }
    let (found, name, module) = match (address, operation) {
        (true, Operation::Ne) => (
            builtins.global(Known::MemoryDecideAddressNotEqual),
            "decide_address_not_equal",
            "memory",
        ),
        (true, _) => (
            builtins.global(Known::MemoryDecideAddressEqual),
            "decide_address_equal",
            "memory",
        ),
        (false, _) => (
            builtins.global(operation.known()),
            operation.known().name(),
            operation.known().module(),
        ),
    };
    let Some(global) = found else {
        let written = operation.written();
        let note = format!("`{written}` is `{name}` of the module `{module}`");
        return Err(operator::unknown_builtin(at, name, module, &note));
    };
    crate::call::apply_named(ctx, global, &entries, origin, name)
}

/// The extern of `floats.lus` an operator on floats stands for.
fn float_known(operation: Operation) -> Option<Known> {
    match operation {
        Operation::Add => Some(Known::FloatsFloatSum),
        Operation::Sub => Some(Known::FloatsFloatDifference),
        Operation::Mul => Some(Known::FloatsFloatProduct),
        Operation::Div => Some(Known::FloatsFloatQuotient),
        Operation::Lt => Some(Known::FloatsDecideBefore),
        Operation::Le => Some(Known::FloatsDecideBeforeOrSame),
        Operation::Eq => Some(Known::FloatsDecideSame),
        Operation::Ne => Some(Known::FloatsDecideNotSame),
        _ => None,
    }
}

/// The precision of a float type, as the value form it computes to, as the
/// entry a call of an operation on floats gives its key by. `Some` of the
/// precision where the type is a float type, `None` where it is none.
fn float_entries<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    entries: &mut Vec<(&str, Entry<'r>)>,
) -> Elab<'r, Option<Value<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(precision_type) = builtins.type_con(Known::FloatsPrecision) else {
        return Ok(None);
    };
    let forced = ctx.force(ty)?;
    if lus_core::float::float_at(ctx.cx(), &forced, 0)? == lus_core::float::Float::Other {
        return Ok(None);
    }
    let Value::Rigid(_, spine) = forced else {
        return Ok(None);
    };
    let Some(lus_core::value::Elim::App(args)) = spine.first() else {
        return Ok(None);
    };
    let Some(precision) = args.first() else {
        return Ok(None);
    };
    let precision = ctx.force(precision)?;
    let term = ctx.quote(&precision)?;
    let none = lus_core::region::Thin::empty();
    entries.push((
        "precision",
        Entry::Term(
            term,
            lus_core::make::type_con_value(ctx.cx(), precision_type, none),
        ),
    ));
    Ok(Some(precision))
}

/// The sign and the width of an integer type, each as the value form it
/// computes to, as the two entries a call of an operation gives its keys by. A type that is no `FixedInteger(sign, width)`
/// gives none, and the call says what it expected of the operand.
pub(crate) fn key_entries<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    entries: &mut Vec<(&str, Entry<'r>)>,
) -> Elab<'r, ()> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(sign_type), Some(width_type)) = (
        builtins.type_con(Known::FixedIntegersSign),
        builtins.type_con(Known::FixedIntegersWidth),
    ) else {
        return Ok(());
    };
    let Some((sign, width)) = keys_at(ctx.cx(), ty, 0)? else {
        return Ok(());
    };
    let none = lus_core::region::Thin::empty;
    // A key is given its value form: a type may name it by a call that
    // computes to one, as `FixedInteger(.Unsigned, width_of(.Double))` of
    // `floats.lus` does (`lang.md` 2.15).
    let (sign, width) = (ctx.force(&sign)?, ctx.force(&width)?);
    let sign = ctx.quote(&sign)?;
    let width = ctx.quote(&width)?;
    entries.push((
        "sign",
        Entry::Term(
            sign,
            lus_core::make::type_con_value(ctx.cx(), sign_type, none()),
        ),
    ));
    entries.push((
        "width",
        Entry::Term(
            width,
            lus_core::make::type_con_value(ctx.cx(), width_type, none()),
        ),
    ));
    Ok(())
}

/// LUS2001 for an operator bound as the function of a number where a word is
/// expected: there it is the machine's, and its operand of `Natural` or `Integer` is
/// no integer type (`lang.md` 2.12).
///
/// # Cost
///
/// One [`crate::expr::infer`] of each operand up to the first of a number.
///
/// # Called by
///
/// `crate::operator::binary`, `crate::numbers::unbound`.
pub(crate) fn number_where_a_word_is_expected<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
) -> ElabError<'r> {
    let Expr::Binary { op, lhs, rhs } = ctx.expr(expr) else {
        return ElabError::Core(CoreError::BadId);
    };
    let (operation, _) = operation_of(op);
    for operand in [lhs, rhs] {
        let ty = match crate::expr::infer(ctx, operand) {
            Ok((_, ty)) => ty,
            Err(error) => return error,
        };
        match crate::numbers::number_of(ctx, &ty) {
            Ok(Some(_)) => return no_integer(ctx, operand, operation, &ty),
            Ok(None) => {}
            Err(error) => return error,
        }
    }
    ElabError::Core(CoreError::Malformed)
}

/// LUS2001: an operand of a type that is no integer type, and for `==` no
/// address either (`lang.md` 2.12).
fn no_integer<'r>(
    ctx: &mut Ctx<'_, 'r>,
    operand: ExprId,
    operation: Operation,
    ty: &Value<'r>,
) -> ElabError<'r> {
    let names = ctx.names();
    let found = ctx.show(ty, &names);
    let expected = match operation {
        Operation::Eq | Operation::Ne => "an integer type, a float type or an address",
        _ => "an integer type or a float type",
    };
    let written = operation.written();
    ElabError::of(
        Diagnostic::new(
            codes::TYPE_MISMATCH,
            ctx.expr_loc(operand),
            format!("expected {expected}, found `{found}`"),
        )
        .with_data("expected", Data::str(expected))
        .with_data("found", Data::str(&found))
        .with_note(
            ctx.expr_loc(operand),
            format!("`{written}` takes two operands of one integer type"),
        ),
    )
}

/// Whether a type is `Pointer(T)`, the type of an address.
fn is_address<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let ref_type = ctx.cx().signature().builtins().global(Known::MemoryPointer);
    Ok(match ctx.force(ty)? {
        Value::Rigid(lus_core::value::Head::Global(id, ..), _) => Some(id) == ref_type,
        _ => false,
    })
}

/// Whether an operand is a decimal literal, which has no type of its own
/// (`lang.md` 2.11).
fn is_literal<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    matches!(ctx.expr(expr), Expr::Number(_) | Expr::Negative(_))
}

/// Whether an operand has no type of its own (`lang.md` 2.12): a literal,
/// or a block or a `match` whose value is one in some branch, where nothing
/// gives the value a type.
pub(crate) fn no_type_of_its_own<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    match ctx.expr(expr) {
        Expr::Number(_) | Expr::Negative(_) => true,
        Expr::Block {
            tail: Some(tail), ..
        } => no_type_of_its_own(ctx, tail),
        Expr::Match { branches, .. } => ctx.ast().is_some_and(|ast| {
            ast.branches(branches)
                .iter()
                .any(|branch| no_type_of_its_own(ctx, branch.body))
        }),
        _ => false,
    }
}

/// `m / n` of two literals, read where it stands (`lang.md` 2.11 and 2.12):
/// the first field of the call of `fixed_integer_quotient`, at the sign and the width of
/// the type the place asks for. Both operands are literals, so its equation
/// is no hypothesis that a hole would miss.
pub fn literal_quotient<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    in_place(ctx, expr, expected, [None, None])
}

/// An operator of the machine in an erased position where no statement
/// stands to bind it in front of (`lang.md` 2.12): the call of its extern,
/// erased where it is. A comparison is its `Decision`, and any other operator
/// the first field of its call, whose equation nothing after it reads.
/// In a position that runs it is LUS2016: a binding there would run.
///
/// # Called by
///
/// `crate::numbers::unbound`.
pub fn erased_operator<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: Option<&Value<'r>>,
    read: [Option<(TermId, Value<'r>)>; 2],
) -> Elab<'r, (TermId, Value<'r>)> {
    if ctx.position() != Position::Erased {
        return Err(match ctx.left_error(expr) {
            Some(error) => ElabError::of(error),
            None => operator::no_statement(ctx.expr_loc(expr)),
        });
    }
    let Expr::Binary { op, lhs, rhs } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    if op.compares() {
        let applied = operation_call(ctx, expr, (lhs, rhs), None, read)?;
        return Ok((applied.term, applied.result));
    }
    in_place(ctx, expr, expected, read)
}

/// The first field of the call of the extern of an operator of arithmetic,
/// where it stands.
fn in_place<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: Option<&Value<'r>>,
    read: [Option<(TermId, Value<'r>)>; 2],
) -> Elab<'r, (TermId, Value<'r>)> {
    let Expr::Binary { lhs, rhs, .. } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    // An operand with no type of its own takes the type the place asks for,
    // where nothing else gives one (`lang.md` 2.12).
    let asked = match expected {
        Some(expected) if matches!(ctx.force(expected)?, Value::Flex(..)) => None,
        other => other,
    };
    let applied = operation_call(ctx, expr, (lhs, rhs), asked, read)?;
    first_field(ctx, &applied, origin)
}

/// The first field of the call of an extern that gives a value and its
/// equation, where the call stands: its equation is no hypothesis of the
/// holes after it (`lang.md` 2.12).
///
/// # Called by
///
/// [`in_place`], `crate::extremes::call`.
pub(crate) fn first_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    applied: &Applied<'r>,
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let Value::TupleTy(fields, _) = ctx.force(&applied.result)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let first = binders_of(ctx, &fields)?
        .first()
        .copied()
        .ok_or(ElabError::Core(CoreError::Malformed))?;
    let value_ty = ctx.eval_in(&fields.env, first.ty)?;
    // The base of a projection is a path, so the call is bound first.
    let ty = ctx.quote(&applied.result)?;
    let bound = ctx.add(Term::Var(lus_term::ids::Ix(0)), origin);
    let body = ctx.add(Term::Proj(bound, 0, first.name), origin);
    let hidden = ctx.no_name();
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: hidden,
        ty,
        written: Written::None,
        value: applied.term,
        body,
    });
    Ok((ctx.add(Term::Let(id), origin), value_ty))
}
