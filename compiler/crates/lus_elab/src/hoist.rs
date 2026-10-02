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
//! `<` and `==` give one value, so theirs is a `Let`.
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
use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, Lvl, Mark, Name, Origin, TermId};
use lus_core::integer::{Operation, keys_at};
use lus_core::term::{Binder, BranchData, LetData, MatchData, Term, Written};
use lus_core::value::{Closure, Lazy, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{Ast, BinOp, Expr, ExprId, Ident};

use crate::call::{Applied, Entry};
use crate::ctx::{Ctx, ErasedAs, LocalKind, Position, SelfFunction};
use crate::error::{Elab, ElabError};
use crate::expr::{check, global_type};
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
/// is `(mid, e3) = add_u64(lower, t2, _);`, so the value of that operator is
/// the binding of the source and there is no second one. Every other operator
/// keeps the name its extern gives the field.
pub fn point(
    ctx: &mut Ctx,
    roots: &[ExprId],
    names: Option<(ExprId, Ident)>,
    expected: Option<&Value>,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    point_of(ctx, roots, names, None, expected, body)
}

/// The same for a statement. `own` is the value the statement binds itself,
/// the whole value of `x = e;` or of `e;`: a call of an action there is the
/// binding of the source, so it stays where it is (`lang.md` 2.7).
pub fn point_of(
    ctx: &mut Ctx,
    roots: &[ExprId],
    names: Option<(ExprId, Ident)>,
    own: Option<ExprId>,
    expected: Option<&Value>,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    // A type and an erased argument hold no statement, so there is nothing to
    // hoist in front of and an operator there is an error where it is written
    // (`lang.md` 2.12). A call of an action there is LUS4021, which the
    // passes over the core report.
    if ctx.position() == Position::Erased {
        return body(ctx);
    }
    let Some(ast) = ctx.ast() else {
        return body(ctx);
    };
    // Every call under the point: one that turns out to be no term where it
    // stands is bound in front of the point too (`lang.md` 2.7).
    let mut calls: Vec<ExprId> = Vec::new();
    for root in roots {
        operators(ctx, ast, *root, Walk::Calls, &mut calls);
    }
    calls.retain(|expr| is_a_call(ast, *expr));
    if calls.is_empty() {
        return once(ctx, ast, roots, names, own, expected, body);
    }
    ctx.enter_point(calls);
    let made = with_calls_bound(ctx, ast, roots, names, own, expected, body);
    ctx.leave_point();
    made
}

/// Elaborates a point, and elaborates it again each time a call under it
/// turns out to be no term where it stands: a call through a function value
/// that is not known, or one that is given a code address that is not closed
/// (rule 6 of `lang.md` 1.3). What the first reading made is undone, and the
/// call is bound in front of the point with the others, in the order they
/// are written (`lang.md` 2.7).
fn with_calls_bound(
    ctx: &mut Ctx,
    ast: &Ast,
    roots: &[ExprId],
    names: Option<(ExprId, Ident)>,
    own: Option<ExprId>,
    expected: Option<&Value>,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    loop {
        let checkpoint = ctx.checkpoint();
        let changes = ctx.changes_mark();
        // A request that waits from the statement before is answered inside
        // the point: its node is written again each time the point is.
        let waiting: Vec<(TermId, Option<Term>, Origin)> = ctx
            .waiting_requests()
            .iter()
            .map(|request| {
                (
                    request.node,
                    ctx.cx().store().term(request.node),
                    request.origin,
                )
            })
            .collect();
        let unbound = match once(ctx, ast, roots, names, own, expected, body) {
            Err(ElabError::Bind(unbound)) => unbound,
            other => return other,
        };
        // A call of a point around this one is bound there, and a call that
        // is bound already and still stands nowhere is its own error.
        if ctx.binds_first(unbound.call) || !ctx.point_binds(unbound.call) {
            return Err(ElabError::Bind(unbound));
        }
        ctx.rewind(checkpoint);
        ctx.changes_back(changes);
        for (node, term, origin) in waiting {
            if let Some(term) = term {
                ctx.cx_mut().store_mut().overwrite(node, term, origin);
            }
        }
        ctx.bind_first(unbound.call);
    }
}

/// One reading of a point: the operators and the calls known to be no term
/// are bound in front of what `body` makes.
fn once(
    ctx: &mut Ctx,
    ast: &Ast,
    roots: &[ExprId],
    names: Option<(ExprId, Ident)>,
    own: Option<ExprId>,
    expected: Option<&Value>,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let mut found: Vec<ExprId> = Vec::new();
    for root in roots {
        operators(ctx, ast, *root, Walk::Actions, &mut found);
    }
    // A point around this one already bound the operators of a block with no
    // statement that this point is the last expression of.
    found.retain(|expr| ctx.operator(*expr).is_none() && ctx.bound_part(*expr).is_none());
    // The call the statement binds itself is in code where it stands.
    let own = own.filter(|own| is_a_call(ast, *own));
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
    let outer = ctx.swap_operators(BTreeMap::new());
    ctx.swap_operators(outer.clone());
    let here = ctx.locals_len();
    // What a binding of the point defines its fields to be leaves with them.
    let defs = ctx.cx().def_count();
    let made = bindings(ctx, (ast, roots), &found, names, expected, body);
    ctx.truncate_locals(here);
    ctx.cx_mut().truncate_defs(defs);
    ctx.swap_operators(outer);
    for expr in found.iter().chain(own.iter()) {
        if !matches!(ast.expr(*expr), Expr::Binary { .. }) {
            ctx.set_bound_part(*expr, None);
            ctx.leave_code(*expr);
        }
    }
    made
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
fn calls_an_action(ctx: &mut Ctx, ast: &Ast, call: ExprId) -> bool {
    let Expr::Call { head, .. } = *ast.expr(call) else {
        return false;
    };
    let resolved = match *ast.expr(head) {
        Expr::Name(name) => crate::names::resolve(ctx, name).ok(),
        Expr::SelfFn => ctx.lookup_self().map(Resolved::Local),
        Expr::Path { base, field } => match crate::names::module_of(ctx, base) {
            Ok(Some(module)) => crate::names::member(ctx, module, field).ok(),
            _ => None,
        },
        _ => None,
    };
    let global = match resolved {
        Some(Resolved::Global(global)) => Some(global),
        Some(Resolved::Local(at)) => match ctx.local(at).map(|local| &local.kind) {
            Some(LocalKind::SelfFunction(SelfFunction::Definition(global))) => Some(*global),
            _ => None,
        },
        None => None,
    };
    // A definition called by its name is an action when the table says so.
    if let Some(global) = global {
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

/// The value and the type of a callee that is a variable in scope, a
/// definition, or a path of fields on one: a parameter, a field of a key,
/// a field of an instance. `None` for any other callee, and for a path
/// with no such field, which is the call's own error.
fn variable_path(ctx: &mut Ctx, ast: &Ast, expr: ExprId) -> Option<(Value, Value)> {
    match *ast.expr(expr) {
        Expr::Name(name) => match crate::names::resolve(ctx, name).ok()? {
            Resolved::Local(at) => {
                let local = ctx.local(at)?;
                match local.kind {
                    LocalKind::Bound => Some((Value::var(local.level), local.ty.clone())),
                    _ => None,
                }
            }
            // An instance of a trait: its fields are what it was built with
            // (`lang.md` 4.7).
            Resolved::Global(global) => {
                let ty = ctx.cx().signature().global(global)?.ty;
                let ty = ctx.eval_in(&lus_core::value::Env::empty(), ty).ok()?;
                let term = ctx.add(Term::Global(global), Origin::CHECKER);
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
fn acts_by_type(ctx: &Ctx, ty: &Value) -> bool {
    let types = |level: Lvl| ctx.local_at(level).map(|local| local.ty.clone());
    lus_core::check::action::acts_by_type(ctx.cx(), ctx.depth(), &types, ty).unwrap_or(false)
}

/// Whether a hoist point over this expression has anything to bind. A caller
/// with no type for the point needs one when it has, because the binding of
/// `+`, `-` or `/` is a `match`, whose type is written out.
pub fn has_operator(ctx: &mut Ctx, root: ExprId) -> bool {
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
fn operators(ctx: &mut Ctx, ast: &Ast, expr: ExprId, actions: Walk, found: &mut Vec<ExprId>) {
    // A read through an address is a call of `memory.lus` that takes the
    // access to the cell, so it is bound in front as an operator is, after
    // what its path runs (`lang.md` 2.10). So is an address that a call or
    // a read makes, and the `Frozen` of a string literal (`lang.md` 2.11).
    if crate::memory::binds(ctx, expr) {
        match *ast.expr(expr) {
            Expr::AddressOf(inner) => place_parts(ctx, ast, inner, actions, found),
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
        Expr::Binary { lhs, rhs, .. } => {
            operators(ctx, ast, lhs, actions, found);
            operators(ctx, ast, rhs, actions, found);
            found.push(expr);
        }
        Expr::Call { head, args } => {
            operators(ctx, ast, head, actions, found);
            for arg in ast.args(args) {
                operators(ctx, ast, arg.value, actions, found);
            }
            let binds = match actions {
                Walk::Operators => false,
                Walk::Actions => ctx.binds_first(expr) || calls_an_action(ctx, ast, expr),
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
        Expr::Path { base, .. } => operators(ctx, ast, base, actions, found),
        Expr::Block {
            stmts,
            tail: Some(tail),
        } if stmts.is_empty() => operators(ctx, ast, tail, actions, found),
        Expr::Match { scrutinee, .. } => operators(ctx, ast, scrutinee, actions, found),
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
        }
        _ => {}
    }
}

/// What a path that names a cell in memory runs before the cell is reached:
/// its indices, and the value its first address is. A read on the way, of
/// an address held in memory, is bound with the path itself.
fn place_parts(ctx: &mut Ctx, ast: &Ast, expr: ExprId, actions: Walk, found: &mut Vec<ExprId>) {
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
fn bindings(
    ctx: &mut Ctx,
    at: (&Ast, &[ExprId]),
    found: &[ExprId],
    names: Option<(ExprId, Ident)>,
    expected: Option<&Value>,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let Some((&first, rest)) = found.split_first() else {
        return body(ctx);
    };
    if crate::memory::binds(ctx, first) {
        let whole = match expected {
            Some(value) => value.clone(),
            None => {
                let origin = ctx.origin_of_expr(first);
                ctx.fresh_type_meta(origin)?.1
            }
        };
        return crate::memory::bind(ctx, first, &whole, &mut |ctx| {
            let floor = ctx.request_floor();
            crate::tokens::settle_statement(ctx, floor)?;
            bindings(ctx, at, rest, names, expected, body)
        });
    }
    let bound = names.filter(|(expr, _)| *expr == first).map(|(_, it)| it);
    let binding = match ctx.expr(first) {
        Expr::Binary { .. } => one_operator(ctx, first, bound, expected)?,
        _ => one_call(ctx, first)?,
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
        (How::One, Some(value)) => Some(value.clone()),
        (How::One, None) => {
            let origin = ctx.origin_of_expr(first);
            Some(ctx.fresh_type_meta(origin)?.1)
        }
    };
    let inner = match whole {
        Some(whole) => crate::facts::stated(ctx, binding.origin, &whole, &mut |ctx| {
            bindings(ctx, at, rest, names, expected, body)
        })?,
        // An operator gives a number and its equation, and no token.
        None => bindings(ctx, at, rest, names, expected, body)?,
    };
    wrap(ctx, &binding, inner)
}

/// Whether the statement reads a field of what this call gave that holds no
/// token, as `source(at).to` does: the tokens of the result then stay in
/// scope with no name, and no path of the statement reaches them. Where the
/// statement binds the result itself or reads a token of it, a call that
/// states a fact would take that token from under the path (`lang.md` 4.6).
fn reads_a_copied_field(
    ctx: &mut Ctx,
    (ast, roots): (&Ast, &[ExprId]),
    call: ExprId,
) -> Elab<bool> {
    let Some(field) = roots
        .iter()
        .find_map(|root| field_read(ast, *root, call, 0))
    else {
        return Ok(false);
    };
    let Some((level, result)) = ctx.bound_part(call) else {
        return Ok(false);
    };
    let checkpoint = ctx.checkpoint();
    let found = crate::path::field_by_name(ctx, &result, &Value::var(level), field);
    let Ok(found) = found else {
        ctx.rewind(checkpoint);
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
    /// `t = lt_u64(a, b);`: one value, bound by the `Let` every binding has.
    One,
    /// `(t, e) = add_u64(a, b, _);`: a tuple of the value and its equation,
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
fn wrap(ctx: &mut Ctx, binding: &Binding, rest: TermId) -> Elab<TermId> {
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
                ctor: None,
                names,
                hypotheses,
                body: rest,
            };
            let branches = ctx.cx_mut().store_mut().add_branches(&[branch]);
            let id = ctx.cx_mut().store_mut().add_match(MatchData {
                scrutinee: *scrutinee,
                type_con: None,
                motive_name: *motive_name,
                motive: *motive,
                branches,
                default: None,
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
fn one_call(ctx: &mut Ctx, expr: ExprId) -> Elab<Binding> {
    let origin = ctx.origin_of_expr(expr);
    ctx.stand_in_code(expr);
    let asked = ctx.asked_tokens();
    let (value, result) = crate::expr::infer(ctx, expr)?;
    let ty = ctx.quote(&result)?;
    let name = crate::tokens::name_of_call(ctx, expr, value, asked);
    let level = ctx.push_bound(None, name, result.clone(), None);
    ctx.set_bound_part(expr, Some((level, result)));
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
fn one_operator(
    ctx: &mut Ctx,
    expr: ExprId,
    bound: Option<Ident>,
    expected: Option<&Value>,
) -> Elab<Binding> {
    let Expr::Binary { op, lhs, rhs } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let at = ctx.expr_loc(expr);
    // A library that declares each operation once for the eight types is
    // read by those, and one that has `u64` alone by its five externs.
    if let Some(operation) = declared_operation(ctx, op) {
        let applied = operation_call(ctx, expr, operation, (lhs, rhs), None)?;
        let ty = ctx.quote(&applied.result)?;
        let how = match op {
            BinOp::Lt | BinOp::EqEq => one_value(ctx, expr, &applied.result, applied.term)?,
            _ => {
                let (result, call) = (&applied.result, applied.term);
                tuple_of_value_and_equation(ctx, (expr, call), bound, result, origin, expected)?
            }
        };
        return Ok(Binding {
            origin,
            name: ctx.no_name(),
            value: applied.term,
            ty,
            how,
        });
    }
    // `/` is the one operator whose right side is not an operand: it is the
    // literal `2` and nothing else.
    if op == BinOp::Div && !is_two(ctx, rhs) {
        return Err(operator::only_two(at));
    }
    let global = extern_of(ctx, op, at)?;
    let u64_ty = u64_type(ctx, origin, at)?;
    let fun_ty = global_type(ctx, global)?;
    let Value::Pi(closure, _) = ctx.force(&fun_ty)? else {
        // The five externs of `machine` are function types.
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let list = binders_of(ctx, &closure)?;
    let operands: &[ExprId] = match op {
        BinOp::Div => &[lhs],
        _ => &[lhs, rhs],
    };
    let wanted = match op {
        BinOp::Add | BinOp::Sub => operands.len().saturating_add(1),
        _ => operands.len(),
    };
    if list.len() != wanted {
        // The binders of the five externs are the ones `machine` gives.
        return Err(ElabError::Core(CoreError::Arity));
    }
    let mut args: Vec<TermId> = Vec::with_capacity(wanted);
    let mut values: Vec<Value> = Vec::with_capacity(wanted);
    for (place, operand) in operands.iter().enumerate() {
        let mark = list
            .get(place)
            .map_or(Mark::Many, |binder| binder.mark_shim());
        let was = position_of(ctx, mark);
        let term = check(ctx, *operand, &u64_ty);
        ctx.set_position(was);
        let term = term?;
        let value = ctx.eval(term)?;
        args.push(term);
        values.push(value);
    }
    // The obligation of `+` and `-` is a hole: the checker decides it
    // (`lang.md` 2.12 and 3.1), and the equations bound before it are among
    // its hypotheses.
    if let Some(binder) = list.get(operands.len()) {
        let env = closure.env.extend(values.iter().cloned());
        let ty = ctx.eval_in(&env, binder.ty)?;
        let was = position_of(ctx, binder.mark_shim());
        let made = ctx.hole(&ty, origin);
        ctx.set_position(was);
        let (term, value) = made?;
        args.push(term);
        values.push(value);
    }
    let result = ctx.close(&closure, &values)?;
    let fun = ctx.add(Term::Global(global), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&args);
    let value = ctx.add(Term::App(fun, range), origin);
    let ty = ctx.quote(&result)?;
    let how = match op {
        BinOp::Lt | BinOp::EqEq => one_value(ctx, expr, &result, value)?,
        _ => tuple_of_value_and_equation(ctx, (expr, value), bound, &result, origin, expected)?,
    };
    Ok(Binding {
        origin,
        name: ctx.no_name(),
        value,
        ty,
        how,
    })
}

/// `t = lt_u64(a, b);`: the value is a transparent binding, as `x = e;` in a
/// block is.
fn one_value(ctx: &mut Ctx, expr: ExprId, result: &Value, value: TermId) -> Elab<How> {
    let made = ctx.eval(value)?;
    let name = ctx.no_name();
    let level = ctx.push_defined(None, name, result.clone(), made);
    ctx.set_operator(expr, level);
    Ok(How::One)
}

/// `(t, e) = add_u64(a, b, _);`: the tuple is taken apart, so that the value
/// and the equation are both binders of the term.
///
/// A binding is its value (`lang.md` 2.7). Where the call computes to a
/// tuple, as an operator on two literals does (2.15), each field is that
/// field of the tuple: the branch defines it so, and `4000 + 96` is `4096`
/// wherever its name stands.
fn tuple_of_value_and_equation(
    ctx: &mut Ctx,
    (expr, call): (ExprId, TermId),
    written_as: Option<Ident>,
    result: &Value,
    origin: Origin,
    expected: Option<&Value>,
) -> Elab<How> {
    let made = ctx.eval(call)?;
    let given = match ctx.force(&made)? {
        Value::Tuple(_, elements) => Some(elements),
        _ => None,
    };
    // The type of the whole binding is the type of what comes after it. A
    // point with no type to go by leaves an unknown, which its caller settles.
    let whole = match expected {
        Some(value) => value.clone(),
        None => ctx.fresh_type_meta(origin)?.1,
    };
    let name = ctx.no_name();
    let bound = ctx.push_bound(None, name, result.clone(), None);
    let Some(ix) = bound.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let scrutinee = ctx.add(Term::Var(ix), origin);
    // The motive stands under one binder, the scrutinee, and says nothing
    // about it: what follows the binding is no function of the tuple.
    let motive_name = ctx.no_name();
    let before = ctx.locals_len();
    ctx.push_bound(None, motive_name, result.clone(), None);
    let motive = ctx.quote(&whole);
    ctx.truncate_locals(before);
    let motive = motive?;
    let Value::TupleTy(fields, _) = ctx.force(result)? else {
        // An operator that is no comparison gives the value and its
        // equation (`lang.md` 2.12).
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let list = binders_of(ctx, &fields)?;
    let mut env = fields.env.clone();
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
            ctx.cx_mut().push_def(level, element.clone());
        }
        env = env.push(Value::var(level));
        fields.push(Value::var(level));
        names.push(name);
        if value.is_none() {
            value = Some(level);
        }
    }
    let Some(level) = value else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    ctx.set_operator(expr, level);
    // The branch that takes the tuple apart has the hypothesis
    // `Eq(v, (value, equation))` after its fields, as every branch has
    // (`lang.md` 2.6). What it says is in scope by the fields already, so it
    // is no fact a hole lists.
    let hypotheses = match ctx.cx().signature().builtins().eq {
        Some(eq) => {
            let tuple = Value::Tuple(Lazy::ready(result.clone()), fields.into());
            let args = vec![result.clone(), Value::var(bound), tuple];
            let ty = Value::TypeCon(eq, args.into());
            let term = ctx.quote(&ty)?;
            let name = ctx.no_name();
            ctx.push_bound(None, name, ty, Some(Mark::Erased));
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

/// `m / n` of two literals, read where it stands (`lang.md` 2.11 and 2.12):
/// the value field of the call of the extern `/` stands for. Both operands
/// are literals, so its equation is no hypothesis that a hole would miss.
/// `expected` is the type the place asks for, which is what gives the sign
/// and the width of two literals.
pub fn literal_half(
    ctx: &mut Ctx,
    expr: ExprId,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    let Expr::Binary { lhs, rhs, .. } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let at = ctx.expr_loc(expr);
    if let Some(operation) = declared_operation(ctx, BinOp::Div) {
        return literal_quotient(ctx, expr, operation, (lhs, rhs), expected);
    }
    if !is_two(ctx, rhs) {
        return Err(operator::only_two(at));
    }
    let global = extern_of(ctx, BinOp::Div, at)?;
    let u64_ty = u64_type(ctx, origin, at)?;
    let fun_ty = global_type(ctx, global)?;
    let Value::Pi(closure, _) = ctx.force(&fun_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let operand = check(ctx, lhs, &u64_ty)?;
    let value = ctx.eval(operand)?;
    let result = ctx.close(&closure, &[value])?;
    let Value::TupleTy(fields, _) = ctx.force(&result)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let name = binders_of(ctx, &fields)?
        .first()
        .map(|binder| binder.name)
        .ok_or(ElabError::Core(CoreError::Malformed))?;
    let fun = ctx.add(Term::Global(global), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&[operand]);
    let call = ctx.add(Term::App(fun, range), origin);
    // The base of a projection is a path, so the call is bound first.
    let ty = ctx.quote(&result)?;
    let bound = ctx.add(Term::Var(lus_core::ids::Ix(0)), origin);
    let body = ctx.add(Term::Proj(bound, 0, name), origin);
    let hidden = ctx.no_name();
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: hidden,
        ty,
        written: Written::None,
        value: call,
        body,
    });
    Ok((ctx.add(Term::Let(id), origin), u64_ty))
}

/// The binders of a function type or of a tuple type.
fn binders_of(ctx: &Ctx, closure: &Closure) -> Elab<Vec<Binder>> {
    let list = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?;
    Ok(list.to_vec())
}

/// The operation an operator stands for (`lang.md` 2.12).
fn operation_of(op: BinOp) -> Operation {
    match op {
        BinOp::Add => Operation::Add,
        BinOp::Sub => Operation::Sub,
        BinOp::Mul => Operation::Mul,
        BinOp::Div => Operation::Div,
        BinOp::Rem => Operation::Rem,
        BinOp::BitAnd => Operation::And,
        BinOp::BitOr => Operation::Or,
        BinOp::BitXor => Operation::Xor,
        BinOp::Shl => Operation::Shl,
        BinOp::Shr => Operation::Shr,
        BinOp::Lt => Operation::Lt,
        BinOp::EqEq => Operation::Eq,
    }
}

/// The operation of an operator, where the library declares it once for the
/// eight types. A library that has `u64` alone declares the extern of its
/// own that the operator stands for there, and is read by that: `None`.
/// Where neither is declared, a library that has `Integer` or any of the
/// operations is one of the first kind, and the error names what it lacks.
fn declared_operation(ctx: &Ctx, op: BinOp) -> Option<Operation> {
    let builtins = ctx.cx().signature().builtins();
    let operation = operation_of(op);
    if builtins
        .operations
        .get(operation.slot())
        .copied()
        .flatten()
        .is_some()
    {
        return Some(operation);
    }
    let of_u64 = match op {
        BinOp::Add => builtins.add_u64,
        BinOp::Sub => builtins.sub_u64,
        BinOp::Div => builtins.half_u64,
        BinOp::Lt => builtins.lt_u64,
        BinOp::EqEq => builtins.eq_u64,
        _ => None,
    };
    let by_keys = builtins.integer.is_some() || builtins.operations.iter().any(Option::is_some);
    (of_u64.is_none() && by_keys).then_some(operation)
}

/// The call an operator is sugar for: the extern of its operation, with the
/// sign and the width found from the type of an operand, and with what the
/// operation owes left out, which is a hole (`lang.md` 2.12 and 3.1).
///
/// A literal takes the type of the other operand, so the operand that has a
/// type of its own is read first, whichever side it stands on. `asked` is
/// the type the place asks for, which gives the keys of two literals.
///
/// `==` on two addresses is `eq_ref` of `memory.lus`, which takes the type
/// they point to and no key.
fn operation_call(
    ctx: &mut Ctx,
    expr: ExprId,
    operation: Operation,
    operands: (ExprId, ExprId),
    asked: Option<&Value>,
) -> Elab<Applied> {
    let origin = ctx.origin_of_expr(expr);
    let at = ctx.expr_loc(expr);
    let (lhs, rhs) = operands;
    let typed = match (is_literal(ctx, lhs), is_literal(ctx, rhs)) {
        (false, _) => Some(("a", lhs, "b", rhs)),
        (true, false) => Some(("b", rhs, "a", lhs)),
        (true, true) => None,
    };
    let mut entries: Vec<(&str, Entry)> = Vec::with_capacity(4);
    let mut address = false;
    match typed {
        Some((name, operand, other_name, other)) => {
            let (term, ty) = crate::expr::infer(ctx, operand)?;
            address = operation == Operation::Eq && is_address(ctx, &ty)?;
            if !address {
                key_entries(ctx, &ty, &mut entries)?;
                // A type that is known and is no integer type has no
                // operator: the table is fixed.
                if entries.is_empty() && !matches!(ctx.force(&ty)?, Value::Flex(..)) {
                    return Err(no_integer(ctx, operand, operation, &ty));
                }
            }
            entries.push((name, Entry::Term(term, ty)));
            entries.push((other_name, Entry::Expr(other)));
        }
        None => {
            if let Some(asked) = asked {
                key_entries(ctx, asked, &mut entries)?;
            }
            entries.push(("a", Entry::Expr(lhs)));
            entries.push(("b", Entry::Expr(rhs)));
        }
    }
    let builtins = *ctx.cx().signature().builtins();
    let (found, name, module) = match address {
        true => (builtins.eq_ref, "eq_ref", "memory"),
        false => (
            builtins.operations.get(operation.slot()).copied().flatten(),
            operation.name(),
            "machine",
        ),
    };
    let Some(global) = found else {
        let written = operation.written();
        let note = format!("`{written}` is `{name}` of the module `{module}`");
        return Err(operator::unknown_builtin(at, name, module, &note));
    };
    crate::call::apply_named(ctx, global, &entries, origin, name)
}

/// The sign and the width of an integer type, as the two entries a call of
/// an operation gives its keys by. A type that is no `Integer(sign, width)`
/// gives none, and the call says what it expected of the operand.
fn key_entries(ctx: &mut Ctx, ty: &Value, entries: &mut Vec<(&str, Entry)>) -> Elab<()> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(sign_type), Some(width_type)) = (builtins.sign, builtins.width) else {
        return Ok(());
    };
    let Some((sign, width)) = keys_at(ctx.cx(), ty, 0)? else {
        return Ok(());
    };
    let none = || lus_core::value::Args::from(Vec::new());
    let sign = ctx.quote(&sign)?;
    let width = ctx.quote(&width)?;
    entries.push(("sign", Entry::Term(sign, Value::TypeCon(sign_type, none()))));
    entries.push((
        "width",
        Entry::Term(width, Value::TypeCon(width_type, none())),
    ));
    Ok(())
}

/// LUS2001: an operand of a type that is no integer type, and for `==` no
/// address either (`lang.md` 2.12).
fn no_integer(ctx: &mut Ctx, operand: ExprId, operation: Operation, ty: &Value) -> ElabError {
    let names = ctx.names();
    let found = ctx.show(ty, &names);
    let expected = match operation {
        Operation::Eq => "an integer type or an address",
        _ => "an integer type",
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

/// Whether a type is `Ref(T)`, the type of an address.
fn is_address(ctx: &mut Ctx, ty: &Value) -> Elab<bool> {
    let ref_type = ctx.cx().signature().builtins().ref_type;
    Ok(match ctx.force(ty)? {
        Value::Rigid(lus_core::value::Head::Global(id), _) => Some(id) == ref_type,
        _ => false,
    })
}

/// Whether an operand is a decimal literal, which has no type of its own
/// (`lang.md` 2.11).
fn is_literal(ctx: &Ctx, expr: ExprId) -> bool {
    matches!(ctx.expr(expr), Expr::Number(_) | Expr::Negative(_))
}

/// `m / n` of two literals where the library declares `/` for the eight
/// types: the first field of the call of `div_exact`, at the sign and the
/// width of the type the place asks for.
fn literal_quotient(
    ctx: &mut Ctx,
    expr: ExprId,
    operation: Operation,
    operands: (ExprId, ExprId),
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    let origin = ctx.origin_of_expr(expr);
    let applied = operation_call(ctx, expr, operation, operands, expected)?;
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
    let bound = ctx.add(Term::Var(lus_core::ids::Ix(0)), origin);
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

/// The extern one operator is sugar for in a library that has `u64` alone,
/// which declares five. Without the module `machine` the run has no name for
/// it.
fn extern_of(ctx: &Ctx, op: BinOp, at: Loc) -> Elab<GlobalId> {
    let builtins = *ctx.cx().signature().builtins();
    let (found, name, written) = match op {
        BinOp::Add => (builtins.add_u64, "add_u64", "`+`"),
        BinOp::Sub => (builtins.sub_u64, "sub_u64", "`-`"),
        BinOp::Div => (builtins.half_u64, "half_u64", "`/ 2`"),
        BinOp::Lt => (builtins.lt_u64, "lt_u64", "`<`"),
        BinOp::EqEq => (builtins.eq_u64, "eq_u64", "`==`"),
        BinOp::Mul
        | BinOp::Rem
        | BinOp::Shl
        | BinOp::Shr
        | BinOp::BitAnd
        | BinOp::BitXor
        | BinOp::BitOr => {
            let what = "the operators `*`, `%`, `<<`, `>>`, `&`, `^` and `|`";
            return Err(ElabError::not_built_yet(at, what));
        }
    };
    found.ok_or_else(|| {
        let note = format!("{written} is `{name}` of the module `machine`");
        operator::unknown_builtin(at, name, "machine", &note)
    })
}

/// The type both operands are checked against (`lang.md` 2.12).
fn u64_type(ctx: &mut Ctx, origin: Origin, at: Loc) -> Elab<Value> {
    let Some(global) = ctx.cx().signature().builtins().u64_type else {
        return Err(operator::unknown_builtin(
            at,
            "u64",
            "machine",
            "the operands of an operator have the type `u64` of the module `machine`",
        ));
    };
    let term = ctx.add(Term::Global(global), origin);
    ctx.eval(term)
}

/// Whether the right side of `/` is the literal `2`.
fn is_two(ctx: &Ctx, expr: ExprId) -> bool {
    let Expr::Number(digits) = ctx.expr(expr) else {
        return false;
    };
    ctx.text(digits)
        .parse::<u64>()
        .is_ok_and(|number| number == 2)
}

/// An erased binder takes its argument in an erased position (`lang.md` 2.3).
/// The caller puts back what this gives.
fn position_of(ctx: &mut Ctx, mark: Mark) -> Position {
    match mark {
        Mark::Erased => ctx.set_erased(ErasedAs::Argument),
        _ => ctx.position(),
    }
}
