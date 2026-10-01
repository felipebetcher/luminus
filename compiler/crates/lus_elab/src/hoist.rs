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
//! `+`, `-` and `/` give a tuple of the value and an equation, so their
//! binding is a `Match` on that tuple: the equation has to be a binder of the
//! term, because the holes after it are functions of what is in scope and
//! `lang.md` 2.12 says the equations are hypotheses for every later hole.
//! `<` and `==` give one value, so theirs is a `Let`.

use std::collections::BTreeMap;

use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, Lvl, Mark, Name, Origin, TermId};
use lus_core::term::{Binder, BranchData, LetData, MatchData, Term, Written};
use lus_core::value::{Closure, Lazy, Value};
use lus_diag::span::Loc;
use lus_syntax::ast::{Ast, BinOp, Expr, ExprId, Ident};

use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::expr::{check, global_type};
use crate::hypotheses::Anonymous;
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
    // A type and an erased argument hold no statement, so there is nothing to
    // hoist in front of and an operator there is an error where it is written
    // (`lang.md` 2.12).
    if ctx.position() == Position::Erased {
        return body(ctx);
    }
    let Some(ast) = ctx.ast() else {
        return body(ctx);
    };
    let mut found: Vec<ExprId> = Vec::new();
    for root in roots {
        operators(ast, *root, &mut found);
    }
    // A point around this one already bound the operators of a block with no
    // statement that this point is the last expression of.
    found.retain(|expr| ctx.operator(*expr).is_none());
    if found.is_empty() {
        return body(ctx);
    }
    // A point inside this one sees the bindings of the points around it, which
    // are in scope there; the table as it was is back when this one ends.
    let outer = ctx.swap_operators(BTreeMap::new());
    ctx.swap_operators(outer.clone());
    let here = ctx.locals_len();
    let made = bindings(ctx, &found, names, expected, body);
    ctx.truncate_locals(here);
    ctx.swap_operators(outer);
    made
}

/// Whether a hoist point over this expression has anything to bind. A caller
/// with no type for the point needs one when it has, because the binding of
/// `+`, `-` or `/` is a `match`, whose type is written out.
pub fn has_operator(ctx: &Ctx, root: ExprId) -> bool {
    let Some(ast) = ctx.ast() else {
        return false;
    };
    let mut found: Vec<ExprId> = Vec::new();
    operators(ast, root, &mut found);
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
fn operators(ast: &Ast, expr: ExprId, found: &mut Vec<ExprId>) {
    match *ast.expr(expr) {
        Expr::Binary { lhs, rhs, .. } => {
            operators(ast, lhs, found);
            operators(ast, rhs, found);
            found.push(expr);
        }
        Expr::Call { head, args } => {
            operators(ast, head, found);
            for arg in ast.args(args) {
                operators(ast, arg.value, found);
            }
        }
        Expr::Tuple(elems) => {
            for elem in ast.args(elems) {
                operators(ast, elem.value, found);
            }
        }
        Expr::Path { base, .. } => operators(ast, base, found),
        Expr::Block {
            stmts,
            tail: Some(tail),
        } if stmts.is_empty() => operators(ast, tail, found),
        Expr::Match { scrutinee, .. } => operators(ast, scrutinee, found),
        Expr::Loop(id) => {
            // The first values of the state stand outside the loop, so they
            // belong to the statement the loop stands in (`lang.md` 2.14).
            if let Some(data) = ast.loop_data(id) {
                for state in ast.loop_states(data.states) {
                    if let Some(start) = state.start {
                        operators(ast, start, found);
                    }
                }
            }
        }
        _ => {}
    }
}

/// The bindings of the point, in order, around what the rest of it makes.
fn bindings(
    ctx: &mut Ctx,
    found: &[ExprId],
    names: Option<(ExprId, Ident)>,
    expected: Option<&Value>,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let Some((&first, rest)) = found.split_first() else {
        return body(ctx);
    };
    let bound = names.filter(|(expr, _)| *expr == first).map(|(_, it)| it);
    let binding = one_operator(ctx, first, bound, expected)?;
    let inner = bindings(ctx, rest, names, expected, body)?;
    wrap(ctx, &binding, inner)
}

/// One binding of the source `lang.md` 2.12 writes out, as far as it is built
/// before the rest of the point: the call, its type, and what takes it apart.
struct Binding {
    /// Where the operator is written. Every term of the binding points here.
    origin: Origin,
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
    let name = ctx.no_name();
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name,
        ty: binding.ty,
        written: Written::None,
        twin_of: None,
        value: binding.value,
        body,
    });
    Ok(ctx.add(Term::Let(id), binding.origin))
}

/// One operator: its operands are checked against `u64`, the extern is
/// called, and the value it gives is brought into scope for the rest of the
/// point under a name no program can write.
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
    // `/` is the one operator whose right side is not an operand: it is the
    // literal `2` and nothing else (`lang.md` 2.12).
    if op == BinOp::Div && !is_two(ctx, rhs) {
        return Err(operator::only_two(at));
    }
    let global = extern_of(ctx, op, at)?;
    let u64_ty = u64_type(ctx, origin, at)?;
    let fun_ty = global_type(ctx, global)?;
    let Value::Pi(closure, _) = ctx.force(&fun_ty)? else {
        // The five externs of `machine` are function types (`lang.md` 2.12).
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
        // The binders of the five externs are the ones `lang.md` 2.12 gives.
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
        _ => tuple_of_value_and_equation(ctx, expr, bound, &result, origin, expected)?,
    };
    Ok(Binding {
        origin,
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
fn tuple_of_value_and_equation(
    ctx: &mut Ctx,
    expr: ExprId,
    written_as: Option<Ident>,
    result: &Value,
    origin: Origin,
    expected: Option<&Value>,
) -> Elab<How> {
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
        // `+`, `-` and `/` give the value and its equation (`lang.md` 2.12).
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

/// The binders of a function type or of a tuple type.
fn binders_of(ctx: &Ctx, closure: &Closure) -> Elab<Vec<Binder>> {
    let list = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?;
    Ok(list.to_vec())
}

/// The extern one operator is sugar for (`lang.md` 2.12). Without the module
/// `machine` the run has no name for it.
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
        Mark::Erased => ctx.set_position(Position::Erased),
        _ => ctx.position(),
    }
}
