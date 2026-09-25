//! Blocks and the bindings in them.
//!
//! The statements are elaborated in order, each in the context the ones before
//! it left, and the term is the nesting of what they make. Only `x = e;` and
//! `x: T = e;` are here: any other pattern, and any binding with an `else`, is
//! a `match`, which `pattern.rs` builds.

use lus_core::ids::{Name, Origin, TermId};
use lus_core::term::{LetData, SortClass, Term, Written};
use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{BinOp, Expr, ExprId, Ident, Pat, PatId, Range, Stmt, StmtId};

use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::expr::{check, infer};
use crate::hoist;
use crate::names::constructor_of;
use crate::opened;
use crate::pattern;

/// `{ stmts }` against the type its place asks for. The expected type goes to
/// the last statement.
pub fn check_block(
    ctx: &mut Ctx,
    expr: ExprId,
    stmts: Range<StmtId>,
    expected: &Value,
) -> Elab<TermId> {
    let list = ctx.stmt_list(stmts);
    let outer = ctx.locals_len();
    let made = statements(ctx, expr, &list, expected);
    ctx.truncate_locals(outer);
    made
}

/// `{ stmts }` with no type to go by: the block gets a fresh unknown for its
/// type, and the statements are checked against it.
pub fn infer_block(ctx: &mut Ctx, expr: ExprId, stmts: Range<StmtId>) -> Elab<(TermId, Value)> {
    let origin = ctx.origin_of_expr(expr);
    let (_, ty) = ctx.fresh_type_meta(origin)?;
    let term = check_block(ctx, expr, stmts, &ty)?;
    Ok((term, ty))
}

/// The statements of a block, in order. Each one is a hoist point: the
/// operators under it are bound in front of it and of everything that follows
/// it, so the point wraps the statement and the rest together.
fn statements(ctx: &mut Ctx, block: ExprId, stmts: &[StmtId], expected: &Value) -> Elab<TermId> {
    let Some((&stmt, rest)) = stmts.split_first() else {
        let loc = ctx.expr_loc(block);
        return Err(ElabError::at(
            codes::BLOCK_ENDS_WITH_BINDING,
            loc,
            "this block has no statement, so it has no value",
        ));
    };
    let roots = roots_of(ctx, stmt);
    let names = operator_binding(ctx, stmt);
    let mut body = |ctx: &mut Ctx| one_statement(ctx, block, stmt, rest, expected);
    hoist::point(ctx, &roots, names, Some(expected), &mut body)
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
    let Stmt::Let {
        pat,
        ty: None,
        value,
        else_branches: None,
    } = ctx.stmt(stmt)
    else {
        return None;
    };
    let Pat::Name(name) = ctx.pat(pat) else {
        return None;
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
        Stmt::Let { value, .. } | Stmt::Expr(value) => vec![value],
        _ => Vec::new(),
    }
}

/// One statement and the rest of the block under it.
fn one_statement(
    ctx: &mut Ctx,
    block: ExprId,
    stmt: StmtId,
    rest: &[StmtId],
    expected: &Value,
) -> Elab<TermId> {
    let origin = ctx.origin_of_stmt(stmt);
    match ctx.stmt(stmt) {
        Stmt::Let {
            pat,
            ty,
            value,
            else_branches,
        } => {
            if rest.is_empty() {
                return Err(ends_with_binding(ctx, stmt, pat));
            }
            // The whole value is one operator, whose own binding already binds
            // this name (`lang.md` 2.12), so nothing is left of the statement.
            if operator_binding(ctx, stmt).is_some() {
                return statements(ctx, block, rest, expected);
            }
            let (scrutinee, scrutinee_ty) = binding(ctx, ty, value)?;
            // `v.f = e;` rebinds a field and opens the record (`lang.md` 2.10).
            // With an `else` it is a `match` like any other pattern, and the
            // path takes the whole value there.
            if let Pat::Path { .. } = ctx.pat(pat)
                && else_branches.is_none()
            {
                let mut body = |ctx: &mut Ctx| statements(ctx, block, rest, expected);
                return opened::rebind(ctx, stmt, pat, scrutinee, &scrutinee_ty, &mut body);
            }
            let name = match ctx.pat(pat) {
                Pat::Name(name) if else_branches.is_none() => {
                    match constructor_of(ctx, &scrutinee_ty, name.sym)? {
                        // A name that is a constructor of the type takes the
                        // value apart, so it is a `match`.
                        Some(_) => None,
                        None => Some(name),
                    }
                }
                _ => None,
            };
            let Some(bound) = name else {
                // Any other pattern, and any `else`, is a `match` around the
                // rest of the block.
                let mut body = |ctx: &mut Ctx| statements(ctx, block, rest, expected);
                return pattern::bind_pattern(
                    ctx,
                    scrutinee,
                    &scrutinee_ty,
                    pat,
                    else_branches,
                    expected,
                    &mut body,
                );
            };
            let text = ctx.name(bound.sym);
            let ty = ctx.quote(&scrutinee_ty)?;
            let made = ctx.eval(scrutinee)?;
            ctx.push_defined(Some(bound.sym), text, scrutinee_ty, made);
            let body = statements(ctx, block, rest, expected)?;
            Ok(binding_term(ctx, text, ty, scrutinee, body, origin))
        }
        Stmt::Expr(value) => {
            if rest.is_empty() {
                return check(ctx, value, expected);
            }
            let (term, ty) = infer(ctx, value)?;
            let ty_term = ctx.quote(&ty)?;
            let made = ctx.eval(term)?;
            let name = ctx.no_name();
            ctx.push_defined(None, name, ty, made);
            let body = statements(ctx, block, rest, expected)?;
            Ok(binding_term(ctx, name, ty_term, term, body, origin))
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

/// One binding around the rest of the block.
fn binding_term(
    ctx: &mut Ctx,
    name: Name,
    ty: TermId,
    value: TermId,
    body: TermId,
    origin: Origin,
) -> TermId {
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name,
        ty,
        written: Written::None,
        twin_of: None,
        value,
        body,
    });
    ctx.add(Term::Let(id), origin)
}

/// The value of a binding and its type: with a declared type the type comes
/// first and the value is checked against it.
fn binding(ctx: &mut Ctx, ty: Option<ExprId>, value: ExprId) -> Elab<(TermId, Value)> {
    let Some(declared) = ty else {
        return infer(ctx, value);
    };
    let level = ctx.fresh_level();
    let was = ctx.set_position(Position::Erased);
    let ty = check(ctx, declared, &Value::Sort(level, SortClass::Any));
    ctx.set_position(was);
    let ty = ctx.eval(ty?)?;
    let term = check(ctx, value, &ty)?;
    Ok((term, ty))
}

/// LUS2012: a block whose last statement is a binding has no value.
fn ends_with_binding(ctx: &mut Ctx, stmt: StmtId, pat: PatId) -> ElabError {
    let origin = ctx.origin_of_stmt(stmt);
    let loc = ctx.loc(origin);
    let bound = match ctx.pat(pat) {
        Pat::Name(name) => ctx.text(name.sym).to_string(),
        _ => "a pattern".to_string(),
    };
    ElabError::of(
        Diagnostic::new(
            codes::BLOCK_ENDS_WITH_BINDING,
            loc,
            "this block ends with a binding, so it has no value",
        )
        .with_data("binding", Data::str(bound)),
    )
}
