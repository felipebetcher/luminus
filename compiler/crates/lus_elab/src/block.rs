//! Blocks and the bindings in them (m2.md B8).
//!
//! The statements are elaborated in order, each in the context the ones before
//! it left, and the term is the nesting of what they make. Only `x = e;` and
//! `x: T = e;` are here: any other pattern, and any binding with an `else`, is
//! a `match`, which `pattern.rs` builds.

use lus_core::error::CoreError;
use lus_core::ids::{Name, Origin, TermId};
use lus_core::term::{LetData, Term};
use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{ExprId, Pat, PatId, Range, Stmt, StmtId};

use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::expr::{check, infer};
use crate::names::constructor_of;
use crate::pattern;

/// One binding the block made, which wraps what follows it.
struct Frame {
    name: Name,
    ty: TermId,
    value: TermId,
    origin: Origin,
}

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
/// type, and the statements are checked against it (m2.md B1).
pub fn infer_block(ctx: &mut Ctx, expr: ExprId, stmts: Range<StmtId>) -> Elab<(TermId, Value)> {
    let origin = ctx.origin_of_expr(expr);
    let (_, ty) = ctx.fresh_type_meta(origin)?;
    let term = check_block(ctx, expr, stmts, &ty)?;
    Ok((term, ty))
}

/// The statements of a block, in order.
fn statements(ctx: &mut Ctx, block: ExprId, stmts: &[StmtId], expected: &Value) -> Elab<TermId> {
    let Some(last) = stmts.len().checked_sub(1) else {
        let loc = ctx.expr_loc(block);
        return Err(ElabError::at(
            codes::BLOCK_ENDS_WITH_BINDING,
            loc,
            "this block has no statement, so it has no value",
        ));
    };
    let mut frames: Vec<Frame> = Vec::new();
    let mut at = 0;
    let tail = loop {
        let Some(stmt) = stmts.get(at).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let origin = ctx.origin_of_stmt(stmt);
        match ctx.stmt(stmt) {
            Stmt::Let {
                pat,
                ty,
                value,
                else_branches,
            } => {
                if at == last {
                    return Err(ends_with_binding(ctx, stmt, pat));
                }
                let (scrutinee, scrutinee_ty) = binding(ctx, ty, value)?;
                let name = match ctx.pat(pat) {
                    Pat::Name(name) if else_branches.is_none() => {
                        match constructor_of(ctx, &scrutinee_ty, name.sym)? {
                            // A name that is a constructor of the type takes
                            // the value apart, so it is a `match` (B8).
                            Some(_) => None,
                            None => Some(name),
                        }
                    }
                    _ => None,
                };
                let Some(bound) = name else {
                    // Any other pattern, and any `else`, is a `match` around
                    // the rest of the block.
                    let rest = stmts.get(at.saturating_add(1)..).unwrap_or(&[]);
                    let mut body = |ctx: &mut Ctx| statements(ctx, block, rest, expected);
                    let term = pattern::bind_pattern(
                        ctx,
                        scrutinee,
                        &scrutinee_ty,
                        pat,
                        else_branches,
                        expected,
                        &mut body,
                    )?;
                    break term;
                };
                let text = ctx.name(bound.sym);
                let ty = ctx.quote(&scrutinee_ty)?;
                let value = ctx.eval(scrutinee)?;
                ctx.push_defined(Some(bound.sym), text, scrutinee_ty, value);
                frames.push(Frame {
                    name: text,
                    ty,
                    value: scrutinee,
                    origin,
                });
            }
            Stmt::Expr(value) => {
                if at == last {
                    break check(ctx, value, expected)?;
                }
                let (term, ty) = infer(ctx, value)?;
                let ty_term = ctx.quote(&ty)?;
                let made = ctx.eval(term)?;
                let name = ctx.no_name();
                ctx.push_defined(None, name, ty, made);
                frames.push(Frame {
                    name,
                    ty: ty_term,
                    value: term,
                    origin,
                });
            }
            // The parser leaves nothing else in a block, and a file it could
            // not read is not checked.
            _ => {
                let loc = ctx.loc(origin);
                return Err(ElabError::not_built_yet(
                    loc,
                    "a statement the parser could not read",
                ));
            }
        }
        at = at.saturating_add(1);
    };
    let mut term = tail;
    for frame in frames.into_iter().rev() {
        let id = ctx.cx_mut().store_mut().add_let(LetData {
            name: frame.name,
            ty: frame.ty,
            value: frame.value,
            body: term,
        });
        term = ctx.add(Term::Let(id), frame.origin);
    }
    Ok(term)
}

/// The value of a binding and its type: with a declared type the type comes
/// first and the value is checked against it.
fn binding(ctx: &mut Ctx, ty: Option<ExprId>, value: ExprId) -> Elab<(TermId, Value)> {
    let Some(declared) = ty else {
        return infer(ctx, value);
    };
    let level = ctx.fresh_level();
    let was = ctx.set_position(Position::Erased);
    let ty = check(ctx, declared, &Value::Sort(level));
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
