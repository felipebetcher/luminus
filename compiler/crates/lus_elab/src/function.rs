//! Function types and functions (m2.md B4), and which binders are implicit
//! (m2.md B6, `lang.md` 2.3).
//!
//! The implicit test reads the text of the signature and never what
//! unification found, so a call is written the same way wherever it stands.
//! Constructors and tuple types ask the same question, so [`implicit_binders`]
//! is where it is answered once.

use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, LevelId, Mark, Name, TelescopeId, TermId};
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::{Binder, Term, Unfold};
use lus_core::value::Value;
use lus_syntax::ast::FunctionId;
use lus_syntax::ast::{Ast, Binder as AstBinder, Branch, CtorDecl, Expr, ExprId, FieldPat};
use lus_syntax::ast::{Mark as AstMark, Pat, PatId, Range, Stmt, StmtId};
use lus_syntax::intern::Symbol;

use crate::ctx::{Ctx, Position, SelfFunction};
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::fix;

/// How deep the walk over the text of a signature goes. The parser stops at a
/// nesting of 256, so nothing real reaches this.
const MAX_WALK: u32 = 512;

/// Whether the self name of a function is the top-level definition being
/// elaborated (m2.md B4).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SelfAs {
    /// The function is the whole value of the definition, so its self name is
    /// that global.
    Definition,
    /// Anywhere else: the self name makes a `Fix` (M2.9).
    Local,
}

/// One binder of a signature, as the context holds it.
pub struct SignatureLocal {
    /// Its name as the source wrote it.
    pub sym: Option<Symbol>,
    /// Its name, for printing.
    pub name: Name,
    /// Its type, under the binders before it.
    pub ty: Value,
    /// Its mark.
    pub mark: Mark,
}

/// A function type as B4 elaborates it. The binders are in scope when this is
/// given back; the caller drops them with `Ctx::truncate_locals(outer)`.
pub struct FunctionSignature {
    /// The binders, with their marks and their implicit flags.
    pub telescope: TelescopeId,
    /// The result type, under the binders.
    pub result: TermId,
    /// The value of the result type, under the binders.
    pub result_ty: Value,
    /// The function type itself.
    pub pi: TermId,
    /// The level of the function type.
    pub level: LevelId,
    /// How many locals were in scope before the binders.
    pub outer: usize,
    /// The binders as locals, so that a caller can bring them back.
    pub locals: Vec<SignatureLocal>,
}

/// Which binders of a signature are implicit: the erased ones whose name
/// occurs in the text of the type of a later binder or of the result, not
/// hidden by another binder of that name (`lang.md` 2.3).
///
/// A caller that knows its result elaborates to a `Sort` clears every flag: a
/// type former has no implicit parameters.
pub fn implicit_binders(ast: &Ast, binders: &[AstBinder], result: Option<ExprId>) -> Vec<bool> {
    let mut flags = vec![false; binders.len()];
    for (at, binder) in binders.iter().enumerate() {
        if binder.mark != AstMark::Erased {
            continue;
        }
        let sym = binder.name.sym;
        let mut hidden = false;
        let mut used = false;
        for later in binders.iter().skip(at.saturating_add(1)) {
            // The type of a binder stands before that binder's own name, so a
            // binder of the same name hides the one above it only afterwards.
            if mentions(ast, later.ty, sym, 0) {
                used = true;
                break;
            }
            if later.name.sym == sym {
                hidden = true;
                break;
            }
        }
        if !used
            && !hidden
            && let Some(result) = result
        {
            used = mentions(ast, result, sym, 0);
        }
        if let Some(flag) = flags.get_mut(at) {
            *flag = used;
        }
    }
    flags
}

/// A function type, or a function with a body (m2.md B4).
pub fn infer_function(
    ctx: &mut Ctx,
    expr: ExprId,
    id: FunctionId,
    self_as: SelfAs,
) -> Elab<(TermId, Value)> {
    let Some(data) = ctx.function(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    if data.decreases.is_some() {
        let loc = ctx.expr_loc(expr);
        return Err(ElabError::not_built_yet(loc, "a `decreases` clause"));
    }
    let Some(body) = data.body else {
        return function_type(ctx, expr, id);
    };
    // A self name that is not the definition being elaborated makes a `Fix`.
    if data.self_name.is_some() && self_as == SelfAs::Local {
        return fix::infer_fix(ctx, expr, id);
    }
    let origin = ctx.origin_of_expr(expr);
    let signature = signature(ctx, expr, id)?;
    let outer = signature.outer;
    // The type is closed at the top level, and the self name stands before the
    // binders, so they go away while the global is declared.
    ctx.truncate_locals(outer);
    let pi_value = ctx.eval(signature.pi)?;
    if let Some(name) = data.self_name {
        let global = self_global(ctx, signature.pi)?;
        let text = ctx.name(name.sym);
        ctx.push_self_function(
            Some(name.sym),
            text,
            pi_value.clone(),
            SelfFunction::Definition(global),
        );
    }
    open_signature(ctx, &signature);
    let result_ty = signature.result_ty.clone();
    let body = check(ctx, body, &result_ty)?;
    ctx.truncate_locals(outer);
    let term = ctx.add(Term::Lam(signature.telescope, body), origin);
    Ok((term, pi_value))
}

/// `function (binders) -> result` with no body: a `Pi`, whose type is `Type`
/// at the level of the whole.
fn function_type(ctx: &mut Ctx, expr: ExprId, id: FunctionId) -> Elab<(TermId, Value)> {
    let signature = signature(ctx, expr, id)?;
    ctx.truncate_locals(signature.outer);
    Ok((signature.pi, Value::Sort(signature.level)))
}

/// Elaborates the binders and the result of a `function`, and leaves the
/// binders in scope. Every type is elaborated in an erased position, and each
/// one is a type at a level of its own, at most the level of the whole
/// (`lang.md` 1.4).
pub fn signature(ctx: &mut Ctx, expr: ExprId, id: FunctionId) -> Elab<FunctionSignature> {
    let Some(data) = ctx.function(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let written = ctx.binders(data.binders);
    let mut flags = match ctx.ast() {
        Some(ast) => implicit_binders(ast, &written, Some(data.result)),
        None => vec![false; written.len()],
    };
    let outer = ctx.locals_len();
    let level = ctx.fresh_level();
    let was = ctx.set_position(Position::Erased);
    let mut binders = Vec::with_capacity(written.len());
    let mut locals = Vec::with_capacity(written.len());
    for (at, binder) in written.iter().enumerate() {
        let here = ctx.origin_of_expr(binder.ty);
        let of_binder = ctx.fresh_level();
        let ty = check(ctx, binder.ty, &Value::Sort(of_binder))?;
        ctx.level_le(of_binder, level, here)?;
        let value = ctx.eval(ty)?;
        let mark = mark_of(binder.mark);
        let name = ctx.name(binder.name.sym);
        ctx.push_bound(Some(binder.name.sym), name, value.clone(), Some(mark));
        binders.push(Binder {
            mark,
            name,
            implicit: flags.get(at).copied().unwrap_or(false),
            ty,
        });
        locals.push(SignatureLocal {
            sym: Some(binder.name.sym),
            name,
            ty: value,
            mark,
        });
    }
    let of_result = ctx.fresh_level();
    let result = check(ctx, data.result, &Value::Sort(of_result))?;
    ctx.level_le(of_result, level, origin)?;
    let result_ty = ctx.eval(result)?;
    ctx.set_position(was);
    // A type former has no implicit parameters (`lang.md` 2.3).
    if matches!(ctx.force(&result_ty)?, Value::Sort(_)) {
        for (binder, flag) in binders.iter_mut().zip(flags.iter_mut()) {
            binder.implicit = false;
            *flag = false;
        }
    }
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    let pi = ctx.add(Term::Pi(telescope, result), origin);
    Ok(FunctionSignature {
        telescope,
        result,
        result_ty,
        pi,
        level,
        outer,
        locals,
    })
}

/// Brings the binders of a signature back into scope, as they were.
pub fn open_signature(ctx: &mut Ctx, signature: &FunctionSignature) {
    for local in &signature.locals {
        ctx.push_bound(local.sym, local.name, local.ty.clone(), Some(local.mark));
    }
}

/// The mark of a binder as the core writes it.
pub fn mark_of(mark: AstMark) -> Mark {
    match mark {
        AstMark::Erased => Mark::Erased,
        AstMark::One => Mark::One,
        AstMark::Many => Mark::Many,
    }
}

/// The global the self name of a top-level definition stands for. A definition
/// with a declared type has one already; one with none takes the function's
/// own type (m2.md B4 and B12).
fn self_global(ctx: &mut Ctx, pi: TermId) -> Elab<GlobalId> {
    let Some(definition) = ctx.definition().copied() else {
        // A self name outside a definition cannot happen: `top.rs` is the only
        // caller that asks for `SelfAs::Definition`.
        return Err(ElabError::Core(CoreError::BadId));
    };
    if let Some(global) = definition.global {
        return Ok(global);
    }
    let global = ctx.declare_global(
        Some(definition.item),
        GlobalDecl {
            name: definition.name,
            ty: pi,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        },
    );
    ctx.set_definition_global(global);
    Ok(global)
}

// ---- the text of a signature ------------------------------------------------

/// Whether the name occurs in the text of an expression, with every binding
/// form of the language hiding it inside its own scope.
fn mentions(ast: &Ast, expr: ExprId, sym: Symbol, depth: u32) -> bool {
    if depth >= MAX_WALK {
        return false;
    }
    let next = depth.saturating_add(1);
    match *ast.expr(expr) {
        Expr::Name(name) => name.sym == sym,
        Expr::Path { base, .. } => mentions(ast, base, sym, next),
        Expr::Call { callee, args } => {
            mentions(ast, callee, sym, next)
                || ast
                    .args(args)
                    .iter()
                    .any(|arg| mentions(ast, arg.value, sym, next))
        }
        Expr::Tuple { elems } => ast
            .args(elems)
            .iter()
            .any(|arg| mentions(ast, arg.value, sym, next)),
        Expr::Binary { lhs, rhs, .. } => {
            mentions(ast, lhs, sym, next) || mentions(ast, rhs, sym, next)
        }
        Expr::Block { stmts } => statements(ast, ast.stmt_list(stmts), sym, next),
        Expr::Lambda { params, body } => {
            !binds_field_pats(ast, params, sym) && mentions(ast, body, sym, next)
        }
        Expr::Match(id) => {
            let Some(data) = ast.match_data(id) else {
                return false;
            };
            if mentions(ast, data.scrutinee, sym, next) {
                return true;
            }
            if let Some((name, motive)) = data.motive
                && name.sym != sym
                && mentions(ast, motive, sym, next)
            {
                return true;
            }
            ast.branches(data.branches)
                .iter()
                .any(|branch| branch_mentions(ast, branch, sym, next))
        }
        Expr::Function(id) => {
            let Some(data) = ast.function(id) else {
                return false;
            };
            if data.self_name.map(|name| name.sym) == Some(sym) {
                return false;
            }
            let binders = ast.binders(data.binders);
            for binder in binders {
                if mentions(ast, binder.ty, sym, next) {
                    return true;
                }
                if binder.name.sym == sym {
                    return false;
                }
            }
            mentions(ast, data.result, sym, next)
                || data
                    .decreases
                    .is_some_and(|measure| mentions(ast, measure, sym, next))
                || data.body.is_some_and(|body| mentions(ast, body, sym, next))
        }
        Expr::TupleType(id) => {
            let Some(data) = ast.tuple_type(id) else {
                return false;
            };
            if data.self_name.map(|name| name.sym) == Some(sym) {
                return false;
            }
            for binder in ast.binders(data.binders) {
                if mentions(ast, binder.ty, sym, next) {
                    return true;
                }
                if binder.name.sym == sym {
                    return false;
                }
            }
            false
        }
        Expr::TypeDef(id) => {
            let Some(data) = ast.type_def(id) else {
                return false;
            };
            if data.self_name.map(|name| name.sym) == Some(sym) {
                return false;
            }
            for binder in ast.binders(data.params.unwrap_or(Range::EMPTY)) {
                if mentions(ast, binder.ty, sym, next) {
                    return true;
                }
                if binder.name.sym == sym {
                    return false;
                }
            }
            ast.ctors(data.ctors)
                .iter()
                .any(|ctor| ctor_mentions(ast, ctor, sym, next))
        }
        Expr::Loop(id) => {
            let Some(data) = ast.loop_data(id) else {
                return false;
            };
            let mut hidden = data.name.sym == sym;
            for state in ast.loop_states(data.state) {
                if !hidden
                    && (state.ty.is_some_and(|ty| mentions(ast, ty, sym, next))
                        || state
                            .init
                            .is_some_and(|init| mentions(ast, init, sym, next)))
                {
                    return true;
                }
                if state.name.sym == sym {
                    hidden = true;
                }
            }
            if hidden {
                return false;
            }
            data.result
                .is_some_and(|result| mentions(ast, result, sym, next))
                || mentions(ast, data.body, sym, next)
        }
        Expr::Error | Expr::Type | Expr::Hole | Expr::Number(_) | Expr::Str(_) => false,
    }
}

/// The statements of a block, where a binding hides the name from there on.
fn statements(ast: &Ast, stmts: &[StmtId], sym: Symbol, depth: u32) -> bool {
    for stmt in stmts {
        match *ast.stmt(*stmt) {
            Stmt::Let {
                pat,
                ty,
                value,
                else_branches,
            } => {
                if ty.is_some_and(|ty| mentions(ast, ty, sym, depth))
                    || mentions(ast, value, sym, depth)
                {
                    return true;
                }
                if let Some(branches) = else_branches
                    && ast
                        .branches(branches)
                        .iter()
                        .any(|branch| branch_mentions(ast, branch, sym, depth))
                {
                    return true;
                }
                if binds(ast, pat, sym) {
                    return false;
                }
            }
            Stmt::Expr(value) if mentions(ast, value, sym, depth) => return true,
            _ => {}
        }
    }
    false
}

/// One branch: its pattern hides the names it binds from its body.
fn branch_mentions(ast: &Ast, branch: &Branch, sym: Symbol, depth: u32) -> bool {
    !binds(ast, branch.pat, sym) && mentions(ast, branch.body, sym, depth)
}

/// One constructor of a `type`: its fields and its result.
fn ctor_mentions(ast: &Ast, ctor: &CtorDecl, sym: Symbol, depth: u32) -> bool {
    for binder in ast.binders(ctor.fields.unwrap_or(Range::EMPTY)) {
        if mentions(ast, binder.ty, sym, depth) {
            return true;
        }
        if binder.name.sym == sym {
            return false;
        }
    }
    ctor.result
        .is_some_and(|result| mentions(ast, result, sym, depth))
}

/// Whether a pattern binds the name.
fn binds(ast: &Ast, pat: PatId, sym: Symbol) -> bool {
    match *ast.pat(pat) {
        // A bare name may be a constructor; taking it for a binding only
        // leaves a binder explicit, which is the safe side.
        Pat::Name(name) => name.sym == sym,
        Pat::Ctor { fields, .. } => binds_field_pats(ast, fields, sym),
        Pat::Tuple { fields } => binds_field_pats(ast, fields, sym),
        // A path rebinds a field of its base and binds no new name.
        Pat::Path { .. } | Pat::Wildcard | Pat::Error => false,
    }
}

/// Whether any field of a pattern, or any parameter of a lambda, binds the
/// name.
fn binds_field_pats(ast: &Ast, fields: Range<FieldPat>, sym: Symbol) -> bool {
    ast.field_pats(fields)
        .iter()
        .any(|field| binds(ast, field.pat, sym))
}
