//! `match`, and the machinery a pattern binding shares with it.
//!
//! The scrutinee, the motive, which
//! constructors fit, the branches in source order, the constructors with no
//! branch, and the tuple. [`run`] is that walk, and `pattern.rs` calls it with
//! one branch whose body is a callback.
//!
//! **What a branch stands under.** Its fields are `Bound` locals and what
//! index unification found is a stack of local definitions, both in
//! force while the body is elaborated and both gone when it ends, on the error
//! paths too. A metavariable made inside the branch is a function of the
//! fields and an equation postponed inside it keeps the definitions;
//! neither needs anything from here but that they stand while the body runs.
//!
//! **The motive.** It is the expected type, or an unknown made outside the
//! `match` when there is none (`lang.md` 2.6). A scrutinee that is not a path
//! is bound by a `Let` with no surface name, and the `Match` is on that
//! variable; its occurrences in the expected type are read as the motive's
//! binder where the abstracted type still checks. Resource checking relies on
//! the scrutinee being a path: the value is taken apart at the mark of the
//! path, and a catch-all names the same value and does not compute it again.

use std::rc::Rc;

use lus_core::check::typing::{Locals, type_of};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use lus_core::error::CoreError;
use lus_core::eval::{Unfolding, eval, force, force_at_with};
use lus_core::ids::{CtorId, GlobalId, Ix, Lvl, MetaId, Name, Origin, TermId, TypeConId};
use lus_core::index_unify::{Indices, unify_indices};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, BranchData, LetData, MatchData, Role, Term, Written};
use lus_core::value::{Closure, Env, Head, Lazy, Value};
use lus_core::zonk::has_unsolved_meta;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Span;
use lus_syntax::ast::{Branch, Expr, ExprId, FieldPat, Ident, Pat, PatId, Range, Step};

use crate::closest::closest;
use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::hoist;
use crate::hypotheses::Anonymous;
use crate::opened;
use crate::pattern;

/// How deep a chain of projections a scrutinee may be, and how deep the walk
/// that abstracts it goes. The parser stops far below this, so nothing real
/// reaches it.
const MAX_PATH: u32 = 256;

/// The body of the one branch of a binding, which is the rest of the block
/// and not an expression of the source.
pub(crate) type Body<'b> = &'b mut dyn FnMut(&mut Ctx) -> Elab<TermId>;

/// That body as it is handed down the walk. It is a reference to the slot and
/// not the body itself, so that each step can lend it on for as long as it
/// needs and no longer.
pub(crate) type Rest<'a, 'b> = &'a mut Option<Body<'b>>;

/// One branch as the source wrote it.
pub(crate) struct Case {
    /// What it matches.
    pub pat: PatId,
    /// What it gives. The one branch of a binding has none: its body is the
    /// rest of the block.
    pub body: Option<ExprId>,
}

/// What is taken apart: the term, its type, and where it is written.
pub(crate) struct Subject {
    /// The scrutinee, already elaborated.
    pub term: TermId,
    /// Its type.
    pub ty: Value,
    /// Where it is written. LUS2013 points here.
    pub origin: Origin,
    /// True when the scrutinee is a field of an outer pattern, taken apart by
    /// the pattern written on that field. A catch-all there is never LUS2026
    /// (`lang.md` 2.6).
    pub from_field: bool,
}

/// `match e { branches }` against the type its place asks for, which is the
/// motive.
pub fn check_match(
    ctx: &mut Ctx,
    expr: ExprId,
    scrutinee: ExprId,
    branches: Range<Branch>,
    expected: &Value,
) -> Elab<TermId> {
    let (term, _) = elaborate_match(ctx, expr, scrutinee, branches, Some(expected))?;
    Ok(term)
}

/// `match e { branches }` with no type to go by: the motive is a fresh
/// unknown.
pub fn infer_match(
    ctx: &mut Ctx,
    expr: ExprId,
    scrutinee: ExprId,
    branches: Range<Branch>,
) -> Elab<(TermId, Value)> {
    elaborate_match(ctx, expr, scrutinee, branches, None)
}

/// The two entry points are one walk; only the motive differs.
fn elaborate_match(
    ctx: &mut Ctx,
    expr: ExprId,
    scrutinee: ExprId,
    branches: Range<Branch>,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    // `Ctx::ast` borrows the session and not the context, so the tree stays
    // readable while the context is written.
    let Some(ast) = ctx.ast() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    // `match ref path` and `match mut path` lend the scrutinee (`lang.md`
    // 2.6 and 4.6), which the checker does not type yet.
    if let Expr::Ref(_) | Expr::Mut { .. } = ctx.expr(scrutinee) {
        return Err(ElabError::not_implemented(
            ctx.expr_loc(scrutinee),
            "a lent scrutinee, `match ref` or `match mut`",
            "ME1b",
        ));
    }
    let cases: Vec<Case> = ast
        .branches(branches)
        .iter()
        .map(|branch| Case {
            pat: branch.pat,
            body: Some(branch.body),
        })
        .collect();
    let at = ctx.origin_of_expr(expr);
    let origin = ctx.origin_of_expr(scrutinee);
    let (term, ty) = crate::expr::infer(ctx, scrutinee)?;
    let subject = Subject {
        term,
        ty,
        origin,
        from_field: false,
    };
    run(ctx, subject, &cases, at, expected, &mut None)
}

/// The walk from the scrutinee to the term. `expected` is the type the
/// place asks for, and `rest` the body of the one branch that has no
/// expression of its own.
pub(crate) fn run(
    ctx: &mut Ctx,
    subject: Subject,
    cases: &[Case],
    at: Origin,
    expected: Option<&Value>,
    rest: Rest<'_, '_>,
) -> Elab<(TermId, Value)> {
    let outer = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let made = walk(ctx, subject, cases, at, expected, rest);
    // Each branch pops its own, so this only says that nothing can leak past
    // an error path that a later branch may add.
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(outer);
    made
}

/// The scrutinee, the motive, and then the type it is taken apart at.
fn walk(
    ctx: &mut Ctx,
    subject: Subject,
    cases: &[Case],
    at: Origin,
    expected: Option<&Value>,
    rest: Rest<'_, '_>,
) -> Elab<(TermId, Value)> {
    // 1. The scrutinee. Its value and the type term are taken before the
    // binding, because both stand outside it.
    let env_outer = ctx.env().clone();
    let outer_value = ctx.eval(subject.term)?;
    let outer_ty = ctx.quote(&subject.ty)?;
    let bound = if is_path(ctx, subject.term, 0) {
        None
    } else {
        let name = ctx.no_name();
        Some(ctx.push_bound(None, name, subject.ty.clone(), None))
    };
    let scrutinee = match bound {
        Some(level) => {
            let Some(ix) = level.to_index(ctx.depth()) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            ctx.add(Term::Var(ix), subject.origin)
        }
        None => subject.term,
    };
    let inner_value = match bound {
        Some(level) => Value::var(level),
        None => outer_value.clone(),
    };
    // What the environment holds where the `Match` stands: the variable the
    // binding made, or nothing more than the caller had.
    let env_match = ctx.env().clone();
    // The same at run time, where the binding holds the scrutinee's value.
    let env_runtime = match bound {
        Some(_) => env_outer.push(outer_value.clone()),
        None => env_outer,
    };

    // 2. The motive, under one binder: the scrutinee. With no expected type
    // it is an unknown made before the binder, because it is no function of
    // it (`lang.md` 2.6).
    let motive_name = ctx.no_name();
    let result_ty = match expected {
        Some(value) => value.clone(),
        None => ctx.fresh_type_meta(at)?.1,
    };
    let before_motive = ctx.locals_len();
    ctx.push_bound(None, motive_name, subject.ty.clone(), None);
    let written = motive(ctx, &result_ty, bound.is_some().then_some(&outer_value));
    ctx.truncate_locals(before_motive);
    let (motive_term, unrefined) = written?;
    let result_ty = ctx.eval_in(&env_runtime.push(outer_value.clone()), motive_term)?;

    let shape = Shape {
        scrutinee,
        subject: &subject,
        bound,
        inner_value,
        outer_ty,
        env_match,
        motive_name,
        motive_term,
        unrefined,
    };
    let term = match ctx.force(&subject.ty)? {
        Value::TypeCon(type_con, args) => inductive(ctx, &shape, type_con, &args, cases, at, rest)?,
        Value::TupleTy(closure, _) => tuple(ctx, &shape, &closure, cases, at, rest)?,
        other => return Err(no_constructors(ctx, &other, subject.origin)),
    };
    let term = close_binding(ctx, &shape, term)?;
    Ok((term, result_ty))
}

/// The motive under its binder, which is the last local: the result type
/// written out, with the occurrences of `scrutinee` read as the binder when
/// it is given and the abstracted type still checks (`lang.md` 2.6). The flag
/// says that an abstraction was tried and did not check, so the expected type
/// keeps the scrutinee.
fn motive(ctx: &mut Ctx, result: &Value, scrutinee: Option<&Value>) -> Elab<(TermId, bool)> {
    let written = ctx.quote(result)?;
    let Some(target) = scrutinee else {
        return Ok((written, false));
    };
    let depth = ctx.depth();
    let target_term = quote(ctx.cx_mut(), depth, target, QuoteMode::Folded)?;
    let Some(key) = key_of(ctx, target_term) else {
        return Ok((written, false));
    };
    let (abstracted, changed) = abstract_in(ctx, written, key, target, 0)?;
    if !changed {
        return Ok((written, false));
    }
    if args_fit(ctx, abstracted, 0)? {
        Ok((abstracted, false))
    } else {
        Ok((written, true))
    }
}

/// What a term is headed by, which an occurrence of the scrutinee has to be
/// headed by too. It keeps the walk from comparing every subterm.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Key {
    /// A definition, an `extern` or an `axiom`.
    Global(GlobalId),
    /// A constructor.
    Ctor(CtorId),
    /// A type former.
    TypeCon(TypeConId),
    /// A local, by its index where the motive stands.
    Var(Ix),
    /// A projection of that field.
    Proj(u32),
}

/// The key of a term: the head of an application, or the term itself.
fn key_of(ctx: &Ctx, term: TermId) -> Option<Key> {
    match ctx.cx().store().term(term)? {
        Term::App(head, _) => key_of(ctx, head),
        Term::Global(global) => Some(Key::Global(global)),
        Term::Ctor(ctor) => Some(Key::Ctor(ctor)),
        Term::TypeCon(type_con) => Some(Key::TypeCon(type_con)),
        Term::Var(ix) => Some(Key::Var(ix)),
        Term::Proj(_, field, _) => Some(Key::Proj(field)),
        _ => None,
    }
}

/// `term` with every subterm that has the key and converts with `target`
/// replaced by the innermost variable, and whether anything was replaced.
/// The walk stays out of binders: what stands under one cannot be the
/// scrutinee, which is a value of the context outside them.
fn abstract_in(
    ctx: &mut Ctx,
    term: TermId,
    key: Key,
    target: &Value,
    rec: u32,
) -> Elab<(TermId, bool)> {
    if rec >= MAX_PATH {
        return Ok((term, false));
    }
    let next = rec.saturating_add(1);
    let Some(node) = ctx.cx().store().term(term) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
    if key_of(ctx, term) == Some(key) && is_scrutinee(ctx, term, target)? {
        return Ok((ctx.add(Term::Var(Ix(0)), origin), true));
    }
    match node {
        Term::App(head, args) => {
            let (head, mut changed) = abstract_in(ctx, head, key, target, next)?;
            let written = ctx.cx().store().terms(args).to_vec();
            let mut made = Vec::with_capacity(written.len());
            for arg in written {
                let (arg, one) = abstract_in(ctx, arg, key, target, next)?;
                changed |= one;
                made.push(arg);
            }
            if !changed {
                return Ok((term, false));
            }
            let range = ctx.cx_mut().store_mut().add_terms(&made);
            Ok((ctx.add(Term::App(head, range), origin), true))
        }
        Term::Proj(base, field, name) => {
            let (base, changed) = abstract_in(ctx, base, key, target, next)?;
            if !changed {
                return Ok((term, false));
            }
            Ok((ctx.add(Term::Proj(base, field, name), origin), true))
        }
        _ => Ok((term, false)),
    }
}

/// Whether a subterm of the motive is the scrutinee, by conversion. Nothing
/// unknown is solved by the question.
fn is_scrutinee(ctx: &mut Ctx, term: TermId, target: &Value) -> Elab<bool> {
    let value = ctx.eval(term)?;
    let at = ConvAt {
        depth: ctx.depth(),
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let mut levels = std::mem::replace(ctx.levels_mut(), LevelGraph::new());
    let answer = convert_at(
        ctx.cx_mut(),
        &mut levels,
        at,
        &value,
        target,
        &mut NoSolving,
        0,
    );
    *ctx.levels_mut() = levels;
    Ok(answer.is_ok_and(|conv| conv.is_equal()))
}

/// Whether every argument of every application outside a binder has the type
/// its parameter asks for: the check that the abstracted motive still types
/// (`lang.md` 2.6). An answer the checker cannot give counts as no.
fn args_fit(ctx: &mut Ctx, term: TermId, rec: u32) -> Elab<bool> {
    if rec >= MAX_PATH {
        return Ok(false);
    }
    let next = rec.saturating_add(1);
    let Some(Term::App(head, args)) = ctx.cx().store().term(term) else {
        return Ok(true);
    };
    let written = ctx.cx().store().terms(args).to_vec();
    if !args_fit(ctx, head, next)? {
        return Ok(false);
    }
    for arg in &written {
        if !args_fit(ctx, *arg, next)? {
            return Ok(false);
        }
    }
    let mut locals = ctx.scope_locals();
    let depth = ctx.depth();
    let mut levels = std::mem::replace(ctx.levels_mut(), LevelGraph::new());
    let answer = fits_its_binders(ctx, &mut levels, &mut locals, depth, head, &written);
    *ctx.levels_mut() = levels;
    Ok(answer.unwrap_or(false))
}

/// The arguments of one application against the binders of its head's type.
fn fits_its_binders(
    ctx: &mut Ctx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    depth: Lvl,
    head: TermId,
    args: &[TermId],
) -> Result<bool, CoreError> {
    let callee = type_of(ctx.cx_mut(), levels, locals, head)?;
    let Value::Pi(closure, _) = force(ctx.cx(), callee)? else {
        return Ok(false);
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if binders.len() != args.len() {
        return Ok(false);
    }
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let mut env = closure.env.clone();
    for (binder, arg) in binders.iter().zip(args) {
        let wanted = eval(ctx.cx(), &env, binder.ty)?;
        let found = type_of(ctx.cx_mut(), levels, locals, *arg)?;
        if !convert_at(ctx.cx_mut(), levels, at, &found, &wanted, &mut NoSolving, 0)?.is_equal() {
            return Ok(false);
        }
        let value = eval(ctx.cx(), locals.env(), *arg)?;
        env = env.push(value);
    }
    Ok(true)
}

/// What every step past the motive needs about the scrutinee and the motive.
struct Shape<'a> {
    /// The scrutinee as the `Match` carries it: always a path.
    scrutinee: TermId,
    /// The scrutinee as the caller gave it.
    subject: &'a Subject,
    /// The level of the binding the checker made, when it made one.
    bound: Option<Lvl>,
    /// The scrutinee as a value, where the `Match` stands.
    inner_value: Value,
    /// Its type, written out where the binding stands.
    outer_ty: TermId,
    /// The environment the `Match` stands in.
    env_match: Env,
    /// The name of the motive's binder.
    motive_name: Name,
    /// The motive, under that binder.
    motive_term: TermId,
    /// True when the expected type keeps the scrutinee because the abstracted
    /// type does not check (`lang.md` 2.6), which a mismatch in a branch says.
    unrefined: bool,
}

impl Shape<'_> {
    /// The level of the scrutinee when it is a variable nothing has defined
    /// yet, which is the one that learns what a branch says it is.
    fn variable(&self) -> Option<Lvl> {
        match &self.inner_value {
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() => Some(*level),
            _ => None,
        }
    }

    /// The type of one branch: the motive applied to the scrutinee as that
    /// branch knows it.
    fn expected(&self, ctx: &mut Ctx, known: &Value) -> Elab<Value> {
        ctx.eval_in(&self.env_match.push(known.clone()), self.motive_term)
    }
}

/// Wraps the `Match` in the binding the checker made for the scrutinee, when
/// it made one.
fn close_binding(ctx: &mut Ctx, shape: &Shape<'_>, term: TermId) -> Elab<TermId> {
    if shape.bound.is_none() {
        return Ok(term);
    }
    let name = ctx.no_name();
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name,
        ty: shape.outer_ty,
        written: Written::None,
        twin_of: None,
        value: shape.subject.term,
        body: term,
    });
    Ok(ctx.add(Term::Let(id), shape.subject.origin))
}

// ---- an inductive type ------------------------------------------------------

/// What one constructor of the matched type turned out to be.
enum Fit {
    /// Index unification says it fits, or stops at an equation no rule
    /// settles; either way it needs a branch (`lang.md` 2.6).
    Yes,
    /// It cannot fit. The two texts are the indices that clash, written out
    /// while the constructor's fields were still in scope.
    No(String, String),
}

/// Which branch, if any, has taken a constructor.
#[derive(Clone, Copy)]
enum Taken {
    /// None yet.
    Free,
    /// The branch at this place of the source.
    Branch(usize),
    /// A catch-all at this place of the source.
    CatchAll(usize),
}

/// Find the constructors that fit, the branches in source order, and
/// the ones that fit and have no branch.
fn inductive(
    ctx: &mut Ctx,
    shape: &Shape<'_>,
    type_con: TypeConId,
    applied: &[Value],
    cases: &[Case],
    at: Origin,
    rest: Rest<'_, '_>,
) -> Elab<TermId> {
    let Some(decl) = ctx.cx().signature().type_con(type_con).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let arity = ctx.cx().store().telescope_len(decl.params) as usize;
    if applied.len() < arity {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let params: Vec<Value> = applied.iter().take(arity).cloned().collect();
    let indices: Vec<Value> = applied.iter().skip(arity).cloned().collect();
    let ctors = decl.ctors.clone();

    // 3. Which constructors fit.
    let mut fits: Vec<Fit> = Vec::with_capacity(ctors.len());
    for ctor in &ctors {
        fits.push(probe(ctx, *ctor, &params, &indices, shape.subject.origin)?);
    }

    // 4. The branches, in source order.
    let mut taken: Vec<Taken> = vec![Taken::Free; ctors.len()];
    let mut default: Option<usize> = None;
    for (place, case) in cases.iter().enumerate() {
        let (pat, _) = without_as(ctx, case.pat);
        match kind(ctx, pat, type_con)? {
            Kind::Ctor(ctor) => {
                let Some(position) = ctors.iter().position(|found| *found == ctor) else {
                    return Err(ElabError::Core(CoreError::BadId));
                };
                if let Some(covered) = covered_by(&taken, position) {
                    return Err(unreachable(ctx, cases, case.pat, covered));
                }
                if let Some(Fit::No(left, right)) = fits.get(position) {
                    let (left, right) = (left.clone(), right.clone());
                    return Err(ruled_out(ctx, case.pat, left, right));
                }
                if let Some(slot) = taken.get_mut(position) {
                    *slot = Taken::Branch(place);
                }
            }
            Kind::CatchAll => {
                let free: Vec<usize> = (0..ctors.len())
                    .filter(|position| {
                        matches!(fits.get(*position), Some(Fit::Yes))
                            && covered_by(&taken, *position).is_none()
                    })
                    .collect();
                if free.is_empty() {
                    // A catch-all takes every constructor that fits and has no
                    // branch yet; with none left it can never be taken. With
                    // no earlier branch to blame, nothing fits at all.
                    return match last_branch(&taken) {
                        Some(covered) => Err(unreachable(ctx, cases, case.pat, covered)),
                        None => Err(nothing_fits(ctx, case.pat)),
                    };
                }
                // A catch-all of one constructor says less than the
                // constructor would, and a `_` on a field is never this error
                // (`lang.md` 2.6).
                if let [only] = free[..]
                    && !shape.subject.from_field
                    && let Some(ctor) = ctors.get(only).copied()
                {
                    return Err(one_constructor(ctx, case.pat, ctor));
                }
                for position in free {
                    if let Some(slot) = taken.get_mut(position) {
                        *slot = Taken::CatchAll(place);
                    }
                }
                default = Some(place);
            }
            Kind::Tuple => return Err(not_this_pattern(ctx, case.pat, "a tuple pattern")),
        }
    }

    // 5. A constructor that fits and has no branch.
    let missing: Vec<CtorId> = ctors
        .iter()
        .enumerate()
        .filter(|(position, _)| {
            matches!(fits.get(*position), Some(Fit::Yes))
                && matches!(taken.get(*position), Some(Taken::Free))
        })
        .map(|(_, ctor)| *ctor)
        .collect();
    if !missing.is_empty() {
        return Err(no_branch(ctx, &missing, at));
    }

    // The bodies are elaborated in source order, so that the first error of a
    // definition is the first one its author wrote (`lang.md` section 8).
    let mut made: Vec<(usize, BranchData)> = Vec::new();
    let mut default_body: Option<TermId> = None;
    for (place, case) in cases.iter().enumerate() {
        if default == Some(place) {
            default_body = Some(catch_all(ctx, shape, case, &mut *rest)?);
            continue;
        }
        let Some(position) = (0..ctors.len()).find(|position| {
            matches!(taken.get(*position), Some(Taken::Branch(found)) if *found == place)
        }) else {
            continue;
        };
        let Some(ctor) = ctors.get(position).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let data = branch(ctx, shape, ctor, &params, &indices, case, &mut *rest)?;
        made.push((position, data));
    }
    // The branches of the core term are in declaration order, whatever the
    // source order was.
    made.sort_by_key(|(position, _)| *position);
    let branches: Vec<BranchData> = made.into_iter().map(|(_, data)| data).collect();
    let range = ctx.cx_mut().store_mut().add_branches(&branches);
    let id = ctx.cx_mut().store_mut().add_match(MatchData {
        scrutinee: shape.scrutinee,
        type_con: Some(type_con),
        motive_name: shape.motive_name,
        motive: shape.motive_term,
        branches: range,
        default: default_body,
    });
    Ok(ctx.add(Term::Match(id), at))
}

/// The branch that covers a constructor, when one does.
fn covered_by(taken: &[Taken], position: usize) -> Option<usize> {
    match taken.get(position) {
        Some(Taken::Branch(place)) | Some(Taken::CatchAll(place)) => Some(*place),
        _ => None,
    }
}

/// The last branch of the source that covers any constructor, which is what a
/// catch-all with nothing left points back at.
fn last_branch(taken: &[Taken]) -> Option<usize> {
    taken
        .iter()
        .filter_map(|slot| match slot {
            Taken::Branch(place) | Taken::CatchAll(place) => Some(*place),
            Taken::Free => None,
        })
        .max()
}

/// Whether a constructor fits the indices of the scrutinee's type. Its fields
/// come into scope for the question and go away again;
/// the branch opens them once more, with the names the pattern gave.
fn probe(
    ctx: &mut Ctx,
    ctor: CtorId,
    params: &[Value],
    indices: &[Value],
    origin: Origin,
) -> Elab<Fit> {
    let here = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let made: Elab<_> = (|ctx: &mut Ctx| {
        let fields = open_declared(ctx, ctor, params)?;
        let answer = index_answer(ctx, ctor, params, &fields, indices, origin)?;
        // The two values mention the fields, which go out of scope below, so
        // they are written out here.
        Ok(match answer {
            Answer::Yes => Probed::Yes,
            Answer::No(left, right) => Probed::No(written(ctx, &left)?.0, written(ctx, &right)?.0),
            Answer::Open(left, right) => {
                let (left, one) = written(ctx, &left)?;
                let (right, other) = written(ctx, &right)?;
                Probed::Open(left, right, one.or(other))
            }
        })
    })(ctx);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(here);
    match made? {
        Probed::Yes => Ok(Fit::Yes),
        Probed::No(left, right) => Ok(Fit::No(left, right)),
        // What the checker cannot decide is the unknown, not the constructor.
        Probed::Open(left, right, Some(meta)) => {
            Err(cannot_infer_index(ctx, meta, left, right, origin))
        }
        // An equation no rule settles leaves the constructor in: its branch
        // is required, and the equation is what the branch knows
        // (`lang.md` 2.6).
        Probed::Open(_, _, None) => Ok(Fit::Yes),
    }
}

/// What the probe found, with the two values already written out, since they
/// mention fields that go out of scope as soon as the probe ends.
enum Probed {
    /// The constructor fits and needs a branch.
    Yes,
    /// It cannot fit: the two indices that clash.
    No(String, String),
    /// No rule settles it: the two sides of the equation, and the unsolved
    /// unknown one of them mentions, when there is one.
    Open(String, String, Option<MetaId>),
}

/// A value as an error shows it, and the first unsolved unknown it mentions.
///
/// `Ctx::show` forces first, so `add(a, b)` would come out as the `match` its
/// body unfolds to. Here the value is forced through solved metas and defined
/// variables only and quoted `Folded`, so an index reads as the program wrote
/// it. The unknown is read off that same term.
fn written(ctx: &mut Ctx, value: &Value) -> Elab<(String, Option<MetaId>)> {
    let depth = ctx.depth();
    let value = force_at_with(ctx.cx(), value.clone(), 0, Unfolding::No)?;
    let term = quote(ctx.cx_mut(), depth, &value, QuoteMode::Folded)?;
    let unknown = has_unsolved_meta(ctx.cx(), term);
    let names = ctx.names();
    Ok((ctx.print(term, &names), unknown))
}

/// The fields of a constructor as `Bound` locals with their declared names:
/// what the probe needs, before any pattern is read.
fn open_declared(ctx: &mut Ctx, ctor: CtorId, params: &[Value]) -> Elab<Vec<Value>> {
    let binders = field_binders(ctx, ctor)?;
    let mut env = Env::empty().extend(params.iter().cloned());
    let mut values = Vec::with_capacity(binders.len());
    for binder in &binders {
        let ty = ctx.eval_in(&env, binder.ty)?;
        let level = ctx.push_bound(None, binder.name, ty, Some(binder.mark_shim()));
        let value = Value::var(level);
        env = env.push(value.clone());
        values.push(value);
    }
    Ok(values)
}

/// The binders of a constructor's fields, under the parameters of its type.
fn field_binders(ctx: &Ctx, ctor: CtorId) -> Elab<Vec<Binder>> {
    let Some(decl) = ctx.cx().signature().ctor(ctor) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(binders) = ctx.cx().store().telescope(decl.fields) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    Ok(binders.to_vec())
}

/// What index unification answered for a branch.
enum Answer {
    /// Every equation held, and what it solved is in force.
    Yes,
    /// Two indices clash.
    No(Value, Value),
    /// An equation no rule settles. What the equations before it solved is in
    /// force; this one and the ones after it are not.
    Open(Value, Value),
}

/// Index unification between the constructor's result indices, under its
/// fields, and the indices of the scrutinee's type.
///
/// The equations are taken one at a time, left to right, so that the ones
/// before an open equation stay solved (`lang.md` 2.6). Every definition made
/// here is the caller's to pop.
fn index_answer(
    ctx: &mut Ctx,
    ctor: CtorId,
    params: &[Value],
    fields: &[Value],
    indices: &[Value],
    origin: Origin,
) -> Elab<Answer> {
    let Some(decl) = ctx.cx().signature().ctor(ctor) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let written = ctx.cx().store().terms(decl.result_indices).to_vec();
    if written.len() != indices.len() {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let env = Env::empty()
        .extend(params.iter().cloned())
        .extend(fields.iter().cloned());
    for (term, index) in written.iter().zip(indices.iter()) {
        let equation = (ctx.eval_in(&env, *term)?, index.clone());
        match unify_in(ctx, origin, &[equation])? {
            Indices::Yes(_) => {}
            Indices::No { left, right } => return Ok(Answer::No(left, right)),
            Indices::Open { left, right } => return Ok(Answer::Open(left, right)),
        }
    }
    Ok(Answer::Yes)
}

/// Index unification needs the terms and the universe levels at once, and
/// `Ctx` lends them one at a time. The graph is taken out and put back with
/// nothing in between that can return, so no edge is lost.
fn unify_in(ctx: &mut Ctx, origin: Origin, equations: &[(Value, Value)]) -> Elab<Indices> {
    let depth = ctx.depth();
    let mut levels = std::mem::replace(ctx.levels_mut(), LevelGraph::new());
    let answer = unify_indices(ctx.cx_mut(), &mut levels, depth, origin, equations);
    *ctx.levels_mut() = levels;
    Ok(answer?)
}

// ---- one branch -------------------------------------------------------------

/// One branch of a constructor: its fields, what index unification teaches,
/// the definition of the scrutinee, and the body. Every local and every
/// definition it pushed is gone when it returns, whatever the answer.
fn branch(
    ctx: &mut Ctx,
    shape: &Shape<'_>,
    ctor: CtorId,
    params: &[Value],
    indices: &[Value],
    case: &Case,
    rest: Rest<'_, '_>,
) -> Elab<BranchData> {
    let here = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let made: Elab<_> = (|ctx: &mut Ctx| {
        let (pat, as_name) = without_as(ctx, case.pat);
        let binders = field_binders(ctx, ctor)?;
        let pats = fields_of(ctx, pat);
        if let Pat::Ctor { name, parens, .. } = ctx.pat(pat)
            && parens
            && pats.is_empty()
            && binders.iter().all(|binder| !must_be_written(binder))
        {
            return Err(write_bare(ctx, pat, name));
        }
        let env = Env::empty().extend(params.iter().cloned());
        let opened = open_fields(ctx, &binders, env, &pats, pat, Shown::Ctor(ctor))?;
        let answer = index_answer(
            ctx,
            ctor,
            params,
            &opened.values,
            indices,
            shape.subject.origin,
        )?;
        let mut whole = Vec::with_capacity(params.len().saturating_add(opened.values.len()));
        whole.extend(params.iter().cloned());
        whole.extend(opened.values.iter().cloned());
        let applied = Value::Ctor(ctor, whole.into());
        let known = match answer {
            Answer::Yes => define_scrutinee(ctx, shape, applied.clone()),
            // The probe asked the same question, and its answer was that the
            // constructor fits.
            Answer::No(..) => return Err(ElabError::Core(CoreError::Malformed)),
            // A branch whose unification stopped does not refine the
            // scrutinee to its constructor (`lang.md` 2.6).
            Answer::Open(..) => shape.inner_value.clone(),
        };
        let expected = shape.expected(ctx, &known)?;
        let named = match as_name {
            Some(name) => Some(bind_as(ctx, name, &shape.subject.ty, &applied)?),
            None => None,
        };
        let body = open_nested(ctx, &opened.nested, &expected, &mut |ctx| {
            body_of(ctx, shape, case, &expected, &mut *rest)
        })?;
        let body = close_as(ctx, named, body);
        Ok((opened.names, body))
    })(ctx);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(here);
    let (names, body) = made?;
    let names = ctx.cx_mut().store_mut().add_names(&names);
    let hypotheses = ctx.cx_mut().store_mut().add_telescope(&[]);
    Ok(BranchData {
        ctor: Some(ctor),
        names,
        hypotheses,
        body,
    })
}

/// A `Bound` scrutinee that nothing has defined learns what this branch says
/// it is, and the branch reads it through its own variable. One
/// that is not a variable is the value itself.
fn define_scrutinee(ctx: &mut Ctx, shape: &Shape<'_>, applied: Value) -> Value {
    let Some(level) = shape.variable() else {
        return applied;
    };
    if ctx.cx().def(level).is_none() {
        ctx.cx_mut().push_def(level, applied);
    }
    Value::var(level)
}

/// The name of `pattern as name`, bound to the whole value the pattern took
/// apart (`lang.md` 2.6): what the core `Let` needs, written where it stands.
struct Named {
    /// The name.
    name: Name,
    /// Its type, written out.
    ty: TermId,
    /// Its value: the constructor applied to the fields, or the scrutinee.
    value: TermId,
    /// Where `as` is written.
    origin: Origin,
}

/// Brings the name of an `as` into scope as a transparent binding of `whole`.
/// Its uses are uses of every field the value holds, which is what makes a
/// field used both through the name and by itself used twice.
fn bind_as(ctx: &mut Ctx, name: Ident, ty: &Value, whole: &Value) -> Elab<Named> {
    let ty_term = ctx.quote(ty)?;
    let depth = ctx.depth();
    let value = quote(ctx.cx_mut(), depth, whole, QuoteMode::Folded)?;
    let text = ctx.name(name.sym);
    ctx.push_defined(Some(name.sym), text, ty.clone(), whole.clone());
    let origin = ctx.origin_of_span(name.span);
    Ok(Named {
        name: text,
        ty: ty_term,
        value,
        origin,
    })
}

/// The `Let` of an `as` around the body, when there was one.
fn close_as(ctx: &mut Ctx, named: Option<Named>, body: TermId) -> TermId {
    let Some(named) = named else {
        return body;
    };
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: named.name,
        ty: named.ty,
        written: Written::None,
        twin_of: None,
        value: named.value,
        body,
    });
    ctx.add(Term::Let(id), named.origin)
}

/// The body of a branch: the expression the source wrote, or the rest of the
/// block that a binding gives. A mismatch in a branch whose expected type
/// kept the scrutinee says so (`lang.md` 2.6).
fn body_of(
    ctx: &mut Ctx,
    shape: &Shape<'_>,
    case: &Case,
    expected: &Value,
    rest: Rest<'_, '_>,
) -> Elab<TermId> {
    let made = match case.body {
        Some(expr) => {
            // The body of a branch is a hoist point. A body that is a block is
            // a hoist point at each of its statements, and `hoist` stops at
            // the nearer point, so wrapping it again finds nothing.
            let mut body = |ctx: &mut Ctx| check(ctx, expr, expected);
            hoist::point(ctx, &[expr], None, Some(expected), &mut body)
        }
        None => match rest {
            Some(run) => run(ctx),
            // Only a binding leaves the body out, and a binding always gives
            // one.
            None => Err(ElabError::Core(CoreError::BadId)),
        },
    };
    match made {
        Err(error @ ElabError::Mismatch(_)) if shape.unrefined => {
            Err(kept_the_scrutinee(ctx, shape, error))
        }
        other => other,
    }
}

/// LUS2001 in a branch whose expected type kept the scrutinee, with a note
/// that names it: the entry of the context that stayed unrefined.
fn kept_the_scrutinee(ctx: &mut Ctx, shape: &Shape<'_>, error: ElabError) -> ElabError {
    let loc = ctx.loc(shape.subject.origin);
    let Some(diagnostic) = ctx.diagnostic(&error, loc) else {
        return error;
    };
    ElabError::of(diagnostic.with_note(
        loc,
        "the expected type keeps this scrutinee: read as the constructor of the branch, it does \
         not check, so it is not refined",
    ))
}

/// A field whose pattern is not a name is taken apart by a nested match on a
/// fresh variable, around the branch body.
struct Nested {
    /// The level of the variable the field was bound to. It is a level and
    /// not an index because each nested match stands inside the one before
    /// it, so the same variable has a different index in each.
    level: Lvl,
    /// Its type.
    ty: Value,
    /// The pattern that takes it apart.
    pat: PatId,
}

/// Wraps the body in one nested match for each field that asked for one.
///
/// The variable of a field is written out here and not where the fields were
/// pushed: the nested matches open one inside the next, each with binders of
/// its own, so an index taken once would be stale by the second one.
fn open_nested(
    ctx: &mut Ctx,
    nested: &[Nested],
    expected: &Value,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let Some((first, later)) = nested.split_first() else {
        return body(ctx);
    };
    let origin = ctx.origin_of_pat(first.pat);
    let Some(ix) = first.level.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let term = ctx.add(Term::Var(ix), origin);
    let mut inner = |ctx: &mut Ctx| open_nested(ctx, later, expected, body);
    pattern::bind_field(ctx, term, &first.ty, first.pat, expected, &mut inner)
}

/// The catch-all: elaborated once, with its name a transparent binding equal
/// to the scrutinee and no equation.
///
/// `default` stands under no binder of its own, so the name is a
/// `Let` around the body whose value is the scrutinee. The scrutinee is a
/// path, so nothing is computed a second time.
fn catch_all(ctx: &mut Ctx, shape: &Shape<'_>, case: &Case, rest: Rest<'_, '_>) -> Elab<TermId> {
    let here = ctx.locals_len();
    let made: Elab<_> = (|ctx: &mut Ctx| {
        let (pat, as_name) = without_as(ctx, case.pat);
        let ty = ctx.quote(&shape.subject.ty)?;
        let name = match ctx.pat(pat) {
            Pat::Name(found) => {
                let name = ctx.name(found.sym);
                ctx.push_defined(
                    Some(found.sym),
                    name,
                    shape.subject.ty.clone(),
                    shape.inner_value.clone(),
                );
                Some(name)
            }
            // A path binds the value to a variable with no name of the source
            // and makes that variable the field it names (`lang.md` 2.10).
            Pat::Path { .. } => {
                let name = ctx.no_name();
                let level = ctx.push_defined(
                    None,
                    name,
                    shape.subject.ty.clone(),
                    shape.inner_value.clone(),
                );
                opened::bind_path(ctx, pat, level)?;
                Some(name)
            }
            _ => None,
        };
        // `_ as name` and `other as name` name the scrutinee as it is.
        let named = match as_name {
            Some(found) => Some(bind_as(ctx, found, &shape.subject.ty, &shape.inner_value)?),
            None => None,
        };
        let known = shape.inner_value.clone();
        let expected = shape.expected(ctx, &known)?;
        let body = body_of(ctx, shape, case, &expected, rest)?;
        Ok((name, ty, close_as(ctx, named, body)))
    })(ctx);
    ctx.truncate_locals(here);
    let (name, ty, body) = made?;
    let Some(name) = name else {
        return Ok(body);
    };
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name,
        ty,
        written: Written::None,
        twin_of: None,
        value: shape.scrutinee,
        body,
    });
    let origin = ctx.origin_of_pat(case.pat);
    Ok(ctx.add(Term::Let(id), origin))
}

// ---- a tuple ----------------------------------------------------------------

/// One branch has a pattern that is a tuple of the right length, or a
/// catch-all.
fn tuple(
    ctx: &mut Ctx,
    shape: &Shape<'_>,
    closure: &Closure,
    cases: &[Case],
    at: Origin,
    rest: Rest<'_, '_>,
) -> Elab<TermId> {
    let Some(case) = cases.first() else {
        return Err(no_branch_for_tuple(ctx, at));
    };
    if let Some(second) = cases.get(1) {
        return Err(unreachable(ctx, cases, second.pat, 0));
    }
    let binders = match ctx.cx().store().telescope(closure.telescope) {
        Some(found) => found.to_vec(),
        None => return Err(ElabError::Core(CoreError::BadId)),
    };
    let (pat, _) = without_as(ctx, case.pat);
    let (branches, default) = match ctx.pat(pat) {
        // A catch-all takes the tuple as it is and binds no field, and a path
        // rebinds a field of another record with it (`lang.md` 2.10).
        Pat::Wildcard | Pat::Name(_) | Pat::Path { .. } => {
            (Vec::new(), Some(catch_all(ctx, shape, case, &mut *rest)?))
        }
        Pat::Tuple(fields) => {
            let made = tuple_branch(ctx, shape, closure, &binders, case, fields, &mut *rest)?;
            (vec![made], None)
        }
        Pat::Ctor { name, .. } => return Err(no_constructor_of_a_tuple(ctx, name)),
        Pat::As { .. } => return Err(as_on_as(ctx, pat)),
        Pat::Error => {
            let origin = ctx.origin_of_pat(pat);
            let loc = ctx.loc(origin);
            return Err(ElabError::not_built_yet(loc, "this pattern"));
        }
    };
    let range = ctx.cx_mut().store_mut().add_branches(&branches);
    let id = ctx.cx_mut().store_mut().add_match(MatchData {
        scrutinee: shape.scrutinee,
        type_con: None,
        motive_name: shape.motive_name,
        motive: shape.motive_term,
        branches: range,
        default,
    });
    Ok(ctx.add(Term::Match(id), at))
}

/// The one branch of a tuple: every field becomes a `Bound` local, and a
/// `Bound` scrutinee with no definition learns that it is the tuple of them.
fn tuple_branch(
    ctx: &mut Ctx,
    shape: &Shape<'_>,
    closure: &Closure,
    binders: &[Binder],
    case: &Case,
    pats: Range<FieldPat>,
    rest: Rest<'_, '_>,
) -> Elab<BranchData> {
    let here = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let made: Elab<_> = (|ctx: &mut Ctx| {
        let (pat, as_name) = without_as(ctx, case.pat);
        let written = ctx
            .ast()
            .map_or(Vec::new(), |ast| ast.field_pats(pats).to_vec());
        let opened = open_fields(
            ctx,
            binders,
            closure.env.clone(),
            &written,
            pat,
            Shown::Tuple,
        )?;
        let ty = shape.subject.ty.clone();
        let fields: Rc<[Value]> = opened.values.clone().into();
        let applied = Value::Tuple(Lazy::ready(ty), fields);
        let known = define_scrutinee(ctx, shape, applied.clone());
        let expected = shape.expected(ctx, &known)?;
        let named = match as_name {
            Some(name) => Some(bind_as(ctx, name, &shape.subject.ty, &applied)?),
            None => None,
        };
        let body = open_nested(ctx, &opened.nested, &expected, &mut |ctx| {
            body_of(ctx, shape, case, &expected, &mut *rest)
        })?;
        Ok((opened.names, close_as(ctx, named, body)))
    })(ctx);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(here);
    let (names, body) = made?;
    let names = ctx.cx_mut().store_mut().add_names(&names);
    let hypotheses = ctx.cx_mut().store_mut().add_telescope(&[]);
    Ok(BranchData {
        ctor: None,
        names,
        hypotheses,
        body,
    })
}

// ---- patterns ---------------------------------------------------------------

/// What a whole branch matches. The field patterns are read again from the
/// pattern where they are needed, so none rides along here.
enum Kind {
    /// A constructor of the matched type.
    Ctor(CtorId),
    /// A bare name, a path or `_`: it takes the scrutinee as it is
    /// (`lang.md` 2.6).
    CatchAll,
    /// A tuple pattern.
    Tuple,
}

/// The pattern an `as` stands on, and the name it gives the whole value. A
/// pattern with no `as` is its own.
fn without_as(ctx: &Ctx, pat: PatId) -> (PatId, Option<Ident>) {
    match ctx.pat(pat) {
        Pat::As { pat: inner, name } => (inner, Some(name)),
        _ => (pat, None),
    }
}

/// What a branch of a `match` on an inductive type matches.
fn kind(ctx: &mut Ctx, pat: PatId, type_con: TypeConId) -> Elab<Kind> {
    match ctx.pat(pat) {
        Pat::Wildcard => Ok(Kind::CatchAll),
        // A bare name is a variable and never a constructor, which is
        // written `.Name`; a variable as a whole branch is a catch-all
        // (`lang.md` 2.6).
        Pat::Name(_) => Ok(Kind::CatchAll),
        Pat::Ctor { name, .. } => match visible_ctor(ctx, type_con, name) {
            Some(ctor) => Ok(Kind::Ctor(ctor)),
            None => Err(no_such_constructor(ctx, type_con, name)),
        },
        Pat::Tuple(_) => Ok(Kind::Tuple),
        Pat::As { .. } => Err(as_on_as(ctx, pat)),
        // A path takes the whole value, as a variable does, and rebinds a
        // field of another record with it (`lang.md` 2.10).
        Pat::Path { .. } => Ok(Kind::CatchAll),
        Pat::Error => {
            let origin = ctx.origin_of_pat(pat);
            let loc = ctx.loc(origin);
            Err(ElabError::not_built_yet(
                loc,
                "a pattern the parser could not read",
            ))
        }
    }
}

/// LUS2020: `as` on a pattern that already has one. One `as` stands on a
/// pattern (`lang.md` 2.6).
fn as_on_as(ctx: &mut Ctx, pat: PatId) -> ElabError {
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    ElabError::of(
        Diagnostic::new(
            codes::ENTRY_NOT_WRITTEN_AS_ASKED,
            loc,
            "one `as` stands on a pattern: name the value once",
        )
        .with_data("rule", Data::str("one `as` on a pattern")),
    )
}

/// The constructor of that name of that type, when it is visible here
/// (`lang.md` 2.9).
fn visible_ctor(ctx: &Ctx, type_con: TypeConId, name: Ident) -> Option<CtorId> {
    let ctor = ctx.ctor_of(type_con, name.sym)?;
    if ctx.ctor_is_visible(type_con, ctor) {
        Some(ctor)
    } else {
        None
    }
}

/// The field patterns of a branch, which a bare constructor name has none of.
fn fields_of(ctx: &Ctx, pat: PatId) -> Vec<FieldPat> {
    let range = match ctx.pat(pat) {
        Pat::Ctor { fields, .. } | Pat::Tuple(fields) => fields,
        _ => Range::EMPTY,
    };
    ctx.ast()
        .map_or(Vec::new(), |ast| ast.field_pats(range).to_vec())
}

/// What the fields of one branch turned out to be.
struct Opened {
    /// One value for each binder, in declaration order.
    values: Vec<Value>,
    /// The name each one takes in the core term.
    names: Vec<Name>,
    /// The fields whose pattern goes on into a nested match.
    nested: Vec<Nested>,
}

/// What the entries of a pattern belong to, for the messages.
#[derive(Clone, Copy)]
enum Shown {
    /// A constructor.
    Ctor(CtorId),
    /// A tuple.
    Tuple,
}

/// Brings the fields of a constructor or of a tuple into scope as `Bound`
/// locals, matched to the telescope by [`match_fields`]. A field the pattern
/// leaves out is still bound, to a local no name of the source reaches: it
/// stays in the value (`lang.md` 2.6).
fn open_fields(
    ctx: &mut Ctx,
    binders: &[Binder],
    outer: Env,
    written: &[FieldPat],
    pat: PatId,
    shown: Shown,
) -> Elab<Opened> {
    let slots = match_fields(ctx, binders, written, pat, shown)?;
    let mut env = outer;
    let mut values = Vec::with_capacity(binders.len());
    let mut names = Vec::with_capacity(binders.len());
    let mut nested: Vec<Nested> = Vec::new();
    let mut rebinds: Vec<(PatId, Lvl)> = Vec::new();
    for (at, binder) in binders.iter().enumerate() {
        let ty = ctx.eval_in(&env, binder.ty)?;
        let found = slots.get(at).copied().flatten();
        let bound = match found {
            Some(pat) => field_name(ctx, pat),
            None => BoundAs::Variable(None, ctx.no_name()),
        };
        let (sym, name) = match bound {
            BoundAs::Variable(sym, name) => (sym, name),
            BoundAs::Rebind(_) | BoundAs::Nested(_) => (None, ctx.no_name()),
        };
        let level = ctx.push_bound(sym, name, ty.clone(), Some(binder.mark_shim()));
        // A field matched with `_` or left out is still a fact a hole reads
        // (`lang.md` 3.1), named by where the pattern is.
        if let BoundAs::Variable(None, _) = &bound {
            let at = ctx.origin_of_pat(found.unwrap_or(pat));
            let at = ctx.loc(at);
            ctx.set_anonymous(Anonymous::Pattern {
                field: binder.name,
                at,
                left_out: found.is_none(),
            });
        }
        let value = Value::var(level);
        env = env.push(value.clone());
        values.push(value);
        names.push(name);
        match bound {
            BoundAs::Nested(inner) => {
                // The level, not an index: `open_nested` writes the variable
                // out where that nested match stands, which is inside the ones
                // before it and so at a depth of its own.
                nested.push(Nested {
                    level,
                    ty,
                    pat: inner,
                });
            }
            BoundAs::Rebind(inner) => rebinds.push((inner, level)),
            BoundAs::Variable(..) => {}
        }
    }
    // The record of a path opens once every field is bound, so a path reaches
    // the variable the pattern gave that name and not an outer one.
    for (pat, level) in rebinds {
        opened::bind_path(ctx, pat, level)?;
    }
    Ok(Opened {
        values,
        names,
        nested,
    })
}

/// How one field of a pattern binds.
enum BoundAs {
    /// A plain variable, with the name the source gave it.
    Variable(Option<lus_syntax::intern::Symbol>, Name),
    /// A path: a fresh variable with no name of the source, which becomes the
    /// field the path names (`lang.md` 2.10).
    Rebind(PatId),
    /// Anything else: a fresh variable and a nested match around the body.
    Nested(PatId),
}

/// What a field pattern does: a bare name binds the field, `_` binds it to a
/// local no name reaches, and any other pattern but a path takes it apart
/// (`lang.md` 2.6).
fn field_name(ctx: &mut Ctx, pat: PatId) -> BoundAs {
    match ctx.pat(pat) {
        Pat::Wildcard => BoundAs::Variable(None, ctx.no_name()),
        Pat::Name(name) => {
            let text = ctx.name(name.sym);
            BoundAs::Variable(Some(name.sym), text)
        }
        Pat::Path { .. } => BoundAs::Rebind(pat),
        _ => BoundAs::Nested(pat),
    }
}

/// Whether a binder is one a pattern has to write: a positional field of an
/// erased value.
fn must_be_written(binder: &Binder) -> bool {
    binder.role == Role::Positional
}

/// Whether a field is taken by its name in a pattern: a runtime field, and an
/// implicit or defaulted one.
fn by_name(binder: &Binder) -> bool {
    binder.role != Role::Positional
}

/// Matches the entries of a pattern to the fields of a telescope, by the
/// roles of the fields (`lang.md` 2.6): the pattern that each field takes,
/// or `None` for a field left out.
///
/// On a runtime value every entry names its field, `name = pattern` or the
/// bare `name`; the named fields come first and the implicit ones after, each
/// in the order of the declaration, and any may be left out. On an erased
/// value the positional fields take a pattern each, in order, and an implicit
/// one is left out or written `name = pattern` after them.
fn match_fields(
    ctx: &mut Ctx,
    binders: &[Binder],
    written: &[FieldPat],
    pat: PatId,
    shown: Shown,
) -> Elab<Vec<Option<PatId>>> {
    let alone = written.len() == 1 && matches!(ctx.pat(pat), Pat::Tuple(_));
    // A value of a runtime type names its fields; an erased one takes them by
    // position (`lang.md` 2.6).
    let runtime = binders.iter().any(|binder| binder.role == Role::Named);
    let mut slots: Vec<Option<PatId>> = vec![None; binders.len()];
    let mut positional = binders
        .iter()
        .enumerate()
        .filter(|(_, binder)| must_be_written(binder))
        .map(|(at, _)| at);
    let wanted = binders
        .iter()
        .filter(|binder| must_be_written(binder))
        .count();
    let mut plain = 0usize;
    // The last field an entry took, to check the order.
    let mut last: Option<usize> = None;
    for field in written {
        let entry = match (field.name, ctx.pat(field.pat)) {
            (Some(label), _) => Some((label, field.pat)),
            // The bare `name` is the pun on the field of that name.
            (None, Pat::Name(name)) if runtime => Some((name, field.pat)),
            (None, _) if runtime => return Err(needs_a_name(ctx, field.pat)),
            (None, _) => None,
        };
        let Some((label, inner)) = entry else {
            // An entry with no name takes the next positional field.
            plain = plain.saturating_add(1);
            if let Some(at) = last
                && binders.get(at).is_some_and(by_name)
            {
                return Err(positional_after_name(ctx, field.pat, binders, at));
            }
            // With no positional field left the entry is one too many,
            // which the count below reports.
            if let Some(at) = positional.next() {
                if let Some(slot) = slots.get_mut(at) {
                    *slot = Some(field.pat);
                }
                last = Some(at);
            }
            continue;
        };
        let text = ctx.name(label.sym);
        let Some(at) = binders.iter().position(|binder| binder.name == text) else {
            return Err(no_field(ctx, label, binders, shown));
        };
        let Some(binder) = binders.get(at) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        if !by_name(binder) {
            return Err(by_position(ctx, label, shown));
        }
        if slots.get(at).copied().flatten().is_some() {
            return Err(given_twice(ctx, label));
        }
        if let Pat::Wildcard = ctx.pat(inner) {
            return Err(leave_it_out(ctx, label, field.pat));
        }
        // On a runtime value the bare `name` binds a named field, and an
        // implicit field takes `name = pattern` (`lang.md` 2.6).
        let named = binder.role == Role::Named;
        if field.name.is_none() && !named {
            return Err(write_it_out(ctx, label));
        }
        if field.name.is_some()
            && named
            && let Pat::Name(bound) = ctx.pat(inner)
            && bound.sym == label.sym
            && !alone
        {
            return Err(write_the_name(ctx, label, bound));
        }
        if let Some(before) = last
            && out_of_order(binders, before, at)
        {
            return Err(comes_before(ctx, label, binders, before, at));
        }
        if let Some(slot) = slots.get_mut(at) {
            *slot = Some(inner);
        }
        last = Some(at);
    }
    if plain != wanted {
        return Err(wrong_count(ctx, pat, binders, plain, shown));
    }
    Ok(slots)
}

/// Whether the field at `at` may not come after the one at `before`: the
/// runtime fields come first and the implicit ones after, each group in the
/// order of the declaration (`lang.md` 2.6).
fn out_of_order(binders: &[Binder], before: usize, at: usize) -> bool {
    let group = |at: usize| match binders.get(at).map(|binder| binder.role) {
        Some(Role::Named) => 0,
        Some(Role::Positional) => 0,
        _ => 1,
    };
    (group(at), at) < (group(before), before)
}

// ---- what a scrutinee looks like --------------------------------------------

/// Whether a term is a variable, a top-level name, or a path on one, which is
/// what a `Match` may take apart. `path.rs` asks the same question of the base
/// of a `Proj`, and the two answers agree.
fn is_path(ctx: &Ctx, term: TermId, depth: u32) -> bool {
    if depth >= MAX_PATH {
        return false;
    }
    match ctx.cx().store().term(term) {
        Some(Term::Var(_) | Term::Global(_)) => true,
        Some(Term::Proj(base, ..)) => is_path(ctx, base, depth.saturating_add(1)),
        _ => false,
    }
}

// ---- the errors -------------------------------------------------------------

/// LUS2013: the type of the scrutinee has no constructors to look at.
fn no_constructors(ctx: &mut Ctx, ty: &Value, origin: Origin) -> ElabError {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    let loc = ctx.loc(origin);
    let declared = match ty {
        Value::Rigid(Head::Global(global), _) => {
            ctx.cx()
                .signature()
                .global(*global)
                .and_then(|decl| match decl.kind {
                    GlobalKind::Extern => Some("extern"),
                    GlobalKind::Def => None,
                })
        }
        _ => None,
    };
    let mut diagnostic = match declared {
        Some(word) => Diagnostic::new(
            codes::MATCH_WITHOUT_CONSTRUCTORS,
            loc,
            format!("`{text}` is declared with `{word}`, so there is nothing to look at"),
        )
        .with_data("declared", Data::str(word)),
        None => Diagnostic::new(
            codes::MATCH_WITHOUT_CONSTRUCTORS,
            loc,
            format!("this is {}, so there is nothing to look at", what_it_is(ty)),
        )
        .with_data("what", Data::str(what_it_is(ty))),
    };
    diagnostic = diagnostic.with_data("type", Data::str(text));
    ElabError::of(diagnostic)
}

/// What a value that is no inductive type and no tuple type is, in words
/// (`lang.md` section 8).
fn what_it_is(ty: &Value) -> &'static str {
    match ty {
        Value::Pi(_, _) => "a function type",
        Value::Sort(..) => "`Type`",
        Value::Lam(_) => "a function",
        Value::Flex(_, _) => "a type the checker has not worked out yet",
        Value::Ctor(_, _) | Value::Nat(_) | Value::U64(_) | Value::Str(_) => "no type at all",
        _ => "not a type with constructors",
    }
}

/// LUS2002: index unification met an unknown, so what it cannot decide is
/// that unknown and not the constructor.
///
/// It stands at the scrutinee, and the two indices are the equation that
/// waits on the unknown.
fn cannot_infer_index(
    ctx: &mut Ctx,
    meta: MetaId,
    left: String,
    right: String,
    origin: Origin,
) -> ElabError {
    let loc = ctx.loc(origin);
    let ty = ctx.cx().metas().ty(meta).cloned();
    let text = match ty {
        Some(ty) => ctx.show(&ty, &[]),
        None => "?".to_string(),
    };
    let equation = format!("`{left}` = `{right}`");
    ElabError::of(
        Diagnostic::new(
            codes::CANNOT_INFER,
            loc,
            format!(
                "the checker cannot work out `?{}`, so it cannot tell which constructors fit \
                 here",
                meta.index()
            ),
        )
        .with_data("type", Data::str(text))
        .with_data("unknown", Data::str(format!("?{}", meta.index())))
        .with_data("waiting", Data::List(vec![Data::Str(equation)])),
    )
}

/// LUS2014: constructors that fit the scrutinee and that no branch takes.
fn no_branch(ctx: &mut Ctx, missing: &[CtorId], at: Origin) -> ElabError {
    let names: Vec<String> = missing.iter().map(|ctor| ctor_text(ctx, *ctor)).collect();
    let loc = ctx.loc(at);
    let list = names.join("`, `.");
    ElabError::of(
        Diagnostic::new(
            codes::CONSTRUCTOR_HAS_NO_BRANCH,
            loc,
            format!("`.{list}` fits here and has no branch"),
        )
        .with_data(
            "constructors",
            Data::List(names.into_iter().map(Data::Str).collect()),
        ),
    )
}

/// LUS2014 for a tuple, which needs its one branch.
fn no_branch_for_tuple(ctx: &mut Ctx, at: Origin) -> ElabError {
    let loc = ctx.loc(at);
    ElabError::of(
        Diagnostic::new(
            codes::CONSTRUCTOR_HAS_NO_BRANCH,
            loc,
            "a tuple has one branch, and this `match` has none",
        )
        .with_data("constructors", Data::List(Vec::new())),
    )
}

/// LUS2003: a branch that can never be taken because an earlier one covers it
/// (`lang.md` section 8). `covered` is that earlier branch.
fn unreachable(ctx: &mut Ctx, cases: &[Case], pat: PatId, covered: usize) -> ElabError {
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    let earlier = cases.get(covered).map(|case| case.pat);
    let text = match earlier {
        Some(found) => pattern_text(ctx, found),
        None => "an earlier branch".to_string(),
    };
    let mut diagnostic = Diagnostic::new(
        codes::UNREACHABLE_BRANCH,
        loc,
        format!("this branch can never be taken: `{text}` already covers it"),
    )
    .with_data("covered_by", Data::str(text.clone()));
    if let Some(found) = earlier {
        let at = ctx.origin_of_pat(found);
        let where_ = ctx.loc(at);
        diagnostic = diagnostic.with_note(where_, format!("`{text}` covers it here"));
    }
    ElabError::of(diagnostic)
}

/// LUS2003 for a branch that no earlier one covers: the indices of the
/// constructor and of the scrutinee cannot be equal.
fn ruled_out(ctx: &mut Ctx, pat: PatId, left: String, right: String) -> ElabError {
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    ElabError::of(
        Diagnostic::new(
            codes::UNREACHABLE_BRANCH,
            loc,
            format!(
                "this branch can never be taken: its index `{left}` and the scrutinee's \
                 `{right}` cannot be equal"
            ),
        )
        .with_data(
            "indices",
            Data::List(vec![Data::Str(left), Data::Str(right)]),
        ),
    )
}

/// LUS2003 for a catch-all where no constructor of the type fits at all. It
/// points at nothing else: there is no earlier branch to blame.
fn nothing_fits(ctx: &mut Ctx, pat: PatId) -> ElabError {
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    ElabError::of(
        Diagnostic::new(
            codes::UNREACHABLE_BRANCH,
            loc,
            "this branch can never be taken: no constructor of this type fits here, so the \
             `match` takes no branch",
        )
        .with_data("covered_by", Data::str("no constructor fits")),
    )
}

/// The text of a pattern, as an error names the branch it heads.
fn pattern_text(ctx: &Ctx, pat: PatId) -> String {
    match ctx.pat(pat) {
        Pat::Wildcard => "_".to_string(),
        Pat::Name(name) => ctx.text(name.sym).to_string(),
        Pat::Ctor { name, .. } => format!(".{}", ctx.text(name.sym)),
        Pat::Tuple(_) => "a tuple pattern".to_string(),
        Pat::As { name, .. } => format!("a pattern `as {}`", ctx.text(name.sym)),
        // A path names the field it rebinds, so the whole path is the pattern
        // and its head alone would name another value (`lang.md` 2.10).
        Pat::Path { base, steps } => {
            let mut text = ctx.text(base.sym).to_string();
            let written = ctx.ast().map_or(&[][..], |ast| ast.steps(steps));
            for step in written {
                match step {
                    Step::Field(name) => {
                        text.push('.');
                        text.push_str(ctx.text(name.sym));
                    }
                    Step::Index(_) => text.push_str("[..]"),
                }
            }
            text
        }
        Pat::Error => "an earlier branch".to_string(),
    }
}

/// LUS2024: a pattern `.name` that is no constructor of the matched type,
/// with the constructors it has (`lang.md` 2.6).
fn no_such_constructor(ctx: &mut Ctx, type_con: TypeConId, name: Ident) -> ElabError {
    let text = ctx.text(name.sym).to_string();
    let named = ctx
        .cx()
        .signature()
        .type_con(type_con)
        .map(|decl| decl.name);
    let owner = named.map_or_else(|| "the type".to_string(), |name| ctx.text_of(name));
    let candidates = crate::names::visible_ctors(ctx, type_con);
    let borrowed: Vec<&str> = candidates.iter().map(String::as_str).collect();
    let near = closest(&text, &borrowed);
    let listed = candidates
        .iter()
        .map(|ctor| format!("`.{ctor}`"))
        .collect::<Vec<_>>()
        .join(", ");
    let message = if candidates.is_empty() {
        format!("`.{text}` is no constructor of `{owner}`, which has none")
    } else {
        format!("`.{text}` is no constructor of `{owner}`: it has {listed}")
    };
    let loc = ctx.loc_of_span(name.span);
    let mut diagnostic = Diagnostic::new(codes::UNKNOWN_CONSTRUCTOR, loc, message)
        .with_data("name", Data::str(text))
        .with_data("expected", Data::str(owner))
        .with_data(
            "constructors",
            Data::List(candidates.iter().cloned().map(Data::Str).collect()),
        );
    if !near.is_empty() {
        diagnostic = diagnostic.with_data(
            "closest",
            Data::List(near.into_iter().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic)
}

/// LUS2024: a constructor pattern on a tuple, which has no constructors.
fn no_constructor_of_a_tuple(ctx: &mut Ctx, name: Ident) -> ElabError {
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    ElabError::of(
        Diagnostic::new(
            codes::UNKNOWN_CONSTRUCTOR,
            loc,
            format!("`.{text}` takes apart a tuple, and a tuple type has no constructors"),
        )
        .with_data("name", Data::str(text))
        .with_data("constructors", Data::List(Vec::new())),
    )
}

/// LUS2001: a pattern of a shape the matched type cannot take.
fn not_this_pattern(ctx: &mut Ctx, pat: PatId, what: &str) -> ElabError {
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    ElabError::of(
        Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            format!("{what} does not match a value of this type"),
        )
        .with_data("found", Data::str(what)),
    )
}

/// LUS2026: a catch-all that covers exactly one constructor, with the pattern
/// to write instead (`lang.md` 2.6).
fn one_constructor(ctx: &mut Ctx, pat: PatId, ctor: CtorId) -> ElabError {
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    let (inner, as_name) = without_as(ctx, pat);
    let written = pattern_text(ctx, inner);
    let fields = field_binders(ctx, ctor).unwrap_or_default();
    let positional = fields
        .iter()
        .filter(|binder| must_be_written(binder))
        .count();
    let mut pattern = format!(".{}", ctor_text(ctx, ctor));
    if positional > 0 {
        pattern.push('(');
        pattern.push_str(&vec!["_"; positional].join(", "));
        pattern.push(')');
    }
    let name = match (ctx.pat(inner), as_name) {
        (_, Some(name)) => Some(ctx.text(name.sym).to_string()),
        (Pat::Name(name), None) => Some(ctx.text(name.sym).to_string()),
        _ => None,
    };
    let write = match name {
        Some(name) => format!("{pattern} as {name}"),
        None => pattern.clone(),
    };
    ElabError::of(
        Diagnostic::new(
            codes::CATCH_ALL_OF_ONE_CONSTRUCTOR,
            loc,
            format!(
                "`{written}` covers only `.{}`; write `{write}`",
                ctor_text(ctx, ctor)
            ),
        )
        .with_data("catch_all", Data::str(written))
        .with_data("constructor", Data::str(ctor_text(ctx, ctor)))
        .with_data("write", Data::str(write)),
    )
}

/// LUS2020 at an entry of a pattern, with the rule it breaks.
fn entry_error(ctx: &mut Ctx, span: Span, message: String, rule: &str) -> ElabError {
    let loc = ctx.loc_of_span(span);
    ElabError::of(
        Diagnostic::new(codes::ENTRY_NOT_WRITTEN_AS_ASKED, loc, message)
            .with_data("rule", Data::str(rule)),
    )
}

/// The span of a pattern as the source wrote it.
fn pat_span(ctx: &Ctx, pat: PatId) -> Span {
    ctx.ast()
        .map_or_else(|| Span::empty(0), |ast| ast.pat_span(pat))
}

/// LUS2020: `.Yes()` where every field is left out: a pattern with no entry
/// is written bare, as a value is (`lang.md` 2.6).
fn write_bare(ctx: &mut Ctx, pat: PatId, name: Ident) -> ElabError {
    let text = ctx.text(name.sym).to_string();
    let span = pat_span(ctx, pat);
    entry_error(
        ctx,
        span,
        format!("a pattern with no entry is written bare: write `.{text}`"),
        &format!("write `.{text}`"),
    )
}

/// LUS2020: an entry on a runtime value with neither a name nor a pun.
fn needs_a_name(ctx: &mut Ctx, pat: PatId) -> ElabError {
    let span = pat_span(ctx, pat);
    entry_error(
        ctx,
        span,
        "a runtime field is taken by its name: write `name = pattern`, or leave it out".to_string(),
        "missing `name = ...`",
    )
}

/// LUS2020: a positional entry after one given by name. The implicit fields
/// come after the positional ones.
fn positional_after_name(ctx: &mut Ctx, pat: PatId, binders: &[Binder], at: usize) -> ElabError {
    let span = pat_span(ctx, pat);
    let named = binders
        .get(at)
        .map_or_else(String::new, |binder| ctx.text_of(binder.name));
    entry_error(
        ctx,
        span,
        format!("`{named}` is implicit; write it after the fields taken by position"),
        &format!("`{named}` is implicit; write it after the positional fields"),
    )
}

/// LUS2009: an entry that names no field of what is matched.
fn no_field(ctx: &mut Ctx, label: Ident, binders: &[Binder], shown: Shown) -> ElabError {
    let fields: Vec<Data> = binders
        .iter()
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect();
    let text = ctx.text(label.sym).to_string();
    let what = match shown {
        Shown::Ctor(ctor) => format!("`.{}`", ctor_text(ctx, ctor)),
        Shown::Tuple => "this tuple".to_string(),
    };
    let loc = ctx.loc_of_span(label.span);
    ElabError::of(
        Diagnostic::new(
            codes::NO_IMPLICIT_PARAMETER,
            loc,
            format!("`{text}` is not a field of {what}"),
        )
        .with_data("name", Data::str(text))
        .with_data("fields", Data::List(fields)),
    )
}

/// LUS2020: a field of an erased value given by name that is taken by
/// position.
fn by_position(ctx: &mut Ctx, label: Ident, shown: Shown) -> ElabError {
    let text = ctx.text(label.sym).to_string();
    let what = match shown {
        Shown::Ctor(ctor) => format!("`.{}`", ctor_text(ctx, ctor)),
        Shown::Tuple => "this tuple".to_string(),
    };
    entry_error(
        ctx,
        label.span,
        format!("{what} takes `{text}` by position: write the pattern alone, in its place"),
        &format!("{what} takes its fields by position"),
    )
}

/// LUS2009: one field given twice.
fn given_twice(ctx: &mut Ctx, label: Ident) -> ElabError {
    let text = ctx.text(label.sym).to_string();
    let loc = ctx.loc_of_span(label.span);
    ElabError::of(
        Diagnostic::new(
            codes::NO_IMPLICIT_PARAMETER,
            loc,
            format!("`{text}` is given twice"),
        )
        .with_data("name", Data::str(text)),
    )
}

/// LUS2020: `name = _`, which binds nothing: the field is left out.
fn leave_it_out(ctx: &mut Ctx, label: Ident, pat: PatId) -> ElabError {
    let text = ctx.text(label.sym).to_string();
    let span = label.span.join(pat_span(ctx, pat));
    entry_error(
        ctx,
        span,
        format!("`{text} = _` binds nothing: leave it out"),
        "leave it out",
    )
}

/// LUS2020: `name = name`, which the pun says once.
fn write_the_name(ctx: &mut Ctx, label: Ident, bound: Ident) -> ElabError {
    let text = ctx.text(label.sym).to_string();
    entry_error(
        ctx,
        label.span.join(bound.span),
        format!("`{text} = {text}` names the field twice: write `{text}`"),
        &format!("write `{text}`"),
    )
}

/// LUS2020: the bare `name` on an implicit field, which is written
/// `name = pattern` or left out.
fn write_it_out(ctx: &mut Ctx, label: Ident) -> ElabError {
    let text = ctx.text(label.sym).to_string();
    entry_error(
        ctx,
        label.span,
        format!("`{text}` is implicit: write `{text} = {text}`, or leave it out"),
        &format!("write `{text} = {text}`"),
    )
}

/// LUS2020: an entry out of the order of the declaration.
fn comes_before(
    ctx: &mut Ctx,
    label: Ident,
    binders: &[Binder],
    before: usize,
    at: usize,
) -> ElabError {
    let this = binders
        .get(at)
        .map_or_else(String::new, |binder| ctx.text_of(binder.name));
    let other = binders
        .get(before)
        .map_or_else(String::new, |binder| ctx.text_of(binder.name));
    let later_is_implicit = binders
        .get(before)
        .is_some_and(|binder| !matches!(binder.role, Role::Named | Role::Positional));
    let at_is_named = binders
        .get(at)
        .is_some_and(|binder| matches!(binder.role, Role::Named | Role::Positional));
    let rule = if later_is_implicit && at_is_named {
        format!("`{other}` is erased; write it after `{this}`")
    } else {
        format!("`{this}` comes before `{other}`")
    };
    entry_error(ctx, label.span, rule.clone(), &rule)
}

/// LUS2008: too few or too many fields taken by position.
fn wrong_count(
    ctx: &mut Ctx,
    pat: PatId,
    binders: &[Binder],
    found: usize,
    shown: Shown,
) -> ElabError {
    let positional: Vec<Data> = binders
        .iter()
        .filter(|binder| must_be_written(binder))
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect();
    let wanted = crate::error::counted(positional.len(), "field");
    let what = match shown {
        Shown::Ctor(ctor) => format!("`.{}`", ctor_text(ctx, ctor)),
        Shown::Tuple => "this tuple".to_string(),
    };
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    ElabError::of(
        Diagnostic::new(
            codes::WRONG_NUMBER_OF_ARGUMENTS,
            loc,
            format!("{what} takes {wanted} by position and got {found}"),
        )
        .with_data("parameters", Data::List(positional))
        .with_data("found", Data::str(found.to_string())),
    )
}

/// The name of a constructor as the source writes it.
fn ctor_text(ctx: &Ctx, ctor: CtorId) -> String {
    ctx.cx()
        .signature()
        .ctor(ctor)
        .map_or_else(|| "?".to_string(), |decl| ctx.text_of(decl.name))
}

/// The branches a source `else` gives, as cases.
pub(crate) fn cases_of(ctx: &Ctx, branches: Range<Branch>) -> Vec<Case> {
    ctx.ast().map_or(Vec::new(), |ast| {
        ast.branches(branches)
            .iter()
            .map(|branch| Case {
                pat: branch.pat,
                body: Some(branch.body),
            })
            .collect()
    })
}
