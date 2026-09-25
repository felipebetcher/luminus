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
//! **The scrutinee is always a path.** One that is not is bound by a `Let`
//! with no surface name, and the `Match` is on that variable. Resource checking
//! relies on this:
//! the value is taken apart at the mark of the path, and a catch-all names the
//! same value and does not compute it again.

use std::rc::Rc;

use lus_core::error::CoreError;
use lus_core::eval::{Unfolding, force_at_with};
use lus_core::ids::{CtorId, Lvl, MetaId, Name, Origin, TermId, TypeConId};
use lus_core::index_unify::{Indices, unify_indices};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, BranchData, LetData, MatchData, SortClass, Term, Written};
use lus_core::value::{Closure, Env, Head, Lazy, Value};
use lus_core::zonk::has_unsolved_meta;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Branch, ExprId, FieldPat, Ident, Pat, PatId, Range, Step};

use crate::closest::closest;
use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::hoist;
use crate::opened;
use crate::pattern;

/// How deep a chain of projections a scrutinee may be. The parser stops far
/// below this, so nothing real reaches it.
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
    /// Where it is written. LUS2005 and LUS2013 point here.
    pub origin: Origin,
}

/// `match e { branches }` against the type its place asks for, which is the
/// motive when the source wrote none.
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
    let subject = Subject { term, ty, origin };
    run(ctx, subject, &cases, at, expected, None, &mut None)
}

/// The walk from the scrutinee to the term. `expected` is the type the
/// place asks for, `motive` the `as x return T` of the source, and `rest` the
/// body of the one branch that has no expression of its own.
pub(crate) fn run(
    ctx: &mut Ctx,
    subject: Subject,
    cases: &[Case],
    at: Origin,
    expected: Option<&Value>,
    motive: Option<(Ident, ExprId)>,
    rest: Rest<'_, '_>,
) -> Elab<(TermId, Value)> {
    let outer = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let made = walk(ctx, subject, cases, at, expected, motive, rest);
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
    motive: Option<(Ident, ExprId)>,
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

    // 2. The motive, under one binder: the scrutinee.
    let (motive_name, motive_sym) = match motive {
        Some((name, _)) => (ctx.name(name.sym), Some(name.sym)),
        None => (ctx.no_name(), None),
    };
    // In `infer` with no `as`, the type of the whole match is an unknown, and
    // it is made before the binder because it is no function of it.
    let fallback = match (expected, motive) {
        (Some(value), _) => Some(value.clone()),
        (None, None) => Some(ctx.fresh_type_meta(at)?.1),
        (None, Some(_)) => None,
    };
    let before_motive = ctx.locals_len();
    ctx.push_bound(motive_sym, motive_name, subject.ty.clone(), None);
    let written = match (motive, &fallback) {
        (Some((_, ty)), _) => a_type(ctx, ty),
        (None, Some(value)) => ctx.quote(value),
        // One of the two is always there: `fallback` is set whenever the
        // source wrote no motive.
        (None, None) => Err(ElabError::Core(CoreError::Malformed)),
    };
    ctx.truncate_locals(before_motive);
    let motive_term = written?;
    let result_ty = ctx.eval_in(&env_runtime.push(outer_value.clone()), motive_term)?;
    // A motive the source wrote has to give what the place asks for. A motive
    // that is the same former at arguments that differ is a cast of
    // `lang.md` 3.4 around the whole `match`, so the mismatch is not the
    // answer until the term is built.
    let mut owes_a_cast = crate::expr::Owed::Nothing;
    if let (Some(expected), Some(_)) = (expected, motive) {
        owes_a_cast = crate::expr::check_result(ctx, at, &result_ty, expected)?;
    }

    let shape = Shape {
        scrutinee,
        subject: &subject,
        bound,
        inner_value,
        outer_ty,
        env_match,
        motive_name,
        motive_term,
    };
    let term = match ctx.force(&subject.ty)? {
        Value::TypeCon(type_con, args) => inductive(ctx, &shape, type_con, &args, cases, at, rest)?,
        Value::TupleTy(closure, _) => tuple(ctx, &shape, &closure, cases, at, rest)?,
        other => return Err(no_constructors(ctx, &other, subject.origin)),
    };
    let term = close_binding(ctx, &shape, term)?;
    let term = match expected {
        Some(expected) => crate::expr::owed_cast(ctx, owes_a_cast, term, &result_ty, expected, at)?,
        None => term,
    };
    Ok((term, result_ty))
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
    /// Index unification says it can fit, so it needs a branch.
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
        match kind(ctx, case.pat, type_con)? {
            Kind::Ctor(ctor) => {
                let Some(position) = ctors.iter().position(|found| *found == ctor) else {
                    return Err(ElabError::Core(CoreError::BadId));
                };
                if let Some(covered) = covered_by(&taken, position) {
                    return Err(unreachable(ctx, cases, case.pat, covered, Some(type_con)));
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
                        Some(covered) => {
                            Err(unreachable(ctx, cases, case.pat, covered, Some(type_con)))
                        }
                        None => Err(nothing_fits(ctx, case.pat)),
                    };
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
            Indices::Yes(_) => Answer::Yes,
            Indices::No { left, right } => {
                Answer::No(written(ctx, &left)?.0, written(ctx, &right)?.0)
            }
            Indices::Open { left, right } => {
                let (left, one) = written(ctx, &left)?;
                let (right, other) = written(ctx, &right)?;
                Answer::Open(left, right, one.or(other))
            }
        })
    })(ctx);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(here);
    match made? {
        Answer::Yes => Ok(Fit::Yes),
        Answer::No(left, right) => Ok(Fit::No(left, right)),
        // What the checker cannot decide is the unknown, not the constructor
        // rather than the constructor.
        Answer::Open(left, right, Some(meta)) => {
            Err(cannot_infer_index(ctx, meta, left, right, origin))
        }
        // No branch is read yet, so LUS2005 stands at the scrutinee.
        Answer::Open(left, right, None) => Err(may_not_fit(ctx, ctor, left, right, origin)),
    }
}

/// What the probe found, with the two values already written out, since they
/// mention fields that go out of scope as soon as the probe ends.
enum Answer {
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

/// Index unification between the constructor's result indices, under its
/// fields, and the indices of the scrutinee's type.
fn index_answer(
    ctx: &mut Ctx,
    ctor: CtorId,
    params: &[Value],
    fields: &[Value],
    indices: &[Value],
    origin: Origin,
) -> Elab<Indices> {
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
    let mut equations = Vec::with_capacity(written.len());
    for (term, index) in written.iter().zip(indices.iter()) {
        equations.push((ctx.eval_in(&env, *term)?, index.clone()));
    }
    unify_in(ctx, origin, &equations)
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
        let binders = field_binders(ctx, ctor)?;
        let pats = fields_of(ctx, case.pat);
        let env = Env::empty().extend(params.iter().cloned());
        let opened = open_fields(ctx, &binders, env, &pats, case.pat, "this pattern")?;
        let answer = index_answer(
            ctx,
            ctor,
            params,
            &opened.values,
            indices,
            shape.subject.origin,
        )?;
        if !answer.fits() {
            // The constructor fits, and the same question is
            // asked again here, so the two answers cannot differ.
            return Err(ElabError::Core(CoreError::Malformed));
        }
        let mut whole = Vec::with_capacity(params.len().saturating_add(opened.values.len()));
        whole.extend(params.iter().cloned());
        whole.extend(opened.values.iter().cloned());
        let applied = Value::Ctor(ctor, whole.into());
        let known = define_scrutinee(ctx, shape, applied);
        let expected = shape.expected(ctx, &known)?;
        let body = open_nested(ctx, &opened.nested, &expected, &mut |ctx| {
            body_of(ctx, case, &expected, &mut *rest)
        })?;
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

/// The body of a branch: the expression the source wrote, or the rest of the
/// block that a binding gives.
fn body_of(ctx: &mut Ctx, case: &Case, expected: &Value, rest: Rest<'_, '_>) -> Elab<TermId> {
    if let Some(expr) = case.body {
        // The body of a branch is a hoist point. A body that is a
        // block is a hoist point at each of its statements, and `hoist` stops
        // at the nearer point, so wrapping it again finds nothing.
        let mut body = |ctx: &mut Ctx| check(ctx, expr, expected);
        return hoist::point(ctx, &[expr], None, Some(expected), &mut body);
    }
    match rest {
        Some(run) => run(ctx),
        // Only a binding leaves the body out, and a binding always gives one.
        None => Err(ElabError::Core(CoreError::BadId)),
    }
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
    pattern::bind_pattern(ctx, term, &first.ty, first.pat, None, expected, &mut inner)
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
        let ty = ctx.quote(&shape.subject.ty)?;
        let name = match ctx.pat(case.pat) {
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
                opened::bind_path(ctx, case.pat, level)?;
                Some(name)
            }
            _ => None,
        };
        let known = shape.inner_value.clone();
        let expected = shape.expected(ctx, &known)?;
        let body = body_of(ctx, case, &expected, rest)?;
        Ok((name, ty, body))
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
        return Err(unreachable(ctx, cases, second.pat, 0, None));
    }
    let binders = match ctx.cx().store().telescope(closure.telescope) {
        Some(found) => found.to_vec(),
        None => return Err(ElabError::Core(CoreError::BadId)),
    };
    let (branches, default) = match ctx.pat(case.pat) {
        // A catch-all takes the tuple as it is and binds no field, and a path
        // rebinds a field of another record with it (`lang.md` 2.10).
        Pat::Wildcard | Pat::Name(_) | Pat::Path { .. } => {
            (Vec::new(), Some(catch_all(ctx, shape, case, &mut *rest)?))
        }
        Pat::Tuple(fields) => {
            let made = tuple_branch(ctx, shape, closure, &binders, case, fields, &mut *rest)?;
            (vec![made], None)
        }
        Pat::Ctor { .. } => {
            return Err(not_this_pattern(ctx, case.pat, "a constructor pattern"));
        }
        Pat::As { .. } => return Err(as_pattern(ctx, case.pat)),
        Pat::Error => {
            let origin = ctx.origin_of_pat(case.pat);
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
        let written = ctx
            .ast()
            .map_or(Vec::new(), |ast| ast.field_pats(pats).to_vec());
        let opened = open_fields(
            ctx,
            binders,
            closure.env.clone(),
            &written,
            case.pat,
            "this pattern",
        )?;
        let ty = shape.subject.ty.clone();
        let fields: Rc<[Value]> = opened.values.clone().into();
        let applied = Value::Tuple(Lazy::ready(ty), fields);
        let known = define_scrutinee(ctx, shape, applied);
        let expected = shape.expected(ctx, &known)?;
        let body = open_nested(ctx, &opened.nested, &expected, &mut |ctx| {
            body_of(ctx, case, &expected, &mut *rest)
        })?;
        Ok((opened.names, body))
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
    /// A bare name that is no constructor, or `_`: it takes the scrutinee as
    /// it is (`lang.md` 2.6).
    CatchAll,
    /// A tuple pattern.
    Tuple,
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
        Pat::As { .. } => Err(as_pattern(ctx, pat)),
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

/// LUS9001 for `pattern as name`, which the checker does not bind yet.
pub(crate) fn as_pattern(ctx: &mut Ctx, pat: PatId) -> ElabError {
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    ElabError::not_implemented(loc, "`as` on a pattern", "E3a")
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

/// Brings the fields of a constructor or of a tuple into scope as `Bound`
/// locals, matched to the telescope as lambda parameters are: a
/// plain pattern to the next explicit binder, `name: pattern` to the implicit
/// binder of that name, and an implicit binder the pattern leaves out bound
/// without a surface name.
fn open_fields(
    ctx: &mut Ctx,
    binders: &[Binder],
    outer: Env,
    written: &[FieldPat],
    pat: PatId,
    what: &str,
) -> Elab<Opened> {
    let slots = match_fields(ctx, binders, written, pat, what)?;
    let mut env = outer;
    let mut values = Vec::with_capacity(binders.len());
    let mut names = Vec::with_capacity(binders.len());
    let mut nested: Vec<Nested> = Vec::new();
    let mut rebinds: Vec<(PatId, Lvl)> = Vec::new();
    for (at, binder) in binders.iter().enumerate() {
        let ty = ctx.eval_in(&env, binder.ty)?;
        let found = slots.get(at).copied().flatten();
        let bound = match found {
            Some(field) => field_name(ctx, field)?,
            // An implicit field the pattern leaves out is still bound,
            // without a surface name.
            None => BoundAs::Variable(None, binder.name),
        };
        let (sym, name) = match bound {
            BoundAs::Variable(sym, name) => (sym, name),
            BoundAs::Rebind(_) | BoundAs::Nested(_) => (None, ctx.no_name()),
        };
        let level = ctx.push_bound(sym, name, ty.clone(), Some(binder.mark_shim()));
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

/// What a field pattern does: a bare name binds the field, and any other
/// pattern but a path takes it apart (`lang.md` 2.6).
fn field_name(ctx: &mut Ctx, field: FieldPat) -> Elab<BoundAs> {
    match ctx.pat(field.pat) {
        Pat::Wildcard => Ok(BoundAs::Variable(None, ctx.no_name())),
        // A bare name is a variable, never a constructor (`lang.md` 2.1).
        Pat::Name(name) => {
            let text = ctx.name(name.sym);
            Ok(BoundAs::Variable(Some(name.sym), text))
        }
        Pat::Path { .. } => Ok(BoundAs::Rebind(field.pat)),
        _ => Ok(BoundAs::Nested(field.pat)),
    }
}

/// Matches the fields of a pattern to a telescope, as call arguments match
/// the arguments of a call: the names first (LUS2009), then the count of the
/// plain ones (LUS2008).
///
/// `call::match_arguments` does this for arguments, which are expressions it
/// checks against the binder's type. A pattern binds instead of checking, so
/// this is the same walk over `FieldPat`s and nothing more.
fn match_fields(
    ctx: &mut Ctx,
    binders: &[Binder],
    written: &[FieldPat],
    pat: PatId,
    what: &str,
) -> Elab<Vec<Option<FieldPat>>> {
    let mut named: Vec<Option<FieldPat>> = vec![None; binders.len()];
    let mut plain: Vec<FieldPat> = Vec::new();
    for field in written {
        let Some(name) = field.name else {
            plain.push(*field);
            continue;
        };
        let wanted = ctx.name(name.sym);
        let at = binders
            .iter()
            .position(|binder| binder.implicit && binder.name == wanted);
        let Some(at) = at else {
            return Err(no_implicit(ctx, name, binders));
        };
        if named.get(at).copied().flatten().is_some() {
            let text = ctx.text(name.sym).to_string();
            let loc = ctx.loc_of_span(name.span);
            return Err(ElabError::of(
                Diagnostic::new(
                    codes::NO_IMPLICIT_PARAMETER,
                    loc,
                    format!("`{text}` is given twice"),
                )
                .with_data("name", Data::str(text)),
            ));
        }
        if let Some(slot) = named.get_mut(at) {
            *slot = Some(*field);
        }
    }
    let explicit = binders.iter().filter(|binder| !binder.implicit).count();
    if explicit != plain.len() {
        return Err(wrong_count(ctx, pat, binders, plain.len(), what));
    }
    let mut next = plain.into_iter();
    let mut slots = Vec::with_capacity(binders.len());
    for (at, binder) in binders.iter().enumerate() {
        let found = named.get(at).copied().flatten();
        slots.push(match found {
            Some(field) => Some(field),
            None if binder.implicit => None,
            None => next.next(),
        });
    }
    Ok(slots)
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

/// An expression that has to be a type, at a level of its own.
fn a_type(ctx: &mut Ctx, ty: ExprId) -> Elab<TermId> {
    let level = ctx.fresh_level();
    let was = ctx.set_position(Position::Erased);
    let made = check(ctx, ty, &Value::Sort(level, SortClass::Any));
    ctx.set_position(was);
    made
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
                    GlobalKind::Axiom => Some("axiom"),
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

/// LUS2005: no rule of `lang.md` 2.6 fits the indices of a constructor.
fn may_not_fit(
    ctx: &mut Ctx,
    ctor: CtorId,
    left: String,
    right: String,
    origin: Origin,
) -> ElabError {
    let name = ctor_text(ctx, ctor);
    let loc = ctx.loc(origin);
    let equation = format!("`{left}` = `{right}`");
    ElabError::of(
        Diagnostic::new(
            codes::CONSTRUCTOR_MAY_NOT_FIT,
            loc,
            format!(
                "the checker cannot decide whether `{name}` fits: no rule settles {equation}; \
                 move the `match` into a helper function that takes the index as a parameter"
            ),
        )
        .with_data("constructor", Data::str(name))
        .with_data("equation", Data::str(equation)),
    )
}

/// LUS2002: index unification met an unknown, so what it cannot decide is
/// that unknown and not the constructor.
///
/// It stands at the scrutinee, as LUS2005 would, and the two indices are the
/// equation that waits on the unknown.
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
    let list = names.join("`, `");
    ElabError::of(
        Diagnostic::new(
            codes::CONSTRUCTOR_HAS_NO_BRANCH,
            loc,
            format!("`{list}` fits here and has no branch"),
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
/// (`lang.md` section 8).
///
/// `covered` is that earlier branch. The message says "is a variable here"
/// only when its pattern is a bare name that the matched type has no
/// constructor of, which is what makes a misspelt constructor harmless
/// (`lang.md` 2.6); a second branch for a real constructor says that the
/// first already covers it.
fn unreachable(
    ctx: &mut Ctx,
    cases: &[Case],
    pat: PatId,
    covered: usize,
    type_con: Option<TypeConId>,
) -> ElabError {
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    let earlier = cases.get(covered).map(|case| case.pat);
    let (text, variable) = match earlier {
        Some(found) => pattern_text(ctx, found, type_con),
        None => ("an earlier branch".to_string(), None),
    };
    let message = match &variable {
        Some(name) => format!(
            "this branch can never be taken: `{name}` is a variable here, because the type has \
             no constructor of that name, so the branch before it covers every case"
        ),
        None => format!("this branch can never be taken: `{text}` already covers it"),
    };
    let mut diagnostic = Diagnostic::new(codes::UNREACHABLE_BRANCH, loc, message)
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

/// The text of a pattern, and the name it binds when it is a bare name that
/// the matched type has no constructor of. A tuple has no constructor names,
/// so every bare name there is a variable.
fn pattern_text(ctx: &Ctx, pat: PatId, type_con: Option<TypeConId>) -> (String, Option<String>) {
    match ctx.pat(pat) {
        Pat::Wildcard => ("_".to_string(), None),
        Pat::Name(name) => {
            let text = ctx.text(name.sym).to_string();
            let is_ctor = type_con.is_some_and(|owner| visible_ctor(ctx, owner, name).is_some());
            let variable = if is_ctor { None } else { Some(text.clone()) };
            (text, variable)
        }
        Pat::Ctor { name, .. } => (format!(".{}", ctx.text(name.sym)), None),
        Pat::Tuple(_) => ("a tuple pattern".to_string(), None),
        Pat::As { name, .. } => (format!("a pattern `as {}`", ctx.text(name.sym)), None),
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
            (text, None)
        }
        Pat::Error => ("an earlier branch".to_string(), None),
    }
}

/// LUS1004: a pattern with fields whose name is no constructor of the matched
/// type. Without fields it would be a variable (`lang.md` 2.6).
fn no_such_constructor(ctx: &mut Ctx, type_con: TypeConId, name: Ident) -> ElabError {
    let text = ctx.text(name.sym).to_string();
    let named = ctx
        .cx()
        .signature()
        .type_con(type_con)
        .map(|decl| decl.name);
    let owner = named.map_or_else(|| "the type".to_string(), |name| ctx.text_of(name));
    let mut candidates: Vec<String> = Vec::new();
    if let Some(info) = ctx.type_info(type_con) {
        for ctor in &info.ctors {
            candidates.push(ctx.text(ctor.sym).to_string());
        }
    }
    let borrowed: Vec<&str> = candidates.iter().map(String::as_str).collect();
    let near = closest(&text, &borrowed);
    let loc = ctx.loc_of_span(name.span);
    let mut diagnostic = Diagnostic::new(
        codes::UNKNOWN_NAME,
        loc,
        format!("`{text}` is no constructor of `{owner}`"),
    )
    .with_data("name", Data::str(text))
    .with_data("where", Data::str(owner));
    if !near.is_empty() {
        diagnostic = diagnostic.with_data(
            "closest",
            Data::List(near.into_iter().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic)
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

/// LUS2009: a field by name that names no implicit field.
fn no_implicit(ctx: &Ctx, name: Ident, binders: &[Binder]) -> ElabError {
    let implicit: Vec<Data> = binders
        .iter()
        .filter(|binder| binder.implicit)
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect();
    let text = ctx.text(name.sym);
    let loc = ctx.loc_of_span(name.span);
    ElabError::of(
        Diagnostic::new(
            codes::NO_IMPLICIT_PARAMETER,
            loc,
            format!("`{text}` is no implicit field of what is matched"),
        )
        .with_data("name", Data::str(text))
        .with_data("implicit", Data::List(implicit)),
    )
}

/// LUS2008: too few or too many fields in a pattern.
fn wrong_count(
    ctx: &mut Ctx,
    pat: PatId,
    binders: &[Binder],
    found: usize,
    what: &str,
) -> ElabError {
    let explicit: Vec<Data> = binders
        .iter()
        .filter(|binder| !binder.implicit)
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect();
    let wanted = crate::error::counted(explicit.len(), "field");
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    ElabError::of(
        Diagnostic::new(
            codes::WRONG_NUMBER_OF_ARGUMENTS,
            loc,
            format!("{what} takes {wanted} and got {found}"),
        )
        .with_data("parameters", Data::List(explicit))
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
