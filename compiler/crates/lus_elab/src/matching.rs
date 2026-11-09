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

use std::collections::VecDeque;

use lus_core::check::typing::{Locals, type_of};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use lus_core::eval::{Unfolding, eval, force, force_at_with, see_through_local};
use lus_core::index_unify::{Equation, Indices, unify_indices};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::{Closure, Env, Head, Lazy, UnfoldHead, Value};
use lus_core::zonk::has_unsolved_meta;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{Loc, Span};
use lus_syntax::ast::{Branch, ExprId, FieldPat, Ident, Pat, PatId, Range};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{
    CtorId, GlobalId, Ix, Lvl, Mark, MatchId, MetaId, Name, Origin, TelescopeId, TermId, TypeConId,
};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::{
    Binder, BranchData, FixData, LetData, MatchData, Range as TermRange, Role, Term, Written,
};

use crate::closest::closest;
use crate::ctx::{Ctx, Opened as CtxOpened, OpenedField};
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::hoist;
use crate::hypotheses::Anonymous;
use crate::pattern;

/// How deep a chain of projections a scrutinee may be, and how deep the walk
/// that abstracts it goes. The parser stops far below this, so nothing real
/// reaches it.
const MAX_PATH: u32 = 256;

/// The body of the one branch of a binding, which is the rest of the block
/// and not an expression of the source.
pub(crate) type Body<'b, 'r> = &'b mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>;

/// That body as it is handed down the walk. It is a reference to the slot and
/// not the body itself, so that each step can pass it on for as long as it
/// needs and no longer.
pub(crate) type Rest<'a, 'b, 'r> = &'a mut Option<Body<'b, 'r>>;

/// One branch as the source wrote it.
pub(crate) struct Case {
    /// What it matches.
    pub pat: PatId,
    /// What it gives. The one branch of a binding has none: its body is the
    /// rest of the block.
    pub body: Option<ExprId>,
}

/// What is taken apart: the term, its type, and where it is written.
pub(crate) struct Subject<'r> {
    /// The scrutinee, already elaborated.
    pub term: TermId,
    /// Its type.
    pub ty: Value<'r>,
    /// Where it is written. LUS2013 points here.
    pub origin: Origin,
    /// True when the scrutinee is a field of an outer pattern, taken apart by
    /// the pattern written on that field. A catch-all there is never LUS2026
    /// (`lang.md` 2.6).
    pub from_field: bool,
    /// The cell the scrutinee lies in, for a `match` on an address: the
    /// scrutinee is the value the cell holds, erased, and the tag is read
    /// through the access (`lang.md` 2.6).
    pub place: Option<Placed<'r>>,
}

/// The cell a `match` on an address reads its tag from: its address, and
/// the access in scope that states what it holds, which is only mentioned.
#[derive(Clone)]
pub(crate) struct Placed<'r> {
    /// The address.
    pub at: Value<'r>,
    /// The access, by its path.
    pub token: crate::moves::Token,
}

/// `match e { branches }` against the type its place asks for, which is the
/// motive.
pub fn check_match<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    scrutinee: ExprId,
    branches: Range<Branch>,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    // In front of its statement, the `match` was elaborated already.
    if let Some((term, found)) = crate::block::in_front_value(ctx, expr)? {
        let origin = ctx.origin_of_expr(expr);
        return crate::expr::check_against(ctx, term, &found, expected, origin);
    }
    let (term, _) = elaborate_match(ctx, expr, scrutinee, branches, Some(expected))?;
    Ok(term)
}

/// `match e { branches }` with no type to go by: the motive is a fresh
/// unknown.
pub fn infer_match<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    scrutinee: ExprId,
    branches: Range<Branch>,
) -> Elab<'r, (TermId, Value<'r>)> {
    if let Some(found) = crate::block::in_front_value(ctx, expr)? {
        return Ok(found);
    }
    elaborate_match(ctx, expr, scrutinee, branches, None)
}

/// The two entry points are one walk; only the motive differs.
fn elaborate_match<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    scrutinee: ExprId,
    branches: Range<Branch>,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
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
    let subject = match in_place(ctx, term, &ty, origin)? {
        Some(subject) => subject,
        None => Subject {
            term,
            ty,
            origin,
            from_field: false,
            place: None,
        },
    };
    run(ctx, subject, &cases, at, expected, &mut None)
}

/// The subject of a `match` on an address (`lang.md` 2.6): the value the
/// cell at the address holds, read off the access in scope, which is only
/// mentioned. `None` where the scrutinee is no address, or stands where
/// nothing runs: a `Pointer` has no constructor there.
fn in_place<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Subject<'r>>> {
    if ctx.position() == crate::ctx::Position::Erased || !crate::memory::addresses_are_values(ctx) {
        return Ok(None);
    }
    let Some(cell) = crate::memory::pointee(ctx, ty)? else {
        return Ok(None);
    };
    // A variant, or a record: a `type` whose constructors refine no index.
    let fits = match ctx.force(&cell)? {
        Value::TypeCon(type_con, ..) => {
            let ctors = ctx
                .cx()
                .signature()
                .type_con(type_con)
                .map(|decl| decl.ctors.clone())
                .unwrap_or_default();
            !ctors.is_empty()
                && ctors.iter().all(|ctor| {
                    ctx.cx()
                        .signature()
                        .ctor(*ctor)
                        .is_some_and(|decl| decl.own_result_indices.is_empty())
                })
        }
        _ => false,
    };
    if !fits {
        return Err(no_constructors(ctx, &cell, origin));
    }
    let at = ctx.eval(term)?;
    let (token, value) = crate::memory::place_of_match(ctx, &at, &cell, origin)?;
    let scrutinee = ctx.quote(&value)?;
    // Only a name or a path is refined in each branch, and a constructor
    // states itself: anything else would leave every branch without the
    // constructor the cell holds (`lang.md` 2.6).
    if !matches!(ctx.force(&value)?, Value::Ctor(..)) && !is_path(ctx, scrutinee, 0) {
        let names = ctx.names();
        let shown = ctx.show(&value, &names);
        return Err(ElabError::of(
            Diagnostic::new(
                codes::MATCH_WITHOUT_CONSTRUCTORS,
                ctx.loc(origin),
                format!(
                    "the cell holds `{shown}`, which is no name, no path and no constructor: \
                     no branch would know which constructor it is"
                ),
            )
            .with_data("value", Data::str(shown)),
        ));
    }
    Ok(Some(Subject {
        term: scrutinee,
        ty: cell,
        origin,
        from_field: false,
        place: Some(Placed {
            at,
            token: crate::moves::Token::of(&token),
        }),
    }))
}

/// The walk from the scrutinee to the term. `expected` is the type the
/// place asks for, and `rest` the body of the one branch that has no
/// expression of its own.
pub(crate) fn run<'r>(
    ctx: &mut Ctx<'_, 'r>,
    subject: Subject<'r>,
    cases: &[Case],
    at: Origin,
    expected: Option<&Value<'r>>,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, (TermId, Value<'r>)> {
    // A constructor pattern on a some-type goes through to the value
    // (`lang.md` 2.3).
    let subject = crate::path::value_of_some(ctx, subject, cases)?;
    // A nested pattern is part of the one its field stands in, which was
    // looked at whole.
    if !subject.from_field {
        for case in cases {
            names_once(ctx, case.pat)?;
        }
    }
    // What ran before the branches, the scrutinee included, changed locals
    // that are not bound again yet: the branches read them as it left them
    // (`lang.md` 2.7).
    if !subject.from_field {
        let before = ctx.take_rebinds(0);
        if !before.is_empty() {
            let made = after_the_scrutinee(ctx, subject, before, cases, at, expected, rest);
            branches_done(ctx);
            return made;
        }
    }
    let from_field = subject.from_field;
    let outer = ctx.locals_len();
    let defs = ctx.cx().def_count();
    // Each branch starts with the tokens the `match` found in scope, and
    // what any of them used is used after it (`lang.md` 2.6).
    if !from_field {
        ctx.enter_branches();
    }
    // A `match` on a value of the program takes a branch the checker does
    // not know: no call it runs stands in one (`lang.md` 2.15).
    let on_input = !from_field
        && ctx.position() != crate::ctx::Position::Erased
        && (subject.place.is_some()
            || crate::constant::runtime_variable(ctx, subject.term)?.is_some());
    let was = ctx.branches_on_input();
    if on_input {
        ctx.set_branches_on_input(was.saturating_add(1));
    }
    let made = walk(ctx, subject, cases, at, expected, rest);
    ctx.set_branches_on_input(was);
    if !from_field {
        ctx.leave_branches();
    }
    // Each branch pops its own, so this only says that nothing can leak past
    // an error path that a later branch may add.
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(outer);
    if !from_field {
        branches_done(ctx);
    }
    made
}

/// Every branch is checked: what any of them changed is unbound for the
/// rest of the statement around the `match` (`lang.md` 2.7).
fn branches_done<'r>(ctx: &mut Ctx<'_, 'r>) {
    use crate::ctx::StaleKind;
    for mut stale in ctx.take_stale(StaleKind::Branch) {
        stale.kind = StaleKind::Statement;
        ctx.note_stale(stale);
    }
}

/// A `match` whose scrutinee changed locals: the scrutinee runs into a binder
/// of its own, the values it left are bound after it, and the `match` takes
/// that binder apart. The changes stay queued for the statement that holds
/// the `match`, which binds them after it as well (`lang.md` 2.7).
fn after_the_scrutinee<'r>(
    ctx: &mut Ctx<'_, 'r>,
    subject: Subject<'r>,
    before: Vec<crate::changes::Rebind<'r>>,
    cases: &[Case],
    at: Origin,
    expected: Option<&Value<'r>>,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let outer = ctx.locals_len();
    let origin = subject.origin;
    let depth = ctx.depth();
    let named = match ctx.cx().store().term(subject.term) {
        Some(Term::Var(ix)) => Lvl::of_index(depth, ix)
            .map(|level| (level, None))
            .ok_or(ElabError::Core(CoreError::BadId))?,
        _ => {
            let name = ctx.no_name();
            let ty = ctx.quote(&subject.ty)?;
            let made = ctx.eval(subject.term)?;
            let level = ctx.push_defined(None, name, subject.ty, made);
            (level, Some((name, ty)))
        }
    };
    let (level, binder) = named;
    let mut found = None;
    let made = crate::changes::bind_rebinds(ctx, before.clone(), origin, &mut |ctx| {
        let ix = level
            .to_index(ctx.depth())
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let term = ctx.add(Term::Var(ix), origin);
        let subject = Subject {
            term,
            ty: subject.ty,
            origin,
            from_field: false,
            place: subject.place.clone(),
        };
        let (term, ty) = walk_all(ctx, subject, cases, at, expected, &mut *rest)?;
        found = Some(ty);
        Ok(term)
    });
    ctx.truncate_locals(outer);
    let later = ctx.take_rebinds(0);
    for rebind in before.into_iter().chain(later) {
        ctx.note_rebind(rebind);
    }
    let mut term = made?;
    let ty = found.ok_or(ElabError::Core(CoreError::BadId))?;
    if let Some((name, ty_term)) = binder {
        let id = ctx.cx_mut().store_mut().add_let(LetData {
            name,
            ty: ty_term,
            written: Written::None,
            value: subject.term,
            body: term,
        });
        term = ctx.add(Term::Let(id), origin);
    }
    Ok((term, ty))
}

/// The walk of a scrutinee whose names were looked at already.
fn walk_all<'r>(
    ctx: &mut Ctx<'_, 'r>,
    subject: Subject<'r>,
    cases: &[Case],
    at: Origin,
    expected: Option<&Value<'r>>,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let outer = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let made = walk(ctx, subject, cases, at, expected, rest);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(outer);
    made
}

/// The scrutinee, the motive, and then the type it is taken apart at.
fn walk<'r>(
    ctx: &mut Ctx<'_, 'r>,
    subject: Subject<'r>,
    cases: &[Case],
    at: Origin,
    expected: Option<&Value<'r>>,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, (TermId, Value<'r>)> {
    // 1. The scrutinee. Its value and the type term are taken before the
    // binding, because both stand outside it.
    let env_outer = *ctx.env();
    let evaluated = ctx.eval(subject.term)?;
    // A name a binding gave a value is glued to that value. A branch defines
    // the name as its constructor, and the hypothesis speaks of the value
    // (`lang.md` 2.6). A name an enclosing branch refined is no binding: it
    // is the constructor that branch took.
    let glued = match (ctx.cx().store().term(subject.term), &evaluated) {
        (Some(Term::Var(ix)), Value::Unfold(UnfoldHead::Local(level), spine, value))
            if spine.is_empty() && Lvl::of_index(ctx.depth(), ix) == Some(*level) =>
        {
            Some((*level, value.address()))
        }
        _ => None,
    };
    let refined_before =
        glued.is_some_and(|(level, glue)| ctx.cx().glued_def(level, glue).is_some());
    let mut outer_value = match refined_before {
        true => evaluated,
        false => see_through_local(ctx.cx(), evaluated, 0)?,
    };
    // A variable nothing has defined, written as that variable, learns its
    // constructor in each branch, and every entry of the context that
    // mentions it with it. A name bound to it, `y = x;`, is refined as a name
    // bound to any value is: the kernel defines the name, not what it holds.
    let learns = match ctx.cx().store().term(subject.term) {
        Some(Term::Var(ix)) => undefined_variable(ctx, &outer_value)
            .filter(|level| Lvl::of_index(ctx.depth(), ix) == Some(*level)),
        _ => None,
    };
    // A name a binding gave a value stands for that value, and so does the
    // binding the checker makes of any other scrutinee. A parameter does
    // not, nor a field of a pattern, whatever a branch said it is.
    let named_value = !refined_before
        && match ctx.cx().store().term(subject.term) {
            Some(Term::Var(ix)) => Lvl::of_index(ctx.depth(), ix).is_some_and(|level| {
                !matches!(&outer_value, Value::Rigid(Head::Var(found), spine)
                if *found == level && spine.is_empty())
            }),
            _ => false,
        };
    // A binding the checker made, of a scrutinee that is no name, is not
    // refined: the types in scope keep its value (`lang.md` 2.6).
    let named = glued.filter(|(level, _)| {
        named_value
            && ctx
                .local_at(*level)
                .is_some_and(|local| local.sym.is_some())
    });
    let outer_ty = ctx.quote(&subject.ty)?;
    // The scrutinee as the source wrote it: the name of the binding of a call,
    // which a mismatch in a branch prints, and the head of the path of a field
    // a pattern on a path leaves out.
    let names = ctx.names();
    let text = ctx.print_computed(subject.term, &names);
    let path = is_path(ctx, subject.term, 0);
    let bound_name = if path {
        ctx.no_name()
    } else {
        ctx.made_name(&text)
    };
    // In scope the binding has no name: what it holds is in scope by other
    // names already, and no hole reads it as a fact of its own (`lang.md`
    // 3.1). Its text goes into the core term and into a mismatch.
    let new = !path && lus_core::eval::gives_a_new_value(ctx.cx(), ctx.env(), subject.term, 0)?;
    let bound = if path {
        None
    } else {
        let nameless = ctx.no_name();
        Some(ctx.push_bound(None, nameless, subject.ty, None))
    };
    // A call that is no term gives a new value: the binding is a variable
    // that only its type speaks of, as the core binds it (`lang.md` 2.7 and
    // rule 6 of 1.3).
    if let (true, Some(level)) = (new, bound) {
        outer_value = Value::var(level);
    }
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
        None => outer_value,
    };
    // What the environment holds where the `Match` stands: the variable the
    // binding made, or nothing more than the caller had.
    let env_match = *ctx.env();
    let depth_match = ctx.depth();
    // A proof says nothing by its value, so the `match` holds the type it
    // takes apart, where the indices are read (`lang.md` 1.5).
    let of = match ctx.is_claim(&subject.ty) {
        true => Some(ctx.quote(&subject.ty)?),
        false => None,
    };
    // The same at run time, where the binding holds the scrutinee's value.
    let env_runtime = match bound {
        Some(_) => env_outer.push(ctx.cx().region(), outer_value),
        None => env_outer,
    };

    // 2. The motive, under one binder: the scrutinee. With no expected type
    // it is an unknown made before the binder, because it is no function of
    // it (`lang.md` 2.6).
    let motive_name = ctx.no_name();
    let result_ty = match expected {
        Some(value) => *value,
        None => ctx.fresh_type_meta(at)?.1,
    };
    let before_motive = ctx.locals_len();
    ctx.push_bound(None, motive_name, subject.ty, None);
    // Anything but a variable that learns its constructor, a name bound to a
    // value, a path or a call, is read as the motive's binder where it occurs
    // in the expected type (`lang.md` 2.6).
    let written = motive(ctx, &result_ty, learns.is_none().then_some(&outer_value));
    ctx.truncate_locals(before_motive);
    let (motive_term, unrefined) = written?;
    let result_ty = ctx.eval_in(
        &env_runtime.push(ctx.cx().region(), outer_value),
        motive_term,
    )?;

    let shape = Shape {
        scrutinee,
        subject: &subject,
        // A variable with no name of the source, the field of an outer
        // pattern, is no path the program can write.
        text: (path && text != "_").then_some(text),
        bound_name,
        learns,
        bound,
        named,
        binding: named_value || bound.is_some(),
        inner_value,
        value: outer_value,
        outer_ty,
        env_match,
        depth_match,
        motive_name,
        motive_term,
        unrefined,
        of,
    };
    let term = match ctx.force(&subject.ty)? {
        Value::TypeCon(type_con, ..)
            if ctx
                .cx()
                .signature()
                .builtins()
                .type_con(Known::EffectsExited)
                == Some(type_con) =>
        {
            return Err(match_on_exited(ctx, subject.origin));
        }
        Value::TypeCon(type_con, args, levels) => {
            inductive(ctx, &shape, (type_con, levels), &args, cases, at, rest)?
        }
        Value::TupleTy(closure, _) => tuple(ctx, &shape, &closure, cases, at, rest)?,
        other => return Err(no_constructors(ctx, &other, subject.origin)),
    };
    let term = close_binding(ctx, &shape, term)?;
    Ok((term, result_ty))
}

/// LUS1007 when one pattern binds a name twice, nested patterns and `as`
/// included: the second would hide the first, and a pattern binds each of its
/// variables once.
fn names_once<'r>(ctx: &mut Ctx<'_, 'r>, pat: PatId) -> Elab<'r, ()> {
    let bound = ctx.ast().map_or(Vec::new(), |ast| ast.pattern_names(pat));
    for (at, name) in bound.iter().enumerate() {
        let first = bound
            .get(..at)
            .unwrap_or(&[])
            .iter()
            .find(|earlier| earlier.sym == name.sym);
        if let Some(first) = first {
            let text = ctx.text(name.sym).to_string();
            let loc = ctx.loc_of_span(name.span);
            let before = ctx.loc_of_span(first.span);
            return Err(ElabError::of(
                Diagnostic::new(
                    codes::NAME_DEFINED_TWICE,
                    loc,
                    format!(
                        "`{text}` is bound twice in this pattern: give each variable its own name"
                    ),
                )
                .with_data("name", Data::str(text.clone()))
                .with_note(before, format!("`{text}` is first bound here")),
            ));
        }
    }
    Ok(())
}

/// The motive under its binder, which is the last local: the result type
/// written out, with the occurrences of `scrutinee` read as the binder when
/// it is given and the abstracted type still checks (`lang.md` 2.6). The flag
/// says that an abstraction was tried and did not check, so the expected type
/// keeps the scrutinee.
fn motive<'r>(
    ctx: &mut Ctx<'_, 'r>,
    result: &Value<'r>,
    scrutinee: Option<&Value<'r>>,
) -> Elab<'r, (TermId, bool)> {
    let written = ctx.quote(result)?;
    let Some(target) = scrutinee else {
        return Ok((written, false));
    };
    let depth = ctx.depth();
    let target_term = quote(ctx.cx_mut(), depth, target, QuoteMode::Folded)?;
    let Some(key) = key_of(ctx, target_term, 0) else {
        return Ok((written, false));
    };
    let sought = Sought {
        key,
        target,
        stands_for: 0,
        through_definitions: false,
    };
    let (abstracted, changed) = abstract_in(ctx, written, &sought, 0, 0)?;
    if !changed {
        return Ok((written, false));
    }
    if args_fit(ctx, abstracted)? {
        Ok((abstracted, false))
    } else {
        Ok((written, true))
    }
}

/// `term`, at the depth of the context, with every subterm that converts with
/// `value` read as the variable of index `stands_for` there: the walk of
/// [`motive`] for one value, which a type written out uses to name a field
/// where it names the value the field holds (`lang.md` 2.13).
pub(crate) fn named_as_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    value: &Value<'r>,
    stands_for: u32,
) -> Elab<'r, TermId> {
    let depth = ctx.depth();
    let target_term = quote(ctx.cx_mut(), depth, value, QuoteMode::Folded)?;
    let key = key_of(ctx, target_term, 0).unwrap_or(Key::Any);
    let sought = Sought {
        key,
        target: value,
        stands_for,
        through_definitions: false,
    };
    Ok(abstract_in(ctx, term, &sought, 0, 0)?.0)
}

/// What a term is headed by, which an occurrence of the scrutinee has to be
/// headed by too. It keeps the walk from comparing every subterm.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Key {
    /// A definition, an `external` or an `axiom`.
    Global(GlobalId),
    /// A constructor.
    Ctor(CtorId),
    /// A type former.
    TypeCon(TypeConId),
    /// A local, by its index where the walk starts.
    Var(Ix),
    /// A projection of that field.
    Proj(u32),
    /// Any head: every subterm is compared. Only a type written out for an
    /// error looks so, where the value has no key.
    Any,
}

/// The key of a term that stands under `under` binders of its own: the head of
/// an application, or the term itself. A local is keyed by its index where
/// the walk starts, and one of those binders has no key.
fn key_of<'r>(ctx: &Ctx<'_, 'r>, term: TermId, under: u32) -> Option<Key> {
    match ctx.cx().store().term(term)? {
        Term::App(head, _) => key_of(ctx, head, under),
        Term::Global(global, ..) => Some(Key::Global(global)),
        Term::Ctor(ctor, ..) => Some(Key::Ctor(ctor)),
        Term::TypeCon(type_con, ..) => Some(Key::TypeCon(type_con)),
        Term::Var(ix) => ix.0.checked_sub(under).map(|outer| Key::Var(Ix(outer))),
        Term::Proj(_, field, _) => Some(Key::Proj(field)),
        _ => None,
    }
}

/// Whether a subterm under `under` binders of its own may be the scrutinee
/// sought: it has its key, or, where the walk reads through definitions, it
/// is a call of a definition with a body, which may compute to a term of
/// that key.
fn keyed<'r>(ctx: &Ctx<'_, 'r>, term: TermId, under: u32, sought: &Sought<'_, 'r>) -> bool {
    match key_of(ctx, term, under) {
        _ if sought.key == Key::Any => true,
        Some(found) if found == sought.key => true,
        Some(Key::Global(global)) if sought.through_definitions => ctx
            .cx()
            .signature()
            .global(global)
            .is_some_and(|decl| decl.has_body()),
        _ => false,
    }
}

/// What the walk that abstracts a scrutinee looks for, and what it puts in
/// its place.
struct Sought<'a, 'r> {
    /// The key of the scrutinee.
    key: Key,
    /// The scrutinee, where the walk starts.
    target: &'a Value<'r>,
    /// The index, where the walk starts, of the local that stands for the
    /// scrutinee: the motive's binder, or a binding the checker made.
    stands_for: u32,
    /// Whether a call of a definition may be the scrutinee computed. A
    /// `match` the checker finds stuck holds its scrutinee computed, while
    /// a type that names it keeps the call as it was written. The scrutinee
    /// of a `match` the program writes is the call as written.
    through_definitions: bool,
}

/// `term` with every subterm that has the key and converts with the
/// scrutinee replaced by the local that stands for it, and whether anything
/// was replaced. `under` counts the binders of `term` the walk has entered,
/// so the local is the variable `under` past its index there. The scrutinee
/// is a value of the context outside them, and occurs under them as often
/// as outside: in a tuple type or a function type of the result, and in a
/// `match` on it, whose branch hypotheses speak of it (`lang.md` 2.6). A
/// local function is taken as it is.
fn abstract_in<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    sought: &Sought<'_, 'r>,
    under: u32,
    rec: u32,
) -> Elab<'r, (TermId, bool)> {
    if rec >= MAX_PATH {
        return Ok((term, false));
    }
    let next = rec.saturating_add(1);
    let Some(node) = ctx.cx().store().term(term) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
    if keyed(ctx, term, under, sought) && is_scrutinee(ctx, term, sought.target, under)? {
        let ix = Ix(sought.stands_for.saturating_add(under));
        return Ok((ctx.add(Term::Var(ix), origin), true));
    }
    let made = match node {
        Term::App(head, args) => {
            let (head, head_changed) = abstract_in(ctx, head, sought, under, next)?;
            let (args, args_changed) = abstract_terms(ctx, args, sought, under, next)?;
            (head_changed || args_changed).then_some(Term::App(head, args))
        }
        Term::Proj(base, field, name) => {
            let (base, changed) = abstract_in(ctx, base, sought, under, next)?;
            changed.then_some(Term::Proj(base, field, name))
        }
        Term::Array(element, length) => {
            let (element, one) = abstract_in(ctx, element, sought, under, next)?;
            let (length, other) = abstract_in(ctx, length, sought, under, next)?;
            (one || other).then_some(Term::Array(element, length))
        }
        Term::Pi(telescope, result, class) => {
            let (telescope, bound, one) = abstract_telescope(ctx, telescope, sought, under, next)?;
            let (result, other) = abstract_in(ctx, result, sought, bound, next)?;
            (one || other).then_some(Term::Pi(telescope, result, class))
        }
        Term::Lam(telescope, body) => {
            let (telescope, bound, one) = abstract_telescope(ctx, telescope, sought, under, next)?;
            let (body, other) = abstract_in(ctx, body, sought, bound, next)?;
            (one || other).then_some(Term::Lam(telescope, body))
        }
        Term::TupleTy(telescope, class) => {
            let (telescope, _, changed) = abstract_telescope(ctx, telescope, sought, under, next)?;
            changed.then_some(Term::TupleTy(telescope, class))
        }
        Term::Tuple(ty, fields) => {
            let (ty, one) = abstract_in(ctx, ty, sought, under, next)?;
            let (fields, other) = abstract_terms(ctx, fields, sought, under, next)?;
            (one || other).then_some(Term::Tuple(ty, fields))
        }
        Term::Let(id) => {
            let Some(data) = ctx.cx().store().let_data(id) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            let (ty, one) = abstract_in(ctx, data.ty, sought, under, next)?;
            let (value, two) = abstract_in(ctx, data.value, sought, under, next)?;
            let (body, three) = abstract_in(ctx, data.body, sought, under.saturating_add(1), next)?;
            if one || two || three {
                let made = ctx.cx_mut().store_mut().add_let(LetData {
                    ty,
                    value,
                    body,
                    ..data
                });
                Some(Term::Let(made))
            } else {
                None
            }
        }
        Term::Match(id) => abstract_match(ctx, id, sought, under, next)?.map(Term::Match),
        _ => None,
    };
    match made {
        Some(node) => Ok((ctx.add(node, origin), true)),
        None => Ok((term, false)),
    }
}

/// [`abstract_in`] on each term of a range that stands where the range does.
fn abstract_terms<'r>(
    ctx: &mut Ctx<'_, 'r>,
    range: TermRange<TermId>,
    sought: &Sought<'_, 'r>,
    under: u32,
    rec: u32,
) -> Elab<'r, (TermRange<TermId>, bool)> {
    let written = ctx.cx().store().terms(range).to_vec();
    let mut made = Vec::with_capacity(written.len());
    let mut changed = false;
    for term in written {
        let (term, one) = abstract_in(ctx, term, sought, under, rec)?;
        changed |= one;
        made.push(term);
    }
    if !changed {
        return Ok((range, false));
    }
    Ok((ctx.cx_mut().store_mut().add_terms(&made), true))
}

/// [`abstract_in`] on the binders of a telescope, the type and the default of
/// binder `i` under `i` more binders; and the count of binders after all of
/// them, which is where a body under the telescope stands.
fn abstract_telescope<'r>(
    ctx: &mut Ctx<'_, 'r>,
    telescope: TelescopeId,
    sought: &Sought<'_, 'r>,
    under: u32,
    rec: u32,
) -> Elab<'r, (TelescopeId, u32, bool)> {
    let Some(written) = ctx
        .cx()
        .store()
        .telescope(telescope)
        .map(<[Binder]>::to_vec)
    else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let mut made = Vec::with_capacity(written.len());
    let mut changed = false;
    let mut here = under;
    for binder in written {
        let (ty, one) = abstract_in(ctx, binder.ty, sought, here, rec)?;
        let default = binder.default.map(|default| {
            let (default, other) = abstract_in(ctx, default, sought, here, rec)?;
            changed |= other;
            Ok::<_, ElabError<'r>>(default)
        })?;
        changed |= one;
        made.push(Binder {
            ty,
            default,
            ..binder
        });
        here = here.saturating_add(1);
    }
    if !changed {
        return Ok((telescope, here, false));
    }
    Ok((ctx.cx_mut().store_mut().add_telescope(&made), here, true))
}

/// [`abstract_in`] on a `match`: its scrutinee, its motive under its binder,
/// each branch's hypotheses under its fields and its body under both, and
/// the catch-all. A `match` on the scrutinee becomes one on the local that
/// stands for it, and the hypothesis of each branch, which speaks of the
/// scrutinee, speaks of that local (`lang.md` 2.6). `None` where nothing
/// was replaced.
fn abstract_match<'r>(
    ctx: &mut Ctx<'_, 'r>,
    id: MatchId,
    sought: &Sought<'_, 'r>,
    under: u32,
    rec: u32,
) -> Elab<'r, Option<MatchId>> {
    let Some(data) = ctx.cx().store().match_data(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let (scrutinee, mut changed) = abstract_in(ctx, data.scrutinee, sought, under, rec)?;
    let (motive, one) = abstract_in(ctx, data.motive, sought, under.saturating_add(1), rec)?;
    changed |= one;
    // The type the `match` holds of a proof stands where its scrutinee does.
    let of = match data.of {
        Some(of) => {
            let (of, one) = abstract_in(ctx, of, sought, under, rec)?;
            changed |= one;
            Some(of)
        }
        None => None,
    };
    // So does the proof a `match` on a quotient holds.
    let respects = match data.respects {
        Some(proof) => {
            let (proof, one) = abstract_in(ctx, proof, sought, under, rec)?;
            changed |= one;
            Some(proof)
        }
        None => None,
    };
    let written = ctx.cx().store().branches(data.branches).to_vec();
    let mut branches = Vec::with_capacity(written.len());
    for branch in written {
        let fields =
            lus_term::children::branch_fields(ctx.cx().store(), ctx.cx().signature(), &branch)?;
        let (hypotheses, bound, one) = abstract_telescope(
            ctx,
            branch.hypotheses,
            sought,
            under.saturating_add(fields),
            rec,
        )?;
        let (body, other) = abstract_in(ctx, branch.body, sought, bound, rec)?;
        changed |= one || other;
        branches.push(BranchData {
            hypotheses,
            body,
            ..branch
        });
    }
    let default = match data.default {
        Some(default) => {
            let (default, one) = abstract_in(ctx, default, sought, under, rec)?;
            changed |= one;
            Some(default)
        }
        None => None,
    };
    // The arguments of the scrutinee's type stand where it does.
    let invert = match data.invert {
        Some(invert) => {
            let written: Vec<TermId> = ctx.cx().store().terms(invert).to_vec();
            let mut made = Vec::with_capacity(written.len());
            for term in written {
                let (term, one) = abstract_in(ctx, term, sought, under, rec)?;
                changed |= one;
                made.push(term);
            }
            Some(ctx.cx_mut().store_mut().add_terms(&made))
        }
        None => None,
    };
    if !changed {
        return Ok(None);
    }
    let branches = ctx.cx_mut().store_mut().add_branches(&branches);
    Ok(Some(ctx.cx_mut().store_mut().add_match(MatchData {
        scrutinee,
        motive,
        branches,
        default,
        of,
        respects,
        invert,
        ..data
    })))
}

/// `value` with every place that is `target` read as the local at `level`,
/// where the checker stands: the walk of a motive (`lang.md` 2.6), with a
/// binding the checker made for the scrutinee in place of the motive's
/// binder. `None` where `value` does not mention `target`.
pub(crate) fn read_as_local<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value: &Value<'r>,
    target: &Value<'r>,
    level: Lvl,
) -> Elab<'r, Option<Value<'r>>> {
    let depth = ctx.depth();
    let Some(stands_for) = level.to_index(depth) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let written = ctx.quote(value)?;
    let target_term = quote(ctx.cx_mut(), depth, target, QuoteMode::Folded)?;
    let Some(key) = key_of(ctx, target_term, 0) else {
        return Ok(None);
    };
    let sought = Sought {
        key,
        target,
        stands_for: stands_for.0,
        through_definitions: true,
    };
    let (read, changed) = abstract_in(ctx, written, &sought, 0, 0)?;
    if !changed {
        return Ok(None);
    }
    Ok(Some(ctx.eval(read)?))
}

/// Whether a subterm of the motive, under `under` binders of its own, is the
/// scrutinee, by conversion. The binders stand for fresh variables, which the
/// scrutinee never mentions. Nothing unknown is solved by the question.
fn is_scrutinee<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    target: &Value<'r>,
    under: u32,
) -> Elab<'r, bool> {
    let depth = ctx.depth();
    let mut env = *ctx.env();
    for at in 0..under {
        env = env.push(
            ctx.cx().region(),
            Value::var(Lvl(depth.0.saturating_add(at))),
        );
    }
    let value = ctx.eval_in(&env, term)?;
    let at = ConvAt {
        depth: Lvl(depth.0.saturating_add(under)),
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

/// Whether every argument of every application has the type its parameter
/// asks for, under binders too: the check that the abstracted motive still
/// types (`lang.md` 2.6). An answer the checker cannot give counts as no.
fn args_fit<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId) -> Elab<'r, bool> {
    let mut locals = ctx.scope_locals();
    let mut levels = std::mem::replace(ctx.levels_mut(), LevelGraph::new());
    let answer = fits_in(ctx, &mut levels, &mut locals, term, 0);
    *ctx.levels_mut() = levels;
    Ok(answer.unwrap_or(false))
}

/// [`args_fit`] on one term that stands under `locals`.
fn fits_in<'r>(
    ctx: &mut Ctx<'_, 'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    term: TermId,
    rec: u32,
) -> Result<bool, CoreError> {
    if rec >= MAX_PATH {
        return Ok(false);
    }
    let next = rec.saturating_add(1);
    let node = ctx.cx().store().term(term).ok_or(CoreError::BadId)?;
    match node {
        Term::App(head, args) => {
            let written = ctx.cx().store().terms(args).to_vec();
            if !fits_in(ctx, levels, locals, head, next)? {
                return Ok(false);
            }
            for arg in &written {
                if !fits_in(ctx, levels, locals, *arg, next)? {
                    return Ok(false);
                }
            }
            let depth = locals.depth();
            fits_its_binders(ctx, levels, locals, depth, head, &written)
        }
        Term::Proj(base, ..) => fits_in(ctx, levels, locals, base, next),
        Term::Tuple(ty, fields) => {
            let written = ctx.cx().store().terms(fields).to_vec();
            if !fits_in(ctx, levels, locals, ty, next)? {
                return Ok(false);
            }
            for field in &written {
                if !fits_in(ctx, levels, locals, *field, next)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Term::Pi(telescope, body, _) | Term::Lam(telescope, body) => {
            let here = locals.len();
            let answer = binders_fit(ctx, levels, locals, telescope, next).and_then(|fit| {
                if fit {
                    fits_in(ctx, levels, locals, body, next)
                } else {
                    Ok(false)
                }
            });
            locals.truncate(here);
            answer
        }
        Term::TupleTy(telescope, _) => {
            let here = locals.len();
            let answer = binders_fit(ctx, levels, locals, telescope, next);
            locals.truncate(here);
            answer
        }
        Term::Let(id) => {
            let data = ctx.cx().store().let_data(id).ok_or(CoreError::BadId)?;
            if !fits_in(ctx, levels, locals, data.ty, next)?
                || !fits_in(ctx, levels, locals, data.value, next)?
            {
                return Ok(false);
            }
            let ty = eval(ctx.cx(), locals.env(), data.ty)?;
            let value = eval(ctx.cx(), locals.env(), data.value)?;
            let here = locals.len();
            locals.push_defined(ty, value);
            let answer = fits_in(ctx, levels, locals, data.body, next);
            locals.truncate(here);
            answer
        }
        _ => Ok(true),
    }
}

/// [`fits_in`] on the type of each binder of a telescope, each one brought
/// into scope after its type is read. The caller takes them out again.
fn binders_fit<'r>(
    ctx: &mut Ctx<'_, 'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    telescope: TelescopeId,
    rec: u32,
) -> Result<bool, CoreError> {
    let binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    for binder in &binders {
        if !fits_in(ctx, levels, locals, binder.ty, rec)? {
            return Ok(false);
        }
        let ty = eval(ctx.cx(), locals.env(), binder.ty)?;
        locals.push_bound(ty);
    }
    Ok(true)
}

/// The arguments of one application against the binders of its head's type.
fn fits_its_binders<'r>(
    ctx: &mut Ctx<'_, 'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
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
    let mut env = closure.env;
    for (binder, arg) in binders.iter().zip(args) {
        let wanted = eval(ctx.cx(), &env, binder.ty)?;
        let found = type_of(ctx.cx_mut(), levels, locals, *arg)?;
        if !convert_at(ctx.cx_mut(), levels, at, &found, &wanted, &mut NoSolving, 0)?.is_equal() {
            return Ok(false);
        }
        let value = eval(ctx.cx(), locals.env(), *arg)?;
        env = env.push(ctx.cx().region(), value);
    }
    Ok(true)
}

/// What every step past the motive needs about the scrutinee and the motive.
struct Shape<'a, 'r> {
    /// The scrutinee as the `Match` carries it: always a path.
    scrutinee: TermId,
    /// The scrutinee as the caller gave it.
    subject: &'a Subject<'r>,
    /// The text of a scrutinee that is a path, which names the fields a
    /// pattern leaves out in it (`lang.md` 2.10). `None` for any other
    /// scrutinee: a field left out there stays in the binding with no name.
    text: Option<String>,
    /// The name of the binding the checker makes for a scrutinee that is not
    /// a path: the text of the scrutinee, which no source name reaches.
    bound_name: Name,
    /// The level of a scrutinee that is a variable nothing has defined, which
    /// each branch defines as its constructor.
    learns: Option<Lvl>,
    /// The level of the binding the checker made, when it made one.
    bound: Option<Lvl>,
    /// The level of a name a binding gave a value, and the cell of the value
    /// it is glued to, which each branch defines as its constructor while the
    /// value stays as it was.
    named: Option<(Lvl, usize)>,
    /// True when the scrutinee is a binding: a name bound to a value, or the
    /// binding the checker made. A pattern on it takes apart the value it
    /// was given (`lang.md` 2.7).
    binding: bool,
    /// The scrutinee as a value, where the `Match` stands.
    inner_value: Value<'r>,
    /// The value the scrutinee had before the `match`: the call itself for
    /// one that is not a path, which the hypothesis of a branch speaks of
    /// (`lang.md` 2.6).
    value: Value<'r>,
    /// Its type, written out where the binding stands.
    outer_ty: TermId,
    /// The environment the `Match` stands in.
    env_match: Env<'r>,
    /// The depth the `Match` stands at, where `scrutinee` is written.
    depth_match: Lvl,
    /// The name of the motive's binder.
    motive_name: Name,
    /// The motive, under that binder.
    motive_term: TermId,
    /// True when the expected type keeps the scrutinee because the abstracted
    /// type does not check (`lang.md` 2.6), which a mismatch in a branch says.
    unrefined: bool,
    /// The type of the scrutinee where the `Match` stands, when it is a
    /// claim: what the `Match` holds to read the indices of a proof by.
    of: Option<TermId>,
}

impl<'r> Shape<'_, 'r> {
    /// The level of the scrutinee when it is a variable nothing has defined
    /// yet, which is the one that learns what a branch says it is.
    fn variable(&self) -> Option<Lvl> {
        self.learns.or(self.bound)
    }

    /// The type of one branch: the motive applied to the scrutinee as that
    /// branch knows it.
    fn expected(&self, ctx: &mut Ctx<'_, 'r>, known: &Value<'r>) -> Elab<'r, Value<'r>> {
        ctx.eval_in(
            &self.env_match.push(ctx.cx().region(), *known),
            self.motive_term,
        )
    }
}

/// The level of a value that is a bare variable with no definition in force:
/// one a branch can define as its constructor.
fn undefined_variable<'r>(ctx: &Ctx<'_, 'r>, value: &Value<'r>) -> Option<Lvl> {
    match value {
        Value::Rigid(Head::Var(level), spine)
            if spine.is_empty() && ctx.cx().def(*level).is_none() =>
        {
            Some(*level)
        }
        _ => None,
    }
}

/// Wraps the `Match` in the binding the checker made for the scrutinee, when
/// it made one.
fn close_binding<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    term: TermId,
) -> Elab<'r, TermId> {
    if shape.bound.is_none() {
        return Ok(term);
    }
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: shape.bound_name,
        ty: shape.outer_ty,
        written: Written::None,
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
///
/// # Mirrors
///
/// `lus_kernel::matching::type_of_match` checks this again: which constructors
/// fit and which have a branch (`lang.md` 2.6).
fn inductive<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    (type_con, levels): (TypeConId, lus_core::value::Levels<'r>),
    applied: &[Value<'r>],
    cases: &[Case],
    at: Origin,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, TermId> {
    let Some(decl) = ctx.cx().signature().type_con(type_con).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let arity = ctx.cx().store().telescope_len(decl.own_params) as usize;
    if applied.len() < arity {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let given: Vec<Value> = applied.iter().take(arity).cloned().collect();
    let params = Params::of(ctx, (type_con, levels), &given);
    let indices: Vec<Value> = applied.iter().skip(arity).cloned().collect();
    let ctors = decl.ctors.clone();

    // 3. Which constructors fit.
    let mut fits: Vec<Fit> = Vec::with_capacity(ctors.len());
    for ctor in &ctors {
        fits.push(probe(ctx, *ctor, params, &indices, shape.subject.origin)?);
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
                // constructor would, and a `_` on a field is never this
                // warning (`lang.md` 2.6). The branch is taken as written.
                if let [only] = free[..]
                    && !shape.subject.from_field
                    && let Some(ctor) = ctors.get(only).copied()
                {
                    let spelled = one_constructor(ctx, case.pat, ctor);
                    ctx.spell(spelled);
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
        let data = branch(ctx, shape, ctor, params, &indices, case, &mut *rest)?;
        made.push((position, data));
    }
    // The branches of the core term are in declaration order, whatever the
    // source order was.
    made.sort_by_key(|(position, _)| *position);
    let branches: Vec<BranchData> = made.into_iter().map(|(_, data)| data).collect();
    let range = ctx.cx_mut().store_mut().add_branches(&branches);
    let place = match &shape.subject.place {
        Some(placed) => {
            let at_term = ctx.quote(&placed.at)?;
            let (access, _, _) =
                crate::tokens::at_path(ctx, placed.token.root, &placed.token.steps, at)?;
            Some(lus_term::term::InPlace {
                at: at_term,
                access,
            })
        }
        None => None,
    };
    // Which constructor proved a claim is no data: a `match` on a proof
    // gives a claim, refutes, or takes apart a claim of at most one
    // constructor whose fields are claims or values its indices fix, that
    // do not name it (rule 4 of `lang.md` 1.3).
    if shape.of.is_some()
        && (!branches.is_empty() || default_body.is_some())
        && !lus_core::class::taken_apart_anywhere(ctx.cx(), type_con)?
    {
        let whole = shape.expected(ctx, &shape.inner_value)?;
        let whole = ctx.force(&whole)?;
        if !matches!(whole, Value::Flex(..)) && !ctx.is_claim(&whole) {
            return Err(data_out_of_a_match(ctx, &shape.subject.ty, &whole, at));
        }
    }
    // A `match` on a proof of `Equal` whose branch is cast along it is the
    // primitive cast, where the branch refines a variable that neither its
    // body nor the motive names (`lang.md` 1.5).
    if place.is_none()
        && default_body.is_none()
        && let [only] = branches.as_slice()
        && let Some(cast) = as_cast(ctx, shape, type_con, only, at)?
    {
        return Ok(cast);
    }
    // A `match` on a quotient holds the proof that its branch gives one
    // value for two related values (`lang.md` 2.6).
    let respects = crate::quotient::respects(
        ctx,
        (type_con, params.values),
        shape.motive_term,
        (&branches, default_body),
        at,
    )?;
    // The arguments of the scrutinee's type, kept where the type has one
    // constructor and it has no field: the `match` is then that
    // constructor's branch once these indices are the constructor's
    // (`lang.md` 2.3).
    let fieldless = match ctors.as_slice() {
        [only] => {
            let decl = ctx.cx().signature().ctor(*only).copied();
            let decl = decl.ok_or(ElabError::Core(CoreError::BadId))?;
            ctx.cx().store().telescope_len(decl.own_fields) == 0
        }
        _ => false,
    };
    let invert = if fieldless {
        let mut args = Vec::with_capacity(applied.len());
        for value in applied {
            args.push(ctx.quote(value)?);
        }
        Some(ctx.cx_mut().store_mut().add_terms(&args))
    } else {
        None
    };
    let id = ctx.cx_mut().store_mut().add_match(MatchData {
        scrutinee: shape.scrutinee,
        type_con: Some(type_con),
        motive_name: shape.motive_name,
        motive: shape.motive_term,
        branches: range,
        default: default_body,
        on_a_binding: shape.named.is_some(),
        place,
        of: shape.of,
        respects,
        invert,
    });
    Ok(ctx.add(Term::Match(id), at))
}

/// The primitive cast a `match` on a proof of `Equal(T, a, b)` is, where its
/// one branch refined `b` to `a`, or `a` to `b`: `cast(F(a), F(b), ap(F,
/// a, b, e), body)`, with `F` the motive read as a function of the refined
/// side, and the other way with `symmetry` (`lang.md` 1.5). `None` where
/// the motive is a claim, the branch keeps a hypothesis, the side refined
/// is no variable, or the body or the motive names it or the proof.
fn as_cast<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    type_con: TypeConId,
    branch: &BranchData,
    at: Origin,
) -> Elab<'r, Option<TermId>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(eq), Some(sym)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.global(Known::PreludeSymmetry),
    ) else {
        return Ok(None);
    };
    if eq != type_con || shape.of.is_none() {
        return Ok(None);
    }
    // The branch stands under its hypotheses, the one about the scrutinee
    // among them; a body that names none of them stands outside it too.
    let kept = ctx.cx().store().telescope_len(branch.hypotheses);
    let Value::TypeCon(_, sides, ..) = ctx.force(&shape.subject.ty)? else {
        return Ok(None);
    };
    let [ty, left, right] = sides.as_slice() else {
        return Ok(None);
    };
    let (ty, left, right) = (*ty, *left, *right);
    let whole = shape.expected(ctx, &shape.inner_value)?;
    if ctx.is_claim(&whole) {
        return Ok(None);
    }
    let depth = shape.depth_match;
    // The side the branch refined: a variable nothing defines.
    let refined = |ctx: &Ctx<'_, 'r>, side: &Value<'r>| match side {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() && level.0 < depth.0 => {
            Some(*level)
        }
        _ => {
            let _ = ctx;
            None
        }
    };
    let forward = refined(ctx, &ctx.force(&right)?);
    let backward = refined(ctx, &ctx.force(&left)?);
    let (refined_level, forward) = match (forward, backward) {
        (Some(level), _) => (level, true),
        (None, Some(level)) => (level, false),
        (None, None) => return Ok(None),
    };
    let inside = Lvl(depth.0.saturating_add(kept));
    if names_level(ctx, branch.body, inside, refined_level, 0)? {
        return Ok(None);
    }
    for hypothesis in depth.0..inside.0 {
        if names_level(ctx, branch.body, inside, Lvl(hypothesis), 0)? {
            return Ok(None);
        }
    }
    let body_out = lus_core::weaken::rename(ctx.cx_mut(), branch.body, inside, &mut |Ix(ix)| {
        ix.checked_sub(kept).map(Ix).ok_or(CoreError::Malformed)
    })?;
    // A local whose type names the refined side is read in the branch at
    // the other side: the body would not have the type of the cast outside
    // it. The proof itself is the one that may.
    let proof_level = match ctx.cx().store().term(shape.scrutinee) {
        Some(Term::Var(Ix(ix))) => depth.0.checked_sub(ix.saturating_add(1)),
        _ => None,
    };
    let types = ctx.types_in_scope();
    for (level, local) in types.iter().enumerate() {
        let level = u32::try_from(level).unwrap_or(u32::MAX);
        if level == refined_level.0 || Some(level) == proof_level {
            continue;
        }
        let written = ctx.quote(local)?;
        if names_level(ctx, written, depth, refined_level, 0)? {
            return Ok(None);
        }
    }
    // The motive as a function of the refined side: it stands under the
    // scrutinee, which it must not name.
    let motive = shape.motive_term;
    let scope = Lvl(depth.0.saturating_add(1));
    if names_level(ctx, motive, scope, depth, 0)? {
        return Ok(None);
    }
    let body = lus_core::weaken::rename(ctx.cx_mut(), motive, scope, &mut |Ix(ix)| {
        let level = depth.0.checked_sub(ix).ok_or(CoreError::BadId)?;
        if level == refined_level.0 {
            return Ok(Ix(0));
        }
        Ok(Ix(depth.0.checked_sub(level).ok_or(CoreError::BadId)?))
    })?;
    let ty_term = ctx.quote(&ty)?;
    let nameless = ctx.no_name();
    let telescope = ctx.cx_mut().store_mut().add_telescope(&[Binder::new(
        nameless,
        ty_term,
        Written::None,
        false,
    )]);
    let family = ctx.add(Term::Lam(telescope, body), at);
    // The motive is a type, so the family gives a sort.
    let mut locals = ctx.scope_locals();
    let whole_term = ctx.quote(&whole)?;
    let sort = {
        let (cx, levels) = ctx.core_mut();
        type_of(cx, levels, &mut locals, whole_term)
    };
    let Ok(sort) = sort else {
        return Ok(None);
    };
    if !matches!(ctx.force(&sort)?, Value::Sort(..)) {
        return Ok(None);
    }
    let left_term = ctx.quote(&left)?;
    let right_term = ctx.quote(&right)?;
    let proof = shape.scrutinee;
    let (from_side, to_side, along) = if forward {
        (left_term, right_term, proof)
    } else {
        let args = ctx
            .cx_mut()
            .store_mut()
            .add_terms(&[ty_term, left_term, right_term, proof]);
        let head = ctx.add_mention(lus_core::make::Head::Global(sym), at);
        (right_term, left_term, ctx.add(Term::App(head, args), at))
    };
    // The proof the cast is along has no level of its own: `congruence` at a
    // sort would put every motive below one level (`lang.md` 1.4).
    let equal = ctx.cx_mut().store_mut().add_ap(
        lus_term::term::ApData {
            family,
            left: from_side,
            right: to_side,
            eq: along,
        },
        at,
    );
    // The motive at each side, as a binding of the side: no lambda is
    // written in the types, since one would capture what the motive names
    // of the scope (`lang.md` 2.5).
    let at_side = |ctx: &mut Ctx<'_, 'r>, side: TermId| {
        let id = ctx.cx_mut().store_mut().add_let(LetData {
            name: nameless,
            ty: ty_term,
            written: Written::None,
            value: side,
            body,
        });
        ctx.add(Term::Let(id), at)
    };
    let from = at_side(ctx, from_side);
    let to = at_side(ctx, to_side);
    let cast = ctx.cx_mut().store_mut().add_cast(
        lus_term::term::CastData {
            from,
            to,
            eq: equal,
            value: body_out,
        },
        at,
    );
    Ok(Some(cast))
}

/// Whether `term`, standing under `depth` binders, names the variable at
/// `level`.
fn names_level<'r>(
    ctx: &Ctx<'_, 'r>,
    term: TermId,
    depth: Lvl,
    level: Lvl,
    rec: u32,
) -> Elab<'r, bool> {
    if rec >= MAX_DEPTH {
        return Err(ElabError::Core(CoreError::TooDeep));
    }
    let Some(node) = ctx.cx().store().term(term) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    match node {
        Term::Var(Ix(ix)) => return Ok(depth.0.checked_sub(ix.saturating_add(1)) == Some(level.0)),
        // An unknown may name any variable of its scope.
        Term::Meta(_) | Term::MetaIn(..) => return Ok(true),
        Term::Decided(_) => return Ok(false),
        _ => {}
    }
    let children = lus_term::children::children(ctx.cx().store(), ctx.cx().signature(), node)?;
    for child in children {
        let under = Lvl(depth.0.saturating_add(child.binders));
        if names_level(ctx, child.term, under, level, rec.saturating_add(1))? {
            return Ok(true);
        }
    }
    Ok(false)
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
///
/// # Mirrors
///
/// `lus_kernel::matching::fits` checks this again: a constructor fits the
/// indices of the scrutinee's type (`lang.md` 2.6).
fn probe<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ctor: CtorId,
    params: Params<'_, 'r>,
    indices: &[Value<'r>],
    origin: Origin,
) -> Elab<'r, Fit> {
    let here = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let fields = open_declared(ctx, ctor, params)?;
        let answer = index_answer(ctx, ctor, params, &fields, indices, origin)?;
        // The two values mention the fields, which go out of scope below, so
        // they are written out here.
        Ok(match answer {
            Answer::Yes => Probed::Yes,
            Answer::No(left, right) => Probed::No(written(ctx, &left)?.0, written(ctx, &right)?.0),
            Answer::Open(left, right, _) => {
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

/// Whether a constructor fits the indices of a type, as rule 5 of
/// `lang.md` 1.3 counts it: index unification says it fits, or stops at an
/// equation no rule settles. An index that is still an unknown is an error.
///
/// # Mirrors
///
/// `lus_kernel::matching::reached` checks this again: which constructors a
/// match reaches (`lang.md` 1.3).
pub(crate) fn fits<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ctor: CtorId,
    params: Params<'_, 'r>,
    indices: &[Value<'r>],
    origin: Origin,
) -> Elab<'r, bool> {
    Ok(matches!(
        probe(ctx, ctor, params, indices, origin)?,
        Fit::Yes
    ))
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
/// `Ctx::show` forces first, so `natural_sum(a, b)` would come out as the `match` its
/// body unfolds to. Here the value is forced through solved metas and defined
/// variables only and quoted `Folded`, so an index reads as the program wrote
/// it. The unknown is read off that same term.
fn written<'r>(ctx: &mut Ctx<'_, 'r>, value: &Value<'r>) -> Elab<'r, (String, Option<MetaId>)> {
    let depth = ctx.depth();
    let value = force_at_with(ctx.cx(), *value, 0, Unfolding::No)?;
    let term = quote(ctx.cx_mut(), depth, &value, QuoteMode::Folded)?;
    let unknown = has_unsolved_meta(ctx.cx(), term);
    let names = ctx.names();
    Ok((ctx.print(term, &names), unknown))
}

/// The fields of a constructor as `Bound` locals with their declared names:
/// what the probe needs, before any pattern is read.
fn open_declared<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ctor: CtorId,
    params: Params<'_, 'r>,
) -> Elab<'r, Vec<Value<'r>>> {
    let binders = field_binders(ctx, ctor)?;
    let mut env = params.env;
    let mut values = Vec::with_capacity(binders.len());
    for binder in &binders {
        let ty = ctx.eval_in(&env, binder.ty)?;
        let level = ctx.push_bound(None, binder.name, ty, Some(binder.mark_shim()));
        let value = Value::var(level);
        env = env.push(ctx.cx().region(), value);
        values.push(value);
    }
    Ok(values)
}

/// The binders of a constructor's fields, under the parameters of its type.
fn field_binders<'r>(ctx: &Ctx<'_, 'r>, ctor: CtorId) -> Elab<'r, Vec<Binder>> {
    let Some(decl) = ctx.cx().signature().ctor(ctor) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(binders) = ctx.cx().store().telescope(decl.own_fields) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    Ok(binders.to_vec())
}

/// What index unification answered for a branch.
enum Answer<'r> {
    /// Every equation held, and what it solved is in force.
    Yes,
    /// Two indices clash.
    No(Value<'r>, Value<'r>),
    /// An equation no rule settles, as the unifier held it (the constructor's
    /// side first), and then the equations the branch keeps as hypotheses:
    /// that one and every one after it, up to the first whose two sides have
    /// two types (`lang.md` 2.6). What the equations before it solved is in
    /// force; these are not.
    Open(Value<'r>, Value<'r>, Vec<OpenEquation<'r>>),
}

/// One equation of indices, as a branch whose unification stopped keeps it:
/// `Equal(ty, scrutinee, ctor)`. Each side has its own type, read where its
/// telescope puts it: once an equation stays open, a later one whose type
/// mentions it can have two sides of two types (`lang.md` 2.6).
#[derive(Clone)]
struct OpenEquation<'r> {
    /// The side of the scrutinee's type.
    scrutinee: Value<'r>,
    /// The type of that side.
    scrutinee_ty: Value<'r>,
    /// The side of the constructor's result type.
    ctor: Value<'r>,
    /// The type of that side.
    ctor_ty: Value<'r>,
}

/// Index unification between the constructor's result indices, under its
/// fields, and the indices of the scrutinee's type.
///
/// The equations are taken one at a time, left to right, so that the ones
/// before an open equation stay solved (`lang.md` 2.6). Two applications of
/// one constructor are split here into the equations of their fields, so
/// that an open field leaves the fields before it solved and the ones after
/// it kept, as the rule of 2.6 reads them. Every definition made here is the
/// caller's to pop.
fn index_answer<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ctor: CtorId,
    params: Params<'_, 'r>,
    fields: &[Value<'r>],
    indices: &[Value<'r>],
    origin: Origin,
) -> Elab<'r, Answer<'r>> {
    let Some(decl) = ctx.cx().signature().ctor(ctor) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(owner) = ctx.cx().signature().type_con(decl.type_con) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let written = ctx.cx().store().terms(decl.own_result_indices).to_vec();
    let Some(index_binders) = ctx
        .cx()
        .store()
        .telescope(owner.own_indices)
        .map(<[Binder]>::to_vec)
    else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    if written.len() != indices.len() || index_binders.len() != indices.len() {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let env = params.env.extend(ctx.cx().region(), fields.iter().cloned());
    let mut scrutinee_env = params.env;
    let mut ctor_env = scrutinee_env;
    let mut queue: VecDeque<OpenEquation> = VecDeque::new();
    for ((term, index), binder) in written.iter().zip(indices.iter()).zip(&index_binders) {
        // The type of an index is read at the indices before it, where the
        // telescope of the type former puts it: the scrutinee's side at the
        // scrutinee's indices, the constructor's side at its own.
        let ctor = ctx.eval_in(&env, *term)?;
        let scrutinee_ty = ctx.eval_in(&scrutinee_env, binder.ty)?;
        let ctor_ty = ctx.eval_in(&ctor_env, binder.ty)?;
        scrutinee_env = scrutinee_env.push(ctx.cx().region(), *index);
        ctor_env = ctor_env.push(ctx.cx().region(), ctor);
        queue.push_back(OpenEquation {
            scrutinee: *index,
            scrutinee_ty,
            ctor,
            ctor_ty,
        });
    }
    let mut steps: u32 = 0;
    while let Some(equation) = queue.pop_front() {
        steps = steps.saturating_add(1);
        if steps >= MAX_DEPTH {
            return Err(ElabError::Core(CoreError::TooDeep));
        }
        if let Some(pairs) = same_constructor(ctx, &equation)? {
            for pair in pairs.into_iter().rev() {
                queue.push_front(pair);
            }
            continue;
        }
        let pair = Equation {
            left: equation.ctor,
            right: equation.scrutinee,
            ty: Some(equation.scrutinee_ty),
        };
        match unify_in(ctx, origin, &[pair])? {
            Indices::Yes(_) => {}
            Indices::No { left, right } => return Ok(Answer::No(left, right)),
            Indices::Open { left, right } => {
                let mut kept = Vec::with_capacity(queue.len().saturating_add(1));
                for one in std::iter::once(equation).chain(queue) {
                    // A hypothesis equates two values of one type: the first
                    // equation whose sides have two types ends the list, with
                    // every one after it (`lang.md` 2.6).
                    if !same_type(ctx, origin, &one)? {
                        break;
                    }
                    kept.push(one);
                }
                return Ok(Answer::Open(left, right, kept));
            }
        }
    }
    Ok(Answer::Yes)
}

/// The equations of the fields when both sides of `equation` are one
/// constructor applied to all its fields, or two tuples of one length, each
/// side typed by its own telescope; a closed number counts as `successor` against
/// that constructor (`lang.md` 2.6). The kernel splits the same pairs, so the
/// equations a stuck branch keeps are the ones it reads. `None` for anything
/// else, which the unifier then reads whole.
fn same_constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    equation: &OpenEquation<'r>,
) -> Elab<'r, Option<Vec<OpenEquation<'r>>>> {
    let scrutinee = ctx.force(&equation.scrutinee)?;
    let other = ctx.force(&equation.ctor)?;
    let builtins = *ctx.cx().signature().builtins();
    match (&scrutinee, &other) {
        (Value::Ctor(one, mine, mine_at), Value::Ctor(two, theirs, their_at)) if one == two => {
            let Some(decl) = ctx.cx().signature().ctor(*one) else {
                return Ok(None);
            };
            let Some(owner) = ctx.cx().signature().type_con(decl.type_con) else {
                return Ok(None);
            };
            let params = ctx.cx().store().telescope_len(owner.own_params) as usize;
            let Some(binders) = ctx
                .cx()
                .store()
                .telescope(decl.own_fields)
                .map(<[Binder]>::to_vec)
            else {
                return Ok(None);
            };
            let whole = params.saturating_add(binders.len());
            if mine.len() != whole || theirs.len() != whole {
                return Ok(None);
            }
            // Each side's fields are typed by its own parameters and its own
            // fields before them.
            let mut left_env = lus_core::eval::former_env(ctx.cx(), decl.type_con, *mine_at)
                .extend(ctx.cx().region(), mine.iter().take(params).cloned());
            let mut right_env = lus_core::eval::former_env(ctx.cx(), decl.type_con, *their_at)
                .extend(ctx.cx().region(), theirs.iter().take(params).cloned());
            let mut pairs = Vec::with_capacity(binders.len());
            let fields = mine.iter().skip(params).zip(theirs.iter().skip(params));
            for (binder, (left, right)) in binders.iter().zip(fields) {
                let scrutinee_ty = ctx.eval_in(&left_env, binder.ty)?;
                let ctor_ty = ctx.eval_in(&right_env, binder.ty)?;
                left_env = left_env.push(ctx.cx().region(), *left);
                right_env = right_env.push(ctx.cx().region(), *right);
                pairs.push(OpenEquation {
                    scrutinee: *left,
                    scrutinee_ty,
                    ctor: *right,
                    ctor_ty,
                });
            }
            Ok(Some(pairs))
        }
        // Two tuples of one length give an equation for each pair of fields,
        // as two applications of one constructor do.
        (Value::Tuple(_, mine), Value::Tuple(_, theirs)) if mine.len() == theirs.len() => {
            let left_ty = ctx.force(&equation.scrutinee_ty)?;
            let right_ty = ctx.force(&equation.ctor_ty)?;
            let (Value::TupleTy(left_closure, _), Value::TupleTy(right_closure, _)) =
                (&left_ty, &right_ty)
            else {
                return Ok(None);
            };
            let (Some(left_binders), Some(right_binders)) = (
                ctx.cx().store().telescope(left_closure.telescope),
                ctx.cx().store().telescope(right_closure.telescope),
            ) else {
                return Ok(None);
            };
            let left_binders = left_binders.to_vec();
            let right_binders = right_binders.to_vec();
            if left_binders.len() != mine.len() || right_binders.len() != theirs.len() {
                return Ok(None);
            }
            let mut left_env = left_closure.env;
            let mut right_env = right_closure.env;
            let mut pairs = Vec::with_capacity(mine.len());
            let binders = left_binders.iter().zip(&right_binders);
            for ((left_binder, right_binder), (left, right)) in
                binders.zip(mine.iter().zip(theirs.iter()))
            {
                let scrutinee_ty = ctx.eval_in(&left_env, left_binder.ty)?;
                let ctor_ty = ctx.eval_in(&right_env, right_binder.ty)?;
                left_env = left_env.push(ctx.cx().region(), *left);
                right_env = right_env.push(ctx.cx().region(), *right);
                pairs.push(OpenEquation {
                    scrutinee: *left,
                    scrutinee_ty,
                    ctor: *right,
                    ctor_ty,
                });
            }
            Ok(Some(pairs))
        }
        (Value::Nat(number), Value::Ctor(id, args, ..))
        | (Value::Ctor(id, args, ..), Value::Nat(number))
            if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(*id) =>
        {
            let (Some(before), Some(nat), [inner]) = (
                lus_core::nat::pred(number),
                builtins.type_con(Known::PreludeNatural),
                args.as_ref(),
            ) else {
                return Ok(None);
            };
            let before = Value::Nat(ctx.cx().region().nat(before));
            let (left, right) = if matches!(scrutinee, Value::Nat(_)) {
                (before, *inner)
            } else {
                (*inner, before)
            };
            let ty =
                lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
            Ok(Some(vec![OpenEquation {
                scrutinee: left,
                scrutinee_ty: ty,
                ctor: right,
                ctor_ty: ty,
            }]))
        }
        _ => Ok(None),
    }
}

/// Whether the two sides of an equation have one type, by conversion, with
/// nothing unknown solved by the question. An answer the checker cannot give
/// counts as no, which ends the hypotheses there.
fn same_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    equation: &OpenEquation<'r>,
) -> Elab<'r, bool> {
    let at = ConvAt {
        depth: ctx.depth(),
        mode: ConvMode::Full,
        origin,
    };
    let mut levels = std::mem::replace(ctx.levels_mut(), LevelGraph::new());
    let answer = convert_at(
        ctx.cx_mut(),
        &mut levels,
        at,
        &equation.scrutinee_ty,
        &equation.ctor_ty,
        &mut NoSolving,
        0,
    );
    *ctx.levels_mut() = levels;
    Ok(answer.is_ok_and(|conv| conv.is_equal()))
}

/// The parameters of the type a `match` takes apart, and the environment
/// the declarations of its constructors are read in: at the levels of that
/// type, with the parameters pushed (`lang.md` 1.4).
#[derive(Clone, Copy)]
pub(crate) struct Params<'a, 'r> {
    /// The parameters.
    pub(crate) values: &'a [Value<'r>],
    /// What the fields and the indices of a result are read in.
    pub(crate) env: Env<'r>,
    /// The levels of the type: a constructor of it stands at them.
    pub(crate) levels: lus_core::value::Levels<'r>,
}

impl<'a, 'r> Params<'a, 'r> {
    /// The parameters `values` of the former `id` at the levels `levels`.
    pub(crate) fn of(
        ctx: &Ctx<'_, 'r>,
        (id, levels): (TypeConId, lus_core::value::Levels<'r>),
        values: &'a [Value<'r>],
    ) -> Params<'a, 'r> {
        let env = lus_core::eval::former_env(ctx.cx(), id, levels);
        Params {
            values,
            env: env.extend(ctx.cx().region(), values.iter().cloned()),
            levels,
        }
    }
}

/// Index unification needs the terms and the universe levels at once, and
/// `Ctx` gives them out one at a time. The graph is taken out and put back with
/// nothing in between that can return, so no edge is lost.
fn unify_in<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    equations: &[Equation<'r>],
) -> Elab<'r, Indices<'r>> {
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
fn branch<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    ctor: CtorId,
    params: Params<'_, 'r>,
    indices: &[Value<'r>],
    case: &Case,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, BranchData> {
    let here = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let (pat, as_name) = without_as(ctx, case.pat);
        let binders = field_binders(ctx, ctor)?;
        let pats = fields_of(ctx, pat);
        if let Pat::Ctor { name, parens, .. } = ctx.pat(pat)
            && parens
            && pats.is_empty()
            && binders.iter().all(|binder| !must_be_written(binder))
            && !ctx.is_made_pat(pat)
        {
            // The pattern means what `.Name` does: the definition is
            // checked on.
            let spelled = write_bare(ctx, pat, name);
            ctx.spell(spelled);
        }
        let env = params.env;
        let path = shape.text.as_deref();
        // The fields of a value in a cell taken apart in place are what the
        // cells hold, erased (`lang.md` 2.6).
        let erased = shape.subject.place.is_some() || subject_at_zero(ctx, shape.subject.term);
        let opened = open_fields(
            ctx,
            (&binders, erased),
            env,
            &pats,
            pat,
            (Shown::Ctor(ctor), path),
        )?;
        hold_fields(ctx, shape, &binders, &opened.values, pat)?;
        keep_left_out(ctx, shape, &opened.left)?;
        left_out_under_as(ctx, &opened.left, as_name);
        let answer = index_answer(
            ctx,
            ctor,
            params,
            &opened.values,
            indices,
            shape.subject.origin,
        )?;
        let mut whole = Vec::with_capacity(params.values.len().saturating_add(opened.values.len()));
        whole.extend(params.values.iter().cloned());
        whole.extend(opened.values.iter().cloned());
        let applied = Value::Ctor(ctor, ctx.cx().region().run(whole), params.levels);
        let (known, owed, refined) = match answer {
            Answer::Yes => {
                let computed = fields_of_the_value(ctx, shape, Some(ctor), &opened.values)?;
                let refines = refines_the_name(ctx, shape);
                let known = define_scrutinee(ctx, shape, applied)?;
                let owed = Owed {
                    ty: shape.subject.ty,
                    left: shape.value,
                    written: Some((shape.scrutinee, shape.depth_match)),
                    right: applied,
                };
                (known, vec![owed], refines || computed)
            }
            // The probe asked the same question, and its answer was that the
            // constructor fits.
            Answer::No(..) => return Err(ElabError::Core(CoreError::Malformed)),
            // A branch whose unification stopped does not refine the
            // scrutinee to its constructor, and its hypotheses are the
            // equations left open, not `Equal(e, .C(fields))`, which would equate
            // values of two different types (`lang.md` 2.6).
            Answer::Open(_, _, kept) => {
                let owed = kept
                    .into_iter()
                    .map(|equation| Owed {
                        ty: equation.scrutinee_ty,
                        left: equation.scrutinee,
                        written: None,
                        right: equation.ctor,
                    })
                    .collect();
                (shape.inner_value, owed, false)
            }
        };
        let expected = shape.expected(ctx, &known)?;
        let hypotheses = push_hypotheses(ctx, &owed, case.pat, refined)?;
        let body = with_as(ctx, as_name, (&shape.subject.ty, &applied), &mut |ctx| {
            open_nested(ctx, &opened.nested, &expected, &mut |ctx| {
                stated_in_branch(ctx, shape, &applied, &mut |ctx| {
                    body_of(ctx, shape, (case, here), &expected, &mut *rest)
                })
            })
        })?;
        Ok((opened.names, hypotheses, body))
    })(ctx);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(here);
    let (names, hypotheses, body) = made?;
    let names = ctx.cx_mut().store_mut().add_names(&names);
    let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
    Ok(BranchData {
        ctor: Some(ctor),
        names,
        hypotheses,
        body,
    })
}

/// Takes a token apart with the one constructor its type leaves, around
/// what `body` makes (`lang.md` 4.6): a `match` with that one branch, which
/// no pattern of the source writes. Every field is left out, so each stays
/// in scope with no name, written as the path of the token and its own
/// name. The indices are unified as in any branch, and the branch has its
/// hypothesis (`lang.md` 2.6).
///
/// `subject` is the token: its term, which is a path, its type, and the
/// text of the path. `expected` is the type of what `body` makes, which
/// says nothing of the token.
pub(crate) fn open_token<'r>(
    ctx: &mut Ctx<'_, 'r>,
    subject: (TermId, &Value<'r>, &str),
    ctor: CtorId,
    at: Origin,
    expected: &Value<'r>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let (scrutinee, ty, text) = subject;
    // A proof is taken apart by its type (`lang.md` 1.5).
    let of = ctx.of_proof(ty)?;
    let Value::TypeCon(type_con, applied, mention) = ctx.force(ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some(decl) = ctx.cx().signature().type_con(type_con).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let arity = ctx.cx().store().telescope_len(decl.own_params) as usize;
    if applied.len() < arity {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let params: Vec<Value> = applied.iter().take(arity).cloned().collect();
    let indices: Vec<Value> = applied.iter().skip(arity).cloned().collect();
    let value = ctx.eval(scrutinee)?;
    let learns = match ctx.cx().store().term(scrutinee) {
        Some(Term::Var(_)) => undefined_variable(ctx, &value),
        _ => None,
    };
    let depth = ctx.depth();
    let path = path_chain(ctx, scrutinee, depth, 0);
    // A field of a value held at `ghost` is no name in hand (rule 5 of
    // `lang.md` 1.3, and 2.10). A token in it stays the token it is.
    let erased = match &path {
        Some((root, _)) => ctx.local_at(*root).is_some_and(held_at_zero),
        None => ctx.stands_erased(),
    };
    // The motive, under one binder: the token, which the type of the rest
    // does not mention.
    let motive_name = ctx.no_name();
    let before_motive = ctx.locals_len();
    ctx.push_bound(None, motive_name, *ty, None);
    let motive = ctx.quote(expected);
    ctx.truncate_locals(before_motive);
    let motive = motive?;

    let here = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let loc = ctx.loc(at);
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let held = match &path {
            Some((root, chain)) => {
                let held = crate::tokens::held_at(ctx, *root, chain)?;
                crate::tokens::taken_apart(ctx, *root, chain, loc);
                held
            }
            None => None,
        };
        let binders = field_binders(ctx, ctor)?;
        let mut env = lus_core::eval::former_env(ctx.cx(), type_con, mention)
            .extend(ctx.cx().region(), params.iter().cloned());
        let mut values = Vec::with_capacity(binders.len());
        let mut names = Vec::with_capacity(binders.len());
        for binder in &binders {
            let field_ty = ctx.eval_in(&env, binder.ty)?;
            let field = ctx.text_of(binder.name);
            let name = ctx.made_name(&format!("{text}.{field}"));
            let level = ctx.push_bound(None, name, field_ty, Some(binder.mark_shim()));
            if erased {
                ctx.hold_out_of_hand();
            }
            ctx.set_anonymous(Anonymous::Pattern {
                field: binder.name,
                at: loc,
                left_out: true,
            });
            let inner = match held {
                Some(held) => crate::tokens::held_in(ctx, held, binder.written, &field_ty)?,
                None => None,
            };
            ctx.set_held(
                level,
                inner == Some(crate::tokens::Held::Tracked),
                inner == Some(crate::tokens::Held::Program),
            );
            if held == Some(crate::tokens::Held::Tracked) {
                ctx.hold_out_of_program(level);
            }
            let field_value = Value::var(level);
            env = env.push(ctx.cx().region(), field_value);
            values.push(field_value);
            names.push(name);
        }
        let given = Params::of(ctx, (type_con, mention), &params);
        let answer = index_answer(ctx, ctor, given, &values, &indices, at)?;
        let mut whole = Vec::with_capacity(params.len().saturating_add(values.len()));
        whole.extend(params.iter().cloned());
        whole.extend(values.iter().cloned());
        let applied = Value::Ctor(ctor, ctx.cx().region().run(whole), mention);
        let mut refined = false;
        let owed = match answer {
            Answer::Yes => {
                if let Some(level) = learns
                    && ctx.cx().def(level).is_none()
                {
                    ctx.cx_mut().push_def(level, applied);
                    refined = true;
                }
                vec![Owed {
                    ty: *ty,
                    left: value,
                    written: Some((scrutinee, depth)),
                    right: applied,
                }]
            }
            // The search opens a token only where this constructor fits.
            Answer::No(..) => return Err(ElabError::Core(CoreError::Malformed)),
            Answer::Open(_, _, kept) => kept
                .into_iter()
                .map(|equation| Owed {
                    ty: equation.scrutinee_ty,
                    left: equation.scrutinee,
                    written: None,
                    right: equation.ctor,
                })
                .collect(),
        };
        let hypotheses = hypotheses_at(ctx, &owed, loc, refined)?;
        let body = body(ctx)?;
        Ok((names, hypotheses, body))
    })(ctx);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(here);
    let (names, hypotheses, body) = made?;
    let names = ctx.cx_mut().store_mut().add_names(&names);
    let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
    let branches = ctx.cx_mut().store_mut().add_branches(&[BranchData {
        ctor: Some(ctor),
        names,
        hypotheses,
        body,
    }]);
    let id = ctx.cx_mut().store_mut().add_match(MatchData {
        scrutinee,
        type_con: Some(type_con),
        motive_name,
        motive,
        branches,
        default: None,
        on_a_binding: false,
        place: None,
        of,
        respects: None,
        invert: None,
    });
    Ok(ctx.add(Term::Match(id), at))
}

/// What a branch of a `match` that the checker writes stands under: the
/// names of its fields and the binders of its hypotheses, for the core term.
pub(crate) struct CheckerBranch<T> {
    /// One name for each field.
    pub names: Vec<Name>,
    /// The hypotheses of the branch (`lang.md` 2.6).
    pub hypotheses: Vec<Binder>,
    /// What `inside` made under them.
    pub made: T,
}

/// Runs `inside` in the branch of `ctor` of a `match` the checker writes
/// on the local at `level`, which nothing has defined: the fields are in
/// scope with no name the program writes, the local is defined as the
/// constructor applied to them where index unification holds, and the
/// hypotheses of the branch follow (`lang.md` 2.6). It is the scope the
/// core gives the same branch. `None` where index unification says the
/// constructor does not fit, and the branch is not written. Every local and
/// every definition pushed here is gone when it returns.
pub(crate) fn checker_branch<'r, T>(
    ctx: &mut Ctx<'_, 'r>,
    level: Lvl,
    ctor: CtorId,
    at: Origin,
    inside: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, T>,
) -> Elab<'r, Option<CheckerBranch<T>>> {
    checker_branch_of(ctx, (level, &Value::var(level)), ctor, at, inside)
}

/// The same branch on the local at `level` that the checker bound to
/// `value` with no name, as a `match` binds a scrutinee that is no name
/// (`lang.md` 2.6): the hypothesis of the branch speaks of `value`, which
/// is what the core owes there.
pub(crate) fn checker_branch_of<'r, T>(
    ctx: &mut Ctx<'_, 'r>,
    (level, value): (Lvl, &Value<'r>),
    ctor: CtorId,
    at: Origin,
    inside: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, T>,
) -> Elab<'r, Option<CheckerBranch<T>>> {
    let Some(local) = ctx.local_at(level).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let ty = local.ty;
    let Value::TypeCon(type_con, applied, mention) = ctx.force(&ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some(decl) = ctx.cx().signature().type_con(type_con).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let arity = ctx.cx().store().telescope_len(decl.own_params) as usize;
    if applied.len() < arity {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let params: Vec<Value> = applied.iter().take(arity).cloned().collect();
    let indices: Vec<Value> = applied.iter().skip(arity).cloned().collect();
    let text = ctx.text_of(local.name);
    // A field of a value held at `ghost` is no name in hand (rule 5 of
    // `lang.md` 1.3, and 2.10): nothing says its cells are full. A token in
    // it stays the token it is.
    let erased = held_at_zero(&local);
    let depth = ctx.depth();
    let Some(ix) = level.to_index(depth) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let scrutinee = ctx.add(Term::Var(ix), at);
    let here = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let loc = ctx.loc(at);
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let binders = field_binders(ctx, ctor)?;
        let mut env = lus_core::eval::former_env(ctx.cx(), type_con, mention)
            .extend(ctx.cx().region(), params.iter().cloned());
        let mut values = Vec::with_capacity(binders.len());
        let mut names = Vec::with_capacity(binders.len());
        for binder in &binders {
            let field_ty = ctx.eval_in(&env, binder.ty)?;
            let field = ctx.text_of(binder.name);
            let name = ctx.made_name(&format!("{text}.{field}"));
            let level = ctx.push_bound(None, name, field_ty, Some(binder.mark_shim()));
            if erased {
                ctx.hold_out_of_hand();
            }
            let field_value = Value::var(level);
            env = env.push(ctx.cx().region(), field_value);
            values.push(field_value);
            names.push(name);
        }
        let given = Params::of(ctx, (type_con, mention), &params);
        let answer = index_answer(ctx, ctor, given, &values, &indices, at)?;
        let mut whole = Vec::with_capacity(params.len().saturating_add(values.len()));
        whole.extend(params.iter().cloned());
        whole.extend(values.iter().cloned());
        let applied = Value::Ctor(ctor, ctx.cx().region().run(whole), mention);
        let mut refined = false;
        let owed = match answer {
            Answer::Yes => {
                if ctx.cx().def(level).is_none() {
                    ctx.cx_mut().push_def(level, applied);
                    refined = true;
                }
                vec![Owed {
                    ty,
                    left: *value,
                    written: Some((scrutinee, depth)),
                    right: applied,
                }]
            }
            Answer::No(..) => return Ok(None),
            Answer::Open(_, _, kept) => kept
                .into_iter()
                .map(|equation| Owed {
                    ty: equation.scrutinee_ty,
                    left: equation.scrutinee,
                    written: None,
                    right: equation.ctor,
                })
                .collect(),
        };
        let hypotheses = hypotheses_at(ctx, &owed, loc, refined)?;
        let made = inside(ctx)?;
        Ok(Some(CheckerBranch {
            names,
            hypotheses,
            made,
        }))
    })(ctx);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(here);
    made
}

/// A branch takes the scrutinee apart, which is the one use of it, and each
/// field it binds is held as the scrutinee holds it (the table of
/// `lang.md` 2.4): a field of a token that may be used once is a token, and
/// a field of a value that is only mentioned is none.
fn hold_fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    binders: &[Binder],
    values: &[Value<'r>],
    pat: PatId,
) -> Elab<'r, ()> {
    // A value in a cell taken apart in place is not used: its fields are
    // what the cells hold, erased, and a token among them is no token here.
    // It comes out where the cell is cut (`lang.md` 2.6, 2.10).
    if shape.subject.place.is_some() {
        for value in values {
            if let Value::Rigid(Head::Var(level), _) = value {
                ctx.set_held(*level, false, false);
                ctx.hold_out_of_program(*level);
            }
        }
        return Ok(());
    }
    if ctx.position() != crate::ctx::Position::Runtime {
        return Ok(());
    }
    let Some((root, chain)) = path_chain(ctx, shape.scrutinee, Lvl(shape.env_match.len()), 0)
    else {
        return Ok(());
    };
    let held = crate::tokens::held_at(ctx, root, &chain)?;
    let origin = ctx.origin_of_pat(pat);
    let at = ctx.loc(origin);
    crate::tokens::taken_apart(ctx, root, &chain, at);
    for (binder, value) in binders.iter().zip(values) {
        let Value::Rigid(Head::Var(level), _) = value else {
            continue;
        };
        let Some(ty) = ctx.local_at(*level).map(|local| local.ty) else {
            continue;
        };
        let inner = match held {
            Some(held) => crate::tokens::held_in(ctx, held, binder.written, &ty)?,
            None => None,
        };
        ctx.set_held(
            *level,
            inner == Some(crate::tokens::Held::Tracked),
            inner == Some(crate::tokens::Held::Program),
        );
        if held == Some(crate::tokens::Held::Tracked) {
            ctx.hold_out_of_program(*level);
        }
    }
    Ok(())
}

/// The fields a pattern on a path leaves out stay in the value, and the path
/// reaches them (`lang.md` 2.10): `p.h` after `.Pair(n = m) = p;` reads the
/// variable the branch bound `h` to, which is one use of it. The fields the
/// pattern names are moved out, and a path to one of them is still the
/// projection of the value that was taken apart. Only a record has paths, so
/// a value of a type with more constructors keeps nothing reachable.
fn keep_left_out<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    left: &[(usize, Lvl)],
) -> Elab<'r, ()> {
    if left.is_empty() || shape.text.is_none() {
        return Ok(());
    }
    let Some((root, chain)) = path_chain(ctx, shape.scrutinee, Lvl(shape.env_match.len()), 0)
    else {
        return Ok(());
    };
    let Some(root_ty) = ctx
        .locals()
        .iter()
        .rev()
        .find(|local| local.kind.binds() && local.level == root)
        .map(|local| local.ty)
    else {
        return Ok(());
    };
    // The width of each record on the way down, and of the one the pattern
    // took apart, which a record that no rebind opened yet starts out as.
    let mut ty = root_ty;
    let mut value = Value::var(root);
    let mut widths: Vec<usize> = Vec::with_capacity(chain.len().saturating_add(1));
    for number in &chain {
        let forced = ctx.force(&ty)?;
        let Some(fields) = crate::path::fields_of(ctx, &forced, &value)? else {
            return Ok(());
        };
        let Some(field) = fields.iter().find(|field| field.number == *number).cloned() else {
            return Ok(());
        };
        widths.push(fields.len());
        value = lus_core::eval::project(ctx.cx(), value, field.number, field.name)?;
        ty = field.ty;
    }
    let forced = ctx.force(&ty)?;
    let Some(fields) = crate::path::fields_of(ctx, &forced, &value)? else {
        return Ok(());
    };
    widths.push(fields.len());
    let current = ctx.opened_record(root).cloned();
    let made = with_left_out(current, root, &chain, &widths, left);
    ctx.open_record(made);
    Ok(())
}

/// A field left out of a pattern under `as` stays in the value the name
/// holds (`lang.md` 2.6): the variable it stays in is taken by the name, so
/// a token there is reached through the name and not by itself.
fn left_out_under_as<'r>(ctx: &mut Ctx<'_, 'r>, left: &[(usize, Lvl)], as_name: Option<Ident>) {
    let Some(name) = as_name else {
        return;
    };
    let at = ctx.loc_of_span(name.span);
    for (_, level) in left {
        crate::tokens::taken_apart(ctx, *level, &[], at);
    }
}

/// The local a path term starts at and the numbers of the fields it goes
/// through, the one nearest the root first. The term stands at `depth`.
/// Whether a local is held at `ghost`: marked so, or a binder that is no
/// variable of the program, no key in hand and no token (`lang.md` 1.2 and
/// 2.10). A binding is held as its value is, which its definition says.
fn held_at_zero<'r>(local: &crate::ctx::Local<'r>) -> bool {
    local.mark == Some(Mark::Erased)
        || (matches!(local.kind, crate::ctx::LocalKind::Bound)
            && !local.in_hand
            && !local.in_program
            && !local.tracked)
}

/// Whether a scrutinee is a path of a local held at `ghost`. Any other term
/// keeps the marks its fields declare.
fn subject_at_zero<'r>(ctx: &Ctx<'_, 'r>, term: TermId) -> bool {
    let depth = ctx.depth();
    path_chain(ctx, term, depth, 0)
        .and_then(|(root, _)| ctx.local_at(root))
        .is_some_and(held_at_zero)
}

fn path_chain<'r>(
    ctx: &Ctx<'_, 'r>,
    term: TermId,
    depth: Lvl,
    rec: u32,
) -> Option<(Lvl, Vec<u32>)> {
    if rec >= MAX_PATH {
        return None;
    }
    match ctx.cx().store().term(term)? {
        Term::Var(ix) => Some((Lvl::of_index(depth, ix)?, Vec::new())),
        Term::Proj(base, number, _) => {
            let (root, mut chain) = path_chain(ctx, base, depth, rec.saturating_add(1))?;
            chain.push(number);
            Some((root, chain))
        }
        _ => None,
    }
}

/// The opened record of `root` with each field of `left` at the end of
/// `chain` held by its variable. `widths` has the width of each record on the
/// way and then of the last one. What an outer scope opened is copied, not
/// changed, so leaving the branch puts it back.
fn with_left_out(
    current: Option<CtxOpened>,
    root: Lvl,
    chain: &[u32],
    widths: &[usize],
    left: &[(usize, Lvl)],
) -> CtxOpened {
    let width = widths.first().copied().unwrap_or(0);
    let mut fields = match current {
        Some(opened) if opened.fields.len() == width => opened.fields,
        _ => vec![OpenedField::Original; width],
    };
    match chain.split_first() {
        None => {
            for (at, level) in left {
                if let Some(slot) = fields.get_mut(*at) {
                    *slot = OpenedField::Rebound(*level);
                }
            }
        }
        Some((number, rest)) => {
            let at = usize::try_from(*number).unwrap_or(usize::MAX);
            if let Some(slot) = fields.get_mut(at) {
                let inner = match slot {
                    OpenedField::Nested(opened) => Some(opened.clone()),
                    _ => None,
                };
                let deeper = widths.get(1..).unwrap_or(&[]);
                *slot = OpenedField::Nested(with_left_out(inner, root, rest, deeper, left));
            }
        }
    }
    CtxOpened {
        local: root,
        fields,
    }
}

/// A binding is its value (`lang.md` 2.7). Where the value of the binding a
/// pattern takes apart is the constructor of the pattern applied to its
/// fields, or a tuple, each field the pattern binds is that field of the
/// value: the branch defines it so, and it is no new value. A closed `Natural`
/// above zero counts as `.Successor` of the number before it (`lang.md` 2.6).
/// A value that is no such application defines nothing, and neither does a
/// scrutinee that is no binding: there the fields are known by the
/// hypothesis of the branch alone. The answer says whether the value was
/// the constructor, where the hypothesis of the branch says a value is
/// itself (`lang.md` 3.1, "Hypotheses").
fn fields_of_the_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    ctor: Option<CtorId>,
    fields: &[Value<'r>],
) -> Elab<'r, bool> {
    if !shape.binding {
        return Ok(false);
    }
    let succ = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeNaturalSuccessor);
    let given: Vec<Value> = match (ctx.force(&shape.value)?, ctor) {
        (Value::Tuple(_, elements), None) => elements.to_vec(),
        (Value::Ctor(found, args, ..), Some(ctor)) if found == ctor => {
            let params = args.len().saturating_sub(fields.len());
            args.iter().skip(params).cloned().collect()
        }
        (Value::Nat(number), Some(ctor)) if succ == Some(ctor) => {
            match lus_core::nat::pred(&number) {
                Some(before) => vec![Value::Nat(ctx.cx().region().nat(before))],
                None => return Ok(false),
            }
        }
        _ => return Ok(false),
    };
    if given.len() != fields.len() {
        return Ok(false);
    }
    for (field, value) in fields.iter().zip(given) {
        if let Value::Rigid(Head::Var(level), spine) = field
            && spine.is_empty()
            && ctx.cx().def(*level).is_none()
        {
            ctx.cx_mut().push_def(*level, value);
        }
    }
    Ok(true)
}

/// A `Bound` scrutinee that nothing has defined learns what this branch says
/// it is, and the branch reads it through its own variable. One
/// that is not a variable is the value itself.
///
/// A name a binding gave a value is the constructor in the whole context of
/// the branch (`lang.md` 2.6): every value that read the name reads the
/// constructor. The value it was bound to is not refined.
fn define_scrutinee<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    applied: Value<'r>,
) -> Elab<'r, Value<'r>> {
    if let Some((level, glue)) = shape.named
        && ctx.cx().glued_def(level, glue).is_none()
    {
        // A binding is its value, so a value stuck on a variable is the
        // constructor in the branch too, and conversion reads it so. A
        // variable nothing defined is that constructor wherever it stands.
        match ctx.force(&shape.value)? {
            stuck @ Value::Rigid(..) => {
                let named = match &stuck {
                    Value::Rigid(Head::Var(named), spine) if spine.is_empty() => Some(*named),
                    _ => None,
                };
                ctx.cx_mut().push_glued_def(level, applied, glue);
                ctx.cx_mut().bind_innermost(stuck);
                if let Some(named) = named
                    && ctx.cx().def(named).is_none()
                {
                    ctx.cx_mut().push_def(named, applied);
                    ctx.cx_mut().bind_innermost(Value::var(named));
                }
            }
            _ => ctx.cx_mut().push_glued_def(level, applied, glue),
        }
    }
    let Some(level) = shape.variable() else {
        return Ok(applied);
    };
    if ctx.cx().def(level).is_none() {
        ctx.cx_mut().push_def(level, applied);
    }
    Ok(Value::var(level))
}

/// The body of the branch `.C` of a `match` on an address, where the access
/// at the address states `.C` (`lang.md` 2.10). A content `.Initialized(x)` whose
/// `x` the branch defines as `.C(fields)` states it already. Any other, a
/// path as `want.operation`, is cast along what 3.2 reads of the hypothesis of the
/// branch, `Equal(x, .C(fields))`: the two contents are equal, and the body has
/// the access at `.Initialized(.C(fields))`. A shell the tag was read through is
/// cast the same way.
fn stated_in_branch<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    applied: &Value<'r>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let Some(placed) = &shape.subject.place else {
        return body(ctx);
    };
    let origin = shape.subject.origin;
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(shell), Some(init), Some(content_ty), Some(eq)) = (
        builtins.global(Known::MemoryAccess),
        builtins.global(Known::MemoryShell),
        builtins.ctor(Known::PreludeContentInitialized),
        builtins.type_con(Known::PreludeContent),
        builtins.type_con(Known::PreludeEqual),
    ) else {
        return body(ctx);
    };
    let (path, _, ty) =
        crate::tokens::at_path(ctx, placed.token.root, &placed.token.steps, origin)?;
    let args = match crate::memory::arguments_of(ctx, &ty, access, 4)? {
        Some(args) => Some(args),
        None => crate::memory::arguments_of(ctx, &ty, shell, 5)?,
    };
    let Some(args) = args else {
        return body(ctx);
    };
    let [cell, _, content, _, ..] = args.as_slice() else {
        return body(ctx);
    };
    if let Some(Some(_)) = lus_core::check::tokens::stated_arm(ctx.cx(), cell, content, 0)? {
        return body(ctx);
    }
    let to =
        lus_core::make::ctor_value(ctx.cx(), init, ctx.cx().region().run(vec![*cell, *applied]));
    let held =
        lus_core::make::type_con_value(ctx.cx(), content_ty, ctx.cx().region().run(vec![*cell]));
    let goal = lus_core::make::type_con_value(
        ctx.cx(),
        eq,
        ctx.cx().region().run(vec![held, *content, to]),
    );
    let crate::holes::Asked::Proved(proof) = ctx.ask_quietly(&goal, origin)? else {
        return body(ctx);
    };
    let Some((cast, cast_ty)) =
        crate::equal_types::cast_along(ctx, origin, path, &ty, (2, &to), proof)?
    else {
        return body(ctx);
    };
    // The cast is a use of this branch, as what its body uses is.
    let used = ctx.token_uses_len();
    let loc = ctx.loc(origin);
    crate::tokens::used_by(ctx, path, loc, "the match");
    let place = shape.text.clone().unwrap_or_default();
    let name = ctx.made_name(&format!("{place}.access"));
    let ty_term = ctx.quote(&cast_ty)?;
    let here = ctx.locals_len();
    ctx.push_bound(None, name, cast_ty, None);
    let rest = body(ctx);
    ctx.truncate_locals(here);
    ctx.leave_branch_uses(used);
    Ok(crate::memory::binding(
        ctx,
        name,
        ty_term,
        lus_term::term::Written::None,
        cast,
        rest?,
        origin,
    ))
}

/// Whether the branch defines the scrutinee, a name no binding gave a value,
/// as its constructor: [`define_scrutinee`] does where nothing defined it
/// before. The binding the checker makes of any other scrutinee is not that
/// name, and the hypothesis speaks of the value it holds (`lang.md` 2.6).
fn refines_the_name<'r>(ctx: &Ctx<'_, 'r>, shape: &Shape<'_, 'r>) -> bool {
    shape
        .learns
        .is_some_and(|level| ctx.cx().def(level).is_none())
}

/// One hypothesis a branch has: `Equal(ty, left, right)`.
struct Owed<'r> {
    ty: Value<'r>,
    left: Value<'r>,
    /// The path the `Match` takes apart, and the depth it is written at,
    /// which the core term of the hypothesis reads in place of `left` where
    /// `left` has no term of its own.
    written: Option<(TermId, Lvl)>,
    right: Value<'r>,
}

/// Brings the hypotheses of a branch into scope after its fields, as erased
/// locals with no name the program can write, and gives their binders for
/// the core term (`lang.md` 2.6). A hole reads each one, and an error lists
/// it by the pattern of its branch (`lang.md` 3.1). A program with no `Equal`
/// can state none, and its branches have none.
///
/// The left side of `Equal(e, .C(fields))` is the value the scrutinee had where
/// the `match` stands, not the name the branch refines: the hypothesis speaks
/// of that value (`lang.md` 2.6), and for a scrutinee that is not a path it is
/// the call itself, which is what a hole needs to read. No refinement reaches
/// that term, so in the body the hypothesis still says what the call is.
///
/// A value with no term of its own holds a binding that gives a new value
/// (rule 6 of `lang.md` 1.3), such as one in the body of a function it holds:
/// written again, that binding would be a second one, which is another
/// value. The core term then names the path the `Match` takes apart, a name
/// that stands for the value it had where the hypotheses are checked, before
/// the branch refines it. In the body that name is the constructor, so the
/// hypothesis is read there as `Equal(.C(fields), .C(fields))`, and the local
/// has that type too (`lang.md` 2.6).
///
/// Where the body has the scrutinee as the constructor, a variable the
/// branch refines or a binding whose value computes to the constructor,
/// `Equal(e, .C(fields))` reads `Equal(.C(fields), .C(fields))`: the binder stays
/// in the branch and no hole reads it (`lang.md` 3.1, "Hypotheses").
fn push_hypotheses<'r>(
    ctx: &mut Ctx<'_, 'r>,
    owed: &[Owed<'r>],
    pat: PatId,
    refined: bool,
) -> Elab<'r, Vec<Binder>> {
    let origin = ctx.origin_of_pat(pat);
    let at = ctx.loc(origin);
    hypotheses_at(ctx, owed, at, refined)
}

/// The same, for a branch that stands at a place of the source and has no
/// pattern there. `refined` says the body has the scrutinee as the
/// constructor.
fn hypotheses_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    owed: &[Owed<'r>],
    at: Loc,
    refined: bool,
) -> Elab<'r, Vec<Binder>> {
    let Some(eq) = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
    else {
        return Ok(Vec::new());
    };
    let mut binders = Vec::with_capacity(owed.len());
    for one in owed {
        let args = vec![one.ty, one.left, one.right];
        let ty = lus_core::make::type_con_value(ctx.cx(), eq, ctx.cx().region().run(args));
        let (term, ty) = match one.written {
            Some((path, depth)) if !has_a_term_of_its_own(ctx, &one.left)? => {
                let by = ctx.depth().0.checked_sub(depth.0).ok_or(CoreError::BadId)?;
                let left = lus_core::weaken::weaken(ctx.cx_mut(), path, depth, by)?;
                let parts = [ctx.quote(&one.ty)?, left, ctx.quote(&one.right)?];
                let head = ctx.add_mention(lus_core::make::Head::Former(eq), Origin::CHECKER);
                let parts = ctx.cx_mut().store_mut().add_terms(&parts);
                let term = ctx.add(Term::App(head, parts), Origin::CHECKER);
                let args = vec![one.ty, one.right, one.right];
                (
                    term,
                    lus_core::make::type_con_value(ctx.cx(), eq, ctx.cx().region().run(args)),
                )
            }
            _ => (ctx.quote(&ty)?, ty),
        };
        let name = ctx.no_name();
        ctx.push_bound(None, name, ty, Some(Mark::Erased));
        // Only the `Equal(e, .C(fields))` of the branch has a path: an index
        // equation left open is read wherever it stands.
        ctx.set_anonymous(if refined && one.written.is_some() {
            Anonymous::Refined(at)
        } else {
            Anonymous::Branch(at)
        });
        binders.push(Binder::new(name, term, Written::Ghost, false));
    }
    Ok(binders)
}

/// Whether a value is the value of the term it quotes to: it holds no
/// binding that gives a new value, which a term written again would make a
/// second time (rule 6 of `lang.md` 1.3).
fn has_a_term_of_its_own<'r>(ctx: &mut Ctx<'_, 'r>, value: &Value<'r>) -> Elab<'r, bool> {
    let term = ctx.quote(value)?;
    let again = ctx.eval(term)?;
    crate::call::converts_as_is(ctx, &again, value)
}

/// The name of `pattern as name`, bound to the whole value the pattern took
/// apart (`lang.md` 2.6), while the body that may use it is elaborated.
struct Named<'r> {
    /// The name.
    name: Name,
    /// Its type, written out.
    ty: TermId,
    /// Its type.
    ty_value: Value<'r>,
    /// Its value: the constructor applied to the fields, or the scrutinee.
    whole: Value<'r>,
    /// The level of its binder.
    level: Lvl,
    /// Where `as` is written.
    origin: Origin,
}

/// What `body` makes with the name of an `as`, when the pattern has one,
/// in scope as the whole value: `whole` is its type and the value
/// (`lang.md` 2.6).
fn with_as<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: Option<Ident>,
    (ty, whole): (&Value<'r>, &Value<'r>),
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let named = match name {
        Some(name) => Some(bind_as(ctx, name, ty, whole)?),
        None => None,
    };
    let made = body(ctx)?;
    close_as(ctx, named, made)
}

/// Brings the name of an `as` into scope as a transparent binding of `whole`
/// for the body to use.
fn bind_as<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: Ident,
    ty: &Value<'r>,
    whole: &Value<'r>,
) -> Elab<'r, Named<'r>> {
    let ty_term = ctx.quote(ty)?;
    let text = ctx.name(name.sym);
    let level = ctx.push_defined(Some(name.sym), text, *ty, *whole);
    let origin = ctx.origin_of_span(name.span);
    Ok(Named {
        name: text,
        ty: ty_term,
        ty_value: *ty,
        whole: *whole,
        level,
        origin,
    })
}

/// The body with the name of an `as` gone: each use of it is the value it
/// names, written again where the use stands. Using the name is so one use
/// of every field the value holds, and a name the body never uses is no use
/// of anything (`lang.md` 2.6). A field used both through the name and by
/// itself is then used twice, which the usage pass reports at the field.
///
/// A body too deep for the walk keeps the name as a binding.
fn close_as<'r>(ctx: &mut Ctx<'_, 'r>, named: Option<Named<'r>>, body: TermId) -> Elab<'r, TermId> {
    let Some(named) = named else {
        return Ok(body);
    };
    let depth = Lvl(named.level.0.saturating_add(1));
    let inline = Inline {
        level: named.level,
        whole: &named.whole,
        ty: &named.ty_value,
        name: named.name,
    };
    if let Some(made) = inline.term(ctx, body, depth, Mode::Inline, 0)? {
        return Ok(made);
    }
    let value = quote(ctx.cx_mut(), named.level, &named.whole, QuoteMode::Folded)?;
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: named.name,
        ty: named.ty,
        written: Written::None,
        value,
        body,
    });
    Ok(ctx.add(Term::Let(id), named.origin))
}

/// A walk that puts the value of one binder in place of each use of it, and
/// takes the binder out of the term.
struct Inline<'v, 'r> {
    /// The level of the binder.
    level: Lvl,
    /// Its value, which stands where the binder does.
    whole: &'v Value<'r>,
    /// Its type.
    ty: &'v Value<'r>,
    /// Its name.
    name: Name,
}

/// Where a part of the term stands for [`Inline`].
#[derive(Clone, Copy)]
enum Mode {
    /// The binder is gone, and a use of it is its value.
    Inline,
    /// Inside a `match` on the binder, which needs a path: the value is bound
    /// once around that `match`, at the level one below this depth, and a use
    /// of the binder is that variable.
    Bound(Lvl),
}

impl<'r> Inline<'_, 'r> {
    /// The depth a part that stood at `depth` stands at once rewritten.
    fn depth(mode: Mode, depth: Lvl) -> Lvl {
        match mode {
            Mode::Inline => Lvl(depth.0.saturating_sub(1)),
            Mode::Bound(_) => depth,
        }
    }

    /// A variable at `depth`, rewritten.
    fn var(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        ix: Ix,
        depth: Lvl,
        mode: Mode,
        origin: Origin,
    ) -> Elab<'r, TermId> {
        let Some(level) = Lvl::of_index(depth, ix) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let now = Inline::depth(mode, depth);
        let moved = match mode {
            Mode::Inline if level == self.level => {
                let value = quote(ctx.cx_mut(), now, self.whole, QuoteMode::Folded)?;
                return placed(ctx, value, origin, 0);
            }
            Mode::Inline if level > self.level => Lvl(level.0.saturating_sub(1)),
            Mode::Bound(top) if level == self.level => Lvl(top.0.saturating_sub(1)),
            Mode::Bound(top) if level > self.level && level < top => Lvl(level.0.saturating_sub(1)),
            _ => level,
        };
        let Some(ix) = moved.to_index(now) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        Ok(ctx.add(Term::Var(ix), origin))
    }

    /// Whether a term at `depth` is the binder or a path on it.
    fn on_binder(&self, ctx: &Ctx<'_, 'r>, term: TermId, depth: Lvl, rec: u32) -> bool {
        if rec >= MAX_PATH {
            return false;
        }
        match ctx.cx().store().term(term) {
            Some(Term::Var(ix)) => Lvl::of_index(depth, ix) == Some(self.level),
            Some(Term::Proj(base, ..)) => self.on_binder(ctx, base, depth, rec.saturating_add(1)),
            _ => false,
        }
    }

    /// The value of a path on the binder: the fields of the value the binder
    /// names, taken one step at a time. `None` when it is too deep.
    fn path_value(&self, ctx: &Ctx<'_, 'r>, term: TermId, rec: u32) -> Elab<'r, Option<Value<'r>>> {
        if rec >= MAX_PATH {
            return Ok(None);
        }
        match ctx.cx().store().term(term) {
            Some(Term::Var(_)) => Ok(Some(*self.whole)),
            Some(Term::Proj(base, field, name)) => {
                let Some(base) = self.path_value(ctx, base, rec.saturating_add(1))? else {
                    return Ok(None);
                };
                Ok(Some(lus_core::eval::project(ctx.cx(), base, field, name)?))
            }
            _ => Err(ElabError::Core(CoreError::Malformed)),
        }
    }

    /// `term`, which stands under `depth` binders, the one taken out among
    /// them, as it reads once rewritten. `None` when it is too deep.
    fn term(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        term: TermId,
        depth: Lvl,
        mode: Mode,
        rec: u32,
    ) -> Elab<'r, Option<TermId>> {
        if rec >= MAX_PATH {
            return Ok(None);
        }
        let next = rec.saturating_add(1);
        let Some(node) = ctx.cx().store().term(term) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
        let made = match node {
            // A built-in form of memory is rewritten part by part.
            Term::Form(id) => {
                let Some(form) = ctx.cx().store().form(id) else {
                    return Err(ElabError::Core(CoreError::BadId));
                };
                let mut parts = Vec::new();
                for part in ctx.cx().store().form_parts(form) {
                    let Some(part) = self.term(ctx, part, depth, mode, next)? else {
                        return Ok(None);
                    };
                    parts.push(part);
                }
                let Some(made) = ctx.cx_mut().store_mut().form_with_parts(form, &parts) else {
                    return Err(ElabError::Core(CoreError::Malformed));
                };
                Term::Form(ctx.cx_mut().store_mut().add_form(made))
            }
            // A cast binds nothing, so each part stands at the depth of the
            // term (`lang.md` 1.5).
            Term::Cast(parts) | Term::Ap(parts) => {
                let mut made = Vec::with_capacity(4);
                for part in ctx.cx().store().terms(parts).to_vec() {
                    let Some(part) = self.term(ctx, part, depth, mode, next)? else {
                        return Ok(None);
                    };
                    made.push(part);
                }
                let run = ctx.cx_mut().store_mut().add_terms(&made);
                match node {
                    Term::Ap(_) => Term::Ap(run),
                    _ => Term::Cast(run),
                }
            }
            // The array type and the two array literals of `lang.md` 2.10
            // bind nothing, so each part stands at the depth of the term.
            Term::Array(elem, len) => {
                let (Some(elem), Some(len)) = (
                    self.term(ctx, elem, depth, mode, next)?,
                    self.term(ctx, len, depth, mode, next)?,
                ) else {
                    return Ok(None);
                };
                Term::Array(elem, len)
            }
            Term::List(elem, items) => {
                let Some(elem) = self.term(ctx, elem, depth, mode, next)? else {
                    return Ok(None);
                };
                let Some(items) = self.terms(ctx, items, depth, mode, next)? else {
                    return Ok(None);
                };
                Term::List(elem, items)
            }
            Term::Repeat(elem, item, count) => {
                let (Some(elem), Some(item), Some(count)) = (
                    self.term(ctx, elem, depth, mode, next)?,
                    self.term(ctx, item, depth, mode, next)?,
                    self.term(ctx, count, depth, mode, next)?,
                ) else {
                    return Ok(None);
                };
                Term::Repeat(elem, item, count)
            }
            Term::Const(written, value) => {
                let (Some(written), Some(value)) = (
                    self.term(ctx, written, depth, mode, next)?,
                    self.term(ctx, value, depth, mode, next)?,
                ) else {
                    return Ok(None);
                };
                Term::Const(written, value)
            }
            Term::Var(ix) => return Ok(Some(self.var(ctx, ix, depth, mode, origin)?)),
            // A meta made before the binder reads no level that moves.
            Term::Meta(meta) if ctx.cx().metas().depth(meta).0 <= self.level.0 => {
                return Ok(Some(term));
            }
            // One made after it reads levels that move, so the variables of
            // its scope are written out and moved (`lang.md` 2.3).
            Term::Meta(meta) => {
                let written = lus_core::meta::scope_written(ctx.cx_mut(), meta, depth)?;
                return self.term(ctx, written, depth, mode, next);
            }
            Term::MetaIn(meta, args) => {
                let Some(args) = self.terms(ctx, args, depth, mode, next)? else {
                    return Ok(None);
                };
                Term::MetaIn(meta, args)
            }
            Term::Global(..)
            | Term::TypeCon(..)
            | Term::Ctor(..)
            | Term::Sort(..)
            | Term::Nat(_)
            | Term::Integer(..)
            | Term::Str(_)
            // The goal of a decided hole and what it read are closed.
            | Term::Decided(_) => return Ok(Some(term)),
            Term::App(head, args) => {
                let Some(head) = self.term(ctx, head, depth, mode, next)? else {
                    return Ok(None);
                };
                let Some(args) = self.terms(ctx, args, depth, mode, next)? else {
                    return Ok(None);
                };
                Term::App(head, args)
            }
            Term::Pi(telescope, result, class) => {
                let Some((telescope, under)) = self.telescope(ctx, telescope, depth, mode, next)?
                else {
                    return Ok(None);
                };
                let Some(result) = self.term(ctx, result, under, mode, next)? else {
                    return Ok(None);
                };
                Term::Pi(telescope, result, class)
            }
            Term::Lam(telescope, body) => {
                let Some((telescope, under)) = self.telescope(ctx, telescope, depth, mode, next)?
                else {
                    return Ok(None);
                };
                let Some(body) = self.term(ctx, body, under, mode, next)? else {
                    return Ok(None);
                };
                Term::Lam(telescope, body)
            }
            Term::TupleTy(telescope, class) => {
                let Some((telescope, _)) = self.telescope(ctx, telescope, depth, mode, next)? else {
                    return Ok(None);
                };
                Term::TupleTy(telescope, class)
            }
            Term::Tuple(ty, fields) => {
                let Some(ty) = self.term(ctx, ty, depth, mode, next)? else {
                    return Ok(None);
                };
                let Some(fields) = self.terms(ctx, fields, depth, mode, next)? else {
                    return Ok(None);
                };
                Term::Tuple(ty, fields)
            }
            // A path on the binder, where the binder is gone, is the field
            // of its value: a projection stands on a path, never on a
            // constructor (`lang.md` 2.6).
            Term::Proj(..) if matches!(mode, Mode::Inline) && self.on_binder(ctx, term, depth, 0) => {
                let Some(value) = self.path_value(ctx, term, 0)? else {
                    return Ok(None);
                };
                let now = Inline::depth(mode, depth);
                let value = quote(ctx.cx_mut(), now, &value, QuoteMode::Folded)?;
                return Ok(Some(placed(ctx, value, origin, 0)?));
            }
            Term::Proj(base, field, name) => {
                let Some(base) = self.term(ctx, base, depth, mode, next)? else {
                    return Ok(None);
                };
                Term::Proj(base, field, name)
            }
            Term::Let(id) => {
                let Some(data) = ctx.cx().store().let_data(id) else {
                    return Err(ElabError::Core(CoreError::BadId));
                };
                let (Some(ty), Some(value)) = (
                    self.term(ctx, data.ty, depth, mode, next)?,
                    self.term(ctx, data.value, depth, mode, next)?,
                ) else {
                    return Ok(None);
                };
                let Some(body) = self.term(ctx, data.body, one_more(depth), mode, next)? else {
                    return Ok(None);
                };
                let made = ctx.cx_mut().store_mut().add_let(LetData {
                    ty,
                    value,
                    body,
                    ..data
                });
                Term::Let(made)
            }
            Term::Match(id) => return self.match_term(ctx, id, depth, mode, origin, next),
            Term::Fix(id) => {
                let Some(data) = ctx.cx().store().fix_data(id) else {
                    return Err(ElabError::Core(CoreError::BadId));
                };
                let Some((telescope, under)) =
                    self.telescope(ctx, data.telescope, depth, mode, next)?
                else {
                    return Ok(None);
                };
                let Some(result) = self.term(ctx, data.result, under, mode, next)? else {
                    return Ok(None);
                };
                // The body stands under the parameters and the function itself.
                let Some(body) = self.term(ctx, data.body, one_more(under), mode, next)? else {
                    return Ok(None);
                };
                let made = ctx.cx_mut().store_mut().add_fix(FixData {
                    telescope,
                    result,
                    body,
                    ..data
                });
                Term::Fix(made)
            }
        };
        Ok(Some(ctx.add(made, origin)))
    }

    /// A `match`. One on the binder, where the binder is gone, gets the value
    /// bound once around it: the `Match` of the core takes a path apart, and
    /// taking the value apart is one use of it.
    fn match_term(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        id: MatchId,
        depth: Lvl,
        mode: Mode,
        origin: Origin,
        rec: u32,
    ) -> Elab<'r, Option<TermId>> {
        let Some(data) = ctx.cx().store().match_data(id) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let wrap = matches!(mode, Mode::Inline) && self.on_binder(ctx, data.scrutinee, depth, 0);
        if !wrap {
            return Ok(self
                .matching(ctx, id, depth, mode, rec)?
                .map(|made| ctx.add(Term::Match(made), origin)));
        }
        let outside = Lvl(depth.0.saturating_sub(1));
        let Some(made) = self.matching(ctx, id, depth, Mode::Bound(depth), rec)? else {
            return Ok(None);
        };
        let value = quote(ctx.cx_mut(), outside, self.whole, QuoteMode::Folded)?;
        let value = placed(ctx, value, origin, 0)?;
        let ty = quote(ctx.cx_mut(), outside, self.ty, QuoteMode::Folded)?;
        let body = ctx.add(Term::Match(made), origin);
        let bound = ctx.cx_mut().store_mut().add_let(LetData {
            name: self.name,
            ty,
            written: Written::None,
            value,
            body,
        });
        Ok(Some(ctx.add(Term::Let(bound), origin)))
    }

    /// [`Inline::term`] on each term of a range.
    fn terms(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        range: TermRange<TermId>,
        depth: Lvl,
        mode: Mode,
        rec: u32,
    ) -> Elab<'r, Option<TermRange<TermId>>> {
        let written = ctx.cx().store().terms(range).to_vec();
        let mut made = Vec::with_capacity(written.len());
        for term in written {
            let Some(term) = self.term(ctx, term, depth, mode, rec)? else {
                return Ok(None);
            };
            made.push(term);
        }
        Ok(Some(ctx.cx_mut().store_mut().add_terms(&made)))
    }

    /// [`Inline::term`] on the binders of a telescope, and the depth under all
    /// of them.
    fn telescope(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        telescope: TelescopeId,
        depth: Lvl,
        mode: Mode,
        rec: u32,
    ) -> Elab<'r, Option<(TelescopeId, Lvl)>> {
        let Some(written) = ctx
            .cx()
            .store()
            .telescope(telescope)
            .map(<[Binder]>::to_vec)
        else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let mut made = Vec::with_capacity(written.len());
        let mut here = depth;
        for binder in written {
            let Some(ty) = self.term(ctx, binder.ty, here, mode, rec)? else {
                return Ok(None);
            };
            let default = match binder.default {
                lus_term::term::Default::Given(default) => {
                    match self.term(ctx, default, here, mode, rec)? {
                        Some(default) => lus_term::term::Default::Given(default),
                        None => return Ok(None),
                    }
                }
                other => other,
            };
            made.push(Binder {
                ty,
                default,
                ..binder
            });
            here = one_more(here);
        }
        Ok(Some((ctx.cx_mut().store_mut().add_telescope(&made), here)))
    }

    /// [`Inline::term`] on the parts of a `match`: the scrutinee where it
    /// stands, the motive under one binder, each branch under its fields and
    /// then its hypotheses, the catch-all under none.
    fn matching(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        id: MatchId,
        depth: Lvl,
        mode: Mode,
        rec: u32,
    ) -> Elab<'r, Option<MatchId>> {
        let Some(data) = ctx.cx().store().match_data(id) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let (Some(scrutinee), Some(motive)) = (
            self.term(ctx, data.scrutinee, depth, mode, rec)?,
            self.term(ctx, data.motive, one_more(depth), mode, rec)?,
        ) else {
            return Ok(None);
        };
        let written = ctx.cx().store().branches(data.branches).to_vec();
        let mut branches = Vec::with_capacity(written.len());
        for branch in written {
            let fields = match branch.ctor {
                Some(ctor) => match ctx.cx().signature().ctor(ctor) {
                    Some(decl) => ctx.cx().store().telescope_len(decl.own_fields),
                    None => return Err(ElabError::Core(CoreError::BadId)),
                },
                None => {
                    u32::try_from(ctx.cx().store().names(branch.names).len()).unwrap_or(u32::MAX)
                }
            };
            let under_fields = Lvl(depth.0.saturating_add(fields));
            let Some((hypotheses, under)) =
                self.telescope(ctx, branch.hypotheses, under_fields, mode, rec)?
            else {
                return Ok(None);
            };
            let Some(body) = self.term(ctx, branch.body, under, mode, rec)? else {
                return Ok(None);
            };
            branches.push(BranchData {
                hypotheses,
                body,
                ..branch
            });
        }
        let default = match data.default {
            Some(default) => match self.term(ctx, default, depth, mode, rec)? {
                Some(default) => Some(default),
                None => return Ok(None),
            },
            None => None,
        };
        // The type the `match` holds of a proof stands where its scrutinee
        // does.
        let of = match data.of {
            Some(of) => match self.term(ctx, of, depth, mode, rec)? {
                Some(of) => Some(of),
                None => return Ok(None),
            },
            None => None,
        };
        // So does the proof a `match` on a quotient holds.
        let respects = match data.respects {
            Some(proof) => match self.term(ctx, proof, depth, mode, rec)? {
                Some(proof) => Some(proof),
                None => return Ok(None),
            },
            None => None,
        };
        // The arguments of the scrutinee's type stand where it does.
        let invert = match data.invert {
            Some(invert) => {
                let written: Vec<TermId> = ctx.cx().store().terms(invert).to_vec();
                let mut made = Vec::with_capacity(written.len());
                for term in written {
                    match self.term(ctx, term, depth, mode, rec)? {
                        Some(term) => made.push(term),
                        None => return Ok(None),
                    }
                }
                Some(ctx.cx_mut().store_mut().add_terms(&made))
            }
            None => None,
        };
        let range = ctx.cx_mut().store_mut().add_branches(&branches);
        Ok(Some(ctx.cx_mut().store_mut().add_match(MatchData {
            scrutinee,
            motive,
            branches: range,
            default,
            of,
            respects,
            invert,
            ..data
        })))
    }
}

/// A term the checker wrote, with every node of its applications and tuples
/// placed at `origin`: the value of an `as` name stands where the name is
/// used, so a usage error about a field it holds points at that use.
fn placed<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId, origin: Origin, rec: u32) -> Elab<'r, TermId> {
    if rec >= MAX_PATH {
        return Ok(term);
    }
    let next = rec.saturating_add(1);
    let Some(node) = ctx.cx().store().term(term) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let node = match node {
        Term::App(head, args) => {
            let head = placed(ctx, head, origin, next)?;
            let written = ctx.cx().store().terms(args).to_vec();
            let mut made = Vec::with_capacity(written.len());
            for arg in written {
                made.push(placed(ctx, arg, origin, next)?);
            }
            Term::App(head, ctx.cx_mut().store_mut().add_terms(&made))
        }
        Term::Tuple(ty, fields) => {
            let written = ctx.cx().store().terms(fields).to_vec();
            let mut made = Vec::with_capacity(written.len());
            for field in written {
                made.push(placed(ctx, field, origin, next)?);
            }
            Term::Tuple(ty, ctx.cx_mut().store_mut().add_terms(&made))
        }
        Term::Proj(base, field, name) => Term::Proj(placed(ctx, base, origin, next)?, field, name),
        other => other,
    };
    Ok(ctx.add(node, origin))
}

/// One binder more.
fn one_more(depth: Lvl) -> Lvl {
    Lvl(depth.0.saturating_add(1))
}

/// The body of a branch, and what it changed in locals that outlive it.
///
/// Only this branch made those changes, so they are not the values of the
/// locals after the `match`: they are queued marked as a branch's, and the
/// block that reads such a local after the `match` is refused until its
/// value after a `match` is built (`lang.md` 2.7).
fn body_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    (case, first): (&Case, usize),
    expected: &Value<'r>,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, TermId> {
    use crate::ctx::StaleKind;
    let aside = ctx.take_rebinds(0);
    let used = ctx.token_uses_len();
    // What the branches before this one changed is not on its path. What
    // the statement changed before the `match` stays unbound in it, and a
    // block puts those back first when it ends.
    let aside_branches = ctx.take_stale(StaleKind::Branch);
    let before = ctx.take_stale(StaleKind::Statement);
    let count = before.len();
    for stale in before {
        ctx.note_stale(stale);
    }
    // A branch that is held to what the branches leave ends at each
    // expression in tail position of its body (`lang.md` 2.6).
    let path = crate::meets::enter_path(ctx, case.body, expected);
    let made = match crate::block::enter_branch(ctx, case.body, expected) {
        Ok(Some(value)) => {
            let made = branch_body(ctx, shape, (case, first), &value, rest);
            crate::block::leave_branch(ctx);
            made
        }
        Ok(None) => branch_body(ctx, shape, (case, first), expected, rest),
        Err(error) => Err(error),
    };
    let made = match path {
        Ok(true) => {
            crate::meets::leave_path(ctx);
            made
        }
        Ok(false) => made,
        Err(error) => made.and(Err(error)),
    };
    // The tokens this branch used are still there for the next one.
    ctx.leave_branch_uses(used);
    let changed = ctx.take_rebinds(0);
    let mut own = ctx.take_stale(StaleKind::Statement);
    let own_new = own.split_off(count.min(own.len()));
    for stale in own {
        ctx.note_stale(stale);
    }
    let mut own = own_new;
    own.extend(ctx.take_stale(StaleKind::Branch));
    let at = ctx.loc_of_span(pat_span(ctx, case.pat));
    for rebind in aside {
        ctx.note_rebind(rebind);
    }
    for stale in aside_branches {
        ctx.note_stale(stale);
    }
    // The rest of the statement after the `match` reads what this branch
    // changed only once every branch is checked.
    for mut stale in own {
        stale.kind = StaleKind::Branch;
        ctx.note_stale(stale);
    }
    for mut rebind in changed {
        if rebind.branch.is_none() {
            let why = crate::changes::IN_A_BRANCH;
            rebind.branch = Some(crate::changes::Branched { at, why });
        }
        ctx.note_rebind(rebind);
    }
    made
}

/// The body of a branch: the expression the source wrote, or the rest of the
/// block that a binding gives. A mismatch in a branch whose expected type
/// kept the scrutinee says so (`lang.md` 2.6).
///
/// A variable the branch binds whose address its body takes, or that holds
/// an array, is a cell from the start of the body (`lang.md` 2.10): `first`
/// is where the variables of the branch start among the locals.
fn branch_body<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    (case, first): (&Case, usize),
    expected: &Value<'r>,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, TermId> {
    let made = match case.body {
        Some(expr) => {
            // The body of a branch is a hoist point. A body that is a block is
            // a hoist point at each of its statements, and `hoist` stops at
            // the nearer point, so wrapping it again finds nothing.
            // Where the branches leave a tuple, what is bound in front of
            // the body wraps that tuple, and an operator of two literals is
            // still of the type of the value (`lang.md` 2.7, 2.12).
            let made = crate::block::made_type(ctx, expr, expected)?;
            let mut body = |ctx: &mut Ctx<'_, 'r>| check(ctx, expr, expected);
            let mut hoisted = |ctx: &mut Ctx<'_, 'r>| {
                hoist::tail_point_of(ctx, expr, (Some(&made), expected), &mut body)
            };
            // The body is a statement of its own too: a move that what it
            // binds in front asks is written in front of it, inside the
            // branch (`lang.md` 4.6), as a body with statements has it.
            let mut statement =
                |ctx: &mut Ctx<'_, 'r>| crate::moves::statement(ctx, Some(&made), &mut hoisted);
            let origin = ctx.origin_of_expr(expr);
            let nodes = [lus_syntax::ast::NodeId::Expr(expr)];
            crate::memory::with_cells(ctx, first, &nodes, expr, origin, &mut statement)
        }
        None => match rest {
            Some(run) => run(ctx),
            // Only a binding leaves the body out, and a binding always gives
            // one.
            None => Err(ElabError::Core(CoreError::BadId)),
        },
    };
    let made = match (made, shape.bound) {
        (Err(ElabError::Mismatch(mut mismatch)), Some(level)) => {
            // The binding of the scrutinee is printed as the scrutinee.
            let mut names = mismatch.at.names.to_vec();
            if let Some(slot) = names.get_mut(level.0 as usize) {
                *slot = shape.bound_name;
            }
            mismatch.at.names = names.into();
            Err(ElabError::Mismatch(mismatch))
        }
        (other, _) => other,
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
fn kept_the_scrutinee<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    error: ElabError<'r>,
) -> ElabError<'r> {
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
struct Nested<'r> {
    /// The level of the variable the field was bound to. It is a level and
    /// not an index because each nested match stands inside the one before
    /// it, so the same variable has a different index in each.
    level: Lvl,
    /// Its type.
    ty: Value<'r>,
    /// The pattern that takes it apart.
    pat: PatId,
}

/// Wraps the body in one nested match for each field that asked for one.
///
/// The variable of a field is written out here and not where the fields were
/// pushed: the nested matches open one inside the next, each with binders of
/// its own, so an index taken once would be stale by the second one.
fn open_nested<'r>(
    ctx: &mut Ctx<'_, 'r>,
    nested: &[Nested<'r>],
    expected: &Value<'r>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let Some((first, later)) = nested.split_first() else {
        return body(ctx);
    };
    let origin = ctx.origin_of_pat(first.pat);
    let Some(ix) = first.level.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let term = ctx.add(Term::Var(ix), origin);
    let mut inner = |ctx: &mut Ctx<'_, 'r>| open_nested(ctx, later, expected, body);
    pattern::bind_field(ctx, term, &first.ty, first.pat, expected, &mut inner)
}

/// The catch-all: elaborated once, with its name a transparent binding equal
/// to the scrutinee and no equation.
///
/// `default` stands under no binder of its own, so the name is a
/// `Let` around the body whose value is the scrutinee. The scrutinee is a
/// path, so nothing is computed a second time.
fn catch_all<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    case: &Case,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, TermId> {
    let here = ctx.locals_len();
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let (pat, as_name) = without_as(ctx, case.pat);
        let ty = ctx.quote(&shape.subject.ty)?;
        let name = match ctx.pat(pat) {
            Pat::Name(found) => {
                let name = ctx.name(found.sym);
                ctx.push_defined(Some(found.sym), name, shape.subject.ty, shape.inner_value);
                Some(name)
            }
            _ => None,
        };
        // `_ as name` and `other as name` name the scrutinee as it is.
        let whole = (&shape.subject.ty, &shape.inner_value);
        let body = with_as(ctx, as_name, whole, &mut |ctx| {
            let expected = shape.expected(ctx, &shape.inner_value)?;
            body_of(ctx, shape, (case, here), &expected, &mut *rest)
        })?;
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
        value: shape.scrutinee,
        body,
    });
    let origin = ctx.origin_of_pat(case.pat);
    Ok(ctx.add(Term::Let(id), origin))
}

// ---- a tuple ----------------------------------------------------------------

/// One branch has a pattern that is a tuple of the right length, or a
/// catch-all.
fn tuple<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    closure: &Closure<'r>,
    cases: &[Case],
    at: Origin,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, TermId> {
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
        // A catch-all takes the tuple as it is and binds no field.
        Pat::Wildcard | Pat::Name(_) => {
            (Vec::new(), Some(catch_all(ctx, shape, case, &mut *rest)?))
        }
        Pat::Tuple(fields) => {
            let made = tuple_branch(ctx, shape, closure, &binders, case, fields, &mut *rest)?;
            (vec![made], None)
        }
        Pat::Ctor { name, .. } => return Err(no_constructor_of_a_tuple(ctx, name)),
        Pat::As { .. } => return Err(as_on_as()),
        // A file the parser could not read is not checked.
        Pat::Error => {
            let origin = ctx.origin_of_pat(pat);
            let loc = ctx.loc(origin);
            return Err(ElabError::never_reached(
                loc,
                "a pattern the parser could not read",
            ));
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
        on_a_binding: shape.named.is_some(),
        place: None,
        of: None,
        respects: None,
        invert: None,
    });
    Ok(ctx.add(Term::Match(id), at))
}

/// The one branch of a tuple: every field becomes a `Bound` local, and a
/// `Bound` scrutinee with no definition learns that it is the tuple of them.
fn tuple_branch<'r>(
    ctx: &mut Ctx<'_, 'r>,
    shape: &Shape<'_, 'r>,
    closure: &Closure<'r>,
    binders: &[Binder],
    case: &Case,
    pats: Range<FieldPat>,
    rest: Rest<'_, '_, 'r>,
) -> Elab<'r, BranchData> {
    let here = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let (pat, as_name) = without_as(ctx, case.pat);
        let written = ctx
            .ast()
            .map_or(Vec::new(), |ast| ast.field_pats(pats).to_vec());
        let erased = subject_at_zero(ctx, shape.subject.term);
        let opened = open_fields(
            ctx,
            (binders, erased),
            closure.env,
            &written,
            pat,
            (Shown::Tuple, shape.text.as_deref()),
        )?;
        hold_fields(ctx, shape, binders, &opened.values, pat)?;
        keep_left_out(ctx, shape, &opened.left)?;
        left_out_under_as(ctx, &opened.left, as_name);
        let ty = shape.subject.ty;
        let applied = Value::Tuple(
            Lazy::ready(ctx.cx().region(), ty),
            ctx.cx().region().run_of(&opened.values),
        );
        let computed = fields_of_the_value(ctx, shape, None, &opened.values)?;
        let refines = refines_the_name(ctx, shape);
        let known = define_scrutinee(ctx, shape, applied)?;
        let expected = shape.expected(ctx, &known)?;
        let owed = Owed {
            ty: shape.subject.ty,
            left: shape.value,
            written: Some((shape.scrutinee, shape.depth_match)),
            right: applied,
        };
        let hypotheses = push_hypotheses(ctx, &[owed], case.pat, refines || computed)?;
        let body = with_as(ctx, as_name, (&shape.subject.ty, &applied), &mut |ctx| {
            open_nested(ctx, &opened.nested, &expected, &mut |ctx| {
                body_of(ctx, shape, (case, here), &expected, &mut *rest)
            })
        })?;
        Ok((opened.names, hypotheses, body))
    })(ctx);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(here);
    let (names, hypotheses, body) = made?;
    let names = ctx.cx_mut().store_mut().add_names(&names);
    let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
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
pub(crate) fn without_as<'r>(ctx: &Ctx<'_, 'r>, pat: PatId) -> (PatId, Option<Ident>) {
    match ctx.pat(pat) {
        Pat::As { pat: inner, name } => (inner, Some(name)),
        _ => (pat, None),
    }
}

/// What a branch of a `match` on an inductive type matches.
fn kind<'r>(ctx: &mut Ctx<'_, 'r>, pat: PatId, type_con: TypeConId) -> Elab<'r, Kind> {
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
        Pat::As { .. } => Err(as_on_as()),
        // A file the parser could not read is not checked.
        Pat::Error => {
            let origin = ctx.origin_of_pat(pat);
            let loc = ctx.loc(origin);
            Err(ElabError::never_reached(
                loc,
                "a pattern the parser could not read",
            ))
        }
    }
}

/// An `as` on a pattern that is an `as`. The parser puts one `as` after a
/// pattern, and nothing groups in a pattern (`lang.md` 2.1), so a pattern
/// that one `as` was taken off is never an `as`: this is the compiler's own
/// fault.
fn as_on_as<'r>() -> ElabError<'r> {
    ElabError::Core(CoreError::Malformed)
}

/// The constructor of that name of that type, when it is visible here
/// (`lang.md` 2.9).
pub(crate) fn visible_ctor<'r>(
    ctx: &Ctx<'_, 'r>,
    type_con: TypeConId,
    name: Ident,
) -> Option<CtorId> {
    let ctor = ctx.ctor_of(type_con, name.sym)?;
    if ctx.ctor_is_visible(type_con, ctor) {
        Some(ctor)
    } else {
        None
    }
}

/// The field patterns of a branch, which a bare constructor name has none of.
pub(crate) fn fields_of<'r>(ctx: &Ctx<'_, 'r>, pat: PatId) -> Vec<FieldPat> {
    let range = match ctx.pat(pat) {
        Pat::Ctor { fields, .. } | Pat::Tuple(fields) => fields,
        _ => Range::EMPTY,
    };
    ctx.ast()
        .map_or(Vec::new(), |ast| ast.field_pats(range).to_vec())
}

/// What the fields of one branch turned out to be.
struct Opened<'r> {
    /// One value for each binder, in declaration order.
    values: Vec<Value<'r>>,
    /// The name each one takes in the core term.
    names: Vec<Name>,
    /// The fields whose pattern goes on into a nested match.
    nested: Vec<Nested<'r>>,
    /// The fields the pattern leaves out: the number of each and the level of
    /// the variable it stays in.
    left: Vec<(usize, Lvl)>,
}

/// What the entries of a pattern belong to, for the messages.
#[derive(Clone, Copy)]
pub(crate) enum Shown {
    /// A constructor.
    Ctor(CtorId),
    /// A tuple.
    Tuple,
}

/// Brings the fields of a constructor or of a tuple into scope as `Bound`
/// locals, matched to the telescope by [`match_fields`]. A field the pattern
/// leaves out is still bound, to a local no name of the source reaches: it
/// stays in the value (`lang.md` 2.6).
fn open_fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (binders, erased): (&[Binder], bool),
    outer: Env<'r>,
    written: &[FieldPat],
    pat: PatId,
    how: (Shown, Option<&str>),
) -> Elab<'r, Opened<'r>> {
    let (shown, path) = how;
    let slots = match_fields(ctx, binders, written, pat, shown)?;
    let mut env = outer;
    let mut values = Vec::with_capacity(binders.len());
    let mut names = Vec::with_capacity(binders.len());
    let mut nested: Vec<Nested> = Vec::new();
    let mut left: Vec<(usize, Lvl)> = Vec::new();
    for (at, binder) in binders.iter().enumerate() {
        let ty = ctx.eval_in(&env, binder.ty)?;
        let found = slots.get(at).copied().flatten();
        let bound = match found {
            Some(pat) => field_name(ctx, pat),
            // A field left out stays in the value (`lang.md` 2.6). No name of
            // the source reaches it, and a usage error about it names the
            // field: by its path when the value is a path, by its own name
            // when the value is the binding with no name.
            None => {
                let name = match path {
                    Some(path) => {
                        let field = ctx.text_of(binder.name);
                        ctx.made_name(&format!("{path}.{field}"))
                    }
                    None => binder.name,
                };
                BoundAs::Variable(None, name)
            }
        };
        let (sym, name) = match bound {
            BoundAs::Variable(sym, name) => (sym, name),
            BoundAs::Nested(_) => (None, ctx.no_name()),
        };
        let level = ctx.push_bound(sym, name, ty, Some(binder.mark_shim()));
        // A field of a value held at `ghost` is no name in hand (rule 5 of
        // `lang.md` 1.3, and 2.10).
        if erased {
            ctx.hold_out_of_hand();
        }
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
        env = env.push(ctx.cx().region(), value);
        values.push(value);
        names.push(name);
        if found.is_none() {
            left.push((at, level));
        }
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
            BoundAs::Variable(..) => {}
        }
    }
    Ok(Opened {
        values,
        names,
        nested,
        left,
    })
}

/// How one field of a pattern binds.
enum BoundAs {
    /// A plain variable, with the name the source gave it.
    Variable(Option<lus_syntax::intern::Symbol>, Name),
    /// Anything else: a fresh variable and a nested match around the body.
    Nested(PatId),
}

/// What a field pattern does: a bare name binds the field, `_` binds it to a
/// local no name reaches, and any other pattern takes it apart (`lang.md`
/// 2.6).
fn field_name<'r>(ctx: &mut Ctx<'_, 'r>, pat: PatId) -> BoundAs {
    match ctx.pat(pat) {
        Pat::Wildcard => BoundAs::Variable(None, ctx.no_name()),
        Pat::Name(name) => {
            let text = ctx.name(name.sym);
            BoundAs::Variable(Some(name.sym), text)
        }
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
pub(crate) fn match_fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &[Binder],
    written: &[FieldPat],
    pat: PatId,
    shown: Shown,
) -> Elab<'r, Vec<Option<PatId>>> {
    let alone = written.len() == 1 && matches!(ctx.pat(pat), Pat::Tuple(_));
    // A pattern follows the class of the type it takes apart, read at the
    // declaration as a call reads its callee's: a runtime value names its
    // fields, an erased one takes them by position (`lang.md` 2.3 and 2.6).
    let runtime = match shown {
        Shown::Ctor(ctor) => {
            let Some(decl) = ctx.cx().signature().ctor(ctor) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            let class = crate::roles::former_class(ctx, decl.type_con)?;
            crate::roles::Callee::of_class(class) == crate::roles::Callee::Runtime
        }
        // A tuple type gave its fields their roles by its own class.
        Shown::Tuple => binders
            .iter()
            .any(|binder| matches!(binder.role, Role::Named | Role::Found)),
    };
    let mut slots: Vec<Option<PatId>> = vec![None; binders.len()];
    // A tuple pattern of one bare name binds the field of that name, of any
    // role, on a tuple of any class, and leaves the others out
    // (`lang.md` 2.13).
    if alone
        && let [only] = written
        && only.name.is_none()
        && let Pat::Name(name) = ctx.pat(only.pat)
        && matches!(shown, Shown::Tuple)
    {
        let text = ctx.name(name.sym);
        let Some(at) = binders.iter().position(|binder| binder.name == text) else {
            return Err(no_field_of_that_name(ctx, name, binders));
        };
        if let Some(slot) = slots.get_mut(at) {
            *slot = Some(only.pat);
        }
        return Ok(slots);
    }
    // Of an erased value a field with a default is positional too: written in
    // its place, by name, or left out (`lang.md` 2.3).
    let mut positional = binders
        .iter()
        .enumerate()
        .filter(|(_, binder)| !runtime && matches!(binder.role, Role::Positional | Role::Defaulted))
        .map(|(at, _)| at);
    let mut plain = 0usize;
    let mut too_many = false;
    // The last field an entry took, to check the order, and the last one an
    // entry took by name, after which no entry is positional.
    let mut last: Option<usize> = None;
    let mut by_label: Option<usize> = None;
    // Each entry by the order of its field and its text, and whether two
    // stand out of the order of the declaration: a warning whose fix writes
    // them in order, since a pattern runs nothing (`lang.md` 2.6).
    let mut placed: Vec<((u8, usize), Span)> = Vec::new();
    let mut disordered: Option<ElabError<'r>> = None;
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
            if let Some(at) = by_label {
                return Err(positional_after_name(ctx, field.pat, binders, at));
            }
            // With no positional field left the entry is one too many,
            // which the count below reports.
            match positional.next() {
                Some(at) => {
                    if let Some(slot) = slots.get_mut(at) {
                        *slot = Some(field.pat);
                    }
                    last = Some(at);
                }
                None => too_many = true,
            }
            continue;
        };
        let text = ctx.name(label.sym);
        let Some(at) = binders.iter().position(|binder| binder.name == text) else {
            // A bare name on a runtime value is the pun on a field of that
            // name, and there is none: the field it was meant for is missing.
            if field.name.is_none() {
                return Err(pun_on_no_field(ctx, label, binders, &slots, shown));
            }
            return Err(no_field(ctx, label, binders, shown));
        };
        let Some(binder) = binders.get(at) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        // A field taken by position written by its name means that field: a
        // second spelling, read as written. Its fix would write every
        // positional field in its place, which a pattern of one entry cannot,
        // so there is none and nothing is said (`lang.md` 8).
        if slots.get(at).copied().flatten().is_some() {
            return Err(given_twice(ctx, label));
        }
        // `name = _` binds nothing: it is the field left out, and a warning
        // whose fix takes the entry off.
        if let Pat::Wildcard = ctx.pat(inner) {
            let spelled = leave_it_out(ctx, label, field.pat, written);
            ctx.spell(spelled);
            continue;
        }
        // On a runtime value the bare `name` binds a named field, and an
        // implicit field takes `name = pattern` (`lang.md` 2.6): the bare
        // name there means `name = name`, a warning.
        let named = binder.role == Role::Named;
        if field.name.is_none() && !named {
            let spelled = write_it_out(ctx, label);
            ctx.spell(spelled);
        }
        let entry = match field.name {
            Some(label) => label.span.join(pat_span(ctx, field.pat)),
            None => pat_span(ctx, field.pat),
        };
        placed.push((order_of(binders, at), entry));
        if field.name.is_some()
            && named
            && let Pat::Name(bound) = ctx.pat(inner)
            && bound.sym == label.sym
            && !alone
            && !ctx.is_made_pat(inner)
        {
            // The pattern means what the pun does: the definition is
            // checked on.
            let spelled = write_the_name(ctx, label, bound);
            ctx.spell(spelled);
        }
        if let Some(before) = last
            && out_of_order(binders, before, at)
            && disordered.is_none()
        {
            disordered = Some(comes_before(ctx, label, binders, before, at));
        }
        if let Some(slot) = slots.get_mut(at) {
            *slot = Some(inner);
        }
        last = Some(at);
        by_label = Some(at);
    }
    // Every positional field of an erased value takes an entry; one with a
    // default may be left out.
    let missing = binders
        .iter()
        .zip(&slots)
        .any(|(binder, slot)| !runtime && binder.role == Role::Positional && slot.is_none());
    if too_many || missing {
        return Err(wrong_count(ctx, pat, binders, plain, shown));
    }
    if let Some(ElabError::Plain(mut diagnostic)) = disordered {
        if let Some(edit) = in_order(ctx, &placed) {
            diagnostic.edits.push(edit);
        }
        ctx.spell(*diagnostic);
    }
    Ok(slots)
}

/// The edit that writes the entries of a pattern in the order of their
/// fields: the text from the first entry to the last, each entry's own text
/// in that order. Nothing when the text cannot be read.
fn in_order<'r>(
    ctx: &Ctx<'_, 'r>,
    placed: &[((u8, usize), Span)],
) -> Option<lus_diag::diagnostic::Edit> {
    let first = placed.first()?.1;
    let last = placed.last()?.1;
    let loc = ctx.loc_of_span(first.join(last));
    let source = ctx.session().sources.text(loc.file);
    let mut sorted = placed.to_vec();
    sorted.sort_by_key(|(order, _)| *order);
    let texts: Option<Vec<&str>> = sorted
        .iter()
        .map(|(_, span)| source.get(span.start as usize..span.end as usize))
        .collect();
    Some(lus_diag::diagnostic::Edit {
        loc,
        replacement: texts?.join(", "),
    })
}

/// Where a field stands in the order of a pattern's entries: the named and
/// positional fields first, then the implicit ones, each in the order of
/// the declaration (`lang.md` 2.6).
fn order_of(binders: &[Binder], at: usize) -> (u8, usize) {
    let group = match binders.get(at).map(|binder| binder.role) {
        Some(Role::Named | Role::Positional) => 0,
        _ => 1,
    };
    (group, at)
}

/// LUS2011: the one bare name of a tuple pattern names no field of the
/// tuple, with its fields, the closest first (`lang.md` 2.13).
fn no_field_of_that_name<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: Ident,
    binders: &[Binder],
) -> ElabError<'r> {
    let text = ctx.text(name.sym).to_string();
    let fields: Vec<String> = binders
        .iter()
        .map(|binder| ctx.text_of(binder.name))
        .filter(|field| field != "_")
        .collect();
    let ordered = crate::path::nearest_first(&text, &fields);
    let loc = ctx.loc_of_span(name.span);
    let message = match ordered.first() {
        Some(closest) => format!("this tuple has no field `{text}`: the closest is `{closest}`"),
        None => format!("this tuple has no field `{text}`"),
    };
    ElabError::of(
        Diagnostic::new(codes::NO_SUCH_FIELD, loc, message)
            .with_data("name", Data::str(text))
            .with_data(
                "fields",
                Data::List(ordered.into_iter().map(Data::Str).collect()),
            ),
    )
}

/// LUS2020: a bare name on a runtime value that names no field. It is the pun
/// of a named entry, so the field it was meant for is missing its
/// `name = pattern`; with one field left to name, the message names it.
fn pun_on_no_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    label: Ident,
    binders: &[Binder],
    slots: &[Option<PatId>],
    shown: Shown,
) -> ElabError<'r> {
    let text = ctx.text(label.sym).to_string();
    let what = match shown {
        Shown::Ctor(ctor) => format!("`.{}`", ctor_text(ctx, ctor)),
        Shown::Tuple => "this tuple".to_string(),
    };
    let free: Vec<String> = binders
        .iter()
        .zip(slots)
        .filter(|(binder, slot)| slot.is_none() && by_name(binder))
        .map(|(binder, _)| ctx.text_of(binder.name))
        .collect();
    let message = match free.as_slice() {
        [only] => {
            format!("{what} has no field `{text}`: missing `{only} = ...`; write `{only} = {text}`")
        }
        _ => format!(
            "{what} has no field `{text}`: missing `name = ...`; a field is taken by its name"
        ),
    };
    missing_entry(ctx, label.span, message)
}

/// Whether the field at `at` may not come after the one at `before`: the
/// runtime fields come first and the implicit ones after, each group in the
/// order of the declaration (`lang.md` 2.6).
fn out_of_order(binders: &[Binder], before: usize, at: usize) -> bool {
    order_of(binders, at) < order_of(binders, before)
}

// ---- what a scrutinee looks like --------------------------------------------

/// Whether a term is a variable, a top-level name, or a path on one, which is
/// what a `Match` may take apart. `path.rs` asks the same question of the base
/// of a `Proj`, and the two answers agree.
fn is_path<'r>(ctx: &Ctx<'_, 'r>, term: TermId, depth: u32) -> bool {
    if depth >= MAX_PATH {
        return false;
    }
    match ctx.cx().store().term(term) {
        Some(Term::Var(_) | Term::Global(..)) => true,
        Some(Term::Proj(base, ..)) => is_path(ctx, base, depth.saturating_add(1)),
        _ => false,
    }
}

// ---- the errors -------------------------------------------------------------

/// LUS2013: the type of the scrutinee has no constructors to look at.
fn no_constructors<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>, origin: Origin) -> ElabError<'r> {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    let loc = ctx.loc(origin);
    let declared = match ty {
        Value::Rigid(Head::Global(global, ..), _) => {
            ctx.cx()
                .signature()
                .global(*global)
                .and_then(|decl| match decl.kind {
                    GlobalKind::Extern => Some("external"),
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

/// LUS2042: an `Exited` is never taken apart. The one thing done with one is
/// to give it back, so that a function that may stop the program says so in
/// its result (`lang.md` 4.2).
fn match_on_exited<'r>(ctx: &mut Ctx<'_, 'r>, origin: Origin) -> ElabError<'r> {
    let loc = ctx.loc(origin);
    ElabError::of(Diagnostic::new(
        codes::MATCH_ON_EXITED,
        loc,
        "an `Exited` is never taken apart: give it back, in the result of the function, up to `main`",
    ))
}

/// What a value that is no inductive type and no tuple type is, in words
/// (`lang.md` section 8).
fn what_it_is<'r>(ty: &Value<'r>) -> &'static str {
    match ty {
        Value::Pi(_, _) => "a function type",
        Value::Sort(..) => "`Type`",
        Value::Lam(_) => "a function",
        Value::Flex(_, _) => "a type the checker has not worked out yet",
        Value::Ctor(..) | Value::Nat(_) | Value::Integer(..) | Value::Str(_) => "no type at all",
        _ => "not a type with constructors",
    }
}

/// LUS2002: index unification met an unknown, so what it cannot decide is
/// that unknown and not the constructor.
///
/// It stands at the scrutinee, and the two indices are the equation that
/// waits on the unknown.
fn cannot_infer_index<'r>(
    ctx: &mut Ctx<'_, 'r>,
    meta: MetaId,
    left: String,
    right: String,
    origin: Origin,
) -> ElabError<'r> {
    let loc = ctx.loc(origin);
    let ty = ctx.cx().metas().ty(meta).cloned();
    let names = ctx.cx().metas().scope_names(meta);
    let text = match ty {
        Some(ty) => ctx.show(&ty, &names),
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
fn no_branch<'r>(ctx: &mut Ctx<'_, 'r>, missing: &[CtorId], at: Origin) -> ElabError<'r> {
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

/// LUS2045 on a `match` on a proof that gives what is no claim (rule 4 of
/// `lang.md` 1.3).
fn data_out_of_a_match<'r>(
    ctx: &mut Ctx<'_, 'r>,
    claim: &Value<'r>,
    whole: &Value<'r>,
    at: Origin,
) -> ElabError<'r> {
    let names = ctx.names();
    let claim = ctx.show(claim, &names);
    let whole = ctx.show(whole, &names);
    let loc = ctx.loc(at);
    ElabError::of(
        Diagnostic::new(
            codes::DATA_FROM_A_PROOF,
            loc,
            format!(
                "this `match` on a proof of `{claim}` gives a `{whole}`: which constructor proved a proposition is no data, so it gives a proposition or refutes; compute with a `ghost type` instead"
            ),
        )
        .with_data("claim", Data::str(claim))
        .with_data("type", Data::str(whole)),
    )
}

/// LUS2014 for a tuple, which needs its one branch.
fn no_branch_for_tuple<'r>(ctx: &mut Ctx<'_, 'r>, at: Origin) -> ElabError<'r> {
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
fn unreachable<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cases: &[Case],
    pat: PatId,
    covered: usize,
) -> ElabError<'r> {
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
fn ruled_out<'r>(ctx: &mut Ctx<'_, 'r>, pat: PatId, left: String, right: String) -> ElabError<'r> {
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
fn nothing_fits<'r>(ctx: &mut Ctx<'_, 'r>, pat: PatId) -> ElabError<'r> {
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
fn pattern_text<'r>(ctx: &Ctx<'_, 'r>, pat: PatId) -> String {
    match ctx.pat(pat) {
        Pat::Wildcard => "_".to_string(),
        Pat::Name(name) => ctx.text(name.sym).to_string(),
        Pat::Ctor { name, .. } => format!(".{}", ctx.text(name.sym)),
        Pat::Tuple(_) => "a tuple pattern".to_string(),
        Pat::As { pat, name } => format!("{} as {}", pattern_text(ctx, pat), ctx.text(name.sym)),
        Pat::Error => "an earlier branch".to_string(),
    }
}

/// LUS2024: a pattern `.name` that is no constructor of the matched type,
/// with the constructors it has (`lang.md` 2.6).
fn no_such_constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    type_con: TypeConId,
    name: Ident,
) -> ElabError<'r> {
    let text = ctx.text(name.sym).to_string();
    let owner = crate::names::type_name(ctx, type_con).shown;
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
fn no_constructor_of_a_tuple<'r>(ctx: &mut Ctx<'_, 'r>, name: Ident) -> ElabError<'r> {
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
fn not_this_pattern<'r>(ctx: &mut Ctx<'_, 'r>, pat: PatId, what: &str) -> ElabError<'r> {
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

/// LUS2026: a catch-all that covers exactly one constructor, a warning
/// with the pattern to write instead (`lang.md` 2.6).
fn one_constructor<'r>(ctx: &mut Ctx<'_, 'r>, pat: PatId, ctor: CtorId) -> Diagnostic {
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
    .with_data("write", Data::str(write.as_str()))
    .with_edit(loc, write)
}

/// LUS2020 at an entry of a pattern, with the rule it breaks.
fn entry_error<'r>(
    ctx: &mut Ctx<'_, 'r>,
    span: Span,
    message: String,
    rule: &str,
) -> ElabError<'r> {
    let loc = ctx.loc_of_span(span);
    ElabError::of(
        Diagnostic::new(codes::ENTRY_NOT_WRITTEN_AS_ASKED, loc, message)
            .with_data("rule", Data::str(rule)),
    )
}

/// LUS2020 at an entry of a pattern whose fix is `replacement` in its place.
fn entry_error_fixed<'r>(
    ctx: &mut Ctx<'_, 'r>,
    span: Span,
    message: String,
    rule: &str,
    replacement: String,
) -> Diagnostic {
    let loc = ctx.loc_of_span(span);
    Diagnostic::new(codes::ENTRY_NOT_WRITTEN_AS_ASKED, loc, message)
        .with_data("rule", Data::str(rule))
        .with_edit(loc, replacement)
}

/// The span of a pattern as the source wrote it.
fn pat_span<'r>(ctx: &Ctx<'_, 'r>, pat: PatId) -> Span {
    ctx.ast()
        .map_or_else(|| Span::empty(0), |ast| ast.pat_span(pat))
}

/// LUS2020: `.Yes()` where every field is left out: a pattern with no entry
/// is written bare, as a value is (`lang.md` 2.6).
fn write_bare<'r>(ctx: &mut Ctx<'_, 'r>, pat: PatId, name: Ident) -> Diagnostic {
    let text = ctx.text(name.sym).to_string();
    let span = pat_span(ctx, pat);
    entry_error_fixed(
        ctx,
        span,
        format!("a pattern with no entry is written bare: write `.{text}`"),
        &format!("write `.{text}`"),
        format!(".{text}"),
    )
}

/// LUS2055: an entry on a runtime value with neither a name nor a pun.
fn needs_a_name<'r>(ctx: &mut Ctx<'_, 'r>, pat: PatId) -> ElabError<'r> {
    let span = pat_span(ctx, pat);
    missing_entry(
        ctx,
        span,
        "a runtime field is taken by its name: write `name = pattern`, or leave it out".to_string(),
    )
}

/// LUS2055 at an entry of a pattern that names no field it could take.
fn missing_entry<'r>(ctx: &mut Ctx<'_, 'r>, span: Span, message: String) -> ElabError<'r> {
    let loc = ctx.loc_of_span(span);
    ElabError::of(
        Diagnostic::new(codes::ENTRY_MISSING_OR_TWICE, loc, message)
            .with_data("rule", Data::str("missing `name = ...`")),
    )
}

/// LUS2020: a positional entry after one given by name. The implicit fields
/// come after the positional ones.
fn positional_after_name<'r>(
    ctx: &mut Ctx<'_, 'r>,
    pat: PatId,
    binders: &[Binder],
    at: usize,
) -> ElabError<'r> {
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
fn no_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    label: Ident,
    binders: &[Binder],
    shown: Shown,
) -> ElabError<'r> {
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

/// LUS2055: one field given twice: an entry is written once (`lang.md`
/// 2.3 and section 8).
fn given_twice<'r>(ctx: &mut Ctx<'_, 'r>, label: Ident) -> ElabError<'r> {
    let text = ctx.text(label.sym).to_string();
    let loc = ctx.loc_of_span(label.span);
    ElabError::of(
        Diagnostic::new(
            codes::ENTRY_MISSING_OR_TWICE,
            loc,
            format!("`{text}` is given twice: write it once"),
        )
        .with_data("entry", Data::str(text))
        .with_data("rule", Data::str("once")),
    )
}

/// LUS2020: `name = _`, which binds nothing: the field is left out. The
/// fix takes the entry off with the comma that joins it to the next entry,
/// or to the one before when it is the last.
fn leave_it_out<'r>(
    ctx: &mut Ctx<'_, 'r>,
    label: Ident,
    pat: PatId,
    written: &[FieldPat],
) -> Diagnostic {
    let text = ctx.text(label.sym).to_string();
    let span = label.span.join(pat_span(ctx, pat));
    let place = written.iter().position(|field| field.pat == pat);
    let entry_of = |ctx: &Ctx<'_, 'r>, field: &FieldPat| match field.name {
        Some(label) => label.span.join(pat_span(ctx, field.pat)),
        None => pat_span(ctx, field.pat),
    };
    let next = place.and_then(|at| written.get(at.saturating_add(1)));
    let before = place
        .and_then(|at| at.checked_sub(1))
        .and_then(|at| written.get(at));
    // The one entry of a constructor goes with its parentheses: `.Some(value
    // = _)` is `.Some`.
    let alone = || {
        let loc = ctx.loc_of_span(span);
        let text = ctx.session().sources.text(loc.file);
        let before = text.get(..span.start as usize)?.trim_end();
        let after = text.get(span.end as usize..)?;
        let rest = after.trim_start();
        let open = u32::try_from(before.len().checked_sub(1)?).ok()?;
        let close = u32::try_from(text.len() - rest.len() + 1).ok()?;
        let named = before
            .strip_suffix('(')?
            .ends_with(|c: char| c.is_alphanumeric() || c == '_');
        (named && rest.starts_with(')')).then(|| Span::new(open, close))
    };
    let deleted = match (next, before) {
        (Some(next), _) => Some(Span::new(span.start, entry_of(ctx, next).start)),
        (None, Some(before)) => Some(Span::new(entry_of(ctx, before).end, span.end)),
        (None, None) => alone(),
    };
    let loc = ctx.loc_of_span(span);
    let mut diagnostic = Diagnostic::new(
        codes::ENTRY_NOT_WRITTEN_AS_ASKED,
        loc,
        format!("`{text} = _` binds nothing: leave it out"),
    )
    .with_data("rule", Data::str("leave it out"));
    if let Some(deleted) = deleted {
        diagnostic = diagnostic.with_edit(ctx.loc_of_span(deleted), "");
    }
    diagnostic
}

/// LUS2020: `name = name`, which the pun says once.
fn write_the_name<'r>(ctx: &mut Ctx<'_, 'r>, label: Ident, bound: Ident) -> Diagnostic {
    let text = ctx.text(label.sym).to_string();
    entry_error_fixed(
        ctx,
        label.span.join(bound.span),
        format!("`{text} = {text}` names the field twice: write `{text}`"),
        &format!("write `{text}`"),
        text.clone(),
    )
}

/// LUS2020: the bare `name` on an implicit field, which is written
/// `name = pattern` or left out, and which means `name = name`.
fn write_it_out<'r>(ctx: &mut Ctx<'_, 'r>, label: Ident) -> Diagnostic {
    let text = ctx.text(label.sym).to_string();
    entry_error_fixed(
        ctx,
        label.span,
        format!("`{text}` is implicit: write `{text} = {text}`, or leave it out"),
        &format!("write `{text} = {text}`"),
        format!("{text} = {text}"),
    )
}

/// LUS2020: an entry out of the order of the declaration.
fn comes_before<'r>(
    ctx: &mut Ctx<'_, 'r>,
    label: Ident,
    binders: &[Binder],
    before: usize,
    at: usize,
) -> ElabError<'r> {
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
fn wrong_count<'r>(
    ctx: &mut Ctx<'_, 'r>,
    pat: PatId,
    binders: &[Binder],
    found: usize,
    shown: Shown,
) -> ElabError<'r> {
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
fn ctor_text<'r>(ctx: &Ctx<'_, 'r>, ctor: CtorId) -> String {
    ctx.cx()
        .signature()
        .ctor(ctor)
        .map_or_else(|| "?".to_string(), |decl| ctx.text_of(decl.name))
}

/// The branches a source `else` gives, as cases.
pub(crate) fn cases_of<'r>(ctx: &Ctx<'_, 'r>, branches: Range<Branch>) -> Vec<Case> {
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
