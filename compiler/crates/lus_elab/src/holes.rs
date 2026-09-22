//! Holes that stay open.
//!
//! A hole whose type is a proposition is not for unification to solve; a real
//! proof search would decide it. Until one exists, the elaborator has to be
//! able to go on, so [`OpenHoles`] solves every such hole with a `Decided`
//! term that carries the goal and no certificate, and writes the hole down so
//! that the command can report it.
//!
//! **What a goal form is.** A type whose head is `Le`, `Lt`, `Eq`, `Lex` or
//! `NoSize` of the prelude, or `Not` of a goal form. The head is read twice,
//! because the prelude states these five as five different things: `Le`, `Eq`
//! and `Lex` are definitions whose body is a type former, `Lt` and `Not` are
//! functions, and `NoSize` is an `axiom`. `Not` has to be seen before
//! anything is unfolded, since it gives a function type, and `Le` has to be
//! seen after, since the name of the definition hides the type former.
//!
//! **What the goal is.** The hole stood under the locals of its definition,
//! and the metavariable is a function of them, so its type is one `Pi` over
//! those locals. That whole `Pi` is the goal: it is closed, so the `Decided`
//! term stands anywhere, and its binders are the hypotheses with their types.
//! The term the meta is solved with is that `Decided`, and the call the
//! elaborator wrote applies it to the locals, so the type at the hole is the
//! result of the `Pi` at those arguments.

use lus_core::error::CoreError;
use lus_core::eval::{Cx, Unfolding, eval_at, force, force_at_with};
use lus_core::ids::{DecidedId, GlobalId, Lvl, MetaId, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::Builtins;
use lus_core::term::{DecidedData, Term};
use lus_core::value::{Args, Elim, Env, Head, UnfoldHead, Value};
use lus_diag::codes::{self, Code};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;

use crate::ctx::{Ctx, HoleSite};
use crate::unify::HoleSolver;

/// Which decision procedure of `lang.md` section 3 owns a goal, which is what
/// its error code is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum GoalKind {
    /// `Le`, `Lt`, `Lex` or `NoSize`, or `Not` of one: LUS3001.
    Arithmetic,
    /// `Eq`, or `Not` of it: LUS3002.
    Equality,
}

impl GoalKind {
    /// The code a hole of this kind reports when the run may not leave it
    /// open.
    pub fn code(self) -> Code {
        match self {
            GoalKind::Arithmetic => codes::ARITHMETIC_HOLE_FAILS,
            GoalKind::Equality => codes::EQUALITY_HOLE_FAILS,
        }
    }
}

/// One hypothesis of an open hole: a binder of the goal whose own type is a
/// goal form.
#[derive(Clone, Copy, Debug)]
pub struct Hypothesis {
    /// Its name, as the source wrote it.
    pub name: Name,
    /// Its place among the binders, which is how many of them its type
    /// stands under.
    pub at: usize,
    /// Its type, under the binders before it.
    pub ty: TermId,
}

/// One hole `OpenHoles` left open, as it was found.
#[derive(Clone, Debug)]
pub struct OpenHole {
    /// The metavariable the hole made.
    pub meta: MetaId,
    /// Where the hole is written.
    pub origin: Origin,
    /// Which procedure would decide it.
    pub kind: GoalKind,
    /// The names of the binders the goal stands under, outermost first.
    pub names: Vec<Name>,
    /// What the hole has to prove, under those binders.
    pub goal: TermId,
    /// The hypotheses in scope, in the order they were bound.
    pub hypotheses: Vec<Hypothesis>,
}

/// The stand-in solver: it decides nothing and leaves every proof hole open,
/// so that the rest of the library elaborates before a real proof search
/// exists.
pub struct OpenHoles<'a> {
    sites: &'a [HoleSite],
    found: &'a mut Vec<OpenHole>,
}

impl<'a> OpenHoles<'a> {
    /// A solver that reads the places the `_` of the source were written and
    /// writes the holes it opens into `found`.
    pub fn new(sites: &'a [HoleSite], found: &'a mut Vec<OpenHole>) -> OpenHoles<'a> {
        OpenHoles { sites, found }
    }
}

/// Where the `_` that this decided hole stands for is written, when one of
/// the holes of the run now resolves to it.
///
/// The newest site is looked at first: a hole is decided in the definition it
/// was written in, so the one that matches is among the last ones made.
fn site_origin(cx: &Cx, sites: &[HoleSite], decided: DecidedId) -> Option<Origin> {
    sites
        .iter()
        .rev()
        .find(|site| resolves_to(cx, site.meta, decided))
        .map(|site| site.origin)
}

/// True when this metavariable, applied to the context it is a function of,
/// is that decided hole. A meta stands for a function, so it has to be
/// applied before its head can be seen.
fn resolves_to(cx: &Cx, meta: MetaId, decided: DecidedId) -> bool {
    let arity = match cx.metas().ty(meta) {
        Some(Value::Pi(closure)) => cx.store().telescope_len(closure.telescope),
        _ => 0,
    };
    let args: Vec<Value> = (0..arity).map(|at| Value::var(Lvl(at))).collect();
    let spine = if args.is_empty() {
        Vec::new()
    } else {
        vec![Elim::App(Args::from(args))]
    };
    matches!(
        force(cx, Value::Flex(meta, spine)),
        Ok(Value::Rigid(Head::Decided(found), _)) if found == decided
    )
}

impl HoleSolver for OpenHoles<'_> {
    fn solve(
        &mut self,
        cx: &mut Cx,
        _levels: &mut LevelGraph,
        meta: MetaId,
    ) -> Result<bool, CoreError> {
        let Some(ty) = cx.metas().ty(meta).cloned() else {
            return Ok(false);
        };
        // The type of a meta is closed, so it is quoted under no binder. This
        // is the goal itself, and reading it back gives the binders.
        let goal = quote(cx, Lvl(0), &ty, QuoteMode::Folded)?;
        let (names, types, result) = parts_of_goal(cx, goal)?;
        let under = fresh_env(names.len());
        let value = eval_at(cx, &under, result, 0)?;
        let Some(kind) = goal_kind(cx, &value, 0) else {
            return Ok(false);
        };
        let mut hypotheses = Vec::new();
        for (at, ty) in types.iter().enumerate() {
            // The type of binder `at` stands under the binders before it.
            let env = fresh_env(at);
            let value = eval_at(cx, &env, *ty, 0)?;
            if goal_kind(cx, &value, 0).is_some()
                && let Some(name) = names.get(at).copied()
            {
                hypotheses.push(Hypothesis { name, at, ty: *ty });
            }
        }
        let id = cx.store_mut().add_decided(DecidedData {
            goal,
            certificate: None,
        });
        let term = cx.store_mut().add(Term::Decided(id), Origin::CHECKER);
        let solution = eval_at(cx, &Env::empty(), term, 0)?;
        cx.metas_mut().solve(meta, solution)?;
        // The meta that survived may be the one a call made for a binder, not
        // the one the `_` made: unification solves the later of two with the
        // earlier. The error belongs at the `_`, so the site that now stands
        // for this very hole is what says where it is.
        let origin = site_origin(cx, self.sites, id)
            .or_else(|| cx.metas().origin(meta))
            .unwrap_or(Origin::CHECKER);
        self.found.push(OpenHole {
            meta,
            origin,
            kind,
            names,
            goal: result,
            hypotheses,
        });
        Ok(true)
    }
}

/// The binders of a goal and its result: the names, the type of each binder,
/// and the type the hole itself has. A goal with no binder has neither.
fn parts_of_goal(cx: &Cx, goal: TermId) -> Result<(Vec<Name>, Vec<TermId>, TermId), CoreError> {
    let node = cx.store().term(goal).ok_or(CoreError::BadId)?;
    let Term::Pi(telescope, result) = node else {
        return Ok((Vec::new(), Vec::new(), goal));
    };
    let binders = cx.store().telescope(telescope).ok_or(CoreError::BadId)?;
    let names = binders.iter().map(|binder| binder.name).collect();
    let types = binders.iter().map(|binder| binder.ty).collect();
    Ok((names, types, result))
}

/// An environment of one fresh variable for each of `count` binders.
fn fresh_env(count: usize) -> Env {
    let mut env = Env::empty();
    for at in 0..count {
        env = env.push(Value::var(Lvl(u32::try_from(at).unwrap_or(u32::MAX))));
    }
    env
}

/// How deep a stack of `Not` a goal form may be. Nothing real writes two.
const MAX_NOT: u32 = 64;

/// Which procedure decides this type, and `None` when no hole of it is decided
/// at all.
///
/// The head is read twice. First as the source wrote it, with nothing
/// unfolded: `Not` is a definition that gives a function type, so unfolding it
/// would lose the one name that says what it is. Then in head normal form:
/// `Le` and `Eq` are definitions whose body is the type former, and `Lt` is
/// one that gives `Le`, so nothing but the forced head names them.
///
/// A type the checker cannot force is no goal form. Forcing a type that is
/// not one may not end, and this solver may not turn a hole that nothing
/// solved into an error of the checker: the definition reports the error it
/// really has, as it did before.
pub(crate) fn goal_kind(cx: &Cx, ty: &Value, rec: u32) -> Option<GoalKind> {
    if rec >= MAX_NOT {
        return None;
    }
    let builtins = *cx.signature().builtins();
    let folded = force_at_with(cx, ty.clone(), 0, Unfolding::No).ok()?;
    if let Some((id, args)) = global_call(&folded) {
        if builtins.not == Some(id) {
            // `Not` of a goal form is a goal form of the same kind: the `no`
            // branch of a decision is decided by the same procedure.
            return goal_kind(cx, args.first()?, rec.saturating_add(1));
        }
        if builtins.lt == Some(id) {
            return Some(GoalKind::Arithmetic);
        }
    }
    match force_at_with(cx, ty.clone(), 0, Unfolding::Yes).ok()? {
        Value::TypeCon(id, _) => type_con_kind(&builtins, id),
        // `NoSize` is an `axiom`, so it has no body and stays stuck.
        Value::Rigid(Head::Global(id), _) if builtins.no_size == Some(id) => {
            Some(GoalKind::Arithmetic)
        }
        _ => None,
    }
}

/// The kind of a goal whose head is an inductive type.
fn type_con_kind(builtins: &Builtins, id: TypeConId) -> Option<GoalKind> {
    if builtins.le == Some(id) || builtins.lex == Some(id) {
        return Some(GoalKind::Arithmetic);
    }
    if builtins.eq == Some(id) {
        return Some(GoalKind::Equality);
    }
    None
}

/// A global applied to its arguments, whether it has a body to unfold or not.
/// A global that is applied to nothing gives an empty list.
fn global_call(value: &Value) -> Option<(GlobalId, Args)> {
    let (id, spine) = match value {
        Value::Rigid(Head::Global(id), spine) => (*id, spine),
        Value::Unfold(UnfoldHead::Global(id), spine, _) => (*id, spine),
        _ => return None,
    };
    let args = match spine.as_slice() {
        [] => Args::from(Vec::new()),
        [Elim::App(args)] => Args::clone(args),
        // A projection or a `match` on a type former is no goal form.
        _ => return None,
    };
    Some((id, args))
}

/// One open hole as a report writes it: where it is, what it asks, and the
/// hypotheses that were in scope, all as text.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ReportedHole {
    /// Where the hole is written.
    pub loc: Loc,
    /// Which procedure would decide it.
    pub kind: GoalKind,
    /// The goal, printed under the names of the context.
    pub goal: String,
    /// One `name: type` for each hypothesis, in the order they were bound.
    pub hypotheses: Vec<String>,
}

/// Every hole a run left open, in the order they were found.
pub fn reported(ctx: &mut Ctx) -> Vec<ReportedHole> {
    let holes: Vec<OpenHole> = ctx.open_holes().to_vec();
    holes.iter().map(|hole| report(ctx, hole)).collect()
}

/// One open hole with its goal and its hypotheses written out.
fn report(ctx: &mut Ctx, hole: &OpenHole) -> ReportedHole {
    let goal = ctx.print(hole.goal, &hole.names);
    let hypotheses = hole
        .hypotheses
        .iter()
        .map(|hypothesis| {
            let name = ctx.text_of(hypothesis.name);
            // The type of a binder stands under the binders before it and
            // under no more, so it is written with those names alone.
            let under = hole.names.get(..hypothesis.at).unwrap_or(&hole.names);
            let ty = ctx.print(hypothesis.ty, under);
            format!("{name}: {ty}")
        })
        .collect();
    ReportedHole {
        loc: ctx.loc(hole.origin),
        kind: hole.kind,
        goal,
        hypotheses,
    }
}

/// The error a run reports for a hole it may not leave open: LUS3001 or
/// LUS3002, with the goal, the hypotheses, and the note that says why.
pub fn diagnostic(hole: &ReportedHole) -> Diagnostic {
    let goal = hole.goal.clone();
    Diagnostic::new(
        hole.kind.code(),
        hole.loc,
        format!("this hole has to prove `{goal}`"),
    )
    .with_data("goal", Data::str(goal))
    .with_data(
        "hypotheses",
        Data::List(
            hole.hypotheses
                .iter()
                .map(|text| Data::str(text.clone()))
                .collect(),
        ),
    )
    .with_note(hole.loc, "this build cannot decide holes yet")
}
