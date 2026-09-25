//! What a hole may read (`lang.md` 3.1).
//!
//! The hypotheses of a hole are every erased local in scope whose type is a
//! goal form, the erased fields of every record in scope reached by path
//! (`lang.md` 2.10), and the equations that operators leave behind
//! (`lang.md` 2.12), which are locals like any other. A variable bound with
//! `_` binds no local, so it is not there.
//!
//! **When they are read.** A hole is decided at the end of the definition,
//! after unification has fixed its type (`lang.md` 3.1, "When"), and by then
//! the scope the `_` stood in is gone. So the scope is read here, where the
//! `_` is written, and what comes out is kept with the hole.
//!
//! **What scope they stand in.** A metavariable is a function of the binders
//! the hole stood under, so its type is one `Pi` over them and the goal is
//! read under those binders. A hypothesis has to stand there too, so each one
//! is written out under the locals, moved onto the binders of the
//! metavariable, and written again under them.
//!
//! No mark is read. A goal form is a proposition and a proof of one stands in
//! an erased position wherever it is written (`lang.md` section 3), so a
//! local of such a type is erased whatever mark the source put on it, and the
//! marks of a context are mostly inferred and not written.

use lus_core::eval::Cx;
use lus_core::ids::{Lvl, TermId};
use lus_core::quote::{QuoteMode, quote};
use lus_core::term::Term;
use lus_core::value::{Env, Value};

use crate::ctx::{Ctx, HoleSite, Local, LocalKind, SelfFunction};
use crate::holes::decides_a_hole;
use crate::path::{Field, fields_of};

/// One fact a hole may use: how a reader names it, the proof term, and the
/// type it proves. Both terms stand under the binders of the hole's
/// metavariable.
#[derive(Clone, Debug)]
pub struct Hypothesis {
    /// The name of the local, or the path to the field: `vector.len_ok`.
    pub text: String,
    /// The proof, as a term of the goal's binders.
    pub term: TermId,
    /// What it proves, under the same binders.
    pub ty: TermId,
}

/// How deep a record is looked into. A field of a field of a field is a path
/// a program writes; deeper than that nothing real goes, and a type that
/// holds itself would have no end.
const MAX_FIELDS: u32 = 3;

/// How many hypotheses one hole reads. A scope larger than this says nothing
/// more about a goal of a few atoms, and the search is over pairs of them.
const MAX_HYPOTHESES: usize = 128;

/// What a hole may read, and what a limit kept it from reading.
///
/// A limit is a bound on work and never a wrong answer: fewer facts can only
/// fail to prove a goal, never prove one that does not hold. But `lang.md`
/// 3.1 promises a certificate or a counterexample, and a counterexample found
/// under a limit may satisfy fewer hypotheses than the scope really has, so
/// the error says which limit was reached.
#[derive(Clone, Debug, Default)]
pub struct InScope {
    /// The facts, in scope order.
    pub hypotheses: Vec<Hypothesis>,
    /// One sentence for each limit that was reached.
    pub notes: Vec<String>,
}

impl InScope {
    /// Writes down a limit, once. The same limit is reached by many locals of
    /// one scope and says the same thing each time.
    fn note(&mut self, said: String) {
        if !self.notes.contains(&said) {
            self.notes.push(said);
        }
    }
}

/// Everything in scope at a hole that a decision may read, in scope order.
///
/// Nothing here reports: a local whose type cannot be read is passed over, as
/// a local that says nothing about the goal is. A hole that then has too few
/// facts is a counterexample and an error of its own (`lang.md` 3.1).
pub fn in_scope(ctx: &mut Ctx, site: &HoleSite) -> InScope {
    let mut found = InScope::default();
    for at in 0..site.locals.len() {
        let Some(local) = site.locals.get(at).cloned() else {
            continue;
        };
        // A variable bound with `_` is not in scope (`lang.md` 3.1). It binds
        // a local all the same, because the branch it stands in still takes
        // the field, and that local carries the name a `_` prints as. The
        // binding a hoisted operator makes carries it too, and its own fields
        // are in scope under their names (`lang.md` 2.12), so nothing is lost
        // by passing it over.
        if local.name == ctx.no_name() {
            continue;
        }
        let Some((term, value)) = root_of(ctx, site, &local) else {
            continue;
        };
        let text = ctx.text_of(local.name);
        gather(ctx, site, &mut found, (term, &value, &local.ty), text, 0);
    }
    found
}

/// The term and the value of a local as a path stands on it. A local that
/// binds nothing of the term, such as the self name of a tuple type, has
/// none.
fn root_of(ctx: &mut Ctx, site: &HoleSite, local: &Local) -> Option<(TermId, Value)> {
    match &local.kind {
        LocalKind::Bound
        | LocalKind::SelfLoop(_)
        | LocalKind::SelfFunction(SelfFunction::Local) => {
            let ix = local.level.to_index(site.depth)?;
            let term = ctx.add(Term::Var(ix), site.origin);
            Some((term, Value::var(local.level)))
        }
        // A transparent binding is its value already, so its uses were
        // replaced by it and it is no variable of the term.
        LocalKind::Defined(value) => {
            let value = value.clone();
            let term = quote(ctx.cx_mut(), site.depth, &value, QuoteMode::Folded).ok()?;
            Some((term, value))
        }
        LocalKind::SelfFunction(SelfFunction::Definition(_) | SelfFunction::Type(_))
        | LocalKind::TupleSelf(_)
        | LocalKind::FromModule(_) => None,
    }
}

/// One value of the scope: the fact itself when its type is a goal form, and
/// the fields of a record otherwise (`lang.md` 2.10).
fn gather(
    ctx: &mut Ctx,
    site: &HoleSite,
    out: &mut InScope,
    at: (TermId, &Value, &Value),
    text: String,
    depth: u32,
) {
    if out.hypotheses.len() >= MAX_HYPOTHESES {
        out.note(format!(
            "the hypotheses after the {MAX_HYPOTHESES}th were not read"
        ));
        return;
    }
    let (term, value, ty) = at;
    if decides_a_hole(ctx.cx(), ty, 0).is_some() {
        // A proof holds no field a hole would read, so this is the leaf.
        if let Some(hypothesis) = moved(ctx, site, text, value, ty) {
            out.hypotheses.push(hypothesis);
        }
        return;
    }
    let Ok(forced) = ctx.force(ty) else {
        return;
    };
    let Ok(Some(fields)) = fields_of(ctx, &forced, value) else {
        return;
    };
    if depth >= MAX_FIELDS {
        if !fields.is_empty() {
            out.note(format!(
                "the fields of `{text}` were not read: a path is read \
                 {MAX_FIELDS} fields deep"
            ));
        }
        return;
    }
    for field in fields {
        let Some((term, field_ty)) = field_place(ctx, site, term, value, &field) else {
            continue;
        };
        let Ok(field_value) = ctx.eval(term) else {
            continue;
        };
        let name = ctx.text_of(field.name);
        gather(
            ctx,
            site,
            out,
            (term, &field_value, &field_ty),
            format!("{text}.{name}"),
            depth.saturating_add(1),
        );
    }
}

/// Where one field stands and what its type is: the local a rebind put it in,
/// or the projection itself (`lang.md` 2.10).
fn field_place(
    ctx: &mut Ctx,
    site: &HoleSite,
    base: TermId,
    base_value: &Value,
    field: &Field,
) -> Option<(TermId, Value)> {
    match crate::opened::read_field(ctx, site.origin, base, base_value, (field, None)) {
        Ok(Some(found)) => Some(found),
        Ok(None) => {
            // The base of a hypothesis is a local or a path on one, so the
            // projection needs no binding in front of it.
            let term = ctx.add(Term::Proj(base, field.number, field.name), site.origin);
            Some((term, field.ty.clone()))
        }
        Err(_) => None,
    }
}

/// One hypothesis written under the binders of the metavariable.
///
/// A value that mentions a local the metavariable is not a function of cannot
/// be written there, and such a hypothesis is left out rather than reported:
/// a hole with fewer facts fails with a counterexample, which says more than
/// an error of the checker would.
fn moved(
    ctx: &mut Ctx,
    site: &HoleSite,
    text: String,
    value: &Value,
    ty: &Value,
) -> Option<Hypothesis> {
    let term = under_the_binders(ctx, site, value)?;
    let ty = under_the_binders(ctx, site, ty)?;
    Some(Hypothesis { text, term, ty })
}

/// A value of the scope of the hole, as a term of the binders of its
/// metavariable.
fn under_the_binders(ctx: &mut Ctx, site: &HoleSite, value: &Value) -> Option<TermId> {
    let here = site.depth;
    let written = quote(ctx.cx_mut(), here, value, QuoteMode::Folded).ok()?;
    let moved = lus_core::eval::eval(ctx.cx(), &site.env, written).ok()?;
    quote(ctx.cx_mut(), site.arity, &moved, QuoteMode::Folded).ok()
}

/// The value of a term of the binders of a metavariable, in a scope that
/// stands under those binders and sometimes under more. A value names its
/// binders by level, so one read here stands at any greater depth.
pub(crate) fn value_of(cx: &Cx, arity: Lvl, term: TermId) -> Option<Value> {
    lus_core::eval::eval(cx, &fresh_env(arity), term).ok()
}

/// An environment of one fresh variable for each of `count` binders.
pub(crate) fn fresh_env(count: Lvl) -> Env {
    let mut env = Env::empty();
    for at in 0..count.0 {
        env = env.push(Value::var(Lvl(at)));
    }
    env
}

/// What a `match` branch says each binder of the metavariable is
/// (`lang.md` 2.6), read under those binders.
///
/// A branch refines its scrutinee by defining the variable it stands on, at
/// the level that variable has in the scope of the source. The goal is read
/// under the binders of the metavariable, which number them again, so the
/// refinements are moved with them. One that cannot be moved is dropped: the
/// goal is then decided without it and fails with a counterexample.
pub fn refinements(ctx: &mut Ctx, site: &HoleSite) -> Vec<(Lvl, Value)> {
    let mut found = Vec::new();
    for (at, level) in site.binders.iter().enumerate() {
        let Some(value) = ctx.cx().def(*level).cloned() else {
            continue;
        };
        let Some(term) = under_the_binders(ctx, site, &value) else {
            continue;
        };
        let Some(moved) = value_of(ctx.cx(), site.arity, term) else {
            continue;
        };
        found.push((Lvl(u32::try_from(at).unwrap_or(u32::MAX)), moved));
    }
    found
}
