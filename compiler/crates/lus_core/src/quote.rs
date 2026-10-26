//! Quoting: a value and the depth of the context give a term.
//!
//! It writes new nodes, so it takes `&mut Cx` where evaluation takes `&Cx`.
//! Nothing here holds a reference into the store while it writes: a reader
//! copies what it needs first.
//!
//! A value never carries a term that can be written back out as it stands: the
//! term it came from reads its free variables against another context. So a
//! closure, a local function and a stuck `match` are built again, binder by
//! binder, over fresh variables. That is what makes a quoted term valid where
//! the caller stands.
//!
//! `Folded` means that no glued call is unfolded, not that nothing runs:
//! quoting a `Lam` or a `Fix` evaluates its body under fresh variables in
//! either mode, because that is what quoting a closure is, and it can fail on
//! a body that cannot be evaluated. What `Folded` keeps is the call as it was
//! written; an unsolved meta stays `?n`, and a solved one is written as its
//! solution in both modes. `Unfolded` forces at every node, so it is a full
//! normal form and an open recursive function has none: it answers
//! `CoreError::TooDeep`. Error messages use `Folded` for that reason.

use std::collections::HashMap;

use crate::children::branch_fields;
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::force_at_with;
use crate::eval::open_telescope;
use crate::eval::{Cx, DefStamp, Unfolding, apply_spine, close_body, eval_at, force_at};
use crate::ids::{FixId, IdHash, Ix, LetId, Lvl, MatchId, Origin, TelescopeId, TermId};
use crate::library::Known;
use crate::term::{Binder, BranchData, FixData, Form, LetData, MatchData, Range, Term};
use crate::value::{Closure, Elim, Env, FormValue, Head, Identity, Spine};
use crate::value::{UnfoldHead, Value};

/// How much of a glued value a quoted term shows.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum QuoteMode {
    /// Keep every call as it was written.
    Folded,
    /// Unfold everything: the full normal form.
    Unfolded,
}

/// The term of a value, in a context of `depth` binders.
pub fn quote(cx: &mut Cx, depth: Lvl, value: &Value, mode: QuoteMode) -> Result<TermId, CoreError> {
    quote_kept(cx, depth, value, mode, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn quote_at(
    cx: &mut Cx,
    depth: Lvl,
    value: &Value,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    quote_kept(cx, depth, value, mode, rec)
}

/// The terms quoted lately, so that what is quoted again gives back the
/// term it gave, which no one changes once it is written. A value is quoted
/// again where it is passed around: a hypothesis for each candidate of a
/// search, a type each time a check asks whether it is known. A closure
/// with an empty environment is quoted part by part, and its parts are
/// terms shared by others: the type of a metavariable is a `Pi` over the
/// types of the locals in scope, written once for every metavariable made
/// there.
///
/// What a term quotes to rests on more than what is quoted: the solutions
/// of the metas, the local definitions in force, the module whose
/// constructors are seen, and the store, which a rewind takes nodes from
/// and an overwrite changes. All of it but the solutions given and the
/// definitions is `Under`, and a change to any of it forgets every term
/// kept. A solution given changes only a quote that found a meta unsolved,
/// and the definitions only one that looked at them, so only such a term
/// is kept with the solutions or the definitions it was quoted under. A
/// quote that read a local definition is not kept: what it rests on is in
/// `Lazy::get`'s hands.
#[derive(Default)]
pub(crate) struct Quoted {
    under: Option<Under>,
    /// By value, with a copy of the value, which keeps the parts its
    /// identity is the address of from being freed and their addresses
    /// from being reused.
    values: HashMap<ValueKey, (Kept, Value), IdHash>,
    /// By term, for the parts of a closure with an empty environment.
    closed: HashMap<ClosedKey, Kept, IdHash>,
}

/// What every term kept was quoted under.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Under {
    pub(crate) rewrites: u64,
    pub(crate) removals: u64,
    pub(crate) here: Option<u32>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct ValueKey {
    value: Identity,
    depth: Lvl,
    mode: QuoteMode,
}

/// A term under `count` fresh variables, the first at level `depth`, that
/// reads no other variable.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct ClosedKey {
    term: TermId,
    depth: Lvl,
    count: u32,
    mode: QuoteMode,
}

/// A term kept, and what giving it back needs.
#[derive(Clone, Copy)]
struct Kept {
    term: TermId,
    /// The count of changes to the solutions the quote was made under, when
    /// it found a meta with no solution: a solution given since may be
    /// written where it found none.
    changes: Option<u64>,
    /// The local definitions the quote was made under, when it looked at
    /// them.
    defs: Option<Option<DefStamp>>,
    /// How many calls the quote applied under a limit on the work, which a
    /// quote given back from here takes from the limit as well. `None` when
    /// there was no limit and nothing counted them.
    spent: Option<u64>,
    /// How deep the quote started. One that starts deeper may run out of
    /// depth where this one did not.
    rec: u32,
}

impl Quoted {
    /// Forgets every term kept when what they rest on changed.
    fn now(&mut self, under: Under) {
        if self.under != Some(under) {
            self.under = Some(under);
            if !self.values.is_empty() {
                self.values.clear();
            }
            if !self.closed.is_empty() {
                self.closed.clear();
            }
        }
    }
}

/// What a term kept is checked against when it is asked for again.
#[derive(Clone, Copy)]
struct Now {
    changes: u64,
    defs: Option<DefStamp>,
}

impl Now {
    fn of(cx: &Cx) -> Now {
        Now {
            changes: cx.metas().changes(),
            defs: cx.def_stamp(),
        }
    }
}

impl Kept {
    /// The term, when it may stand for a quote started at depth `rec` now.
    /// Under a limit on the work it spends what the quote spent.
    fn give(self, cx: &Cx, now: Now, rec: u32) -> Option<TermId> {
        if rec > self.rec
            || self.changes.is_some_and(|kept| kept != now.changes)
            || self.defs.is_some_and(|kept| kept != now.defs)
        {
            return None;
        }
        let left = cx.work_left();
        if left != u64::MAX {
            let spent = self.spent.filter(|spent| *spent <= left)?;
            cx.set_work(left - spent);
        }
        Some(self.term)
    }
}

/// The table of terms kept, brought up to what they rest on now. `None`
/// while a reading of the metas is open: it wants to see each one a quote
/// asks for.
fn kept_now(cx: &mut Cx) -> Option<(&mut Quoted, Now)> {
    if cx.metas().reading() {
        return None;
    }
    let under = cx.quote_under();
    let now = Now::of(cx);
    let quoted = cx.quoted_mut();
    quoted.now(under);
    Some((quoted, now))
}

/// Runs a quote started at depth `rec`, and says how to keep its term:
/// `None` when it read a local definition.
fn watched(
    cx: &mut Cx,
    rec: u32,
    quote: impl FnOnce(&mut Cx) -> Result<TermId, CoreError>,
) -> Result<(TermId, Option<Kept>), CoreError> {
    let reads = cx.def_reads();
    let asks = cx.def_asks();
    let misses = cx.metas().misses();
    let now = Now::of(cx);
    let left = cx.work_left();
    let term = quote(cx)?;
    if cx.def_reads() != reads {
        return Ok((term, None));
    }
    let kept = Kept {
        term,
        changes: (cx.metas().misses() != misses).then_some(now.changes),
        defs: (cx.def_asks() != asks).then_some(now.defs),
        spent: (left != u64::MAX).then(|| left - cx.work_left()),
        rec,
    };
    Ok((term, Some(kept)))
}

/// [`quote_in`] with no renaming, from the terms kept when the value was
/// quoted already.
fn quote_kept(
    cx: &mut Cx,
    depth: Lvl,
    value: &Value,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    let Some(identity) = value.identity() else {
        return quote_in(cx, Here, depth, value, mode, rec);
    };
    let key = ValueKey {
        value: identity,
        depth,
        mode,
    };
    let Some((quoted, now)) = kept_now(cx) else {
        return quote_in(cx, Here, depth, value, mode, rec);
    };
    if let Some(kept) = quoted.values.get(&key).map(|(kept, _)| *kept)
        && let Some(term) = kept.give(cx, now, rec)
    {
        return Ok(term);
    }
    let (term, kept) = watched(cx, rec, |cx| quote_in(cx, Here, depth, value, mode, rec))?;
    if let Some(kept) = kept {
        cx.quoted_mut().values.insert(key, (kept, value.clone()));
    }
    Ok(term)
}

/// A part of a closure with an empty environment, `term` under `count`
/// fresh variables from level `depth`, evaluated in `env` that holds them.
/// It names only variables its own binders open, which every `Vars`
/// writes as one of the context, so it is the same term for any of them.
#[allow(clippy::too_many_arguments)]
fn quote_closed(
    cx: &mut Cx,
    env: &Env,
    depth: Lvl,
    count: u32,
    term: TermId,
    mode: QuoteMode,
    (eval_rec, rec): (u32, u32),
) -> Result<TermId, CoreError> {
    let level = Lvl(depth.0.saturating_add(count));
    let written = |cx: &mut Cx| {
        let value = eval_at(cx, env, term, eval_rec)?;
        quote_in(cx, Here, level, &value, mode, rec)
    };
    let key = ClosedKey {
        term,
        depth,
        count,
        mode,
    };
    let Some((quoted, now)) = kept_now(cx) else {
        return written(cx);
    };
    if let Some(kept) = quoted.closed.get(&key).copied()
        && let Some(term) = kept.give(cx, now, rec)
    {
        return Ok(term);
    }
    let (written, kept) = watched(cx, rec, written)?;
    if let Some(kept) = kept {
        cx.quoted_mut().closed.insert(key, kept);
    }
    Ok(written)
}

/// The term of a value of a context of `depth` binders, written under `to`
/// other binders: `onto` gives the level among them of each variable of the
/// context, or `None` for one that has none there. Writing the term where
/// it stands and then moving it walks it twice, and writes again every
/// node a variable is under.
pub fn quote_onto(
    cx: &mut Cx,
    depth: Lvl,
    value: &Value,
    mode: QuoteMode,
    to: Lvl,
    onto: &dyn Fn(Lvl) -> Option<Lvl>,
) -> Result<TermId, CoreError> {
    let vars = Onto {
        from: depth,
        to,
        onto,
    };
    quote_in(cx, vars, depth, value, mode, 0)
}

/// How a variable of the value is written.
trait Vars: Copy {
    /// The index of the variable at `level` under `depth` binders, which
    /// are those of the context and those the term opened since.
    fn index(self, level: Lvl, depth: Lvl) -> Option<Ix>;
}

/// Every variable is one of the context the term stands in.
#[derive(Clone, Copy)]
struct Here;

impl Vars for Here {
    fn index(self, level: Lvl, depth: Lvl) -> Option<Ix> {
        level.to_index(depth)
    }
}

/// The variables of a context of `from` binders move onto `to` others; one
/// that a binder of the term opened stays.
#[derive(Clone, Copy)]
struct Onto<'a> {
    from: Lvl,
    to: Lvl,
    onto: &'a dyn Fn(Lvl) -> Option<Lvl>,
}

impl Vars for Onto<'_> {
    fn index(self, level: Lvl, depth: Lvl) -> Option<Ix> {
        if level.0 >= self.from.0 {
            return level.to_index(depth);
        }
        let inside = depth.0.checked_sub(self.from.0)?;
        let Ix(outer) = (self.onto)(level)?.to_index(self.to)?;
        outer.checked_add(inside).map(Ix)
    }
}

/// The term of a value under `depth` binders, its variables written as
/// `vars` says.
fn quote_in<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    value: &Value,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let forced;
    let value = if mode == QuoteMode::Unfolded {
        forced = crate::eval::force_keeping_lengths(cx, value.clone(), rec)?;
        &forced
    } else {
        value
    };
    match value {
        Value::Rigid(head, spine) => {
            let base = match head {
                Head::Var(level) => {
                    let ix = vars.index(*level, depth).ok_or(CoreError::BadId)?;
                    add(cx, Term::Var(ix))
                }
                Head::Global(id) => add(cx, Term::Global(*id)),
                Head::Fix(id, env) => quote_fix(cx, vars, depth, *id, &env.clone(), mode, next)?,
                // Its goal is closed, so the term it came from stands here as
                // it stood there and nothing is built again.
                Head::Decided(id) => add(cx, Term::Decided(*id)),
                Head::Bound(id, env) => {
                    quote_bound(cx, vars, depth, *id, &env.clone(), mode, next)?
                }
                Head::Form(form) => quote_form(cx, vars, depth, form, mode, next)?,
            };
            quote_spine(cx, vars, depth, base, spine, mode, next)
        }
        // A solved meta is written as its solution in either mode: `?n` is not
        // a term anything downstream can read, and the elaborator replaces
        // every solved meta before a body is set.
        Value::Flex(meta, spine) => match cx.metas().lookup(*meta).cloned() {
            Some(solution) => {
                let value = apply_spine(cx, solution, spine.clone(), rec)?;
                quote_in(cx, vars, depth, &value, mode, next)
            }
            None => {
                let base = add(cx, Term::Meta(*meta));
                quote_spine(cx, vars, depth, base, spine, mode, next)
            }
        },
        // A binding is quoted as what it stands for: no term names it.
        Value::Unfold(UnfoldHead::Local(_), _, _) => {
            let value = crate::eval::see_through_local(cx, value.clone(), rec)?;
            quote_in(cx, vars, depth, &value, mode, next)
        }
        // `Unfolded` reaches this only for a local function that is waiting
        // for its arguments, which `force` leaves as it is.
        Value::Unfold(head, spine, _) => {
            let base = match head {
                UnfoldHead::Global(id) => add(cx, Term::Global(*id)),
                UnfoldHead::Fix(id, env) => {
                    quote_fix(cx, vars, depth, *id, &env.clone(), mode, next)?
                }
                UnfoldHead::Local(_) => return Err(CoreError::Malformed),
            };
            quote_spine(cx, vars, depth, base, spine, mode, next)
        }
        Value::Sort(level, class) => Ok(add(cx, Term::Sort(*level, *class))),
        Value::Pi(closure, class) => {
            let (telescope, body) = quote_closure(cx, vars, depth, closure, mode, rec)?;
            Ok(add(cx, Term::Pi(telescope, body, *class)))
        }
        Value::Lam(closure) => {
            let (telescope, body) = quote_closure(cx, vars, depth, closure, mode, rec)?;
            Ok(add(cx, Term::Lam(telescope, body)))
        }
        // A tuple type is its telescope: its closure has no body of its own.
        Value::TupleTy(closure, class) => {
            let (telescope, _, _) = quote_telescope(cx, vars, depth, closure, mode, next)?;
            Ok(add(cx, Term::TupleTy(telescope, *class)))
        }
        Value::Tuple(ty, fields) => {
            // Every core term has a type that can be read off it,
            // so a tuple keeps the type it was written with.
            let ty = ty.get(cx, rec)?;
            let ty = quote_in(cx, vars, depth, &ty, mode, next)?;
            let range = quote_terms(cx, vars, depth, fields, mode, next)?;
            Ok(add(cx, Term::Tuple(ty, range)))
        }
        Value::TypeCon(id, args) => {
            let base = add(cx, Term::TypeCon(*id));
            quote_call(cx, vars, depth, base, args, mode, next)
        }
        Value::Ctor(id, args) => {
            let base = add(cx, Term::Ctor(*id));
            quote_call(cx, vars, depth, base, args, mode, next)
        }
        Value::Nat(number) => {
            let id = cx.store_mut().add_nat(number.clone());
            Ok(add(cx, Term::Nat(id)))
        }
        Value::Integer(ty, bits) => Ok(add(cx, Term::Integer(*ty, *bits))),
        Value::Str(id) => Ok(add(cx, Term::Str(*id))),
        Value::Array(parts) => {
            let elem = quote_in(cx, vars, depth, &parts.0, mode, next)?;
            let len = quote_in(cx, vars, depth, &parts.1, mode, next)?;
            Ok(add(cx, Term::Array(elem, len)))
        }
    }
}

/// A built-in form of memory written back, part by part.
fn quote_form<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    form: &FormValue,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    let form = match form {
        FormValue::Cell(ty) => Form::Cell(quote_in(cx, vars, depth, ty, mode, rec)?),
        FormValue::Frame(at) => Form::Frame(quote_in(cx, vars, depth, at, mode, rec)?),
        FormValue::End(frame, access) => Form::End(
            quote_in(cx, vars, depth, frame, mode, rec)?,
            quote_in(cx, vars, depth, access, mode, rec)?,
        ),
        FormValue::Field(at, field, name) => {
            Form::Field(quote_in(cx, vars, depth, at, mode, rec)?, *field, *name)
        }
        FormValue::Cut(access) => Form::Cut(quote_in(cx, vars, depth, access, mode, rec)?),
        FormValue::Mend(content, parts) => {
            let content = quote_in(cx, vars, depth, content, mode, rec)?;
            Form::Mend(content, quote_terms(cx, vars, depth, parts, mode, rec)?)
        }
        FormValue::Bytes(id) => Form::Bytes(*id),
        FormValue::Frozen(id) => Form::Frozen(*id),
        FormValue::ConstantRef(id) => Form::ConstantRef(*id),
        FormValue::ConstantFrozen(id) => Form::ConstantFrozen(*id),
        FormValue::ValueRef(ty, value) => Form::ValueRef(
            quote_in(cx, vars, depth, ty, mode, rec)?,
            constant_in(cx, vars, depth, ty, value, mode, rec)?,
        ),
        FormValue::ValueFrozen(ty, value) => Form::ValueFrozen(
            quote_in(cx, vars, depth, ty, mode, rec)?,
            constant_in(cx, vars, depth, ty, value, mode, rec)?,
        ),
        FormValue::Sized(list, proof) => Form::Sized(
            quote_in(cx, vars, depth, list, mode, rec)?,
            quote_in(cx, vars, depth, proof, mode, rec)?,
        ),
    };
    let id = cx.store_mut().add_form(form);
    Ok(add(cx, Term::Form(id)))
}

/// The value of a constant whose address is taken, written back as the
/// source writes it: the value form of an array is a list literal, `[a, b]`
/// or `[e; n]` (`lang.md` 2.10 and 2.15), where the list its constructors
/// build is typed as a `List` and is no value form of the array. The rule
/// reaches into the fields of a constructor and of a tuple written out, at
/// the type of each field.
pub fn quote_constant(
    cx: &mut Cx,
    depth: Lvl,
    ty: &Value,
    value: &Value,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    constant_in(cx, Here, depth, ty, value, mode, rec)
}

/// The same, its variables written as `vars` says.
fn constant_in<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    ty: &Value,
    value: &Value,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let parts = match force_at(cx, ty.clone(), next)? {
        Value::Array(parts) => parts,
        other => return quote_fields(cx, vars, depth, &other, value, mode, next),
    };
    let elem = parts.0.clone();
    let builtins = *cx.signature().builtins();
    // A repeat is read as it is written, before it unfolds.
    let seen = force_at_with(cx, value.clone(), next, Unfolding::No)?;
    if let Some((id, [_, count, item])) = seen.call()
        && builtins.global(Known::PreludeReplicate) == Some(id)
    {
        let elem_term = quote_in(cx, vars, depth, &elem, mode, next)?;
        let item = constant_in(cx, vars, depth, &elem, item, mode, next)?;
        let count = quote_in(cx, vars, depth, count, mode, next)?;
        return Ok(add(cx, Term::Repeat(elem_term, item, count)));
    }
    let mut items = Vec::new();
    let mut rest = force_at(cx, value.clone(), next)?;
    loop {
        match &rest {
            Value::Ctor(id, args)
                if builtins.ctor(Known::PreludeListCtorNil) == Some(*id) && args.len() == 1 =>
            {
                break;
            }
            Value::Ctor(id, args) if builtins.ctor(Known::PreludeListCtorCons) == Some(*id) => {
                let [_, head, tail] = args.as_ref() else {
                    return quote_in(cx, vars, depth, value, mode, rec);
                };
                items.push(head.clone());
                rest = force_at(cx, tail.clone(), next)?;
            }
            _ => return quote_in(cx, vars, depth, value, mode, rec),
        }
    }
    let mut terms = Vec::with_capacity(items.len());
    for item in &items {
        terms.push(constant_in(cx, vars, depth, &elem, item, mode, next)?);
    }
    let elem_term = quote_in(cx, vars, depth, &elem, mode, next)?;
    let range = cx.store_mut().add_terms(&terms);
    Ok(add(cx, Term::List(elem_term, range)))
}

/// [`quote_constant`] of a constructor or a tuple written out, each field at
/// its type. Any other value is quoted as it is: the name of a constant
/// stays its name, which is no value written out.
fn quote_fields<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    ty: &Value,
    value: &Value,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    let next = rec.saturating_add(1);
    match (ty, force_at_with(cx, value.clone(), next, Unfolding::No)?) {
        (Value::TypeCon(id, given), Value::Ctor(ctor, args)) => {
            let decl = cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
            let params = cx.store().telescope_len(decl.params) as usize;
            let fields = cx
                .signature()
                .ctor(ctor)
                .and_then(|decl| cx.store().telescope(decl.fields))
                .ok_or(CoreError::BadId)?
                .to_vec();
            let (Some(at_params), Some(written)) = (given.get(..params), args.get(params..)) else {
                return quote_in(cx, vars, depth, value, mode, rec);
            };
            if written.len() != fields.len() || args.len() < params {
                return quote_in(cx, vars, depth, value, mode, rec);
            }
            let mut terms = quote_list(
                cx,
                vars,
                depth,
                args.get(..params).unwrap_or_default(),
                mode,
                next,
            )?;
            let mut env = Env::empty().extend(at_params.iter().cloned());
            for (binder, field) in fields.iter().zip(written) {
                let field_ty = eval_at(cx, &env, binder.ty, next)?;
                terms.push(constant_in(cx, vars, depth, &field_ty, field, mode, next)?);
                env = env.push(field.clone());
            }
            let base = add(cx, Term::Ctor(ctor));
            if terms.is_empty() {
                return Ok(base);
            }
            let range = cx.store_mut().add_terms(&terms);
            Ok(add(cx, Term::App(base, range)))
        }
        (Value::TupleTy(closure, _), Value::Tuple(written_ty, fields)) => {
            let opened = open_telescope(cx, closure, &fields, next)?;
            let tuple_ty = written_ty.get(cx, next)?;
            let tuple_ty = quote_in(cx, vars, depth, &tuple_ty, mode, next)?;
            let mut terms = Vec::with_capacity(fields.len());
            for (binder, field) in opened.iter().zip(fields.iter()) {
                terms.push(constant_in(cx, vars, depth, &binder.ty, field, mode, next)?);
            }
            let range = cx.store_mut().add_terms(&terms);
            Ok(add(cx, Term::Tuple(tuple_ty, range)))
        }
        _ => quote_in(cx, vars, depth, value, mode, rec),
    }
}

fn add(cx: &mut Cx, term: Term) -> TermId {
    cx.store_mut().add(term, Origin::CHECKER)
}

/// Every value of a list, in order.
fn quote_list<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    values: &[Value],
    mode: QuoteMode,
    rec: u32,
) -> Result<Vec<TermId>, CoreError> {
    let mut terms = Vec::with_capacity(values.len());
    for value in values {
        terms.push(quote_in(cx, vars, depth, value, mode, rec)?);
    }
    Ok(terms)
}

/// Every value of a list, in order, added to the store as one list. A short
/// list is quoted on the stack, with no vector of its own.
fn quote_terms<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    values: &[Value],
    mode: QuoteMode,
    rec: u32,
) -> Result<Range<TermId>, CoreError> {
    let mut few = [TermId::new(0); 8];
    let Some(terms) = few.get_mut(..values.len()) else {
        let terms = quote_list(cx, vars, depth, values, mode, rec)?;
        return Ok(cx.store_mut().add_terms(&terms));
    };
    for (term, value) in terms.iter_mut().zip(values) {
        *term = quote_in(cx, vars, depth, value, mode, rec)?;
    }
    Ok(cx.store_mut().add_terms(terms))
}

/// A head applied to what it holds, or the head alone when it holds nothing.
fn quote_call<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    base: TermId,
    args: &[Value],
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if args.is_empty() {
        return Ok(base);
    }
    let range = quote_terms(cx, vars, depth, args, mode, rec)?;
    Ok(add(cx, Term::App(base, range)))
}

/// Every elimination that waits on a stuck value, the first one first.
fn quote_spine<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    base: TermId,
    spine: &Spine,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    let mut current = base;
    for elim in spine {
        current = match elim {
            Elim::App(args) => {
                let range = quote_terms(cx, vars, depth, args, mode, rec)?;
                add(cx, Term::App(current, range))
            }
            Elim::Proj(field, name) => add(cx, Term::Proj(current, *field, *name)),
            Elim::Match(id, env) => quote_match(cx, vars, depth, current, *id, env, mode, rec)?,
        };
    }
    Ok(current)
}

/// The telescope and the body of a `Pi` or a `Lam` met at depth `rec`.
fn quote_closure<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    closure: &Closure,
    mode: QuoteMode,
    rec: u32,
) -> Result<(TelescopeId, TermId), CoreError> {
    let next = rec.saturating_add(1);
    let (telescope, fresh, level) = quote_telescope(cx, vars, depth, closure, mode, next)?;
    if closure.env.is_empty() {
        let env = Env::empty().extend(fresh);
        let count = level.0.saturating_sub(depth.0);
        let body = quote_closed(cx, &env, depth, count, closure.body, mode, (rec, next))?;
        return Ok((telescope, body));
    }
    let body = close_body(cx, closure, &fresh, rec)?;
    let body = quote_in(cx, vars, level, &body, mode, next)?;
    Ok((telescope, body))
}

/// The binders of a closure's telescope over fresh variables, each type under
/// the ones before it. It gives the new telescope, the fresh variable of each
/// binder, and the depth under all of them.
fn quote_telescope<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    closure: &Closure,
    mode: QuoteMode,
    rec: u32,
) -> Result<(TelescopeId, Vec<Value>, Lvl), CoreError> {
    let count = cx.store().telescope_len(closure.telescope);
    let fresh: Vec<Value> = (0..count)
        .map(|step| Value::var(Lvl(depth.0.saturating_add(step))))
        .collect();
    if closure.env.is_empty() {
        let id = closed_telescope(cx, depth, closure.telescope, &fresh, mode, rec)?;
        return Ok((id, fresh, Lvl(depth.0.saturating_add(count))));
    }
    let open = open_telescope(cx, closure, &fresh, rec)?;
    let mut out = Vec::with_capacity(open.len());
    let mut level = depth;
    for binder in open {
        let ty = quote_in(cx, vars, level, &binder.ty, mode, rec)?;
        let default = match &binder.default {
            Some(default) => Some(quote_in(cx, vars, level, default, mode, rec)?),
            None => None,
        };
        out.push(Binder {
            name: binder.name,
            ty,
            written: binder.written,
            implicit: binder.implicit,
            role: binder.role,
            key: binder.key,
            default,
        });
        level = Lvl(level.0.saturating_add(1));
    }
    let id = cx.store_mut().add_telescope(&out);
    Ok((id, fresh, level))
}

/// [`quote_telescope`] of a closure with an empty environment, binder by
/// binder, each from the terms kept.
fn closed_telescope(
    cx: &mut Cx,
    depth: Lvl,
    telescope: TelescopeId,
    fresh: &[Value],
    mode: QuoteMode,
    rec: u32,
) -> Result<TelescopeId, CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut out = Vec::with_capacity(binders.len());
    let mut env = Env::empty();
    for (count, (binder, value)) in (0u32..).zip(binders.iter().zip(fresh)) {
        let ty = quote_closed(cx, &env, depth, count, binder.ty, mode, (rec, rec))?;
        let default = match binder.default {
            Some(default) => Some(quote_closed(
                cx,
                &env,
                depth,
                count,
                default,
                mode,
                (rec, rec),
            )?),
            None => None,
        };
        out.push(Binder {
            ty,
            default,
            ..*binder
        });
        env = env.push(value.clone());
    }
    Ok(cx.store_mut().add_telescope(&out))
}

/// A local function, built again over a fresh variable for each of its binders
/// and one for itself. Its telescope and its result are not under the
/// function; its body is, after the binders, and there the function is index
/// zero.
/// What a binding with no definition names, written back out: the binding
/// with its name as its body, `{ name = call; name }`. It is a binding of
/// its own, so a term read back names a value of its own too, and never the
/// one it was written from.
fn quote_bound<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    id: LetId,
    made_in: &Env,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let data = cx.store().let_data(id).ok_or(CoreError::BadId)?;
    let ty = eval_at(cx, made_in, data.ty, next)?;
    let ty = quote_in(cx, vars, depth, &ty, mode, next)?;
    let value = eval_at(cx, made_in, data.value, next)?;
    let value = quote_in(cx, vars, depth, &value, mode, next)?;
    let body = add(cx, Term::Var(Ix(0)));
    let made = cx.store_mut().add_let(LetData {
        ty,
        value,
        body,
        ..data
    });
    Ok(add(cx, Term::Let(made)))
}

fn quote_fix<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    id: FixId,
    made_in: &Env,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
    let closure = Closure {
        env: made_in.clone(),
        telescope: data.telescope,
        body: data.body,
    };
    let (telescope, fresh, level) = quote_telescope(cx, vars, depth, &closure, mode, next)?;
    let result = close_body(
        cx,
        &Closure {
            body: data.result,
            ..closure.clone()
        },
        &fresh,
        rec,
    )?;
    let result = quote_in(cx, vars, level, &result, mode, next)?;
    // The body sees the function itself, innermost.
    let mut under = fresh;
    under.push(Value::var(level));
    let body = close_body(cx, &closure, &under, rec)?;
    let body = quote_in(cx, vars, Lvl(level.0.saturating_add(1)), &body, mode, next)?;
    let made = cx.store_mut().add_fix(FixData {
        name: data.name,
        kind: data.kind,
        telescope,
        result,
        body,
        unfold: data.unfold,
    });
    Ok(add(cx, Term::Fix(made)))
}

/// A `match` that is stuck on `scrutinee`, built again: the motive under one
/// binder, each branch under the fields it binds, the catch-all under none.
#[allow(clippy::too_many_arguments)]
fn quote_match<V: Vars>(
    cx: &mut Cx,
    vars: V,
    depth: Lvl,
    scrutinee: TermId,
    id: MatchId,
    made_in: &Env,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
    let under_one = made_in.push(Value::var(depth));
    let motive = eval_at(cx, &under_one, data.motive, rec)?;
    let motive = quote_in(
        cx,
        vars,
        Lvl(depth.0.saturating_add(1)),
        &motive,
        mode,
        next,
    )?;
    let branches: Vec<BranchData> = cx.store().branches(data.branches).to_vec();
    let mut out = Vec::with_capacity(branches.len());
    for branch in branches {
        let fields = branch_fields(cx.store(), cx.signature(), &branch)?;
        let mut own = Vec::new();
        let mut level = depth;
        for _ in 0..fields {
            own.push(Value::var(level));
            level = Lvl(level.0.saturating_add(1));
        }
        let env = made_in.extend(own);
        // The hypotheses stand under the fields, and the body under both.
        let hypotheses = Closure {
            env: env.clone(),
            telescope: branch.hypotheses,
            body: branch.body,
        };
        let (hypotheses, fresh, level) = quote_telescope(cx, vars, level, &hypotheses, mode, next)?;
        let env = env.extend(fresh);
        let body = eval_at(cx, &env, branch.body, rec)?;
        let body = quote_in(cx, vars, level, &body, mode, next)?;
        out.push(BranchData {
            ctor: branch.ctor,
            // The names point into this same store, so they are kept as they
            // are: the core never reads one.
            names: branch.names,
            hypotheses,
            body,
        });
    }
    let range = cx.store_mut().add_branches(&out);
    let default = match data.default {
        Some(body) => {
            let value = eval_at(cx, made_in, body, rec)?;
            Some(quote_in(cx, vars, depth, &value, mode, next)?)
        }
        None => None,
    };
    let made = cx.store_mut().add_match(MatchData {
        scrutinee,
        type_con: data.type_con,
        motive_name: data.motive_name,
        motive,
        branches: range,
        default,
    });
    Ok(add(cx, Term::Match(made)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::Lvl;
    use crate::integer::IntegerType;
    use crate::meta::MetaMode;
    use std::rc::Rc;

    /// An unknown applied to one argument, which is a value with a shared
    /// part, and the context it was made in.
    fn applied_unknown() -> (Cx, Value) {
        let mut cx = Cx::default();
        let ty = Value::Integer(IntegerType::U64, 0);
        let meta = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
        let args: Rc<[Value]> = Rc::from([Value::Integer(IntegerType::U64, 1)]);
        (cx, Value::Flex(meta, Spine::one(Elim::App(args))))
    }

    #[test]
    fn a_value_quoted_again_gives_back_its_term() {
        let (mut cx, value) = applied_unknown();
        let first = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        let again = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        assert!(first.is_ok());
        assert_eq!(first, again);
    }

    #[test]
    fn a_solution_given_since_writes_the_value_again() {
        let (mut cx, value) = applied_unknown();
        let first = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        let ty = Value::Integer(IntegerType::U64, 0);
        let other = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
        let solved = cx
            .metas_mut()
            .solve(other, Value::Integer(IntegerType::U64, 2));
        assert!(solved.is_ok());
        let again = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        assert!(again.is_ok());
        assert_ne!(first, again);
    }

    #[test]
    fn a_quote_that_found_every_meta_solved_outlives_a_solution_given_since() {
        let (mut cx, _) = applied_unknown();
        let ty = Value::Integer(IntegerType::U64, 0);
        let solved = cx
            .metas_mut()
            .fresh(ty.clone(), MetaMode::Erased, Origin::CHECKER);
        let given = cx
            .metas_mut()
            .solve(solved, Value::Integer(IntegerType::U64, 2));
        assert!(given.is_ok());
        let args: Rc<[Value]> = Rc::from([Value::Flex(solved, Spine::new())]);
        let value = Value::Ctor(crate::ids::CtorId::new(0), args);
        let first = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        let other = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
        let given = cx
            .metas_mut()
            .solve(other, Value::Integer(IntegerType::U64, 3));
        assert!(given.is_ok());
        let again = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        assert!(first.is_ok());
        assert_eq!(first, again);
    }

    #[test]
    fn a_type_shared_by_two_closed_closures_is_written_once() {
        let mut cx = Cx::default();
        let ty = add(&mut cx, Term::Integer(IntegerType::U64, 5));
        let body = add(&mut cx, Term::Var(Ix(0)));
        let binder = Binder::new(crate::ids::Name(0), ty, crate::term::Written::None, false);
        let mut binder_types = Vec::new();
        for _ in 0..2 {
            let telescope = cx.store_mut().add_telescope(&[binder]);
            let closure = Closure {
                env: Env::empty(),
                telescope,
                body,
            };
            let value = Value::Pi(closure, crate::term::PiClass::Computed);
            let term = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
            let quoted = match term.ok().and_then(|term| cx.store().term(term)) {
                Some(Term::Pi(quoted, _, _)) => {
                    cx.store().telescope(quoted).map(<[Binder]>::to_vec)
                }
                _ => None,
            };
            binder_types.push(quoted.and_then(|binders| binders.first().map(|binder| binder.ty)));
        }
        assert!(binder_types[0].is_some());
        assert_eq!(binder_types[0], binder_types[1]);
    }

    #[test]
    fn a_term_taken_back_by_a_rewind_is_written_again() {
        let (mut cx, value) = applied_unknown();
        let mark = cx.store().mark();
        let first = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        assert!(first.is_ok());
        cx.store_mut().rewind(mark);
        let again = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        let again = again.ok().and_then(|term| cx.store().term(term));
        assert!(matches!(again, Some(Term::App(..))));
    }

    #[test]
    fn a_variable_that_is_not_in_the_context_is_an_error() {
        let mut cx = Cx::default();
        let value = Value::var(Lvl(3));
        assert_eq!(
            quote(&mut cx, Lvl(0), &value, QuoteMode::Folded).err(),
            Some(CoreError::BadId)
        );
    }

    #[test]
    fn a_variable_of_the_context_is_written_at_its_new_binder() {
        let mut cx = Cx::default();
        let value = Value::var(Lvl(2));
        let onto = |level: Lvl| (level == Lvl(2)).then_some(Lvl(0));
        let term = quote_onto(&mut cx, Lvl(3), &value, QuoteMode::Folded, Lvl(2), &onto);
        let term = term.ok().and_then(|term| cx.store().term(term));
        assert_eq!(term, Some(Term::Var(Ix(1))));
    }

    #[test]
    fn a_variable_with_no_new_binder_is_an_error() {
        let mut cx = Cx::default();
        let value = Value::var(Lvl(1));
        let onto = |level: Lvl| (level == Lvl(2)).then_some(Lvl(0));
        assert_eq!(
            quote_onto(&mut cx, Lvl(3), &value, QuoteMode::Folded, Lvl(2), &onto).err(),
            Some(CoreError::BadId)
        );
    }

    #[test]
    fn quoting_stops_at_the_depth_limit() {
        let mut cx = Cx::default();
        let value = Value::Integer(IntegerType::U64, 1);
        assert_eq!(
            quote_at(&mut cx, Lvl(0), &value, QuoteMode::Folded, MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
    }
}
