//! Quoting: a value and the depth of the context give a term.
//!
//! It writes new nodes, so it takes `&mutable Cx` where evaluation takes `&Cx`.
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

use std::cell::RefCell;

use crate::count;
use crate::eval::force_at_with;
use crate::eval::open_telescope;
use crate::eval::{Cx, DefStamp, Unfolding, close_body, eval_at, force_at};
use crate::nat::BigUint;
use crate::print::InBranch;
use crate::value::{Closure, Elim, Env, FormValue, Head, Identity, Spine};
use crate::value::{UnfoldHead, Value};
use lus_term::children::{branch_fields, children};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{DecidedId, FixId, FormId, IdMap, Ix, LetId, Lvl, MatchId, MetaId, NatId};
use lus_term::ids::{GlobalId, Origin, TelescopeId, TermId};
use lus_term::library::Known;
use lus_term::term::{Binder, BranchData, FixData, Form, InPlace, LetData, MatchData, Range, Term};

/// How much of a glued value a quoted term shows.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum QuoteMode {
    /// Keep every call as it was written.
    Folded,
    /// Unfold everything: the full normal form.
    Unfolded,
}

/// The term of a value, in a context of `depth` binders.
///
/// # Cost
///
/// Writes the whole of `value` as a term: one [`quote_in`] pass over the value
/// as a tree, adding one node to the store per node of the value. Under each
/// `Lam`, `Pi` or `Fix` it opens the closure over fresh variables, which
/// evaluates its body once ([`close_body`]), so the cost is the size of the
/// normal form the value has under its binders, not of the term it came from.
/// In `Unfolded` mode every node is forced first ([`force_at`]) and the whole
/// is a full normal form. A value quoted before at the same depth and mode is
/// given back from the table of [`Quoted`] without a walk, as long as the metas
/// and the definitions it rested on have not changed. A solved meta is applied
/// to its spine and quoted again as its solution. Inside a run of
/// [`Cx::printing`] the table is not used, and a glued call whose rule waits
/// is written as what the rule gives ([`crate::eval::waiting_rule_value`]),
/// which forces the arguments the rule reads.
///
/// # Called by
///
/// [`crate::conv::converts_unsolved`], [`crate::strict::write_back`],
/// `lus_elab::ctx::Ctx::quote`, `lus_elab::holes::fixed`,
/// `crate::valid_proof::Build::quote`.
pub fn quote<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    value: &Value<'r>,
    mode: QuoteMode,
) -> Result<TermId, CoreError> {
    quote_kept(cx, depth, value, mode, 0)
}

/// The same, counting from a depth a caller already reached.
///
/// # Cost
///
/// One [`quote_in`] pass, as [`quote`] says: the whole value is written,
/// through the same memo table.
///
/// # Called by
///
/// `lus_elab::unify::rename::Rename::form`, `crate::zonk::solution_of`,
/// `crate::check::typing::lam_result`, `crate::check::tokens::cell_of`,
/// `crate::check::nosize::Matcher::solved`.
pub fn quote_at<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    value: &Value<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    quote_kept(cx, depth, value, mode, rec)
}

/// What a printer writes for each call of `term`, which stands under
/// `depth` variables, whose rule waited when the call was made: the call, by
/// its id, and the term of what the rule gives, as a rule that fired then
/// gave it ([`Cx::printing`]). The term itself is not copied, so every node
/// keeps its id and what a pass found of it; the printer writes the one in
/// the place of the other ([`crate::print::WrittenAs`]). A call is read
/// under fresh variables, so a rule that would read what a local definition
/// of the context said does not see it.
///
/// # Cost
///
/// Walks the whole of `term` as a tree, through [`children`]. At each call
/// of a global a rule is about, one [`eval_at`] of the call under fresh
/// variables; where its rule waits, one try of it
/// ([`crate::eval::waiting_rule_value`]), and where that fires, one
/// [`quote_at`] of what it gives.
///
/// # Called by
///
/// `lus_elab::dump::written`, `lus_elab::error::Ctx::print_computed`.
pub fn printed_calls<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    term: TermId,
) -> Result<IdMap<(InBranch, TermId), TermId>, CoreError> {
    let mut found = IdMap::default();
    cx.printing(|cx| printed_calls_at(cx, (depth, None), term, &mut found, 0))?;
    Ok(found)
}

/// [`printed_calls`] in the innermost branch `branch`, counting from a depth
/// a caller already reached.
fn printed_calls_at<'r>(
    cx: &mut Cx<'r>,
    (depth, branch): (Lvl, InBranch),
    term: TermId,
    found: &mut IdMap<(InBranch, TermId), TermId>,
    rec: u32,
) -> Result<(), CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    if let Term::App(fun, _) = node
        && let Some(Term::Global(id, ..)) = cx.store().term(fun)
        && cx.has_rule(id)
    {
        // A call that cannot be read or tried here is written as it is.
        let env = cx.metas().fresh_env(cx.region(), depth);
        if let Ok(call) = eval_at(cx, &env, term, rec)
            && let Ok(Some(ruled)) = crate::eval::waiting_rule_value(cx, &call, rec)
            && let Ok(written) = quote_at(cx, depth, &ruled, QuoteMode::Folded, next)
        {
            found.insert((branch, term), written);
            return Ok(());
        }
    }
    if let Term::Match(id) = node {
        return printed_match_calls(cx, (depth, branch), id, found, next);
    }
    for child in children(cx.store(), cx.signature(), node)? {
        let under = Lvl(depth.0.saturating_add(child.binders));
        printed_calls_at(cx, (under, branch), child.term, found, next)?;
    }
    Ok(())
}

/// [`printed_calls`] of a `match`. A branch says what its hypotheses say of
/// a variable of the context: `Zero with (_: Eq(Nat, b, Zero))` makes `b`
/// zero there. The checker read each such equation as a definition while it
/// checked the branch (`lang.md` 2.6), and a rule tried in the branch read
/// it, so the calls of the branch are read under it here.
fn printed_match_calls<'r>(
    cx: &mut Cx<'r>,
    (depth, outer): (Lvl, InBranch),
    id: MatchId,
    found: &mut IdMap<(InBranch, TermId), TermId>,
    rec: u32,
) -> Result<(), CoreError> {
    let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
    printed_calls_at(cx, (depth, outer), data.scrutinee, found, rec)?;
    let motive_depth = Lvl(depth.0.saturating_add(1));
    printed_calls_at(cx, (motive_depth, outer), data.motive, found, rec)?;
    let branches = cx.store().branches(data.branches).to_vec();
    for (at, branch) in branches.into_iter().enumerate() {
        let here = Some((id, count(at)));
        let fields = branch_fields(cx.store(), cx.signature(), &branch)?;
        let hypotheses = cx
            .store()
            .telescope(branch.hypotheses)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let before = cx.def_count();
        let mut under = Lvl(depth.0.saturating_add(fields));
        let mut walked = Ok(());
        for binder in hypotheses {
            walked = walked
                .and_then(|()| printed_calls_at(cx, (under, here), binder.ty, found, rec))
                .and_then(|()| match binder.default {
                    Some(default) => printed_calls_at(cx, (under, here), default, found, rec),
                    None => Ok(()),
                });
            defined_by(cx, under, binder.ty, depth);
            under = Lvl(under.0.saturating_add(1));
        }
        let walked =
            walked.and_then(|()| printed_calls_at(cx, (under, here), branch.body, found, rec));
        cx.truncate_defs(before);
        walked?;
    }
    if let Some(default) = data.default {
        printed_calls_at(cx, (depth, outer), default, found, rec)?;
    }
    if let Some(place) = data.place {
        printed_calls_at(cx, (depth, outer), place.at, found, rec)?;
        printed_calls_at(cx, (depth, outer), place.access, found, rec)?;
    }
    Ok(())
}

/// Gives a variable of the context, one below `outer`, the value an
/// equation `Eq(T, x, v)` says it has, where `ty`, under `depth` fresh
/// variables, is one. Anything else defines nothing.
fn defined_by<'r>(cx: &mut Cx<'r>, depth: Lvl, ty: TermId, outer: Lvl) {
    let Some(eq) = cx.signature().builtins().type_con(Known::PreludeEqual) else {
        return;
    };
    let env = cx.metas().fresh_env(cx.region(), depth);
    let Ok(Value::TypeCon(id, args, ..)) =
        eval_at(cx, &env, ty, 0).and_then(|value| force_at_with(cx, value, 0, Unfolding::No))
    else {
        return;
    };
    let (true, [_, left, right]) = (id == eq, args.as_ref()) else {
        return;
    };
    for (one, other) in [(left, right), (right, left)] {
        if let Ok(Value::Rigid(Head::Var(level), spine)) = force_at_with(cx, *one, 0, Unfolding::No)
            && spine.is_empty()
            && level.0 < outer.0
        {
            cx.push_def(level, *other);
            return;
        }
    }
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
///
/// # Invariants
///
/// Every entry of `values`, `closed` and `unsolved` was made under the
/// `Under` in `under`: when any of it changes, [`Quoted::now`] empties the
/// three tables, so an entry is never read against a store, a rewind or a
/// module it was not quoted under. An entry also holds a copy of its value,
/// so the address its identity is made of stays in use. A quote that read a
/// local definition is never entered. The tables only grow between two such
/// changes; nothing here evicts an entry.
#[derive(Default)]
pub(crate) struct Quoted<'r> {
    under: Option<Under>,
    /// By value, with a copy of the value, which keeps the parts its
    /// identity is the address of from being freed and their addresses
    /// from being reused.
    values: IdMap<ValueKey, (Kept, Value<'r>)>,
    /// By term, for the parts of a closure with an empty environment.
    closed: IdMap<ClosedKey, Kept>,
    /// The unsolved metas a value holds, by value as `values`.
    unsolved: IdMap<ValueKey, (Kept<Vec<MetaId>>, Value<'r>)>,
    /// The reading by [`Scan`] that runs.
    scan: Scanned,
    /// The terms found to hold no unsolved meta.
    clean: RefCell<Clean>,
}

/// The terms a walk found to hold no unsolved meta, through the solutions
/// of the metas they name too, each with the depth the walk started at.
///
/// # Invariants
///
/// Every entry was found under `under`. While `under` stays the same no
/// solution is taken back, since taking one back, a rewind and a forgetting
/// each raise `removals`, and no node of the store changes, since a rewind or
/// an overwrite of the store raises `rewrites`; a meta is solved once only.
/// So a term found with no unsolved meta has none while `under` holds, and the
/// table is emptied when `under` changes. A walk that starts deeper reaches
/// no more of the term than one that starts shallower, so an entry stands for
/// a walk started at its depth or deeper.
#[derive(Default)]
pub(crate) struct Clean {
    under: Option<Under>,
    terms: IdMap<TermId, u32>,
}

/// What every term kept was quoted under.
///
/// # Invariants
///
/// Read from the store, the metas and the module on every quote
/// ([`Cx::quote_under`]): `rewrites` and `removals` are counts, and a change
/// to any of the three fields means a term kept under the old values may no
/// longer be what quoting gives.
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

/// What was found of a value or a term, a term written or the metas a
/// reading found, and what giving it back needs.
#[derive(Clone)]
struct Kept<T = TermId> {
    found: T,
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

impl<'r> Quoted<'r> {
    /// Whether a walk of `term` started at depth `rec` or shallower, under
    /// `under`, found no unsolved meta in it.
    ///
    /// # Cost
    ///
    /// One lookup in the table of terms found clean.
    ///
    /// # Called by
    ///
    /// [`metas_of_term`], `crate::zonk::unsolved_in_term`.
    pub(crate) fn is_clean(&self, under: Under, term: TermId, rec: u32) -> bool {
        let clean = self.clean.borrow();
        clean.under == Some(under) && clean.terms.get(&term).is_some_and(|&at| at <= rec)
    }

    /// Notes that a walk of `term` started at depth `rec`, under `under`,
    /// found no unsolved meta in it. The table is emptied first when it was
    /// filled under another `under`.
    ///
    /// # Cost
    ///
    /// One insertion in the table of terms found clean, and a clearing of the
    /// table when `under` changed since its last entry.
    ///
    /// # Called by
    ///
    /// `crate::zonk::unsolved_in_term`.
    pub(crate) fn note_clean(&self, under: Under, term: TermId, rec: u32) {
        let mut clean = self.clean.borrow_mut();
        if clean.under != Some(under) {
            clean.under = Some(under);
            clean.terms.clear();
        }
        let at = clean.terms.entry(term).or_insert(rec);
        *at = (*at).min(rec);
    }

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
            if !self.unsolved.is_empty() {
                self.unsolved.clear();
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
    fn of<'r>(cx: &Cx<'r>) -> Now {
        Now {
            changes: cx.metas().changes(),
            defs: cx.def_stamp(),
        }
    }
}

impl<T: Clone> Kept<T> {
    /// What was found, when it may stand for a quote started at depth `rec`
    /// now. Under a limit on the work it spends what the quote spent.
    fn give<'r>(&self, cx: &Cx<'r>, now: Now, rec: u32) -> Option<T> {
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
        Some(self.found.clone())
    }
}

/// Brings the table of terms kept up to what they rest on now, and says
/// what a term kept is checked against. `None` while a reading of the
/// metas is open: it wants to see each one a quote asks for.
fn kept_now<'r>(cx: &mut Cx<'r>) -> Option<Now> {
    // A printer writes a waiting rule as what it gives, which no other quote
    // does, so it neither keeps a term nor reads one kept.
    if cx.metas().reading() || cx.is_printing() {
        return None;
    }
    let under = cx.quote_under();
    cx.quoted_mut().now(under);
    Some(Now::of(cx))
}

/// Runs a quote started at depth `rec`, and says how to keep what it
/// found: `None` when it read a local definition.
fn watched<'r, T: Clone>(
    cx: &mut Cx<'r>,
    rec: u32,
    quote: impl FnOnce(&mut Cx<'r>) -> Result<T, CoreError>,
) -> Result<(T, Option<Kept<T>>), CoreError> {
    let reads = cx.def_reads();
    let asks = cx.def_asks();
    let misses = cx.metas().misses();
    let now = Now::of(cx);
    let left = cx.work_left();
    let found = quote(cx)?;
    if cx.def_reads() != reads {
        return Ok((found, None));
    }
    let kept = Kept {
        found: found.clone(),
        changes: (cx.metas().misses() != misses).then_some(now.changes),
        defs: (cx.def_asks() != asks).then_some(now.defs),
        spent: (left != u64::MAX).then(|| left - cx.work_left()),
        rec,
    };
    Ok((found, Some(kept)))
}

/// [`quote_in`] with no renaming, from the terms kept when the value was
/// quoted already.
fn quote_kept<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    value: &Value<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    let Some(identity) = value.identity() else {
        return quote_in(cx, Write, Here, depth, value, mode, rec);
    };
    let key = ValueKey {
        value: identity,
        depth,
        mode,
    };
    let Some(now) = kept_now(cx) else {
        return quote_in(cx, Write, Here, depth, value, mode, rec);
    };
    if let Some((kept, _)) = cx.quoted().values.get(&key)
        && let Some(term) = kept.give(cx, now, rec)
    {
        return Ok(term);
    }
    let (term, kept) = watched(cx, rec, |cx| {
        quote_in(cx, Write, Here, depth, value, mode, rec)
    })?;
    if let Some(kept) = kept {
        cx.quoted_mut().values.insert(key, (kept, *value));
    }
    Ok(term)
}

/// The unsolved metas a value holds where an equation reads it, each once,
/// oldest first: those of the term [`quote`] writes in `Folded` mode, but
/// for what no comparison reads (the default of a binder, the proof that a
/// list has its length, `lang.md` 2.10), and those of the goal of each
/// decided hole it names. A meta reached only through the solution of
/// another counts, and a solved one does not. Nothing is written: the
/// term is read off the value, or off the term a quote kept for it.
///
/// # Cost
///
/// When the value, or the term quoted for it, is in the tables it is a walk of
/// that term ([`metas_of_term`]) plus a sort of the metas found; a kept scan
/// costs a clone of its list. Otherwise one [`quote_in`] pass in the reading
/// mode that writes no node: the cost of [`quote`] on the value without the
/// store writes, with each decided hole's goal read once more. Each meta is
/// reported once, so the sort is `n log n` in the metas found. While a reading
/// of the metas is open it never uses the tables and always scans.
///
/// # Called by
///
/// `lus_elab::unify::mentioned_metas`.
pub fn unsolved_metas<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    value: &Value<'r>,
) -> Result<Vec<MetaId>, CoreError> {
    let mode = QuoteMode::Folded;
    let key = value
        .identity()
        .map(|value| ValueKey { value, depth, mode });
    let Some((key, now)) = key.zip(kept_now(cx)) else {
        return scanned(cx, depth, value);
    };
    if let Some((kept, _)) = cx.quoted().values.get(&key)
        && let Some(term) = kept.give(cx, now, 0)
    {
        let mut found = Vec::new();
        metas_of_term(cx, term, 0, &mut found);
        found.sort();
        found.dedup();
        return Ok(found);
    }
    if let Some((kept, _)) = cx.quoted().unsolved.get(&key)
        && let Some(found) = kept.give(cx, now, 0)
    {
        return Ok(found);
    }
    let (found, kept) = watched(cx, 0, |cx| scanned(cx, depth, value))?;
    if let Some(kept) = kept {
        cx.quoted_mut().unsolved.insert(key, (kept, *value));
    }
    Ok(found)
}

/// [`unsolved_metas`] read off the value itself.
fn scanned<'r>(cx: &mut Cx<'r>, depth: Lvl, value: &Value<'r>) -> Result<Vec<MetaId>, CoreError> {
    cx.quoted_mut().scan = Scanned::default();
    let read = quote_in(cx, Scan, Here, depth, value, QuoteMode::Folded, 0);
    let Scanned {
        mut metas, decided, ..
    } = std::mem::take(&mut cx.quoted_mut().scan);
    read?;
    for id in decided {
        if let Some(data) = cx.store().decided(id) {
            metas_of_term(cx, data.goal, 1, &mut metas);
        }
    }
    metas.sort();
    metas.dedup();
    Ok(metas)
}

/// Every unsolved meta of a term as [`unsolved_metas`] reads it. A term
/// nested past `MAX_DEPTH` is not reached: quoting it was `TooDeep` first.
/// A term whose summary holds no meta, or that a walk of the solutions found
/// with none unsolved ([`Quoted::is_clean`]), is not entered: it can name no
/// unsolved meta.
///
/// # Cost
///
/// A walk of the term as a tree that does not enter a node whose summary in
/// the store says it holds no meta, decided holes included: a term with no
/// meta costs one read, and a shared part with none is not read again at
/// each place.
fn metas_of_term<'r>(cx: &Cx<'r>, term: TermId, rec: u32, found: &mut Vec<MetaId>) {
    if rec >= MAX_DEPTH
        || cx.store().holds_no_meta(term)
        || cx.quoted().is_clean(cx.quote_under(), term, rec)
    {
        return;
    }
    if cx.store().holds_no_meta(term) {
        return;
    }
    let next = rec.saturating_add(1);
    let Some(node) = cx.store().term(term) else {
        return;
    };
    match node {
        Term::Meta(meta) => {
            if !cx.metas().is_solved(meta) {
                found.push(meta);
            }
        }
        Term::MetaIn(meta, args) => {
            if !cx.metas().is_solved(meta) {
                found.push(meta);
            }
            for &arg in cx.store().terms(args).to_vec().iter() {
                metas_of_term(cx, arg, next, found);
            }
        }
        Term::Decided(id) => {
            if let Some(data) = cx.store().decided(id) {
                metas_of_term(cx, data.goal, next, found);
            }
        }
        Term::Form(id) if let Some(Form::Sized(list, _)) = cx.store().form(id) => {
            metas_of_term(cx, list, next, found);
        }
        _ => {
            let _ =
                lus_term::children::each_child(cx.store(), cx.signature(), node, &mut |child| {
                    if !child.default {
                        metas_of_term(cx, child.term, next, found);
                    }
                });
        }
    }
}

/// What quoting a value at `depth` would fail with, if anything, found with
/// nothing written.
///
/// # Cost
///
/// One reading pass over the whole value, as [`quote`] reads it but writing
/// nothing. It evaluates every closure body under fresh variables, so it costs
/// as much time as quoting. It does not use the tables of [`Quoted`].
///
/// # Called by
///
/// `lus_elab::holes::mentions_one`.
pub fn quotable<'r>(cx: &mut Cx<'r>, depth: Lvl, value: &Value<'r>) -> Result<(), CoreError> {
    let read = quote_in(cx, Scan, Here, depth, value, QuoteMode::Folded, 0);
    cx.quoted_mut().scan = Scanned::default();
    read.map(|_| ())
}

/// What quoting a value at `depth` would fail with where only the levels a
/// meta made over the scope ending at `node` may name are named, found with
/// nothing written: whether the value can be stated over those binders.
///
/// # Cost
///
/// As [`quotable`], with one [`crate::meta::MetaStore::scope_keeps`] for
/// each variable met.
///
/// # Called by
///
/// `lus_elab::ctx::Ctx::fresh_meta`.
pub fn quotable_over<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    value: &Value<'r>,
    (node, defined): (Option<crate::meta::ScopeId>, bool),
) -> Result<(), CoreError> {
    let vars = Stated {
        node,
        defined,
        scope: depth,
    };
    let read = quote_in(cx, Scan, vars, depth, value, QuoteMode::Folded, 0);
    cx.quoted_mut().scan = Scanned::default();
    read.map(|_| ())
}

/// A part of a closure with an empty environment, `term` under `count`
/// fresh variables from level `depth`, evaluated in `env` that holds them.
/// It names only variables its own binders open, which every `Vars`
/// writes as one of the context, so it is the same term for any of them.
#[allow(clippy::too_many_arguments)]
fn quote_closed<'r, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    env: &Env<'r>,
    depth: Lvl,
    count: u32,
    term: TermId,
    mode: QuoteMode,
    (eval_rec, rec): (u32, u32),
) -> Result<TermId, CoreError> {
    let level = Lvl(depth.0.saturating_add(count));
    // A reading writes no term, so it neither keeps one nor reads one kept.
    if !S::WRITES {
        let value = eval_at(cx, env, term, eval_rec)?;
        return quote_in(cx, sink, Here, level, &value, mode, rec);
    }
    let written = |cx: &mut Cx<'r>| {
        let value = eval_at(cx, env, term, eval_rec)?;
        quote_in(cx, Write, Here, level, &value, mode, rec)
    };
    let key = ClosedKey {
        term,
        depth,
        count,
        mode,
    };
    let Some(now) = kept_now(cx) else {
        return written(cx);
    };
    if let Some(kept) = cx.quoted().closed.get(&key)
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
///
/// # Cost
///
/// One [`quote_in`] pass, as [`quote`] says, with the variables written onto
/// the new binders as `onto` says: `onto` is called once per occurrence of a
/// variable of the context. The whole value is not looked up in the tables of
/// [`Quoted`], since the term depends on `onto`; only the parts of a closure
/// with an empty environment are kept, which name no variable of the context.
/// It is the cost of writing the term once, where writing it with [`quote`]
/// and then moving it would walk it twice.
///
/// # Called by
///
/// `lus_elab::ctx::Ctx::rename`, `lus_elab::hypotheses::onto_the_binders`.
pub fn quote_onto<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    value: &Value<'r>,
    mode: QuoteMode,
    to: Lvl,
    onto: &dyn Fn(Lvl) -> Option<Lvl>,
) -> Result<TermId, CoreError> {
    let vars = Onto {
        from: depth,
        to,
        onto,
    };
    quote_in(cx, Write, vars, depth, value, mode, 0)
}

/// How a variable of the value is written.
trait Vars<'r>: Copy {
    /// The index of the variable at `level` under `depth` binders, which
    /// are those of the context and those the term opened since.
    fn index(self, level: Lvl, depth: Lvl) -> Option<Ix>;

    /// True when each level below `scope` is written as itself under
    /// `depth` binders, so a meta of that scope is written alone.
    fn keeps_below(self, scope: Lvl, depth: Lvl) -> bool;

    /// The same as [`Vars::index`], where the answer may read the store of
    /// metas.
    fn index_in(self, _cx: &Cx<'r>, level: Lvl, depth: Lvl) -> Option<Ix> {
        self.index(level, depth)
    }
}

/// Every variable is one of the context, and a variable of the scope of
/// the context is written only where a meta made over the scope ending at
/// `node` may name it: whether a value can be stated over those binders.
#[derive(Clone, Copy)]
struct Stated {
    node: Option<crate::meta::ScopeId>,
    defined: bool,
    scope: Lvl,
}

impl<'r> Vars<'r> for Stated {
    fn index(self, level: Lvl, depth: Lvl) -> Option<Ix> {
        level.to_index(depth)
    }

    fn keeps_below(self, scope: Lvl, depth: Lvl) -> bool {
        scope.0 <= depth.0
    }

    fn index_in(self, cx: &Cx<'r>, level: Lvl, depth: Lvl) -> Option<Ix> {
        let kept =
            level.0 >= self.scope.0 || cx.metas().scope_keeps(self.node, level, self.defined);
        kept.then(|| level.to_index(depth)).flatten()
    }
}

/// Every variable is one of the context the term stands in.
#[derive(Clone, Copy)]
struct Here;

impl<'r> Vars<'r> for Here {
    fn index(self, level: Lvl, depth: Lvl) -> Option<Ix> {
        level.to_index(depth)
    }

    fn keeps_below(self, scope: Lvl, depth: Lvl) -> bool {
        scope.0 <= depth.0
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

impl<'r> Vars<'r> for Onto<'_> {
    fn index(self, level: Lvl, depth: Lvl) -> Option<Ix> {
        if level.0 >= self.from.0 {
            return level.to_index(depth);
        }
        let inside = depth.0.checked_sub(self.from.0)?;
        let Ix(outer) = (self.onto)(level)?.to_index(self.to)?;
        outer.checked_add(inside).map(Ix)
    }

    fn keeps_below(self, _: Lvl, _: Lvl) -> bool {
        false
    }
}

/// The term of a value under `depth` binders, its variables written as
/// `vars` says.
fn quote_in<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    value: &Value<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    // A value that a name stands for is written as the name where the name
    // is in scope, so a long index is written once (`lang.md` 4.2).
    if let Some(level) = cx.named(value)
        && let Some(ix) = vars.index_in(cx, level, depth)
    {
        // A term written with a name holds only where the name is in force,
        // so no cache keeps it.
        cx.count_def_read();
        return Ok(sink.term(cx, Term::Var(ix)));
    }
    let forced;
    let value = if mode == QuoteMode::Unfolded {
        forced = crate::eval::force_keeping_lengths(cx, *value, rec)?;
        &forced
    } else {
        value
    };
    match value {
        Value::Rigid(head, spine) => {
            let base = match head {
                Head::Var(level) => {
                    let ix = vars.index_in(cx, *level, depth).ok_or(CoreError::BadId)?;
                    sink.term(cx, Term::Var(ix))
                }
                Head::Global(id, levels) => quote_global(cx, sink, *id, *levels),
                Head::Fix(id, env) => {
                    quote_fix(cx, sink, vars, depth, *id, &env.clone(), mode, next)?
                }
                // Its goal is closed, so the term it came from stands here as
                // it stood there and nothing is built again.
                Head::Decided(id) => sink.term(cx, Term::Decided(*id)),
                Head::Bound(id, env) => {
                    quote_bound(cx, sink, vars, depth, *id, &env.clone(), mode, next)?
                }
                Head::Form(form) => quote_form(cx, sink, vars, depth, form, mode, next)?,
                Head::Cast(cast) => {
                    let mut parts = [TermId::new(0); 4];
                    for (at, part) in [cast.from, cast.to, cast.eq, cast.value].iter().enumerate() {
                        parts[at] = quote_in(cx, sink, vars, depth, part, mode, next)?;
                    }
                    let run = sink.terms(cx, &parts);
                    sink.term(cx, Term::Cast(run))
                }
                Head::Ap(ap) => {
                    let mut parts = [TermId::new(0); 4];
                    for (at, part) in [ap.family, ap.left, ap.right, ap.eq].iter().enumerate() {
                        parts[at] = quote_in(cx, sink, vars, depth, part, mode, next)?;
                    }
                    let run = sink.terms(cx, &parts);
                    sink.term(cx, Term::Ap(run))
                }
            };
            quote_spine(cx, sink, vars, depth, base, spine, mode, next)
        }
        // A solved meta is written as its solution in either mode: `?n` is not
        // a term anything downstream can read, and the elaborator replaces
        // every solved meta before a body is set.
        Value::Flex(meta, spine) => match crate::eval::solved(cx, *meta, spine, rec)? {
            Some(value) => quote_in(cx, sink, vars, depth, &value, mode, next),
            None => {
                let (base, rest) = quote_meta(cx, sink, vars, depth, *meta, spine, mode, next)?;
                quote_spine(cx, sink, vars, depth, base, &rest, mode, next)
            }
        },
        // A binding is quoted as what it stands for: no term names it.
        Value::Unfold(UnfoldHead::Local(_), _, _) => {
            let value = crate::eval::see_through_local(cx, *value, rec)?;
            quote_in(cx, sink, vars, depth, &value, mode, next)
        }
        // `Unfolded` reaches this only for a local function that is waiting
        // for its arguments, which `force` leaves as it is.
        Value::Unfold(head, spine, _) => {
            // A printer writes a call whose rule waits as what the rule
            // gives, as a rule that fired when the call was made gave it, and
            // the call itself where the rule cannot be tried. An order of two
            // numbers is the proposition as written where its rule decides
            // it, `4 < 4` and not `Empty` (`lang.md` 3.1).
            if cx.is_printing()
                && let Ok(Some(ruled)) = crate::eval::waiting_rule_value(cx, value, rec)
            {
                let decided = matches!(head, UnfoldHead::Global(id, ..) if cx.rules_when_forced(*id))
                    && matches!(ruled, Value::TypeCon(_, ref args, ..) if args.is_empty());
                if !decided {
                    return quote_in(cx, sink, vars, depth, &ruled, mode, next);
                }
            }
            let base = match head {
                UnfoldHead::Global(id, levels) => quote_global(cx, sink, *id, *levels),
                UnfoldHead::Fix(id, env) => {
                    quote_fix(cx, sink, vars, depth, *id, &env.clone(), mode, next)?
                }
                UnfoldHead::Local(_) => return Err(CoreError::Malformed),
            };
            quote_spine(cx, sink, vars, depth, base, spine, mode, next)
        }
        Value::Sort(level, class) => Ok(sink.term(cx, Term::Sort(*level, *class))),
        Value::Pi(closure, class) => {
            let (telescope, body) = quote_closure(cx, sink, vars, depth, closure, mode, rec)?;
            Ok(sink.term(cx, Term::Pi(telescope, body, *class)))
        }
        Value::Lam(closure) => {
            let (telescope, body) = quote_closure(cx, sink, vars, depth, closure, mode, rec)?;
            Ok(sink.term(cx, Term::Lam(telescope, body)))
        }
        // A tuple type is its telescope: its closure has no body of its own.
        Value::TupleTy(closure, class) => {
            let (telescope, _, _) = quote_telescope(cx, sink, vars, depth, closure, mode, next)?;
            Ok(sink.term(cx, Term::TupleTy(telescope, *class)))
        }
        Value::Tuple(ty, fields) => {
            // Every core term has a type that can be read off it,
            // so a tuple keeps the type it was written with.
            let ty = ty.get(cx, rec)?;
            let ty = quote_in(cx, sink, vars, depth, &ty, mode, next)?;
            let range = quote_terms(cx, sink, vars, depth, fields, mode, next)?;
            Ok(sink.term(cx, Term::Tuple(ty, range)))
        }
        Value::TypeCon(id, args, levels) => {
            let instance = quote_levels(cx, sink, *levels);
            let base = sink.term(cx, Term::TypeCon(*id, instance));
            quote_call(cx, sink, vars, depth, base, args, mode, next)
        }
        // A list of values built to its end is the literal `[a, b]` it is
        // written as (`lang.md` 2.10, 2.15): the literal is the value form
        // of an array and fits `Array(T, n)` where its length is `n`, and the
        // list its constructors build is typed as a `List` and fits no
        // array. The literal fits `List(T)` all the same, and computes to
        // the same list. A list of contents is no array the program writes,
        // and is built as it is.
        Value::Ctor(..) if let Some((elem, items)) = literal_items(cx, value, rec)? => {
            let elem = quote_in(cx, sink, vars, depth, &elem, mode, next)?;
            let items = quote_list(cx, sink, vars, depth, &items, mode, next)?;
            let range = sink.terms(cx, &items);
            Ok(sink.term(cx, Term::List(elem, range)))
        }
        Value::Ctor(id, args, levels) => {
            let instance = quote_levels(cx, sink, *levels);
            let base = sink.term(cx, Term::Ctor(*id, instance));
            quote_call(cx, sink, vars, depth, base, args, mode, next)
        }
        Value::Nat(number) => {
            let id = sink.nat(cx, number);
            Ok(sink.term(cx, Term::Nat(id)))
        }
        Value::Integer(..) => {
            let (ty, bits) = value.as_integer().ok_or(CoreError::Malformed)?;
            Ok(sink.term(cx, Term::Integer(ty, bits)))
        }
        Value::Str(id) => Ok(sink.term(cx, Term::Str(*id))),
        Value::Array(parts) => {
            let elem = quote_in(cx, sink, vars, depth, &parts.0, mode, next)?;
            let len = quote_in(cx, sink, vars, depth, &parts.1, mode, next)?;
            Ok(sink.term(cx, Term::Array(elem, len)))
        }
    }
}

/// An unsolved meta written where its value stands, and what waits on it
/// after the values of its scope. Where the variables of its scope are
/// those of the context, it is the meta alone; elsewhere it is the meta
/// with the values of its scope written out (`lang.md` 2.3).
///
/// # Cost
///
/// Constant where the meta reads its own scope. Otherwise one term for each
/// level of its scope a solution may name, or one quote of each value the
/// spine gives them.
#[allow(clippy::too_many_arguments)]
fn quote_meta<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    meta: MetaId,
    spine: &Spine<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<(TermId, Spine<'r>), CoreError> {
    let (args, rest) = match spine.as_slice() {
        [Elim::Scope(args), rest @ ..] => (Some(args), Spine::of(cx.region(), rest)),
        _ => (None, *spine),
    };
    let scope = cx.metas().depth(meta);
    let range = match args {
        None if vars.keeps_below(scope, depth) => {
            return Ok((sink.term(cx, Term::Meta(meta)), rest));
        }
        None => {
            let kept = cx.metas().kept(meta);
            let mut terms = Vec::with_capacity(kept.len());
            for level in kept.iter() {
                let ix = vars.index_in(cx, *level, depth).ok_or(CoreError::BadId)?;
                terms.push(sink.term(cx, Term::Var(ix)));
            }
            sink.terms(cx, &terms)
        }
        Some(args) => quote_terms(cx, sink, vars, depth, args, mode, rec)?,
    };
    Ok((sink.term(cx, Term::MetaIn(meta, range)), rest))
}

/// A built-in form of memory written back, part by part.
fn quote_form<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    form: &FormValue<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    let form = match form {
        FormValue::Cell(ty) => Form::Cell(quote_in(cx, sink, vars, depth, ty, mode, rec)?),
        FormValue::Frame(at) => Form::Frame(quote_in(cx, sink, vars, depth, at, mode, rec)?),
        FormValue::End(frame, access) => Form::End(
            quote_in(cx, sink, vars, depth, frame, mode, rec)?,
            quote_in(cx, sink, vars, depth, access, mode, rec)?,
        ),
        FormValue::Field(at, field, name) => Form::Field(
            quote_in(cx, sink, vars, depth, at, mode, rec)?,
            *field,
            *name,
        ),
        FormValue::Arm(at, ctor, field) => Form::Arm(
            quote_in(cx, sink, vars, depth, at, mode, rec)?,
            *ctor,
            *field,
        ),
        FormValue::Cut(access) => Form::Cut(quote_in(cx, sink, vars, depth, access, mode, rec)?),
        FormValue::Begin(at, access, ctor) => Form::Begin(
            quote_in(cx, sink, vars, depth, at, mode, rec)?,
            quote_in(cx, sink, vars, depth, access, mode, rec)?,
            *ctor,
        ),
        FormValue::Mend(content, parts) => {
            let content = quote_in(cx, sink, vars, depth, content, mode, rec)?;
            Form::Mend(
                content,
                quote_terms(cx, sink, vars, depth, parts, mode, rec)?,
            )
        }
        FormValue::Empty(access, parts) => {
            let access = quote_in(cx, sink, vars, depth, access, mode, rec)?;
            Form::Empty(
                access,
                quote_terms(cx, sink, vars, depth, parts, mode, rec)?,
            )
        }
        FormValue::Bytes(id) => Form::Bytes(*id),
        FormValue::Frozen(id) => Form::Frozen(*id),
        FormValue::ConstantRef(id) => Form::ConstantRef(*id),
        FormValue::ConstantFrozen(id) => Form::ConstantFrozen(*id),
        FormValue::ValueRef(ty, value) => Form::ValueRef(
            quote_in(cx, sink, vars, depth, ty, mode, rec)?,
            constant_in(cx, sink, vars, depth, ty, value, mode, rec)?,
        ),
        FormValue::ValueFrozen(ty, value) => Form::ValueFrozen(
            quote_in(cx, sink, vars, depth, ty, mode, rec)?,
            constant_in(cx, sink, vars, depth, ty, value, mode, rec)?,
        ),
        FormValue::Sized(list, proof) => {
            let list = quote_in(cx, sink, vars, depth, list, mode, rec)?;
            sink.aside(cx, true);
            let proof = quote_in(cx, sink, vars, depth, proof, mode, rec);
            sink.aside(cx, false);
            Form::Sized(list, proof?)
        }
    };
    let id = sink.form(cx, form);
    Ok(sink.term(cx, Term::Form(id)))
}

/// The value of a constant whose address is taken, written back as the
/// source writes it: the value form of an array is a list literal, `[a, b]`
/// or `[e; n]` (`lang.md` 2.10 and 2.15), where the list its constructors
/// build is typed as a `List` and is no value form of the array. The rule
/// reaches into the fields of a constructor and of a tuple written out, at
/// the type of each field.
///
/// # Cost
///
/// Quotes the value once through [`constant_in`]: forces the type and the
/// value, and quotes each element or field, so one pass over the value. A list
/// is read to its end in a loop, one [`force_at`] per cell; a field is quoted
/// at its own type. The value itself is not looked up in the tables of
/// [`Quoted`]; the parts of a closure inside it are, as in [`quote`].
///
/// # Called by
///
/// `lus_elab::memory::local_constant_value`.
pub fn quote_constant<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    ty: &Value<'r>,
    value: &Value<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    constant_in(cx, Write, Here, depth, ty, value, mode, rec)
}

/// The same, its variables written as `vars` says.
#[allow(clippy::too_many_arguments)]
fn constant_in<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    ty: &Value<'r>,
    value: &Value<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let parts = match force_at(cx, *ty, next)? {
        Value::Array(parts) => parts,
        other => return quote_fields(cx, sink, vars, depth, &other, value, mode, next),
    };
    let elem = parts.0;
    let builtins = *cx.signature().builtins();
    // A repeat is read as it is written, before it unfolds.
    let seen = force_at_with(cx, *value, next, Unfolding::No)?;
    if let Some((id, [_, count, item])) = seen.call()
        && builtins.global(Known::PreludeReplicate) == Some(id)
    {
        let elem_term = quote_in(cx, sink, vars, depth, &elem, mode, next)?;
        let item = constant_in(cx, sink, vars, depth, &elem, item, mode, next)?;
        let count = quote_in(cx, sink, vars, depth, count, mode, next)?;
        return Ok(sink.term(cx, Term::Repeat(elem_term, item, count)));
    }
    let mut items = Vec::new();
    let mut rest = force_at(cx, *value, next)?;
    loop {
        match &rest {
            Value::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeListNil) == Some(*id) && args.len() == 1 =>
            {
                break;
            }
            Value::Ctor(id, args, ..) if builtins.ctor(Known::PreludeListPrepend) == Some(*id) => {
                let [_, head, tail] = args.as_ref() else {
                    return quote_in(cx, sink, vars, depth, value, mode, rec);
                };
                items.push(*head);
                rest = force_at(cx, *tail, next)?;
            }
            _ => return quote_in(cx, sink, vars, depth, value, mode, rec),
        }
    }
    let mut terms = Vec::with_capacity(items.len());
    for item in &items {
        terms.push(constant_in(cx, sink, vars, depth, &elem, item, mode, next)?);
    }
    let elem_term = quote_in(cx, sink, vars, depth, &elem, mode, next)?;
    let range = sink.terms(cx, &terms);
    Ok(sink.term(cx, Term::List(elem_term, range)))
}

/// [`quote_constant`] of a constructor or a tuple written out, each field at
/// its type. Any other value is quoted as it is: the name of a constant
/// stays its name, which is no value written out.
#[allow(clippy::too_many_arguments)]
fn quote_fields<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    ty: &Value<'r>,
    value: &Value<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    let next = rec.saturating_add(1);
    match (ty, force_at_with(cx, *value, next, Unfolding::No)?) {
        (Value::TypeCon(id, given, ..), Value::Ctor(ctor, args, levels)) => {
            let decl = cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
            let params = cx.store().telescope_len(decl.own_params) as usize;
            let fields = cx
                .signature()
                .ctor(ctor)
                .and_then(|decl| cx.store().telescope(decl.own_fields))
                .ok_or(CoreError::BadId)?
                .to_vec();
            let (Some(at_params), Some(written)) = (given.get(..params), args.get(params..)) else {
                return quote_in(cx, sink, vars, depth, value, mode, rec);
            };
            if written.len() != fields.len() || args.len() < params {
                return quote_in(cx, sink, vars, depth, value, mode, rec);
            }
            let mut terms = quote_list(
                cx,
                sink,
                vars,
                depth,
                args.get(..params).unwrap_or_default(),
                mode,
                next,
            )?;
            let mut env = crate::eval::former_env(cx, *id, levels)
                .extend(cx.region(), at_params.iter().cloned());
            for (binder, field) in fields.iter().zip(written) {
                let field_ty = eval_at(cx, &env, binder.ty, next)?;
                terms.push(constant_in(
                    cx, sink, vars, depth, &field_ty, field, mode, next,
                )?);
                env = env.push(cx.region(), *field);
            }
            let instance = quote_levels(cx, sink, levels);
            let base = sink.term(cx, Term::Ctor(ctor, instance));
            if terms.is_empty() {
                return Ok(base);
            }
            let range = sink.terms(cx, &terms);
            Ok(sink.term(cx, Term::App(base, range)))
        }
        (Value::TupleTy(closure, _), Value::Tuple(written_ty, fields)) => {
            let opened = open_telescope(cx, closure, &fields, next)?;
            let tuple_ty = written_ty.get(cx, next)?;
            let tuple_ty = quote_in(cx, sink, vars, depth, &tuple_ty, mode, next)?;
            let mut terms = Vec::with_capacity(fields.len());
            for (binder, field) in opened.iter().zip(fields.iter()) {
                terms.push(constant_in(
                    cx, sink, vars, depth, &binder.ty, field, mode, next,
                )?);
            }
            let range = sink.terms(cx, &terms);
            Ok(sink.term(cx, Term::Tuple(tuple_ty, range)))
        }
        _ => quote_in(cx, sink, vars, depth, value, mode, rec),
    }
}

/// Where a quote puts the nodes it builds: in the store, or nowhere by a
/// reading that only wants to know what the term would hold. A reader
/// gets back ids that point at nothing, and a quote never reads back what
/// it built, so both run the same work and fail at the same place.
trait Sink<'r>: Copy {
    /// True when the nodes go to the store, so that a term kept may stand
    /// for them.
    const WRITES: bool;
    fn term(self, cx: &mut Cx<'r>, term: Term) -> TermId;
    fn terms(self, cx: &mut Cx<'r>, terms: &[TermId]) -> Range<TermId>;
    fn telescope(self, cx: &mut Cx<'r>, binders: &[Binder]) -> TelescopeId;
    fn form(self, cx: &mut Cx<'r>, form: Form) -> FormId;
    fn nat(self, cx: &mut Cx<'r>, number: &BigUint) -> NatId;
    fn binding(self, cx: &mut Cx<'r>, data: LetData) -> LetId;
    fn fix(self, cx: &mut Cx<'r>, data: FixData) -> FixId;
    fn branches(self, cx: &mut Cx<'r>, branches: &[BranchData]) -> Range<BranchData>;
    fn matching(self, cx: &mut Cx<'r>, data: MatchData) -> MatchId;
    /// From `aside(true)` to `aside(false)` the quote writes a part that no
    /// comparison reads: the default of a binder, the proof that a list has
    /// its length (`lang.md` 2.10).
    fn aside(self, _cx: &mut Cx<'r>, _on: bool) {}
}

/// Every node goes to the store.
#[derive(Clone, Copy)]
struct Write;

impl<'r> Sink<'r> for Write {
    const WRITES: bool = true;

    fn term(self, cx: &mut Cx<'r>, term: Term) -> TermId {
        cx.store_mut().add(term, Origin::CHECKER)
    }

    fn terms(self, cx: &mut Cx<'r>, terms: &[TermId]) -> Range<TermId> {
        cx.store_mut().add_terms(terms)
    }

    fn telescope(self, cx: &mut Cx<'r>, binders: &[Binder]) -> TelescopeId {
        cx.store_mut().add_telescope(binders)
    }

    fn form(self, cx: &mut Cx<'r>, form: Form) -> FormId {
        cx.store_mut().add_form(form)
    }

    fn nat(self, cx: &mut Cx<'r>, number: &BigUint) -> NatId {
        cx.store_mut().add_nat(number.clone())
    }

    fn binding(self, cx: &mut Cx<'r>, data: LetData) -> LetId {
        cx.store_mut().add_let(data)
    }

    fn fix(self, cx: &mut Cx<'r>, data: FixData) -> FixId {
        cx.store_mut().add_fix(data)
    }

    fn branches(self, cx: &mut Cx<'r>, branches: &[BranchData]) -> Range<BranchData> {
        cx.store_mut().add_branches(branches)
    }

    fn matching(self, cx: &mut Cx<'r>, data: MatchData) -> MatchId {
        cx.store_mut().add_match(data)
    }
}

/// No node is written. What is read is what an equation waits on: each
/// unsolved meta the term would hold, and each decided hole, whose goal
/// may hold more, outside the parts a comparison does not read. It is
/// kept in `Quoted::scan` while the reading runs.
#[derive(Clone, Copy)]
struct Scan;

/// What a reading by [`Scan`] found so far.
///
/// # Invariants
///
/// Reset to its default before each reading that uses it: it holds the
/// findings of the one reading that runs. `aside` counts the nested parts no
/// comparison reads, and is back to 0 when the reading ends.
#[derive(Default)]
pub(crate) struct Scanned {
    metas: Vec<MetaId>,
    decided: Vec<DecidedId>,
    /// How many parts no comparison reads the reading is inside.
    aside: u32,
}

impl<'r> Sink<'r> for Scan {
    const WRITES: bool = false;

    fn term(self, cx: &mut Cx<'r>, term: Term) -> TermId {
        let scan = &mut cx.quoted_mut().scan;
        if scan.aside == 0 {
            match term {
                Term::Meta(meta) | Term::MetaIn(meta, _) => scan.metas.push(meta),
                Term::Decided(id) => scan.decided.push(id),
                _ => {}
            }
        }
        TermId::new(0)
    }

    fn terms(self, _: &mut Cx<'r>, _: &[TermId]) -> Range<TermId> {
        Range::new(0, 0)
    }

    fn telescope(self, _: &mut Cx<'r>, _: &[Binder]) -> TelescopeId {
        TelescopeId::new(0)
    }

    fn form(self, _: &mut Cx<'r>, _: Form) -> FormId {
        FormId::new(0)
    }

    fn nat(self, _: &mut Cx<'r>, _: &BigUint) -> NatId {
        NatId::new(0)
    }

    fn binding(self, _: &mut Cx<'r>, _: LetData) -> LetId {
        LetId::new(0)
    }

    fn fix(self, _: &mut Cx<'r>, _: FixData) -> FixId {
        FixId::new(0)
    }

    fn branches(self, _: &mut Cx<'r>, _: &[BranchData]) -> Range<BranchData> {
        Range::new(0, 0)
    }

    fn matching(self, _: &mut Cx<'r>, _: MatchData) -> MatchId {
        MatchId::new(0)
    }

    fn aside(self, cx: &mut Cx<'r>, on: bool) {
        let scan = &mut cx.quoted_mut().scan;
        scan.aside = match on {
            true => scan.aside.saturating_add(1),
            false => scan.aside.saturating_sub(1),
        };
    }
}

/// Every value of a list, in order.
fn quote_list<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    values: &[Value<'r>],
    mode: QuoteMode,
    rec: u32,
) -> Result<Vec<TermId>, CoreError> {
    let mut terms = Vec::with_capacity(values.len());
    for value in values {
        terms.push(quote_in(cx, sink, vars, depth, value, mode, rec)?);
    }
    Ok(terms)
}

/// Every value of a list, in order, added to the store as one list. A short
/// list is quoted on the stack, with no vector of its own.
fn quote_terms<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    values: &[Value<'r>],
    mode: QuoteMode,
    rec: u32,
) -> Result<Range<TermId>, CoreError> {
    let mut few = [TermId::new(0); 8];
    let Some(terms) = few.get_mut(..values.len()) else {
        let terms = quote_list(cx, sink, vars, depth, values, mode, rec)?;
        return Ok(sink.terms(cx, &terms));
    };
    for (term, value) in terms.iter_mut().zip(values) {
        *term = quote_in(cx, sink, vars, depth, value, mode, rec)?;
    }
    Ok(sink.terms(cx, terms))
}

/// The element type and the items of a list of values built by `.Prepend` to
/// a `.Nil`, or `None` for any other value: a list whose end is not built,
/// and a list of contents.
fn literal_items<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    rec: u32,
) -> Result<Option<(Value<'r>, Vec<Value<'r>>)>, CoreError> {
    let builtins = cx.signature().builtins();
    let (Some(nil), Some(cons), Some(content)) = (
        builtins.ctor(Known::PreludeListNil),
        builtins.ctor(Known::PreludeListPrepend),
        builtins.type_con(Known::PreludeContent),
    ) else {
        return Ok(None);
    };
    let Value::Ctor(id, args, ..) = value else {
        return Ok(None);
    };
    if *id != nil && *id != cons {
        return Ok(None);
    }
    let Some(elem) = args.first() else {
        return Ok(None);
    };
    if matches!(force_at(cx, *elem, rec)?, Value::TypeCon(of, ..) if of == content) {
        return Ok(None);
    }
    let mut items = Vec::new();
    let mut rest = value;
    loop {
        if items.len() >= MAX_DEPTH as usize {
            return Ok(None);
        }
        match rest {
            Value::Ctor(id, args, ..) if *id == nil && args.len() == 1 => break,
            Value::Ctor(id, args, ..) if *id == cons => {
                let [_, head, tail] = args.as_ref() else {
                    return Ok(None);
                };
                items.push(*head);
                rest = tail;
            }
            _ => return Ok(None),
        }
    }
    Ok(Some((*elem, items)))
}

/// A head applied to what it holds, or the head alone when it holds nothing.
#[allow(clippy::too_many_arguments)]
fn quote_call<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    base: TermId,
    args: &[Value<'r>],
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if args.is_empty() {
        return Ok(base);
    }
    let range = quote_terms(cx, sink, vars, depth, args, mode, rec)?;
    Ok(sink.term(cx, Term::App(base, range)))
}

/// Every elimination that waits on a stuck value, the first one first.
#[allow(clippy::too_many_arguments)]
fn quote_spine<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    base: TermId,
    spine: &Spine<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    let mut current = base;
    for elim in spine {
        current = match elim {
            Elim::App(args) => {
                let range = quote_terms(cx, sink, vars, depth, args, mode, rec)?;
                sink.term(cx, Term::App(current, range))
            }
            Elim::Proj(field, name) => sink.term(cx, Term::Proj(current, *field, *name)),
            Elim::Match(id, env) => {
                quote_match(cx, sink, vars, depth, current, *id, env, mode, rec)?
            }
            // The values of a scope only follow a meta, which `quote_meta`
            // writes with them.
            Elim::Scope(_) => return Err(CoreError::Malformed),
        };
    }
    Ok(current)
}

/// The telescope and the body of a `Pi` or a `Lam` met at depth `rec`.
fn quote_closure<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    closure: &Closure<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<(TelescopeId, TermId), CoreError> {
    let next = rec.saturating_add(1);
    let (telescope, fresh, level) = quote_telescope(cx, sink, vars, depth, closure, mode, next)?;
    if closure.env.is_empty() {
        let env = Env::empty().extend(cx.region(), fresh);
        let count = level.0.saturating_sub(depth.0);
        let body = quote_closed(
            cx,
            sink,
            &env,
            depth,
            count,
            closure.body,
            mode,
            (rec, next),
        )?;
        return Ok((telescope, body));
    }
    let body = close_body(cx, closure, &fresh, rec)?;
    let body = quote_in(cx, sink, vars, level, &body, mode, next)?;
    Ok((telescope, body))
}

/// The binders of a closure's telescope over fresh variables, each type under
/// the ones before it. It gives the new telescope, the fresh variable of each
/// binder, and the depth under all of them.
fn quote_telescope<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    closure: &Closure<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<(TelescopeId, Vec<Value<'r>>, Lvl), CoreError> {
    let count = cx.store().telescope_len(closure.telescope);
    let fresh: Vec<Value> = (0..count)
        .map(|step| Value::var(Lvl(depth.0.saturating_add(step))))
        .collect();
    if closure.env.is_empty() {
        let id = closed_telescope(cx, sink, depth, closure.telescope, &fresh, mode, rec)?;
        return Ok((id, fresh, Lvl(depth.0.saturating_add(count))));
    }
    let open = open_telescope(cx, closure, &fresh, rec)?;
    let mut out = Vec::with_capacity(open.len());
    let mut level = depth;
    for binder in open {
        let ty = quote_in(cx, sink, vars, level, &binder.ty, mode, rec)?;
        let default = match &binder.default {
            Some(default) => {
                sink.aside(cx, true);
                let default = quote_in(cx, sink, vars, level, default, mode, rec);
                sink.aside(cx, false);
                Some(default?)
            }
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
            default_found: binder.default_found,
            declared: binder.declared,
        });
        level = Lvl(level.0.saturating_add(1));
    }
    let id = sink.telescope(cx, &out);
    Ok((id, fresh, level))
}

/// [`quote_telescope`] of a closure with an empty environment, binder by
/// binder, each from the terms kept.
fn closed_telescope<'r, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    depth: Lvl,
    telescope: TelescopeId,
    fresh: &[Value<'r>],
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
        let ty = quote_closed(cx, sink, &env, depth, count, binder.ty, mode, (rec, rec))?;
        let default = match binder.default {
            Some(default) => {
                sink.aside(cx, true);
                let default = quote_closed(cx, sink, &env, depth, count, default, mode, (rec, rec));
                sink.aside(cx, false);
                Some(default?)
            }
            None => None,
        };
        out.push(Binder {
            ty,
            default,
            ..*binder
        });
        env = env.push(cx.region(), *value);
    }
    Ok(sink.telescope(cx, &out))
}

/// A local function, built again over a fresh variable for each of its binders
/// and one for itself. Its telescope and its result are not under the
/// function; its body is, after the binders, and there the function is index
/// zero.
/// What a binding with no definition names, written back out: the binding
/// with its name as its body, `{ name = call; name }`. It is a binding of
/// its own, so a term read back names a value of its own too, and never the
/// one it was written from.
#[allow(clippy::too_many_arguments)]
fn quote_bound<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    id: LetId,
    made_in: &Env<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let data = cx.store().let_data(id).ok_or(CoreError::BadId)?;
    let ty = eval_at(cx, made_in, data.ty, next)?;
    let ty = quote_in(cx, sink, vars, depth, &ty, mode, next)?;
    let value = eval_at(cx, made_in, data.value, next)?;
    let value = quote_in(cx, sink, vars, depth, &value, mode, next)?;
    let body = sink.term(cx, Term::Var(Ix(0)));
    let made = sink.binding(
        cx,
        LetData {
            ty,
            value,
            body,
            ..data
        },
    );
    Ok(sink.term(cx, Term::Let(made)))
}

/// A mention of `id` at the levels `levels`: one sort for each, the run of
/// none for its own levels (`lang.md` 1.4).
///
/// # Cost
///
/// One node for each level and one for the mention.
fn quote_global<'r, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    id: GlobalId,
    levels: crate::value::Levels<'r>,
) -> TermId {
    let instance = quote_levels(cx, sink, levels);
    sink.term(cx, Term::Global(id, instance))
}

/// The instance of a mention at `levels`: one sort for each, the run of
/// none where it writes none (`lang.md` 1.4).
///
/// # Cost
///
/// One node for each level.
fn quote_levels<'r, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    levels: crate::value::Levels<'r>,
) -> lus_term::term::Range<TermId> {
    let sorts: Vec<TermId> = levels
        .as_slice()
        .iter()
        .map(|&level| sink.term(cx, Term::Sort(level, lus_term::term::SortClass::Any)))
        .collect();
    sink.terms(cx, &sorts)
}

#[allow(clippy::too_many_arguments)]
fn quote_fix<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    id: FixId,
    made_in: &Env<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
    let closure = Closure {
        env: *made_in,
        telescope: data.telescope,
        body: data.body,
    };
    let (telescope, fresh, level) = quote_telescope(cx, sink, vars, depth, &closure, mode, next)?;
    let result = close_body(
        cx,
        &Closure {
            body: data.result,
            ..closure
        },
        &fresh,
        rec,
    )?;
    let result = quote_in(cx, sink, vars, level, &result, mode, next)?;
    // The body sees the function itself, innermost.
    let mut under = fresh;
    under.push(Value::var(level));
    let body = close_body(cx, &closure, &under, rec)?;
    let body = quote_in(
        cx,
        sink,
        vars,
        Lvl(level.0.saturating_add(1)),
        &body,
        mode,
        next,
    )?;
    let made = sink.fix(
        cx,
        FixData {
            name: data.name,
            kind: data.kind,
            telescope,
            result,
            body,
            unfold: data.unfold,
        },
    );
    Ok(sink.term(cx, Term::Fix(made)))
}

/// A `match` that is stuck on `scrutinee`, built again: the motive under one
/// binder, each branch under the fields it binds, the catch-all under none.
#[allow(clippy::too_many_arguments)]
fn quote_match<'r, V: Vars<'r>, S: Sink<'r>>(
    cx: &mut Cx<'r>,
    sink: S,
    vars: V,
    depth: Lvl,
    scrutinee: TermId,
    id: MatchId,
    made_in: &Env<'r>,
    mode: QuoteMode,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
    let under_one = made_in.push(cx.region(), Value::var(depth));
    let motive = eval_at(cx, &under_one, data.motive, rec)?;
    let motive = quote_in(
        cx,
        sink,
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
        let env = made_in.extend(cx.region(), own);
        // The hypotheses stand under the fields, and the body under both.
        let hypotheses = Closure {
            env,
            telescope: branch.hypotheses,
            body: branch.body,
        };
        let (hypotheses, fresh, level) =
            quote_telescope(cx, sink, vars, level, &hypotheses, mode, next)?;
        let env = env.extend(cx.region(), fresh);
        let body = eval_at(cx, &env, branch.body, rec)?;
        let body = quote_in(cx, sink, vars, level, &body, mode, next)?;
        out.push(BranchData {
            ctor: branch.ctor,
            // The names point into this same store, so they are kept as they
            // are: the core never reads one.
            names: branch.names,
            hypotheses,
            body,
            // A step names equations by number and no node of the store.
            trace: branch.trace,
        });
    }
    let range = sink.branches(cx, &out);
    let default = match data.default {
        Some(body) => {
            let value = eval_at(cx, made_in, body, rec)?;
            Some(quote_in(cx, sink, vars, depth, &value, mode, next)?)
        }
        None => None,
    };
    let place = match data.place {
        Some(place) => {
            let at = eval_at(cx, made_in, place.at, rec)?;
            let access = eval_at(cx, made_in, place.access, rec)?;
            Some(InPlace {
                at: quote_in(cx, sink, vars, depth, &at, mode, next)?,
                access: quote_in(cx, sink, vars, depth, &access, mode, next)?,
            })
        }
        None => None,
    };
    let of = match data.of {
        Some(of) => {
            let of = eval_at(cx, made_in, of, rec)?;
            Some(quote_in(cx, sink, vars, depth, &of, mode, next)?)
        }
        None => None,
    };
    let respects = match data.respects {
        Some(proof) => {
            let proof = eval_at(cx, made_in, proof, rec)?;
            Some(quote_in(cx, sink, vars, depth, &proof, mode, next)?)
        }
        None => None,
    };
    let invert = match data.invert {
        Some(invert) => {
            let written: Vec<TermId> = cx.store().terms(invert).to_vec();
            let mut quoted = Vec::with_capacity(written.len());
            for term in written {
                let value = eval_at(cx, made_in, term, rec)?;
                quoted.push(quote_in(cx, sink, vars, depth, &value, mode, next)?);
            }
            Some(sink.terms(cx, &quoted))
        }
        None => None,
    };
    let made = sink.matching(
        cx,
        MatchData {
            scrutinee,
            type_con: data.type_con,
            motive_name: data.motive_name,
            motive,
            branches: range,
            default,
            omitted: data.omitted,
            place,
            of,
            respects,
            invert,
        },
    );
    Ok(sink.term(cx, Term::Match(made)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::meta::MetaMode;
    use crate::region::Region;
    use crate::value::Args;
    use lus_term::ids::Lvl;
    use lus_term::integer::IntegerType;

    /// An unknown applied to one argument, which is a value with a shared
    /// part, and the context it was made in.
    fn applied_unknown(region: &Region) -> (Cx<'_>, Value<'_>) {
        let mut cx = Cx::empty(region);
        let ty = Value::integer(IntegerType::U64, 0);
        let meta = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
        let args: Args = region.run([Value::integer(IntegerType::U64, 1)]);
        (cx, Value::Flex(meta, Spine::one(Elim::App(args))))
    }

    #[test]
    fn a_value_quoted_again_gives_back_its_term() {
        let region = Region::new();
        let (mut cx, value) = applied_unknown(&region);
        let first = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        let before = cx.store().mark();
        let again = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        assert!(first.is_ok());
        assert_eq!(first, again);
        // The term kept is given back, and nothing is written.
        assert_eq!(cx.store().mark(), before);
    }

    #[test]
    fn a_solution_given_since_writes_the_value_again() {
        let region = Region::new();
        let (mut cx, value) = applied_unknown(&region);
        let first = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        let ty = Value::integer(IntegerType::U64, 0);
        let other = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
        let solved =
            crate::meta::solve_with_value(&mut cx, other, Value::integer(IntegerType::U64, 2));
        assert!(solved.is_ok());
        let before = cx.store().mark();
        let again = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        assert!(again.is_ok());
        // The call is written again: an equal call the checker made is
        // the same node, so the store shows the writing, not the id.
        assert_eq!(first, again);
        assert_ne!(cx.store().mark(), before);
    }

    #[test]
    fn a_quote_that_found_every_meta_solved_outlives_a_solution_given_since() {
        let region = Region::new();
        let (mut cx, _) = applied_unknown(&region);
        let ty = Value::integer(IntegerType::U64, 0);
        let solved = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
        let given =
            crate::meta::solve_with_value(&mut cx, solved, Value::integer(IntegerType::U64, 2));
        assert!(given.is_ok());
        let args: Args = region.run([Value::Flex(solved, Spine::new())]);
        let value = Value::own_ctor(lus_term::ids::CtorId::new(0), args);
        let first = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        let other = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
        let given =
            crate::meta::solve_with_value(&mut cx, other, Value::integer(IntegerType::U64, 3));
        assert!(given.is_ok());
        let again = quote(&mut cx, Lvl(0), &value, QuoteMode::Folded);
        assert!(first.is_ok());
        assert_eq!(first, again);
    }

    /// A node written to the store.
    fn add(cx: &mut Cx, term: Term) -> TermId {
        cx.store_mut().add(term, Origin::CHECKER)
    }

    #[test]
    fn a_type_shared_by_two_closed_closures_is_written_once() {
        let region = Region::new();
        let mut cx = Cx::empty(&region);
        let ty = add(&mut cx, Term::Integer(IntegerType::U64, 5));
        let body = add(&mut cx, Term::Var(Ix(0)));
        let binder = Binder::new(
            lus_term::ids::Name(0),
            ty,
            lus_term::term::Written::None,
            false,
        );
        let mut binder_types = Vec::new();
        for _ in 0..2 {
            let telescope = cx.store_mut().add_telescope(&[binder]);
            let closure = Closure {
                env: Env::empty(),
                telescope,
                body,
            };
            let value = Value::Pi(closure, lus_term::term::PiClass::Computed);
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
    fn the_unsolved_metas_of_a_value_are_read_with_nothing_written() {
        let region = Region::new();
        let (mut cx, value) = applied_unknown(&region);
        let Value::Flex(meta, _) = value else {
            return;
        };
        let args: Args = region.run([value]);
        let value = Value::own_ctor(lus_term::ids::CtorId::new(0), args);
        let before = cx.store().mark();
        let found = unsolved_metas(&mut cx, Lvl(0), &value);
        assert_eq!(found, Ok(vec![meta]));
        assert_eq!(cx.store().mark(), before);
        // The meta takes one argument, so its solution is a function of one.
        let two = add(&mut cx, Term::Integer(IntegerType::U64, 2));
        let binder = Binder::new(
            lus_term::ids::Name(0),
            two,
            lus_term::term::Written::None,
            false,
        );
        let solution = Value::Lam(Closure {
            env: Env::empty(),
            telescope: cx.store_mut().add_telescope(&[binder]),
            body: two,
        });
        assert!(crate::meta::solve_with_value(&mut cx, meta, solution).is_ok());
        assert_eq!(unsolved_metas(&mut cx, Lvl(0), &value), Ok(Vec::new()));
    }

    #[test]
    fn what_a_quote_would_fail_with_is_found_with_nothing_written() {
        let region = Region::new();
        let mut cx = Cx::empty(&region);
        let before = cx.store().mark();
        let value = Value::var(Lvl(3));
        assert_eq!(quotable(&mut cx, Lvl(0), &value), Err(CoreError::BadId));
        assert_eq!(quotable(&mut cx, Lvl(4), &value), Ok(()));
        assert_eq!(cx.store().mark(), before);
    }

    #[test]
    fn a_term_taken_back_by_a_rewind_is_written_again() {
        let region = Region::new();
        let (mut cx, value) = applied_unknown(&region);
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
        let region = Region::new();
        let mut cx = Cx::empty(&region);
        let value = Value::var(Lvl(3));
        assert_eq!(
            quote(&mut cx, Lvl(0), &value, QuoteMode::Folded).err(),
            Some(CoreError::BadId)
        );
    }

    #[test]
    fn a_variable_of_the_context_is_written_at_its_new_binder() {
        let region = Region::new();
        let mut cx = Cx::empty(&region);
        let value = Value::var(Lvl(2));
        let onto = |level: Lvl| (level == Lvl(2)).then_some(Lvl(0));
        let term = quote_onto(&mut cx, Lvl(3), &value, QuoteMode::Folded, Lvl(2), &onto);
        let term = term.ok().and_then(|term| cx.store().term(term));
        assert_eq!(term, Some(Term::Var(Ix(1))));
    }

    #[test]
    fn a_variable_with_no_new_binder_is_an_error() {
        let region = Region::new();
        let mut cx = Cx::empty(&region);
        let value = Value::var(Lvl(1));
        let onto = |level: Lvl| (level == Lvl(2)).then_some(Lvl(0));
        assert_eq!(
            quote_onto(&mut cx, Lvl(3), &value, QuoteMode::Folded, Lvl(2), &onto).err(),
            Some(CoreError::BadId)
        );
    }

    #[test]
    fn quoting_stops_at_the_depth_limit() {
        let region = Region::new();
        let mut cx = Cx::empty(&region);
        let value = Value::integer(IntegerType::U64, 1);
        assert_eq!(
            quote_at(&mut cx, Lvl(0), &value, QuoteMode::Folded, MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
    }
}
