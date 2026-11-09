//! What a hole may read (`lang.md` 3.1).
//!
//! The hypotheses of a hole are every erased local in scope whose type is a
//! goal form, the erased fields of every record in scope reached by path
//! (`lang.md` 2.10), and the equations that operators leave behind
//! (`lang.md` 2.12), which are locals like any other. A fact with no name is
//! there too: a field that a pattern matched with `_` or left out, the fact a
//! statement `e;` leaves, and the equation of an operator (`lang.md` 2.6, 2.7
//! and 3.1). It cannot be mentioned, so an error names it by where it comes
//! from, which is its [`Anonymous`] origin.
//!
//! **When they are read.** A hole is decided at the end of the definition,
//! after unification has fixed its type (`lang.md` 3.1, "When"), and by then
//! the scope the `_` stood in is gone. So the scope is read here, where the
//! `_` is written, and what comes out is kept with the hole. A goal that the
//! checker asks where its statement stands is read here too, and decided at
//! once.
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

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use lus_core::eval::{Cx, SavedDefs, Unfolding, force_at_with};
use lus_core::quote::{QuoteMode, quote, quote_onto};
use lus_core::value::{Elim, Env, Head, UnfoldHead, Value};
use lus_diag::span::Loc;
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, TypeConId};
use lus_term::ids::{Lvl, Name, TermId};
use lus_term::term::Term;

use crate::ctx::{Ctx, HoleSite, Local, LocalKind, OpenedField, SelfFunction};
use crate::holes::decides_a_hole;
use crate::path::{Field, fields_of};

/// One fact a hole may use: how a reader names it, the proof term, and the
/// type it proves. Both terms stand under the binders of the hole's
/// metavariable.
///
/// # Invariants
///
/// `term` and `ty` stand under the binders of the metavariable of the hole that
/// read them, not under the locals of the scope they came from. When `kept` is
/// set, both are the terms of the two values it holds, written under those
/// binders.
#[derive(Clone, Debug)]
pub struct Hypothesis<'r> {
    /// The name of the local, or the path to the field: `vector.length_ok`.
    pub text: String,
    /// The proof, as a term of the goal's binders.
    pub term: TermId,
    /// What it proves, under the same binders.
    pub ty: TermId,
    /// The local it is and the values of the two terms, when they are kept
    /// with that local.
    pub(crate) kept: Option<Rc<crate::tokens::FactKept<'r>>>,
}

/// Where a local with no name comes from. A fact the program cannot name is
/// still a hypothesis (`lang.md` 3.1), and an error lists it by this.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Anonymous {
    /// A field of a pattern matched with `_`, or left out (`lang.md` 2.6).
    Pattern {
        /// The name of the field in its declaration.
        field: Name,
        /// Where the `_` stands, or the whole pattern when the field is left
        /// out.
        at: Loc,
        /// Whether the pattern left the field out rather than writing `_`.
        left_out: bool,
    },
    /// A field of what an operator gives, which a program cannot write
    /// (`lang.md` 2.12).
    Operator {
        /// The name of the field in the result of the extern.
        field: Name,
        /// Where the operator is written.
        at: Loc,
    },
    /// The value of a statement `e;`, or of `_ = e;` (`lang.md` 2.7), at the
    /// place `e` is written.
    Statement(Loc),
    /// A hypothesis of a `match` branch (`lang.md` 2.6), at the place its
    /// pattern is written.
    Branch(Loc),
    /// The `Equal(e, .C(fields))` of a branch whose body has the scrutinee as
    /// the constructor, at the place its pattern is written. It says a value
    /// is itself, and no hole reads it (`lang.md` 3.1, "Hypotheses").
    Refined(Loc),
    /// What the checker states of a token in scope (`lang.md` 4.6), with
    /// what it speaks of. The local carries the name it is listed by: the
    /// call and the field.
    Token(Spoken),
}

/// What a fact the checker states of a token speaks of, which says the
/// holes that read it (`lang.md` 4.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Spoken {
    /// The number of an address, the size or the alignment of a type.
    Layout,
    /// A part.
    Part,
    /// A value of the program: every hole reads it.
    Value,
}

/// The longest source text an origin quotes. A longer one, or one of more than
/// one line, is named by its line alone.
const MAX_QUOTED: usize = 40;

/// How an error lists a fact with no name (`lang.md` 3.1): "the `proof` bound
/// by `_` at line 12".
///
/// # Cost
///
/// One [`line_of`], a binary search of the line starts of the file, and for most
/// origins one [`quoted`]. It formats one string; nothing in it walks a term.
///
/// # Called by
///
/// [`crate::hypotheses::ScopeRead::of`],
/// [`crate::hypotheses::facts_of_a_statement`].
pub fn origin_text<'r>(ctx: &Ctx<'_, 'r>, origin: Anonymous) -> String {
    match origin {
        Anonymous::Pattern {
            field,
            at,
            left_out: false,
        } => {
            let field = ctx.text_of(field);
            format!("the `{field}` bound by `_` at line {}", line_of(ctx, at))
        }
        Anonymous::Pattern {
            field,
            at,
            left_out: true,
        } => {
            let field = ctx.text_of(field);
            let line = line_of(ctx, at);
            match quoted(ctx, at) {
                Some(text) => format!("the `{field}` that `{text}` leaves out at line {line}"),
                None => format!("the `{field}` a pattern leaves out at line {line}"),
            }
        }
        Anonymous::Operator { field, at } => {
            let field = ctx.text_of(field);
            let line = line_of(ctx, at);
            match quoted(ctx, at) {
                Some(text) => format!("the `{field}` of `{text}` at line {line}"),
                None => format!("the `{field}` of the operator at line {line}"),
            }
        }
        Anonymous::Statement(at) => {
            let line = line_of(ctx, at);
            match quoted(ctx, at) {
                Some(text) => format!("the fact `{text}` at line {line}"),
                None => format!("the fact of the statement at line {line}"),
            }
        }
        // The caller lists it by the name of its local.
        Anonymous::Token(_) => String::new(),
        Anonymous::Branch(at) | Anonymous::Refined(at) => {
            let line = line_of(ctx, at);
            match quoted(ctx, at) {
                Some(text) => format!("the hypothesis of the branch `{text}` at line {line}"),
                None => format!("the hypothesis of the branch at line {line}"),
            }
        }
    }
}

/// The 1-based line a place starts on.
///
/// # Cost
///
/// A binary search of the line starts of the file: logarithmic in the number of
/// lines.
///
/// # Called by
///
/// [`crate::hypotheses::origin_text`], `crate::tokens::went_text`,
/// `crate::meets::exits_differ`, `crate::memory::full`.
pub(crate) fn line_of<'r>(ctx: &Ctx<'_, 'r>, at: Loc) -> u32 {
    ctx.session().sources.position(at.file, at.span.start).line
}

/// The source text of a place, when it is short and on one line.
///
/// # Cost
///
/// Trims the text of the place, so linear in the length of the place, and copies
/// at most `MAX_QUOTED` bytes; a longer text, or one of several lines, gives
/// nothing.
///
/// # Called by
///
/// [`crate::hypotheses::origin_text`].
pub(crate) fn quoted<'r>(ctx: &Ctx<'_, 'r>, at: Loc) -> Option<String> {
    let text = ctx.session().sources.text(at.file);
    let found = text.get(at.span.start as usize..at.span.end as usize)?;
    let found = found.trim();
    if found.is_empty() || found.len() > MAX_QUOTED || found.contains('\n') {
        return None;
    }
    Some(found.to_string())
}

/// How many fields the look past a type that holds itself reads. It only
/// says whether a fact could stand there, and past this count it says that
/// one could.
const MAX_BEYOND: u32 = 256;

/// What a hole may read, and what a limit kept it from reading.
///
/// Every hypothesis of the scope is read, however many there are (`lang.md`
/// 3.1): each is read once, the atoms are sorted into the classes of the
/// closure, and the search has its budget. The one limit here is the depth
/// of a path into a record. A goal not proved under it is not decided,
/// since a fact past it may be the one that proves the goal, so it is
/// written down for the error of the hole (LUS9002).
///
/// # Invariants
///
/// `notes` holds each sentence once, whichever local reached the limit that says
/// it: [`InScope::note`] is the only way a note is added.
#[derive(Clone, Debug, Default)]
pub struct InScope<'r> {
    /// The facts, in scope order.
    pub hypotheses: Vec<Hypothesis<'r>>,
    /// One sentence for each limit that was reached.
    pub notes: Vec<String>,
}

impl<'r> InScope<'r> {
    /// Writes down a limit, once. The same limit is reached by many locals of
    /// one scope and says the same thing each time.
    fn note(&mut self, said: String) {
        if !self.notes.contains(&said) {
            self.notes.push(said);
        }
    }
}

/// Everything in scope at a hole that a decision may read, before the goal
/// is known: every hypothesis, and apart from them the facts the checker
/// states of a token, which a goal reads or not by what it speaks of
/// (`lang.md` 4.6). [`ScopeRead::for_goal`] gives what one goal reads.
///
/// Nothing here depends on the goal, so one read serves every goal asked
/// in one scope. A stated fact is read the first time a goal reads it.
///
/// # Invariants
///
/// Nothing in it depends on the goal, so one read serves every goal asked in
/// the scope it was read in. `stated` is in scope order, and `spoken` keeps,
/// for each of the two kinds of stated fact a goal may leave out, how the
/// hypotheses of `first` speak of its names: it is worked out the first time a
/// goal asks and is the same for every goal after. A read is stale once a
/// local, a record a rebind opened, a token used, a definition in force or a
/// solution changes; `settled` says that no solution changes it, as far as
/// the locals it read go.
pub struct ScopeRead<'r> {
    /// The hypotheses that every goal reads, and the limits their reading
    /// met.
    first: InScope<'r>,
    /// Whether the type and the value of each local it read hold no
    /// unknown: a later solution changes nothing it read of them.
    settled: bool,
    /// Each local the checker states a fact of, in scope order.
    stated: Vec<Stated<'r>>,
    /// For each of the two kinds of stated fact a goal may leave out, how
    /// the hypotheses of `first` speak of what it speaks of, once asked.
    spoken: [Cell<Option<Spoke>>; 2],
}

/// A local whose type is a fact the checker states of a token, and what
/// reading it gives, once a goal read it.
struct Stated<'r> {
    at: usize,
    local: Local<'r>,
    /// Which entry of [`ScopeRead::spoken`] says whether a goal reads it.
    /// None for a fact of a value of the program, which every goal reads.
    slot: Option<usize>,
    read: RefCell<Option<InScope<'r>>>,
}

/// How the hypotheses of a scope speak of the names one stated fact speaks
/// of: one mentions one, or none does and the search read this many values
/// to say so (`lang.md` 4.6).
#[derive(Clone, Copy)]
enum Spoke {
    Mentions,
    Walked(u32),
}

impl<'r> ScopeRead<'r> {
    /// Reads the scope of a site.
    ///
    /// Nothing here reports: a local whose type cannot be read is passed
    /// over, as a local that says nothing about the goal is. A hole that
    /// then has too few facts is a counterexample and an error of its own
    /// (`lang.md` 3.1).
    ///
    /// # Cost
    ///
    /// Reads every local in scope at the site, once, so a site under `n` locals
    /// costs at least `n`. For each local it asks `is_goal_form` of its type,
    /// and then:
    ///
    /// - a proof moves under the binders of the metavariable: two
    ///   [`lus_core::quote::quote`] of the value and the type, one
    ///   [`lus_core::eval::eval`] of each in the environment of the site, and
    ///   two quotes again to write them, so four quotes of whole values for
    ///   each hypothesis; one kept with its local costs two quotes;
    /// - a record is read field by field along each path until a record of a
    ///   type former already on the path, with one projection and one `eval`
    ///   for each field, and there `could_hold_a_fact` looks at up to
    ///   `MAX_BEYOND` (256) more fields.
    ///
    /// The facts the checker states of a token are only gathered here; they are
    /// read when a goal asks, by [`ScopeRead::for_goal`]. Each local read, and
    /// each local a rebind put a field of it in, is walked once for an unknown
    /// in its type and its value ([`crate::tokens::holds_no_unknown`]), and
    /// looked up after.
    /// [`crate::equal_types::is_known`] walks the type of each record whose
    /// fields it keeps, so such a local costs a walk of its type besides.
    /// `crate::ctx::Ctx::read_scope` keeps one read and reuses it while nothing
    /// it read from changes, so a site is read again when the scope changed,
    /// not once for each hole.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::read_scope`, `crate::ctx::Ctx::read_again_is`.
    pub fn of(ctx: &mut Ctx<'_, 'r>, site: &HoleSite<'r>) -> ScopeRead<'r> {
        let mut found = InScope::default();
        let mut stated = Vec::new();
        let mut settled = true;
        let defs = crate::tokens::Defs::in_force(ctx);
        for at in 0..site.locals.len() {
            let Some(local) = site.locals.get(at).cloned() else {
                continue;
            };
            // A parameter of the `type` being read stands for this local, and a
            // hole there reads its facts through the parameter (`lang.md` 2.4).
            if ctx.is_stood_for(local.level) {
                continue;
            }
            // The equation of a branch whose body has the scrutinee as the
            // constructor says a value is itself, and decides nothing
            // (`lang.md` 3.1, "Hypotheses").
            if let Some(Anonymous::Refined(_)) = local.anonymous {
                continue;
            }
            // Any other local with no name is one the checker made, such as
            // the tuple of an operator or the scrutinee of a `match`, and
            // what it holds is in scope by other names already: it is not
            // read.
            if local.anonymous.is_none() && local.name == ctx.no_name() {
                continue;
            }
            settled = settled
                && crate::tokens::holds_no_unknown(ctx, at, &local)
                && rebound_hold_no_unknown(ctx, site, local.level);
            // A fact with no name is a hypothesis as a named one is, listed by
            // where it comes from (`lang.md` 3.1). It is read only when it is a
            // goal form: a record with no name has no path a reader could follow
            // to its fields.
            // What the checker states of a token is read after the rest, where
            // the scope speaks of what it speaks of.
            if let Some(Anonymous::Token(spoken)) = local.anonymous {
                // The tuple the call gave holds the same facts as its fields,
                // which are locals of their own.
                // The fact of two tokens that are apart is a function type,
                // which a value reads as it is: it is a hypothesis all the
                // same (`lang.md` 3.2).
                let apart =
                    spoken == Spoken::Value && matches!(ctx.force(&local.ty), Ok(Value::Pi(..)));
                if !apart && !crate::tokens::is_goal_form(ctx, at, &local, &defs) {
                    continue;
                }
                let slot = match spoken {
                    Spoken::Layout => Some(0),
                    Spoken::Part => Some(1),
                    Spoken::Value => None,
                };
                stated.push(Stated {
                    at,
                    local,
                    slot,
                    read: RefCell::new(None),
                });
                continue;
            }
            if let Some(origin) = local.anonymous {
                if !crate::tokens::is_goal_form(ctx, at, &local, &defs) {
                    // What a call used as a statement gives stays in scope, and
                    // each fact of it is a hypothesis (`lang.md` 2.7), listed
                    // by the call and the field.
                    if let Anonymous::Statement(loc) = origin
                        && fields_hold_a_fact(ctx, at, &local, &defs)
                    {
                        facts_of_a_statement(ctx, site, &mut found, &local, loc);
                    }
                    continue;
                }
                let Some((term, value)) = root_of(ctx, site, &local) else {
                    continue;
                };
                let text = origin_text(ctx, origin);
                let root = Root::of(true, at, &local, &defs);
                let at = (term, &value, &local.ty);
                gather(ctx, site, &mut found, at, text, root);
                continue;
            }
            let text = ctx.text_of(local.name);
            let is = crate::tokens::is_goal_form(ctx, at, &local, &defs);
            // A hypothesis kept with its local is written from what was kept,
            // and the value of the local is not read again for each hole.
            if is && let Some(hypothesis) = kept_hypothesis(ctx, site, &text, (at, &local, &defs)) {
                found.hypotheses.push(hypothesis);
                continue;
            }
            // So are the facts on the paths from a record, but for one a
            // rebind opened, whose fields are read through the locals they
            // were rebound to (`lang.md` 2.10).
            let places = site.binders.partition_point(|level| *level <= local.level);
            let keeps = !is && ctx.opened_record(local.level).is_none();
            if keeps && let Some(kept) = crate::tokens::kept_fields(ctx, at, &local, &defs, places)
            {
                debug_assert!(
                    !ctx.tried() || fields_again_are(ctx, site, (at, &local, &defs), &kept),
                    "what was kept of the fields of a local is not what the scope holds"
                );
                for (text, value, ty) in &kept.facts {
                    if let (Some(term), Some(ty)) = (
                        written_under(ctx, site, value),
                        written_under(ctx, site, ty),
                    ) {
                        found.hypotheses.push(Hypothesis {
                            text: text.clone(),
                            term,
                            ty,
                            kept: None,
                        });
                    }
                }
                for said in &kept.notes {
                    found.note(said.clone());
                }
                continue;
            }
            let Some((term, value)) = root_of(ctx, site, &local) else {
                continue;
            };
            let root = Root::of(is, at, &local, &defs);
            let at_value = (term, &value, &local.ty);
            if !keeps {
                gather(ctx, site, &mut found, at_value, text, root);
                continue;
            }
            let reads = ctx.cx().def_reads();
            let mut kept = Some((Vec::new(), Vec::new()));
            gather_into(ctx, site, &mut found, at_value, text, root, &mut kept);
            let through = ctx.cx().def_reads() != reads;
            let own = match &local.kind {
                LocalKind::Defined(value) => Some(*value),
                _ => None,
            };
            let known = crate::equal_types::is_known(ctx, &local.ty).unwrap_or(false)
                && own.is_none_or(|own| crate::equal_types::is_known(ctx, &own).unwrap_or(false));
            // A read that names a name the checker gave after the local
            // reads what that level holds here, which a later hole may hold
            // another local at: it is not kept (`lang.md` 4.2). The facts
            // stand under the binders of the hole, of which `places` are at
            // or below the local. Nor is a read that names an unknown, which
            // a later solution makes another read.
            let past =
                |ctx: &mut Ctx<'_, 'r>,
                 (facts, _): &(Vec<(String, Value<'r>, Value<'r>)>, Vec<String>)| {
                    let values: Vec<Value> = facts
                        .iter()
                        .flat_map(|(_, value, ty)| [*value, *ty])
                        .collect();
                    let open = values.iter().any(|value| {
                        ctx.quote(value).map_or(true, |term| {
                            lus_core::zonk::has_unsolved_meta(ctx.cx(), term).is_some()
                        })
                    });
                    open || crate::facts::levels_of(ctx, &values).map_or(true, |levels| {
                        levels.iter().any(|level| level.0 as usize >= places)
                    })
                };
            if let Some(kept) = kept
                .filter(|kept| !through && known && ctx.cx().work_left() > 0 && !past(ctx, kept))
            {
                crate::tokens::keep_fields(ctx, at, &local, &defs, places, kept);
            }
        }
        ScopeRead {
            first: found,
            settled,
            stated,
            spoken: [Cell::new(None), Cell::new(None)],
        }
    }

    /// Whether the type and the value of each local the read read hold no
    /// unknown.
    pub(crate) fn settled(&self) -> bool {
        self.settled
    }

    /// What a goal reads of the scope: the hypotheses, then each stated
    /// fact it reads, in scope order. The second answer says, for each of
    /// the two kinds of stated fact, whether the goal reads it: two goals
    /// that answer the same read the same hypotheses. A goal that is not
    /// known yet may mention anything, and reads them all.
    ///
    /// # Cost
    ///
    /// Clones the hypotheses every goal reads, so linear in them. For each
    /// stated fact it decides whether the goal reads it: `speaks_of` searches
    /// the goal and then the hypotheses with a budget of `MAX_MENTIONS` (4096)
    /// values, the hypotheses once for all goals (kept in `spoken`), and a
    /// stated fact is read, with [`ScopeRead::of`]'s own cost for one local,
    /// the first time a goal reads it and kept after.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::read_site`, `crate::ctx::Ctx::read_again_is`.
    pub fn for_goal(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        site: &HoleSite<'r>,
        goal: Option<&Value<'r>>,
    ) -> (InScope<'r>, [bool; 2]) {
        let mut found = self.first.clone();
        let mut reads: [Option<bool>; 2] = [None, None];
        let mut defs = None;
        for stated in &self.stated {
            let slot = stated
                .slot
                .and_then(|slot| self.spoken.get(slot).zip(Some(slot)));
            if let Some((spoken, slot)) = slot {
                let known = match reads.get(slot).copied().flatten() {
                    Some(known) => known,
                    None => {
                        let kind = match slot {
                            0 => Spoken::Layout,
                            _ => Spoken::Part,
                        };
                        let known = self.speaks(ctx, site, goal, spoken, kind);
                        if let Some(kept) = reads.get_mut(slot) {
                            *kept = Some(known);
                        }
                        known
                    }
                };
                if !known {
                    continue;
                }
            }
            if stated.read.borrow().is_none() {
                let defs = defs.get_or_insert_with(|| crate::tokens::Defs::in_force(ctx));
                let mut read = InScope::default();
                if let Some((term, value)) = root_of(ctx, site, &stated.local) {
                    let text = ctx.text_of(stated.local.name);
                    let root = Root::of(true, stated.at, &stated.local, defs);
                    let at = (term, &value, &stated.local.ty);
                    gather(ctx, site, &mut read, at, text, root);
                }
                stated.read.replace(Some(read));
            }
            if let Some(read) = stated.read.borrow().as_ref() {
                found.hypotheses.extend(read.hypotheses.iter().cloned());
                for said in &read.notes {
                    found.note(said.clone());
                }
            }
        }
        (found, reads.map(|read| read.unwrap_or(true)))
    }

    /// Whether the goal, or one of the hypotheses every goal reads,
    /// mentions one of the names that a fact the checker states of a token
    /// speaks of (`lang.md` 4.6). Where none does, the fact shares no
    /// unknown with the goal and the other hypotheses, so it decides
    /// nothing and is not read.
    ///
    /// The goal and the hypotheses are searched with one budget, the goal
    /// first, and a search the budget cuts short counts as one that found a
    /// mention. What the hypotheses give is the same for every goal: it is
    /// kept, with how many values were read when none mentions one, and the
    /// budget the goal left says whether that search was cut short.
    fn speaks(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        site: &HoleSite<'r>,
        goal: Option<&Value<'r>>,
        spoken: &Cell<Option<Spoke>>,
        kind: Spoken,
    ) -> bool {
        let Some(goal) = goal else {
            return true;
        };
        let names = crate::facts::Declared::spoken_of(ctx.cx(), kind);
        let types = crate::facts::Declared::types_spoken_of(ctx.cx(), kind);
        let mut left = MAX_MENTIONS;
        if speaks_of(ctx.cx(), goal, &names, &types, &mut left, 0).unwrap_or(true) {
            return true;
        }
        let read = match spoken.get() {
            Some(read) => read,
            None => {
                let read = self.hypotheses_speak(ctx, site, &names, &types);
                spoken.set(Some(read));
                read
            }
        };
        match read {
            Spoke::Mentions => true,
            Spoke::Walked(walked) => walked > left,
        }
    }

    /// How the hypotheses every goal reads speak of some names, searched
    /// with the whole budget.
    fn hypotheses_speak(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        site: &HoleSite<'r>,
        names: &[GlobalId],
        types: &[TypeConId],
    ) -> Spoke {
        let mut left = MAX_MENTIONS;
        for hypothesis in &self.first.hypotheses {
            let Some(ty) = value_of(ctx.cx(), site.arity, hypothesis.ty) else {
                return Spoke::Mentions;
            };
            if speaks_of(ctx.cx(), &ty, names, types, &mut left, 0).unwrap_or(true) {
                return Spoke::Mentions;
            }
        }
        Spoke::Walked(MAX_MENTIONS.saturating_sub(left))
    }
}

/// Where a value that is gathered stands: how many fields deep, and, for a
/// local itself, whether its type is a goal form and which local it is.
#[derive(Clone)]
struct Root<'a, 'r> {
    /// The records the path went through, outermost first, each by its
    /// type former and its type: a record of one of them met again holds
    /// itself, and its fields are not read (`lang.md` 3.1).
    formers: Vec<(TypeConId, Value<'r>)>,
    is: Option<bool>,
    local: Option<(usize, &'a Local<'r>, &'a crate::tokens::Defs)>,
}

impl<'a, 'r> Root<'a, 'r> {
    /// A local of the scope, at its place.
    fn of(
        is: bool,
        at: usize,
        local: &'a Local<'r>,
        defs: &'a crate::tokens::Defs,
    ) -> Root<'a, 'r> {
        Root {
            formers: Vec::new(),
            is: Some(is),
            local: Some((at, local, defs)),
        }
    }

    /// A field, under the records of these type formers.
    fn field(formers: Vec<(TypeConId, Value<'r>)>) -> Root<'a, 'r> {
        Root {
            formers,
            is: None,
            local: None,
        }
    }
}

/// How many values one search for a name reads. A scope that takes more is
/// read as one that mentions the name.
const MAX_MENTIONS: u32 = 4096;

/// Whether a value mentions one of `names` or of the types `types`, read
/// through what is applied and through the definitions it unfolds. A value
/// that is not read whole counts as one that does.
fn speaks_of<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    names: &[GlobalId],
    types: &[TypeConId],
    left: &mut u32,
    rec: u32,
) -> Result<bool, CoreError> {
    if *left == 0 || rec >= 64 {
        return Ok(true);
    }
    // A call whose rule waits is read as what the rule gives, the value the
    // call was made as when its rule fired at once. A rule that cannot be
    // tried here leaves the call as it is.
    if let Ok(Some(ruled)) = lus_core::eval::waiting_rule_value(cx, value, 0) {
        return speaks_of(cx, &ruled, names, types, left, rec);
    }
    *left -= 1;
    let next = rec.saturating_add(1);
    let in_spine = |spine: &[Elim<'r>], left: &mut u32| -> Result<bool, CoreError> {
        for elim in spine {
            if let Elim::App(args) = elim {
                for arg in args.iter() {
                    if speaks_of(cx, arg, names, types, left, next)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    };
    Ok(match value {
        Value::Unfold(UnfoldHead::Global(id, ..), spine, body) => {
            names.contains(id)
                || in_spine(spine, left)?
                || speaks_of(cx, &body.get(cx, 0)?, names, types, left, next)?
        }
        Value::Unfold(_, spine, body) => {
            in_spine(spine, left)? || speaks_of(cx, &body.get(cx, 0)?, names, types, left, next)?
        }
        Value::Rigid(Head::Global(id, ..), spine) => names.contains(id) || in_spine(spine, left)?,
        Value::Rigid(_, spine) => in_spine(spine, left)?,
        // An unknown may be solved with anything.
        Value::Flex(..) => match force_at_with(cx, *value, 0, Unfolding::No)? {
            Value::Flex(..) => true,
            solved => speaks_of(cx, &solved, names, types, left, next)?,
        },
        Value::TypeCon(id, ..) if types.contains(id) => true,
        Value::TypeCon(_, list, ..) | Value::Ctor(_, list, ..) | Value::Tuple(_, list) => {
            for one in list.iter() {
                if speaks_of(cx, one, names, types, left, next)? {
                    return Ok(true);
                }
            }
            false
        }
        Value::Array(parts) => {
            speaks_of(cx, &parts.0, names, types, left, next)?
                || speaks_of(cx, &parts.1, names, types, left, next)?
        }
        Value::Nat(_) | Value::Integer(..) | Value::Str(_) | Value::Sort(..) => false,
        // A function type or a function is read where it is applied.
        Value::Pi(..) | Value::Lam(..) | Value::TupleTy(..) => false,
    })
}

/// Whether a field of what a statement left in scope is a fact: with none,
/// [`facts_of_a_statement`] finds nothing.
fn fields_hold_a_fact<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: usize,
    local: &Local<'r>,
    defs: &crate::tokens::Defs,
) -> bool {
    let value = match &local.kind {
        LocalKind::Bound => Value::var(local.level),
        LocalKind::Defined(value) => *value,
        _ => return true,
    };
    crate::tokens::holds_a_fact(ctx, at, local, defs, &value, &mut |ctx| {
        let Ok(forced) = ctx.force(&local.ty) else {
            return false;
        };
        let Ok(Some(fields)) = fields_of(ctx, &forced, &value) else {
            return false;
        };
        fields
            .iter()
            .any(|field| decides_a_hole(ctx.cx(), &field.ty, 0).is_some())
    })
}

/// The facts among the fields of what a statement left in scope with no
/// name: each field of a goal form is a hypothesis, named by the statement.
fn facts_of_a_statement<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    out: &mut InScope<'r>,
    local: &Local<'r>,
    at: Loc,
) {
    let Some((term, value)) = root_of(ctx, site, local) else {
        return;
    };
    let Ok(forced) = ctx.force(&local.ty) else {
        return;
    };
    let Ok(Some(fields)) = fields_of(ctx, &forced, &value) else {
        return;
    };
    for field in fields {
        if decides_a_hole(ctx.cx(), &field.ty, 0).is_none() {
            continue;
        }
        let Some((term, field_ty)) = field_place(ctx, site, term, &value, &field) else {
            continue;
        };
        let Ok(field_value) = ctx.eval(term) else {
            continue;
        };
        let text = origin_text(
            ctx,
            Anonymous::Operator {
                field: field.name,
                at,
            },
        );
        gather(
            ctx,
            site,
            out,
            (term, &field_value, &field_ty),
            text,
            Root::field(Vec::new()),
        );
    }
}

/// Whether the locals that a rebind put the fields of the record at `level`
/// in, and those that the fields of theirs were put in, hold no unknown: a
/// path from the record reads them in place of its fields (`lang.md` 2.10).
fn rebound_hold_no_unknown<'r>(ctx: &mut Ctx<'_, 'r>, site: &HoleSite<'r>, level: Lvl) -> bool {
    let Some(opened) = ctx.opened_record(level).cloned() else {
        return true;
    };
    let mut todo = vec![opened];
    while let Some(opened) = todo.pop() {
        for field in opened.fields {
            match field {
                OpenedField::Original => {}
                OpenedField::Nested(inner) => todo.push(inner),
                OpenedField::Rebound(level) => {
                    let place = site
                        .locals
                        .iter()
                        .enumerate()
                        .rev()
                        .find(|(_, local)| local.kind.binds() && local.level == level);
                    let Some((at, local)) = place else {
                        return false;
                    };
                    if !crate::tokens::holds_no_unknown(ctx, at, local) {
                        return false;
                    }
                    if let Some(inner) = ctx.opened_record(level).cloned() {
                        todo.push(inner);
                    }
                }
            }
        }
    }
    true
}

/// The term and the value of a local as a path stands on it. A local that
/// binds nothing of the term, such as the self name of a tuple type, has
/// none.
fn root_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    local: &Local<'r>,
) -> Option<(TermId, Value<'r>)> {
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
            let value = *value;
            let term = quote(ctx.cx_mut(), site.depth, &value, QuoteMode::Folded).ok()?;
            Some((term, value))
        }
        LocalKind::SelfFunction(SelfFunction::Definition(_) | SelfFunction::Type(..))
        | LocalKind::FromModule(_) => None,
    }
}

/// One value of the scope: the fact itself when its type is a goal form, and
/// the fields of a record otherwise (`lang.md` 2.10).
fn gather<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    out: &mut InScope<'r>,
    at: (TermId, &Value<'r>, &Value<'r>),
    text: String,
    root: Root<'_, 'r>,
) {
    gather_into(ctx, site, out, at, text, root, &mut None);
}

/// The facts on the paths from a value as [`gather`] reads them, with, in
/// `kept`, each one under the binders of the metavariable and each limit
/// the reading met, for a reading that is kept with its local.
type Collected<'r> = (Vec<(String, Value<'r>, Value<'r>)>, Vec<String>);

/// [`gather`], which also collects what it reads into `kept` when there is
/// one.
fn gather_into<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    out: &mut InScope<'r>,
    at: (TermId, &Value<'r>, &Value<'r>),
    text: String,
    root: Root<'_, 'r>,
    kept: &mut Option<Collected<'r>>,
) {
    let Root {
        mut formers,
        is,
        local,
    } = root;
    let (term, value, ty) = at;
    if is.unwrap_or_else(|| decides_a_hole(ctx.cx(), ty, 0).is_some()) {
        // A proof holds no field a hole would read, so this is the leaf.
        if let Some((facts, _)) = kept.as_mut().filter(|_| local.is_none()) {
            let (Some(value), Some(ty)) =
                (moved_under(ctx, site, value), moved_under(ctx, site, ty))
            else {
                return;
            };
            if let (Some(term), Some(ty_term)) = (
                written_under(ctx, site, &value),
                written_under(ctx, site, &ty),
            ) {
                out.hypotheses.push(Hypothesis {
                    text: text.clone(),
                    term,
                    ty: ty_term,
                    kept: None,
                });
            }
            facts.push((text, value, ty));
            return;
        }
        if let Some(hypothesis) = moved(ctx, site, text, (value, ty), local) {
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
    // At the very type of a record on the path, its fields say again what
    // that record's fields said: nothing is cut. A record met again under
    // itself at other indices is read on, up to `MAX_SELF` times, since
    // indices that never come back would make the path endless: past that
    // its fields are not read, and a note says so where a fact could stand
    // there.
    let record = match &forced {
        Value::TypeCon(id, ..) => Some(*id),
        _ => None,
    };
    let mut met = 0;
    if let Some(id) = record {
        for (former, ty) in &formers {
            if *former != id {
                continue;
            }
            met += 1;
            if crate::call::converts_as_is(ctx, ty, &forced).unwrap_or(false) {
                return;
            }
        }
    }
    if met >= crate::path::MAX_SELF {
        let mut left = MAX_BEYOND;
        let mut path: Vec<TypeConId> = formers.iter().map(|(former, _)| *former).collect();
        if could_hold_a_fact(ctx, site, (term, value), fields, &mut path, &mut left) {
            let said = format!(
                "the fields of `{text}` were not read: its type former is met \
                 {} times on the path, at other indices",
                crate::path::MAX_SELF
            );
            if let Some((_, notes)) = kept.as_mut() {
                notes.push(said.clone());
            }
            out.note(said);
        }
        return;
    }
    formers.extend(record.map(|id| (id, forced)));
    for field in fields {
        let Some((term, field_ty)) = field_place(ctx, site, term, value, &field) else {
            continue;
        };
        let Ok(field_value) = ctx.eval(term) else {
            continue;
        };
        let name = ctx.text_of(field.name);
        gather_into(
            ctx,
            site,
            out,
            (term, &field_value, &field_ty),
            format!("{text}.{name}"),
            Root::field(formers.clone()),
            kept,
        );
    }
}

/// Whether one of the fields of a record that holds itself on the path could
/// hold a hypothesis: a field of a goal form, or a record whose fields
/// could. Only then did the limit keep anything from the hole (`lang.md`
/// 3.1). A record met again under itself, at whatever indices, could hold
/// one, and so could what is past [`MAX_BEYOND`] fields: an answer that is
/// not known is a limit, never a refutation.
fn could_hold_a_fact<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    at: (TermId, &Value<'r>),
    fields: Vec<Field<'r>>,
    path: &mut Vec<TypeConId>,
    left: &mut u32,
) -> bool {
    let (base, base_value) = at;
    for field in fields {
        let Some(after) = left.checked_sub(1) else {
            return true;
        };
        *left = after;
        let Some((term, field_ty)) = field_place(ctx, site, base, base_value, &field) else {
            continue;
        };
        if decides_a_hole(ctx.cx(), &field_ty, 0).is_some() {
            return true;
        }
        let Ok(forced) = ctx.force(&field_ty) else {
            continue;
        };
        let Ok(field_value) = ctx.eval(term) else {
            continue;
        };
        let Ok(Some(inner)) = fields_of(ctx, &forced, &field_value) else {
            continue;
        };
        let record = match &forced {
            Value::TypeCon(id, ..) => Some(*id),
            _ => None,
        };
        if let Some(id) = record {
            if path.contains(&id) {
                return true;
            }
            path.push(id);
        }
        let holds = could_hold_a_fact(ctx, site, (term, &field_value), inner, path, left);
        if record.is_some() {
            path.pop();
        }
        if holds {
            return true;
        }
    }
    false
}

/// Where one field stands and what its type is: the local a rebind put it in,
/// or the projection itself (`lang.md` 2.10).
fn field_place<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    base: TermId,
    base_value: &Value<'r>,
    field: &Field<'r>,
) -> Option<(TermId, Value<'r>)> {
    match crate::opened::read_field(ctx, site.origin, base, base_value, (field, None)) {
        Ok(Some(found)) => Some(found),
        Ok(None) => {
            // The base of a hypothesis is a local or a path on one, so the
            // projection needs no binding in front of it.
            let term = ctx.add(Term::Proj(base, field.number, field.name), site.origin);
            Some((term, field.ty))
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
fn moved<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    text: String,
    (value, ty): (&Value<'r>, &Value<'r>),
    local: Option<(usize, &Local<'r>, &crate::tokens::Defs)>,
) -> Option<Hypothesis<'r>> {
    let Some((at, local, defs)) = local else {
        let term = onto_the_binders(ctx, site, value)?;
        let ty = onto_the_binders(ctx, site, ty)?;
        return Some(Hypothesis {
            text,
            term,
            ty,
            kept: None,
        });
    };
    // A local that is a hypothesis is moved once: the binders before it are
    // the same for every hole it is in scope of, so the two values stand
    // under the binders of each, and are kept with the local.
    let places = site.binders.partition_point(|level| *level <= local.level);
    if let Some(kept) = crate::tokens::kept_fact(ctx, at, local, defs, places) {
        let term = written_under(ctx, site, &kept.value)?;
        let ty_term = written_under(ctx, site, &kept.ty)?;
        debug_assert!(
            !ctx.tried() || same_terms(ctx, site, (value, ty), (term, ty_term)),
            "what was kept of a hypothesis is not what the scope holds"
        );
        return Some(Hypothesis {
            text,
            term,
            ty: ty_term,
            kept: Some(kept),
        });
    }
    let reads = ctx.cx().def_reads();
    let moved_value = moved_under(ctx, site, value)?;
    let moved_ty = moved_under(ctx, site, ty)?;
    // What a branch says of a variable was read into the values: they are
    // not the ones another hole reads.
    let through = ctx.cx().def_reads() != reads;
    let term = written_under(ctx, site, &moved_value)?;
    let ty = written_under(ctx, site, &moved_ty)?;
    // An unknown the fact names may be solved after this hole, and a read
    // then computes what its solution makes of the fact, where what was kept
    // would still name the call the unknown stood in: it is not kept.
    let open = lus_core::zonk::has_unsolved_meta(ctx.cx(), term).is_some()
        || lus_core::zonk::has_unsolved_meta(ctx.cx(), ty).is_some();
    let kept = match through || open || ctx.cx().work_left() == 0 {
        true => None,
        false => crate::tokens::keep_fact(ctx, at, local, defs, places, (moved_value, moved_ty)),
    };
    Some(Hypothesis {
        text,
        term,
        ty,
        kept,
    })
}

/// The hypothesis a local is, written from what was kept with it under the
/// binders of this hole: [`moved`] with no read of the value of the local.
fn kept_hypothesis<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    text: &str,
    (at, local, defs): (usize, &Local<'r>, &crate::tokens::Defs),
) -> Option<Hypothesis<'r>> {
    let places = site.binders.partition_point(|level| *level <= local.level);
    let kept = crate::tokens::kept_fact(ctx, at, local, defs, places)?;
    let term = written_under(ctx, site, &kept.value)?;
    let ty = written_under(ctx, site, &kept.ty)?;
    debug_assert!(
        !ctx.tried() || {
            let left = ctx.cx().work_left();
            let mark = ctx.cx().store().mark();
            let same = root_of(ctx, site, local)
                .is_none_or(|(_, value)| same_terms(ctx, site, (&value, &local.ty), (term, ty)));
            ctx.cx().set_work(left);
            ctx.cx_mut().store_mut().rewind(mark);
            same
        },
        "what was kept of a hypothesis is not what the scope holds"
    );
    Some(Hypothesis {
        text: text.to_string(),
        term,
        ty,
        kept: Some(kept),
    })
}

/// Whether reading the paths from a local again gives the facts and the
/// limits that were kept of them, as printed. The read is not counted as
/// work of the definition, and the terms it writes are taken back.
fn fields_again_are<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    (at, local, defs): (usize, &Local<'r>, &crate::tokens::Defs),
    kept: &crate::tokens::FieldsKept<'r>,
) -> bool {
    let left = ctx.cx().work_left();
    let mark = ctx.cx().store().mark();
    let mut now = InScope::default();
    let mut read = Some((Vec::new(), Vec::new()));
    // What was kept names no name the checker gave after it, so the scope
    // is read again with every value written out (`lang.md` 4.2).
    ctx.cx().names_off();
    if let Some((term, value)) = root_of(ctx, site, local) {
        let text = ctx.text_of(local.name);
        let root = Root::of(false, at, local, defs);
        gather_into(
            ctx,
            site,
            &mut now,
            (term, &value, &local.ty),
            text,
            root,
            &mut read,
        );
    }
    ctx.cx().names_back_on();
    let cut = ctx.cx().work_left() == 0;
    let names = |name: Name| name.0.to_string();
    let text = |ctx: &mut Ctx<'_, 'r>, value: &Value<'r>| {
        written_under(ctx, site, value).map(|term| {
            lus_core::print::print_term(ctx.cx().store(), ctx.cx().signature(), &names, term)
        })
    };
    let (facts, notes) = read.unwrap_or_default();
    let mut same = notes == kept.notes && facts.len() == kept.facts.len();
    for ((one, value, ty), (other, was, was_ty)) in facts.iter().zip(&kept.facts) {
        same &= one == other
            && text(ctx, value) == text(ctx, was)
            && text(ctx, ty) == text(ctx, was_ty);
    }
    ctx.cx().set_work(left);
    ctx.cx_mut().store_mut().rewind(mark);
    cut || same
}

/// Whether moving a proof and its type again gives the terms that the kept
/// values gave. The read is not counted as work of the definition, and the
/// terms it writes are taken back.
///
/// A read that writes a name is not kept, so the kept values name none. A
/// name given after them may stand for a part of the proof or the type, and
/// a read with names would write that name where the kept values write the
/// index out. Both are the same hypothesis, since every reader reads the name
/// as the index it stands for (`lang.md` 4.2). So the values are moved again
/// with every value written out, as [`fields_again_are`] reads the fields.
fn same_terms<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    (value, ty): (&Value<'r>, &Value<'r>),
    (term, ty_term): (TermId, TermId),
) -> bool {
    let left = ctx.cx().work_left();
    let mark = ctx.cx().store().mark();
    ctx.cx().names_off();
    let now = (
        written_as_kept(ctx, site, value),
        written_as_kept(ctx, site, ty),
    );
    ctx.cx().names_back_on();
    ctx.cx().set_work(left);
    let names = |name: Name| name.0.to_string();
    let text = |term: TermId| {
        lus_core::print::print_term(ctx.cx().store(), ctx.cx().signature(), &names, term)
    };
    let same = match now {
        (Some(now), Some(now_ty)) => text(now) == text(term) && text(now_ty) == text(ty_term),
        // A read the limit of work cuts short says nothing.
        _ => true,
    };
    ctx.cx_mut().store_mut().rewind(mark);
    same
}

/// A value of the scope of the hole, as a term of the binders of its
/// metavariable. The environment of the site gives each local a binder of
/// the metavariable, or a level no index reaches, so the value is written
/// once with each variable put on its binder. No term written so is kept
/// for another hole: what is kept is a value, and each hole writes it
/// again as [`written_as_kept`] does.
///
/// # Cost
///
/// One [`lus_core::quote::quote_onto`] of the value onto the environment of
/// the site: the size of the value as it is written.
fn onto_the_binders<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    value: &Value<'r>,
) -> Option<TermId> {
    let here = site.depth;
    let env = &site.env;
    let onto = |level: Lvl| match env.lookup(level.to_index(here)?) {
        Some(Value::Rigid(Head::Var(place), spine)) if spine.is_empty() => Some(*place),
        _ => None,
    };
    quote_onto(
        ctx.cx_mut(),
        here,
        value,
        QuoteMode::Folded,
        site.arity,
        &onto,
    )
    .ok()
}

/// A value of the scope of the hole, as a term of the binders of its
/// metavariable, written as a value kept for it is: read under those
/// binders, then written.
fn written_as_kept<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    value: &Value<'r>,
) -> Option<TermId> {
    let moved = moved_under(ctx, site, value)?;
    written_under(ctx, site, &moved)
}

/// A value of the scope of the hole, as a value of the binders of its
/// metavariable.
fn moved_under<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    value: &Value<'r>,
) -> Option<Value<'r>> {
    let here = site.depth;
    let written = quote(ctx.cx_mut(), here, value, QuoteMode::Folded).ok()?;
    lus_core::eval::eval(ctx.cx(), &site.env, written).ok()
}

/// A value of the binders of the metavariable of the hole, as a term of
/// them.
///
/// The binders are numbered from zero, and so are the locals a branch
/// defined. Under those definitions a binder, or a variable a function in
/// the value opens past them, would read as the local of the same number
/// and take its value: `function (e) { pow2(e) }` opened where a branch
/// defined that local as `0` would be written `function (e) { 1 }`. So the
/// value is written with no definition in force (`lang.md` 2.6).
fn written_under<'r>(
    ctx: &mut Ctx<'_, 'r>,
    site: &HoleSite<'r>,
    moved: &Value<'r>,
) -> Option<TermId> {
    let defs = ctx.cx_mut().swap_defs_only(SavedDefs::default());
    let written = quote(ctx.cx_mut(), site.arity, moved, QuoteMode::Folded);
    ctx.cx_mut().swap_defs(defs);
    written.ok()
}

/// The value of a term of the binders of a metavariable, in a scope that
/// stands under those binders and sometimes under more. A value names its
/// binders by level, so one read here stands at any greater depth.
///
/// # Cost
///
/// One [`lus_core::eval::eval`] of the term in [`fresh_env`] of the arity, so
/// the cost of that evaluation; the environment is shared, not built.
///
/// # Called by
///
/// `crate::holes::Decide::read_hypotheses`, `crate::holes::closing`,
/// `crate::holes::equal_pairs`, [`crate::hypotheses::refinements`].
pub(crate) fn value_of<'r>(cx: &Cx<'r>, arity: Lvl, term: TermId) -> Option<Value<'r>> {
    lus_core::eval::eval(cx, &fresh_env(cx, arity), term).ok()
}

/// An environment of one fresh variable for each of `count` binders.
///
/// Every hypothesis of a hole is read under one, so it is made once for each
/// depth and shared: the environment of `count` binders is the one of
/// `count - 1` with one more variable, and an `Env` is a persistent list
/// whose pushes share what was there.
///
/// # Cost
///
/// The first call that asks for `count` binders pushes the variables the thread
/// has not made yet; every other call clones a shared list, constant time.
///
/// # Invariants
///
/// The environments are kept for the life of the thread and are never changed:
/// the one of `count` binders is the one of `count - 1` with one variable
/// pushed.
///
/// # Called by
///
/// [`crate::hypotheses::value_of`], `crate::holes::Decide::prepared_scope`,
/// `crate::holes::parts_of_goal`, `crate::holes::unfolding_env`.
pub(crate) fn fresh_env<'r>(cx: &Cx<'r>, count: Lvl) -> Env<'r> {
    cx.metas().fresh_env(cx.region(), count)
}

/// What a `match` branch says each binder of the metavariable is
/// (`lang.md` 2.6), read under those binders.
///
/// A branch refines its scrutinee by defining the variable it stands on, at
/// the level that variable has in the scope of the source. The goal is read
/// under the binders of the metavariable, which number them again, so the
/// refinements are moved with them. One that cannot be moved is dropped: the
/// goal is then decided without it and fails with a counterexample.
///
/// # Cost
///
/// For each binder of the site that a branch defined, one clone of the
/// definition, one move under the binders (a [`lus_core::quote::quote`], an
/// [`lus_core::eval::eval`] and a second quote) and one [`value_of`]. Linear in
/// the binders of the site and the size of their definitions; none for a binder
/// no branch defined, which costs a lookup. A name moved under the same
/// binders before it for an earlier site is taken as it was moved then
/// ([`crate::ctx::Ctx::moved_names`]), so a name costs its move once in a block.
///
/// # Called by
///
/// `crate::ctx::Ctx::read_scope`, `crate::ctx::Ctx::ask_once`,
/// `crate::ctx::Ctx::read_again_is`.
pub fn refinements<'r>(ctx: &mut Ctx<'_, 'r>, site: &HoleSite<'r>) -> Vec<(Lvl, Value<'r>)> {
    let mut found = Vec::new();
    // The binders before each one, as one number: a name moved under the
    // same binders before it is the same value.
    let mut before: u64 = 0;
    for (at, level) in site.binders.iter().enumerate() {
        let below = before;
        before = before.rotate_left(5).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ u64::from(level.0);
        // A name is the definition of its binder too: one step, written
        // over the names before it and never with itself, so a hole reads
        // a long index as a name and its one equation (`lang.md` 3.1, 4.2).
        let (value, named) = match ctx.cx().def(*level).cloned() {
            Some(value) => (value, false),
            None => match ctx.cx().name_of(*level).cloned() {
                Some(value) => (value, true),
                None => continue,
            },
        };
        let key = ctx
            .local_at(*level)
            .map(|local| (*level, local.pushed(), at, below));
        if let Some(moved) = key
            .filter(|_| named)
            .and_then(|key| ctx.moved_names.get(&key).cloned())
        {
            found.push((Lvl(u32::try_from(at).unwrap_or(u32::MAX)), moved));
            continue;
        }
        let was = ctx.cx().hide_name(named.then_some(*level));
        let term = onto_the_binders(ctx, site, &value);
        ctx.cx().hide_name(was);
        let Some(term) = term else {
            continue;
        };
        let Some(moved) = value_of(ctx.cx(), site.arity, term) else {
            continue;
        };
        if let Some(key) = key.filter(|_| named) {
            ctx.moved_names.insert(key, moved);
        }
        found.push((Lvl(u32::try_from(at).unwrap_or(u32::MAX)), moved));
    }
    found
}
