//! What the search keeps of the scope between two requests (`lang.md` 4.6).
//!
//! A request reads the tokens under each local in scope: the local, and the
//! fields of the record it holds, at any depth. Reading them evaluates the
//! type of every field. A local never changes, so what was read under it is
//! kept with it and read once.
//!
//! What is kept is in the local itself. A copy of the scope carries what was
//! kept when the copy was made and nothing read later, so going back to a
//! checkpoint forgets what was read after it, and leaving a scope drops what
//! was read of its locals.
//!
//! Three things could change what a second read finds, and each is checked:
//!
//! - An unknown that is solved. Only a local whose type and value mention
//!   no unsolved unknown is kept so.
//! - A solution that is taken back. What is kept says how many were taken
//!   back when it was read, and is read again when the count moved.
//! - What a branch says of a variable. The type and the value of a local
//!   mention no variable past it, so what is kept says which definition at
//!   or below the level of the local was the innermost one, and is read
//!   again under any other. A definition that the read went through names
//!   variables past the local, the fields of a pattern, and may hold an
//!   unknown: a read that went through one is not kept so.
//!
//! A read that is not kept so, one through a definition or of a type or a
//! value that holds an unknown, is kept with what it stood on: the
//! definitions in force, the solutions and the store, each by a stamp that
//! moves when it changes. It is read again once one moved. A read that made
//! an unknown or changed a solution or the store is not kept.
//!
//! Whether the type of a local is a goal form (`lang.md` 3.1) is kept the
//! same way: each hole asks it of each local in scope. So is the hypothesis
//! such a local is, under the binders of the hole, and the hypotheses the
//! fields of a record hold. Its values may hold an
//! unknown: a value stands for whatever the unknown is solved to.
//!
//! A request then looks at the tokens that are not used and whose type
//! former may be the one it asks. Which uses cover a token is looked up by
//! the local the token starts at.

use std::collections::BTreeMap;
use std::rc::Rc;

use lus_core::ids::Lvl;
use lus_core::value::Value;

use super::{Candidate, Former, Scan, Whole, held_of_local, may_answer, path_of_value, walk};
use crate::ctx::{Ctx, Local, LocalKind, TokenUse};
use crate::error::Elab;
use crate::holes::decides_a_hole;

/// The tokens under one local, as one read of it found them.
///
/// # Invariants
///
/// Holds what one read of one local found, with no use noted, and is valid only
/// where `under`, or `exactly` when the read stood on more than the local, still
/// holds: the read is made again when it does not.
pub(crate) struct Walked {
    /// The tokens, with no use noted.
    candidates: Vec<Candidate>,
    /// The tokens that no path goes into.
    wholes: Vec<Whole>,
    /// Whether the read stopped at the depth the search reads.
    cut: bool,
    /// Under what it was read.
    under: Under,
    /// For a read that stood on more than the local, what it stood on.
    exactly: Option<Exactly>,
}

impl Walked {
    /// Whether a read now finds what this one found.
    fn holds(&self, ctx: &Ctx, now: Under) -> bool {
        match self.exactly {
            Some(exactly) => exactly == Exactly::now(ctx),
            None => self.under == now,
        }
    }
}

/// What a read of a local that stood on more than the local stood on: the
/// stack of definitions in force, and how many times a solution and a node
/// of the store changed. A second read where none of the three moved finds
/// the same.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Exactly {
    defs: Option<lus_core::eval::DefStamp>,
    solutions: u64,
    store: u64,
}

impl Exactly {
    fn now(ctx: &Ctx) -> Exactly {
        Exactly {
            defs: ctx.cx().innermost_def(),
            solutions: ctx.cx().metas().changes(),
            store: ctx.cx().store().rewrites(),
        }
    }
}

/// What a read of a local stands under: a second read under the same finds
/// the same.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Under {
    /// The number of the innermost local definition at or below the level of
    /// the local.
    rests_on: Option<u64>,
    /// How many solutions had been taken back.
    taken_back: u64,
}

impl Under {
    /// What a read of a local at this level stands under.
    fn at(ctx: &Ctx, defs: &Defs, level: Lvl) -> Under {
        Under {
            rests_on: defs.at_or_below(level),
            taken_back: ctx.cx().metas().taken_back(),
        }
    }
}

/// What the search kept of one local: what it holds for a request for a
/// token, and what it holds for a fact that the search reads.
///
/// # Invariants
///
/// Each slot belongs to the local it is stored in, and carries the stamp it was
/// read under. A slot is used only where its stamp holds, and a copy of the
/// scope carries what was kept when the copy was made and nothing read after.
#[derive(Clone, Default)]
pub(crate) struct Kept {
    tokens: Option<Rc<Walked>>,
    facts: Option<Rc<Walked>>,
    /// Whether its type is a goal form (`lang.md` 3.1), which each hole
    /// asks of each local in scope.
    goal: Option<GoalRead>,
    /// Whether a field of the record it holds is a fact, which each hole
    /// asks of what each statement left in scope.
    field: Option<GoalRead>,
    /// The hypothesis it is, under the binders of a hole.
    fact: Option<Rc<FactKept>>,
    /// The hypotheses on the paths from it, under the binders of a hole.
    fields: Option<Rc<FieldsKept>>,
}

/// A local that is a hypothesis (`lang.md` 3.1), as a hole reads it: its
/// proof and its type under the binders of the unknown of the hole. A value
/// names those binders by level, and the binders before a local are the
/// same ones for every hole the local is in scope of, so the two values
/// stand under the binders of each of those holes.
///
/// # Invariants
///
/// `value` and `ty` stand under the binders of a hole, `places` of which are at
/// or below the local; they are used only for a hole with that many, and only
/// where `under` still holds.
pub(crate) struct FactKept {
    /// Which local of the run it is ([`Local::pushed`]).
    pub local: u64,
    /// Its proof.
    pub value: Value,
    /// What it proves.
    pub ty: Value,
    /// How many binders of the unknown stand at or below the local. Two
    /// ways of closing a scope count them differently.
    places: usize,
    /// Under what it was read.
    under: Under,
}

/// The hypotheses on the paths from a local that is no goal form, as a
/// hole reads them (`lang.md` 2.10): the text of each, its proof and its
/// type under the binders of the hole, and the limits the reading met. As
/// for [`FactKept`], the binders before the local are the same for every
/// hole it is in scope of.
///
/// # Invariants
///
/// As [`FactKept`]: the facts and the notes were read under `places` binders at
/// or below the local, and hold only where `under` does.
pub(crate) struct FieldsKept {
    pub facts: Vec<(String, Value, Value)>,
    pub notes: Vec<String>,
    places: usize,
    under: Under,
}

/// An answer about the type of a local, as one read of it found.
#[derive(Clone, Copy)]
struct GoalRead {
    is: bool,
    /// Under what it was read.
    under: Under,
}

impl std::fmt::Debug for Kept {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str("Kept")
    }
}

impl Kept {
    fn of(&self, fact: bool) -> Option<&Rc<Walked>> {
        match fact {
            true => self.facts.as_ref(),
            false => self.tokens.as_ref(),
        }
    }

    fn set(&mut self, fact: bool, walked: Rc<Walked>) {
        match fact {
            true => self.facts = Some(walked),
            false => self.tokens = Some(walked),
        }
    }
}

/// What a read of the scope is for.
#[derive(Clone, Copy)]
pub(super) enum Wanted {
    /// Every token, used or not, and the tokens no path goes into: what an
    /// error names.
    All,
    /// The tokens that no use covers and whose type former may be this
    /// one, or any former for `None`.
    Unused(Option<Former>),
    /// Every value whose type former may be this one, used or not, with no
    /// use noted: where a fact of that former may stand.
    Of(Former),
}

/// The local definitions in force, by the level each defines.
///
/// # Invariants
///
/// `innermost` is sorted by level, and the number of an entry is the greatest of
/// the definitions at or below its level, so the numbers only go up.
pub(crate) struct Defs {
    /// Sorted by level. The number is the greatest of the definitions at or
    /// below the level, which is the innermost of them: a number only goes
    /// up.
    innermost: Vec<(u32, u64)>,
}

impl Defs {
    /// Reads the definitions in force at the place the context stands.
    ///
    /// # Cost
    ///
    /// Collects every local definition in force and sorts them by level: linear
    /// in them, with the sort. Made once for each read of the scope.
    pub(crate) fn in_force(ctx: &Ctx) -> Defs {
        let mut innermost: Vec<(u32, u64)> = ctx
            .cx()
            .defs_in_force()
            .map(|(level, number)| (level.0, number))
            .collect();
        innermost.sort_unstable();
        let mut greatest = 0u64;
        for (_, number) in innermost.iter_mut() {
            greatest = greatest.max(*number);
            *number = greatest;
        }
        Defs { innermost }
    }

    /// The number of the innermost definition of a variable at or below a
    /// level.
    fn at_or_below(&self, level: Lvl) -> Option<u64> {
        let past = self.innermost.partition_point(|(at, _)| *at <= level.0);
        let (_, number) = self.innermost.get(past.checked_sub(1)?)?;
        Some(*number)
    }
}

/// The uses noted, by the local each path starts at, oldest first.
struct Uses {
    by_root: BTreeMap<u32, Vec<usize>>,
}

impl Uses {
    fn noted(ctx: &Ctx) -> Uses {
        let mut by_root: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
        for (at, used) in ctx.token_uses().iter().enumerate() {
            by_root.entry(used.root.0).or_default().push(at);
        }
        Uses { by_root }
    }

    /// No use: a read that does not ask which uses cover a token.
    fn none() -> Uses {
        Uses {
            by_root: BTreeMap::new(),
        }
    }

    /// The oldest use that covers a candidate.
    fn of<'c>(&self, ctx: &'c Ctx, candidate: &Candidate) -> Option<&'c TokenUse> {
        let noted = ctx.token_uses();
        self.by_root
            .get(&candidate.root.0)?
            .iter()
            .filter_map(|at| noted.get(*at))
            .find(|used| {
                used.fields
                    .iter()
                    .zip(&candidate.steps)
                    .all(|(used, (asked, _))| used == asked)
            })
    }
}

/// Everything in scope that a request may look at: the tokens below its
/// limit and after the binders of the function body it stands in, which
/// captures none (`lang.md` 2.5), and the ones from `after` on, which a
/// move of the checker brought. For a fact, every value in scope.
///
/// # Cost
///
/// Makes one [`Defs::in_force`] and one noting of the uses by their local, then
/// goes over every local from the start of the body to the end of the scope.
/// Each local is a lookup in what was kept of it, or one read of its record
/// with `walk` when none holds, which forces the type of each field under it
/// and compares each with the types above it on the path, so quadratic in the
/// depth of a record; the read is kept with the local. Each candidate it keeps
/// is cloned, and its use is looked up among the uses of its local, linear in
/// them. A request pays this on each asking, so a call of `r` requests reads
/// the scope `r` times, and what was kept makes each read after the first cost
/// the locals, not the records.
///
/// # Called by
///
/// [`crate::tokens::scan`], [`crate::tokens::scan_unused`],
/// [`crate::tokens::every_value`].
pub(super) fn read(
    ctx: &mut Ctx,
    limit: usize,
    after: Option<usize>,
    fact: bool,
    wanted: Wanted,
) -> Elab<Scan> {
    read_from(ctx, 0, (limit, after, fact), wanted)
}

/// The same, over the locals at `from` and after it only.
///
/// # Cost
///
/// One look at each local from `from` on: a kept read where it still
/// holds, one walk of its type otherwise.
///
/// # Called by
///
/// [`read`], `crate::tokens::unused_from`.
pub(super) fn read_from(
    ctx: &mut Ctx,
    from: usize,
    (limit, after, fact): (usize, Option<usize>, bool),
    wanted: Wanted,
) -> Elab<Scan> {
    let mut out = Scan::default();
    let first = match fact {
        true => 0,
        false => ctx.body_first(),
    }
    .max(from);
    let defs = Defs::in_force(ctx);
    let uses = match wanted {
        Wanted::Of(_) => Uses::none(),
        Wanted::All | Wanted::Unused(_) => Uses::noted(ctx),
    };
    for at in first..ctx.locals_len() {
        if at >= limit && after.is_none_or(|after| at < after) {
            continue;
        }
        let Some(walked) = under(ctx, at, fact, &defs)? else {
            continue;
        };
        out.cut |= walked.cut;
        for candidate in &walked.candidates {
            let used = uses.of(ctx, candidate);
            let asked = match wanted {
                Wanted::All => true,
                Wanted::Unused(former) => {
                    used.is_none() && former.is_none_or(|one| may_answer(one, candidate.former))
                }
                Wanted::Of(former) => may_answer(former, candidate.former),
            };
            if asked {
                let mut found = candidate.clone();
                found.used = used.cloned();
                out.candidates.push(found);
            }
        }
        if let Wanted::All = wanted {
            for whole in &walked.wholes {
                let mut found = whole.clone();
                found.at.used = uses.of(ctx, &whole.at).cloned();
                out.wholes.push(found);
            }
        }
    }
    Ok(out)
}

/// The tokens under the local at a place of the scope: what was kept of
/// it, or one read of it, kept when no later read can find anything else.
/// `None` for a local the search does not look at.
fn under(ctx: &mut Ctx, at: usize, fact: bool, defs: &Defs) -> Elab<Option<Rc<Walked>>> {
    let Some(local) = ctx.local(at) else {
        return Ok(None);
    };
    if !local.kind.binds() {
        return Ok(None);
    }
    let now = Under::at(ctx, defs, local.level);
    if let Some(kept) = ctx.kept(at).and_then(|kept| kept.of(fact))
        && kept.holds(ctx, now)
    {
        let kept = Rc::clone(kept);
        debug_assert!(
            !ctx.tried() || still_so(ctx, at, fact, &kept),
            "what was kept of a local is not what the scope holds"
        );
        return Ok(Some(kept));
    }
    let (value, defined) = match &local.kind {
        LocalKind::Bound => (Value::var(local.level), false),
        // A name bound to a path is that path, which its own local gives.
        LocalKind::Defined(value) => match path_of_value(value) {
            Some(_) => return Ok(None),
            None => (value.clone(), true),
        },
        _ => return Ok(None),
    };
    let held = match fact {
        true => None,
        false => match held_of_local(local) {
            Some(held) => Some(held),
            None => return Ok(None),
        },
    };
    let pushed = local.pushed();
    let ty = local.ty.clone();
    let reads = ctx.cx().def_reads();
    let before = (Exactly::now(ctx), ctx.cx().metas().count());
    let found = read_under(ctx, local.level, &value, &ty, held)?;
    let through = ctx.cx().def_reads() != reads;
    // An unknown that is solved later may give the type a former, or a
    // field a class: what mentions none is kept under `now`. Anything else,
    // and a type too deep to write out, is kept under what it stood on,
    // where the read left that as it found it.
    let known = !through
        && crate::equal_types::is_known(ctx, &ty).unwrap_or(false)
        && (!defined || crate::equal_types::is_known(ctx, &value).unwrap_or(false));
    let left_as_found = (Exactly::now(ctx), ctx.cx().metas().count()) == before;
    let walked = Rc::new(Walked {
        candidates: found.candidates,
        wholes: found.wholes,
        cut: found.cut,
        under: now,
        exactly: (!known).then_some(before.0),
    });
    if known || left_as_found {
        ctx.keep(at, pushed, |kept| kept.set(fact, Rc::clone(&walked)));
    }
    Ok(Some(walked))
}

/// One read of a local and of the fields under it.
fn read_under(
    ctx: &mut Ctx,
    root: Lvl,
    value: &Value,
    ty: &Value,
    held: Option<super::Held>,
) -> Elab<Scan> {
    let node = Candidate {
        root,
        steps: Vec::new(),
        value: value.clone(),
        ty: ty.clone(),
        used: None,
        former: Former::Other,
    };
    let mut found = Scan::default();
    walk(ctx, node, held, &mut found, &mut Vec::new())?;
    Ok(found)
}

/// The uses of what is kept, counted so that one in eight is tried against
/// a new read, and a build that checks its own assertions stays about as
/// fast as one that does not. The count is part of the context: a
/// checkpoint saves it and going back restores it, so a statement taken
/// back and made again tries the uses it tried the first time, and two runs
/// of one program try the same ones.
#[derive(Clone, Default)]
pub(crate) struct Tries(Rc<std::cell::Cell<u32>>);

impl Tries {
    /// Whether this use of what is kept is one that is tried.
    pub(crate) fn tried(&self) -> bool {
        let uses = self.0.get().wrapping_add(1);
        self.0.set(uses);
        uses.is_multiple_of(8)
    }

    /// How many uses were counted.
    pub(crate) fn count(&self) -> u32 {
        self.0.get()
    }

    /// Goes back to a count a checkpoint saved.
    pub(crate) fn go_back(&self, count: u32) {
        self.0.set(count);
    }
}

/// Whether a read of the local now finds what was kept of it: the same
/// paths, with the same formers. A build that checks its own assertions
/// asks it of one use in eight, so every program it checks tries what is
/// kept against the scope, after each checkpoint it went back to. The read
/// is not counted as work of the definition.
fn still_so(ctx: &mut Ctx, at: usize, fact: bool, kept: &Walked) -> bool {
    let Some(local) = ctx.local(at) else {
        return false;
    };
    let value = match &local.kind {
        LocalKind::Bound => Value::var(local.level),
        LocalKind::Defined(value) => value.clone(),
        _ => return false,
    };
    let held = match fact {
        true => None,
        false => held_of_local(local),
    };
    let (root, ty) = (local.level, local.ty.clone());
    let left = ctx.cx().work_left();
    let found = read_under(ctx, root, &value, &ty, held);
    ctx.cx().set_work(left);
    // A read the limit of work cuts short says nothing.
    let Ok(found) = found else {
        return true;
    };
    let same = |one: &Candidate, other: &Candidate| {
        one.root == other.root && one.steps == other.steps && one.former == other.former
    };
    found.candidates.len() == kept.candidates.len()
        && found.wholes.len() == kept.wholes.len()
        && found
            .candidates
            .iter()
            .zip(&kept.candidates)
            .all(|(one, other)| same(one, other))
        && found
            .wholes
            .iter()
            .zip(&kept.wholes)
            .all(|(one, other)| one.type_con == other.type_con && same(&one.at, &other.at))
}

/// Whether the type of a local of a copy of the scope is a goal form
/// (`lang.md` 3.1). `at` is the place of the local, and the answer is kept
/// with the local of the scope that stands there when it is the same one,
/// under what the tokens of a local are kept under.
///
/// # Cost
///
/// A lookup of the answer kept with the local; otherwise one
/// [`crate::holes::decides_a_hole`] of its type and one
/// [`crate::equal_types::is_known`] of it, a walk of the type, to see whether
/// the answer may be kept.
///
/// # Called by
///
/// [`crate::hypotheses::ScopeRead::of`].
pub(crate) fn is_goal_form(ctx: &mut Ctx, at: usize, local: &Local, defs: &Defs) -> bool {
    kept_answer(ctx, at, local, defs, (Asked::Goal, None), &mut |ctx| {
        decides_a_hole(ctx.cx(), &local.ty, 0).is_some()
    })
}

/// Whether a field of the record a local holds is a fact, as `read` says
/// it of the type of the local and of `value`, what the local stands for:
/// kept as [`is_goal_form`] keeps its answer.
///
/// # Cost
///
/// A lookup of the answer kept with the local; otherwise one run of `read`,
/// which the caller gives, and two [`crate::equal_types::is_known`] walks to
/// see whether the answer may be kept.
///
/// # Called by
///
/// `crate::hypotheses::fields_hold_a_fact`.
pub(crate) fn holds_a_fact(
    ctx: &mut Ctx,
    at: usize,
    local: &Local,
    defs: &Defs,
    value: &Value,
    read: &mut dyn FnMut(&mut Ctx) -> bool,
) -> bool {
    kept_answer(ctx, at, local, defs, (Asked::Fact, Some(value)), read)
}

/// What is asked of the type of a local.
#[derive(Clone, Copy)]
enum Asked {
    /// Whether it is a goal form.
    Goal,
    /// Whether a field of it is one.
    Fact,
}

/// An answer that `read` reads off the type of a local of a copy of the
/// scope, kept with the local of the scope that stands at `at` when it is
/// the same one. `read` leaves nothing but its answer. It is kept where
/// the type holds no unknown, and neither does the value `read` reads too.
fn kept_answer(
    ctx: &mut Ctx,
    at: usize,
    local: &Local,
    defs: &Defs,
    (asked, value): (Asked, Option<&Value>),
    read: &mut dyn FnMut(&mut Ctx) -> bool,
) -> bool {
    let now = Under::at(ctx, defs, local.level);
    let here = ctx
        .local(at)
        .is_some_and(|here| here.pushed() == local.pushed());
    let slot = |kept: &Kept| match asked {
        Asked::Goal => kept.goal,
        Asked::Fact => kept.field,
    };
    if here
        && let Some(kept) = ctx.kept(at).and_then(slot)
        && kept.under == now
    {
        debug_assert!(
            !ctx.tried() || {
                let left = ctx.cx().work_left();
                let mark = ctx.cx().store().mark();
                let is = read(ctx);
                let cut = ctx.cx().work_left() == 0;
                ctx.cx().set_work(left);
                ctx.cx_mut().store_mut().rewind(mark);
                cut || is == kept.is
            },
            "what was kept of the type of a local is not what it is"
        );
        return kept.is;
    }
    let reads = ctx.cx().def_reads();
    let is = read(ctx);
    let through = ctx.cx().def_reads() != reads;
    // A read the limit of work cut short is no answer to keep.
    if here
        && !through
        && ctx.cx().work_left() > 0
        && crate::equal_types::is_known(ctx, &local.ty).unwrap_or(false)
        && value.is_none_or(|value| crate::equal_types::is_known(ctx, value).unwrap_or(false))
    {
        let kept = GoalRead { is, under: now };
        ctx.keep(at, local.pushed(), |slot| match asked {
            Asked::Goal => slot.goal = Some(kept),
            Asked::Fact => slot.field = Some(kept),
        });
    }
    is
}

/// The hypotheses on the paths from a local of a copy of the scope that
/// were kept, for a hole with `places` binders at or below the local.
///
/// # Cost
///
/// One lookup of the slot kept with the local and a comparison of its stamps;
/// the stamp of the definitions is a binary search of [`Defs`].
///
/// # Called by
///
/// [`crate::hypotheses::ScopeRead::of`].
pub(crate) fn kept_fields(
    ctx: &Ctx,
    at: usize,
    local: &Local,
    defs: &Defs,
    places: usize,
) -> Option<Rc<FieldsKept>> {
    let now = Under::at(ctx, defs, local.level);
    let here = ctx.local(at)?;
    let kept = ctx.kept(at)?.fields.as_ref()?;
    (here.pushed() == local.pushed() && kept.places == places && kept.under == now)
        .then(|| Rc::clone(kept))
}

/// Keeps the hypotheses on the paths from a local, with the local of the
/// scope that stands at `at` when it is the same one. The caller read them
/// through no local definition, from a type and a value that hold no
/// unknown: a solution could give the type fields it does not have yet.
///
/// # Cost
///
/// One lookup of the local and one edit of its slot, through [`Ctx::keep`]:
/// constant besides the binary search of [`Defs`].
///
/// # Called by
///
/// [`crate::hypotheses::ScopeRead::of`].
pub(crate) fn keep_fields(
    ctx: &mut Ctx,
    at: usize,
    local: &Local,
    defs: &Defs,
    places: usize,
    (facts, notes): (Vec<(String, Value, Value)>, Vec<String>),
) {
    let under = Under::at(ctx, defs, local.level);
    if ctx
        .local(at)
        .is_none_or(|here| here.pushed() != local.pushed())
    {
        return;
    }
    let kept = Rc::new(FieldsKept {
        facts,
        notes,
        places,
        under,
    });
    ctx.keep(at, local.pushed(), |slot| slot.fields = Some(kept));
}

impl std::fmt::Debug for FactKept {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "FactKept({})", self.local)
    }
}

/// The hypothesis that was kept of a local of a copy of the scope, for a
/// hole with `places` binders at or below the local.
///
/// # Cost
///
/// One lookup of the slot kept with the local and a comparison of its stamps, as
/// [`kept_fields`].
///
/// # Called by
///
/// `crate::hypotheses::kept_hypothesis`, `crate::hypotheses::moved`.
pub(crate) fn kept_fact(
    ctx: &Ctx,
    at: usize,
    local: &Local,
    defs: &Defs,
    places: usize,
) -> Option<Rc<FactKept>> {
    let now = Under::at(ctx, defs, local.level);
    let here = ctx.local(at)?;
    let kept = ctx.kept(at)?.fact.as_ref()?;
    (here.pushed() == local.pushed() && kept.places == places && kept.under == now)
        .then(|| Rc::clone(kept))
}

/// Keeps the hypothesis a local is, with the local of the scope that stands
/// at `at` when it is the same one. The caller read the two values through
/// no local definition.
///
/// # Cost
///
/// One lookup of the local and one edit of its slot, through [`Ctx::keep`], as
/// [`keep_fields`].
///
/// # Called by
///
/// `crate::hypotheses::moved`, [`crate::reads::Reads::keep_proof`],
/// `crate::holes::Decide::content_steps`, `crate::holes::Decide::shown_facts`.
pub(crate) fn keep_fact(
    ctx: &mut Ctx,
    at: usize,
    local: &Local,
    defs: &Defs,
    places: usize,
    (value, ty): (Value, Value),
) -> Option<Rc<FactKept>> {
    let under = Under::at(ctx, defs, local.level);
    let here = ctx.local(at)?;
    if here.pushed() != local.pushed() {
        return None;
    }
    let kept = Rc::new(FactKept {
        local: local.pushed(),
        value,
        ty,
        places,
        under,
    });
    ctx.keep(at, local.pushed(), |slot| {
        slot.fact = Some(Rc::clone(&kept))
    });
    Some(kept)
}
