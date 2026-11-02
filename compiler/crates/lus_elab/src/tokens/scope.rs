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
//! - What a branch says of a variable. A read notes each variable whose
//!   definition it asked for ([`lus_core::eval::Cx::open_def_reading`]),
//!   and is read again only where one of them is defined otherwise. A branch
//!   that defines a variable the read never forced leaves what it found. A
//!   read that looked at the definitions some other way, as a value kept
//!   under the whole stack, says which definition at or below the level of
//!   the local was the innermost one, and is read again under any other. A
//!   definition that the read went through names variables past the local,
//!   the fields of a pattern, and may hold an unknown: a read that went
//!   through one is not kept so.
//!
//! A read that is not kept so, one through a definition or of a type or a
//! value that holds an unknown, is kept with what it stood on: the
//! definitions it asked for, or all of them as above; the unknowns it found
//! unsolved, and the count of solutions taken back; and the nodes the store
//! held when it was read. It is read again once one of those changed: one of
//! those unknowns is solved, a solution is taken back, or a node it may have
//! found is overwritten or handed out again once the store goes back. An
//! overwrite of a node added after the read, as the node of a later request,
//! changes nothing it found ([`lus_core::store::TermStore::stands`]). A read
//! through definitions that, with the type and the value of the local,
//! mention no unknown is kept with the definitions and the store alone:
//! what is solved elsewhere changes nothing it found. A read that made an
//! unknown or changed a solution or the store is not kept.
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
//!
//! The places of those tokens, by former, and the uses, by local, are kept
//! in an index that follows the scope: a local is read into it when it is
//! born, and leaves it when its tokens are all used or when it leaves the
//! scope. A request reads the index, and never the whole scope. Where the
//! scope goes back or is swapped whole, the index is made again.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_core::ids::Lvl;
use lus_core::value::Value;

use super::{Candidate, Former, Path, Scan, Whole, held_of_local, may_answer, path_of_value, walk};
use crate::ctx::{Ctx, Local, LocalKind, TokenUse};
use crate::error::Elab;
use crate::holes::decides_a_hole;

/// The tokens under one local, as one read of it found them.
///
/// # Invariants
///
/// Holds what one read of one local found, with no use noted, and is valid only
/// where [`Walked::holds`] says so: `under`, or `exactly` when the read stood on
/// more than the local, with `asked` in place of the definitions they name when
/// the read asked for definitions by level only. The read is made again when it
/// does not hold.
pub(crate) struct Walked<'r> {
    /// The tokens, with no use noted.
    candidates: Vec<Candidate<'r>>,
    /// The tokens that no path goes into.
    wholes: Vec<Whole<'r>>,
    /// Whether the read stopped at the depth the search reads.
    cut: bool,
    /// Under what it was read.
    under: Under,
    /// For a read that stood on more than the local, what it stood on.
    exactly: Option<Exactly>,
    /// The local definitions the read asked for, where it asked for them
    /// by level only: each level, with the number of the definition it
    /// found there, or none. `None` where it looked at the definitions
    /// otherwise, and stands on all of them, as `under` and `exactly` say.
    asked: Option<Rc<[AskedDef]>>,
}

/// A level whose definition a read asked for, with the number of the
/// definition it found there, or none.
type AskedDef = (u32, Option<u64>);

impl<'r> Walked<'r> {
    /// Whether a read now finds what this one found.
    ///
    /// A read stands on the definitions it asked for and on no other: a
    /// branch that defines a variable the read never forced leaves it as
    /// it was (`lang.md` 2.6).
    fn holds(&self, ctx: &Ctx<'_, 'r>, now: Under, defs: &Defs) -> bool {
        let asked_holds = |asked: &[AskedDef]| {
            asked
                .iter()
                .all(|(level, number)| defs.def_of(*level) == *number)
        };
        match (&self.exactly, &self.asked) {
            (Some(exactly), Some(asked)) => exactly.holds_but_defs(ctx) && asked_holds(asked),
            (Some(exactly), None) => exactly.holds(ctx),
            (None, Some(asked)) => self.under.taken_back == now.taken_back && asked_holds(asked),
            (None, None) => self.under == now,
        }
    }
}

/// What a read of a local that stood on more than the local stood on: the
/// stack of definitions in force, and how many times a solution and a node
/// of the store changed. A second read where none of the three moved finds
/// the same. A read through definitions that, with the local, mention no
/// unknown stands on the definitions and the store alone: no solution
/// changes what it found, and `solutions` is `None`. The store still counts,
/// since the nodes the read found change when it is overwritten or goes
/// back: only the nodes it held when the read was made, so an overwrite of
/// a node added after it, as the node of a later request, leaves it.
#[derive(Clone)]
struct Exactly {
    defs: Option<lus_core::eval::DefStamp>,
    solutions: Option<Solutions>,
    store: lus_core::store::StoreStamp,
    /// How many times a solution was taken back, where it was read.
    removals: u64,
}

/// What a read that met an unknown stands on of the solutions: the unknowns
/// it found unsolved, and that no solution was taken back. A solution given
/// to another unknown changes nothing it read.
#[derive(Clone)]
struct Solutions {
    removals: u64,
    unsolved: Rc<[lus_core::ids::MetaId]>,
}

impl Solutions {
    fn holds(&self, ctx: &Ctx<'_, '_>) -> bool {
        let metas = ctx.cx().metas();
        metas.removals() == self.removals
            && self.unsolved.iter().all(|meta| !metas.has_solution(*meta))
    }
}

impl Exactly {
    fn now<'r>(ctx: &Ctx<'_, 'r>, solutions: Option<Solutions>) -> Exactly {
        Exactly {
            defs: ctx.cx().innermost_def(),
            solutions,
            store: ctx.cx().store().stamp(),
            removals: ctx.cx().metas().removals(),
        }
    }

    /// Whether a read under this still finds what it found where the
    /// context stands.
    fn holds(&self, ctx: &Ctx<'_, '_>) -> bool {
        self.defs == ctx.cx().innermost_def() && self.holds_but_defs(ctx)
    }

    /// The same, for a read that says itself which definitions it stands
    /// on.
    fn holds_but_defs(&self, ctx: &Ctx<'_, '_>) -> bool {
        self.solutions
            .as_ref()
            .is_none_or(|solutions| solutions.holds(ctx))
            && ctx.cx().store().stands(self.store)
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
    fn at<'r>(ctx: &Ctx<'_, 'r>, defs: &Defs, level: Lvl) -> Under {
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
pub(crate) struct Kept<'r> {
    tokens: Option<Rc<Walked<'r>>>,
    facts: Option<Rc<Walked<'r>>>,
    /// Whether its type is a goal form (`lang.md` 3.1), which each hole
    /// asks of each local in scope.
    goal: Option<GoalRead>,
    /// Whether a field of the record it holds is a fact, which each hole
    /// asks of what each statement left in scope.
    field: Option<GoalRead>,
    /// The hypothesis it is, under the binders of a hole.
    fact: Option<Rc<FactKept<'r>>>,
    /// The hypotheses on the paths from it, under the binders of a hole.
    fields: Option<Rc<FieldsKept<'r>>>,
    /// How many solutions had been taken back when its type and its value
    /// were found to hold no unknown. A solution given stays, so they hold
    /// none while that count stays; going back to a checkpoint takes back
    /// what was kept after it, with the solutions given after it.
    known: Option<u64>,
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
pub(crate) struct FactKept<'r> {
    /// Which local of the run it is ([`Local::pushed`]).
    pub local: u64,
    /// Its proof.
    pub value: Value<'r>,
    /// What it proves.
    pub ty: Value<'r>,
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
pub(crate) struct FieldsKept<'r> {
    pub facts: Vec<(String, Value<'r>, Value<'r>)>,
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

impl<'r> std::fmt::Debug for Kept<'r> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str("Kept")
    }
}

impl<'r> Kept<'r> {
    fn of(&self, fact: bool) -> Option<&Rc<Walked<'r>>> {
        match fact {
            true => self.facts.as_ref(),
            false => self.tokens.as_ref(),
        }
    }

    fn set(&mut self, fact: bool, walked: Rc<Walked<'r>>) {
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
    /// Sorted by level, one entry for each level defined: the number of the
    /// innermost definition of that level.
    by_level: Vec<(u32, u64)>,
}

impl Defs {
    /// Reads the definitions in force at the place the context stands.
    ///
    /// # Cost
    ///
    /// Collects every local definition in force and sorts them by level: linear
    /// in them, with the sort. Made once for each read of the scope.
    pub(crate) fn in_force<'r>(ctx: &Ctx<'_, 'r>) -> Defs {
        let mut innermost: Vec<(u32, u64)> = ctx
            .cx()
            .defs_in_force()
            .map(|(level, number)| (level.0, number))
            .collect();
        innermost.sort_unstable();
        // A number only goes up, so the innermost definition of a level is
        // the last of its run.
        let mut by_level: Vec<(u32, u64)> = Vec::with_capacity(innermost.len());
        for (level, number) in &innermost {
            match by_level.last_mut() {
                Some(last) if last.0 == *level => last.1 = *number,
                _ => by_level.push((*level, *number)),
            }
        }
        let mut greatest = 0u64;
        for (_, number) in innermost.iter_mut() {
            greatest = greatest.max(*number);
            *number = greatest;
        }
        Defs {
            innermost,
            by_level,
        }
    }

    /// The number of the innermost definition of a level, or `None` where
    /// no definition of it is in force.
    fn def_of(&self, level: u32) -> Option<u64> {
        let at = self
            .by_level
            .binary_search_by_key(&level, |(at, _)| *at)
            .ok()?;
        self.by_level.get(at).map(|(_, number)| *number)
    }

    /// The lowest level at which the definitions in force differ from
    /// `before`, as an earlier [`Defs`] held them: from there up, the
    /// innermost definition at or below a level may be another one.
    fn first_change(&self, before: &[(u32, u64)]) -> Option<u32> {
        let same = self
            .innermost
            .iter()
            .zip(before)
            .take_while(|(now, was)| now == was)
            .count();
        match (self.innermost.get(same), before.get(same)) {
            (Some((now, _)), Some((was, _))) => Some((*now).min(*was)),
            (Some((level, _)), None) | (None, Some((level, _))) => Some(*level),
            (None, None) => None,
        }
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
    by_root: Rc<BTreeMap<u32, Vec<usize>>>,
}

impl Uses {
    /// No use: a read that does not ask which uses cover a token.
    fn none() -> Uses {
        Uses {
            by_root: Rc::new(BTreeMap::new()),
        }
    }

    /// The oldest use that covers a candidate.
    fn of<'c, 'r>(&self, ctx: &'c Ctx<'_, 'r>, candidate: &Candidate<'r>) -> Option<&'c TokenUse> {
        let noted = ctx.token_uses();
        self.by_root
            .get(&candidate.root.0)?
            .iter()
            .filter_map(|at| noted.get(*at))
            .find(|used| candidate.steps.agrees_with(&used.fields))
    }
}

/// Where the tokens of the scope stand, by the former of their type, and
/// the uses noted, by the local each starts at: what a request for a token
/// reads in place of the whole scope (`lang.md` 4.6). The values a fact of
/// a former may stand in are kept the same way, apart. A local is read into
/// it once, when a read first meets it; a local whose tokens are all used
/// leaves the part of the tokens.
///
/// # Invariants
///
/// Where `valid`, each part holds, for each place below its `upto` that a
/// read of its kind finds something under, the place under the former of
/// each thing found, or in `volatile` when what its read found may change;
/// `pending` are places to read again. A place leaves the part of the
/// tokens only once all its tokens are used. The uses below `uses_seen` are
/// in `uses`. [`Ctx`] says when the scope or the uses changed in a way the
/// index does not follow, and it is then made again from the start.
#[derive(Default)]
pub(crate) struct Index {
    valid: bool,
    tokens: Part,
    facts: Part,
    uses: Rc<BTreeMap<u32, Vec<usize>>>,
    uses_seen: usize,
}

/// The places one kind of read finds something under, by former.
#[derive(Default)]
struct Part {
    upto: usize,
    /// The definitions in force where the part was last brought up, as
    /// [`Defs`] holds them: a read of a local stands on those at or below
    /// its level.
    defs: Vec<(u32, u64)>,
    by_former: BTreeMap<Former, BTreeSet<usize>>,
    formers_of: BTreeMap<usize, Vec<Former>>,
    volatile: BTreeSet<usize>,
    pending: BTreeSet<usize>,
}

impl Part {
    fn cut_at(&mut self, len: usize) {
        for places in self.by_former.values_mut() {
            places.split_off(&len);
        }
        self.formers_of.split_off(&len);
        self.volatile.split_off(&len);
        self.pending.split_off(&len);
        self.upto = self.upto.min(len);
    }

    fn reread(&mut self, at: usize) {
        if at < self.upto {
            self.drop_place(at);
            self.pending.insert(at);
        }
    }

    fn drop_place(&mut self, at: usize) {
        for former in self.formers_of.remove(&at).unwrap_or_default() {
            if let Some(places) = self.by_former.get_mut(&former) {
                places.remove(&at);
            }
        }
        self.volatile.remove(&at);
    }

    /// Reads into the part each local born since and each one changed in
    /// place, and each local at or above the lowest level whose definitions
    /// in force changed since: a read of it may find another thing there.
    fn bring_up<'r>(&mut self, ctx: &mut Ctx<'_, 'r>, fact: bool, defs: &Defs) -> Elab<'r, ()> {
        if let Some(level) = defs.first_change(&self.defs) {
            let from = ctx
                .locals()
                .iter()
                .position(|local| local.level.0 >= level)
                .unwrap_or(ctx.locals_len());
            self.upto = self.upto.min(from);
            self.defs = defs.innermost.clone();
        }
        let fresh: Vec<usize> = (self.upto..ctx.locals_len())
            .chain(std::mem::take(&mut self.pending))
            .collect();
        self.upto = ctx.locals_len();
        let mut made = Ok(());
        for at in fresh {
            self.drop_place(at);
            let walked = match under(ctx, at, fact, defs) {
                Ok(walked) => walked,
                Err(error) => {
                    made = Err(error);
                    self.pending.insert(at);
                    continue;
                }
            };
            let Some(walked) = walked else {
                continue;
            };
            if walked.candidates.is_empty() {
                continue;
            }
            let kept = ctx
                .kept(at)
                .and_then(|kept| kept.of(fact))
                .is_some_and(|kept| Rc::ptr_eq(kept, &walked));
            if walked.exactly.is_some() || !kept {
                self.volatile.insert(at);
                continue;
            }
            let mut formers: Vec<Former> = walked.candidates.iter().map(|one| one.former).collect();
            formers.sort();
            formers.dedup();
            for former in &formers {
                self.by_former.entry(*former).or_default().insert(at);
            }
            self.formers_of.insert(at, formers);
        }
        made
    }

    /// The places of things of `former`, or of any former, in scope order.
    fn places(&self, former: Option<Former>) -> Vec<usize> {
        let mut places: BTreeSet<usize> = self.volatile.clone();
        match former {
            Some(Former::Other) | None => places.extend(self.formers_of.keys().copied()),
            Some(former) => {
                for one in [former, Former::Other] {
                    if let Some(found) = self.by_former.get(&one) {
                        places.extend(found.iter().copied());
                    }
                }
            }
        }
        places.into_iter().collect()
    }
}

impl Index {
    /// Forgets everything: the next read makes the index again.
    ///
    /// # Cost
    ///
    /// Constant; the next read pays one read of each local.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx`, where locals are taken back or replaced, and where
    /// a use is taken back: a local all of whose tokens were used, and so
    /// left the index, may hold one again.
    pub(crate) fn forget(&mut self) {
        self.valid = false;
    }

    /// The locals from `len` on left the scope.
    ///
    /// # Cost
    ///
    /// Logarithmic in the places held, and linear in those dropped.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::truncate_locals`.
    pub(crate) fn cut_at(&mut self, len: usize) {
        if self.valid {
            self.tokens.cut_at(len);
            self.facts.cut_at(len);
        }
    }

    /// The local at `at` changed in place: it is read again.
    ///
    /// # Cost
    ///
    /// Logarithmic in the places held, for each former of the local.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::local_mut`.
    pub(crate) fn reread(&mut self, at: usize) {
        if self.valid {
            self.tokens.reread(at);
            self.facts.reread(at);
        }
    }
}

/// The places a read of `fact` kind for `former`, or for any former,
/// looks at, in scope order, with the uses: the index brought up to the
/// scope first.
///
/// # Cost
///
/// One read of each local born since the last read of that kind and of each
/// one changed in place, and one look at each use noted since; then the
/// places of that former, of a former not known, and of locals whose read
/// may change. A place found to hold only used tokens leaves the index
/// then.
///
/// # Called by
///
/// [`read_from`].
fn indexed<'r>(
    ctx: &mut Ctx<'_, 'r>,
    fact: bool,
    former: Option<Former>,
    defs: &Defs,
) -> Elab<'r, (Vec<usize>, Uses)> {
    let mut index = ctx.take_token_index();
    if !index.valid {
        index = Index {
            valid: true,
            ..Index::default()
        };
    }
    let noted = ctx.token_uses();
    if noted.len() > index.uses_seen {
        let by_root = Rc::make_mut(&mut index.uses);
        for (at, used) in noted.iter().enumerate().skip(index.uses_seen) {
            by_root.entry(used.root.0).or_default().push(at);
        }
        index.uses_seen = noted.len();
    }
    let part = match fact {
        true => &mut index.facts,
        false => &mut index.tokens,
    };
    let made = part.bring_up(ctx, fact, defs);
    let places = part.places(former);
    let uses = Uses {
        by_root: Rc::clone(&index.uses),
    };
    ctx.put_token_index(index);
    made?;
    Ok((places, uses))
}

/// Whether every place from `first` that holds a token not used, or for a
/// fact a value, whose former may be `former` is among `places`: what a
/// read of every local finds, against what the index gave.
fn same_places<'r>(
    ctx: &mut Ctx<'_, 'r>,
    places: &[usize],
    (first, fact): (usize, bool),
    former: Option<Former>,
    defs: &Defs,
    uses: &Uses,
) -> bool {
    for at in first..ctx.locals_len() {
        let Ok(Some(walked)) = under(ctx, at, fact, defs) else {
            continue;
        };
        let holds = walked.candidates.iter().any(|candidate| {
            (fact || uses.of(ctx, candidate).is_none())
                && former.is_none_or(|one| may_answer(one, candidate.former))
        });
        if holds && !places.contains(&at) {
            return false;
        }
    }
    true
}

/// A place the index holds whose tokens are all used leaves it.
fn spent<'r>(ctx: &mut Ctx<'_, 'r>, at: usize) {
    let mut index = ctx.take_token_index();
    if index.valid && !index.tokens.volatile.contains(&at) {
        index.tokens.drop_place(at);
    }
    ctx.put_token_index(index);
}

/// Everything in scope that a request may look at: the tokens below its
/// limit and after the binders of the function body it stands in, which
/// captures none (`lang.md` 2.5), and the ones from `after` on, which a
/// move of the checker brought. For a fact, every value in scope.
///
/// # Cost
///
/// Makes one [`Defs::in_force`]. A request for a token and a read for a
/// fact take the places of the former asked from the [`Index`], which reads
/// only the locals born or changed since and the uses noted since; a read
/// for an error goes over every local from the start of the body to the end
/// of the scope.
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
pub(super) fn read<'r>(
    ctx: &mut Ctx<'_, 'r>,
    limit: usize,
    after: Option<usize>,
    fact: bool,
    wanted: Wanted,
) -> Elab<'r, Scan<'r>> {
    read_from(ctx, 0, (limit, after, fact), wanted)
}

/// The same, over the locals at `from` and after it only.
///
/// # Cost
///
/// One look at each place from `from` on that the [`Index`] gives, or at
/// each local for a read for an error: a kept read where it still holds,
/// one walk of its type otherwise.
///
/// # Called by
///
/// [`read`], `crate::tokens::unused_from`.
pub(super) fn read_from<'r>(
    ctx: &mut Ctx<'_, 'r>,
    from: usize,
    (limit, after, fact): (usize, Option<usize>, bool),
    wanted: Wanted,
) -> Elab<'r, Scan<'r>> {
    let mut out = Scan::default();
    let first = match fact {
        true => 0,
        false => ctx.body_first(),
    }
    .max(from);
    let defs = Defs::in_force(ctx);
    // A request for a token reads the places the index gives; a fact and
    // an error read every local.
    let (places, uses): (Vec<usize>, Uses) = match (wanted, fact) {
        (Wanted::Unused(former), false) => {
            let (places, uses) = indexed(ctx, false, former, &defs)?;
            let places: Vec<usize> = places.into_iter().filter(|at| *at >= first).collect();
            debug_assert!(
                !ctx.tried() || same_places(ctx, &places, (first, false), former, &defs, &uses),
                "the index of the tokens misses a place that holds one not used"
            );
            (places, uses)
        }
        (Wanted::Of(former), true) => {
            let (places, _) = indexed(ctx, true, Some(former), &defs)?;
            let places: Vec<usize> = places.into_iter().filter(|at| *at >= first).collect();
            let none = Uses::none();
            debug_assert!(
                !ctx.tried()
                    || same_places(ctx, &places, (first, true), Some(former), &defs, &none),
                "the index of the values misses a place that holds one of the former"
            );
            (places, none)
        }
        (Wanted::Of(_), false) => ((first..ctx.locals_len()).collect(), Uses::none()),
        _ => {
            let (_, uses) = indexed(ctx, false, Some(Former::Other), &defs)?;
            ((first..ctx.locals_len()).collect(), uses)
        }
    };
    for at in places {
        if at >= limit && after.is_none_or(|after| at < after) {
            continue;
        }
        let Some(walked) = under(ctx, at, fact, &defs)? else {
            continue;
        };
        out.cut |= walked.cut;
        if !fact
            && !walked.candidates.is_empty()
            && walked
                .candidates
                .iter()
                .all(|candidate| uses.of(ctx, candidate).is_some())
        {
            spent(ctx, at);
        }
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
fn under<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: usize,
    fact: bool,
    defs: &Defs,
) -> Elab<'r, Option<Rc<Walked<'r>>>> {
    let Some(local) = ctx.local(at) else {
        return Ok(None);
    };
    if !local.kind.binds() {
        return Ok(None);
    }
    let now = Under::at(ctx, defs, local.level);
    if let Some(kept) = ctx.kept(at).and_then(|kept| kept.of(fact))
        && kept.holds(ctx, now, defs)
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
            None => (*value, true),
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
    let ty = local.ty;
    let reads = ctx.cx().def_reads();
    let moved = |ctx: &Ctx<'_, '_>| {
        let cx = ctx.cx();
        (
            cx.innermost_def(),
            cx.metas().changes(),
            cx.store().rewrites(),
            cx.metas().count(),
        )
    };
    let before = (Exactly::now(ctx, None), moved(ctx));
    // The read notes which definitions it asks for and which unknowns it
    // finds unsolved: it is read again only where one of those changes.
    let outer = ctx.cx().open_def_reading();
    ctx.cx().metas().begin_reading();
    let found = read_under(ctx, local.level, &value, &ty, held);
    let unsolved = ctx.cx().metas().end_reading();
    let reading = ctx.cx().close_def_reading(outer);
    let found = found?;
    let through = ctx.cx().def_reads() != reads;
    let asked: Option<Rc<[AskedDef]>> = (!reading.whole).then(|| {
        let mut levels: Vec<u32> = reading.levels.iter().map(|level| level.0).collect();
        levels.sort_unstable();
        levels.dedup();
        levels
            .into_iter()
            .map(|level| (level, defs.def_of(level)))
            .collect()
    });
    // An unknown that is solved later may give the type a former, or a
    // field a class: what mentions none is kept under `now`. Anything else,
    // and a type too deep to write out, is kept under what it stood on,
    // where the read left that as it found it.
    let known = !through
        && crate::equal_types::is_known(ctx, &ty).unwrap_or(false)
        && (!defined || crate::equal_types::is_known(ctx, &value).unwrap_or(false));
    let left_as_found = moved(ctx) == before.1;
    // A read through definitions stands on them and the store alone where
    // neither they nor the local mention an unknown.
    let exactly = match known {
        true => None,
        false if through && settled(ctx, &ty, defined.then_some(&value)) => Some(before.0),
        false => Some(Exactly {
            solutions: Some(Solutions {
                removals: before.0.removals,
                unsolved: Rc::from(unsolved),
            }),
            ..before.0
        }),
    };
    let walked = Rc::new(Walked {
        candidates: found.candidates,
        wholes: found.wholes,
        cut: found.cut,
        under: now,
        exactly,
        asked,
    });
    if known || left_as_found {
        ctx.keep(at, pushed, |kept| kept.set(fact, Rc::clone(&walked)));
    }
    Ok(Some(walked))
}

/// Whether a type, the value of a local and every local definition in force
/// mention no unknown: a read through those definitions finds the same while
/// they stay in force, whatever is solved elsewhere.
fn settled<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>, value: Option<&Value<'r>>) -> bool {
    let known = |ctx: &mut Ctx<'_, 'r>, value: &Value<'r>| {
        crate::equal_types::is_known(ctx, value).unwrap_or(false)
    };
    if !known(ctx, ty) || value.is_some_and(|value| !known(ctx, value)) {
        return false;
    }
    let depth = ctx.depth();
    let defs: Vec<Value> = ctx.cx().defs_below(depth).into_values().collect();
    defs.iter().all(|def| known(ctx, def))
}

/// One read of a local and of the fields under it.
fn read_under<'r>(
    ctx: &mut Ctx<'_, 'r>,
    root: Lvl,
    value: &Value<'r>,
    ty: &Value<'r>,
    held: Option<super::Held>,
) -> Elab<'r, Scan<'r>> {
    let node = Candidate {
        root,
        steps: Path::root(),
        value: *value,
        ty: *ty,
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
fn still_so<'r>(ctx: &mut Ctx<'_, 'r>, at: usize, fact: bool, kept: &Walked<'r>) -> bool {
    let Some(local) = ctx.local(at) else {
        return false;
    };
    let value = match &local.kind {
        LocalKind::Bound => Value::var(local.level),
        LocalKind::Defined(value) => *value,
        _ => return false,
    };
    let held = match fact {
        true => None,
        false => held_of_local(local),
    };
    let (root, ty) = (local.level, local.ty);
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

/// Whether the type of a local of a copy of the scope, and its value when it
/// is defined, hold no unknown. `at` is the place of the local, and an
/// answer that they hold none is kept with the local of the scope that
/// stands there when it is the same one: no later solution changes it.
/// [`is_goal_form`] keeps that answer too, where it found it.
///
/// # Cost
///
/// A lookup of the answer kept with the local; otherwise one
/// [`crate::equal_types::is_known`] of the type and one of the value, each a
/// walk.
///
/// # Called by
///
/// [`crate::hypotheses::ScopeRead::of`],
/// `crate::hypotheses::rebound_hold_no_unknown`.
pub(crate) fn holds_no_unknown<'r>(ctx: &mut Ctx<'_, 'r>, at: usize, local: &Local<'r>) -> bool {
    let taken_back = ctx.cx().metas().taken_back();
    let here = ctx
        .local(at)
        .is_some_and(|here| here.pushed() == local.pushed());
    if here
        && ctx
            .kept(at)
            .is_some_and(|kept| kept.known == Some(taken_back))
    {
        return true;
    }
    let known = |ctx: &mut Ctx<'_, 'r>, value: &Value<'r>| {
        crate::equal_types::is_known(ctx, value).unwrap_or(false)
    };
    let none = known(ctx, &local.ty)
        && match &local.kind {
            LocalKind::Defined(value) => known(ctx, value),
            _ => true,
        };
    if none && here {
        ctx.keep(at, local.pushed(), |kept| kept.known = Some(taken_back));
    }
    none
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
pub(crate) fn is_goal_form<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: usize,
    local: &Local<'r>,
    defs: &Defs,
) -> bool {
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
pub(crate) fn holds_a_fact<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: usize,
    local: &Local<'r>,
    defs: &Defs,
    value: &Value<'r>,
    read: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> bool,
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
fn kept_answer<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: usize,
    local: &Local<'r>,
    defs: &Defs,
    (asked, value): (Asked, Option<&Value<'r>>),
    read: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> bool,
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
        // A local that is no definition has a type alone to hold an
        // unknown, and it holds none.
        let known = match local.kind {
            LocalKind::Defined(_) => None,
            _ => Some(now.taken_back),
        };
        ctx.keep(at, local.pushed(), |slot| {
            match asked {
                Asked::Goal => slot.goal = Some(kept),
                Asked::Fact => slot.field = Some(kept),
            }
            if known.is_some() {
                slot.known = known;
            }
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
pub(crate) fn kept_fields<'r>(
    ctx: &Ctx<'_, 'r>,
    at: usize,
    local: &Local<'r>,
    defs: &Defs,
    places: usize,
) -> Option<Rc<FieldsKept<'r>>> {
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
pub(crate) fn keep_fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: usize,
    local: &Local<'r>,
    defs: &Defs,
    places: usize,
    (facts, notes): (Vec<(String, Value<'r>, Value<'r>)>, Vec<String>),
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

impl<'r> std::fmt::Debug for FactKept<'r> {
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
pub(crate) fn kept_fact<'r>(
    ctx: &Ctx<'_, 'r>,
    at: usize,
    local: &Local<'r>,
    defs: &Defs,
    places: usize,
) -> Option<Rc<FactKept<'r>>> {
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
pub(crate) fn keep_fact<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: usize,
    local: &Local<'r>,
    defs: &Defs,
    places: usize,
    (value, ty): (Value<'r>, Value<'r>),
) -> Option<Rc<FactKept<'r>>> {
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
