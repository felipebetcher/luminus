//! Records of decided goals (`docs/compiler.md` 3.10).
//!
//! A goal is keyed by what its decision reads, each thing by its identity
//! (`super::known`), and its record is the closed term its decision gave,
//! as a portable piece: its goal, the hypotheses the decision read and the
//! evidence. Taking it adds the piece to the store; the kernel checks the
//! evidence again where the hole stands, as it checks any decided hole.
//!
//! A record also holds what the decision gave the level graph and the
//! levels named in `Cx`: the levels it made, its constraints and notes, and
//! the inner levels and instances it named, in order. Taking it gives them
//! again in that order, so a run that takes a goal goes on as one that
//! decides it. A level is a [`LevelRef`]: one the decision made or named,
//! the lowest, one of an identified block by its identity, or one the goal
//! names by where it first names it. A decision that gave the graph
//! anything else (the lowest level, a level of `above`, the levels of an
//! instance the checker wrote) is not kept.
//!
//! The key holds what the decision reads, in the order of the scope: the
//! goal closed over the binders of its site, the proof and the type of each
//! hypothesis of the site, as terms over those binders, and the value of
//! each local definition a branch put in force, quoted there; a local is
//! its position, and every other thing is counted by its identity. A site
//! with local definitions of its own has no key. The key also holds the
//! keys of the goals of the statement decided before it, in order: a
//! decision reads what those kept of the scope (`crate::reads`), and a goal
//! taken from its record keeps none of it, so a goal is taken only after
//! goals decided or taken alike.

use lus_core::eval::Cx;
use lus_core::level::{LevelGraph, Marked, Notes};
use lus_core::make::Owner;
use lus_core::quote::{QuoteMode, quote};
use lus_image::hash::{Hash, Hasher};
use lus_image::{Image, Reader, Writer};
use lus_term::identity::Thing;
use lus_term::ids::{DecidedId, GlobalId, LevelId, Name, Origin, TermId, WRITTEN_BASE};
use lus_term::store::portable::{Export, Outside, PieceImage};

use super::State;
use super::known::{equation_identity, lowest_identity};
use crate::ctx::HoleSite;
use crate::holes::{Before, GoalKind, GoalNamed, HoleRecords};

/// A decided goal as the store keeps it.
#[derive(Clone, PartialEq, Eq, Debug)]
struct HoleRecord {
    kind: GoalKind,
    /// The piece of the closed term, its outside things by their identity:
    /// a kind (0 global, 1 type former, 2 constructor, 3 level, 5 decided
    /// hole of the table of builtins, 6 decided hole of the site) and an
    /// identity, or a name by text. A level's identity is unused: it is the
    /// next of `levels`.
    outside: Vec<(u8, Hash)>,
    /// The text of each name outside the piece, in order.
    names: Vec<String>,
    /// Each level outside the piece, in order.
    levels: Vec<LevelRef>,
    root: u32,
    piece: lus_image::Bytes,
    made: Made,
}

lus_image::image_struct!(HoleRecord {
    kind,
    outside,
    names,
    levels,
    root,
    piece,
    made
});

/// A level a record names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LevelRef {
    /// The level of the graph the decision made at this place from its
    /// first, also one a rewind took back.
    New(u32),
    /// The lowest level.
    Lowest,
    /// The level of an identified block with this identity.
    Known(Hash),
    /// The level the goal names at this place among the levels of no block,
    /// in the order it first names them.
    Goal(u32),
    /// The inner level the decision named at this place.
    Inner(u32),
    /// The level of an instance the checker wrote that the decision named
    /// at this place.
    Written(u32),
}

lus_image::image_enum!(LevelRef {
    0 = New(at),
    1 = Lowest,
    2 = Known(identity),
    3 = Goal(at),
    4 = Inner(at),
    5 = Written(at),
});

/// What a decision gave the level graph and `Cx`, in order.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
struct Made {
    /// How many levels it made.
    fresh: u32,
    /// The pair of each inner level it named: the level of the body, the
    /// mark.
    pairs: Vec<(LevelRef, LevelRef)>,
    /// Each instance the checker wrote that it named: what the instance
    /// mentions (0 global, 1 former) by its identity, and how many levels
    /// it has.
    runs: Vec<(u8, Hash, u32)>,
    /// Each constraint it added: `from + steps <= to`.
    edges: Vec<(LevelRef, LevelRef, u32)>,
    /// Each mark it noted: the mark, the global and the former it mentions
    /// by their identities, the levels of the instance, the global that wrote the mention by its identity,
    /// and where the mark is an inner level, the level of the body and the
    /// mark it is read at.
    #[allow(clippy::type_complexity)]
    marks: Vec<(
        LevelRef,
        (Hash, Option<Hash>),
        Vec<LevelRef>,
        Option<Hash>,
        Option<(LevelRef, LevelRef)>,
    )>,
    /// `(mark, body, level)` of each inner level the graph gave a level.
    inners: Vec<(LevelRef, LevelRef, LevelRef)>,
    /// Each pair of marks found to mark one term.
    links: Vec<(LevelRef, LevelRef)>,
}

lus_image::image_struct!(Made {
    fresh,
    pairs,
    runs,
    edges,
    marks,
    inners,
    links
});

/// The text of a name as the holes print it.
fn text(texts: &[String], name: Name) -> String {
    texts
        .get(name.0 as usize)
        .cloned()
        .unwrap_or_else(|| "_".to_owned())
}

impl State {
    /// The identity of a thing a kept goal names outside itself.
    fn hole_outside(&self, cx: &Cx<'_>, outside: Outside, lowest: Option<LevelId>) -> Option<Hash> {
        match outside {
            Outside::Global(id) => self.elab.things.of(Thing::Global(id)),
            Outside::TypeCon(id) => self.elab.things.of(Thing::TypeCon(id)),
            Outside::Ctor(id) => self.elab.things.of(Thing::Ctor(id)),
            Outside::Level(id) if Some(id) == lowest => Some(lowest_identity()),
            Outside::Level(id) => match self.elab.levels.get(&id) {
                Some(found) if id.index() < lus_term::ids::WRITTEN_BASE => Some(*found),
                // A level of no block before, as one of the statement the
                // goal stands in, counts by where the goal first names it.
                _ => {
                    let mut seen = self.hole_levels.borrow_mut();
                    let at = match seen.iter().position(|level| *level == id) {
                        Some(at) => at,
                        None => {
                            seen.push(id);
                            seen.len() - 1
                        }
                    };
                    Some(hole_level(at))
                }
            },
            Outside::Decided(id) => equations_of(cx)
                .iter()
                .position(|found| *found == id)
                .map(equation_identity),
            Outside::Name(_) => None,
        }
    }
}

impl State {
    /// How a record names the level `id`, for a decision that began at
    /// `before`; `None` for a level it cannot name.
    fn level_ref(&self, id: LevelId, lowest: Option<LevelId>, before: &Before) -> Option<LevelRef> {
        if Some(id) == lowest {
            return Some(LevelRef::Lowest);
        }
        if id.index() < WRITTEN_BASE {
            if id.index() >= before.first {
                return Some(LevelRef::New(id.index() - before.first));
            }
            if let Some(found) = self.elab.levels.get(&id) {
                return Some(LevelRef::Known(*found));
            }
        } else if let Some(at) = id.written_index() {
            if at >= before.named.1 {
                return Some(LevelRef::Written(at - before.named.1));
            }
        } else if let Some(at) = id.inner_index()
            && at >= before.named.0
        {
            return Some(LevelRef::Inner(at - before.named.0));
        }
        let seen = self.hole_levels.borrow();
        let at = seen.iter().position(|level| *level == id)?;
        Some(LevelRef::Goal(u32::try_from(at).ok()?))
    }

    /// The identity of `global`.
    fn global_identity(&self, global: GlobalId) -> Option<Hash> {
        self.elab.things.of(Thing::Global(global))
    }

    /// What a decision that began at `before` gave `levels` and `cx`, as a
    /// record names it; `None` when it gave what a record does not hold.
    fn made(
        &self,
        cx: &Cx<'_>,
        levels: &LevelGraph,
        before: &Before,
        lowest: Option<LevelId>,
    ) -> Option<Made> {
        let since = levels.since(before.mark)?;
        let (pairs, runs) = cx.named_since(before.named);
        let r = |id: LevelId| self.level_ref(id, lowest, before);
        let mut made = Made {
            fresh: since.levels,
            ..Made::default()
        };
        for (level, mark) in pairs {
            made.pairs.push((r(level)?, r(mark)?));
        }
        for (owner, count) in runs {
            let (kind, thing) = match owner {
                Owner::Global(id) => (0, Thing::Global(id)),
                Owner::Former(id) => (1, Thing::TypeCon(id)),
            };
            made.runs.push((kind, self.elab.things.of(thing)?, count));
        }
        for edge in &since.edges {
            if !edge.origin.is_checker() {
                return None;
            }
            made.edges.push((r(edge.from)?, r(edge.to)?, edge.steps));
        }
        for (mark, marked) in &since.notes.marks {
            let instance = marked
                .levels
                .iter()
                .map(|level| r(*level))
                .collect::<Option<_>>()?;
            let written_by = match marked.written_by {
                Some(global) => Some(self.global_identity(global)?),
                None => None,
            };
            let inner_of = match marked.inner_of {
                Some((body, at)) => Some((r(body)?, r(at)?)),
                None => None,
            };
            let former = match marked.former {
                Some(id) => Some(self.elab.things.of(Thing::TypeCon(id))?),
                None => None,
            };
            made.marks.push((
                r(*mark)?,
                (self.global_identity(marked.global)?, former),
                instance,
                written_by,
                inner_of,
            ));
        }
        for (mark, body, level) in &since.notes.inners {
            made.inners.push((r(*mark)?, r(*body)?, r(*level)?));
        }
        for (one, other) in &since.notes.links {
            made.links.push((r(*one)?, r(*other)?));
        }
        Some(made)
    }
}

/// The levels a taken record names: where the levels it made begin, the
/// inner levels and the levels of instances it named, and the levels the
/// goal names.
struct Taken<'a> {
    first: u32,
    lowest: Option<LevelId>,
    inner: Vec<LevelId>,
    written: Vec<LevelId>,
    goal: &'a [LevelId],
    state: &'a State,
}

impl Taken<'_> {
    /// The level of this run `level` names; `None` when it names none, or
    /// one the replay has not named yet.
    fn level(&self, level: LevelRef) -> Option<LevelId> {
        Some(match level {
            LevelRef::New(at) => LevelId::new(self.first.checked_add(at)?),
            LevelRef::Lowest => self.lowest?,
            LevelRef::Known(identity) => *self.state.elab.level_of.get(&identity)?,
            LevelRef::Goal(at) => *self.goal.get(at as usize)?,
            LevelRef::Inner(at) => *self.inner.get(at as usize)?,
            LevelRef::Written(at) => *self.written.get(at as usize)?,
        })
    }

    /// The type former of this run with the identity `identity`.
    fn former(&self, identity: &Hash) -> Option<lus_term::ids::TypeConId> {
        match self.state.elab.things.find(identity)? {
            Thing::TypeCon(id) => Some(id),
            _ => None,
        }
    }

    /// The global of this run with the identity `identity`.
    fn global(&self, identity: &Hash) -> Option<GlobalId> {
        match self.state.elab.things.find(identity)? {
            Thing::Global(id) => Some(id),
            _ => None,
        }
    }
}

/// Whether every level `made` names that is no level it makes or names
/// is one of this run, and every thing it names is: then replaying it
/// cannot fail half way.
fn resolvable(taken: &Taken<'_>, made: &Made, outside: &[LevelRef]) -> bool {
    let named_inner = made.pairs.len();
    let named_written: u64 = made
        .runs
        .iter()
        .map(|(_, _, count)| u64::from(*count))
        .sum();
    let fine = |level: &LevelRef| match *level {
        LevelRef::New(at) => taken
            .first
            .checked_add(at)
            .is_some_and(|end| end < WRITTEN_BASE),
        LevelRef::Inner(at) => (at as usize) < named_inner,
        LevelRef::Written(at) => u64::from(at) < named_written,
        other => taken.level(other).is_some(),
    };
    let pairs = made.pairs.iter().enumerate().all(|(at, (body, mark))| {
        // A pair names only the inner levels named before it.
        let before = |level: &LevelRef| match *level {
            LevelRef::Inner(k) => (k as usize) < at,
            _ => fine(level),
        };
        before(body) && before(mark)
    });
    let runs = made.runs.iter().all(|(kind, identity, _)| {
        matches!(
            (kind, taken.state.elab.things.find(identity)),
            (0, Some(Thing::Global(_))) | (1, Some(Thing::TypeCon(_)))
        )
    });
    // A constraint names levels the graph holds.
    let live = |level: &LevelRef| !matches!(level, LevelRef::New(at) if *at >= made.fresh);
    let edges = made
        .edges
        .iter()
        .all(|(from, to, _)| fine(from) && fine(to) && live(from) && live(to));
    let marks = made
        .marks
        .iter()
        .all(|(mark, global, instance, written_by, inner_of)| {
            fine(mark)
                && taken.global(&global.0).is_some()
                && global
                    .1
                    .as_ref()
                    .is_none_or(|former| taken.former(former).is_some())
                && instance.iter().all(fine)
                && written_by
                    .as_ref()
                    .is_none_or(|by| taken.global(by).is_some())
                && inner_of
                    .as_ref()
                    .is_none_or(|(body, at)| fine(body) && fine(at))
        });
    let inners = made
        .inners
        .iter()
        .all(|(mark, body, level)| fine(mark) && fine(body) && fine(level));
    let links = made
        .links
        .iter()
        .all(|(one, other)| fine(one) && fine(other));
    pairs && runs && edges && marks && inners && links && outside.iter().all(fine)
}

/// The identity of the level a goal names at `at` among the levels of no
/// block, in the order it first names them.
fn hole_level(at: usize) -> Hash {
    Hasher::new("luminus hole level")
        .u64(at as u64)
        .finish_hash()
}

/// The identity of the decided hole of the site a goal reads at `at`, in
/// the order its key first reads them.
fn site_decided(at: usize) -> Hash {
    Hasher::new("luminus hole site decided")
        .u64(at as u64)
        .finish_hash()
}

/// The decided holes the table of builtins holds by their ids.
fn equations_of(cx: &Cx<'_>) -> Vec<DecidedId> {
    super::equations_in(cx.signature().builtins())
        .into_iter()
        .filter_map(|(_, found)| found)
        .collect()
}

impl<'r> HoleRecords<'r> for State {
    fn key(
        &self,
        cx: &mut Cx<'r>,
        texts: &[String],
        closed: TermId,
        site: Option<&HoleSite<'r>>,
        budget: u64,
        lowest: Option<LevelId>,
    ) -> Option<Hash> {
        // What the decision reads beside the goal, as terms over the goal's
        // binders, in the order of the scope: the proof and the type of each
        // hypothesis, and the value of each local definition a branch put in
        // force. A local is its position, and the name a report writes is
        // no part of the key.
        let mut terms = vec![closed];
        let mut defs = Vec::new();
        if let Some(site) = site {
            if !site.defs.is_empty() {
                return None;
            }
            for hypothesis in &site.hypotheses {
                terms.extend([hypothesis.term, hypothesis.ty]);
            }
            for (level, value) in &site.defs_at {
                let term = quote(cx, site.arity, value, QuoteMode::Folded).ok()?;
                defs.push(level.0);
                terms.push(term);
            }
        }
        self.unmatched();
        let paused = lus_term::read_set::pause();
        self.hole_levels.borrow_mut().clear();
        self.hole_decided.borrow_mut().clear();
        self.hole_origins.borrow_mut().clear();
        let table = equations_of(cx);
        // A decided hole of the site counts by its goal, its hypotheses and
        // its evidence, and the record names it by where the key first
        // reads it: a decision that reads it gives a term that shares it.
        let identified = |id: DecidedId| {
            if table.contains(&id) {
                return true;
            }
            let mut seen = self.hole_decided.borrow_mut();
            if !seen.contains(&id) {
                seen.push(id);
            }
            false
        };
        let name_text = |name: Name| text(texts, name);
        let identify = |outside: Outside| self.hole_outside(cx, outside, lowest);
        // A place in the source counts by where the key first reads it.
        let place = |origin: Origin| {
            if origin.is_checker() {
                return None;
            }
            let mut seen = self.hole_origins.borrow_mut();
            let at = match seen.iter().position(|found| *found == origin) {
                Some(at) => at,
                None => {
                    seen.push(origin);
                    seen.len() - 1
                }
            };
            Some((u32::try_from(at).ok()?, 0))
        };
        let mut export = Export::new(cx.store(), &name_text, &identified)
            .with_identities(&identify)
            .with_places(&place);
        let mut hasher = Hasher::new("luminus hole key");
        let Some(chain) = self.hole_chain.get() else {
            lus_term::read_set::resume(paused);
            return None;
        };
        hasher.hash(&chain).u64(budget).u64(terms.len() as u64);
        let mut whole = true;
        for term in terms {
            match export.term(term).ok().and_then(|at| export.hash_of(at)) {
                Some(found) => {
                    hasher.hash(&found);
                }
                None => whole = false,
            }
        }
        for level in defs {
            hasher.u32(level);
        }
        let unidentified = export.unidentified();
        lus_term::read_set::resume(paused);
        (whole && !unidentified).then(|| hasher.finish_hash())
    }

    fn take(
        &self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        texts: &[String],
        key: &Hash,
        lowest: Option<LevelId>,
    ) -> Option<(TermId, GoalKind)> {
        let bytes = self.cache.store.result(key)?;
        self.hole_found.set(Some(*key));
        let mut reader = Reader::new(&bytes);
        let record = HoleRecord::get(&mut reader).ok()?;
        if self.cache.verify {
            // The goal is decided, and what it keeps compared with this.
            *self.hole_would.borrow_mut() = Some((*key, bytes.to_vec()));
            return None;
        }
        let table = equations_of(cx);

        // Everything outside the decision is found first, so a record that
        // names what this run lacks changes nothing.
        let goal = self.hole_levels.borrow().clone();
        let mut taken = Taken {
            first: levels.level_count(),
            lowest,
            inner: Vec::new(),
            written: Vec::new(),
            goal: &goal,
            state: self,
        };
        if !resolvable(&taken, &record.made, &record.levels) {
            return None;
        }
        let mut names = record.names.iter();
        let mut outside = Vec::with_capacity(record.outside.len());
        for (kind, identity) in &record.outside {
            let index = match kind {
                // A name is for printing: one of a text the run has no name
                // for prints as no name.
                4 => {
                    let text = names.next()?;
                    texts
                        .iter()
                        .position(|found| found == text)
                        .and_then(|at| u32::try_from(at).ok())
                        .unwrap_or(0)
                }
                // A level is found once the decision is given again.
                3 => 0,
                6 => {
                    let site = self.hole_decided.borrow();
                    let at = (0..site.len()).find(|at| site_decided(*at) == *identity)?;
                    site.get(at)?.index()
                }
                5 => table
                    .get((0..table.len()).find(|at| equation_identity(*at) == *identity)?)?
                    .index(),
                _ => match self.elab.things.find(identity)? {
                    Thing::Global(id) if *kind == 0 => id.index(),
                    Thing::TypeCon(id) if *kind == 1 => id.index(),
                    Thing::Ctor(id) if *kind == 2 => id.index(),
                    _ => return None,
                },
            };
            outside.push(index);
        }
        let piece = PieceImage::read(&record.piece.0)?;
        let origins = {
            let seen = self.hole_origins.borrow();
            piece
                .places
                .iter()
                .map(|(at, _)| seen.get(*at as usize).copied())
                .collect::<Option<Vec<Origin>>>()?
        };

        // What the decision gave, in its order.
        let mark = levels.mark();
        let made = &record.made;
        for _ in 0..made.fresh {
            levels.fresh();
        }
        for (body, at) in &made.pairs {
            let name = cx.inner_level(taken.level(*body)?, taken.level(*at)?);
            taken.inner.push(name);
        }
        for (kind, identity, count) in &made.runs {
            let owner = match self.elab.things.find(identity)? {
                Thing::Global(id) if *kind == 0 => Owner::Global(id),
                Thing::TypeCon(id) if *kind == 1 => Owner::Former(id),
                _ => return None,
            };
            taken.written.extend(cx.name_instance(owner, *count));
        }
        let replayed = (|| {
            for (from, to, steps) in &made.edges {
                let (from, to) = (taken.level(*from)?, taken.level(*to)?);
                levels.add_steps(from, to, *steps, Origin::CHECKER).ok()?;
            }
            let mut notes = Notes::default();
            for (at, global, instance, written_by, inner_of) in &made.marks {
                let marked = Marked {
                    global: taken.global(&global.0)?,
                    former: match &global.1 {
                        Some(identity) => Some(taken.former(identity)?),
                        None => None,
                    },
                    levels: instance
                        .iter()
                        .map(|level| taken.level(*level))
                        .collect::<Option<_>>()?,
                    written_by: match written_by {
                        Some(by) => Some(taken.global(by)?),
                        None => None,
                    },
                    inner_of: match inner_of {
                        Some((body, mark)) => Some((taken.level(*body)?, taken.level(*mark)?)),
                        None => None,
                    },
                };
                notes.marks.push((taken.level(*at)?, marked));
            }
            for (at, body, level) in &made.inners {
                notes
                    .inners
                    .push((taken.level(*at)?, taken.level(*body)?, taken.level(*level)?));
            }
            for (one, other) in &made.links {
                notes.links.push((taken.level(*one)?, taken.level(*other)?));
            }
            levels.take_notes(notes);
            let mut found = record.levels.iter();
            for ((kind, _), index) in record.outside.iter().zip(outside.iter_mut()) {
                if *kind == 3 {
                    *index = taken.level(*found.next()?)?.index();
                }
            }
            cx.store_mut().import_image(piece, &outside, &origins).ok()
        })();
        let Some(imported) = replayed else {
            levels.rewind(mark);
            return None;
        };
        self.holes_taken.set(self.holes_taken.get() + 1);
        Some((imported.term(record.root), record.kind))
    }

    fn decided(&self, key: Option<&Hash>) {
        let chain = self.hole_chain.get().zip(key).map(|(chain, key)| {
            Hasher::new("luminus hole chain")
                .hash(&chain)
                .hash(key)
                .finish_hash()
        });
        self.hole_chain.set(chain);
    }

    fn goal_named(&self) -> GoalNamed {
        GoalNamed {
            levels: self.hole_levels.borrow().clone(),
            decided: self.hole_decided.borrow().clone(),
            origins: self.hole_origins.borrow().clone(),
        }
    }

    fn set_goal_named(&self, named: GoalNamed) {
        *self.hole_levels.borrow_mut() = named.levels;
        *self.hole_decided.borrow_mut() = named.decided;
        *self.hole_origins.borrow_mut() = named.origins;
    }

    fn keep(
        &self,
        cx: &Cx<'r>,
        levels: &LevelGraph,
        before: &Before,
        (key, term, kind): (&Hash, TermId, GoalKind),
        texts: &[String],
        lowest: Option<LevelId>,
    ) {
        let paused = lus_term::read_set::pause();
        let made = self.made(cx, levels, before, lowest);
        let table = equations_of(cx);
        let site = self.hole_decided.borrow().clone();
        let identified = |id: DecidedId| table.contains(&id) || site.contains(&id);
        let name_text = |name: Name| text(texts, name);
        // A place the term comes from is one the goal or its site comes
        // from, by where the key first read it.
        let origins = self.hole_origins.borrow().clone();
        let elsewhere = std::cell::Cell::new(false);
        let place = |origin: Origin| {
            if origin.is_checker() {
                return None;
            }
            let at = origins.iter().position(|found| *found == origin);
            elsewhere.set(elsewhere.get() || at.is_none());
            Some((u32::try_from(at?).ok()?, 0))
        };
        let mut export = Export::new(cx.store(), &name_text, &identified)
            .without_hashes()
            .with_places(&place);
        let root = export.term(term).ok();
        let mut outside = Vec::new();
        let mut names = Vec::new();
        let mut level_refs = Vec::new();
        let mut known = made.is_some();
        for found in export.outside_list() {
            match *found {
                Outside::Name(name) => {
                    outside.push((4, Hash::default()));
                    names.push(text(texts, name));
                }
                Outside::Decided(id) if !table.contains(&id) => {
                    match site.iter().position(|found| *found == id) {
                        Some(at) => outside.push((6, site_decided(at))),
                        None => known = false,
                    }
                }
                Outside::Level(id) => {
                    outside.push((3, Hash::default()));
                    match self.level_ref(id, lowest, before) {
                        Some(level) => level_refs.push(level),
                        None => known = false,
                    }
                }
                other => {
                    let kind = match other {
                        Outside::Global(_) => 0,
                        Outside::TypeCon(_) => 1,
                        Outside::Ctor(_) => 2,
                        _ => 5,
                    };
                    match self.hole_outside(cx, other, lowest) {
                        Some(identity) => outside.push((kind, identity)),
                        None => known = false,
                    }
                }
            }
        }
        let piece = export.finish();
        lus_term::read_set::resume(paused);
        let known = known && !elsewhere.get();
        let (Some(root), Some(made), true) = (root, made, known) else {
            return;
        };
        let mut image = Writer::new();
        piece.put(&mut image);
        let Ok(piece) = image.finish() else {
            return;
        };
        let record = HoleRecord {
            kind,
            outside,
            names,
            levels: level_refs,
            root,
            piece: lus_image::Bytes(piece),
            made,
        };
        let mut writer = Writer::new();
        record.put(&mut writer);
        let Ok(bytes) = writer.finish() else {
            return;
        };
        if self.cache.verify {
            let would = self.hole_would.borrow_mut().take();
            if let Some((_, held)) = would.filter(|(at, _)| at == key)
                && let Some(why) = record_difference(&held, &record)
            {
                self.cache.differ(format!(
                    "{}: goal {}: a record would be taken, and the decision {why}",
                    self.statement_name(),
                    short(key)
                ));
            }
            return;
        }
        if self.hole_found.get() == Some(*key) {
            return;
        }
        self.cache.store.keep(key, bytes);
        self.holes_kept.set(self.holes_kept.get() + 1);
    }
}

impl State {
    /// Under `verify`, notes a record that would have been taken for a goal
    /// whose decision kept none.
    fn unmatched(&self) {
        if let Some((key, _)) = self.hole_would.borrow_mut().take() {
            self.cache.differ(format!(
                "{}: goal {}: a record would be taken, and the decision keeps none",
                self.statement_name(),
                short(&key)
            ));
        }
    }
}

impl State {
    /// The name of the statement being elaborated, to say.
    fn statement_name(&self) -> &str {
        self.current().map_or("", |current| current.name.as_str())
    }
}

/// The first bytes of `key`, to name a goal by.
fn short(key: &Hash) -> String {
    key.as_bytes()
        .iter()
        .take(6)
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

/// How the record a decision would keep differs from the one `held` holds,
/// when it does.
fn record_difference(held: &[u8], made: &HoleRecord) -> Option<String> {
    let Some(was) = HoleRecord::get(&mut Reader::new(held)).ok() else {
        return Some("finds a record that cannot be read".to_owned());
    };
    let fields = [
        ("kind", was.kind == made.kind),
        ("things", was.outside == made.outside),
        ("names", was.names == made.names),
        ("term levels", was.levels == made.levels),
        (
            "term",
            was.root == made.root && same_ops(&was.piece.0, &made.piece.0),
        ),
        ("fresh levels", was.made.fresh == made.made.fresh),
        ("inner names", was.made.pairs == made.made.pairs),
        ("instances", was.made.runs == made.made.runs),
        ("edges", was.made.edges == made.made.edges),
        ("marks", was.made.marks == made.made.marks),
        ("inners", was.made.inners == made.made.inners),
        ("links", was.made.links == made.made.links),
    ];
    let differ: Vec<&str> = fields
        .iter()
        .filter(|(_, same)| !same)
        .map(|(name, _)| *name)
        .collect();
    (!differ.is_empty()).then(|| format!("makes other {}", differ.join(", ")))
}

/// Whether two pieces hold the same ops and places: what they list outside
/// is by the ids of the run that wrote them, which the records name apart.
fn same_ops(one: &[u8], other: &[u8]) -> bool {
    let read = |bytes: &[u8]| lus_term::store::portable::Piece::get(&mut Reader::new(bytes)).ok();
    match (read(one), read(other)) {
        (Some(one), Some(other)) => {
            one.ops == other.ops && one.places == other.places && one.placed == other.placed
        }
        _ => one == other,
    }
}
