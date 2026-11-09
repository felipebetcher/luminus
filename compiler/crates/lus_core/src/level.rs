//! Universe levels: the graph of constraints and its check.
//!
//! `lang.md` 1.4 is the specification. Checking a program collects
//! `a + k <= b` between the levels its `Type`s stand for: `a <= b` for no
//! step, `a < b` for one. The program is accepted when no cycle of the graph
//! takes a step. A cycle of `<=` only says that those levels are equal,
//! which is fine. The lowest level is below every level, with no edge
//! written for it: a step into a level that is at most the lowest one goes
//! around a cycle through it.
//!
//! These are the constraints of Bezem and Coquand (TCS 2022) with one
//! premise each, where the least model is the longest path and a loop is a
//! cycle that takes a step. Whether a model exists is the kernel's check
//! (`lus_kernel::level::check_global`); [`LevelGraph::read_through`] reads
//! what the constraints say of some levels once the others are read
//! through.
//!
//! Nothing here recurses on the Rust stack and nothing here reads a hash map,
//! so a program with a long chain of levels is checked without a deep stack
//! and the answer of two equal runs is the same.

use std::collections::BTreeMap;

use crate::components::components;
use crate::count;
use lus_term::error::CoreError;
use lus_term::ids::{LevelId, Origin};

/// One constraint between two levels, `from + steps <= to`, with the use
/// that made it.
///
/// # Mirrors
///
/// `lus_kernel::level::Constraint` checks this again: one step between two
/// levels, strict or not, with the place that asked for it (`lang.md` 1.4).
///
/// # Called by
///
/// [`LevelGraph::add_le`], [`LevelGraph::add_lt`], [`LevelGraph::add_eq`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LevelEdge {
    /// The smaller side.
    pub from: LevelId,
    /// The larger side.
    pub to: LevelId,
    /// How many levels `to` is at least above `from`: 0 for `from <= to`,
    /// 1 for `from < to`.
    pub steps: u32,
    /// The use that made this constraint.
    pub origin: Origin,
}

/// What the constraints from some edge on say of the levels that stay, once
/// the others are read through: [`LevelGraph::read_through`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Reading {
    /// The levels the edges touch and those asked for, by class: the levels
    /// of one class are equal around a cycle of `<=`. A class comes after
    /// every class below it, and its members in the order of their numbers.
    pub classes: Vec<Vec<LevelId>>,
    /// For each class, the level that stands for it: the first of its levels
    /// that stays, or `None` where each is read through.
    pub heads: Vec<Option<LevelId>>,
    /// For each class, the levels that stand for the classes that stay
    /// nearest below it, along a path whose inner levels are read through,
    /// with the most steps of such a path: `below + steps <= level` for each
    /// level of the class. What stays below one of those is below the class
    /// through it, and is not listed again.
    pub below: Vec<BTreeMap<LevelId, u32>>,
}

/// A point in the history of a [`LevelGraph`], which the graph can be taken
/// back to: how many levels and how many constraints it held.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LevelMark {
    levels: usize,
    edges: usize,
    bottom: Option<LevelId>,
    marks: usize,
    inners: usize,
    links: usize,
    written: usize,
}

/// How far the graph has noted marks, inner levels and links: a point that
/// [`LevelGraph::notes_since`] reads from.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct NotesAt {
    marks: usize,
    inners: usize,
    links: usize,
}

/// What the graph noted besides levels and constraints (`lang.md` 1.4): the
/// marks, each inner level made, by its mark and the level of the body it
/// reads, and the marks found to mark one term. A run that takes a
/// statement in place of checking it notes them again
/// ([`LevelGraph::take_notes`]).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Notes {
    /// Each mark and the mention it marks.
    pub marks: Vec<(LevelId, Marked)>,
    /// `(mark, body, level)`: the level made for `body` read at `mark`.
    pub inners: Vec<(LevelId, LevelId, LevelId)>,
    /// Pairs of marks of one term.
    pub links: Vec<(LevelId, LevelId)>,
}

/// What a graph took on since a mark, which a run that takes a decided
/// goal in place of deciding it gives the graph again: the levels made, in
/// order from the mark, the constraints added and the notes.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Since {
    /// How many levels were made.
    pub levels: u32,
    /// Each constraint added, in order.
    pub edges: Vec<LevelEdge>,
    /// The marks, inner levels and links noted.
    pub notes: Notes,
}

/// The constraints between the universe levels of one program.
///
/// Levels are made by [`LevelGraph::fresh`], constraints by the `add_*`
/// functions, and the kernel's check of levels answers whether the program
/// is accepted.
///
/// # Invariants
///
/// `out[l]` lists, in the order they were added, the places in `edges` of the
/// constraints that leave level `l`; its length is the number of levels. Every
/// place in `out` is below the length of `edges`. [`LevelGraph::rewind`] keeps
/// both in step.
///
/// # Mirrors
///
/// `lus_kernel::level::Graph` checks this again: the graph of level constraints
/// of a whole program (`lang.md` 1.4).
///
/// # Called by
///
/// `crate::conv::Conversion`, `lus_elab::ctx::Ctx`.
#[derive(Default)]
pub struct LevelGraph {
    /// Every constraint, in the order it was added.
    edges: Vec<LevelEdge>,
    /// Each constraint of `edges` by its ends and steps: one asked again,
    /// as a conversion that ran again asks it, is not added twice.
    edge_set: lus_term::ids::IdSet<(LevelId, LevelId, u32)>,
    /// For each level, the places in `edges` of the constraints that leave it,
    /// in the order they were added. `LevelId` indexes this, so its length is
    /// also the number of levels.
    out: Vec<Vec<u32>>,
    /// The lowest level, once one was asked for: every level is at least it,
    /// with no edge written for that (`lang.md` 1.4).
    bottom: Option<LevelId>,
    /// The level [`LevelGraph::above`] made for each list of parts, sorted:
    /// the same parts give the same level, in one statement.
    aboves: BTreeMap<Vec<(LevelId, u32)>, LevelId>,
    /// The first level of the statement being checked: a level `above`
    /// made before it belongs to another statement, which may give it new
    /// levels at each mention, so it is not given again.
    statement: u32,
    /// What each mark the run wrote marks: the mention of a definition with
    /// inner levels (`lang.md` 1.4).
    marks: BTreeMap<LevelId, Marked>,
    /// The marks in the order they were noted, to take back.
    marks_log: Vec<LevelId>,
    /// The level of the graph each inner level stands at, by its mark and
    /// the level of the body it reads.
    inners: BTreeMap<(LevelId, LevelId), LevelId>,
    /// The inner levels in the order they were given a level, to take back.
    inners_log: Vec<(LevelId, LevelId)>,
    /// The pairs of marks that conversion found to mark one term: their
    /// inner levels are one (`lang.md` 1.4). Each pair is under both marks.
    links: BTreeMap<LevelId, Vec<LevelId>>,
    /// The pairs in the order they were linked, to take back.
    links_log: Vec<(LevelId, LevelId)>,
    /// The level of the graph each level of an instance the checker wrote
    /// stands at, by its place among those [`crate::eval::Cx`] named
    /// (`crate::make`), once the graph read it.
    written: Vec<Option<LevelId>>,
    /// The instances in the order they were given levels, by their first
    /// named level and their length, to take back.
    written_log: Vec<(u32, u32)>,
    /// For each definition read at a mark, the constraints of its scheme
    /// between its own and inner levels, by the level: the other end, the
    /// steps, and whether the level is the smaller side. A scheme does not
    /// change once its statement ended, and only then is it read here.
    within_index: BTreeMap<lus_term::ids::GlobalId, std::rc::Rc<WithinIndex>>,
    /// For each definition two marks of were linked, the paths of its
    /// scheme from one own level to another through its inner levels, by
    /// their places ([`LevelGraph::through_inner`]).
    #[allow(clippy::type_complexity)]
    paths_index: BTreeMap<
        (lus_term::ids::GlobalId, Option<lus_term::ids::TypeConId>),
        std::rc::Rc<Vec<(usize, usize, u32)>>,
    >,
}

/// The constraints between the own and the inner levels of a definition, by
/// level.
type WithinIndex = BTreeMap<LevelId, Vec<(LevelId, u32, bool)>>;

/// The mention a mark marks: the definition, the levels of its instance, and
/// the global whose statement wrote it once that statement ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Marked {
    /// The definition mentioned.
    pub global: lus_term::ids::GlobalId,
    /// The levels of the instance, one for each own level of the definition.
    pub levels: Vec<LevelId>,
    /// The global whose statement wrote the mention, once it ended.
    pub written_by: Option<lus_term::ids::GlobalId>,
    /// The former mentioned, where the mention is of a former or of one of
    /// its constructors: its context is the one the mark reads.
    pub former: Option<lus_term::ids::TypeConId>,
    /// Where the mark is an inner level, the level of the body it reads and
    /// the mark of the mention it is read at.
    pub inner_of: Option<(LevelId, LevelId)>,
}

impl LevelGraph {
    /// A graph with no level and no constraint.
    pub fn new() -> Self {
        LevelGraph::default()
    }

    /// A new level, under no constraint yet.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::fresh_level`, [`crate::check::typing::type_of_at`].
    pub fn fresh(&mut self) -> LevelId {
        let id = LevelId::new(count(self.out.len()));
        self.out.push(Vec::new());
        id
    }

    /// Records `a <= b`: a type at level `a` used where one at level `b` is
    /// expected. A level this graph did not make adds nothing and gives
    /// `CoreError::BadId`.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::level_le`.
    pub fn add_le(&mut self, a: LevelId, b: LevelId, origin: Origin) -> Result<(), CoreError> {
        self.add(a, b, 0, origin)
    }

    /// Records `a < b`: a type at level `a` used as a value of a type at level
    /// `b`. A level this graph did not make adds nothing and gives
    /// `CoreError::BadId`.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::level_lt`.
    pub fn add_lt(&mut self, a: LevelId, b: LevelId, origin: Origin) -> Result<(), CoreError> {
        self.add(a, b, 1, origin)
    }

    /// Records `a + steps <= b`: a level at least `steps` above `a`, as the
    /// scheme of a mention asks. A level this graph did not make adds
    /// nothing and gives `CoreError::BadId`.
    ///
    /// # Called by
    ///
    /// [`crate::instance::mention`], and the cache of the elaborator where it
    /// takes a statement.
    pub fn add_steps(
        &mut self,
        a: LevelId,
        b: LevelId,
        steps: u32,
        origin: Origin,
    ) -> Result<(), CoreError> {
        self.add(a, b, steps, origin)
    }

    /// Records `a = b` as the two edges `a <= b` and `b <= a`, in that order.
    /// A level this graph did not make adds neither and gives
    /// `CoreError::BadId`.
    ///
    /// # Cost
    ///
    /// Reads both ends, then pushes an edge for each direction not held
    /// already. Constant time, amortised.
    ///
    /// # Called by
    ///
    /// `crate::conv::Conversion::flush`.
    pub fn add_eq(&mut self, a: LevelId, b: LevelId, origin: Origin) -> Result<(), CoreError> {
        // Both ends are read first, so a bad id never leaves half an equality
        // in the graph.
        if !self.holds(a) || !self.holds(b) {
            return Err(CoreError::BadId);
        }
        self.add(a, b, 0, origin)?;
        self.add(b, a, 0, origin)
    }

    /// The point the graph stands at now, for [`LevelGraph::rewind`].
    ///
    /// # Cost
    ///
    /// Constant time: it reads two lengths and copies nothing.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::checkpoint`, `crate::check::nosize::matched`.
    pub fn mark(&self) -> LevelMark {
        LevelMark {
            levels: self.out.len(),
            edges: self.edges.len(),
            bottom: self.bottom,
            marks: self.marks_log.len(),
            inners: self.inners_log.len(),
            links: self.links_log.len(),
            written: self.written_log.len(),
        }
    }

    /// Takes back every level and every constraint added since `mark`. A
    /// comparison that only asks, and whose answer may be thrown away, leaves
    /// nothing behind this way, at the cost of what it added and no more.
    ///
    /// # Cost
    ///
    /// Pops one place per edge added since `mark`, so linear in the edges added
    /// since, and constant when nothing was added. It never walks the edges before
    /// the mark.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::go_back`, `crate::check::nosize::matched`.
    pub fn rewind(&mut self, mark: LevelMark) {
        for (first, len) in self
            .written_log
            .drain(mark.written.min(self.written_log.len())..)
        {
            for at in first..first.saturating_add(len) {
                if let Some(slot) = self.written.get_mut(at as usize) {
                    *slot = None;
                }
            }
        }
        for key in self
            .inners_log
            .drain(mark.inners.min(self.inners_log.len())..)
        {
            self.inners.remove(&key);
        }
        for key in self.marks_log.drain(mark.marks.min(self.marks_log.len())..) {
            self.marks.remove(&key);
        }
        for (one, other) in self.links_log.drain(mark.links.min(self.links_log.len())..) {
            for (from, to) in [(one, other), (other, one)] {
                if let Some(list) = self.links.get_mut(&from) {
                    list.retain(|&linked| linked != to);
                }
            }
        }
        if mark.edges >= self.edges.len() && mark.levels >= self.out.len() {
            return;
        }
        // Each list holds places in the order the edges were added, so the
        // place of an edge taken back is at the end of the list it leaves.
        for edge in self.edges.iter().skip(mark.edges) {
            if let Some(list) = self.out.get_mut(edge.from.index() as usize) {
                list.pop();
            }
            self.edge_set.remove(&(edge.from, edge.to, edge.steps));
        }
        self.edges.truncate(mark.edges);
        self.out.truncate(mark.levels);
        self.bottom = mark.bottom;
        let levels = count(mark.levels);
        self.aboves.retain(|_, level| level.index() < levels);
    }

    /// The least level at least `steps` above each of `parts` (`lang.md`
    /// 1.4): the one part where there is one with no step, the lowest level
    /// where there is none, and otherwise one level with a constraint from
    /// each part and no other bound from below, which stands for their
    /// greatest. A level twice counts once, at its most steps, and the same
    /// parts give the same level. It is the level of a function type and of a
    /// tuple type, of the type of a sort, and the least a level a statement
    /// made can be named at. A type at one level is a type at every level
    /// above, so a constraint may name it on either side.
    ///
    /// # Cost
    ///
    /// A sort of the parts and one lookup; the first time, one level and one
    /// constraint for each part.
    ///
    /// # Called by
    ///
    /// `lus_elab::generalize::least_levels`, `lus_elab::ctx::Ctx::greatest_below`,
    /// [`crate::check::written`].
    pub fn above(
        &mut self,
        parts: &[(LevelId, u32)],
        origin: Origin,
    ) -> Result<LevelId, CoreError> {
        let mut sorted = parts.to_vec();
        sorted.sort_unstable();
        let mut kept: Vec<(LevelId, u32)> = Vec::with_capacity(sorted.len());
        for part in sorted {
            match kept.last_mut() {
                Some(last) if last.0 == part.0 => last.1 = last.1.max(part.1),
                _ => kept.push(part),
            }
        }
        match kept.as_slice() {
            [] => return Ok(self.bottom()),
            [(level, 0)] => return Ok(*level),
            _ => {}
        }
        if let Some(&level) = self.aboves.get(&kept)
            && level.index() >= self.statement
        {
            return Ok(level);
        }
        let level = self.fresh();
        for &(part, steps) in &kept {
            self.add(part, level, steps, origin)?;
        }
        self.aboves.insert(kept, level);
        Ok(level)
    }

    /// Gives the instance the checker wrote from the named level `first` on
    /// its levels of the graph, asked for the first time: a new level for
    /// each own level of the scheme of `owner`, with the constraints of the
    /// scheme put on them and the mark noted ([`crate::instance::mention`]).
    ///
    /// # Cost
    ///
    /// [`crate::instance::mention`].
    fn written_instance(
        &mut self,
        cx: &crate::eval::Cx<'_>,
        owner: crate::make::Owner,
        first: u32,
    ) -> Result<Vec<LevelId>, CoreError> {
        let Some((scheme, global)) = crate::make::scheme_of(cx.signature(), owner) else {
            return Err(CoreError::BadId);
        };
        let former = match owner {
            crate::make::Owner::Former(id) => Some(id),
            crate::make::Owner::Global(_) => None,
        };
        let renamed = crate::instance::mention_of(self, scheme, (global, former), Origin::CHECKER)?;
        let nodes: Vec<LevelId> = scheme
            .levels
            .iter()
            .map(|own| renamed.get(own).copied().unwrap_or(*own))
            .collect();
        let end = (first as usize).saturating_add(nodes.len());
        if self.written.len() < end {
            self.written.resize(end, None);
        }
        for (at, &node) in nodes.iter().enumerate() {
            self.written[first as usize + at] = Some(node);
        }
        self.written_log.push((first, crate::count(nodes.len())));
        Ok(nodes)
    }

    /// Notes that `mark` marks a mention of `global` at the instance
    /// `levels` (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// One insertion into the table of marks.
    ///
    /// # Called by
    ///
    /// [`crate::instance::mention`].
    pub fn note_mark(
        &mut self,
        mark: LevelId,
        (global, former): (lus_term::ids::GlobalId, Option<lus_term::ids::TypeConId>),
        levels: Vec<LevelId>,
    ) {
        self.marks.insert(
            mark,
            Marked {
                global,
                former,
                levels,
                written_by: None,
                inner_of: None,
            },
        );
        self.marks_log.push(mark);
    }

    /// What the graph took on since `mark`. `None` when it also took on
    /// what giving levels and constraints again would not give: the lowest
    /// level, a level [`LevelGraph::above`] keeps for its parts, or the
    /// levels of an instance the checker wrote.
    ///
    /// # Cost
    ///
    /// One copy of each constraint added since, one walk of the levels
    /// `above` keeps, and [`LevelGraph::notes_since`].
    pub fn since(&self, mark: LevelMark) -> Option<Since> {
        let first = count(mark.levels);
        let changed = self.bottom != mark.bottom
            || self.written_log.len() != mark.written
            || self.aboves.values().any(|level| level.index() >= first);
        if changed {
            return None;
        }
        Some(Since {
            levels: count(self.out.len().saturating_sub(mark.levels)),
            edges: self.edges.get(mark.edges..).unwrap_or(&[]).to_vec(),
            notes: self.notes_since(NotesAt {
                marks: mark.marks,
                inners: mark.inners,
                links: mark.links,
            }),
        })
    }

    /// How far the graph has noted marks, inner levels and links.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn notes_at(&self) -> NotesAt {
        NotesAt {
            marks: self.marks_log.len(),
            inners: self.inners_log.len(),
            links: self.links_log.len(),
        }
    }

    /// The marks, inner levels and links noted since `at` and still held.
    ///
    /// # Cost
    ///
    /// One lookup for each mark and each inner level noted since.
    pub fn notes_since(&self, at: NotesAt) -> Notes {
        let mut notes = Notes::default();
        let mut seen = std::collections::BTreeSet::new();
        for &mark in self.marks_log.get(at.marks..).unwrap_or(&[]) {
            if seen.insert(mark)
                && let Some(marked) = self.marks.get(&mark)
            {
                notes.marks.push((mark, marked.clone()));
            }
        }
        for &(mark, body) in self.inners_log.get(at.inners..).unwrap_or(&[]) {
            if let Some(&level) = self.inners.get(&(mark, body)) {
                notes.inners.push((mark, body, level));
            }
        }
        notes.links = self.links_log.get(at.links..).unwrap_or(&[]).to_vec();
        notes
    }

    /// Notes `notes` again, as the run that made them noted them.
    ///
    /// # Cost
    ///
    /// One insertion for each mark, inner level and link of `notes`.
    pub fn take_notes(&mut self, notes: Notes) {
        for (mark, marked) in notes.marks {
            self.marks.insert(mark, marked);
            self.marks_log.push(mark);
        }
        for (mark, body, level) in notes.inners {
            self.inners.insert((mark, body), level);
            self.inners_log.push((mark, body));
        }
        for (one, other) in notes.links {
            if self.linked(one, other) {
                continue;
            }
            self.links.entry(one).or_default().push(other);
            self.links.entry(other).or_default().push(one);
            self.links_log.push((one, other));
        }
    }

    /// The marks noted from the level `first` on that no other block wrote,
    /// which the block of `global` wrote: they are its now.
    ///
    /// # Cost
    ///
    /// One walk of the marks noted from `first` on.
    ///
    /// # Called by
    ///
    /// `lus_elab::generalize::close`.
    pub fn marks_written(
        &mut self,
        first: u32,
        global: lus_term::ids::GlobalId,
    ) -> Vec<(LevelId, Marked)> {
        let mut found = Vec::new();
        for (&mark, marked) in self.marks.range(LevelId::new(first)..) {
            // A mark another block wrote is that block's.
            let other = marked.written_by.is_some_and(|writer| writer != global);
            if marked.inner_of.is_none() && !other {
                found.push((mark, marked.clone()));
            }
        }
        for (mark, _) in &found {
            if let Some(marked) = self.marks.get_mut(mark) {
                marked.written_by = Some(global);
            }
        }
        found
    }

    /// Reads the instances the marks from the level `first` on stand for at
    /// the levels the terms of their statement name once it ended: each
    /// level resolved, then as `renamed` names it anew (`lang.md` 1.4). An
    /// inner level read at one of them later reads its instance so.
    ///
    /// # Cost
    ///
    /// One [`LevelGraph::resolve`] and one lookup for each level of each
    /// mark noted from `first` on.
    ///
    /// # Called by
    ///
    /// `lus_elab::generalize::close`.
    pub fn rename_marks(
        &mut self,
        cx: &crate::eval::Cx<'_>,
        first: u32,
        renamed: &BTreeMap<LevelId, LevelId>,
    ) -> Result<(), CoreError> {
        let marks: Vec<LevelId> = self.marks_from(first);
        for mark in marks {
            let Some(marked) = self.marks.get(&mark).cloned() else {
                continue;
            };
            let mut levels = Vec::with_capacity(marked.levels.len());
            for level in marked.levels {
                let level = self.resolve(cx, level)?;
                levels.push(*renamed.get(&level).unwrap_or(&level));
            }
            if let Some(slot) = self.marks.get_mut(&mark) {
                slot.levels = levels;
            }
        }
        Ok(())
    }

    /// The marks the run wrote from the level `first` on.
    ///
    /// # Cost
    ///
    /// One range of the map of marks: logarithmic in the marks, and linear
    /// in those it gives.
    pub fn marks_from(&self, first: u32) -> Vec<LevelId> {
        self.marks
            .range(LevelId::new(first)..)
            .map(|(&mark, _)| mark)
            .collect()
    }

    /// The inner levels of the graph made from the level `first` on, each by
    /// its mark and the level of the body it reads, where the mark chain
    /// ends at a mark the statement wrote: those are levels of the statement
    /// too (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// One lookup for each inner level made since the statement began.
    pub fn inners_from(&self, first: u32, logged: usize) -> Vec<((LevelId, LevelId), LevelId)> {
        self.inners_log
            .get(logged.min(self.inners_log.len())..)
            .unwrap_or(&[])
            .iter()
            .filter_map(|key| self.inners.get(key).map(|&node| (*key, node)))
            .filter(|(_, node)| node.index() >= first)
            .collect()
    }

    /// Notes that conversion found the mentions `one` and `other` mark to be
    /// one term: each inner level read at one is the one read at the other
    /// (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// The inner levels made at `one`, and one equality for each also made at
    /// `other`.
    ///
    /// # Called by
    ///
    /// `crate::conv::Conversion::flush`.
    pub fn link_marks(
        &mut self,
        cx: &crate::eval::Cx<'_>,
        one: LevelId,
        other: LevelId,
        origin: Origin,
    ) -> Result<(), CoreError> {
        let one = self.resolve(cx, one)?;
        let other = self.resolve(cx, other)?;
        // Two marks linked before are linked still: each inner level made
        // since was made one with those of the marks it is linked to.
        if one == other || self.linked(one, other) {
            return Ok(());
        }
        let mine: Vec<(LevelId, LevelId)> = self
            .inners
            .range((one, LevelId::new(0))..)
            .take_while(|((mark, _), _)| *mark == one)
            .map(|(&(_, body), &node)| (body, node))
            .collect();
        for (body, node) in mine {
            if let Some(&theirs) = self.inners.get(&(other, body)) {
                self.add_eq(node, theirs, origin)?;
            }
        }
        self.across_marks(cx, one, other, origin)?;
        self.links.entry(one).or_default().push(other);
        self.links.entry(other).or_default().push(one);
        self.links_log.push((one, other));
        Ok(())
    }

    /// Whether the marks `one` and `other` are linked.
    ///
    /// # Cost
    ///
    /// One walk of the marks linked to `one`.
    fn linked(&self, one: LevelId, other: LevelId) -> bool {
        self.links
            .get(&one)
            .is_some_and(|list| list.contains(&other))
    }

    /// The level of the graph `level` stands at: itself for a level of the
    /// graph, and for an inner level, the level `z` of the body of a
    /// definition read at the mention `mark` marks, one level made at the
    /// first ask with the constraints the check of the definition put on `z`
    /// there (`lang.md` 1.4). An inner level that a statement around the
    /// mention named stands at the inner level of that statement for it.
    ///
    /// # Cost
    ///
    /// One lookup; the first time, a walk of the constraints of `z` in the
    /// scheme of the definition through the inner levels not made yet at
    /// `mark`, and the same for each level of the instance that is an inner
    /// level asked for the first time.
    pub fn resolve(
        &mut self,
        cx: &crate::eval::Cx<'_>,
        level: LevelId,
    ) -> Result<LevelId, CoreError> {
        self.resolve_at(cx, level, 0)
    }

    fn resolve_at(
        &mut self,
        cx: &crate::eval::Cx<'_>,
        level: LevelId,
        rec: u32,
    ) -> Result<LevelId, CoreError> {
        if rec >= lus_term::error::MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if let Some((owner, first, place)) = cx.instance_parts(level) {
            let at = first.saturating_add(place) as usize;
            if let Some(&Some(node)) = self.written.get(at) {
                return Ok(node);
            }
            let nodes = self.written_instance(cx, owner, first)?;
            return nodes.get(place as usize).copied().ok_or(CoreError::BadId);
        }
        let Some((body, mark)) = cx.inner_parts(level) else {
            return Ok(level);
        };
        let next = rec.saturating_add(1);
        // A mark that is an inner level stands at its level of the graph,
        // which is noted as the mark it is.
        let mark = self.resolve_at(cx, mark, next)?;
        if let Some(&node) = self.inners.get(&(mark, body)) {
            return Ok(node);
        }
        if let Some(alias) = self.alias_of(cx, body, mark)? {
            let node = self.resolve_at(cx, alias, next)?;
            self.inners.insert((mark, body), node);
            self.inners_log.push((mark, body));
            return Ok(node);
        }
        // A mark the graph has not noted, as one a step taken back made, is
        // read as no mention: the level is one of its own, with no
        // constraint. The kernel derives the constraints of the block from
        // its terms either way (`docs/compiler.md` 3.5).
        let Some(marked) = self.marks.get(&mark).cloned() else {
            let node = self.fresh();
            self.inners.insert((mark, body), node);
            self.inners_log.push((mark, body));
            return Ok(node);
        };
        let scheme = marked_context(cx, &marked).ok_or(CoreError::BadId)?;
        let index = self.within_of(marked.global, scheme);
        let bound = scheme
            .within
            .iter()
            .fold(0u32, |sum, &(_, _, steps)| sum.saturating_add(steps));
        let node = self.fresh();
        self.inners.insert((mark, body), node);
        self.inners_log.push((mark, body));
        // What the check of the definition said of `body`, read through each
        // inner level that no level of the graph stands for at this mark yet:
        // that one can be any level the constraints allow, so what is below
        // it is below what is above it (`lang.md` 1.4).
        let mut stands: BTreeMap<LevelId, bool> = BTreeMap::new();
        for up in [true, false] {
            let mut ends: BTreeMap<LevelId, u32> = BTreeMap::new();
            let mut passed: BTreeMap<LevelId, u32> = BTreeMap::new();
            let mut todo: Vec<(LevelId, u32)> = vec![(body, 0)];
            while let Some((at, so_far)) = todo.pop() {
                for &(other, steps, below) in index.get(&at).map(Vec::as_slice).unwrap_or(&[]) {
                    if below != up || other == body {
                        continue;
                    }
                    let total = so_far.saturating_add(steps);
                    // A walk longer than every step of the scheme goes up a
                    // cycle, which the check of the scheme refuses.
                    if total > bound {
                        continue;
                    }
                    let ends_here = match stands.get(&other) {
                        Some(&known) => known,
                        None => {
                            let known = scheme.inner.binary_search(&other).is_err()
                                || self.inners.contains_key(&(mark, other))
                                || self.alias_of(cx, other, mark)?.is_some();
                            stands.insert(other, known);
                            known
                        }
                    };
                    if ends_here {
                        raise_to(&mut ends, other, total);
                    } else if passed.get(&other).is_none_or(|&was| was < total) {
                        passed.insert(other, total);
                        todo.push((other, total));
                    }
                }
            }
            for (other, steps) in ends {
                let at = if let Ok(place) = scheme.levels.binary_search(&other) {
                    let value = marked.levels.get(place).copied().ok_or(CoreError::BadId)?;
                    self.resolve_at(cx, value, next)?
                } else if scheme.inner.binary_search(&other).is_ok() {
                    self.resolve_at(cx, cx.inner_level(other, mark), next)?
                } else {
                    other
                };
                if Some(at) == self.bottom && up && steps > 0 {
                    eprintln!(
                        "LUSRESOLVE body={} other={} steps={} global={} levels={:?} inner={:?} within={:?} marked={:?}",
                        body.index(),
                        other.index(),
                        steps,
                        marked.global.index(),
                        scheme.levels.iter().map(|l| l.index()).collect::<Vec<_>>(),
                        scheme.inner.iter().map(|l| l.index()).collect::<Vec<_>>(),
                        scheme
                            .within
                            .iter()
                            .map(|(a, b, k)| (a.index(), b.index(), *k))
                            .collect::<Vec<_>>(),
                        marked.levels.iter().map(|l| l.index()).collect::<Vec<_>>(),
                    );
                }
                match up {
                    true => self.add(node, at, steps, Origin::CHECKER)?,
                    false => self.add(at, node, steps, Origin::CHECKER)?,
                }
            }
        }
        // An inner level that marks a mention in the statement of the
        // definition marks it at this instance, at the levels of the instance.
        if let Some(inside) = self.marks.get(&body).cloned() {
            let levels = inside
                .levels
                .iter()
                .map(|&level| read_at(cx, scheme, &marked.levels, mark, level, 0))
                .collect::<Result<Vec<LevelId>, CoreError>>()?;
            self.marks.insert(
                node,
                Marked {
                    global: inside.global,
                    former: inside.former,
                    levels,
                    written_by: None,
                    inner_of: Some((body, mark)),
                },
            );
            self.marks_log.push(node);
        }
        // The marks conversion found to mark the same term read the same
        // inner level.
        let linked: Vec<LevelId> = self.links.get(&mark).cloned().unwrap_or_default();
        for other in linked {
            let other = self.resolve_at(cx, other, next)?;
            if let Some(&theirs) = self.inners.get(&(other, body)) {
                self.add_eq(node, theirs, Origin::CHECKER)?;
            }
        }
        Ok(node)
    }

    /// What the link of the marks `one` and `other` says of the levels of
    /// their two instances (`lang.md` 1.4): their inner levels are one, so
    /// each path the scheme states from an own level `a` to an own level `b`
    /// through inner levels holds from `a` at one instance to `b` at the
    /// other. Every inner level of the mention exists, read or not, so this
    /// holds whichever of them a rule reads later.
    ///
    /// # Cost
    ///
    /// The paths of the scheme through its inner levels, read once for each
    /// definition; then two constraints for each.
    fn across_marks(
        &mut self,
        cx: &crate::eval::Cx<'_>,
        one: LevelId,
        other: LevelId,
        origin: Origin,
    ) -> Result<(), CoreError> {
        let (Some(mine), Some(theirs)) = (self.marks.get(&one), self.marks.get(&other)) else {
            return Ok(());
        };
        if mine.global != theirs.global || mine.former != theirs.former {
            return Ok(());
        }
        let mine_former = mine.former;
        let (global, mine, theirs) = (mine.global, mine.clone(), theirs.levels.clone());
        let Some(scheme) = marked_context(cx, &mine) else {
            return Ok(());
        };
        let mine = mine.levels;
        let key = (global, mine_former);
        let paths = self.through_inner(key, scheme);
        for &(from, to, steps) in paths.iter() {
            let (Some(&a1), Some(&b1), Some(&a2), Some(&b2)) = (
                mine.get(from),
                mine.get(to),
                theirs.get(from),
                theirs.get(to),
            ) else {
                continue;
            };
            let (a1, b1) = (self.resolve(cx, a1)?, self.resolve(cx, b1)?);
            let (a2, b2) = (self.resolve(cx, a2)?, self.resolve(cx, b2)?);
            self.add(a1, b2, steps, origin)?;
            self.add(a2, b1, steps, origin)?;
        }
        Ok(())
    }

    /// The longest paths the scheme of `global` states from one own level
    /// to another through at least one inner level, by the places of the
    /// two own levels.
    fn through_inner(
        &mut self,
        (global, former): (lus_term::ids::GlobalId, Option<lus_term::ids::TypeConId>),
        scheme: &lus_term::level::LevelContext,
    ) -> std::rc::Rc<Vec<(usize, usize, u32)>> {
        if let Some(found) = self.paths_index.get(&(global, former)) {
            return std::rc::Rc::clone(found);
        }
        let index = self.within_of(global, scheme);
        let inner = |level: LevelId| scheme.inner.binary_search(&level).is_ok();
        let bound = scheme
            .within
            .iter()
            .fold(0u32, |sum, &(_, _, steps)| sum.saturating_add(steps));
        let mut paths = Vec::new();
        for (from_place, &from) in scheme.levels.iter().enumerate() {
            // The longest way up from `from` to each inner level, then on to
            // each own level.
            let mut best: BTreeMap<LevelId, u32> = BTreeMap::new();
            let mut todo: Vec<(LevelId, u32)> = Vec::new();
            for &(to, steps, below) in index.get(&from).map(Vec::as_slice).unwrap_or(&[]) {
                if below && inner(to) && best.get(&to).is_none_or(|&was| was < steps) {
                    best.insert(to, steps);
                    todo.push((to, steps));
                }
            }
            let mut ends: BTreeMap<usize, u32> = BTreeMap::new();
            while let Some((at, so_far)) = todo.pop() {
                for &(to, steps, below) in index.get(&at).map(Vec::as_slice).unwrap_or(&[]) {
                    if !below {
                        continue;
                    }
                    let total = so_far.saturating_add(steps);
                    if total > bound {
                        continue;
                    }
                    if inner(to) {
                        if best.get(&to).is_none_or(|&was| was < total) {
                            best.insert(to, total);
                            todo.push((to, total));
                        }
                    } else if let Ok(place) = scheme.levels.binary_search(&to) {
                        raise_place(&mut ends, place, total);
                    }
                }
            }
            paths.extend(ends.into_iter().map(|(to, steps)| (from_place, to, steps)));
        }
        let paths = std::rc::Rc::new(paths);
        self.paths_index
            .insert((global, former), std::rc::Rc::clone(&paths));
        paths
    }

    /// The path of the inner level `body` read at `mark`, a mark of the
    /// graph: the level, then each mark out to one the run wrote, which is
    /// last.
    ///
    /// # Cost
    ///
    /// One lookup for each mark on the way out.
    pub fn path_of(&self, body: LevelId, mark: LevelId) -> Vec<LevelId> {
        let mut path = vec![body];
        let mut at = mark;
        for _ in 0..lus_term::error::MAX_DEPTH {
            match self.marks.get(&at).and_then(|marked| marked.inner_of) {
                Some((inner_mark, outer)) => {
                    path.push(inner_mark);
                    at = outer;
                }
                None => break,
            }
        }
        path.push(at);
        path
    }

    /// The inner level of a statement around the mention that stands for
    /// the level `body` read at `mark`, where one names it: found by the path
    /// of the level and the marks out to a mention that statement wrote.
    fn alias_of(
        &mut self,
        cx: &crate::eval::Cx<'_>,
        body: LevelId,
        mark: LevelId,
    ) -> Result<Option<LevelId>, CoreError> {
        let mut path = vec![body];
        let mut at = mark;
        for _ in 0..lus_term::error::MAX_DEPTH {
            let Some(marked) = self.marks.get(&at).cloned() else {
                return Ok(None);
            };
            match marked.inner_of {
                Some((inner_mark, outer)) => {
                    path.push(inner_mark);
                    let around = self.marks.get(&outer).cloned().ok_or(CoreError::BadId)?;
                    let scheme = marked_context(cx, &around).ok_or(CoreError::BadId)?;
                    if let Some(stands) = alias_in(scheme, &path) {
                        return Ok(Some(cx.inner_level(stands, outer)));
                    }
                    at = outer;
                }
                None => {
                    path.push(at);
                    // A statement with no scheme is read at its own levels
                    // only, where its inner levels are made already.
                    let Some(scheme) = marked
                        .written_by
                        .and_then(|writer| cx.signature().level_context(writer))
                    else {
                        return Ok(None);
                    };
                    return Ok(alias_in(scheme, &path));
                }
            }
        }
        Err(CoreError::TooDeep)
    }

    /// The constraints between the own and the inner levels of the
    /// definition `global`, of scheme `scheme`, by level.
    fn within_of(
        &mut self,
        global: lus_term::ids::GlobalId,
        scheme: &lus_term::level::LevelContext,
    ) -> std::rc::Rc<WithinIndex> {
        if let Some(index) = self.within_index.get(&global) {
            return std::rc::Rc::clone(index);
        }
        let mut index: WithinIndex = BTreeMap::new();
        for &(from, to, steps) in &scheme.within {
            index.entry(from).or_default().push((to, steps, true));
            index.entry(to).or_default().push((from, steps, false));
        }
        let index = std::rc::Rc::new(index);
        self.within_index.insert(global, std::rc::Rc::clone(&index));
        index
    }

    /// How many inner levels the graph made so far: where
    /// [`LevelGraph::inners_from`] reads from for a block that begins now.
    pub fn inners_count(&self) -> usize {
        self.inners_log.len()
    }

    /// Begins a statement: a level [`LevelGraph::above`] made before now is
    /// not given again.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::attempts_short`.
    pub fn begin_statement(&mut self) {
        self.statement = self.level_count();
    }

    /// The lowest level (`lang.md` 1.4): every level is at least it. It is
    /// made at the first call and is the same at every later one. The
    /// content of an invariant is put at it (`lang.md` 4.8).
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::declare`.
    pub fn bottom(&mut self) -> LevelId {
        match self.bottom {
            Some(bottom) => bottom,
            None => {
                let bottom = self.fresh();
                self.bottom = Some(bottom);
                bottom
            }
        }
    }

    /// The lowest level, if one was made.
    pub fn lowest(&self) -> Option<LevelId> {
        self.bottom
    }

    /// How many levels the graph holds.
    pub fn level_count(&self) -> u32 {
        count(self.out.len())
    }

    /// How many constraints the graph holds. An equality counts as two.
    pub fn edge_count(&self) -> u32 {
        count(self.edges.len())
    }

    /// Every constraint, in the order it was added.
    pub fn edges(&self) -> &[LevelEdge] {
        &self.edges
    }

    /// What the edges from `first_edge` on say of the levels that stay, read
    /// through each level `through` holds: the least model of Bezem and
    /// Coquand over the levels that stay, which is the longest path when
    /// each constraint has one premise. It is what a statement's levels are
    /// read by: the least each can be ([`Reading::below`] of a class is the
    /// greatest of its bounds from below), whether one bounds another, and
    /// the scheme of a global (`lang.md` 1.4). `more` are levels to read
    /// that no edge may touch.
    ///
    /// The levels of a class are one level, so one of them stands for the
    /// class, as a union-find keeps one level for each class of equal
    /// levels: a path that reaches a class that stays ends at that level.
    /// The steps inside a cycle are not counted: a cycle that takes a step
    /// is what the kernel's check of levels refuses. A path starts at the lowest
    /// level where nothing else is below a level read through.
    ///
    /// # Cost
    ///
    /// One search for the strongly connected components of the edges read,
    /// then one pass over them, the smaller first, carrying for each class
    /// read through the classes that stay nearest below it: the edges read
    /// times those classes, at most.
    ///
    /// # Called by
    ///
    /// [`crate::instance::scheme`], `lus_elab::generalize::least_levels`.
    pub fn read_through(
        &self,
        first_edge: u32,
        more: &[LevelId],
        through: &dyn Fn(LevelId) -> bool,
    ) -> Reading {
        let read = self.edges.get(first_edge as usize..).unwrap_or(&[]);
        let mut nodes: Vec<LevelId> = read
            .iter()
            .flat_map(|edge| [edge.from, edge.to])
            .chain(more.iter().copied())
            .collect();
        nodes.sort_unstable();
        nodes.dedup();
        let place = |level: LevelId| nodes.binary_search(&level).ok();
        let mut targets: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
        let mut into: Vec<Vec<(usize, u32)>> = vec![Vec::new(); nodes.len()];
        for edge in read {
            let (Some(from), Some(to)) = (place(edge.from), place(edge.to)) else {
                continue;
            };
            if let Some(list) = targets.get_mut(from) {
                list.push(to);
            }
            if let Some(list) = into.get_mut(to) {
                list.push((from, edge.steps));
            }
        }
        let mut classes = components(nodes.len(), &targets);
        classes.reverse();
        let mut class_of = vec![0usize; nodes.len()];
        for (number, members) in classes.iter_mut().enumerate() {
            members.sort_unstable();
            for &member in members.iter() {
                if let Some(slot) = class_of.get_mut(member) {
                    *slot = number;
                }
            }
        }
        let level_at = |at: usize| nodes.get(at).copied().unwrap_or(LevelId::new(0));
        let mut reading = Reading::default();
        for (number, members) in classes.iter().enumerate() {
            let mut found: BTreeMap<LevelId, u32> = BTreeMap::new();
            for &member in members {
                for &(from, steps) in into.get(member).map(Vec::as_slice).unwrap_or(&[]) {
                    let class = class_of.get(from).copied().unwrap_or(number);
                    if class == number {
                        continue;
                    }
                    match reading.heads.get(class).copied().flatten() {
                        Some(head) => raise_to(&mut found, head, steps),
                        None => {
                            for (&part, &below) in reading.below.get(class).into_iter().flatten() {
                                raise_to(&mut found, part, below.saturating_add(steps));
                            }
                        }
                    }
                }
            }
            let head = members
                .iter()
                .map(|&member| level_at(member))
                .find(|&level| !through(level));
            // Every level is at least the lowest one, so a path through a
            // class read through starts there where nothing else is below it.
            if head.is_none()
                && found.is_empty()
                && let Some(bottom) = self.bottom
            {
                found.insert(bottom, 0);
            }
            reading.heads.push(head);
            reading.below.push(found);
        }
        reading.classes = classes
            .into_iter()
            .map(|members| members.into_iter().map(level_at).collect())
            .collect();
        reading
    }

    /// Adds one edge, once both of its ends are levels this graph made.
    fn add(&mut self, a: LevelId, b: LevelId, steps: u32, origin: Origin) -> Result<(), CoreError> {
        if !self.holds(a) || !self.holds(b) {
            return Err(CoreError::BadId);
        }
        if !self.edge_set.insert((a, b, steps)) {
            return Ok(());
        }
        let place = count(self.edges.len());
        self.edges.push(LevelEdge {
            from: a,
            to: b,
            steps,
            origin,
        });
        if let Some(list) = self.out.get_mut(a.index() as usize) {
            list.push(place);
        }
        Ok(())
    }

    /// True when this graph made `id`.
    fn holds(&self, id: LevelId) -> bool {
        (id.index() as usize) < self.out.len()
    }
}

/// The inner level of `scheme`'s definition that stands for the inner level
/// of a mention its statement wrote at `path`, where one does. The aliases
/// are sorted by path.
fn alias_in(scheme: &lus_term::level::LevelContext, path: &[LevelId]) -> Option<LevelId> {
    let found = scheme
        .aliases
        .binary_search_by(|(written, _)| written.as_slice().cmp(path))
        .ok()?;
    scheme.aliases.get(found).map(|(_, stands)| *stands)
}

/// A level of the statement of the definition of scheme `scheme` read at
/// the mention that `mark` marks and whose own levels stand at `own`: an own
/// level at its level there, an inner level read at `mark`, an inner level of
/// a mention in the statement read at that mention read here, and any other
/// as it is (`lang.md` 1.4).
fn read_at(
    cx: &crate::eval::Cx<'_>,
    scheme: &lus_term::level::LevelContext,
    own: &[LevelId],
    mark: LevelId,
    level: LevelId,
    rec: u32,
) -> Result<LevelId, CoreError> {
    if rec >= lus_term::error::MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    if let Ok(place) = scheme.levels.binary_search(&level) {
        return own.get(place).copied().ok_or(CoreError::BadId);
    }
    if scheme.inner.binary_search(&level).is_ok() {
        return Ok(cx.inner_level(level, mark));
    }
    match cx.inner_parts(level) {
        Some((body, at)) => {
            let at = read_at(cx, scheme, own, mark, at, rec.saturating_add(1))?;
            Ok(cx.inner_level(body, at))
        }
        None => Ok(level),
    }
}

/// The context a mark reads: its former's where it marks a mention of a
/// former, its global's otherwise.
fn marked_context<'a>(
    cx: &'a crate::eval::Cx<'_>,
    marked: &Marked,
) -> Option<&'a lus_term::level::LevelContext> {
    match marked.former {
        Some(former) => cx.signature().former_context(former),
        None => cx.signature().level_context(marked.global),
    }
}

/// Puts `place` in `map` with at least `steps`.
fn raise_place(map: &mut BTreeMap<usize, u32>, place: usize, steps: u32) {
    let slot = map.entry(place).or_insert(steps);
    *slot = (*slot).max(steps);
}

/// Puts `level` in `map` with at least `steps`.
fn raise_to(map: &mut BTreeMap<LevelId, u32>, level: LevelId, steps: u32) {
    let slot = map.entry(level).or_insert(steps);
    *slot = (*slot).max(steps);
}

lus_image::image_struct!(LevelEdge {
    from,
    to,
    steps,
    origin
});

#[cfg(test)]
mod tests {
    use super::*;

    /// Makes `many` levels in one graph.
    fn levels(graph: &mut LevelGraph, many: usize) -> Vec<LevelId> {
        (0..many).map(|_| graph.fresh()).collect()
    }

    /// The level at `place`, which the test just made.
    fn at(ids: &[LevelId], place: usize) -> LevelId {
        match ids.get(place) {
            Some(id) => *id,
            None => panic!("the test asked for a level it did not make"),
        }
    }

    #[test]
    fn a_level_read_through_is_the_greatest_path_below_what_stays() {
        // `a < h`, `b + 2 <= h`, `h <= c`, `c <= d`, `d <= c`: `h` is read
        // through, so `c` stands above `a` by one and above `b` by two, and
        // `c` and `d` are one class.
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 5);
        let (a, b, h, c, d) = (
            at(&ids, 0),
            at(&ids, 1),
            at(&ids, 2),
            at(&ids, 3),
            at(&ids, 4),
        );
        assert_eq!(graph.add_lt(a, h, Origin(1)), Ok(()));
        assert_eq!(graph.add_steps(b, h, 2, Origin(2)), Ok(()));
        assert_eq!(graph.add_le(a, b, Origin(3)), Ok(()));
        assert_eq!(graph.add_le(h, c, Origin(4)), Ok(()));
        assert_eq!(graph.add_le(c, d, Origin(5)), Ok(()));
        assert_eq!(graph.add_le(d, c, Origin(6)), Ok(()));
        let reading = graph.read_through(0, &[], &|level| level == h);
        let class = |level: LevelId| {
            reading
                .classes
                .iter()
                .position(|class| class.contains(&level))
                .unwrap_or(usize::MAX)
        };
        let head = |level: LevelId| reading.heads.get(class(level)).copied().flatten();
        let below = |level: LevelId| reading.below.get(class(level)).cloned().unwrap_or_default();
        assert_eq!(head(c), Some(c), "the first level of a class stands for it");
        assert_eq!(head(d), Some(c));
        assert_eq!(below(c), BTreeMap::from([(a, 1), (b, 2)]));
        assert_eq!(below(b), BTreeMap::from([(a, 0)]));
        assert_eq!(head(h), None, "a level read through stands for nothing");
        let class_of_c: Vec<&Vec<LevelId>> = reading
            .classes
            .iter()
            .filter(|class| class.contains(&c))
            .collect();
        assert_eq!(class_of_c, vec![&vec![c, d]]);
        let place = |level: LevelId| {
            reading
                .classes
                .iter()
                .position(|class| class.contains(&level))
        };
        assert!(
            place(a) < place(h) && place(h) < place(c),
            "smaller classes come first"
        );
    }

    #[test]
    fn a_class_that_stays_is_one_level_below_what_is_above_it() {
        // `a <= b`, `b <= c`, `c <= b`, `c < d`: `b` and `c` are one class
        // that stays, so `d` stands above that class by its first level, and
        // `a`, below the class, is below `d` through it only.
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 4);
        let (a, b, c, d) = (at(&ids, 0), at(&ids, 1), at(&ids, 2), at(&ids, 3));
        assert_eq!(graph.add_le(a, b, Origin(1)), Ok(()));
        assert_eq!(graph.add_le(b, c, Origin(2)), Ok(()));
        assert_eq!(graph.add_le(c, b, Origin(3)), Ok(()));
        assert_eq!(graph.add_lt(c, d, Origin(4)), Ok(()));
        let reading = graph.read_through(0, &[], &|_| false);
        let class = |level: LevelId| {
            reading
                .classes
                .iter()
                .position(|class| class.contains(&level))
                .unwrap_or(usize::MAX)
        };
        assert_eq!(class(b), class(c));
        assert_eq!(reading.heads.get(class(c)).copied().flatten(), Some(b));
        assert_eq!(reading.below.get(class(d)), Some(&BTreeMap::from([(b, 1)])));
        assert_eq!(reading.below.get(class(b)), Some(&BTreeMap::from([(a, 0)])));
    }

    #[test]
    fn a_path_through_a_level_that_stays_ends_there() {
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 3);
        let (a, b, c) = (at(&ids, 0), at(&ids, 1), at(&ids, 2));
        assert_eq!(graph.add_lt(a, b, Origin(1)), Ok(()));
        assert_eq!(graph.add_lt(b, c, Origin(2)), Ok(()));
        let more = [LevelId::new(2)];
        let reading = graph.read_through(1, &more, &|_| false);
        let below = |level: LevelId| {
            let class = reading
                .classes
                .iter()
                .position(|class| class.contains(&level))?;
            reading.below.get(class).cloned()
        };
        // Only the edges from the second on are read.
        assert_eq!(below(c), Some(BTreeMap::from([(b, 1)])));
        assert_eq!(below(b), Some(BTreeMap::new()));
        assert_eq!(below(a), None);
    }

    #[test]
    fn a_rewind_before_the_bottom_was_made_forgets_it() {
        let mut graph = LevelGraph::new();
        let mark = graph.mark();
        let bottom = graph.bottom();
        graph.rewind(mark);
        assert_eq!(graph.lowest(), None);
        let again = graph.bottom();
        assert_eq!(again, bottom, "the level is made again at the same place");
    }
}
