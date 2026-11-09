//! Universe levels (`lang.md` 1.4, `docs/compiler.md` 3.5). The checker
//! writes a level context for each block, and the kernel checks each global
//! against the context of its block. It computes no scheme and keeps no
//! graph of the whole program: an instance is read off the declared context
//! of the global it mentions, and the constraints the check of a global
//! needs are read through the nodes no term names and asked of the declared
//! context, as Rocq's kernel checks a polymorphic constant against its
//! declared universe context (`kernel/typeops.ml`, `check_poly_constraints`).
//!
//! A level a term names is one of: a level of the context of its block, a
//! level of the program, which no context holds, or the lowest level. The
//! constraints between levels of the program that the contexts declare hold
//! for the whole program, and have no cycle that goes up a level.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_term::ids::{ContextId, GlobalId, LevelId, Origin};
use lus_term::level::LevelContext;
use lus_term::signature::Signature;
use lus_term::store::Terms;

use crate::{Kernel, Refusal, Why};

/// A node of the level graph of a check.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Level(pub u32);

/// One constraint between two levels, `lower + steps <= upper`, with the
/// place that asked for it.
///
/// # Mirrors
///
/// `lus_core::level::LevelEdge`, the edge of `lang.md` 1.4.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Constraint {
    /// The level that is below.
    pub lower: Level,
    /// The level that is above.
    pub upper: Level,
    /// How many levels `upper` is at least above `lower`: 0 for
    /// `lower <= upper`, 1 for `lower < upper`.
    pub steps: u32,
    /// The global whose check asked for it.
    pub global: GlobalId,
    /// The term that asked for it.
    pub origin: Origin,
}

/// The level graph of the kernel: one node for each level of the core and
/// one for each level a check needs that no term names, and the constraints
/// the checks of the current module asked for. A mention of a global stands
/// at nodes of its own, under the declared context of its block (`lang.md`
/// 1.4).
///
/// # Invariants
///
/// Every [`Level`] in `constraints` and in `of_core` is below `nodes`.
/// `constraints` holds only the constraints of the module being checked:
/// [`Graph::end_module`] drops them once each global was checked against its
/// context. `owned` and `program` hold what [`Graph::read_contexts`] read of
/// the first `read` contexts of the signature.
///
/// # Mirrors
///
/// `lus_core::level::LevelGraph`, the level graph of `lang.md` 1.4.
#[derive(Clone, Debug, Default)]
pub struct Graph {
    /// How many nodes there are. A node is its number.
    nodes: u32,
    /// The node of each level of the core, made at its first use.
    of_core: BTreeMap<LevelId, Level>,
    /// The level of the core each node stands for, by node.
    core: BTreeMap<Level, LevelId>,
    /// The constraints the checks of the current module asked for, in order.
    constraints: Vec<Constraint>,
    /// The places in `constraints` of those each global's check asked for.
    by_global: BTreeMap<GlobalId, Vec<u32>>,
    /// What the checks of the globals of each block may assume, by the first
    /// context of the block: its `within` and the program's constraints read
    /// so far, with the longest paths asked of them kept.
    assumed: BTreeMap<ContextId, Rc<RefCell<Hypotheses>>>,
    /// The inner levels of each context, read off its declaration.
    withins: RefCell<BTreeMap<ContextId, Rc<Within>>>,
    /// The node of each inner level read at a mark, by the node of the mark
    /// and the level of the body.
    inner_nodes: BTreeMap<(Level, LevelId), Level>,
    /// The pairs of marks conversion found to mark one term: their inner
    /// levels are one. Each pair is under both marks.
    links: BTreeMap<Level, Vec<Level>>,
    /// The nodes that mark a mention of a global with inner levels.
    mark_nodes: BTreeSet<Level>,
    /// The lowest level of the checker, which is the node `bottom`.
    lowest: Option<LevelId>,
    /// The lowest level, once asked for: every node is at least it
    /// (`lang.md` 1.4).
    bottom: Option<Level>,
    /// How many contexts of the signature were read.
    read: u32,
    /// The context each level of a context read belongs to.
    owned: BTreeMap<LevelId, ContextId>,
    /// The constraints between levels of no context that the contexts read
    /// declare: they hold for the whole program.
    program: Vec<(LevelId, LevelId, u32)>,
    /// The contexts found consistent and closed, and the global that first
    /// named each.
    checked: BTreeSet<ContextId>,
    /// DEBUG: the context of each global, to trace foreign levels.
    trace: Option<BTreeMap<GlobalId, Option<ContextId>>>,
    traced: BTreeSet<GlobalId>,
}

/// A declaration a mention with no instance names: a global, or a type
/// former, which its constructors share.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Declared {
    /// A global.
    Global(GlobalId),
    /// A type former, and its constructors.
    Former(lus_term::ids::TypeConId),
}

/// The levels the body of a definition names that a mention writes none of:
/// an unfolding at a mention reads each at the mark of the mention
/// (`lang.md` 1.4, `docs/compiler.md` 3.3).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Within {
    /// The inner levels.
    pub inner: BTreeSet<LevelId>,
    /// The level of the context that marks a mention.
    pub mark: Option<LevelId>,
    /// What the context declares of its levels and its inner levels
    /// together, by each level an edge names that is one of them: the other
    /// end, the steps, and whether the level is the smaller side.
    pub around: BTreeMap<LevelId, Vec<(Point, u32, bool)>>,
    /// The steps of every constraint of the context together: a walk that
    /// goes further goes up a cycle, which the check of the context refuses.
    pub bound: u32,
}

/// One end of an edge of a [`Within`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Point {
    /// A level of the context, or an inner level, which a mention reads at a
    /// node of its own.
    Own(LevelId),
    /// A level outside the context, the same at every mention.
    Outside(LevelId),
}

impl Within {
    /// The inner levels of `context`, by level.
    ///
    /// # Cost
    ///
    /// Linear in the edges of the context, times the logarithm of its
    /// levels.
    fn of(context: &LevelContext) -> Within {
        let inner: BTreeSet<LevelId> = context.inner.iter().copied().collect();
        let point = |level: LevelId| match context.place(level).is_some() || inner.contains(&level)
        {
            true => Point::Own(level),
            false => Point::Outside(level),
        };
        let mut around: BTreeMap<LevelId, Vec<(Point, u32, bool)>> = BTreeMap::new();
        for &(from, to, steps) in &context.within {
            let (from, to) = (point(from), point(to));
            if let Point::Own(level) = from {
                around.entry(level).or_default().push((to, steps, true));
            }
            if let Point::Own(level) = to {
                around.entry(level).or_default().push((from, steps, false));
            }
        }
        Within {
            inner,
            mark: context.mark,
            around,
            bound: context
                .within
                .iter()
                .fold(0u32, |sum, &(_, _, steps)| sum.saturating_add(steps)),
        }
    }
}

impl Graph {
    /// A graph with no node.
    ///
    /// # Cost
    ///
    /// Constant time: allocates nothing.
    pub fn new() -> Self {
        Graph::default()
    }

    /// A node of its own, such as the level of a `Pi` or of `Sort(l)` as a
    /// type: no term names it.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn fresh(&mut self) -> Level {
        let level = Level(self.nodes);
        self.nodes = self.nodes.saturating_add(1);
        level
    }

    /// The node of a level of the core. The same level is the same node, and
    /// the lowest level of the checker is [`Graph::bottom`].
    ///
    /// # Cost
    ///
    /// One lookup in a map keyed by core level; the first use of a level
    /// also inserts.
    ///
    /// # Called by
    ///
    /// `crate::eval::eval_term`, `crate::typing::type_con_type`,
    /// `crate::typing::type_of_term`, `crate::typing::check_type_con_parts`.
    pub fn of_core(&mut self, id: LevelId) -> Level {
        if let Some(level) = self.of_core.get(&id) {
            return *level;
        }
        let level = match Some(id) == self.lowest {
            true => self.bottom(),
            false => self.fresh(),
        };
        self.of_core.insert(id, level);
        self.core.insert(level, id);
        level
    }

    /// The lowest level (`lang.md` 1.4), made at the first call.
    ///
    /// # Cost
    ///
    /// Constant time: one [`Graph::fresh`] at the first call.
    pub fn bottom(&mut self) -> Level {
        if let Some(bottom) = self.bottom {
            return bottom;
        }
        let bottom = self.fresh();
        self.bottom = Some(bottom);
        bottom
    }

    /// The inner levels of the context `id`, as declared.
    ///
    /// # Cost
    ///
    /// A lookup; the first time, one [`Within::of`].
    pub fn within(&self, signature: &Signature, id: ContextId) -> Option<Rc<Within>> {
        if let Some(found) = self.withins.borrow().get(&id) {
            return Some(Rc::clone(found));
        }
        let made = Rc::new(Within::of(signature.context(id)?));
        self.withins.borrow_mut().insert(id, Rc::clone(&made));
        Some(made)
    }

    /// The node of the inner level `level` of `within`, read at the mention
    /// whose levels stand at `own` and whose mark stands at `mark`: one node
    /// made at the first read, with what the context declares of `level`
    /// there, asked for by the check of `global` (`docs/compiler.md` 3.3).
    ///
    /// # Cost
    ///
    /// One lookup; the first time, a walk of the declared constraints from
    /// `level` through the inner levels that have no node at `mark` yet, and
    /// one constraint for each level it ends at.
    pub fn inner_node(
        &mut self,
        within: &Within,
        level: LevelId,
        mark: Level,
        own: &BTreeMap<LevelId, Level>,
        global: GlobalId,
    ) -> Level {
        if let Some(&node) = self.inner_nodes.get(&(mark, level)) {
            return node;
        }
        let node = self.fresh();
        self.inner_nodes.insert((mark, level), node);
        // What the context declares of `level`, read through each inner
        // level that has no node at this mark yet: that one can be any level
        // the constraints allow, so what is below it is below what is above
        // it. Elimination of those is exact for constraints `x + k <= y`.
        for up in [true, false] {
            let mut ends: BTreeMap<Point, u32> = BTreeMap::new();
            let mut passed: BTreeMap<LevelId, u32> = BTreeMap::new();
            let mut todo: Vec<(LevelId, u32)> = vec![(level, 0)];
            while let Some((at, so_far)) = todo.pop() {
                for &(other, steps, smaller) in
                    within.around.get(&at).map(Vec::as_slice).unwrap_or(&[])
                {
                    let total = so_far.saturating_add(steps);
                    match other {
                        _ if smaller != up => {}
                        Point::Own(other) if other == level => {}
                        Point::Own(other)
                            if within.inner.contains(&other)
                                && !self.inner_nodes.contains_key(&(mark, other)) =>
                        {
                            if total <= within.bound
                                && passed.get(&other).is_none_or(|&was| was < total)
                            {
                                passed.insert(other, total);
                                todo.push((other, total));
                            }
                        }
                        _ => {
                            let slot = ends.entry(other).or_insert(total);
                            *slot = (*slot).max(total);
                        }
                    }
                }
            }
            for (other, steps) in ends {
                let at = match other {
                    Point::Outside(other) => self.of_core(other),
                    Point::Own(other) => match own.get(&other) {
                        Some(&at) => at,
                        None => match self.inner_nodes.get(&(mark, other)) {
                            Some(&at) => at,
                            None => self.of_core(other),
                        },
                    },
                };
                match up {
                    true => self.steps(node, at, steps, global, Origin::CHECKER),
                    false => self.steps(at, node, steps, global, Origin::CHECKER),
                }
            }
        }
        // The marks conversion found to mark the same term read the same
        // inner level.
        let linked: Vec<Level> = self.links.get(&mark).cloned().unwrap_or_default();
        for other in linked {
            if let Some(&theirs) = self.inner_nodes.get(&(other, level)) {
                self.at_most(node, theirs, global, Origin::CHECKER);
                self.at_most(theirs, node, global, Origin::CHECKER);
            }
        }
        node
    }

    /// Records what a conversion that held gathered of `one` and `other`
    /// (`lang.md` 1.4): two levels made one, or two marks of one term.
    ///
    /// # Cost
    ///
    /// Two constraints, or [`Graph::link_marks`].
    pub(crate) fn gathered(
        &mut self,
        one: Level,
        other: Level,
        gathered: crate::eval::Gathered,
        global: GlobalId,
        origin: Origin,
    ) {
        match gathered {
            crate::eval::Gathered::Equal => {
                self.at_most(one, other, global, origin);
                self.at_most(other, one, global, origin);
                self.made_one(one, other, global, origin);
            }
            crate::eval::Gathered::Marks => self.link_marks(one, other, global, origin),
        }
    }

    /// Notes that `node` marks a mention of a global with inner levels.
    pub fn note_mark_node(&mut self, node: Level) {
        self.mark_nodes.insert(node);
    }

    /// Two nodes conversion made one: where they mark two mentions, those
    /// are one term, and so are their inner levels.
    pub fn made_one(&mut self, one: Level, other: Level, global: GlobalId, origin: Origin) {
        if self.mark_nodes.contains(&one) || self.mark_nodes.contains(&other) {
            self.link_marks(one, other, global, origin);
        }
    }

    /// Notes that the marks `one` and `other` mark mentions found to be one
    /// term: each inner level read at one is the one read at the other
    /// (`docs/compiler.md` 3.3).
    ///
    /// # Cost
    ///
    /// The inner nodes made at `one`, and two constraints for each also
    /// made at `other`.
    pub fn link_marks(&mut self, one: Level, other: Level, global: GlobalId, origin: Origin) {
        if one == other {
            return;
        }
        let mine: Vec<(LevelId, Level)> = self
            .inner_nodes
            .range((one, LevelId::new(0))..)
            .take_while(|((mark, _), _)| *mark == one)
            .map(|(&(_, level), &node)| (level, node))
            .collect();
        for (level, node) in mine {
            if let Some(&theirs) = self.inner_nodes.get(&(other, level)) {
                self.at_most(node, theirs, global, origin);
                self.at_most(theirs, node, global, origin);
            }
        }
        self.links.entry(one).or_default().push(other);
        self.links.entry(other).or_default().push(one);
    }

    /// How many nodes there are: a node made from now on is at this number
    /// or above.
    pub fn nodes(&self) -> u32 {
        self.nodes
    }

    /// A mention of a global of context `context` that writes no instance,
    /// outside the block: a new node for each level of the context, under
    /// its constraints, asked for by `origin` in the check of `global`.
    ///
    /// # Cost
    ///
    /// One [`Graph::fresh`] for each level, and [`Graph::instance`].
    pub fn mention(
        &mut self,
        context: &LevelContext,
        global: GlobalId,
        origin: Origin,
    ) -> BTreeMap<LevelId, Level> {
        let renamed: BTreeMap<LevelId, Level> = context
            .levels
            .iter()
            .map(|&id| (id, self.fresh()))
            .collect();
        self.instance(context, &renamed, global, origin);
        renamed
    }

    /// A mention of a global of context `context` at `renamed`, which gives
    /// each level of the context a node, with the constraints of the context
    /// put on those nodes, asked for by `origin` in the check of `global`
    /// (`lang.md` 1.4): what the instance must satisfy. A level `renamed`
    /// does not hold stands at its own node.
    ///
    /// # Cost
    ///
    /// One constraint for each edge of the context.
    pub fn instance(
        &mut self,
        context: &LevelContext,
        renamed: &BTreeMap<LevelId, Level>,
        global: GlobalId,
        origin: Origin,
    ) {
        for &(from, to, steps) in &context.edges {
            let mut node = |id: LevelId| match renamed.get(&id) {
                Some(&node) => node,
                None => self.of_core(id),
            };
            let (lower, upper) = (node(from), node(to));
            self.steps(lower, upper, steps, global, origin);
        }
    }

    /// Records `lower < upper`, asked for by `origin` in the check of `global`.
    ///
    /// # Cost
    ///
    /// Constant time: appends one [`Constraint`]. [`check_global`] reads it.
    ///
    /// # Called by
    ///
    /// `crate::typing::type_of_term`.
    pub fn less(&mut self, lower: Level, upper: Level, global: GlobalId, origin: Origin) {
        self.steps(lower, upper, 1, global, origin);
    }

    /// Records `lower <= upper`, asked for by `origin` in the check of
    /// `global`.
    ///
    /// # Cost
    ///
    /// Constant time: appends one [`Constraint`].
    ///
    /// # Called by
    ///
    /// [`crate::conv::conv`], `crate::typing::fits`,
    /// `crate::typing::sort_above`, `crate::typing::check_type_con_parts`.
    pub fn at_most(&mut self, lower: Level, upper: Level, global: GlobalId, origin: Origin) {
        self.steps(lower, upper, 0, global, origin);
    }

    /// Records `lower + steps <= upper`, asked for by `origin` in the check
    /// of `global`.
    ///
    /// # Cost
    ///
    /// Constant time: appends one [`Constraint`].
    pub fn steps(
        &mut self,
        lower: Level,
        upper: Level,
        steps: u32,
        global: GlobalId,
        origin: Origin,
    ) {
        if let Some(trace) = &self.trace {
            let mine = trace.get(&global).copied().flatten();
            let foreign = [lower, upper].iter().any(|node| {
                self.core
                    .get(node)
                    .and_then(|level| self.owned.get(level))
                    .is_some_and(|owner| Some(*owner) != mine)
            });
            if foreign && self.traced.insert(global) {
                let show = |node: &Level| {
                    self.core
                        .get(node)
                        .map(|level| (level.index(), self.owned.get(level).map(|c| c.index())))
                };
                eprintln!(
                    "LUSTRACE {} {:?} {:?} {}",
                    global.index(),
                    show(&lower),
                    show(&upper),
                    std::backtrace::Backtrace::force_capture()
                );
            }
        }
        if lus_term::debug_number!("LUS_TRACE_GLOBAL") == Some(global.index()) {
            let at = self.constraints.len();
            eprintln!(
                "LUSCON {} origin={} {}->{} +{} core {:?} {:?} {}",
                at,
                origin.0,
                lower.0,
                upper.0,
                steps,
                self.core.get(&lower).map(|l| l.index()),
                self.core.get(&upper).map(|l| l.index()),
                std::backtrace::Backtrace::force_capture()
            );
        }
        self.by_global
            .entry(global)
            .or_default()
            .push(count(self.constraints.len()));
        self.constraints.push(Constraint {
            lower,
            upper,
            steps,
            global,
            origin,
        });
    }

    /// Every constraint of the module being checked, in the order they were
    /// recorded.
    pub fn constraints(&self) -> &[Constraint] {
        &self.constraints
    }

    /// Reads the contexts the signature added since the last read: the
    /// levels each holds, and the constraints each declares between levels
    /// of no context, which hold for the whole program (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// Linear in the size of the contexts added, times the logarithm of the
    /// levels read.
    pub fn read_contexts(&mut self, signature: &Signature) {
        self.lowest = signature.lowest();
        let count = signature.context_count();
        let mut declared = Vec::new();
        for index in self.read..count {
            let id = ContextId::new(index);
            let Some(context) = signature.context(id) else {
                continue;
            };
            let block = signature.block_of(id);
            for &level in context.levels.iter().chain(&context.inner) {
                self.owned.insert(level, block);
            }
            let mine = |level: LevelId| {
                context.place(level).is_some() || context.inner.binary_search(&level).is_ok()
            };
            declared.extend(
                context
                    .within
                    .iter()
                    .filter(|&&(from, to, _)| !mine(from) && !mine(to))
                    .copied(),
            );
        }
        self.read = count.max(self.read);
        if lus_term::debug_on!("LUS_LEVEL_TRACE") {
            self.trace = Some(
                (0..signature.global_count())
                    .map(GlobalId::new)
                    .map(|global| (global, signature.context_id(global)))
                    .collect(),
            );
        }
        // An edge that names a level of a context is that context's, not the
        // program's.
        let owned = &self.owned;
        self.program.extend(
            declared
                .into_iter()
                .filter(|(from, to, _)| !owned.contains_key(from) && !owned.contains_key(to)),
        );
    }

    /// Drops what the checks of a module asked for, once each global was
    /// checked against its context: no constraint of one block is read by
    /// another.
    ///
    /// # Cost
    ///
    /// Linear in what is dropped.
    pub fn end_module(&mut self) {
        self.constraints.clear();
        self.by_global.clear();
        self.assumed.clear();
        self.inner_nodes.clear();
        self.links.clear();
        self.mark_nodes.clear();
    }

    /// The core level `node` stands for, or `None` for the lowest level, or
    /// for a node no term names.
    fn core_of(&self, node: Level) -> Option<LevelId> {
        self.core
            .get(&node)
            .copied()
            .filter(|level| Some(*level) != self.lowest)
    }

    /// True when `node` is named: a level of the core, or the lowest level.
    fn named(&self, node: Level) -> bool {
        self.core.contains_key(&node) || Some(node) == self.bottom
    }
}

/// A level of the hypotheses a check reads: the lowest level, or a level of
/// the core.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Point2 {
    Lowest,
    At(LevelId),
}

/// What a check may assume of levels: the constraints a context declares,
/// with those of the program, and the lowest level below every level.
/// It answers whether they entail a constraint, by the longest path between
/// its two ends; it searches and chooses nothing.
///
/// # Invariants
///
/// `out` holds, for each level, the constraints from it, `(to, steps)`.
/// Once [`Hypotheses::consistent`] said yes, no cycle goes up a level, so a
/// longest path is finite.
#[derive(Default, Debug)]
struct Hypotheses {
    out: BTreeMap<Point2, Vec<(Point2, u32)>>,
    /// The longest paths from each level asked so far.
    from: BTreeMap<Point2, BTreeMap<Point2, u32>>,
    /// The steps of every constraint together: no path that goes up no
    /// cycle is longer, so a longer one goes up a cycle.
    bound: u32,
    /// True once a path was found to go up a cycle: such constraints hold
    /// of no levels, and entail nothing a check may rely on.
    cyclic: bool,
}

impl Hypotheses {
    /// The constraints `edges`, with `lowest` read as the lowest level.
    fn of<'a>(
        edges: impl IntoIterator<Item = &'a (LevelId, LevelId, u32)>,
        lowest: Option<LevelId>,
    ) -> Hypotheses {
        let point = |level: LevelId| match Some(level) == lowest {
            true => Point2::Lowest,
            false => Point2::At(level),
        };
        let mut out: BTreeMap<Point2, Vec<(Point2, u32)>> = BTreeMap::new();
        let mut bound = 0u32;
        for &(from, to, steps) in edges {
            out.entry(point(from)).or_default().push((point(to), steps));
            out.entry(point(to)).or_default();
            bound = bound.saturating_add(steps);
        }
        Hypotheses {
            out,
            from: BTreeMap::new(),
            bound,
            cyclic: false,
        }
    }

    /// True when no cycle of the constraints goes up a level, counting the
    /// lowest level below every level: a level at most the lowest one with
    /// a step into it is such a cycle (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// One [`strong_components`] over the constraints and an edge from the
    /// lowest level to each level.
    fn consistent(&self) -> bool {
        let mut points: Vec<Point2> = self.out.keys().copied().collect();
        if !points.contains(&Point2::Lowest) {
            points.push(Point2::Lowest);
        }
        let index: BTreeMap<Point2, u32> = points
            .iter()
            .enumerate()
            .map(|(at, point)| (*point, count(at)))
            .collect();
        let at = |point: &Point2| index.get(point).copied().unwrap_or(0);
        let mut successors: Vec<Vec<u32>> = vec![Vec::new(); points.len()];
        for (from, edges) in &self.out {
            if let Some(slot) = successors.get_mut(at(from) as usize) {
                slot.extend(edges.iter().map(|(to, _)| at(to)));
            }
        }
        let lowest = at(&Point2::Lowest);
        if let Some(slot) = successors.get_mut(lowest as usize) {
            slot.extend(0..count(points.len()));
        }
        let component = strong_components(&successors);
        let comp = |point: &Point2| component.get(at(point) as usize).copied();
        self.out.iter().all(|(from, edges)| {
            edges
                .iter()
                .all(|(to, steps)| *steps == 0 || comp(from) != comp(to))
        })
    }

    /// True when the constraints entail `lower + steps <= upper`.
    ///
    /// # Cost
    ///
    /// The first question from `lower` relaxes the longest paths from it,
    /// each constraint read once for each time the path to its start grows;
    /// later questions from it are one lookup.
    fn entail(&mut self, lower: Point2, upper: Point2, steps: u32) -> bool {
        if steps == 0 && (lower == upper || lower == Point2::Lowest) {
            return true;
        }
        let paths = self.longest_from(lower);
        let (to_lowest, to_upper) = (
            paths.get(&Point2::Lowest).copied(),
            paths.get(&upper).copied(),
        );
        if self.cyclic {
            return false;
        }
        // A level at most the lowest one with a path is below every level.
        if lower != Point2::Lowest && to_lowest.is_some_and(|at| at >= steps) {
            return true;
        }
        to_upper.is_some_and(|at| at >= steps)
    }

    /// The longest path from `start` to each level it reaches.
    fn longest_from(&mut self, start: Point2) -> &BTreeMap<Point2, u32> {
        if !self.from.contains_key(&start) {
            let mut best: BTreeMap<Point2, u32> = BTreeMap::new();
            let mut todo = vec![(start, 0u32)];
            while let Some((at, so_far)) = todo.pop() {
                for &(to, steps) in self.out.get(&at).map(Vec::as_slice).unwrap_or(&[]) {
                    let total = so_far.saturating_add(steps);
                    // Longer than every step together: the path goes up a
                    // cycle, and grows without end.
                    if total > self.bound {
                        self.cyclic = true;
                        todo.clear();
                        break;
                    }
                    if best.get(&to).is_none_or(|&was| was < total) {
                        best.insert(to, total);
                        todo.push((to, total));
                    }
                }
            }
            self.from.insert(start, best);
        }
        static EMPTY: BTreeMap<Point2, u32> = BTreeMap::new();
        self.from.get(&start).unwrap_or(&EMPTY)
    }
}

/// One edge of what a check needs, read through the nodes no term names:
/// `from + steps <= to`, with `None` for the lowest level as `from` where a
/// path starts at a node only the lowest level bounds from below, and the
/// constraint the path begins with.
type Needed = (Option<Level>, Level, u32, Constraint);

/// The constraints `constraints` read through the nodes `named` says no
/// term names: for each two named nodes, the longest path between them
/// through unnamed nodes, and the equalities of the named nodes of each
/// cycle of `<=`. Reading through is exact for constraints `x + k <= y`
/// (Fourier and Motzkin's elimination of the unnamed nodes). A node no
/// constraint bounds from below is at least the lowest level, so a path
/// from one is a path from the lowest level.
///
/// # Errors
///
/// The constraint that goes up a level inside a cycle, where one does.
///
/// # Cost
///
/// One [`strong_components`] over the constraints, then one pass over the
/// components, the ones reached first: for each, the named nodes it reaches
/// through unnamed ones, merged from those it reaches.
fn read_through(
    constraints: &[Constraint],
    named: impl Fn(Level) -> bool,
) -> Result<Vec<Needed>, Constraint> {
    let mut index: BTreeMap<Level, u32> = BTreeMap::new();
    let mut nodes: Vec<Level> = Vec::new();
    for constraint in constraints {
        for node in [constraint.lower, constraint.upper] {
            if let std::collections::btree_map::Entry::Vacant(slot) = index.entry(node) {
                slot.insert(count(nodes.len()));
                nodes.push(node);
            }
        }
    }
    let at = |node: Level| index.get(&node).copied().unwrap_or(0) as usize;
    let mut successors: Vec<Vec<u32>> = vec![Vec::new(); nodes.len()];
    let mut out: Vec<Vec<&Constraint>> = vec![Vec::new(); nodes.len()];
    for constraint in constraints {
        if let Some(slot) = successors.get_mut(at(constraint.lower)) {
            slot.push(count(at(constraint.upper)));
        }
        if let Some(slot) = out.get_mut(at(constraint.lower)) {
            slot.push(constraint);
        }
    }
    let component = strong_components(&successors);
    let comp = |node: Level| component.get(at(node)).copied().unwrap_or(0);
    // The nodes a constraint from another component bounds from below.
    let mut bounded = vec![false; nodes.len()];
    for constraint in constraints {
        if comp(constraint.lower) != comp(constraint.upper)
            && let Some(slot) = bounded.get_mut(at(constraint.upper))
        {
            *slot = true;
        }
    }
    if let Some(cycle) = constraints
        .iter()
        .find(|c| c.steps > 0 && comp(c.lower) == comp(c.upper))
    {
        return Err(*cycle);
    }
    let count = component.iter().map(|&c| c as usize + 1).max().unwrap_or(0);
    let mut members: Vec<Vec<Level>> = vec![Vec::new(); count];
    for &node in &nodes {
        if let Some(slot) = members.get_mut(comp(node) as usize) {
            slot.push(node);
        }
    }
    let mut needed: Vec<Needed> = Vec::new();
    // The named node that stands for each component that holds one.
    let stands: Vec<Option<Level>> = members
        .iter()
        .map(|members| members.iter().copied().find(|&node| named(node)))
        .collect();
    for (members, stands) in members.iter().zip(&stands) {
        let Some(stands) = *stands else {
            continue;
        };
        for &member in members
            .iter()
            .filter(|&&member| member != stands && named(member))
        {
            let constraint = out
                .get(at(member))
                .and_then(|edges| edges.first().copied().copied())
                .unwrap_or(Constraint {
                    lower: member,
                    upper: stands,
                    steps: 0,
                    global: GlobalId::new(0),
                    origin: Origin::CHECKER,
                });
            needed.push((Some(member), stands, 0, constraint));
            needed.push((Some(stands), member, 0, constraint));
        }
    }
    // The named components each component reaches through unnamed ones, the
    // most steps on the way, and the constraint the way begins with.
    // Components are numbered so that one reaches only lower numbers.
    let mut reach: Vec<BTreeMap<Level, (u32, Constraint)>> = vec![BTreeMap::new(); count];
    for (number, members) in members.iter().enumerate() {
        let mut mine: BTreeMap<Level, (u32, Constraint)> = BTreeMap::new();
        let mut add = |to: Level, steps: u32, first: Constraint| {
            let slot = mine.entry(to).or_insert((steps, first));
            if slot.0 < steps {
                *slot = (steps, first);
            }
        };
        for &member in members {
            for &edge in out.get(at(member)).map(Vec::as_slice).unwrap_or(&[]) {
                let target = comp(edge.upper) as usize;
                if target == number {
                    continue;
                }
                match stands.get(target).copied().flatten() {
                    Some(to) => add(to, edge.steps, *edge),
                    None => {
                        for (&to, &(steps, _)) in reach.get(target).into_iter().flatten() {
                            add(to, edge.steps.saturating_add(steps), *edge);
                        }
                    }
                }
            }
        }
        match stands.get(number).copied().flatten() {
            Some(from) => {
                needed.extend(
                    mine.iter()
                        .map(|(&to, &(steps, first))| (Some(from), to, steps, first)),
                );
            }
            None => {
                // A component no constraint bounds from below is at least
                // the lowest level, and no more.
                let free = members
                    .iter()
                    .all(|&member| !bounded.get(at(member)).copied().unwrap_or(false));
                if free {
                    needed.extend(
                        mine.iter()
                            .filter(|(_, (steps, _))| *steps > 0)
                            .map(|(&to, &(steps, first))| (None, to, steps, first)),
                    );
                }
            }
        }
        if let Some(slot) = reach.get_mut(number) {
            *slot = mine;
        }
    }
    Ok(needed)
}

/// Checks the variance the context `id` declares of each of its levels
/// against the terms of `global`, a global of its block (`lang.md` 1.4): its
/// body, and the constructors of each former it is the statement of, read
/// by the walk the checker inferred the variance with. A level they name
/// at a variance the context does not admit is refused. A global with no
/// body, an `external` or an `axiom`, has no term to read.
///
/// # Cost
///
/// One walk of the body and of the constructors of its formers, with a
/// lookup of the context of each mention.
fn check_variance<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: ContextId,
    global: GlobalId,
) -> Result<(), Refusal> {
    let refuse = |why: Why| Refusal {
        origin: Origin::CHECKER,
        global,
        why,
        error: None,
    };
    let signature = kernel.signature;
    let Some(context) = signature.context(id) else {
        return Err(refuse(Why::Malformed));
    };
    let member = |member: crate::variance::Member| match member {
        crate::variance::Member::Global(other) => signature
            .context_id(other)
            .is_some_and(|other| signature.same_block(other, id)),
        crate::variance::Member::Former(former) => signature
            .former_context_id(former)
            .is_some_and(|other| signature.same_block(other, id)),
    };
    let malformed = |_| refuse(Why::Malformed);
    let mut parts = Vec::new();
    let of_former = signature.formers_of(global).next().is_some();
    if let Some(found) =
        crate::variance::of_global(kernel.store, signature, global, of_former, &member)
            .map_err(malformed)?
    {
        parts.push(found);
    }
    for former in signature.formers_of(global) {
        parts.push(
            crate::variance::of_former(kernel.store, signature, former, &member)
                .map_err(malformed)?,
        );
    }
    for part in &parts {
        if crate::variance::first_below(context, Some(part)).is_some() {
            return Err(refuse(Why::Variance));
        }
    }
    Ok(())
}

/// Checks that the context `id` is consistent and closed (`docs/compiler.md`
/// 3.5): its levels are sorted, each has a variance, its mark is one of
/// them and its inner levels are none of them; each constraint names only
/// its levels, levels of no context and the lowest level; its constraints,
/// with those of the program, go up a level around no cycle; and the
/// constraints a mention must satisfy entail what it declares of its levels
/// with its inner levels read through, so that its inner levels exist at
/// every instance. A refusal stands at `global`, a global of the block.
///
/// # Cost
///
/// Linear in the size of the context, with a lookup of each level it names,
/// one [`Hypotheses::consistent`], and one longest-path question for each
/// constraint between its levels read through its inner levels.
fn check_context<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: ContextId,
    global: GlobalId,
) -> Result<(), Refusal> {
    if kernel.levels.checked.contains(&id) {
        return Ok(());
    }
    let refuse = |why: Why| Refusal {
        origin: Origin::CHECKER,
        global,
        why,
        error: None,
    };
    let Some(context) = kernel.signature.context(id) else {
        return Err(refuse(Why::Malformed));
    };
    if lus_term::debug_on!("LUS_LEVEL_TRACE") {
        eprintln!(
            "LUSCONTEXT {} levels={:?} inner={:?} mark={:?} variance={:?} edges={:?} within={:?}",
            global.index(),
            context.levels.iter().map(|l| l.index()).collect::<Vec<_>>(),
            context.inner.iter().map(|l| l.index()).collect::<Vec<_>>(),
            context.mark.map(|l| l.index()),
            context.variance,
            context
                .edges
                .iter()
                .map(|(a, b, k)| (a.index(), b.index(), *k))
                .collect::<Vec<_>>(),
            context
                .within
                .iter()
                .map(|(a, b, k)| (a.index(), b.index(), *k))
                .collect::<Vec<_>>(),
        );
    }
    let sorted = |levels: &[LevelId]| levels.windows(2).all(|pair| pair[0] < pair[1]);
    let shaped = sorted(&context.levels)
        && sorted(&context.inner)
        && context.variance.len() == context.levels.len()
        && context
            .mark
            .is_none_or(|mark| context.place(mark).is_some())
        && context
            .inner
            .iter()
            .all(|level| context.place(*level).is_none());
    if !shaped {
        return Err(refuse(Why::Malformed));
    }
    let lowest = kernel.levels.lowest;
    let mine = |level: LevelId| {
        context.place(level).is_some() || context.inner.binary_search(&level).is_ok()
    };
    let block = kernel.signature.block_of(id);
    let closed = |level: LevelId| {
        mine(level)
            || Some(level) == lowest
            || kernel
                .levels
                .owned
                .get(&level)
                .is_none_or(|owner| *owner == block)
    };
    let all = context.edges.iter().chain(&context.within);
    if !all.clone().all(|&(from, to, _)| closed(from) && closed(to)) {
        if lus_term::debug_on!("LUS_LEVEL_TRACE") {
            let open: Vec<(u32, Option<u32>)> = all
                .clone()
                .flat_map(|&(from, to, _)| [from, to])
                .filter(|&level| !closed(level))
                .map(|level| {
                    (
                        level.index(),
                        kernel.levels.owned.get(&level).map(|c| c.index()),
                    )
                })
                .collect();
            eprintln!(
                "LUSNOTCLOSED {} block={} {:?}",
                global.index(),
                block.index(),
                open
            );
        }
        return Err(refuse(Why::Instance));
    }
    let program = &kernel.levels.program;
    let whole = Hypotheses::of(context.within.iter().chain(program), lowest);
    if !whole.consistent() {
        return Err(refuse(Why::Universe));
    }
    // The inner levels exist at every instance: what the context declares
    // of its levels, read through its inner levels, the constraints of an
    // instance entail.
    let mut asked = Hypotheses::of(context.edges.iter().chain(program), lowest);
    let inner: BTreeSet<LevelId> = context.inner.iter().copied().collect();
    let point = |level: LevelId| match Some(level) == lowest {
        true => Point2::Lowest,
        false => Point2::At(level),
    };
    let mut nodes: BTreeMap<LevelId, Level> = BTreeMap::new();
    let mut levels: Vec<LevelId> = Vec::new();
    let mut node = |level: LevelId| {
        let next = Level(count(levels.len()));
        *nodes.entry(level).or_insert_with(|| {
            levels.push(level);
            next
        })
    };
    let edges: Vec<Constraint> = context
        .within
        .iter()
        .map(|&(from, to, steps)| Constraint {
            lower: node(from),
            upper: node(to),
            steps,
            global,
            origin: Origin::CHECKER,
        })
        .collect();
    let named = |node: Level| {
        levels
            .get(node.0 as usize)
            .is_some_and(|level| !inner.contains(level))
    };
    let Ok(needed) = read_through(&edges, named) else {
        return Err(refuse(Why::Universe));
    };
    for (from, to, steps, _) in needed {
        let level = |node: Level| levels.get(node.0 as usize).copied();
        let lower = match from {
            None => Point2::Lowest,
            Some(from) => level(from).map_or(Point2::Lowest, point),
        };
        let Some(upper) = level(to).map(point) else {
            return Err(refuse(Why::Malformed));
        };
        if !asked.entail(lower, upper, steps) {
            if lus_term::debug_on!("LUS_LEVEL_TRACE") {
                eprintln!(
                    "LUSINNEREXIST {} {:?} {:?} {}",
                    global.index(),
                    lower,
                    upper,
                    steps
                );
            }
            return Err(refuse(Why::Instance));
        }
    }
    kernel.levels.checked.insert(id);
    Ok(())
}

/// Checks the levels of the global `id` against the context of its block
/// (`docs/compiler.md` 3.5): its context is consistent and closed, each
/// level its check named is a level of the context, of the program or the
/// lowest one, and every constraint its check needed, read through the
/// nodes no term names, is one the context declares, with those of the
/// program. That covers the instance of each mention: its constraints are
/// among those the check needed. A global with no context stands at levels
/// of the program: what its check needed between them joins the
/// constraints of the program, which must stay without a cycle that goes
/// up a level, as a monomorphic universe constraint does in Coq.
///
/// # Errors
///
/// `Why::Universe` where the check needed a cycle that goes up a level, or
/// the context has one, or a global with no context closes one in the
/// program; `Why::Instance` where a level belongs to another
/// context or a constraint is not declared.
///
/// # Cost
///
/// [`check_context`] once for each context, then one [`read_through`] of
/// the constraints the check of `id` recorded and a longest-path question
/// for each constraint it gives, each start answered once.
///
/// # Called by
///
/// [`crate::Checking::module`].
pub fn check_global<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    let context = kernel.signature.context_id(id);
    if context.is_none() && lus_term::debug_on!("LUS_LEVEL_TRACE") {
        eprintln!("LUSNOCTX {}", id.index());
    }
    if let Some(context) = context
        && let Err(refusal) = check_context(kernel, context, id)
    {
        if !lus_term::debug_on!("LUS_LEVEL_COUNT") {
            return Err(refusal);
        }
        kernel.levels.checked.insert(context);
        eprintln!("LUSCTX {} {:?}", id.index(), refusal.why);
    }
    if let Some(context) = context {
        check_variance(kernel, context, id)?;
    }
    let mine: Vec<Constraint> = kernel
        .levels
        .by_global
        .get(&id)
        .map(|places| {
            places
                .iter()
                .filter_map(|&at| kernel.levels.constraints.get(at as usize).copied())
                .collect()
        })
        .unwrap_or_default();
    if mine.is_empty() {
        return Ok(());
    }
    let graph = &kernel.levels;
    // A level the block names only inside a proof is one the check may
    // choose: it is read through, as a level no term names (`lang.md` 1.5).
    let held: &[LevelId] = context
        .and_then(|context| kernel.signature.context(context))
        .map_or(&[], |context| context.held.as_slice());
    let named = |node: Level| {
        graph.named(node)
            && graph
                .core
                .get(&node)
                .is_none_or(|level| held.binary_search(level).is_err())
    };
    let needed = read_through(&mine, named).map_err(|cycle| Refusal {
        origin: cycle.origin,
        global: id,
        why: Why::Universe,
        error: None,
    })?;
    let declared = context.and_then(|context| kernel.signature.context(context));
    let empty = LevelContext::default();
    let declared = declared.unwrap_or(&empty);
    let lowest = graph.lowest;
    // The members of a block share `within`, so what they may assume is
    // read once for the block.
    let shared = match context {
        Some(context) => {
            let block = kernel.signature.block_of(context);
            let found = graph.assumed.get(&block).cloned();
            match found {
                Some(found) => found,
                None => {
                    let made = Rc::new(RefCell::new(Hypotheses::of(
                        declared.within.iter().chain(&graph.program),
                        lowest,
                    )));
                    kernel.levels.assumed.insert(block, Rc::clone(&made));
                    made
                }
            }
        }
        None => Rc::new(RefCell::new(Hypotheses::of(graph.program.iter(), lowest))),
    };
    let graph = &kernel.levels;
    let mut hypotheses = shared.borrow_mut();
    let ours = |level: LevelId| {
        declared.place(level).is_some() || declared.inner.binary_search(&level).is_ok()
    };
    let counting = lus_term::debug_on!("LUS_LEVEL_COUNT");
    let class = |node: Option<Level>| -> String {
        let Some(node) = node else {
            return "lowest".into();
        };
        match graph.core_of(node) {
            None => "lowest".into(),
            Some(level) if declared.mark == Some(level) => format!("mark:{}", level.index()),
            Some(level) if declared.place(level).is_some() => format!("own:{}", level.index()),
            Some(level) if declared.inner.binary_search(&level).is_ok() => {
                let alias = declared.aliases.iter().any(|(_, at)| *at == level);
                let marks = graph.mark_nodes.contains(&node);
                match (alias, marks) {
                    (_, true) => format!("innermark:{}", level.index()),
                    (true, _) => format!("inneralias:{}", level.index()),
                    _ => format!("inner:{}", level.index()),
                }
            }
            Some(level) if !graph.owned.contains_key(&level) => {
                format!("program:{}", level.index())
            }
            Some(level) => {
                let owner = graph.owned.get(&level).copied();
                let first = (0..kernel.signature.global_count())
                    .map(GlobalId::new)
                    .find(|&global| kernel.signature.context_id(global) == owner);
                format!(
                    "foreign:{}@{}",
                    level.index(),
                    first.map_or(u32::MAX, |global| global.index())
                )
            }
        }
    };
    let mut missing = 0usize;
    let mut monomorphic: Vec<((LevelId, LevelId, u32), Origin)> = Vec::new();
    for (from, to, steps, first) in needed {
        let refuse = |why: Why| Refusal {
            origin: first.origin,
            global: id,
            why,
            error: None,
        };
        let point = |node: Option<Level>| -> Result<Point2, Refusal> {
            let Some(node) = node else {
                return Ok(Point2::Lowest);
            };
            match graph.core_of(node) {
                None => Ok(Point2::Lowest),
                Some(level) if ours(level) || !graph.owned.contains_key(&level) => {
                    Ok(Point2::At(level))
                }
                Some(_) => Err(refuse(Why::Instance)),
            }
        };
        let points = point(from).and_then(|lower| Ok((lower, point(Some(to))?)));
        let entailed = match &points {
            Ok((lower, upper)) => hypotheses.entail(*lower, *upper, steps),
            Err(_) => false,
        };
        if entailed {
            continue;
        }
        // A global with no context is at the levels of the program: what
        // its check needs holds for the whole program (`lang.md` 1.4).
        if context.is_none()
            && let Ok((lower, upper)) = points
        {
            let at = |point: Point2| match point {
                Point2::Lowest => lowest,
                Point2::At(level) => Some(level),
            };
            if let (Some(lower), Some(upper)) = (at(lower), at(upper)) {
                monomorphic.push(((lower, upper, steps), first.origin));
                continue;
            }
        }
        if counting {
            missing += 1;
            let name = kernel.signature.global(id).map(|decl| decl.name);
            eprintln!(
                "LUSMISS {:?} {} {} {} {} origin={} nodes={:?}->{} first={}->{}",
                name,
                id.index(),
                class(from),
                class(Some(to)),
                steps,
                first.origin.0,
                from.map(|n| n.0),
                to.0,
                first.lower.0,
                first.upper.0
            );
            continue;
        }
        return Err(match points {
            Err(refusal) => refusal,
            Ok(_) => refuse(Why::Instance),
        });
    }
    let _ = missing;
    // The refusal stands at the step that closes a cycle.
    for (edge, origin) in monomorphic {
        kernel.levels.program.push(edge);
        let lowest = kernel.levels.lowest;
        if !Hypotheses::of(&kernel.levels.program, lowest).consistent() {
            return Err(Refusal {
                origin,
                global: id,
                why: Why::Universe,
                error: None,
            });
        }
    }
    Ok(())
}

/// The check of the levels of the whole program, once every module is
/// checked: the constraints the contexts declare between levels of the
/// program go up a level around no cycle (`lang.md` 1.4). The refusal
/// stands at `last`.
///
/// # Cost
///
/// One [`Hypotheses::consistent`] over the constraints of the program.
///
/// # Called by
///
/// [`crate::Checking::finish`].
pub fn check_program<S: Terms>(kernel: &mut Kernel<'_, S>, last: GlobalId) -> Result<(), Refusal> {
    kernel.levels.read_contexts(kernel.signature);
    let lowest = kernel.levels.lowest;
    match Hypotheses::of(&kernel.levels.program, lowest).consistent() {
        true => Ok(()),
        false => Err(Refusal {
            origin: Origin::CHECKER,
            global: last,
            why: Why::Universe,
            error: None,
        }),
    }
}

/// Puts the content `P` of the library's `Invariant`, the sort of the second
/// binder of its type, at the lowest level (`lang.md` 1.4, 4.8), as asked by
/// the check of `id` when `id` is that `external`. The constraint is part of
/// that check, so the context of `Invariant` must declare it, and every
/// mention keeps `P` at the lowest level.
///
/// # Cost
///
/// A lookup of the name, and for `Invariant` one read of its type.
///
/// # Called by
///
/// `crate::Checking::module`.
pub fn pin_content<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) {
    use lus_term::term::Term;
    let builtins = kernel.signature.builtins();
    if builtins.global(lus_term::library::Known::InvariantInvariant) != Some(id) {
        return;
    }
    let Some(decl) = kernel.signature.global(id).copied() else {
        return;
    };
    let store = kernel.store;
    let Some(Term::Pi(telescope, _, _)) = store.term(decl.ty) else {
        return;
    };
    let content = store
        .telescope(telescope)
        .and_then(|binders| binders.get(1))
        .and_then(|binder| store.term(binder.ty));
    let Some(Term::Sort(level, _)) = content else {
        return;
    };
    let origin = store.origin(decl.ty).unwrap_or(Origin::CHECKER);
    let node = kernel.levels.of_core(level);
    let bottom = kernel.levels.bottom();
    kernel.levels.at_most(node, bottom, id, origin);
}

/// The strongly connected components of a graph given by the successors of
/// each node: one number for each node, the same for two nodes exactly when
/// each reaches the other. Components are numbered in the order they are
/// closed, so a component's number is higher than the number of every
/// component it reaches. The walk starts from the nodes in order and visits
/// successors in the order given, so the numbers depend on nothing else. It
/// keeps its own stack, since a chain of definitions can be long.
///
/// # Cost
///
/// Linear in the nodes plus the edges: each node is entered once and each edge
/// read once, with a stack of its own and no recursion on the Rust stack. Writes
/// four vectors of one slot per node.
///
/// # Called by
///
/// [`read_through`], [`Hypotheses::consistent`], `crate::positivity::cycle_of`,
/// [`crate::ending::Cycles::of`].
pub(crate) fn strong_components(successors: &[Vec<u32>]) -> Vec<u32> {
    const UNSEEN: u32 = u32::MAX;
    let count = successors.len();
    let mut index = vec![UNSEEN; count];
    let mut low = vec![0u32; count];
    let mut on_stack = vec![false; count];
    let mut component = vec![UNSEEN; count];
    let mut stack: Vec<u32> = Vec::new();
    let mut next_index = 0u32;
    let mut next_component = 0u32;
    // A frame is a node and how many of its successors were looked at.
    let mut frames: Vec<(u32, usize)> = Vec::new();
    for root in 0..count {
        if index.get(root).copied() != Some(UNSEEN) {
            continue;
        }
        let root = u32::try_from(root).unwrap_or(u32::MAX);
        frames.push((root, 0));
        while let Some(frame) = frames.last_mut() {
            let (node, done) = *frame;
            let at = node as usize;
            if done == 0 && index.get(at).copied() == Some(UNSEEN) {
                set(&mut index, at, next_index);
                set(&mut low, at, next_index);
                next_index = next_index.saturating_add(1);
                stack.push(node);
                set(&mut on_stack, at, true);
            }
            let next = successors.get(at).and_then(|out| out.get(done)).copied();
            match next {
                Some(next) => {
                    frame.1 = done.saturating_add(1);
                    let to = next as usize;
                    if to >= count {
                        continue;
                    }
                    if index.get(to).copied() == Some(UNSEEN) {
                        frames.push((next, 0));
                    } else if on_stack.get(to).copied().unwrap_or(false) {
                        let lowest = low.get(at).copied().unwrap_or(0);
                        let theirs = index.get(to).copied().unwrap_or(0);
                        set(&mut low, at, lowest.min(theirs));
                    }
                }
                None => {
                    frames.pop();
                    let mine = low.get(at).copied().unwrap_or(0);
                    if let Some((parent, _)) = frames.last() {
                        let parent = *parent as usize;
                        let theirs = low.get(parent).copied().unwrap_or(0);
                        set(&mut low, parent, theirs.min(mine));
                    }
                    if Some(mine) == index.get(at).copied() {
                        while let Some(member) = stack.pop() {
                            set(&mut on_stack, member as usize, false);
                            set(&mut component, member as usize, next_component);
                            if member == node {
                                break;
                            }
                        }
                        next_component = next_component.saturating_add(1);
                    }
                }
            }
        }
    }
    component
}

/// A length as a `u32`: no graph holds more nodes than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

/// Writes `value` at `at` when the slot exists.
fn set<T>(slots: &mut [T], at: usize, value: T) {
    if let Some(slot) = slots.get_mut(at) {
        *slot = value;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn components_are_closed_callees_first() {
        // 0 -> 1 -> 2 -> 1, and 3 alone.
        let successors = vec![vec![1], vec![2], vec![1], vec![]];
        let component = strong_components(&successors);
        assert_eq!(component[1], component[2]);
        assert_ne!(component[0], component[1]);
        assert!(component[1] < component[0]);
        assert_ne!(component[3], component[0]);
    }

    #[test]
    fn a_long_chain_needs_no_deep_stack() {
        let count = 200_000u32;
        let successors: Vec<Vec<u32>> = (0..count)
            .map(|node| {
                if node + 1 < count {
                    vec![node + 1]
                } else {
                    vec![]
                }
            })
            .collect();
        let component = strong_components(&successors);
        assert_eq!(component[0], count - 1);
        assert_eq!(component[(count - 1) as usize], 0);
    }
}
