//! Universe levels (`lang.md` 1.4). The kernel does not read the checker's
//! level graph: it builds its own, one node for each level of the core and
//! one for each level it needs, and the constraints typing finds between
//! them. The graph must have no cycle through a strict step. The lowest
//! level is below every node with no constraint written for it, so a strict
//! step into a node that is at most the lowest one is such a cycle.

use lus_core::store::Terms;
use std::collections::{BTreeMap, VecDeque};

use lus_core::ids::{GlobalId, LevelId, Origin, TermId, TypeConId};

use crate::{Kernel, Refusal, Why};

/// A node of the kernel's own level graph.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Level(pub u32);

/// One constraint between two levels, with the place that asked for it.
///
/// # Mirrors
///
/// [`lus_core::level::LevelEdge`], the edge of `lang.md` 1.4.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Constraint {
    /// The level that is below.
    pub lower: Level,
    /// The level that is above.
    pub upper: Level,
    /// True for `lower < upper`, false for `lower <= upper`.
    pub strict: bool,
    /// The global whose check asked for it.
    pub global: GlobalId,
    /// The term that asked for it.
    pub origin: Origin,
}

/// The level graph of one run of the kernel. A level of the core is one node
/// at every use, but where a mention of a declaration stands at levels of its
/// own: there [`Graph::mention`] gives each free level of the declaration a
/// new node (`lang.md` 1.4).
///
/// # Invariants
///
/// Every [`Level`] in `constraints` and in `of_core` is below `nodes`, except
/// what a constraint names that [`Graph::fresh`] never made, which
/// [`Graph::cycle`] counts anyway. `constraints` is only ever appended to, and
/// its order is the order of the recorded steps: [`Graph::cycle`] reads prefixes
/// of it.
///
/// # Mirrors
///
/// [`lus_core::level::LevelGraph`], the level graph of `lang.md` 1.4.
#[derive(Clone, Debug, Default)]
pub struct Graph {
    /// How many nodes there are. A node is its number.
    nodes: u32,
    /// The node of each level of the core, made at its first use.
    of_core: BTreeMap<LevelId, Level>,
    /// Every constraint, in the order typing found them.
    constraints: Vec<Constraint>,
    /// For each node, whether it is the node of a level of the core. Every
    /// other node is one the kernel made for a step of typing, which no term
    /// names.
    core: Vec<bool>,
    /// The scheme of each declaration whose every mention stands at levels
    /// of its own, read off its check (`lang.md` 1.4).
    schemes: BTreeMap<Declared, Scheme>,
    /// The lowest level, once asked for: every node is at least it
    /// (`lang.md` 1.4).
    bottom: Option<Level>,
}

/// A declaration whose every mention stands at levels of its own: an
/// `external` or the name of a `type`, or a type former, which its
/// constructors share (`lang.md` 1.4).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Declared {
    /// An `external`, or the name of a `type`.
    Global(GlobalId),
    /// A type former, and its constructors.
    Former(TypeConId),
}

/// One end of an edge of a [`Scheme`]: a free level of the declaration,
/// which each mention gives a new node, or a node every mention shares.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Point {
    /// A free level of the declaration.
    Own(LevelId),
    /// A node as it is.
    Node(Level),
}

/// What the check of a declaration whose every mention stands at levels of
/// its own said of its free levels (`lang.md` 1.4): each constraint between
/// two of them, or between one of them and another node, along a path
/// through nodes the check made and no term names, strict when one step of
/// it is.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Scheme {
    /// The free levels, which a mention renames.
    pub own: Vec<LevelId>,
    /// `(from, to, strict)`: `from < to` when strict, `from <= to` otherwise.
    pub edges: Vec<(Point, Point, bool)>,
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
    /// type.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn fresh(&mut self) -> Level {
        let level = Level(self.nodes);
        self.nodes = self.nodes.saturating_add(1);
        level
    }

    /// The node of a level of the core. The same level is the same node.
    ///
    /// # Cost
    ///
    /// One lookup in a map keyed by core level, so logarithmic in the number of
    /// core levels seen; the first use of a level also calls [`Graph::fresh`]
    /// and inserts.
    ///
    /// # Called by
    ///
    /// `crate::eval::eval_term`, `crate::typing::type_con_type`,
    /// `crate::typing::type_of_term`, `crate::typing::check_type_con_parts`.
    pub fn of_core(&mut self, id: LevelId) -> Level {
        if let Some(level) = self.of_core.get(&id) {
            return *level;
        }
        let level = self.fresh();
        self.of_core.insert(id, level);
        let at = level.0 as usize;
        if self.core.len() <= at {
            self.core.resize(at.saturating_add(1), false);
        }
        if let Some(slot) = self.core.get_mut(at) {
            *slot = true;
        }
        level
    }

    /// The lowest level (`lang.md` 1.4), made at the first call. It is one
    /// node at every use, so no scheme reads through it.
    pub fn bottom(&mut self) -> Level {
        if let Some(bottom) = self.bottom {
            return bottom;
        }
        let bottom = self.fresh();
        let at = bottom.0 as usize;
        if self.core.len() <= at {
            self.core.resize(at.saturating_add(1), false);
        }
        if let Some(slot) = self.core.get_mut(at) {
            *slot = true;
        }
        self.bottom = Some(bottom);
        bottom
    }

    /// The scheme of `declared`, once its check gave it one.
    pub fn scheme_of(&self, declared: Declared) -> Option<&Scheme> {
        self.schemes.get(&declared)
    }

    /// How many nodes there are: a node made from now on is at this number
    /// or above.
    pub fn nodes(&self) -> u32 {
        self.nodes
    }

    /// The scheme of a declaration whose check recorded the constraints
    /// from `first` on and made the nodes from `made` on, with `own` its free
    /// levels (`lang.md` 1.4). A node made since that is the node of no level
    /// of the core stands in no term, so a path through such nodes is one
    /// edge of the scheme.
    ///
    /// # Cost
    ///
    /// Two searches from each own level over the constraints from `first`
    /// on, one forward and one backward, each through the nodes the check
    /// made only: the own levels times those constraints, at most.
    ///
    /// # Called by
    ///
    /// `crate::note_scheme`.
    pub fn scheme(&mut self, own: &[LevelId], first: usize, made: u32) -> Scheme {
        let mine: BTreeMap<Level, LevelId> = own.iter().map(|&id| (self.of_core(id), id)).collect();
        let core = &self.core;
        let between = |node: Level| {
            node.0 >= made
                && !mine.contains_key(&node)
                && !core.get(node.0 as usize).copied().unwrap_or(false)
        };
        let window = self.constraints.get(first..).unwrap_or(&[]);
        let mut forward: BTreeMap<Level, Vec<(Level, bool)>> = BTreeMap::new();
        let mut backward: BTreeMap<Level, Vec<(Level, bool)>> = BTreeMap::new();
        for step in window {
            forward
                .entry(step.lower)
                .or_default()
                .push((step.upper, step.strict));
            backward
                .entry(step.upper)
                .or_default()
                .push((step.lower, step.strict));
        }
        let point = |node: Level| match mine.get(&node) {
            Some(&id) => Point::Own(id),
            None => Point::Node(node),
        };
        let mut found: BTreeMap<(Point, Point), bool> = BTreeMap::new();
        for (&start, &id) in &mine {
            for (end, strict) in ends(&forward, start, &between) {
                let slot = found.entry((Point::Own(id), point(end))).or_insert(false);
                *slot |= strict;
            }
            for (end, strict) in ends(&backward, start, &between) {
                // A path between two own levels is found forward from the
                // first.
                if !mine.contains_key(&end) {
                    let slot = found.entry((point(end), Point::Own(id))).or_insert(false);
                    *slot |= strict;
                }
            }
        }
        Scheme {
            own: own.to_vec(),
            edges: found
                .into_iter()
                .map(|((from, to), strict)| (from, to, strict))
                .collect(),
        }
    }

    /// The nodes a mention of a declaration of scheme `scheme` stands at: a
    /// new one for each free level, with the constraints of the scheme put on
    /// them, asked for by `origin` in the check of `global` (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// One [`Graph::fresh`] for each own level and one constraint for each
    /// edge of the scheme.
    ///
    /// # Called by
    ///
    /// `crate::typing::global_type`, `crate::typing::type_con_type`,
    /// `crate::typing::ctor_type`.
    pub fn mention(
        &mut self,
        scheme: &Scheme,
        global: GlobalId,
        origin: Origin,
    ) -> BTreeMap<LevelId, Level> {
        let renamed: BTreeMap<LevelId, Level> =
            scheme.own.iter().map(|&id| (id, self.fresh())).collect();
        for &(from, to, strict) in &scheme.edges {
            let node = |point: Point| match point {
                Point::Own(id) => renamed.get(&id).copied().unwrap_or(Level(u32::MAX)),
                Point::Node(node) => node,
            };
            let (lower, upper) = (node(from), node(to));
            match strict {
                true => self.less(lower, upper, global, origin),
                false => self.at_most(lower, upper, global, origin),
            }
        }
        renamed
    }

    /// Records `lower < upper`, asked for by `origin` in the check of `global`.
    ///
    /// # Cost
    ///
    /// Constant time: appends one [`Constraint`]. Nothing is checked here;
    /// [`Graph::cycle`] does it once for the whole run.
    ///
    /// # Called by
    ///
    /// `crate::typing::type_of_term`.
    pub fn less(&mut self, lower: Level, upper: Level, global: GlobalId, origin: Origin) {
        self.constraints.push(Constraint {
            lower,
            upper,
            strict: true,
            global,
            origin,
        });
    }

    /// Records `lower <= upper`, asked for by `origin` in the check of
    /// `global`.
    ///
    /// # Cost
    ///
    /// Constant time: appends one [`Constraint`]. Nothing is checked here;
    /// [`Graph::cycle`] does it once for the whole run.
    ///
    /// # Called by
    ///
    /// [`crate::conv::conv`], `crate::typing::fits`,
    /// `crate::typing::sort_above`, `crate::typing::check_type_con_parts`.
    pub fn at_most(&mut self, lower: Level, upper: Level, global: GlobalId, origin: Origin) {
        self.constraints.push(Constraint {
            lower,
            upper,
            strict: false,
            global,
            origin,
        });
    }

    /// A node above every one of `inputs`, asked for by `origin` in the check
    /// of `global`. It is the level of a `Pi` or a tuple type, which is at
    /// least the level of each binder and of the result (`lang.md` 1.4). No
    /// constraint holds it down from above, so it stands for the least upper
    /// bound: a cycle through it is a cycle through one of its inputs.
    ///
    /// # Cost
    ///
    /// One [`Graph::fresh`] and one [`Graph::at_most`] per input, so linear in the
    /// number of inputs.
    pub fn max(&mut self, inputs: &[Level], global: GlobalId, origin: Origin) -> Level {
        let level = self.fresh();
        for input in inputs {
            self.at_most(*input, level, global, origin);
        }
        level
    }

    /// Every constraint, in the order they were recorded.
    pub fn constraints(&self) -> &[Constraint] {
        &self.constraints
    }

    /// How many nodes and how many constraints the graph holds: where one
    /// part of a check starts, so that the nodes it makes and the
    /// constraints it records are those past it.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub(crate) fn mark(&self) -> (u32, usize) {
        (self.nodes, self.constraints.len())
    }

    /// The level of the core that each node stands for, for the nodes that
    /// stand for one.
    ///
    /// # Cost
    ///
    /// Linear in the levels of the core seen, times the logarithm of their
    /// number.
    pub(crate) fn core_nodes(&self) -> BTreeMap<Level, LevelId> {
        self.of_core
            .iter()
            .map(|(core, level)| (*level, *core))
            .collect()
    }

    /// The cycle through a strict step that the constraints close first, or
    /// `None` when the levels can be given numbers. It is found in the
    /// shortest run of constraints, from the first recorded, that holds one,
    /// so the last constraint of that run is the step that closes it.
    ///
    /// # Cost
    ///
    /// Builds the successor lists of the graph and runs [`strong_components`] over
    /// them once for all the constraints, then once more for each step of a binary
    /// search over the prefixes of the constraints, so about `log2(C) + 1` passes
    /// for `C` constraints. Each pass is linear in the nodes and constraints it
    /// reads: it allocates a list per node, and finds the cycle of the first strict
    /// step inside one component by a breadth-first search kept to that component.
    /// The answer is `None` after the first pass when there is no cycle, which is
    /// the common case.
    ///
    /// # Mirrors
    ///
    /// [`lus_core::level::LevelGraph::check`], the cycle through a strict step of
    /// `lang.md` 1.4.
    ///
    /// # Called by
    ///
    /// [`crate::level::check_levels`].
    pub fn cycle(&self) -> Option<Cycle> {
        let all = self.constraints.len();
        let mut found = self.cycle_among(all)?;
        // A run that holds a cycle stays one when it grows, so the shortest
        // is found by halving: `none` holds none, `some` holds one.
        let (mut none, mut some) = (0usize, all);
        while some - none > 1 {
            let middle = none + (some - none) / 2;
            match self.cycle_among(middle) {
                Some(cycle) => {
                    found = cycle;
                    some = middle;
                }
                None => none = middle,
            }
        }
        if let Some(closing) = some.checked_sub(1).and_then(|at| self.constraints.get(at)) {
            found.closing = *closing;
        }
        Some(found)
    }

    /// A cycle through a strict step among the first `count` constraints.
    fn cycle_among(&self, len: usize) -> Option<Cycle> {
        let constraints = self.constraints.get(..len)?;
        // A constraint may name a node `fresh` never made, so the nodes
        // counted are those the constraints reach as well.
        let count = constraints
            .iter()
            .map(|c| c.lower.0.max(c.upper.0).saturating_add(1))
            .fold(self.nodes, u32::max);
        let mut successors: Vec<Vec<u32>> = vec![Vec::new(); count as usize];
        for constraint in constraints {
            if let Some(out) = successors.get_mut(constraint.lower.0 as usize) {
                out.push(constraint.upper.0);
            }
        }
        let component = strong_components(&successors);
        let strict = constraints.iter().find(|c| {
            c.strict && component.get(c.lower.0 as usize) == component.get(c.upper.0 as usize)
        });
        let Some(strict) = strict else {
            return self.cycle_through_bottom(constraints, &successors);
        };
        let within = component.get(strict.lower.0 as usize).copied();
        let nodes = path_within(
            &successors,
            &component,
            within,
            strict.upper.0,
            strict.lower.0,
        );
        let mut cycle = vec![strict.lower];
        cycle.extend(
            nodes
                .into_iter()
                .filter(|node| *node != strict.lower.0)
                .map(Level),
        );
        Some(Cycle {
            closing: *strict,
            strict: *strict,
            nodes: cycle,
        })
    }
}

/// The nodes past `start` along `next` that `between` does not hold, each
/// with whether a path to it through nodes `between` holds goes through a
/// strict step. A node reached both ways is given twice.
fn ends(
    next: &BTreeMap<Level, Vec<(Level, bool)>>,
    start: Level,
    between: &dyn Fn(Level) -> bool,
) -> Vec<(Level, bool)> {
    let mut seen: std::collections::BTreeSet<(Level, bool)> = std::collections::BTreeSet::new();
    let mut queue: VecDeque<(Level, bool)> = VecDeque::from([(start, false)]);
    let mut out = Vec::new();
    while let Some((at, strict)) = queue.pop_front() {
        for &(to, step) in next.get(&at).map(Vec::as_slice).unwrap_or(&[]) {
            let strict = strict || step;
            if !seen.insert((to, strict)) {
                continue;
            }
            if between(to) {
                queue.push_back((to, strict));
            } else {
                out.push((to, strict));
            }
        }
    }
    out
}

impl Graph {
    /// A cycle through the lowest level among `constraints`, whose successor
    /// lists are `successors`: a strict step into a node that reaches the
    /// lowest level, which is at most every node, the smaller side of the
    /// step among them.
    ///
    /// # Cost
    ///
    /// Nothing without a lowest level. With one, the lists of the steps that
    /// enter each node, a search back from the lowest level and one forward
    /// from the step it finds: linear in the nodes and the constraints.
    fn cycle_through_bottom(
        &self,
        constraints: &[Constraint],
        successors: &[Vec<u32>],
    ) -> Option<Cycle> {
        let bottom = self.bottom?;
        let mut into: Vec<Vec<u32>> = vec![Vec::new(); successors.len()];
        for (from, out) in successors.iter().enumerate() {
            for &to in out {
                if let Some(list) = into.get_mut(to as usize) {
                    list.push(u32::try_from(from).unwrap_or(u32::MAX));
                }
            }
        }
        let mut reaches = vec![false; successors.len()];
        if let Some(slot) = reaches.get_mut(bottom.0 as usize) {
            *slot = true;
        }
        let mut todo = vec![bottom.0];
        while let Some(at) = todo.pop() {
            for &from in into.get(at as usize).into_iter().flatten() {
                if let Some(slot) = reaches.get_mut(from as usize)
                    && !*slot
                {
                    *slot = true;
                    todo.push(from);
                }
            }
        }
        let strict = constraints
            .iter()
            .find(|c| c.strict && reaches.get(c.upper.0 as usize).copied().unwrap_or(false))?;
        // The nodes that reach the lowest level are one component of the
        // graph with the steps up from it.
        let component: Vec<u32> = reaches.iter().map(|&reached| u32::from(!reached)).collect();
        let down = path_within(successors, &component, Some(0), strict.upper.0, bottom.0);
        let mut nodes = vec![strict.lower];
        nodes.extend(
            down.into_iter()
                .filter(|node| *node != strict.lower.0)
                .map(Level),
        );
        Some(Cycle {
            closing: *strict,
            strict: *strict,
            nodes,
        })
    }
}

/// A cycle of the level graph that goes through a strict step.
///
/// # Invariants
///
/// `nodes` starts at the lower end of `strict` and holds each node of the cycle
/// once.
///
/// # Mirrors
///
/// [`lus_core::level::LevelCycle`], the cycle of `lang.md` 1.4.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Cycle {
    /// The constraint that closes the cycle: the last of the shortest run of
    /// constraints that holds it. The refusal stands where it was asked for.
    pub closing: Constraint,
    /// The strict constraint the cycle goes through.
    pub strict: Constraint,
    /// The nodes of the cycle in order, from the lower end of the strict step
    /// back to just before it.
    pub nodes: Vec<Level>,
}

/// The nodes on a shortest path from `from` to `to` that stays in the
/// component `within`, both ends included. The two are in one component, so
/// the path exists; an empty list is returned only if the component numbers
/// lie.
fn path_within(
    successors: &[Vec<u32>],
    component: &[u32],
    within: Option<u32>,
    from: u32,
    to: u32,
) -> Vec<u32> {
    let mut came_from: Vec<Option<u32>> = vec![None; successors.len()];
    let mut queue = std::collections::VecDeque::from([from]);
    let mut seen = vec![false; successors.len()];
    if let Some(slot) = seen.get_mut(from as usize) {
        *slot = true;
    }
    while let Some(node) = queue.pop_front() {
        if node == to {
            let mut path = vec![to];
            let mut at = to;
            while let Some(Some(before)) = came_from.get(at as usize) {
                path.push(*before);
                at = *before;
            }
            path.reverse();
            return path;
        }
        for next in successors.get(node as usize).into_iter().flatten() {
            let inside = component.get(*next as usize).copied() == within;
            let fresh = seen.get(*next as usize).is_some_and(|seen| !seen);
            if inside && fresh {
                if let Some(slot) = seen.get_mut(*next as usize) {
                    *slot = true;
                }
                if let Some(slot) = came_from.get_mut(*next as usize) {
                    *slot = Some(node);
                }
                queue.push_back(*next);
            }
        }
    }
    Vec::new()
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
/// [`crate::level::Graph::cycle_among`], `crate::positivity::cycle_of`,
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

/// Writes `value` at `at` when the slot exists.
fn set<T>(slots: &mut [T], at: usize, value: T) {
    if let Some(slot) = slots.get_mut(at) {
        *slot = value;
    }
}

/// The level check over the constraints of the whole program, which refuses
/// with `Why::Universe` when a cycle goes through a strict step (`lang.md`
/// 1.4). The refusal names the global and the term that asked for the
/// constraint that closes the cycle; `Graph::cycle` gives its nodes.
///
/// # Cost
///
/// One [`Graph::cycle`] over every constraint the run recorded: about
/// `log2(C) + 1` linear passes when there is a cycle and one when there is none.
/// It is called once for a program, after every global is checked.
///
/// # Mirrors
///
/// [`lus_core::level::LevelGraph::check`], the cycle through a strict step of
/// `lang.md` 1.4.
///
/// # Called by
///
/// [`crate::Checking::finish`].
pub fn check_levels<S: Terms>(kernel: &Kernel<'_, S>) -> Result<(), Refusal> {
    match kernel.levels.cycle() {
        None => Ok(()),
        Some(cycle) => Err(Refusal {
            origin: cycle.closing.origin,
            global: cycle.closing.global,
            why: Why::Universe,
        }),
    }
}

/// Puts the content `P` of the library's `Invariant`, the sort of the second
/// binder of its type, at the lowest level (`lang.md` 1.4, 4.8), as asked by
/// the check of `id` when `id` is that `external`. The constraint is part of
/// that check, so the scheme of `Invariant` holds it and every mention keeps
/// `P` at the lowest level.
///
/// # Cost
///
/// A lookup of the name, and for `Invariant` one read of its type.
///
/// # Called by
///
/// `crate::Checking::module`.
pub fn pin_content<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) {
    use lus_core::term::Term;
    let builtins = kernel.signature.builtins();
    if builtins.global(lus_core::library::Known::InvariantInvariant) != Some(id) {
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

/// Reads the scheme of the global `id` off its check, which recorded the
/// constraints from `first` on and made the nodes from `made` on, where every
/// mention of it stands at levels of its own (`lang.md` 1.4): an `external`,
/// whose own levels are those its type names; a definition of the library
/// that the checker knows, whose own levels are those its type and its body
/// name but those its body names past the binders of the function it is; or
/// the name of a `type`, whose
/// own levels are those its type, its value, the parameters and the indices
/// of its former and its sort name, but those that a field or the result of a
/// constructor names, which are kept: one level at every mention. The
/// scheme of the name is the scheme of its former and of its constructors.
/// A mention needs of its levels only what this check asked of them, so a
/// level another declaration names too is renamed as well: that one stays
/// at the levels it names.
///
/// # Cost
///
/// One walk of the type and the value of the global and of the telescopes
/// of its former and of its constructors, then [`Graph::scheme`].
///
/// # Called by
///
/// `crate::Checking::module`.
pub fn note_scheme<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId, first: usize, made: u32) {
    let store = kernel.store;
    let signature = kernel.signature;
    let Some(decl) = signature.global(id).copied() else {
        return;
    };
    let former = crate::bound_type_con(kernel, id);
    // A definition the library names, which no copy stands for, is read at
    // levels of its own but for those its body names past the binders of the
    // function it is: no rule reads the type of one of those binders.
    let known = decl.kind == lus_core::signature::GlobalKind::Def
        && former.is_none()
        && signature.builtins().known_of(id).is_some();
    if decl.kind != lus_core::signature::GlobalKind::Extern && former.is_none() && !known {
        return;
    }
    let mut named: Vec<TermId> = [Some(decl.ty), decl.body()].into_iter().flatten().collect();
    let mut fields: Vec<TermId> = Vec::new();
    if let Some(body) = decl.body().filter(|_| known) {
        fields.push(match store.term(body) {
            Some(lus_core::term::Term::Lam(_, inner)) => inner,
            _ => body,
        });
    }
    let mut sorts: Vec<LevelId> = Vec::new();
    if let Some(former) = former.and_then(|former| signature.type_con(former)) {
        sorts.push(former.level);
        for telescope in [former.params, former.indices] {
            named.extend(
                store
                    .telescope(telescope)
                    .unwrap_or(&[])
                    .iter()
                    .map(|binder| binder.ty),
            );
        }
        for ctor in former.ctors.iter().filter_map(|&ctor| signature.ctor(ctor)) {
            fields.extend(
                store
                    .telescope(ctor.fields)
                    .unwrap_or(&[])
                    .iter()
                    .map(|binder| binder.ty),
            );
            fields.extend(store.terms(ctor.result_indices).iter().copied());
        }
    }
    let mut own = levels_named(kernel, &named);
    own.extend(sorts);
    let kept = levels_read(kernel, &fields);
    let own: Vec<LevelId> = own
        .into_iter()
        .filter(|level| !kept.contains(level))
        .collect();
    if own.is_empty() {
        return;
    }
    let scheme = kernel.levels.scheme(&own, first, made);
    if let Some(former) = former {
        kernel
            .levels
            .schemes
            .insert(Declared::Former(former), scheme.clone());
    }
    kernel.levels.schemes.insert(Declared::Global(id), scheme);
}

/// The levels the sorts of `roots` stand at outside a proof, each node read
/// once: a decided hole, an `ap` and the proof a cast is along are skipped,
/// since no rule reads a proof (`lang.md` 1.4, 1.5).
fn levels_read<S: Terms>(
    kernel: &Kernel<'_, S>,
    roots: &[TermId],
) -> std::collections::BTreeSet<LevelId> {
    use lus_core::term::Term;
    let mut found = std::collections::BTreeSet::new();
    let mut seen = std::collections::BTreeSet::new();
    let mut todo: Vec<TermId> = roots.to_vec();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(term) = kernel.store.term(at) else {
            continue;
        };
        match term {
            Term::Sort(level, _) => {
                found.insert(level);
            }
            Term::Decided(_) | Term::Ap(_) => {}
            Term::Cast(range) => {
                let parts = kernel.store.terms(range);
                todo.extend(
                    parts
                        .iter()
                        .enumerate()
                        .filter(|(at, _)| *at != 2)
                        .map(|(_, &part)| part),
                );
            }
            _ => {
                let _ = lus_core::children::each_child(
                    kernel.store,
                    kernel.signature,
                    term,
                    &mut |child| {
                        todo.push(child.term);
                    },
                );
            }
        }
    }
    found
}

/// The levels the sorts of `roots` stand at, each node read once.
fn levels_named<S: Terms>(
    kernel: &Kernel<'_, S>,
    roots: &[TermId],
) -> std::collections::BTreeSet<LevelId> {
    use lus_core::term::Term;
    let mut found = std::collections::BTreeSet::new();
    let mut seen = std::collections::BTreeSet::new();
    let mut todo: Vec<TermId> = roots.to_vec();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(term) = kernel.store.term(at) else {
            continue;
        };
        if let Term::Sort(level, _) = term {
            found.insert(level);
        }
        // A level a decided hole names is renamed with the others: it is
        // read only in a proof (`lang.md` 1.4).
        if let Term::Decided(decided) = term
            && let Some(data) = kernel.store.decided(decided)
        {
            todo.push(data.goal);
            todo.extend(kernel.store.terms(data.hypotheses).iter().copied());
        }
        let _ =
            lus_core::children::each_child(kernel.store, kernel.signature, term, &mut |child| {
                todo.push(child.term);
            });
    }
    found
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

    #[test]
    fn a_strict_step_into_a_node_at_the_bottom_is_a_cycle() {
        let mut graph = Graph::new();
        let (low, pinned, field) = (graph.fresh(), graph.fresh(), graph.fresh());
        let bottom = graph.bottom();
        assert_eq!(graph.bottom(), bottom);
        let global = GlobalId::new(0);
        graph.at_most(pinned, bottom, global, Origin(1));
        graph.at_most(low, pinned, global, Origin(2));
        assert_eq!(graph.cycle(), None);
        graph.less(field, low, global, Origin(3));
        let cycle = graph.cycle();
        assert_eq!(
            cycle.as_ref().map(|cycle| cycle.nodes.clone()),
            Some(vec![field, low, pinned, bottom])
        );
        assert_eq!(cycle.map(|cycle| cycle.closing.origin), Some(Origin(3)));
    }

    #[test]
    fn a_node_no_one_made_is_still_counted() {
        let mut graph = Graph::new();
        graph.less(Level(5), Level(5), GlobalId::new(0), Origin(1));
        let cycle = graph.cycle();
        assert_eq!(cycle.map(|cycle| cycle.nodes), Some(vec![Level(5)]));
    }
}
