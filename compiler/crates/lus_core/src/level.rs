//! Universe levels: the graph of constraints and its check.
//!
//! `lang.md` 1.4 is the specification. Checking a program collects `a <= b`
//! and `a < b` between the levels its `Type`s stand for. The program is
//! accepted when no cycle of the graph goes through a `<`. A cycle of `<=`
//! only says that those levels are equal, which is fine. The lowest level is
//! below every level, with no edge written for it: a `<` into a level that
//! is at most the lowest one goes around a cycle through it.
//!
//! Nothing here recurses on the Rust stack and nothing here reads a hash map,
//! so a program with a long chain of levels is checked without a deep stack
//! and the answer of two equal runs is the same.

use std::collections::VecDeque;

use crate::components::components;
use crate::count;
use crate::error::CoreError;
use crate::ids::{LevelId, Origin};

/// The place of a node that no pass has reached yet.
const NONE: u32 = u32::MAX;

/// One constraint between two levels, with the use that made it.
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
    /// True for `from < to`, false for `from <= to`.
    pub strict: bool,
    /// The use that made this constraint.
    pub origin: Origin,
}

/// A cycle of the graph that goes through a `<`, which is what makes a program
/// fail with LUS2006. The elaborator maps each `Origin` back to a span.
///
/// # Invariants
///
/// `strict` is `edges[0]`. The edges close a walk: each starts where the one
/// before it ends, and the last ends where the first starts.
///
/// # Mirrors
///
/// `lus_kernel::level::Cycle` checks this again: a cycle of the level graph
/// through a strict step (`lang.md` 1.4).
///
/// # Called by
///
/// [`LevelGraph::check`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LevelCycle {
    /// The `<` edge the cycle starts at. It is also `edges[0]`; it is kept
    /// apart so that reading it needs no bound check.
    strict: LevelEdge,
    /// The whole cycle: the `<` edge, then the path from its larger side back
    /// to its smaller side. Each edge starts where the one before it ends, and
    /// the last one ends where the first one starts.
    edges: Vec<LevelEdge>,
}

impl LevelCycle {
    /// The edges of the cycle, the `<` edge first.
    pub fn edges(&self) -> &[LevelEdge] {
        &self.edges
    }

    /// The `<` edge that makes this cycle an error.
    pub fn strict_edge(&self) -> LevelEdge {
        self.strict
    }

    /// How many edges the cycle has. It is at least one, since a `<` from a
    /// level to itself is already a cycle.
    pub fn len(&self) -> usize {
        self.edges.len()
    }

    /// Always false: a cycle holds at least its `<` edge.
    pub fn is_empty(&self) -> bool {
        self.edges.is_empty()
    }
}

/// A point in the history of a [`LevelGraph`], which the graph can be taken
/// back to: how many levels and how many constraints it held.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LevelMark {
    levels: usize,
    edges: usize,
    bottom: Option<LevelId>,
    lowered: usize,
}

/// The constraints between the universe levels of one program.
///
/// Levels are made by [`LevelGraph::fresh`], constraints by the `add_*`
/// functions, and [`LevelGraph::check`] answers whether the program is
/// accepted.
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
    /// For each level, the places in `edges` of the constraints that leave it,
    /// in the order they were added. `LevelId` indexes this, so its length is
    /// also the number of levels.
    out: Vec<Vec<u32>>,
    /// The lowest level, once one was asked for: every level is at least it,
    /// with no edge written for that (`lang.md` 1.4).
    bottom: Option<LevelId>,
    /// For each level, the places in `edges` of the constraints that enter
    /// it, in the order they were added.
    into: Vec<Vec<u32>>,
    /// For each level, whether a path of constraints leads from it to the
    /// lowest level: it is at most that level, so it is that level.
    low: Vec<bool>,
    /// The levels `low` holds, in the order they came to, each with how many
    /// constraints the graph held then, so that a rewind takes them back.
    lowered: Vec<(LevelId, u32)>,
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
        self.into.push(Vec::new());
        self.low.push(false);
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
        self.add(a, b, false, origin)
    }

    /// Records `a < b`: a type at level `a` used as a value of a type at level
    /// `b`. A level this graph did not make adds nothing and gives
    /// `CoreError::BadId`.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::level_lt`.
    pub fn add_lt(&mut self, a: LevelId, b: LevelId, origin: Origin) -> Result<(), CoreError> {
        self.add(a, b, true, origin)
    }

    /// Records `a = b` as the two edges `a <= b` and `b <= a`, in that order.
    /// A level this graph did not make adds neither and gives
    /// `CoreError::BadId`.
    ///
    /// # Cost
    ///
    /// Reads both ends, then pushes two edges, one for each direction.
    /// Constant time, amortised.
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
        self.add(a, b, false, origin)?;
        self.add(b, a, false, origin)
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
            lowered: self.lowered.len(),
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
        if mark.edges >= self.edges.len() && mark.levels >= self.out.len() {
            return;
        }
        // Each list holds places in the order the edges were added, so the
        // place of an edge taken back is at the end of the list it leaves.
        for edge in self.edges.iter().skip(mark.edges) {
            if let Some(list) = self.out.get_mut(edge.from.index() as usize) {
                list.pop();
            }
            if let Some(list) = self.into.get_mut(edge.to.index() as usize) {
                list.pop();
            }
        }
        self.edges.truncate(mark.edges);
        self.out.truncate(mark.levels);
        self.bottom = mark.bottom;
        for (level, _) in self.lowered.drain(mark.lowered..) {
            if let Some(slot) = self.low.get_mut(level.index() as usize) {
                *slot = false;
            }
        }
        self.into.truncate(mark.levels);
        self.low.truncate(mark.levels);
    }

    /// The lowest level (`lang.md` 1.4): every level is at least it. It is
    /// made at the first call and is the same at every later one.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::declare`, for the content of `Invariant`.
    pub fn bottom(&mut self) -> LevelId {
        match self.bottom {
            Some(bottom) => bottom,
            None => {
                let bottom = self.fresh();
                self.bottom = Some(bottom);
                self.lower(bottom);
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

    /// The constraints that leave `level`, in the order they were added.
    ///
    /// # Called by
    ///
    /// [`crate::instance::closes_cycle`].
    pub fn leaving(&self, level: LevelId) -> impl Iterator<Item = &LevelEdge> {
        self.out
            .get(level.index() as usize)
            .map(Vec::as_slice)
            .unwrap_or(&[])
            .iter()
            .filter_map(|&place| self.edges.get(place as usize))
    }

    /// Accepts the program when no cycle of the graph goes through a `<`
    /// (`lang.md` 1.4), and otherwise gives one such cycle.
    ///
    /// The answer is fixed by the sequence of `add_*` calls alone: no hash map
    /// is read anywhere in the pass. The cycle starts at the first `<` edge,
    /// by the order the edges were added, whose two ends lie in one strongly
    /// connected component, and it is a shortest cycle through that edge,
    /// found by breadth first search that follows the edges leaving a level in
    /// the order they were added.
    ///
    /// Across two runs that add the same edges in another order, what stays
    /// the same is the `<` edge the cycle starts at, as long as it is still
    /// the first such edge, and the length of the cycle, which is the shortest
    /// one. Which of several shortest paths closes it may differ, because the
    /// search follows the edges of a level in the order they were added.
    ///
    /// # Cost
    ///
    /// Calls [`components`] once over all the levels and all the edges, so linear in
    /// the levels and the edges (each component is also sorted by number). A scan of
    /// the edges finds the first `<` edge inside one component. Only when there is
    /// one, a breadth first search inside that component finds the shortest path
    /// back, linear in its levels and edges. It reads the whole graph on every
    /// call; the elaborator calls it once per run.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::level::Graph::cycle` checks this again: the cycle through a
    /// strict step that makes a program refused (`lang.md` 1.4).
    /// `lus_kernel::level::check_levels` checks this again: a program is
    /// accepted only when no level cycle goes through a strict step (`lang.md`
    /// 1.4).
    ///
    /// # Called by
    ///
    /// `lus_elab::top::universe_cycle`.
    pub fn check(&self) -> Result<(), LevelCycle> {
        let component = self.components();
        let strict = self
            .edges
            .iter()
            .copied()
            .find(|edge| edge.strict && same_component(&component, edge.from, edge.to));
        let Some(strict) = strict else {
            return self.check_bottom();
        };
        // Every level on a path from `strict.to` back to `strict.from` lies in
        // their component, so the search stays inside it.
        let back = self.shortest_path(strict.to, strict.from, &component);
        let mut edges = Vec::with_capacity(back.len() + 1);
        edges.push(strict);
        edges.extend(back);
        Err(LevelCycle { strict, edges })
    }

    /// The cycles that go through the lowest level: every level is at least
    /// it, so a `<` into a level that reaches it goes around one, back from
    /// the lowest level to the smaller side of the `<`. The cycle is the
    /// first such `<`, a shortest path from its larger side down to the
    /// lowest level, and the step from that level back up, which no edge
    /// writes and which stands where the `<` does.
    ///
    /// # Cost
    ///
    /// Nothing without a lowest level. With one, a read of the edges for a
    /// `<` into a level at most the lowest one, which the graph keeps, and
    /// one search forward from that `<`: linear in the levels and the edges.
    fn check_bottom(&self) -> Result<(), LevelCycle> {
        let Some(bottom) = self.bottom else {
            return Ok(());
        };
        let reaches = &self.low;
        let strict = self
            .edges
            .iter()
            .copied()
            .find(|edge| edge.strict && flag(reaches, edge.to.index() as usize));
        let Some(strict) = strict else {
            return Ok(());
        };
        // Every level on a path from the larger side down to the lowest level
        // reaches it, so the search stays among them.
        let marks: Vec<u32> = reaches
            .iter()
            .map(|&reached| if reached { 0 } else { NONE })
            .collect();
        let down = self.shortest_path(strict.to, bottom, &marks);
        let up = LevelEdge {
            from: bottom,
            to: strict.from,
            strict: false,
            origin: strict.origin,
        };
        let mut edges = Vec::with_capacity(down.len() + 2);
        edges.push(strict);
        edges.extend(down);
        if bottom != strict.from {
            edges.push(up);
        }
        Err(LevelCycle { strict, edges })
    }

    /// Adds one edge, once both of its ends are levels this graph made.
    fn add(
        &mut self,
        a: LevelId,
        b: LevelId,
        strict: bool,
        origin: Origin,
    ) -> Result<(), CoreError> {
        if !self.holds(a) || !self.holds(b) {
            return Err(CoreError::BadId);
        }
        let place = count(self.edges.len());
        self.edges.push(LevelEdge {
            from: a,
            to: b,
            strict,
            origin,
        });
        if let Some(list) = self.out.get_mut(a.index() as usize) {
            list.push(place);
        }
        if let Some(list) = self.into.get_mut(b.index() as usize) {
            list.push(place);
        }
        if flag(&self.low, b.index() as usize) {
            self.lower(a);
        }
        Ok(())
    }

    /// Marks `level` and every level a path of constraints leads from to it
    /// as at most the lowest level, with how many constraints the graph
    /// holds now.
    ///
    /// # Cost
    ///
    /// One search back over the constraints that enter the levels it marks:
    /// each level is marked once, so over a run linear in the levels and
    /// the constraints.
    fn lower(&mut self, level: LevelId) {
        let now = count(self.edges.len());
        let mut todo = vec![level];
        while let Some(at) = todo.pop() {
            let index = at.index() as usize;
            if flag(&self.low, index) {
                continue;
            }
            raise(&mut self.low, index);
            self.lowered.push((at, now));
            for &place in self.into.get(index).map(Vec::as_slice).unwrap_or(&[]) {
                if let Some(edge) = self.edges.get(place as usize) {
                    todo.push(edge.from);
                }
            }
        }
    }

    /// True when the constraints from `first_edge` on close a cycle through
    /// the lowest level: a `<` among them into a level at most the lowest
    /// one, or a `<` into a level they brought down to it (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// A read of each constraint from `first_edge` on, and of the
    /// constraints that enter each level brought down since.
    ///
    /// # Called by
    ///
    /// [`crate::instance::closes_cycle`].
    pub fn closes_through_bottom(&self, first_edge: usize) -> bool {
        if self.bottom.is_none() {
            return false;
        }
        let window = self.edges.get(first_edge..).unwrap_or(&[]);
        if window
            .iter()
            .any(|edge| edge.strict && flag(&self.low, edge.to.index() as usize))
        {
            return true;
        }
        self.lowered
            .iter()
            .rev()
            .take_while(|(_, then)| *then as usize >= first_edge)
            .any(|(level, _)| {
                self.into
                    .get(level.index() as usize)
                    .map(Vec::as_slice)
                    .unwrap_or(&[])
                    .iter()
                    .filter_map(|&place| self.edges.get(place as usize))
                    .any(|edge| edge.strict)
            })
    }

    /// True when this graph made `id`.
    fn holds(&self, id: LevelId) -> bool {
        (id.index() as usize) < self.out.len()
    }

    /// The strongly connected component of each level, as a number.
    fn components(&self) -> Vec<u32> {
        let targets: Vec<Vec<usize>> = self
            .out
            .iter()
            .map(|list| {
                list.iter()
                    .filter_map(|&place| self.edges.get(place as usize))
                    .map(|edge| edge.to.index() as usize)
                    .collect()
            })
            .collect();
        let mut component = vec![NONE; self.out.len()];
        for (number, members) in components(self.out.len(), &targets).into_iter().enumerate() {
            for member in members {
                write(&mut component, member, count(number));
            }
        }
        component
    }

    /// A path of fewest edges from `start` to `target` inside the component
    /// they share, or an empty path when they are one level. The edges leaving
    /// a level are followed in the order they were added, so the path does not
    /// depend on anything but the sequence of calls that built the graph.
    fn shortest_path(&self, start: LevelId, target: LevelId, component: &[u32]) -> Vec<LevelEdge> {
        let start = start.index() as usize;
        let target = target.index() as usize;
        if start == target {
            return Vec::new();
        }
        let size = self.out.len();
        let mut seen = vec![false; size];
        // For each level, the place in `edges` of the edge that reached it.
        let mut came = vec![NONE; size];
        let mut queue: VecDeque<usize> = VecDeque::new();
        raise(&mut seen, start);
        queue.push_back(start);
        let mut found = false;

        'search: while let Some(node) = queue.pop_front() {
            let Some(list) = self.out.get(node) else {
                continue;
            };
            for &place in list {
                let Some(edge) = self.edges.get(place as usize) else {
                    continue;
                };
                let next = edge.to.index() as usize;
                if !same_component(component, edge.from, edge.to) || flag(&seen, next) {
                    continue;
                }
                raise(&mut seen, next);
                write(&mut came, next, place);
                if next == target {
                    found = true;
                    break 'search;
                }
                queue.push_back(next);
            }
        }
        if !found {
            return Vec::new();
        }

        let mut path = Vec::new();
        let mut node = target;
        // The edges that reached the levels form a tree, so this walk ends;
        // the bound only keeps the function total.
        for _ in 0..size {
            if node == start {
                break;
            }
            let place = read(&came, node);
            let Some(edge) = self.edges.get(place as usize) else {
                break;
            };
            path.push(*edge);
            node = edge.from.index() as usize;
        }
        path.reverse();
        path
    }
}

/// True when both levels are known and lie in one strongly connected
/// component. Two levels the pass never saw are never called equal.
fn same_component(component: &[u32], a: LevelId, b: LevelId) -> bool {
    match (
        component.get(a.index() as usize),
        component.get(b.index() as usize),
    ) {
        (Some(left), Some(right)) => left == right && *left != NONE,
        _ => false,
    }
}

/// Reads a slot. An index past the end is not reachable, since every index
/// comes from a level the graph made; `NONE` keeps the read total.
fn read(slot: &[u32], at: usize) -> u32 {
    slot.get(at).copied().unwrap_or(NONE)
}

/// Writes a slot, and does nothing when the index is past the end.
fn write(slot: &mut [u32], at: usize, value: u32) {
    if let Some(cell) = slot.get_mut(at) {
        *cell = value;
    }
}

/// Reads a mark, and reads a slot past the end as not marked.
fn flag(slot: &[bool], at: usize) -> bool {
    slot.get(at).copied().unwrap_or(false)
}

/// Marks a slot.
fn raise(slot: &mut [bool], at: usize) {
    if let Some(cell) = slot.get_mut(at) {
        *cell = true;
    }
}

lus_image::image_struct!(LevelEdge {
    from,
    to,
    strict,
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

    /// An edge as something that can be sorted, so that a test can look one up
    /// without walking the whole graph.
    fn key(edge: &LevelEdge) -> (u32, u32, bool, u32) {
        (
            edge.from.index(),
            edge.to.index(),
            edge.strict,
            edge.origin.0,
        )
    }

    /// Checks that the cycle is a real closed walk of the graph and that it
    /// starts at a `<` edge.
    fn assert_real_cycle(graph: &LevelGraph, cycle: &LevelCycle) {
        let edges = cycle.edges();
        let (first, rest) = match edges.split_first() {
            Some(parts) => parts,
            None => panic!("a cycle with no edge"),
        };
        assert!(first.strict, "the cycle does not start at a `<` edge");
        assert_eq!(*first, cycle.strict_edge());
        assert_eq!(cycle.len(), edges.len());
        assert!(!cycle.is_empty());
        let mut node = first.to;
        for edge in rest {
            assert_eq!(edge.from, node, "the cycle is not a walk");
            node = edge.to;
        }
        assert_eq!(node, first.from, "the walk does not close");
        let mut known: Vec<(u32, u32, bool, u32)> = graph.edges().iter().map(key).collect();
        known.sort_unstable();
        for edge in edges {
            assert!(
                known.binary_search(&key(edge)).is_ok(),
                "the cycle holds an edge the graph does not"
            );
        }
    }

    #[test]
    fn a_graph_with_no_edge_is_accepted() {
        let mut graph = LevelGraph::new();
        assert_eq!(graph.check(), Ok(()));
        assert_eq!(graph.level_count(), 0);
        assert_eq!(graph.edge_count(), 0);
        let _ = levels(&mut graph, 5);
        assert_eq!(graph.level_count(), 5);
        assert_eq!(graph.edge_count(), 0);
        assert_eq!(graph.check(), Ok(()));
    }

    #[test]
    fn a_chain_is_accepted() {
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 4);
        assert_eq!(graph.add_lt(at(&ids, 0), at(&ids, 1), Origin(1)), Ok(()));
        assert_eq!(graph.add_le(at(&ids, 1), at(&ids, 2), Origin(2)), Ok(()));
        assert_eq!(graph.add_lt(at(&ids, 2), at(&ids, 3), Origin(3)), Ok(()));
        assert_eq!(graph.edge_count(), 3);
        assert_eq!(graph.check(), Ok(()));
    }

    #[test]
    fn a_cycle_of_le_only_is_accepted() {
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 3);
        assert_eq!(graph.add_le(at(&ids, 0), at(&ids, 1), Origin(1)), Ok(()));
        assert_eq!(graph.add_le(at(&ids, 1), at(&ids, 2), Origin(2)), Ok(()));
        assert_eq!(graph.add_le(at(&ids, 2), at(&ids, 0), Origin(3)), Ok(()));
        // A level equal to itself is fine too.
        assert_eq!(graph.add_le(at(&ids, 0), at(&ids, 0), Origin(4)), Ok(()));
        assert_eq!(graph.check(), Ok(()));
    }

    #[test]
    fn a_level_below_itself_is_a_cycle_of_one_edge() {
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 1);
        assert_eq!(graph.add_lt(at(&ids, 0), at(&ids, 0), Origin(7)), Ok(()));
        let Err(cycle) = graph.check() else {
            panic!("a `<` from a level to itself has to fail")
        };
        assert_real_cycle(&graph, &cycle);
        assert_eq!(cycle.len(), 1);
        assert_eq!(cycle.strict_edge().origin, Origin(7));
        assert_eq!(cycle.strict_edge().from, at(&ids, 0));
        assert_eq!(cycle.strict_edge().to, at(&ids, 0));
    }

    #[test]
    fn a_cycle_through_one_lt_is_rejected_and_the_cycle_is_the_shortest() {
        // `0 < 1`, then a long way back and a short way back. The long way is
        // added first, so the search has to prefer the short one on length.
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 6);
        assert_eq!(graph.add_lt(at(&ids, 0), at(&ids, 1), Origin(10)), Ok(()));
        assert_eq!(graph.add_le(at(&ids, 1), at(&ids, 2), Origin(11)), Ok(()));
        assert_eq!(graph.add_le(at(&ids, 2), at(&ids, 3), Origin(12)), Ok(()));
        assert_eq!(graph.add_le(at(&ids, 3), at(&ids, 4), Origin(13)), Ok(()));
        assert_eq!(graph.add_le(at(&ids, 4), at(&ids, 0), Origin(14)), Ok(()));
        assert_eq!(graph.add_le(at(&ids, 1), at(&ids, 5), Origin(15)), Ok(()));
        assert_eq!(graph.add_le(at(&ids, 5), at(&ids, 0), Origin(16)), Ok(()));

        let Err(cycle) = graph.check() else {
            panic!("a cycle through a `<` has to fail")
        };
        assert_real_cycle(&graph, &cycle);
        let origins: Vec<u32> = cycle.edges().iter().map(|edge| edge.origin.0).collect();
        assert_eq!(origins, vec![10, 15, 16]);
        let strict = cycle.edges().iter().filter(|edge| edge.strict).count();
        assert_eq!(strict, 1);
    }

    #[test]
    fn two_bad_components_report_the_one_whose_lt_came_first() {
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 4);
        let (a0, a1) = (at(&ids, 0), at(&ids, 1));
        let (b0, b1) = (at(&ids, 2), at(&ids, 3));
        // The component of `a` is built first, but its `<` comes last.
        assert_eq!(graph.add_le(a0, a1, Origin(1)), Ok(()));
        assert_eq!(graph.add_le(a1, a0, Origin(2)), Ok(()));
        assert_eq!(graph.add_lt(b0, b1, Origin(3)), Ok(()));
        assert_eq!(graph.add_le(b1, b0, Origin(4)), Ok(()));
        assert_eq!(graph.add_lt(a0, a1, Origin(5)), Ok(()));

        let Err(cycle) = graph.check() else {
            panic!("two bad components have to fail")
        };
        assert_real_cycle(&graph, &cycle);
        assert_eq!(cycle.strict_edge().origin, Origin(3));
        let origins: Vec<u32> = cycle.edges().iter().map(|edge| edge.origin.0).collect();
        assert_eq!(origins, vec![3, 4]);
    }

    #[test]
    fn an_equality_and_then_a_lt_between_the_two_is_rejected() {
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 2);
        let (a, b) = (at(&ids, 0), at(&ids, 1));
        assert_eq!(graph.add_eq(a, b, Origin(1)), Ok(()));
        assert_eq!(graph.edge_count(), 2, "an equality is two edges");
        assert_eq!(graph.check(), Ok(()));
        assert_eq!(graph.add_lt(a, b, Origin(2)), Ok(()));

        let Err(cycle) = graph.check() else {
            panic!("`a = b` and `a < b` have to fail")
        };
        assert_real_cycle(&graph, &cycle);
        assert_eq!(cycle.len(), 2);
        assert_eq!(cycle.strict_edge().origin, Origin(2));
        let back = cycle.edges().get(1).copied();
        assert_eq!(
            back.map(|edge| (edge.from, edge.to, edge.strict)),
            Some((b, a, false))
        );
    }

    #[test]
    fn the_same_edges_in_another_order_give_the_same_cycle() {
        // One `<` and one way back, added first in one order then the other.
        let build = |order: [usize; 2]| {
            let mut graph = LevelGraph::new();
            let ids = levels(&mut graph, 3);
            let add = |which: usize, graph: &mut LevelGraph| match which {
                0 => graph.add_le(at(&ids, 1), at(&ids, 2), Origin(21)),
                _ => graph.add_le(at(&ids, 2), at(&ids, 0), Origin(22)),
            };
            let first = graph.add_lt(at(&ids, 0), at(&ids, 1), Origin(20));
            assert_eq!(first, Ok(()));
            for which in order {
                assert_eq!(add(which, &mut graph), Ok(()));
            }
            let Err(cycle) = graph.check() else {
                panic!("a cycle through a `<` has to fail")
            };
            assert_real_cycle(&graph, &cycle);
            cycle
        };
        let one = build([0, 1]);
        let other = build([1, 0]);
        assert_eq!(one.strict_edge(), other.strict_edge());
        assert_eq!(one, other);
        let origins: Vec<u32> = one.edges().iter().map(|edge| edge.origin.0).collect();
        assert_eq!(origins, vec![20, 21, 22]);
    }

    #[test]
    fn a_reordered_graph_starts_at_the_same_lt_edge() {
        // The two ways back are added in both orders; the `<` edge is added
        // first in both, so both answers start at it and have one length.
        let build = |long_first: bool| {
            let mut graph = LevelGraph::new();
            let ids = levels(&mut graph, 5);
            assert_eq!(graph.add_lt(at(&ids, 0), at(&ids, 1), Origin(30)), Ok(()));
            let long = |graph: &mut LevelGraph| {
                assert_eq!(graph.add_le(at(&ids, 1), at(&ids, 2), Origin(31)), Ok(()));
                assert_eq!(graph.add_le(at(&ids, 2), at(&ids, 3), Origin(32)), Ok(()));
                assert_eq!(graph.add_le(at(&ids, 3), at(&ids, 0), Origin(33)), Ok(()));
            };
            let short = |graph: &mut LevelGraph| {
                assert_eq!(graph.add_le(at(&ids, 1), at(&ids, 4), Origin(34)), Ok(()));
                assert_eq!(graph.add_le(at(&ids, 4), at(&ids, 0), Origin(35)), Ok(()));
            };
            if long_first {
                long(&mut graph);
                short(&mut graph);
            } else {
                short(&mut graph);
                long(&mut graph);
            }
            let Err(cycle) = graph.check() else {
                panic!("a cycle through a `<` has to fail")
            };
            assert_real_cycle(&graph, &cycle);
            cycle
        };
        let one = build(true);
        let other = build(false);
        assert_eq!(one.strict_edge(), other.strict_edge());
        assert_eq!(one.strict_edge().origin, Origin(30));
        assert_eq!(one.len(), other.len());
        assert_eq!(one.len(), 3);
    }

    #[test]
    fn a_long_chain_does_not_overflow_the_stack() {
        // Two hundred thousand levels, one after the other, closed by a `<`.
        // Both passes hold their stack in a vector, so this runs on the small
        // stack of a test thread.
        let many = 200_000usize;
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, many);
        for place in 0..many - 1 {
            let step = graph.add_le(at(&ids, place), at(&ids, place + 1), Origin(1));
            assert_eq!(step, Ok(()));
        }
        assert_eq!(graph.level_count() as usize, many);
        assert_eq!(graph.edge_count() as usize, many - 1);
        assert_eq!(graph.check(), Ok(()));

        let last = at(&ids, many - 1);
        assert_eq!(graph.add_lt(last, at(&ids, 0), Origin(2)), Ok(()));
        let Err(cycle) = graph.check() else {
            panic!("the chain is closed by a `<`, so it has to fail")
        };
        assert_real_cycle(&graph, &cycle);
        assert_eq!(cycle.len(), many);
        assert_eq!(cycle.strict_edge().origin, Origin(2));
    }

    #[test]
    fn a_level_the_graph_did_not_make_is_reported() {
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 2);
        let known = at(&ids, 0);
        let mut side = LevelGraph::new();
        let _ = side.fresh();
        let other = side.fresh();
        let unknown = LevelId::new(9);
        assert_eq!(
            graph.add_le(known, unknown, Origin(1)),
            Err(CoreError::BadId)
        );
        assert_eq!(
            graph.add_lt(unknown, known, Origin(1)),
            Err(CoreError::BadId)
        );
        assert_eq!(
            graph.add_eq(unknown, known, Origin(1)),
            Err(CoreError::BadId)
        );
        assert_eq!(
            graph.add_eq(known, unknown, Origin(1)),
            Err(CoreError::BadId)
        );
        assert_eq!(graph.edge_count(), 0, "a bad id adds nothing");
        // A level of another graph is only a number here, so it is known when
        // that number is in range. Nothing panics either way.
        assert_eq!(graph.add_lt(known, other, Origin(1)), Ok(()));
        assert_eq!(graph.edge_count(), 1);
        assert_eq!(graph.check(), Ok(()));
    }

    #[test]
    fn a_lt_that_lies_outside_every_cycle_is_accepted() {
        // A cycle of `<=` and a `<` that only leaves it.
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 3);
        assert_eq!(graph.add_le(at(&ids, 0), at(&ids, 1), Origin(1)), Ok(()));
        assert_eq!(graph.add_le(at(&ids, 1), at(&ids, 0), Origin(2)), Ok(()));
        assert_eq!(graph.add_lt(at(&ids, 1), at(&ids, 2), Origin(3)), Ok(()));
        assert_eq!(graph.check(), Ok(()));
    }

    #[test]
    fn a_lt_into_a_level_at_the_bottom_is_a_cycle_through_it() {
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 3);
        let (low, pinned, field) = (at(&ids, 0), at(&ids, 1), at(&ids, 2));
        let bottom = graph.bottom();
        assert_eq!(graph.bottom(), bottom, "the lowest level is one level");
        assert_eq!(graph.add_le(pinned, bottom, Origin(1)), Ok(()));
        assert_eq!(graph.add_le(low, pinned, Origin(2)), Ok(()));
        // A level at most the lowest one, with nothing strictly below it.
        assert_eq!(graph.check(), Ok(()));
        assert_eq!(graph.add_lt(field, low, Origin(3)), Ok(()));
        let Err(cycle) = graph.check() else {
            panic!("a `<` into a level at the bottom has to fail")
        };
        assert_eq!(cycle.strict_edge().origin, Origin(3));
        let ends: Vec<(LevelId, LevelId)> = cycle
            .edges()
            .iter()
            .map(|edge| (edge.from, edge.to))
            .collect();
        assert_eq!(
            ends,
            vec![
                (field, low),
                (low, pinned),
                (pinned, bottom),
                (bottom, field)
            ]
        );
    }

    #[test]
    fn a_statement_that_brings_a_level_under_a_lt_down_closes_a_cycle() {
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 3);
        let (field, low, pinned) = (at(&ids, 0), at(&ids, 1), at(&ids, 2));
        let bottom = graph.bottom();
        assert_eq!(graph.add_lt(field, low, Origin(1)), Ok(()));
        let first = graph.edge_count() as usize;
        assert!(!graph.closes_through_bottom(first));
        assert_eq!(graph.add_le(pinned, bottom, Origin(2)), Ok(()));
        assert!(
            !graph.closes_through_bottom(first),
            "nothing under a `<` is down"
        );
        let second = graph.edge_count() as usize;
        assert_eq!(graph.add_le(low, pinned, Origin(3)), Ok(()));
        assert!(graph.closes_through_bottom(second));
        let mark = graph.mark();
        graph.rewind(mark);
        assert!(graph.check().is_err());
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

    #[test]
    fn a_rewind_takes_back_what_came_after_the_mark_and_nothing_before() {
        let mut graph = LevelGraph::new();
        let ids = levels(&mut graph, 2);
        assert_eq!(graph.add_le(at(&ids, 0), at(&ids, 1), Origin(1)), Ok(()));
        let mark = graph.mark();
        // A level and a cycle through a `<`, both after the mark.
        let later = graph.fresh();
        assert_eq!(graph.add_lt(at(&ids, 1), at(&ids, 0), Origin(2)), Ok(()));
        assert_eq!(graph.add_le(at(&ids, 0), later, Origin(3)), Ok(()));
        assert!(graph.check().is_err());
        graph.rewind(mark);
        assert_eq!(graph.mark(), mark);
        assert_eq!(graph.level_count(), 2);
        assert_eq!(graph.edge_count(), 1);
        assert_eq!(graph.check(), Ok(()));
        // The lists of the edges that leave each level were taken back too,
        // so the graph reads an edge added now at its own place.
        assert_eq!(graph.add_lt(at(&ids, 1), at(&ids, 0), Origin(4)), Ok(()));
        let Err(cycle) = graph.check() else {
            panic!("the cycle added after the rewind has to fail")
        };
        assert_real_cycle(&graph, &cycle);
        assert_eq!(cycle.strict_edge().origin, Origin(4));
        assert_eq!(cycle.len(), 2);
        // A rewind to where the graph already stands changes nothing.
        let now = graph.mark();
        graph.rewind(now);
        assert_eq!(graph.edge_count(), 2);
    }
}
