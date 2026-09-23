//! Universe levels (`lang.md` 1.4). The kernel does not read the checker's
//! level graph: it builds its own, one node for each level of the core and
//! one for each level it needs, and the constraints typing finds between
//! them. The graph must have no cycle through a strict step.

use std::collections::BTreeMap;

use lus_core::ids::{GlobalId, LevelId, Origin};

use crate::{Kernel, Refusal, Why};

/// A node of the kernel's own level graph.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Level(pub u32);

/// One constraint between two levels, with the place that asked for it.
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

/// The level graph of one run of the kernel. There is no level polymorphism,
/// so a level of the core is one node at every use.
#[derive(Clone, Debug, Default)]
pub struct Graph {
    /// How many nodes there are. A node is its number.
    nodes: u32,
    /// The node of each level of the core, made at its first use.
    of_core: BTreeMap<LevelId, Level>,
    /// Every constraint, in the order typing found them.
    constraints: Vec<Constraint>,
}

impl Graph {
    /// A graph with no node.
    pub fn new() -> Self {
        Graph::default()
    }

    /// A node of its own, such as the level of a `Pi` or of `Sort(l)` as a
    /// type.
    pub fn fresh(&mut self) -> Level {
        let level = Level(self.nodes);
        self.nodes = self.nodes.saturating_add(1);
        level
    }

    /// The node of a level of the core. The same level is the same node.
    pub fn of_core(&mut self, id: LevelId) -> Level {
        if let Some(level) = self.of_core.get(&id) {
            return *level;
        }
        let level = self.fresh();
        self.of_core.insert(id, level);
        level
    }

    /// Records `lower < upper`, asked for by `origin` in the check of `global`.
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
    pub fn max(&mut self, inputs: &[Level], global: GlobalId, origin: Origin) -> Level {
        let level = self.fresh();
        for input in inputs {
            self.at_most(*input, level, global, origin);
        }
        level
    }

    /// How many nodes the graph has.
    pub fn node_count(&self) -> u32 {
        self.nodes
    }

    /// Every constraint, in the order they were recorded.
    pub fn constraints(&self) -> &[Constraint] {
        &self.constraints
    }

    /// The cycle through a strict step that the constraints close first, or
    /// `None` when the levels can be given numbers. It is found in the
    /// shortest run of constraints, from the first recorded, that holds one,
    /// so the last constraint of that run is the step that closes it.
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

    /// A cycle through a strict step among the first `len` constraints.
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
        })?;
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

/// A cycle of the level graph that goes through a strict step.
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
pub fn check_levels(kernel: &Kernel) -> Result<(), Refusal> {
    match kernel.levels.cycle() {
        None => Ok(()),
        Some(cycle) => Err(Refusal {
            origin: cycle.closing.origin,
            global: cycle.closing.global,
            why: Why::Universe,
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_level_of_the_core_is_one_node() {
        let mut graph = Graph::new();
        let one = graph.of_core(LevelId::new(4));
        let other = graph.of_core(LevelId::new(9));
        assert_eq!(graph.of_core(LevelId::new(4)), one);
        assert_ne!(one, other);
        assert_ne!(graph.fresh(), one);
        assert_eq!(graph.node_count(), 3);
    }

    #[test]
    fn constraints_keep_their_order_and_their_place() {
        let mut graph = Graph::new();
        let (a, b) = (graph.fresh(), graph.fresh());
        graph.less(a, b, GlobalId::new(1), Origin(5));
        graph.at_most(b, a, GlobalId::new(2), Origin(6));
        let found = graph.constraints();
        assert_eq!(found.len(), 2);
        assert!(found[0].strict);
        assert_eq!((found[0].lower, found[0].upper), (a, b));
        assert!(!found[1].strict);
        assert_eq!(found[1].global, GlobalId::new(2));
        assert_eq!(found[1].origin, Origin(6));
    }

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
    fn a_node_no_one_made_is_still_counted() {
        let mut graph = Graph::new();
        graph.less(Level(5), Level(5), GlobalId::new(0), Origin(1));
        let cycle = graph.cycle();
        assert_eq!(cycle.map(|cycle| cycle.nodes), Some(vec![Level(5)]));
    }
}
