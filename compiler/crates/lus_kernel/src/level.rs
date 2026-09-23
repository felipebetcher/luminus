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

    /// How many nodes the graph has.
    pub fn node_count(&self) -> u32 {
        self.nodes
    }

    /// Every constraint, in the order they were recorded.
    pub fn constraints(&self) -> &[Constraint] {
        &self.constraints
    }
}

/// The level check: one pass over the constraints of the whole program, which
/// refuses with `Why::Universe` at a constraint of a cycle through a `<`.
/// It is not built yet and refuses with `Why::NotBuilt`.
pub fn check_levels(kernel: &Kernel) -> Result<(), Refusal> {
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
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
    fn the_level_check_is_not_built_yet() {
        let program = crate::testing::Program::new();
        let kernel = program.kernel();
        let refused = check_levels(&kernel);
        assert_eq!(
            refused.err().map(|refusal| refusal.why),
            Some(Why::NotBuilt)
        );
    }
}
