//! The level graph and its check (`lang.md` 1.4): a program is accepted when
//! no cycle of its constraints goes through a strict step.

use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, Origin};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_kernel::level::{Graph, Level, check_levels};
use lus_kernel::{Kernel, Refusal, Why};

/// The empty program a graph is checked in.
struct Program {
    store: TermStore,
    signature: Signature,
    info: CheckInfo,
}

impl Program {
    fn new() -> Self {
        Program {
            store: TermStore::new(),
            signature: Signature::new(),
            info: CheckInfo::default(),
        }
    }

    /// The level check of `graph`.
    fn check(&self, graph: Graph) -> Result<(), Refusal> {
        let mut kernel = Kernel::new(&self.store, &self.signature, &self.info);
        kernel.levels = graph;
        check_levels(&kernel)
    }
}

fn at(global: u32, origin: u32) -> (GlobalId, Origin) {
    (GlobalId::new(global), Origin(origin))
}

#[test]
fn a_strict_step_and_its_way_back_are_a_cycle() {
    let mut graph = Graph::new();
    let (a, b) = (graph.fresh(), graph.fresh());
    let (global, origin) = at(2, 11);
    graph.less(a, b, global, origin);
    let (other, back) = at(3, 12);
    graph.at_most(b, a, other, back);
    let cycle = graph.cycle();
    assert_eq!(
        cycle.as_ref().map(|cycle| cycle.nodes.clone()),
        Some(vec![a, b])
    );
    let refused = Program::new().check(graph).err();
    assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Universe));
    // The refusal stands where the step that closes the cycle was asked for.
    assert_eq!(refused.map(|refusal| refusal.global), Some(other));
    assert_eq!(refused.map(|refusal| refusal.origin), Some(back));
}

#[test]
fn two_steps_that_are_not_strict_are_no_cycle() {
    let mut graph = Graph::new();
    let (a, b) = (graph.fresh(), graph.fresh());
    let (global, origin) = at(0, 1);
    graph.at_most(a, b, global, origin);
    graph.at_most(b, a, global, origin);
    assert!(graph.cycle().is_none());
    assert_eq!(Program::new().check(graph), Ok(()));
}

#[test]
fn a_max_is_above_both_its_inputs() {
    let mut graph = Graph::new();
    let (a, b, above) = (graph.fresh(), graph.fresh(), graph.fresh());
    let (global, origin) = at(0, 4);
    let max = graph.max(&[a, b], global, origin);
    // Both inputs are at most the max, and nothing holds it down.
    let found: Vec<(Level, Level, bool)> = graph
        .constraints()
        .iter()
        .map(|c| (c.lower, c.upper, c.strict))
        .collect();
    assert_eq!(found, vec![(a, max, false), (b, max, false)]);
    graph.less(max, above, global, origin);
    assert_eq!(Program::new().check(graph.clone()), Ok(()));
    // The max below one of its inputs is a cycle through the strict step.
    graph.less(max, b, global, Origin(9));
    let refused = Program::new().check(graph).err();
    assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Universe));
    assert_eq!(refused.map(|refusal| refusal.origin), Some(Origin(9)));
}

#[test]
fn type_in_type_is_a_cycle() {
    // `Sort(l)` as a value of `Sort(l)`.
    let mut graph = Graph::new();
    let level = graph.fresh();
    let (global, origin) = at(1, 3);
    graph.less(level, level, global, origin);
    let refused = Program::new().check(graph).err();
    assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Universe));
}

#[test]
fn a_long_cycle_names_its_nodes_in_order() {
    let mut graph = Graph::new();
    let nodes: Vec<Level> = (0..5).map(|_| graph.fresh()).collect();
    let (global, origin) = at(0, 1);
    // 0 <= 1 <= 2 < 3 <= 4 <= 0, and a node outside.
    graph.at_most(nodes[0], nodes[1], global, origin);
    graph.at_most(nodes[1], nodes[2], global, origin);
    graph.less(nodes[2], nodes[3], global, Origin(8));
    graph.at_most(nodes[3], nodes[4], global, origin);
    graph.at_most(nodes[4], nodes[0], global, origin);
    let outside = graph.fresh();
    graph.less(nodes[4], outside, global, origin);
    let cycle = graph.cycle();
    assert_eq!(
        cycle.map(|cycle| (cycle.strict.origin, cycle.nodes)),
        Some((
            Origin(8),
            vec![nodes[2], nodes[3], nodes[4], nodes[0], nodes[1]]
        ))
    );
}

#[test]
fn strict_steps_in_a_line_are_no_cycle() {
    let mut graph = Graph::new();
    let (a, b, c) = (graph.fresh(), graph.fresh(), graph.fresh());
    let (global, origin) = at(0, 1);
    graph.less(a, b, global, origin);
    graph.less(b, c, global, origin);
    graph.at_most(a, c, global, origin);
    assert_eq!(Program::new().check(graph), Ok(()));
}

#[test]
fn the_refusal_names_the_step_that_closes_the_cycle() {
    // `A` asks for `l < k`, `B` for `k < l`: the cycle shows only once `B`
    // is read, and `B` is refused, not `A`. A step after it changes nothing.
    let mut graph = Graph::new();
    let (k, l, m) = (graph.fresh(), graph.fresh(), graph.fresh());
    graph.less(l, k, GlobalId::new(1), Origin(2));
    graph.less(k, l, GlobalId::new(2), Origin(3));
    graph.less(k, m, GlobalId::new(3), Origin(4));
    let refused = Program::new().check(graph.clone()).err();
    assert_eq!(
        refused.map(|refusal| refusal.global),
        Some(GlobalId::new(2))
    );
    assert_eq!(refused.map(|refusal| refusal.origin), Some(Origin(3)));
    let cycle = graph.cycle();
    assert_eq!(
        cycle.map(|cycle| (cycle.strict.origin, cycle.nodes)),
        Some((Origin(2), vec![l, k]))
    );
}

#[test]
fn an_empty_graph_passes() {
    assert_eq!(Program::new().check(Graph::new()), Ok(()));
}
