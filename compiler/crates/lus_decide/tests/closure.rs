//! What the congruence closure decides, and whether its explanations read as
//! proofs (`lang.md` 3.2).
//!
//! Every explanation here is checked the way a proof term is built from it: the
//! steps are read left to right, each one adds the equality it states, and a
//! congruence step is only allowed when the two parts of its applications are
//! equal by the steps read before it. The last thing checked is that the two
//! nodes asked about are equal by the whole list.

use std::collections::BTreeMap;

use lus_decide::closure::{Closure, Node, Reason, Shape, Step};

// ---- what the tests say ------------------------------------------------------

fn atom(closure: &mut Closure, name: u32) -> Node {
    closure.node(Shape::Const(name))
}

/// An application at a position that nothing depends on: congruence applies.
fn apply(closure: &mut Closure, fun: Node, arg: Node) -> Node {
    closure.node(Shape::Apply {
        fun,
        arg,
        congruent: true,
    })
}

/// An application at a position that something depends on, such as `items` of
/// `nth(items, index, in_bounds)`: two calls agree there only when they carry
/// the same argument node, not when the two arguments are merely equal
/// (`lang.md` 3.2).
fn apply_dependent(closure: &mut Closure, fun: Node, arg: Node) -> Node {
    closure.node(Shape::Apply {
        fun,
        arg,
        congruent: false,
    })
}

// ---- the reader of an explanation --------------------------------------------

/// The equalities a reader has collected so far: reflexivity, symmetry and
/// transitivity, and nothing else.
struct Read {
    parent: Vec<u32>,
}

impl Read {
    fn new(count: u32) -> Read {
        Read {
            parent: (0..count).collect(),
        }
    }

    fn find(&mut self, node: u32) -> u32 {
        let mut at = node;
        while let Some(&up) = self.parent.get(at as usize) {
            if up == at {
                return at;
            }
            at = up;
        }
        at
    }

    fn same(&mut self, a: Node, b: Node) -> bool {
        self.find(a.0) == self.find(b.0)
    }

    fn join(&mut self, a: Node, b: Node) {
        let (one, two) = (self.find(a.0), self.find(b.0));
        if let Some(slot) = self.parent.get_mut(one as usize) {
            *slot = two;
        }
    }
}

/// The merges a test asked for. Two nodes are kept once and the way they were
/// written, so a step that names a reason no merge ever recorded fails: only
/// the first merge of two nodes records an edge.
#[derive(Default)]
struct Asked {
    written: BTreeMap<(u32, u32), (Node, Node, Reason)>,
}

impl Asked {
    fn new() -> Asked {
        Asked::default()
    }

    fn pair(a: Node, b: Node) -> (u32, u32) {
        if a.0 < b.0 { (a.0, b.0) } else { (b.0, a.0) }
    }

    /// Says that the test asked for this merge, after it asked the closure.
    fn add(&mut self, a: Node, b: Node, why: Reason) {
        self.written.entry(Asked::pair(a, b)).or_insert((a, b, why));
    }

    /// Whether a step walks a merge that was asked for, the right way round.
    fn holds(&self, from: Node, to: Node, why: Reason, flipped: bool) -> bool {
        let walked = if flipped {
            (to, from, why)
        } else {
            (from, to, why)
        };
        self.written.get(&Asked::pair(from, to)) == Some(&walked)
    }
}

/// Reads an explanation as a proof of `a = b` and panics at the first step that
/// does not follow.
fn reads_as_a_proof(closure: &Closure, a: Node, b: Node, steps: &[Step], asked: &Asked) {
    let mut read = Read::new(closure.count());
    for step in steps {
        match *step {
            Step::Because {
                from,
                to,
                why,
                flipped,
            } => {
                assert!(
                    asked.holds(from, to, why, flipped),
                    "a step names a merge that was never asked for: {step:?}"
                );
                read.join(from, to);
            }
            Step::Congruence { from, to } => {
                let left = closure.shape(from).expect("a node of the table");
                let right = closure.shape(to).expect("a node of the table");
                let (
                    Shape::Apply {
                        fun,
                        arg,
                        congruent: left_congruent,
                    },
                    Shape::Apply {
                        fun: other_fun,
                        arg: other_arg,
                        congruent: right_congruent,
                    },
                ) = (left, right)
                else {
                    panic!("a congruence step between terms that are not applications: {step:?}");
                };
                assert_eq!(
                    left_congruent, right_congruent,
                    "a congruence step between two steps of different kinds: {step:?}"
                );
                assert!(
                    read.same(fun, other_fun),
                    "a congruence step whose functions are not equal yet: {step:?}"
                );
                if left_congruent {
                    assert!(
                        read.same(arg, other_arg),
                        "a congruence step whose arguments are not equal yet: {step:?}"
                    );
                } else {
                    // At a position something depends on, only the same
                    // argument makes two calls congruent (`lang.md` 3.2).
                    assert_eq!(
                        arg, other_arg,
                        "congruence at a position something depends on,                          between two arguments that are not the same node: {step:?}"
                    );
                }
                read.join(from, to);
            }
        }
    }
    assert!(
        read.same(a, b),
        "the steps do not reach the two nodes they explain"
    );
}

// ---- hypotheses in a chain ---------------------------------------------------

#[test]
fn two_hypotheses_in_a_chain_give_two_steps_in_order() {
    let mut closure = Closure::new();
    let a = atom(&mut closure, 0);
    let b = atom(&mut closure, 1);
    let c = atom(&mut closure, 2);
    closure.merge(a, b, Reason::Hypothesis(0));
    // Written the other way round, so the step that walks it is flipped.
    closure.merge(c, b, Reason::Hypothesis(1));

    assert!(closure.same(a, c));
    let steps = closure.explain(a, c).expect("a and c are equal");
    assert_eq!(
        steps,
        vec![
            Step::Because {
                from: a,
                to: b,
                why: Reason::Hypothesis(0),
                flipped: false,
            },
            Step::Because {
                from: b,
                to: c,
                why: Reason::Hypothesis(1),
                flipped: true,
            },
        ]
    );
    let mut asked = Asked::new();
    asked.add(a, b, Reason::Hypothesis(0));
    asked.add(c, b, Reason::Hypothesis(1));
    reads_as_a_proof(&closure, a, c, &steps, &asked);
}

#[test]
fn the_same_two_nodes_read_the_other_way_round() {
    let mut closure = Closure::new();
    let a = atom(&mut closure, 0);
    let b = atom(&mut closure, 1);
    closure.merge(a, b, Reason::Arithmetic(7));
    let steps = closure.explain(b, a).expect("b and a are equal");
    assert_eq!(
        steps,
        vec![Step::Because {
            from: b,
            to: a,
            why: Reason::Arithmetic(7),
            flipped: true,
        }]
    );
}

// ---- congruence ---------------------------------------------------------------

#[test]
fn one_equal_argument_makes_two_applications_congruent() {
    let mut closure = Closure::new();
    let f = atom(&mut closure, 0);
    let a = atom(&mut closure, 1);
    let b = atom(&mut closure, 2);
    let fa = apply(&mut closure, f, a);
    let fb = apply(&mut closure, f, b);
    assert!(!closure.same(fa, fb));

    closure.merge(a, b, Reason::Hypothesis(0));
    assert!(closure.same(fa, fb));
    let steps = closure.explain(fa, fb).expect("f(a) and f(b) are equal");
    assert_eq!(
        steps,
        vec![
            Step::Because {
                from: a,
                to: b,
                why: Reason::Hypothesis(0),
                flipped: false,
            },
            Step::Congruence { from: fa, to: fb },
        ]
    );
    let mut asked = Asked::new();
    asked.add(a, b, Reason::Hypothesis(0));
    reads_as_a_proof(&closure, fa, fb, &steps, &asked);
}

#[test]
fn an_application_made_after_the_merge_is_congruent_too() {
    let mut closure = Closure::new();
    let f = atom(&mut closure, 0);
    let a = atom(&mut closure, 1);
    let b = atom(&mut closure, 2);
    let fa = apply(&mut closure, f, a);
    closure.merge(a, b, Reason::Hypothesis(0));
    let fb = apply(&mut closure, f, b);
    assert!(closure.same(fa, fb));
    let steps = closure.explain(fa, fb).expect("f(a) and f(b) are equal");
    let mut asked = Asked::new();
    asked.add(a, b, Reason::Hypothesis(0));
    reads_as_a_proof(&closure, fa, fb, &steps, &asked);
}

#[test]
fn two_arguments_are_two_congruence_steps() {
    let mut closure = Closure::new();
    let f = atom(&mut closure, 0);
    let a = atom(&mut closure, 1);
    let b = atom(&mut closure, 2);
    let c = atom(&mut closure, 3);
    let d = atom(&mut closure, 4);
    // `f(a, b)` is `Apply(Apply(f, a), b)`.
    let fa = apply(&mut closure, f, a);
    let fab = apply(&mut closure, fa, b);
    let fc = apply(&mut closure, f, c);
    let fcd = apply(&mut closure, fc, d);

    closure.merge(a, c, Reason::Hypothesis(0));
    closure.merge(b, d, Reason::Hypothesis(1));
    assert!(closure.same(fab, fcd));
    let steps = closure
        .explain(fab, fcd)
        .expect("f(a, b) and f(c, d) are equal");
    assert_eq!(
        steps,
        vec![
            Step::Because {
                from: a,
                to: c,
                why: Reason::Hypothesis(0),
                flipped: false,
            },
            Step::Congruence { from: fa, to: fc },
            Step::Because {
                from: b,
                to: d,
                why: Reason::Hypothesis(1),
                flipped: false,
            },
            Step::Congruence { from: fab, to: fcd },
        ]
    );
    let mut asked = Asked::new();
    asked.add(a, c, Reason::Hypothesis(0));
    asked.add(b, d, Reason::Hypothesis(1));
    reads_as_a_proof(&closure, fab, fcd, &steps, &asked);
}

#[test]
fn a_position_something_depends_on_is_not_congruent() {
    let mut closure = Closure::new();
    let f = atom(&mut closure, 0);
    let a = atom(&mut closure, 1);
    let b = atom(&mut closure, 2);
    let c = atom(&mut closure, 3);
    let d = atom(&mut closure, 4);
    let fa = apply(&mut closure, f, a);
    let fab = apply_dependent(&mut closure, fa, b);
    let fc = apply(&mut closure, f, c);
    let fcd = apply_dependent(&mut closure, fc, d);

    closure.merge(a, c, Reason::Hypothesis(0));
    closure.merge(b, d, Reason::Hypothesis(1));
    // The first argument still is: only the second step refuses congruence.
    assert!(closure.same(fa, fc));
    assert!(!closure.same(fab, fcd));
    assert_eq!(closure.explain(fab, fcd), None);
}

#[test]
fn a_dependent_position_with_the_same_argument_leaves_the_others_free() {
    let mut closure = Closure::new();
    // `hold(acc, n, below)`: something depends on `n`, nothing on `acc` and
    // `below`. Two calls that carry the same `n` and the same `below` are
    // congruent when their `acc` are equal (`lang.md` 3.2).
    let hold = atom(&mut closure, 0);
    let a = atom(&mut closure, 1);
    let b = atom(&mut closure, 2);
    let c = atom(&mut closure, 3);
    let below = atom(&mut closure, 4);
    let left = apply(&mut closure, hold, b);
    let left = apply_dependent(&mut closure, left, a);
    let left = apply(&mut closure, left, below);
    let right = apply(&mut closure, hold, c);
    let right = apply_dependent(&mut closure, right, a);
    let right = apply(&mut closure, right, below);

    closure.merge(b, c, Reason::Hypothesis(0));
    assert!(closure.same(left, right));
    let steps = closure
        .explain(left, right)
        .expect("the two calls are equal");
    let mut asked = Asked::new();
    asked.add(b, c, Reason::Hypothesis(0));
    reads_as_a_proof(&closure, left, right, &steps, &asked);
}

#[test]
fn a_dependent_position_with_two_equal_arguments_merges_nothing() {
    let mut closure = Closure::new();
    let hold = atom(&mut closure, 0);
    let a = atom(&mut closure, 1);
    let b = atom(&mut closure, 2);
    let c = atom(&mut closure, 3);
    let below = atom(&mut closure, 4);
    let other = atom(&mut closure, 5);
    let left = apply(&mut closure, hold, a);
    let left = apply_dependent(&mut closure, left, b);
    let left = apply(&mut closure, left, below);
    let right = apply(&mut closure, hold, a);
    let right = apply_dependent(&mut closure, right, c);
    let right = apply(&mut closure, right, other);

    closure.merge(b, c, Reason::Hypothesis(0));
    closure.merge(below, other, Reason::Hypothesis(1));
    assert!(!closure.same(left, right));
    assert_eq!(closure.explain(left, right), None);
}

#[test]
fn a_node_of_a_dependent_position_still_merges_and_still_is_an_argument() {
    let mut closure = Closure::new();
    let f = atom(&mut closure, 0);
    let g = atom(&mut closure, 1);
    let a = atom(&mut closure, 2);
    let b = atom(&mut closure, 3);
    let fa = apply_dependent(&mut closure, f, a);
    let fb = apply_dependent(&mut closure, f, b);
    let gfa = apply(&mut closure, g, fa);
    let gfb = apply(&mut closure, g, fb);

    closure.merge(a, b, Reason::Hypothesis(0));
    assert!(!closure.same(fa, fb));
    // The caller has a lemma for the dependent position: it merges the two by
    // hand, and congruence carries on above it.
    closure.merge(fa, fb, Reason::Hypothesis(1));
    assert!(closure.same(gfa, gfb));
    let steps = closure.explain(gfa, gfb).expect("g(f(a)) and g(f(b))");
    assert_eq!(
        steps,
        vec![
            Step::Because {
                from: fa,
                to: fb,
                why: Reason::Hypothesis(1),
                flipped: false,
            },
            Step::Congruence { from: gfa, to: gfb },
        ]
    );
}

#[test]
fn one_merge_carries_a_chain_of_congruences() {
    let mut closure = Closure::new();
    let f = atom(&mut closure, 0);
    let g = atom(&mut closure, 1);
    let a = atom(&mut closure, 2);
    let b = atom(&mut closure, 3);
    let fa = apply(&mut closure, f, a);
    let fb = apply(&mut closure, f, b);
    let gfa = apply(&mut closure, g, fa);
    let gfb = apply(&mut closure, g, fb);

    closure.merge(a, b, Reason::Hypothesis(0));
    assert!(closure.same(gfa, gfb));
    let steps = closure
        .explain(gfa, gfb)
        .expect("g(f(a)) and g(f(b)) are equal");
    assert_eq!(
        steps,
        vec![
            Step::Because {
                from: a,
                to: b,
                why: Reason::Hypothesis(0),
                flipped: false,
            },
            Step::Congruence { from: fa, to: fb },
            Step::Congruence { from: gfa, to: gfb },
        ]
    );
    let mut asked = Asked::new();
    asked.add(a, b, Reason::Hypothesis(0));
    reads_as_a_proof(&closure, gfa, gfb, &steps, &asked);
}

// ---- what the closure does not say -------------------------------------------

#[test]
fn merging_what_is_equal_already_changes_nothing() {
    let mut closure = Closure::new();
    let a = atom(&mut closure, 0);
    let b = atom(&mut closure, 1);
    closure.merge(a, b, Reason::Hypothesis(0));
    let first = closure.explain(a, b).expect("a and b are equal");
    closure.merge(a, b, Reason::Hypothesis(1));
    closure.merge(b, a, Reason::Hypothesis(2));
    let again = closure.explain(a, b).expect("a and b are still equal");
    assert_eq!(first, again);
    assert_eq!(
        again,
        vec![Step::Because {
            from: a,
            to: b,
            why: Reason::Hypothesis(0),
            flipped: false,
        }]
    );
}

#[test]
fn a_node_explains_itself_with_nothing() {
    let mut closure = Closure::new();
    let a = atom(&mut closure, 0);
    let f = atom(&mut closure, 1);
    let fa = apply(&mut closure, f, a);
    assert!(closure.same(a, a));
    assert_eq!(closure.explain(a, a), Some(Vec::new()));
    assert_eq!(closure.explain(fa, fa), Some(Vec::new()));
}

#[test]
fn two_nodes_that_were_never_merged_have_no_explanation() {
    let mut closure = Closure::new();
    let a = atom(&mut closure, 0);
    let b = atom(&mut closure, 1);
    let c = atom(&mut closure, 2);
    closure.merge(a, b, Reason::Hypothesis(0));
    assert!(!closure.same(a, c));
    assert_eq!(closure.explain(a, c), None);
    assert_eq!(closure.explain(c, a), None);
}

#[test]
fn a_node_that_is_not_of_the_table_is_equal_to_nothing() {
    let mut closure = Closure::new();
    let a = atom(&mut closure, 0);
    let outside = Node(7);
    assert!(!closure.is_node(outside));
    assert!(!closure.same(outside, outside));
    assert_eq!(closure.explain(outside, outside), None);
    assert_eq!(closure.explain(a, outside), None);
    // An application over a node that is not of the table is turned down, and
    // it is turned down again the same way.
    assert_eq!(apply(&mut closure, a, outside), Node::NONE);
    assert!(closure.refused());
    assert_eq!(closure.count(), 1);
    assert!(!closure.same(Node::NONE, Node::NONE));
}

#[test]
fn a_merge_over_a_node_that_is_not_of_the_table_does_nothing() {
    let mut closure = Closure::new();
    let f = atom(&mut closure, 0);
    let a = atom(&mut closure, 1);
    let b = atom(&mut closure, 2);
    let fa = apply(&mut closure, f, a);
    let fb = apply(&mut closure, f, b);
    closure.merge(Node::NONE, a, Reason::Hypothesis(0));
    closure.merge(a, Node::NONE, Reason::Hypothesis(1));
    closure.merge(Node::NONE, Node::NONE, Reason::Hypothesis(2));
    closure.merge(Node(99), b, Reason::Hypothesis(3));
    assert!(closure.refused());
    assert!(!closure.same(Node::NONE, a));
    assert_eq!(closure.explain(Node::NONE, a), None);
    // The table is as it was, and it still decides what it holds.
    assert_eq!(closure.count(), 5);
    assert!(!closure.same(a, b));
    closure.merge(a, b, Reason::Hypothesis(4));
    assert!(closure.same(fa, fb));
}

// ---- the table ----------------------------------------------------------------

#[test]
fn the_same_shape_gives_the_same_node_and_numbers_follow_the_order_of_making() {
    let mut closure = Closure::new();
    let f = atom(&mut closure, 10);
    let a = atom(&mut closure, 20);
    let fa = apply(&mut closure, f, a);
    assert_eq!((f, a, fa), (Node(0), Node(1), Node(2)));
    assert_eq!(atom(&mut closure, 10), f);
    assert_eq!(atom(&mut closure, 20), a);
    assert_eq!(apply(&mut closure, f, a), fa);
    assert_eq!(closure.count(), 3);
    // The flag belongs to the position, so a caller that flags one application
    // both ways is speaking of two positions and gets two nodes.
    assert_ne!(apply_dependent(&mut closure, f, a), fa);
    assert_eq!(closure.count(), 4);
    assert_eq!(closure.shape(f), Some(Shape::Const(10)));
    assert_eq!(
        closure.shape(fa),
        Some(Shape::Apply {
            fun: f,
            arg: a,
            congruent: true,
        })
    );
    assert_eq!(closure.shape(Node(9)), None);
}

#[test]
fn a_merge_keeps_the_nodes_it_was_given() {
    let mut closure = Closure::new();
    let f = atom(&mut closure, 0);
    let a = atom(&mut closure, 1);
    let b = atom(&mut closure, 2);
    let fa = apply(&mut closure, f, a);
    let fb = apply(&mut closure, f, b);
    closure.merge(a, b, Reason::Hypothesis(0));
    // Congruence merges classes; it makes no node.
    assert_eq!(closure.count(), 5);
    assert_eq!(apply(&mut closure, f, a), fa);
    assert_eq!(apply(&mut closure, f, b), fb);
    assert_eq!(closure.count(), 5);
    assert!(!closure.refused());
}

// ---- against a closure computed the slow way ---------------------------------

/// A few numbers from a fixed seed. The test has to be the same run after run,
/// so it carries its own generator.
struct Rolls {
    state: u64,
}

impl Rolls {
    fn next(&mut self, under: u32) -> u32 {
        self.state = self
            .state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        if under == 0 {
            return 0;
        }
        ((self.state >> 33) as u32) % under
    }
}

/// The same closure, computed by saturation: merge what was asked for, then
/// merge any two applications whose parts agree, until nothing changes.
struct Slow {
    parent: Vec<u32>,
    /// Every application, as its node number, its parts, and whether
    /// congruence is taken at its argument.
    apps: Vec<(u32, u32, u32, bool)>,
}

impl Slow {
    fn new(closure: &Closure) -> Slow {
        let count = closure.count();
        let mut apps = Vec::new();
        for node in 0..count {
            if let Some(Shape::Apply {
                fun,
                arg,
                congruent,
            }) = closure.shape(Node(node))
            {
                apps.push((node, fun.0, arg.0, congruent));
            }
        }
        Slow {
            parent: (0..count).collect(),
            apps,
        }
    }

    fn find(&mut self, node: u32) -> u32 {
        let mut at = node;
        while let Some(&up) = self.parent.get(at as usize) {
            if up == at {
                return at;
            }
            at = up;
        }
        at
    }

    fn join(&mut self, a: u32, b: u32) -> bool {
        let (one, two) = (self.find(a), self.find(b));
        if one == two {
            return false;
        }
        if let Some(slot) = self.parent.get_mut(one as usize) {
            *slot = two;
        }
        true
    }

    fn saturate(&mut self) {
        let mut again = true;
        while again {
            again = false;
            for first in 0..self.apps.len() {
                for second in (first + 1)..self.apps.len() {
                    let (
                        Some(&(one, fun, arg, congruent)),
                        Some(&(two, other_fun, other_arg, other_congruent)),
                    ) = (self.apps.get(first), self.apps.get(second))
                    else {
                        continue;
                    };
                    if congruent != other_congruent {
                        continue;
                    }
                    // At a position something depends on the arguments have to
                    // be the same node (`lang.md` 3.2).
                    let parts = if congruent {
                        self.find(arg) == self.find(other_arg)
                    } else {
                        arg == other_arg
                    };
                    if self.find(fun) == self.find(other_fun) && parts && self.join(one, two) {
                        again = true;
                    }
                }
            }
        }
    }
}

#[test]
fn many_random_merges_agree_with_a_closure_computed_the_slow_way() {
    let mut rolls = Rolls { state: 0x5eed_1ea5 };
    let mut closure = Closure::new();
    for name in 0..30 {
        atom(&mut closure, name);
    }
    // Sixty applications over what is already there, most of them at positions
    // that nothing depends on.
    for _ in 0..60 {
        let count = closure.count();
        let fun = Node(rolls.next(count));
        let arg = Node(rolls.next(count));
        if rolls.next(4) == 0 {
            apply_dependent(&mut closure, fun, arg);
        } else {
            apply(&mut closure, fun, arg);
        }
    }
    let count = closure.count();
    assert!(count > 60, "the table holds the atoms and the applications");

    let mut slow = Slow::new(&closure);
    let mut asked = Asked::new();
    let mut hypotheses = 0_u32;
    let mut congruences = 0_u32;
    for nth in 0..2_000 {
        let left = Node(rolls.next(count));
        let right = Node(rolls.next(count));
        let why = if rolls.next(2) == 0 {
            Reason::Hypothesis(nth)
        } else {
            Reason::Arithmetic(nth)
        };
        closure.merge(left, right, why);
        asked.add(left, right, why);
        slow.join(left.0, right.0);
        slow.saturate();

        for one in 0..count {
            for two in (one + 1)..count {
                assert_eq!(
                    closure.same(Node(one), Node(two)),
                    slow.find(one) == slow.find(two),
                    "merge {nth}: the two closures differ on {one} and {two}"
                );
            }
        }

        for _ in 0..4 {
            let a = Node(rolls.next(count));
            let b = Node(rolls.next(count));
            match closure.explain(a, b) {
                None => assert!(
                    !closure.same(a, b),
                    "merge {nth}: no explanation for two equal nodes"
                ),
                Some(steps) => {
                    for step in &steps {
                        match step {
                            Step::Because { .. } => hypotheses += 1,
                            Step::Congruence { .. } => congruences += 1,
                        }
                    }
                    reads_as_a_proof(&closure, a, b, &steps, &asked);
                }
            }
        }
    }

    // Every pair that is equal at the end is explained, once and for all.
    for one in 0..count {
        for two in 0..count {
            let (a, b) = (Node(one), Node(two));
            match closure.explain(a, b) {
                None => assert!(!closure.same(a, b)),
                Some(steps) => reads_as_a_proof(&closure, a, b, &steps, &asked),
            }
        }
    }
    // The explanations are not all empty, and congruence is in them: the test
    // would say very little otherwise.
    assert!(hypotheses > 1_000, "too few steps over hypotheses");
    assert!(congruences > 100, "too few congruence steps");
}

#[test]
fn short_runs_agree_with_the_slow_closure_while_the_classes_are_still_apart() {
    // Two thousand merges over ninety nodes make one class of everything after
    // a hundred merges. These runs are short on purpose, so that congruence is
    // asked about classes that are still apart.
    let mut rolls = Rolls { state: 0x1ea5_5eed };
    for run in 0..200 {
        let mut closure = Closure::new();
        for name in 0..12 {
            atom(&mut closure, name);
        }
        for _ in 0..24 {
            let count = closure.count();
            let fun = Node(rolls.next(count));
            let arg = Node(rolls.next(count));
            if rolls.next(4) == 0 {
                apply_dependent(&mut closure, fun, arg);
            } else {
                apply(&mut closure, fun, arg);
            }
        }
        let count = closure.count();
        let mut slow = Slow::new(&closure);
        let mut asked = Asked::new();
        for nth in 0..8 {
            let left = Node(rolls.next(count));
            let right = Node(rolls.next(count));
            let why = Reason::Hypothesis(nth);
            closure.merge(left, right, why);
            asked.add(left, right, why);
            slow.join(left.0, right.0);
            slow.saturate();
            for one in 0..count {
                for two in (one + 1)..count {
                    let (a, b) = (Node(one), Node(two));
                    assert_eq!(
                        closure.same(a, b),
                        slow.find(one) == slow.find(two),
                        "run {run}, merge {nth}: the two closures differ on {one} and {two}"
                    );
                    match closure.explain(a, b) {
                        None => assert!(!closure.same(a, b)),
                        Some(steps) => reads_as_a_proof(&closure, a, b, &steps, &asked),
                    }
                }
            }
        }
    }
}

#[test]
fn making_applications_between_merges_agrees_with_the_slow_closure() {
    // An application made over parts that are equal already has to find the one
    // it is congruent to as it is made, so creation and merges are mixed here.
    let mut rolls = Rolls { state: 0xc0ff_ee5e };
    for run in 0..120 {
        let mut closure = Closure::new();
        for name in 0..5 {
            atom(&mut closure, name);
        }
        let mut asked = Asked::new();
        let mut merges: Vec<(u32, u32)> = Vec::new();
        for nth in 0..16 {
            let count = closure.count();
            if rolls.next(3) == 0 {
                let left = Node(rolls.next(count));
                let right = Node(rolls.next(count));
                let why = Reason::Hypothesis(nth);
                closure.merge(left, right, why);
                asked.add(left, right, why);
                merges.push((left.0, right.0));
            } else {
                let fun = Node(rolls.next(count));
                let arg = Node(rolls.next(count));
                if rolls.next(4) == 0 {
                    apply_dependent(&mut closure, fun, arg);
                } else {
                    apply(&mut closure, fun, arg);
                }
            }
            // The slow closure again from nothing, over the table as it stands.
            let mut slow = Slow::new(&closure);
            for &(left, right) in &merges {
                slow.join(left, right);
            }
            slow.saturate();
            let count = closure.count();
            for one in 0..count {
                for two in (one + 1)..count {
                    let (a, b) = (Node(one), Node(two));
                    assert_eq!(
                        closure.same(a, b),
                        slow.find(one) == slow.find(two),
                        "run {run}, call {nth}: the two closures differ on {one} and {two}"
                    );
                    match closure.explain(a, b) {
                        None => assert!(!closure.same(a, b)),
                        Some(steps) => reads_as_a_proof(&closure, a, b, &steps, &asked),
                    }
                }
            }
        }
    }
}

/// One mixed sequence of calls from a seed. `peek` asks `same` and `explain`
/// between the calls, which must change nothing that comes after.
fn a_mixed_sequence(seed: u64, peek: bool) -> (Closure, Asked) {
    let mut rolls = Rolls { state: seed };
    let mut closure = Closure::new();
    let mut asked = Asked::new();
    for name in 0..8 {
        atom(&mut closure, name);
    }
    for nth in 0..40 {
        let count = closure.count();
        if rolls.next(3) == 0 {
            let left = Node(rolls.next(count));
            let right = Node(rolls.next(count));
            let why = Reason::Hypothesis(nth);
            closure.merge(left, right, why);
            asked.add(left, right, why);
        } else {
            let fun = Node(rolls.next(count));
            let arg = Node(rolls.next(count));
            if rolls.next(4) == 0 {
                apply_dependent(&mut closure, fun, arg);
            } else {
                apply(&mut closure, fun, arg);
            }
        }
        if peek {
            let count = closure.count();
            for one in 0..count {
                for two in 0..count {
                    let (a, b) = (Node(one), Node(two));
                    assert_eq!(closure.same(a, b), closure.explain(a, b).is_some());
                }
            }
        }
    }
    (closure, asked)
}

/// What the closure says about every pair of its nodes.
fn every_explanation(closure: &mut Closure) -> Vec<(u32, u32, Option<Vec<Step>>)> {
    let count = closure.count();
    let mut all = Vec::new();
    for one in 0..count {
        for two in 0..count {
            let steps = closure.explain(Node(one), Node(two));
            all.push((one, two, steps));
        }
    }
    all
}

#[test]
fn the_same_calls_twice_give_the_same_explanations() {
    let (mut one, asked) = a_mixed_sequence(0xd0d0_1234, false);
    let (mut two, _) = a_mixed_sequence(0xd0d0_1234, false);
    assert_eq!(one.count(), two.count());
    let answers = every_explanation(&mut one);
    assert_eq!(answers, every_explanation(&mut two));
    let with_steps = answers
        .iter()
        .filter(|(_, _, steps)| matches!(steps, Some(list) if !list.is_empty()))
        .count();
    assert!(with_steps > 20, "too few explanations with steps");
    for (left, right, steps) in &answers {
        if let Some(steps) = steps {
            reads_as_a_proof(&one, Node(*left), Node(*right), steps, &asked);
        }
    }
}

#[test]
fn asking_what_is_equal_in_between_changes_no_later_answer() {
    let (mut quiet, _) = a_mixed_sequence(0xd0d0_1234, false);
    let (mut along_the_way, _) = a_mixed_sequence(0xd0d0_1234, true);
    assert_eq!(quiet.count(), along_the_way.count());
    assert_eq!(
        every_explanation(&mut quiet),
        every_explanation(&mut along_the_way)
    );
    // And asking twice over gives the same answers again.
    assert_eq!(
        every_explanation(&mut quiet),
        every_explanation(&mut along_the_way)
    );
}
