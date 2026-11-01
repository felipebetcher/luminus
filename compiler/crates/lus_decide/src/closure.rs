//! Congruence closure with a proof forest (`lang.md` 3.2).
//!
//! A hole of type `Eq(T, a, b)` is decided by the `Eq` hypotheses in scope, up
//! to symmetry, transitivity and congruence. This module is that decision, over
//! a table of its own. The caller brings both sides and every hypothesis to
//! normal form, numbers the atoms, curries each application into one-argument
//! steps, and says at each step whether congruence may be taken there. The
//! closure answers whether two terms are equal, and [`Closure::explain`] says
//! why: a chain of steps that a term of `trans`, `sym` and `cong` is built from.
//!
//! Two calls are congruent when every position where their arguments differ is
//! one that nothing depends on (`lang.md` 3.2). The caller states which
//! positions those are with the `congruent` flag of each application step,
//! since it is the one that knows the telescope of the head; at a position
//! something depends on, only the same argument node makes two calls
//! congruent.
//!
//! The structure is the union-find with a proof forest of Nieuwenhuis and
//! Oliveras: one proof edge per merge, re-rooted so that the edge joins the two
//! nodes the caller named, and an `explain` that walks to the nearest common
//! ancestor. Nothing here is trusted: what it produces is read again as a term.

use std::collections::{BTreeMap, BTreeSet};

// ---- the table ---------------------------------------------------------------

/// A term in the table of a [`Closure`]. Numbers are handed out in the order
/// the nodes are made, so nothing that comes out depends on how a map is
/// walked.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Node(pub u32);

impl Node {
    /// What [`Closure::node`] gives back when it cannot make the node: the
    /// table is full, or a part of the application is not a node of that table.
    /// It is equal to nothing, itself included, so a hole over it stays
    /// undecided instead of being answered wrongly.
    pub const NONE: Node = Node(u32::MAX);
}

/// The most nodes one table holds. [`Node::NONE`] takes the last number.
const MAX_NODES: u32 = u32::MAX - 1;

/// What a node stands for.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Shape {
    /// An atom, numbered by the caller: a variable, a global, a literal.
    Const(u32),
    /// One step of a curried application, so `f(a, b)` is
    /// `Apply(Apply(f, a), b)`.
    Apply {
        /// What is applied: the head, or the application of the arguments
        /// before this one.
        fun: Node,
        /// The argument of this step.
        arg: Node,
        /// Whether congruence may be taken at this argument (`lang.md` 3.2).
        /// `false` says that something depends on this argument: two calls are
        /// congruent there only when the argument is the same node, not when
        /// it is merely equal. So a position something depends on that carries
        /// the same argument on both sides leaves the positions before it free,
        /// and one that carries two equal but different arguments merges
        /// nothing. The node still merges when the caller merges it, and still
        /// stands as the `fun` or the `arg` of other applications.
        congruent: bool,
    },
}

/// Why two nodes were merged. The caller numbers its hypotheses and its
/// arithmetic answers and reads the number back out of a [`Step`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Reason {
    /// An `Eq` hypothesis in scope (`lang.md` 3.1), or a term the caller made
    /// of them, such as `refl` of a call that computes to the other side.
    Hypothesis(u32),
    /// Two `Nat` terms that decided arithmetic proved equal (`lang.md` 3.2).
    Arithmetic(u32),
}

/// One step of an explanation. The list is read left to right.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    /// A merge the caller asked for, walked from `from` to `to`.
    Because {
        /// Where this step starts.
        from: Node,
        /// Where this step ends.
        to: Node,
        /// The reason the caller gave.
        why: Reason,
        /// Whether the merge was recorded the other way round, so that a reader
        /// has to turn it around with `sym`.
        flipped: bool,
    },
    /// Congruence between two applications: `from` is `Apply(f, x)`, `to` is
    /// `Apply(g, y)`, and `f ~ g` and `x ~ y` are explained by steps that stand
    /// before this one in the list.
    Congruence {
        /// The application this step starts at.
        from: Node,
        /// The application this step ends at.
        to: Node,
    },
}

/// A proof edge: the node it leads to, and what justifies it. The edges of the
/// forest are undirected; the direction here is only the way the tree hangs,
/// and re-rooting turns it round.
#[derive(Clone, Copy)]
struct Edge {
    to: u32,
    just: Just,
}

/// What justifies a proof edge.
#[derive(Clone, Copy)]
enum Just {
    /// A merge the caller asked for, with the two nodes in the order the caller
    /// wrote them, so that a step walked the other way is marked `flipped`.
    Because { from: u32, why: Reason },
    /// Congruence. The two ends are applications, and their parts give the two
    /// equalities this edge stands on.
    Congruence,
}

/// What two applications have to agree on to be congruent: the class of the
/// `fun`, then the class of the `arg` where congruence is taken there and the
/// `arg` itself where something depends on it, and the flag itself, so that
/// two steps of different kinds never share a signature.
type Signature = (u32, u32, bool);

/// The congruence closure over the equalities of one hole (`lang.md` 3.2).
///
/// Nodes are hash-consed, [`Closure::merge`] propagates congruences,
/// [`Closure::same`] answers, and [`Closure::explain`] gives the chain of steps
/// a proof term is built from.
#[derive(Clone, Default)]
pub struct Closure {
    /// What each node stands for, by node number.
    shapes: Vec<Shape>,
    /// The hash-consing table. A `BTreeMap`, so that nothing that comes out of
    /// the closure depends on the order of a hash.
    interned: BTreeMap<Shape, u32>,
    /// The union-find: the parent of each node, a root being its own parent.
    parent: Vec<u32>,
    /// How many nodes each class holds, read at the representative.
    size: Vec<u32>,
    /// The proof forest: at most one edge per node, toward the root of its tree.
    proof: Vec<Option<Edge>>,
    /// The applications whose signature this class is part of, kept at the
    /// representative: every application whose `fun` is in it, and, when
    /// congruence is taken at that step, every one whose `arg` is.
    uses: Vec<Vec<u32>>,
    /// The application that owns each signature.
    signature: BTreeMap<Signature, u32>,
    /// The signature each application was last filed under, so that the stale
    /// key goes when the class of a part changes.
    sig_of: Vec<Option<Signature>>,
    /// The merges that congruence has found and that are not done yet.
    pending: Vec<(u32, u32, Just)>,
    /// Scratch for the walk to the nearest common ancestor: the generation that
    /// last marked each node.
    mark: Vec<u64>,
    /// The generation of the last walk.
    generation: u64,
    /// Whether a node was ever turned down, on the way in or in a merge.
    refused: bool,
}

impl Closure {
    /// An empty closure.
    pub fn new() -> Closure {
        Closure::default()
    }

    /// How many nodes the table holds.
    pub fn count(&self) -> u32 {
        // The table never grows past `MAX_NODES`, so this fits.
        self.shapes.len().min(MAX_NODES as usize) as u32
    }

    /// Whether a node belongs to this table.
    pub fn is_node(&self, node: Node) -> bool {
        (node.0 as usize) < self.shapes.len()
    }

    /// What a node stands for, or `None` when it is not a node of this table.
    pub fn shape(&self, node: Node) -> Option<Shape> {
        self.shapes.get(node.0 as usize).copied()
    }

    /// Whether the closure ever turned a node down: [`Closure::node`] over a
    /// full table or over a part that is not of the table, or [`Closure::merge`]
    /// over a node that is not of the table. Such a closure decides nothing
    /// about the terms it turned down.
    pub fn refused(&self) -> bool {
        self.refused
    }

    /// The node of a shape. The same shape gives the same node.
    pub fn node(&mut self, shape: Shape) -> Node {
        if let Some(&old) = self.interned.get(&shape) {
            return Node(old);
        }
        if let Shape::Apply { fun, arg, .. } = shape
            && (!self.is_node(fun) || !self.is_node(arg))
        {
            self.refused = true;
            return Node::NONE;
        }
        if self.shapes.len() >= MAX_NODES as usize {
            self.refused = true;
            return Node::NONE;
        }
        let new = self.shapes.len() as u32;
        self.shapes.push(shape);
        self.interned.insert(shape, new);
        self.parent.push(new);
        self.size.push(1);
        self.proof.push(None);
        self.uses.push(Vec::new());
        self.sig_of.push(None);
        self.mark.push(0);
        if let Shape::Apply {
            fun,
            arg,
            congruent,
        } = shape
        {
            let head = self.find(fun.0);
            self.add_use(head, new);
            // Only a step that takes congruence has to be filed again when the
            // class of its argument grows.
            if congruent {
                let part = self.find(arg.0);
                if part != head {
                    self.add_use(part, new);
                }
            }
            // An equal application may be there already: `f(a)` is congruent to
            // `f(b)` when `a = b` was merged before `f(b)` was made.
            if let Some(key) = self.key(new) {
                self.file(new, key);
            }
            self.run_pending();
        }
        Node(new)
    }

    /// Records that two nodes are equal and propagates the congruences that
    /// opens. Nodes that are equal already are left as they are.
    pub fn merge(&mut self, a: Node, b: Node, why: Reason) {
        if !self.is_node(a) || !self.is_node(b) {
            self.refused = true;
            return;
        }
        if self.find(a.0) == self.find(b.0) {
            return;
        }
        self.pending
            .push((a.0, b.0, Just::Because { from: a.0, why }));
        self.run_pending();
    }

    /// Whether the closure says the two nodes are equal.
    pub fn same(&mut self, a: Node, b: Node) -> bool {
        if !self.is_node(a) || !self.is_node(b) {
            return false;
        }
        self.find(a.0) == self.find(b.0)
    }

    /// The representative of the class of a node, or `None` when it is not a
    /// node of this table. Two nodes have one representative exactly when
    /// [`Closure::same`] says they are equal, so a caller sorts many nodes
    /// into their classes with one call each, and no pair is asked.
    pub fn class(&mut self, node: Node) -> Option<Node> {
        if !self.is_node(node) {
            return None;
        }
        Some(Node(self.find(node.0)))
    }

    /// Whether a node of this table is the only node of its class: nothing
    /// was merged with it.
    pub fn alone(&mut self, node: Node) -> bool {
        if !self.is_node(node) {
            return false;
        }
        let rep = self.find(node.0);
        self.class_size(rep) == 1
    }

    /// Why the two nodes are equal, or `None` when the closure does not say
    /// they are.
    ///
    /// The list is read left to right. The steps of the chain from `a` to `b`
    /// come in the order of the chain, and each `Congruence` step is preceded
    /// by the steps that prove its two parts equal, so a reader never meets a
    /// step it cannot justify. A part that is the same node on both sides gives
    /// no step, and a pair that was explained earlier in the list is not
    /// explained twice.
    ///
    /// A reader therefore keeps a union-find of the pairs it has read and adds
    /// each step's two nodes to it; at a `Congruence` it takes the parts of the
    /// two applications from [`Closure::shape`] and reads `f ~ g` and `x ~ y`
    /// out of that union-find, which is where a shared sub-explanation given
    /// once is found again.
    pub fn explain(&mut self, a: Node, b: Node) -> Option<Vec<Step>> {
        if !self.is_node(a) || !self.is_node(b) {
            return None;
        }
        if a == b {
            return Some(Vec::new());
        }
        if self.find(a.0) != self.find(b.0) {
            return None;
        }
        let mut steps = Vec::new();
        let mut jobs = vec![Job::Pair(a.0, b.0)];
        let mut done: BTreeSet<(u32, u32)> = BTreeSet::new();
        // The walk ends. A congruence edge is made once its two parts are equal
        // already, so the path between those parts was fixed then, and a forest
        // only ever gains edges between trees that stood apart: that path
        // cannot hold the edge that asks for it.
        while let Some(job) = jobs.pop() {
            match job {
                Job::Emit(step) => steps.push(step),
                Job::Pair(left, right) => {
                    if left == right {
                        continue;
                    }
                    let key = if left < right {
                        (left, right)
                    } else {
                        (right, left)
                    };
                    if !done.insert(key) {
                        continue;
                    }
                    // The jobs are pushed backwards, so they come off the stack
                    // in the order of the chain.
                    for (from, to, just) in self.path(left, right).into_iter().rev() {
                        jobs.push(Job::Walk(from, to, just));
                    }
                }
                Job::Walk(from, to, just) => match just {
                    Just::Because { from: first, why } => steps.push(Step::Because {
                        from: Node(from),
                        to: Node(to),
                        why,
                        flipped: from != first,
                    }),
                    Just::Congruence => {
                        // Both ends are applications with congruence: an edge
                        // of this kind is only ever recorded by `file`, which
                        // is only reached from an `Apply` whose `congruent` is
                        // true.
                        debug_assert!(
                            self.parts(from).is_some() && self.parts(to).is_some(),
                            "a congruence edge between terms that are not applications"
                        );
                        let (fun, arg) = self.parts(from)?;
                        let (other_fun, other_arg) = self.parts(to)?;
                        jobs.push(Job::Emit(Step::Congruence {
                            from: Node(from),
                            to: Node(to),
                        }));
                        jobs.push(Job::Pair(arg, other_arg));
                        jobs.push(Job::Pair(fun, other_fun));
                    }
                },
            }
        }
        Some(steps)
    }

    // ---- the union-find ------------------------------------------------------

    /// The representative of a node, halving the path on the way up.
    fn find(&mut self, mut node: u32) -> u32 {
        loop {
            let up = match self.parent.get(node as usize) {
                Some(&up) => up,
                None => return node,
            };
            if up == node {
                return node;
            }
            let over = match self.parent.get(up as usize) {
                Some(&over) => over,
                None => up,
            };
            if let Some(slot) = self.parent.get_mut(node as usize) {
                *slot = over;
            }
            node = over;
        }
    }

    /// Runs every merge that waits, including the ones those merges open.
    fn run_pending(&mut self) {
        while let Some((left, right, just)) = self.pending.pop() {
            self.union(left, right, just);
        }
    }

    /// Joins the classes of two nodes and records one proof edge between the
    /// two nodes themselves.
    fn union(&mut self, left: u32, right: u32, just: Just) {
        let (one, two) = (self.find(left), self.find(right));
        if one == two {
            return;
        }
        let (small, big, small_end, big_end) = if self.class_size(one) <= self.class_size(two) {
            (one, two, left, right)
        } else {
            (two, one, right, left)
        };
        // Re-rooting turns round every edge above the node, so it costs the
        // depth of that node. Doing it on the smaller side is what keeps the
        // total work of all the merges at n log n: a node is on the smaller
        // side, and so is walked again, at most log n times.
        self.reroot(small_end);
        if let Some(slot) = self.proof.get_mut(small_end as usize) {
            *slot = Some(Edge { to: big_end, just });
        }
        if let Some(slot) = self.parent.get_mut(small as usize) {
            *slot = big;
        }
        let grown = self.class_size(big).saturating_add(self.class_size(small));
        if let Some(slot) = self.size.get_mut(big as usize) {
            *slot = grown;
        }
        // Every application whose `fun` or `arg` was in the smaller class has a
        // new signature, and two that now agree are congruent.
        let moved = match self.uses.get_mut(small as usize) {
            Some(list) => std::mem::take(list),
            None => Vec::new(),
        };
        for user in moved {
            if let Some(key) = self.key(user) {
                self.file(user, key);
            }
            self.add_use(big, user);
        }
    }

    /// How many nodes a class holds.
    fn class_size(&self, rep: u32) -> u32 {
        self.size.get(rep as usize).copied().unwrap_or(1)
    }

    /// Adds an application to the list of the ones a class is a part of.
    fn add_use(&mut self, rep: u32, user: u32) {
        if let Some(list) = self.uses.get_mut(rep as usize) {
            list.push(user);
        }
    }

    /// What an application is filed under now, or `None` for an atom. At a
    /// position something depends on the argument stands for itself, so two
    /// calls agree there only when they carry the same one (`lang.md` 3.2).
    fn key(&mut self, node: u32) -> Option<Signature> {
        let (fun, arg, congruent) = match self.shapes.get(node as usize).copied() {
            Some(Shape::Apply {
                fun,
                arg,
                congruent,
            }) => (fun.0, arg.0, congruent),
            _ => return None,
        };
        let head = self.find(fun);
        let part = if congruent { self.find(arg) } else { arg };
        Some((head, part, congruent))
    }

    /// The `fun` and the `arg` of an application, or `None` for an atom.
    fn parts(&self, node: u32) -> Option<(u32, u32)> {
        match self.shapes.get(node as usize) {
            Some(Shape::Apply { fun, arg, .. }) => Some((fun.0, arg.0)),
            _ => None,
        }
    }

    /// Files an application under its signature. When another application sits
    /// there already, the two are congruent and their merge waits.
    fn file(&mut self, user: u32, sig: Signature) {
        if let Some(old) = self.sig_of.get(user as usize).copied().flatten()
            && self.signature.get(&old) == Some(&user)
        {
            self.signature.remove(&old);
        }
        if let Some(slot) = self.sig_of.get_mut(user as usize) {
            *slot = Some(sig);
        }
        match self.signature.get(&sig).copied() {
            None => {
                self.signature.insert(sig, user);
            }
            Some(other) => {
                if other != user {
                    self.pending.push((user, other, Just::Congruence));
                }
            }
        }
    }

    // ---- the proof forest ----------------------------------------------------

    /// Turns the edges above a node round, so that it becomes the root of its
    /// tree. The edges themselves do not change: an edge stands for an
    /// equality, which reads both ways.
    fn reroot(&mut self, node: u32) {
        let mut at = node;
        let mut carry: Option<Edge> = None;
        // A walk up a tree is never longer than the number of nodes.
        for _ in 0..=self.shapes.len() {
            let above = match self.proof.get_mut(at as usize) {
                Some(slot) => {
                    let above = slot.take();
                    *slot = carry;
                    above
                }
                None => return,
            };
            match above {
                None => return,
                Some(edge) => {
                    carry = Some(Edge {
                        to: at,
                        just: edge.just,
                    });
                    at = edge.to;
                }
            }
        }
    }

    /// The node above a node in the proof forest.
    fn above(&self, node: u32) -> Option<u32> {
        match self.proof.get(node as usize) {
            Some(Some(edge)) => Some(edge.to),
            _ => None,
        }
    }

    /// The nearest node that stands above both, or `None` when they are in two
    /// trees.
    fn ancestor(&mut self, left: u32, right: u32) -> Option<u32> {
        self.generation = self.generation.saturating_add(1);
        let now = self.generation;
        let mut at = Some(left);
        for _ in 0..=self.shapes.len() {
            match at {
                None => break,
                Some(node) => {
                    if let Some(slot) = self.mark.get_mut(node as usize) {
                        *slot = now;
                    }
                    at = self.above(node);
                }
            }
        }
        let mut at = Some(right);
        for _ in 0..=self.shapes.len() {
            match at {
                None => break,
                Some(node) => {
                    if self.mark.get(node as usize) == Some(&now) {
                        return Some(node);
                    }
                    at = self.above(node);
                }
            }
        }
        None
    }

    /// The edges from one node to another through the node above both, each as
    /// the way it is walked and what justifies it.
    fn path(&mut self, left: u32, right: u32) -> Vec<(u32, u32, Just)> {
        // Two nodes of one class always stand in one tree, so there is always a
        // node above both: `union` adds exactly one edge for each join, so the
        // trees of the forest are the classes of the union-find.
        let above = self.ancestor(left, right);
        debug_assert!(above.is_some(), "two nodes of one class in two trees");
        let Some(top) = above else {
            return Vec::new();
        };
        let mut path = self.up_to(left, top);
        let mut back = self.up_to(right, top);
        while let Some((from, to, just)) = back.pop() {
            path.push((to, from, just));
        }
        path
    }

    /// The edges from a node up to one that stands above it.
    fn up_to(&self, node: u32, top: u32) -> Vec<(u32, u32, Just)> {
        let mut walk = Vec::new();
        let mut at = node;
        // A walk up a tree is never longer than the number of nodes.
        for _ in 0..=self.shapes.len() {
            if at == top {
                break;
            }
            match self.proof.get(at as usize) {
                Some(Some(edge)) => {
                    walk.push((at, edge.to, edge.just));
                    at = edge.to;
                }
                // Only the root of a tree has no edge above it, and `top`
                // stands above this node, so the walk meets `top` first.
                _ => break,
            }
        }
        debug_assert!(at == top, "a walk that stopped before the node above both");
        walk
    }
}

/// What `explain` still has to do. A stack holds these, so a congruence deep in
/// a term costs no frame.
enum Job {
    /// Explain why two nodes are equal.
    Pair(u32, u32),
    /// Write down one edge, walked this way.
    Walk(u32, u32, Just),
    /// Write down a step whose parts are explained by now.
    Emit(Step),
}
