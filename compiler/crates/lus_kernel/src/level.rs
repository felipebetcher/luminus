//! Universe levels (`lang.md` 1.4, `docs/compiler.md` 3.5). The checker
//! writes the choices of each block: its levels, the levels each member
//! writes at a mention, the inner levels read at a mention's mark, the
//! levels named only in proofs, the variance of each level and the instance
//! at each mention. The kernel derives the constraints. It types each member
//! of a block, reads the constraints that typing needs through the nodes no
//! term names onto the levels of the block, of the program and the lowest
//! level, and keeps the result as the block's constraints once every member
//! is checked. A later mention puts them on the nodes of its instance. The
//! derived constraints must go up a level around no cycle, or the block is
//! refused (LUS2006). This is a function of the terms: the kernel searches
//! and chooses nothing.
//!
//! The levels of the program, of cells of static memory, are one at every
//! mention, so what a block derives between them holds for the whole
//! program, which is checked once more at the end.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_term::check::{CheckCode, CheckError, Datum};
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

/// A level the constraints of a block name: the lowest level, or a level of
/// the core, of the block or of the program.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Named {
    /// The lowest level (`lang.md` 1.4).
    Lowest,
    /// A level of the core.
    At(LevelId),
}

/// One constraint a check derived, `from + steps <= to`, with the global
/// whose check first needed it and the term that asked for it there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Edge {
    /// The level that is below.
    pub from: Named,
    /// The level that is above.
    pub to: Named,
    /// How many levels `to` is at least above `from`.
    pub steps: u32,
    /// The global whose check needed it.
    pub global: GlobalId,
    /// The term that asked for it.
    pub origin: Origin,
}

/// Derived constraints by their two ends, each with the most steps asked.
type Edges = BTreeMap<(Named, Named), Edge>;

/// Adds `edge` to `edges`, keeping the most steps between its two ends.
/// True when `edges` changed: a new pair of ends, or more steps.
fn add_edge(edges: &mut Edges, edge: Edge) -> bool {
    if edge.from == edge.to && edge.steps == 0 {
        return false;
    }
    match edges.entry((edge.from, edge.to)) {
        std::collections::btree_map::Entry::Vacant(slot) => {
            slot.insert(edge);
            true
        }
        std::collections::btree_map::Entry::Occupied(mut slot) => {
            if slot.get().steps < edge.steps {
                slot.insert(edge);
                return true;
            }
            false
        }
    }
}

/// The constraints a block derived, as a later mention reads them.
#[derive(Debug, Default)]
struct Block {
    /// Every constraint, in the order of their ends.
    edges: Vec<Edge>,
    /// By each level of the block an edge names: the other end, the steps,
    /// and whether the level is the smaller side.
    around: BTreeMap<LevelId, Vec<(Named, u32, bool)>>,
    /// The steps of every constraint together: a walk that goes further
    /// goes up a cycle, which the block's check refused.
    bound: u32,
}

impl Block {
    /// The constraints `edges` of the block that holds the levels `owned`
    /// says are its own.
    ///
    /// # Cost
    ///
    /// Linear in the edges, times the logarithm of the levels.
    fn of(edges: Vec<Edge>, own: impl Fn(LevelId) -> bool) -> Block {
        let mut around: BTreeMap<LevelId, Vec<(Named, u32, bool)>> = BTreeMap::new();
        let mut bound = 0u32;
        for edge in &edges {
            bound = bound.saturating_add(edge.steps);
            if let Named::At(level) = edge.from
                && own(level)
            {
                around
                    .entry(level)
                    .or_default()
                    .push((edge.to, edge.steps, true));
            }
            if let Named::At(level) = edge.to
                && own(level)
            {
                around
                    .entry(level)
                    .or_default()
                    .push((edge.from, edge.steps, false));
            }
        }
        Block {
            edges,
            around,
            bound,
        }
    }
}

/// A mention of a member of another block the check of a global made: its
/// instance gets the constraints of that block when the check ends.
#[derive(Clone, Debug)]
struct Mention {
    /// The context of the member mentioned.
    context: ContextId,
    /// The node of each level the member writes.
    own: Vec<(LevelId, Level)>,
    /// The term that made the mention.
    origin: Origin,
}

/// The mention a mark node marks, as its first inner read gave it.
#[derive(Clone, Debug)]
struct Marked {
    /// The context of the member mentioned.
    context: ContextId,
    /// The node of each level the member writes.
    own: Rc<BTreeMap<LevelId, Level>>,
    /// The innermost term the source wrote around the first read at the
    /// mark, which the constraints read there stand at.
    origin: Origin,
}

/// The level graph of the kernel: one node for each level of the core and
/// one for each level a check needs that no term names, the constraints
/// the checks of the current module asked for, and the constraints each
/// block derived (`lang.md` 1.4).
///
/// # Invariants
///
/// Every [`Level`] in `constraints` and in `of_core` is below `nodes`.
/// `constraints`, `mentions`, `marks` and the nodes of marks hold only what
/// the checks of the module being checked made: [`Graph::end_module`] drops
/// them. `blocks` holds the blocks whose every member given was checked;
/// `building` those whose members are being checked.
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
    /// The most steps recorded between two nodes in the check of a global:
    /// a constraint that asks no more is not recorded again.
    recorded: crate::fx::FxMap<(GlobalId, Level, Level), u32>,
    /// The mentions of members of other blocks each check made.
    mentions: BTreeMap<GlobalId, Vec<Mention>>,
    /// The mention each node of a mark with an inner level read marks.
    marked: BTreeMap<Level, Marked>,
    /// The marks with an inner level read each check made, in order.
    marks: BTreeMap<GlobalId, Vec<Level>>,
    /// The inner levels and the mark of each context, read off its
    /// declaration.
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
    /// The block each level of a context read belongs to.
    owned: BTreeMap<LevelId, ContextId>,
    /// The constraints between levels of the program and the lowest level
    /// the checks derived: they hold for the whole program.
    program: Edges,
    /// True when `program` changed since its cycles were last searched: a
    /// graph that had none and did not change has none.
    program_moved: bool,
    /// The contexts whose shape was checked.
    checked: BTreeSet<ContextId>,
    /// What the checks of the members of each block checked so far derived,
    /// by the first context of the block.
    building: BTreeMap<ContextId, Edges>,
    /// The constraints of each block whose members were all checked.
    blocks: BTreeMap<ContextId, Rc<Block>>,
    /// The constraints of each block read onto the levels a mention of the
    /// member of a context writes, by that context.
    projected: BTreeMap<ContextId, Rc<Vec<Edge>>>,
    /// What the check of each global derived, for its verdict.
    derived: BTreeMap<GlobalId, Vec<Edge>>,
    /// The node each level of another block a check read at no instance
    /// stands at, by the check and the level: one instance of that block
    /// for the check.
    standing: BTreeMap<(GlobalId, LevelId), Level>,
    /// The blocks each check read so, by their first context.
    standing_blocks: BTreeMap<GlobalId, BTreeSet<ContextId>>,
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
/// (`docs/compiler.md` 3.3).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Within {
    /// The inner levels.
    pub inner: BTreeSet<LevelId>,
    /// The level of the context that marks a mention.
    pub mark: Option<LevelId>,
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

    /// The node a sort at `level`, read at no instance, stands at in the
    /// check of `global`, whose block is `here` (`lang.md` 1.4). A level of
    /// another block stands at one instance of that block made for the
    /// check, under the block's constraints, put when the check ends
    /// ([`check_global`]); any other level at its own node.
    ///
    /// # Cost
    ///
    /// Two lookups; the first read of a level of another block in a check
    /// makes one node.
    pub fn read_level(
        &mut self,
        level: LevelId,
        global: GlobalId,
        here: Option<ContextId>,
    ) -> Level {
        match self.owned.get(&level).copied() {
            Some(block) if Some(block) != here => {
                if let Some(&node) = self.standing.get(&(global, level)) {
                    return node;
                }
                let node = self.fresh();
                self.standing.insert((global, level), node);
                self.standing_blocks
                    .entry(global)
                    .or_default()
                    .insert(block);
                node
            }
            _ => self.of_core(level),
        }
    }

    /// The inner levels and the mark of the context `id`, as declared.
    ///
    /// # Cost
    ///
    /// A lookup; the first time, a copy of the inner levels.
    pub fn within(&self, signature: &Signature, id: ContextId) -> Option<Rc<Within>> {
        if let Some(found) = self.withins.borrow().get(&id) {
            return Some(Rc::clone(found));
        }
        let context = signature.context(id)?;
        let made = Rc::new(Within {
            inner: context.inner.iter().copied().collect(),
            mark: context.mark,
        });
        self.withins.borrow_mut().insert(id, Rc::clone(&made));
        Some(made)
    }

    /// The node of the inner level `level` of the member of context
    /// `context`, read at the mention whose levels stand at `own` and whose
    /// mark stands at `mark`, in the check of `global` near the term at
    /// `origin`: one node, made at the first read (`docs/compiler.md` 3.3). The constraints of the block
    /// on it are put when the check ends ([`check_global`]).
    ///
    /// # Cost
    ///
    /// One lookup; the first time at a mark, a copy of `own`, and two
    /// constraints for each mark linked to it that read `level`.
    pub fn inner_node(
        &mut self,
        context: ContextId,
        level: LevelId,
        mark: Level,
        own: &BTreeMap<LevelId, Level>,
        (global, origin): (GlobalId, Origin),
    ) -> Level {
        if let Some(&node) = self.inner_nodes.get(&(mark, level)) {
            return node;
        }
        let node = self.fresh();
        self.inner_nodes.insert((mark, level), node);
        if let std::collections::btree_map::Entry::Vacant(slot) = self.marked.entry(mark) {
            slot.insert(Marked {
                context,
                own: Rc::new(own.clone()),
                origin,
            });
            self.marks.entry(global).or_default().push(mark);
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

    /// A mention of the member of context `id`, whose declaration is
    /// `context`, that writes no instance, outside its block: a new node for
    /// each level it writes, under the constraints of its block, asked for
    /// by `origin` in the check of `global`.
    ///
    /// # Cost
    ///
    /// One [`Graph::fresh`] for each level, and [`Graph::instance`].
    pub fn mention(
        &mut self,
        id: ContextId,
        context: &LevelContext,
        global: GlobalId,
        origin: Origin,
    ) -> BTreeMap<LevelId, Level> {
        let renamed: BTreeMap<LevelId, Level> = context
            .levels
            .iter()
            .map(|&id| (id, self.fresh()))
            .collect();
        self.instance(id, &renamed, global, origin);
        renamed
    }

    /// A mention of the member of context `id` at `renamed`, which gives
    /// each level it writes a node, asked for by `origin` in the check of
    /// `global` (`lang.md` 1.4). The constraints of its block are put on
    /// those nodes when the check of `global` ends ([`check_global`]).
    ///
    /// # Cost
    ///
    /// A copy of `renamed`.
    pub fn instance(
        &mut self,
        id: ContextId,
        renamed: &BTreeMap<LevelId, Level>,
        global: GlobalId,
        origin: Origin,
    ) {
        self.mentions.entry(global).or_default().push(Mention {
            context: id,
            own: renamed
                .iter()
                .map(|(&level, &node)| (level, node))
                .collect(),
            origin,
        });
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
    /// of `global`. One that a constraint of that check already implies, as
    /// many steps or more between the same two nodes, is not recorded: a
    /// check asks the same edge again at each conversion that meets it, and
    /// the first origin is the one a cycle shows.
    ///
    /// # Cost
    ///
    /// Constant time: one lookup, and at most one [`Constraint`] appended.
    pub fn steps(
        &mut self,
        lower: Level,
        upper: Level,
        steps: u32,
        global: GlobalId,
        origin: Origin,
    ) {
        match self.recorded.entry((global, lower, upper)) {
            std::collections::hash_map::Entry::Occupied(mut most) => {
                if *most.get() >= steps {
                    return;
                }
                most.insert(steps);
            }
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(steps);
            }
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

    /// What the check of `global` derived, read onto the levels of its
    /// block, of the program and the lowest one: what a verdict of it
    /// keeps.
    pub fn derived(&self, global: GlobalId) -> &[Edge] {
        self.derived.get(&global).map_or(&[], Vec::as_slice)
    }

    /// Puts back what the check of the member `global` of a block derived,
    /// as a verdict kept it, in place of the check.
    ///
    /// # Cost
    ///
    /// A lookup of the block, and one insertion for each edge.
    pub fn take_derived(&mut self, signature: &Signature, global: GlobalId, edges: Vec<Edge>) {
        match signature.context_id(global) {
            Some(context) => {
                let block = signature.block_of(context);
                let owned = &self.owned;
                let ours = |named: Named| match named {
                    Named::Lowest => false,
                    Named::At(level) => owned.get(&level) == Some(&block),
                };
                for &edge in &edges {
                    match ours(edge.from) || ours(edge.to) {
                        true => {
                            add_edge(self.building.entry(block).or_default(), edge);
                        }
                        false => self.program_moved |= add_edge(&mut self.program, edge),
                    }
                }
            }
            None => {
                for &edge in &edges {
                    self.program_moved |= add_edge(&mut self.program, edge);
                }
            }
        }
        self.derived.insert(global, edges);
    }

    /// Reads the contexts the signature added since the last read: the
    /// block each of their levels belongs to.
    ///
    /// # Cost
    ///
    /// Linear in the levels of the contexts added, times the logarithm of
    /// the levels read.
    pub fn read_contexts(&mut self, signature: &Signature) {
        self.lowest = signature.lowest();
        let count = signature.context_count();
        for index in self.read..count {
            let id = ContextId::new(index);
            let Some(context) = signature.context(id) else {
                continue;
            };
            let block = signature.block_of(id);
            for &level in context.levels.iter().chain(&context.inner) {
                self.owned.insert(level, block);
            }
        }
        self.read = count.max(self.read);
    }

    /// Drops what the checks of a module asked for, once each global was
    /// checked: what a block derived is all a later check reads of it.
    ///
    /// # Cost
    ///
    /// Linear in what is dropped.
    pub fn end_module(&mut self) {
        self.constraints.clear();
        self.by_global.clear();
        self.recorded.clear();
        self.mentions.clear();
        self.standing.clear();
        self.standing_blocks.clear();
        self.marked.clear();
        self.marks.clear();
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

    /// The node `named` stands at in a mention whose written levels stand
    /// at `own` and whose inner levels read stand at `inner`.
    fn node_of(
        &mut self,
        named: Named,
        own: &dyn Fn(LevelId) -> Option<Level>,
        mark: Option<Level>,
    ) -> Level {
        match named {
            Named::Lowest => self.bottom(),
            Named::At(level) => match own(level) {
                Some(node) => node,
                None => match mark.and_then(|mark| self.inner_nodes.get(&(mark, level))) {
                    Some(&node) => node,
                    None => self.of_core(level),
                },
            },
        }
    }
}
/// Checks the shape of the context `id` (`docs/compiler.md` 3.5): its
/// levels and its inner levels are sorted and apart, each level has a
/// variance, and its mark is one of its levels. A refusal stands at
/// `global`, a global of the block.
///
/// # Cost
///
/// Linear in the levels of the context, once for each context.
fn check_shape<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: ContextId,
    global: GlobalId,
) -> Result<(), Refusal> {
    if kernel.levels.checked.contains(&id) {
        return Ok(());
    }
    let malformed = Refusal {
        origin: Origin::CHECKER,
        global,
        why: Why::Malformed,
        error: None,
    };
    let Some(context) = kernel.signature.context(id) else {
        return Err(malformed);
    };
    let sorted = |levels: &[LevelId]| levels.windows(2).all(|pair| pair[0] < pair[1]);
    let shaped = sorted(&context.levels)
        && sorted(&context.inner)
        && sorted(&context.held)
        && context.variance.len() == context.levels.len()
        && context
            .mark
            .is_none_or(|mark| context.place(mark).is_some())
        && context
            .inner
            .iter()
            .all(|level| context.place(*level).is_none());
    if !shaped {
        return Err(malformed);
    }
    kernel.levels.checked.insert(id);
    Ok(())
}

/// The constraints of the block of the context `id`, read onto the levels a
/// mention of its member writes, the levels of the program and the lowest
/// one: its inner levels read through, which is exact for constraints
/// `x + k <= y`. `None` where the block was not checked.
///
/// # Cost
///
/// A lookup; the first time for a context, one [`project`] of the block's
/// constraints.
fn projected<S: Terms>(kernel: &mut Kernel<'_, S>, id: ContextId) -> Option<Rc<Vec<Edge>>> {
    if let Some(found) = kernel.levels.projected.get(&id) {
        return Some(Rc::clone(found));
    }
    let signature = kernel.signature;
    let block = kernel.levels.blocks.get(&signature.block_of(id))?;
    let context = signature.context(id)?;
    let keep = |named: Named| match named {
        Named::Lowest => true,
        Named::At(level) => context.inner.binary_search(&level).is_err(),
    };
    let made = Rc::new(project(&block.edges, keep).unwrap_or_default());
    kernel.levels.projected.insert(id, Rc::clone(&made));
    Some(made)
}

/// Puts on the nodes of each mention the check of `id` made of a member of
/// another block the constraints of that block (`lang.md` 1.4): those on
/// the levels the mention writes, and those on each inner level read at
/// its mark, with every inner level read nowhere at that mark read
/// through. Elimination of those is exact for constraints `x + k <= y`, so
/// the order the inner levels were read in changes nothing.
///
/// # Cost
///
/// For each mention at nodes no earlier one had, one constraint for each
/// constraint its member's [`projected`] gives; for each inner level read
/// at a mark, a walk of the block's constraints from it through the inner
/// levels read nowhere.
fn expand<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) {
    let signature = kernel.signature;
    let here = signature.context_id(id).map(|c| signature.block_of(c));
    let mentions = kernel.levels.mentions.remove(&id).unwrap_or_default();
    // The term that made each mark: what is read at it stands there.
    let mut made_at: BTreeMap<Level, Origin> = BTreeMap::new();
    for mention in &mentions {
        let mark = signature
            .context(mention.context)
            .and_then(|context| context.mark);
        if let Some(&(_, node)) =
            mark.and_then(|mark| mention.own.iter().find(|(level, _)| *level == mark))
        {
            let slot = made_at.entry(node).or_insert(mention.origin);
            if slot.is_checker() {
                *slot = mention.origin;
            }
        }
    }
    // Two mentions at the same nodes ask the same constraints: the first,
    // whose origin a cycle shows, stands for both.
    let mut expanded: crate::fx::FxSet<(ContextId, Vec<(LevelId, Level)>)> =
        crate::fx::FxSet::default();
    for mention in mentions {
        // A mention inside its block stands at the block's own levels,
        // whose constraints are what this check derives.
        if Some(signature.block_of(mention.context)) == here
            || !expanded.insert((mention.context, mention.own.clone()))
        {
            continue;
        }
        let Some(edges) = projected(kernel, mention.context) else {
            continue;
        };
        let own = |level: LevelId| {
            mention
                .own
                .binary_search_by_key(&level, |&(at, _)| at)
                .ok()
                .and_then(|at| mention.own.get(at))
                .map(|&(_, node)| node)
        };
        for edge in edges.iter() {
            let lower = kernel.levels.node_of(edge.from, &own, None);
            let upper = kernel.levels.node_of(edge.to, &own, None);
            kernel
                .levels
                .steps(lower, upper, edge.steps, id, mention.origin);
        }
    }
    // The levels of another block read at no instance stand at one instance
    // of it: its constraints, read onto the levels read.
    let standing = kernel
        .levels
        .standing_blocks
        .remove(&id)
        .unwrap_or_default();
    for block_id in standing {
        let Some(block) = kernel.levels.blocks.get(&block_id).cloned() else {
            continue;
        };
        let read: BTreeMap<LevelId, Level> = kernel
            .levels
            .standing
            .range((id, LevelId::new(0))..)
            .take_while(|((global, _), _)| *global == id)
            .filter(|((_, level), _)| kernel.levels.owned.get(level) == Some(&block_id))
            .map(|(&(_, level), &node)| (level, node))
            .collect();
        let owned = &kernel.levels.owned;
        let keep = |named: Named| match named {
            Named::Lowest => true,
            Named::At(level) => read.contains_key(&level) || owned.get(&level) != Some(&block_id),
        };
        let edges = project(&block.edges, keep).unwrap_or_default();
        let own = |level: LevelId| read.get(&level).copied();
        for edge in edges {
            let lower = kernel.levels.node_of(edge.from, &own, None);
            let upper = kernel.levels.node_of(edge.to, &own, None);
            kernel
                .levels
                .steps(lower, upper, edge.steps, id, Origin::CHECKER);
        }
    }
    let marks = kernel.levels.marks.remove(&id).unwrap_or_default();
    for mark in marks {
        let Some(marked) = kernel.levels.marked.get(&mark).cloned() else {
            continue;
        };
        let block_id = signature.block_of(marked.context);
        if Some(block_id) == here {
            continue;
        }
        let (Some(block), Some(context)) = (
            kernel.levels.blocks.get(&block_id).cloned(),
            signature.context(marked.context),
        ) else {
            continue;
        };
        let read: Vec<(LevelId, Level)> = kernel
            .levels
            .inner_nodes
            .range((mark, LevelId::new(0))..)
            .take_while(|((at, _), _)| *at == mark)
            .map(|(&(_, level), &node)| (level, node))
            .collect();
        let own = |level: LevelId| marked.own.get(&level).copied();
        let origin = match made_at.get(&mark) {
            Some(origin) if !origin.is_checker() => *origin,
            _ => marked.origin,
        };
        for &(level, node) in &read {
            for up in [true, false] {
                let ends = walk(&block, context, &read, level, up);
                for (other, steps) in ends {
                    let at = kernel.levels.node_of(other, &own, Some(mark));
                    match up {
                        true => kernel.levels.steps(node, at, steps, id, origin),
                        false => kernel.levels.steps(at, node, steps, id, origin),
                    }
                }
            }
        }
    }
}

/// The ends of the constraints of `block` from the inner level `level` of
/// the member of `context`, upward where `up` holds and downward
/// otherwise, read through each inner level not in `read`: each end with
/// the most steps to it.
///
/// # Cost
///
/// A walk of the constraints from `level`, each inner level entered once
/// for each time the steps to it grow, no further than the block's bound.
fn walk(
    block: &Block,
    context: &LevelContext,
    read: &[(LevelId, Level)],
    level: LevelId,
    up: bool,
) -> BTreeMap<Named, u32> {
    let unread = |other: LevelId| {
        context.inner.binary_search(&other).is_ok()
            && read.binary_search_by_key(&other, |&(at, _)| at).is_err()
    };
    let mut ends: BTreeMap<Named, u32> = BTreeMap::new();
    let mut passed: BTreeMap<LevelId, u32> = BTreeMap::new();
    let mut todo: Vec<(LevelId, u32)> = vec![(level, 0)];
    while let Some((at, so_far)) = todo.pop() {
        for &(other, steps, smaller) in block.around.get(&at).map(Vec::as_slice).unwrap_or(&[]) {
            if smaller != up {
                continue;
            }
            let total = so_far.saturating_add(steps);
            match other {
                Named::At(other) if other == level => {}
                Named::At(other) if unread(other) => {
                    if total <= block.bound && passed.get(&other).is_none_or(|&was| was < total) {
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
    ends
}

/// Checks the levels of the global `id` (`docs/compiler.md` 3.5): the shape
/// and the variances of the context of its block, then the constraints its
/// check needed, with those of the blocks it mentions put on their
/// instances, read through the nodes no term names. Each level they name
/// must be a level of the block, of the program or the lowest one. What
/// they say is kept for the block, and checked with the rest of it at
/// [`end_block`]. A global with no context stands at levels of the
/// program: what its check needed joins the constraints of the program, as
/// a monomorphic universe constraint does in Rocq.
///
/// # Errors
///
/// `Why::Universe` where the check needed a cycle that goes up a level;
/// `Why::Instance` where a level belongs to another block.
///
/// # Cost
///
/// [`check_shape`] once for each context, one [`expand`], and one
/// [`read_through`] of the constraints the check of `id` recorded.
///
/// # Called by
///
/// [`crate::Checking::module`].
pub fn check_global<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    let context = kernel.signature.context_id(id);
    if let Some(context) = context {
        check_shape(kernel, context, id)?;
        check_variance(kernel, context, id)?;
    }
    expand(kernel, id);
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
    let signature = kernel.signature;
    let declared = context.and_then(|context| signature.context(context));
    let graph = &kernel.levels;
    // A level the block names only inside a proof is one the check may
    // choose: it is read through, as a level no term names (`lang.md` 1.5).
    let held: &[LevelId] = declared.map_or(&[], |context| context.held.as_slice());
    let named = |node: Level| {
        graph.named(node)
            && graph
                .core
                .get(&node)
                .is_none_or(|level| held.binary_search(level).is_err())
    };
    let needed = read_through(&mine, named).map_err(|_| {
        let cycle = cycle_of(&mine).unwrap_or_default();
        universe(id, &cycle)
    })?;
    let ours = |level: LevelId| {
        declared.is_some_and(|context| {
            context.place(level).is_some() || context.inner.binary_search(&level).is_ok()
        })
    };
    let mut edges: Vec<Edge> = Vec::with_capacity(needed.len());
    for (from, to, steps, first) in needed {
        let point = |node: Option<Level>| -> Option<Named> {
            let Some(node) = node else {
                return Some(Named::Lowest);
            };
            match graph.core_of(node) {
                None => Some(Named::Lowest),
                Some(level) if ours(level) || !graph.owned.contains_key(&level) => {
                    Some(Named::At(level))
                }
                Some(_) => None,
            }
        };
        let (Some(from_p), Some(to_p)) = (point(from), point(Some(to))) else {
            return Err(Refusal {
                origin: first.origin,
                global: id,
                why: Why::Instance,
                error: None,
            });
        };
        let (from, to) = (from_p, to_p);
        if from == to && steps == 0 {
            continue;
        }
        edges.push(Edge {
            from,
            to,
            steps,
            global: id,
            origin: first.origin,
        });
    }
    let block = context.map(|context| signature.block_of(context));
    let owned = &kernel.levels.owned;
    let in_block = |named: Named| match (named, block) {
        (Named::At(level), Some(block)) => owned.get(&level) == Some(&block),
        _ => false,
    };
    for &edge in &edges {
        match (block, in_block(edge.from) || in_block(edge.to)) {
            (Some(block), true) => {
                add_edge(kernel.levels.building.entry(block).or_default(), edge);
            }
            _ => {
                let moved = add_edge(&mut kernel.levels.program, edge);
                kernel.levels.program_moved |= moved;
            }
        }
    }
    kernel.levels.derived.insert(id, edges);
    // The program's edges had no cycle when they were last searched: only a
    // change can make one.
    if kernel.levels.program_moved {
        kernel.levels.program_moved = false;
        if let Some(cycle) = program_cycle(&kernel.levels) {
            return Err(universe(id, &cycle));
        }
    }
    Ok(())
}

/// The last global of `globals` of each block, by global: the block whose
/// constraints are complete once its check ends.
///
/// # Cost
///
/// A lookup of the context of each global, and a map of the blocks.
pub fn last_members(signature: &Signature, globals: &[GlobalId]) -> BTreeMap<GlobalId, ContextId> {
    let mut last: BTreeMap<ContextId, GlobalId> = BTreeMap::new();
    for &global in globals {
        if let Some(context) = signature.context_id(global) {
            last.insert(signature.block_of(context), global);
        }
    }
    last.into_iter()
        .map(|(block, global)| (global, block))
        .collect()
}

/// Ends the check of the block `block`, once each of its members given was
/// checked, `at` last (`lang.md` 1.4): the constraints its members' checks
/// derived, with those of the program, must go up a level around no
/// cycle. They are then its constraints, which a later mention puts on its
/// instance, and what they say of the levels of the program, read through
/// the block's own, holds for the whole program.
///
/// # Errors
///
/// `Why::Universe` at `at`, with the steps of the cycle.
///
/// # Cost
///
/// One [`cycle_of`] over the block's constraints and the program's, and
/// one [`project`] of the block's onto the levels of the program.
///
/// # Called by
///
/// [`crate::Checking::module`].
pub fn end_block<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    block: ContextId,
    at: GlobalId,
) -> Result<(), Refusal> {
    let graph = &mut kernel.levels;
    let edges: Vec<Edge> = graph
        .building
        .remove(&block)
        .map(|edges| edges.into_values().collect())
        .unwrap_or_default();
    let owned = &graph.owned;
    let ours = |level: LevelId| owned.get(&level) == Some(&block);
    let made = Rc::new(Block::of(edges, ours));
    graph.blocks.insert(block, Rc::clone(&made));
    if made.edges.is_empty() {
        return Ok(());
    }
    let all: Vec<Edge> = made
        .edges
        .iter()
        .chain(graph.program.values())
        .copied()
        .collect();
    if let Some(cycle) = named_cycle(&all) {
        // The steps the checks of the block took, where the cycle is among
        // them, rather than the constraints read through them.
        let signature = kernel.signature;
        let graph = &kernel.levels;
        let mut raw: Vec<Constraint> = graph
            .by_global
            .iter()
            .filter(|(global, _)| {
                signature
                    .context_id(**global)
                    .is_some_and(|context| signature.block_of(context) == block)
            })
            .flat_map(|(_, places)| places.iter())
            .filter_map(|&place| graph.constraints.get(place as usize).copied())
            .collect();
        if let Some(bottom) = graph.bottom {
            let nodes: BTreeSet<Level> = raw.iter().flat_map(|c| [c.lower, c.upper]).collect();
            raw.extend(nodes.into_iter().map(|node| Constraint {
                lower: bottom,
                upper: node,
                steps: 0,
                global: at,
                origin: Origin::CHECKER,
            }));
        }
        let steps = cycle_of(&raw).unwrap_or(cycle);
        return Err(universe(at, &steps));
    }
    let keep = |named: Named| match named {
        Named::Lowest => true,
        Named::At(level) => !ours(level),
    };
    let onto_program = project(&made.edges, keep).unwrap_or_default();
    for edge in onto_program {
        graph.program_moved |= add_edge(&mut graph.program, edge);
    }
    Ok(())
}

/// The check of the levels of the whole program, once every module is
/// checked: the constraints the checks derived between levels of the
/// program go up a level around no cycle (`lang.md` 1.4). The refusal
/// stands at `last`.
///
/// # Cost
///
/// One [`cycle_of`] over the constraints of the program.
///
/// # Called by
///
/// [`crate::Checking::finish`].
pub fn check_program<S: Terms>(kernel: &mut Kernel<'_, S>, last: GlobalId) -> Result<(), Refusal> {
    match program_cycle(&kernel.levels) {
        None => Ok(()),
        Some(cycle) => Err(universe(last, &cycle)),
    }
}

/// A cycle of the constraints of the program that goes up a level, where
/// one does.
fn program_cycle(graph: &Graph) -> Option<Vec<Constraint>> {
    let edges: Vec<Edge> = graph.program.values().copied().collect();
    named_cycle(&edges)
}

/// The refusal of the levels of `global`, which go up a level around
/// `cycle` (LUS2006, `lang.md` 1.4): the writer's error, shown at the step
/// of the cycle the source wrote last, with each step the source wrote.
fn universe(global: GlobalId, cycle: &[Constraint]) -> Refusal {
    let origin = cycle
        .iter()
        .map(|step| step.origin)
        .filter(|origin| !origin.is_checker())
        .max_by_key(|origin| origin.0)
        .unwrap_or(Origin::CHECKER);
    let mut error = CheckError::new(origin, CheckCode::UniverseCycle);
    let mut named: BTreeSet<GlobalId> = BTreeSet::new();
    for step in cycle {
        if named.insert(step.global) {
            error.data.push(("definition", Datum::Global(step.global)));
        }
        if !step.origin.is_checker() {
            let says = match step.steps {
                0 => "needs a level at least this high",
                _ => "needs a level above this one",
            };
            error.related.push((step.origin, says));
        }
    }
    Refusal {
        origin,
        global,
        why: Why::Universe,
        error: Some(Box::new(error)),
    }
}

/// The derived constraints `edges` as constraints between nodes, one node
/// for each level they name and one for the lowest level, below every
/// other: the nodes and the constraints.
fn as_nodes(edges: &[Edge]) -> (Vec<Named>, Vec<Constraint>) {
    let mut names: Vec<Named> = vec![Named::Lowest];
    let mut index: BTreeMap<Named, Level> = BTreeMap::new();
    index.insert(Named::Lowest, Level(0));
    let mut node = |named: Named| {
        let next = Level(count(names.len()));
        *index.entry(named).or_insert_with(|| {
            names.push(named);
            next
        })
    };
    let constraints = edges
        .iter()
        .map(|edge| Constraint {
            lower: node(edge.from),
            upper: node(edge.to),
            steps: edge.steps,
            global: edge.global,
            origin: edge.origin,
        })
        .collect();
    (names, constraints)
}

/// A cycle of `edges` that goes up a level, the lowest level below every
/// level, where one does: a level at most the lowest one with a step into
/// it is one (`lang.md` 1.4).
///
/// # Cost
///
/// As [`cycle_of`], with one constraint more for each level.
fn named_cycle(edges: &[Edge]) -> Option<Vec<Constraint>> {
    let (names, mut constraints) = as_nodes(edges);
    let lowest = Level(0);
    for at in 1..names.len() {
        constraints.push(Constraint {
            lower: lowest,
            upper: Level(count(at)),
            steps: 0,
            global: GlobalId::new(0),
            origin: Origin::CHECKER,
        });
    }
    cycle_of(&constraints)
}

/// The constraints `edges` read onto the levels `keep` holds, through the
/// others: [`read_through`] of them. Exact for constraints `x + k <= y`.
///
/// # Errors
///
/// The constraint that goes up a level inside a cycle, where one does.
///
/// # Cost
///
/// One [`read_through`] of the edges.
fn project(edges: &[Edge], keep: impl Fn(Named) -> bool) -> Result<Vec<Edge>, Constraint> {
    let (names, constraints) = as_nodes(edges);
    let name = |node: Level| names.get(node.0 as usize).copied().unwrap_or(Named::Lowest);
    let needed = read_through(&constraints, |node| keep(name(node)))?;
    Ok(needed
        .into_iter()
        .map(|(from, to, steps, first)| Edge {
            from: from.map_or(Named::Lowest, name),
            to: name(to),
            steps,
            global: first.global,
            origin: first.origin,
        })
        .filter(|edge| edge.from != edge.to || edge.steps > 0)
        .collect())
}

/// A cycle of `constraints` that goes up a level, where one does: each step
/// in order, the last back to the first. Of such cycles it gives one whose
/// steps the source wrote where it can: the step that goes up a level is
/// one the source wrote where one is, and the way back is the one with the
/// fewest steps the checker made, then the fewest steps.
///
/// # Cost
///
/// One [`strong_components`] over the constraints, and one search for a
/// shortest way inside the component of the step that goes up a level:
/// its constraints times the logarithm of its nodes.
fn cycle_of(constraints: &[Constraint]) -> Option<Vec<Constraint>> {
    let mut index: BTreeMap<Level, u32> = BTreeMap::new();
    for constraint in constraints {
        for node in [constraint.lower, constraint.upper] {
            let next = count(index.len());
            index.entry(node).or_insert(next);
        }
    }
    let at = |node: Level| index.get(&node).copied().unwrap_or(0) as usize;
    let mut successors: Vec<Vec<u32>> = vec![Vec::new(); index.len()];
    let mut out: Vec<Vec<&Constraint>> = vec![Vec::new(); index.len()];
    for constraint in constraints {
        if let Some(slot) = successors.get_mut(at(constraint.lower)) {
            slot.push(count(at(constraint.upper)));
        }
        if let Some(slot) = out.get_mut(at(constraint.lower)) {
            slot.push(constraint);
        }
    }
    let component = strong_components(&successors);
    let comp = |node: Level| component.get(at(node)).copied();
    let going_up = |c: &&Constraint| c.steps > 0 && comp(c.lower) == comp(c.upper);
    let first = constraints
        .iter()
        .filter(going_up)
        .find(|c| !c.origin.is_checker())
        .or_else(|| constraints.iter().find(going_up))?;
    // The way back from the upper end of `first` to its lower end, inside
    // their component: a step the checker made costs more than any number
    // of steps the source wrote.
    let cost = |c: &Constraint| -> u64 {
        match c.origin.is_checker() {
            true => 1 << 20,
            false => 1,
        }
    };
    let mut best: BTreeMap<Level, (u64, Option<&Constraint>)> = BTreeMap::new();
    let mut todo = std::collections::BinaryHeap::new();
    best.insert(first.upper, (0, None));
    todo.push(std::cmp::Reverse((0u64, first.upper)));
    while let Some(std::cmp::Reverse((so_far, node))) = todo.pop() {
        if best.get(&node).is_some_and(|&(known, _)| known < so_far) {
            continue;
        }
        if node == first.lower {
            break;
        }
        for &step in out.get(at(node)).map(Vec::as_slice).unwrap_or(&[]) {
            if comp(step.upper) != comp(first.lower) {
                continue;
            }
            let total = so_far.saturating_add(cost(step));
            if best
                .get(&step.upper)
                .is_none_or(|&(known, _)| total < known)
            {
                best.insert(step.upper, (total, Some(step)));
                todo.push(std::cmp::Reverse((total, step.upper)));
            }
        }
    }
    let mut back = Vec::new();
    let mut node = first.lower;
    while node != first.upper {
        let Some(&(_, Some(step))) = best.get(&node) else {
            break;
        };
        back.push(*step);
        node = step.lower;
    }
    back.reverse();
    let mut steps = vec![*first];
    steps.extend(back);
    Some(steps)
}

/// Of two constraints of one path, the one that tells the writer more where
/// the path closes a cycle: one the source wrote that goes up a level, then
/// one the source wrote, then one that goes up a level, the first at a tie.
fn telling(one: Constraint, other: Constraint) -> Constraint {
    let rank = |c: &Constraint| (!c.origin.is_checker(), c.steps > 0);
    match rank(&other) > rank(&one) {
        true => other,
        false => one,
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
    // most steps on the way, and the constraint on the way that tells the most ([`telling`]).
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
                        for (&to, &(steps, rest)) in reach.get(target).into_iter().flatten() {
                            add(to, edge.steps.saturating_add(steps), telling(*edge, rest));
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
/// [`read_through`], `crate::level::cycle_of`, `crate::positivity::cycle_of`,
/// `crate::expansion::check_expansion`, [`crate::ending::Cycles::of`].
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
