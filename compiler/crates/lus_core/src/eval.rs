//! Evaluation: a term and an environment give a value.
//!
//! Every function here counts how deep it has gone and answers
//! `CoreError::TooDeep` past `MAX_DEPTH`, so a program that loops gives an
//! error and never a crash. The public entry points start the count at zero;
//! the `_at` ones take the count from a caller that is already counting, which
//! is what conversion and quoting do.
//!
//! `Cx` owns the store, the signature and the metavariables. Quoting writes
//! new terms, so it takes `&mutable Cx`, and everything here takes `&Cx`: the
//! borrow checker then says, with no interior mutability and no way to panic,
//! that evaluation reads and quoting alone writes.

use std::cell::{Cell, RefCell};
use std::num::NonZeroU32;
use std::rc::Rc;

use crate::count;
use crate::integer::literal_of;
use crate::meta::MetaStore;
use crate::nat::{self, BigUint};
use crate::region::{Region, Thin};
use crate::value::{ApValue, Args, CastValue, Closure, Elim, Env, FormValue, Head, Lazy, Spine};
use crate::value::{Levels, UnfoldHead, Value, Work};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::float::{FloatOp, Precision};
use lus_term::ids::TypeConId;
use lus_term::ids::{CtorId, DecidedId, FixId, GlobalId, Lvl, Mark, MatchId, MetaId, Name};
use lus_term::ids::{IdMap, Ix, LevelId, TelescopeId, TermId};
use lus_term::integer::{IntegerType, Named, Operation, Width};
use lus_term::library::{Found, Known};
use lus_term::signature::{Builtins, Computed, Signature};
use lus_term::store::TermStore;
use lus_term::term::{FixKind, Form, MatchData, Range, Role, Term};
use lus_term::term::{Unfold, Written};

/// A variable that a `match` gave a definition.
#[derive(Clone)]
struct Def<'r> {
    level: Lvl,
    value: Value<'r>,
    /// The number this definition was pushed with. No two pushes of a run
    /// share one, so it tells this definition from another at the same place.
    number: u64,
    /// For a binding glued to its value, the address of that value's cell:
    /// the glue reads this definition and no other. A glued value can
    /// outlive its binding, and its level then names another variable.
    glue: Option<usize>,
    /// For a binding a branch defines as its constructor, the value it was
    /// bound to, which computes to no constructor, in weak head normal form.
    bound: Option<Value<'r>>,
    /// Whether the checker knows it ahead of a `match` that teaches it: the
    /// index unification of that `match` does not read it, so that its
    /// trace is one the kernel replays (`lang.md` 2.6).
    ahead: bool,
}

/// What a cached value rests on: one local definition, by its place on the
/// stack and the number it was pushed with. The stack cannot change
/// below a place without changing what is at that place, so this pair stands
/// for every definition that was in force.
///
/// A glued value keeps the stamp its value rests on beside the value, so the
/// stamp is twelve bytes and its `Option` too: the place is kept plus one, and
/// the number in two halves, at the alignment of a `u32`. The low half comes
/// first in memory, so on a little-endian machine the two read back as one
/// load of eight bytes. Stamps are only ever compared for equality.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct DefStamp {
    /// The place on the stack, plus one.
    position: NonZeroU32,
    /// The low half of the number.
    low: u32,
    /// The high half of the number.
    high: u32,
}

impl DefStamp {
    /// The stamp of the definition at `position` of the stack, pushed with
    /// `number`. The stack never holds `u32::MAX` definitions, so the place
    /// plus one does not overflow.
    fn new(position: u32, number: u64) -> DefStamp {
        DefStamp {
            position: NonZeroU32::new(position.saturating_add(1)).unwrap_or(NonZeroU32::MAX),
            low: number as u32,
            high: (number >> 32) as u32,
        }
    }

    /// The place on the stack.
    fn position(self) -> u32 {
        self.position.get() - 1
    }

    /// The number the definition was pushed with.
    fn number(self) -> u64 {
        u64::from(self.high) << 32 | u64::from(self.low)
    }
}

/// The place as it is kept and the number whole.
impl std::fmt::Debug for DefStamp {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("DefStamp")
            .field("position", &self.position)
            .field("number", &self.number())
            .finish()
    }
}

/// The work the decisions of holes did, counted so that `--timings` reads a
/// change to the checker as fewer of something. Cells, so a decision counts
/// through `&Cx`.
#[derive(Default)]
pub struct Decisions {
    /// Holes decided at the end of a definition, each try of one.
    pub holes_at_end: Cell<u64>,
    /// Hypotheses read into a problem of arithmetic (`lang.md` 3.1).
    pub hypotheses_read: Cell<u64>,
    /// Atoms of such a problem compared by conversion, to find whether one
    /// was named before.
    pub atoms_compared: Cell<u64>,
    /// Goals read again under every hypothesis in scope, after the
    /// hypotheses their atoms reach did not decide them.
    pub whole_scopes: Cell<u64>,
    /// Problems of 3.1 searched (`lang.md` 3.1).
    pub problems_searched: Cell<u64>,
    /// Problems of 3.1 answered by an earlier search of the same problem.
    pub problems_remembered: Cell<u64>,
}

impl Decisions {
    /// Adds one to a count.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn one(count: &Cell<u64>) {
        count.set(count.get().saturating_add(1));
    }
}

/// The value each name stands for, by the level of its variable and by
/// the identity of the value (`lang.md` 4.2), in every state the names
/// were in. Each name given and each name taken back is one node over the
/// state before it, and a node is never changed, so a state is the node it
/// ends at and a saved state is a number. The two tables are those of the
/// state `at`; going to another state takes back the nodes from `at` to
/// the state both come from and gives the nodes from there to the other.
/// The values are kept, so an identity is never that of another value
/// while it is here. The tables of the state last left for the state with
/// no name, or for one parked so, are kept aside, and going back to it puts
/// them back whole: a decision puts every name aside and back.
#[derive(Clone, Default)]
pub struct Names<'r> {
    nodes: Vec<NameNode<'r>>,
    at: Option<u32>,
    by_level: Vec<Option<u32>>,
    by_identity: IdMap<crate::value::Identity, Lvl>,
    parked: Option<Box<Parked>>,
}

/// The two tables of one state of [`Names`], kept aside.
#[derive(Clone)]
struct Parked {
    at: Option<u32>,
    by_level: Vec<Option<u32>>,
    by_identity: IdMap<crate::value::Identity, Lvl>,
}

/// A name given to the variable at `level`, or taken back where `value` is
/// `None`, over the state `parent`, which is `depth - 1` nodes long. `before`
/// is the node of that variable in force in `parent`.
#[derive(Clone)]
struct NameNode<'r> {
    level: Lvl,
    value: Option<Value<'r>>,
    parent: Option<u32>,
    depth: u32,
    before: Option<u32>,
}

impl<'r> Names<'r> {
    /// The node of the name in force for the variable at `level`.
    fn in_force(&self, level: Lvl) -> Option<u32> {
        *self.by_level.get(level.0 as usize)?
    }

    /// The value of a node, when it gives one.
    fn value(&self, node: Option<u32>) -> Option<&Value<'r>> {
        self.nodes.get(node? as usize)?.value.as_ref()
    }

    /// The first level past every name in force.
    ///
    /// # Cost
    ///
    /// Linear in the levels past the last name in force that the table has
    /// held.
    ///
    /// # Called by
    ///
    /// [`Cx::past_defs`].
    fn past(&self) -> u32 {
        self.by_level
            .iter()
            .rposition(Option::is_some)
            .map_or(0, |at| {
                u32::try_from(at.saturating_add(1)).unwrap_or(u32::MAX)
            })
    }

    /// How many nodes a state is long.
    fn depth(&self, state: Option<u32>) -> u32 {
        state
            .and_then(|node| self.nodes.get(node as usize))
            .map_or(0, |node| node.depth)
    }

    /// Makes the variable at `level` stand for the value of `node`, or for
    /// nothing, in the two tables.
    ///
    /// # Cost
    ///
    /// Constant (amortised): two hashes of identities and one slot.
    ///
    /// # Called by
    ///
    /// [`Names::push`], [`Names::go_to`].
    fn put(&mut self, level: Lvl, node: Option<u32>) {
        let at = level.0 as usize;
        if let Some(identity) = self.value(self.in_force(level)).and_then(Value::identity)
            && self.by_identity.get(&identity) == Some(&level)
        {
            self.by_identity.remove(&identity);
        }
        if self.by_level.len() <= at {
            self.by_level.resize(at + 1, None);
        }
        if let Some(slot) = self.by_level.get_mut(at) {
            *slot = node.filter(|node| {
                self.nodes
                    .get(*node as usize)
                    .is_some_and(|n| n.value.is_some())
            });
        }
        if let Some(identity) = self.value(self.in_force(level)).and_then(Value::identity) {
            self.by_identity.insert(identity, level);
        }
    }

    /// Adds a node over the state `at` and goes to it.
    ///
    /// # Cost
    ///
    /// Constant (amortised).
    ///
    /// # Called by
    ///
    /// [`Cx::set_name`], [`Cx::drop_names_from`].
    fn push(&mut self, level: Lvl, value: Option<Value<'r>>) {
        let node = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        let before = self.in_force(level);
        self.nodes.push(NameNode {
            level,
            value,
            parent: self.at,
            depth: self.depth(self.at).saturating_add(1),
            before,
        });
        self.put(level, Some(node));
        self.at = Some(node);
    }

    /// Goes to `state`: takes back each node from `at` to the state both
    /// come from, then gives each node from there to `state`. The state with
    /// no name has empty tables, so going there parks the tables of `at`
    /// instead; going to the state parked puts its tables back, and parks
    /// those of `at`.
    ///
    /// # Cost
    ///
    /// Constant to the state with no name and to the one parked. Otherwise
    /// one [`Names::put`] for each node between the two states and the one
    /// both come from.
    ///
    /// # Invariants
    ///
    /// The two tables are those of `state` after it, as giving its nodes in
    /// order from the empty state would make them, and the parked ones are
    /// those of the state they were parked from. A node is never changed, so
    /// the tables of a state stay its tables.
    ///
    /// # Called by
    ///
    /// [`Cx::swap_defs`].
    fn go_to(&mut self, state: Option<u32>) {
        if state == self.at {
            return;
        }
        if state.is_none()
            || self
                .parked
                .as_ref()
                .is_some_and(|parked| parked.at == state)
        {
            let here = Box::new(Parked {
                at: self.at,
                by_level: std::mem::take(&mut self.by_level),
                by_identity: std::mem::take(&mut self.by_identity),
            });
            match self
                .parked
                .replace(here)
                .filter(|parked| parked.at == state)
            {
                Some(parked) => {
                    self.by_level = parked.by_level;
                    self.by_identity = parked.by_identity;
                }
                None => {
                    self.by_level.clear();
                    self.by_identity.clear();
                }
            }
            self.at = state;
            return;
        }
        let mut from = self.at;
        let mut to = state;
        let mut given = Vec::new();
        while from != to {
            if self.depth(from) >= self.depth(to) {
                let Some(node) = from.and_then(|node| self.nodes.get(node as usize)) else {
                    break;
                };
                let (level, before, parent) = (node.level, node.before, node.parent);
                self.put(level, before);
                from = parent;
            } else {
                let Some(node) = to.and_then(|node| self.nodes.get(node as usize)) else {
                    break;
                };
                given.push(to);
                to = node.parent;
            }
        }
        for node in given.into_iter().rev() {
            if let Some(level) = node
                .and_then(|node| self.nodes.get(node as usize))
                .map(|n| n.level)
            {
                self.put(level, node);
            }
        }
        self.at = state;
    }
}

/// The local definitions that were in force at one moment. An
/// equation that waits keeps one, because its two values mean what they mean
/// under these definitions and under no others.
///
/// # Invariants
///
/// `defs` is a stack as it stood: outermost first, each with the number it
/// was pushed with, and no two numbers equal. [`Cx::swap_defs`] puts it back
/// whole, so a [`DefStamp`] still names one stack only.
#[derive(Clone, Default)]
pub struct SavedDefs<'r> {
    defs: Vec<Def<'r>>,
    /// The state of the names in force with them: a scope that is left and
    /// entered again has its names back, and a level a later local takes
    /// has none.
    names: Option<u32>,
}

impl<'r> SavedDefs<'r> {
    /// How many definitions it holds.
    pub fn len(&self) -> u32 {
        count(self.defs.len())
    }

    /// True when it holds none.
    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }

    /// True when every definition of this one is in `other`, at the same
    /// place: what held here still holds there, and `other` may know more. A
    /// definition is told by the number it was pushed with, so two pushes of
    /// one value are two definitions.
    ///
    /// # Cost
    ///
    /// Linear in the smaller of the two stacks: one comparison of numbers per
    /// definition, and no value is read.
    pub fn is_prefix_of(&self, other: &SavedDefs<'r>) -> bool {
        self.defs.len() <= other.defs.len()
            && self
                .defs
                .iter()
                .zip(other.defs.iter())
                .all(|(mine, theirs)| mine.number == theirs.number)
    }
}

/// What the shared values of the globals were computed under.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Stands {
    rewrites: u64,
    changes: u64,
    layout_cuts: u64,
}

/// The shared values of the globals, by the index of the global, each with
/// the body it unfolds.
#[derive(Default)]
struct Globals<'r> {
    stands: Stands,
    values: Vec<Option<(TermId, Lazy<'r>)>>,
    /// The cell of each global read at an instance, by the global and the
    /// levels of the instance: a mention evaluated again at the same levels
    /// reads the body it read (`lang.md` 1.4).
    instanced: IdMap<(GlobalId, Vec<LevelId>), (TermId, Lazy<'r>)>,
}

/// The layouts of types computed so far, by the shape of the type, each
/// standing while what the globals' values stand on stands.
#[derive(Default)]
struct Layouts<'r> {
    stands: Stands,
    values: IdMap<Vec<crate::layout::Piece>, Kept<'r>>,
    /// The shape of each forced type laid out, by its identity and the
    /// local definitions in force: a type of one identity is one value of
    /// the region, whose arguments force the same under the same
    /// definitions, so its shape is found without a walk.
    shapes: IdMap<ShapeKey, Vec<crate::layout::Piece>>,
}

/// What a shape is kept under: the identity of the forced type, the level
/// past the local definitions, and the innermost definition in force.
pub(crate) type ShapeKey = (crate::value::Identity, u32, Option<DefStamp>);

/// One layout kept.
struct Kept<'r> {
    /// The layout, or `None` where it is stuck.
    found: Option<crate::layout::Laid>,
    /// The type, held so that what its shape names by address is not freed
    /// and its address given to another.
    _ty: Value<'r>,
    /// The formers its layout read.
    read: Rc<[TypeConId]>,
    /// What finding the layout read, which a later finding notes again.
    reads: lus_term::read_set::Kept,
}

/// The name of the table each global is, by the global.
#[derive(Default)]
struct Knowns {
    version: Option<u32>,
    by_global: Vec<Option<Known>>,
    /// The rule of [`builtin_call`] about each global, by the global.
    ruled: Vec<Option<Rule>>,
}

/// What evaluation reads: the terms, the top level, the metavariables, and the
/// local definitions a `match` is in the middle of.
///
/// # Invariants
///
/// `defs` is a stack, and `next_number` only goes up, so a [`DefStamp`] names
/// one definition at one place for good. `globals`, `quoted` and `apart` are
/// memo tables: `globals` is emptied when the store is rewritten, the metas
/// change or a layout is cut short ([`Cx::global_work`]), and all three are
/// emptied by [`Cx::signature_mut`], since the signature is what they were
/// computed from. The counters `forces`, `def_reads` and `def_asks` and the
/// budget `work` are cells, so evaluation counts through `&Cx` and a read of
/// a definition is a write the type does not show.
///
/// Every value it makes lives in `region`, the region of the definition being
/// checked. [`Cx::rebrand`] moves what outlasts a definition into a context
/// over the next region and leaves the values behind.
pub struct Cx<'r> {
    /// Where the values are made.
    region: &'r Region,
    /// The type of each variable of the scope a comparison runs in, by
    /// level, while one that knows them runs: conversion reads a variable's
    /// type to skip a proof and to take a value of a type of no field as its
    /// one value (`lang.md` 1.5). `None` outside [`Cx::with_scope_types`].
    scope_types: Option<Rc<Vec<Value<'r>>>>,
    /// The rule of computation whose pairs with the definitions are being
    /// checked: it holds there, at the smaller instances its pairs compute
    /// to, and nowhere else (`lang.md` 1.5).
    rule_checked: Option<lus_term::rewrite::Rule>,
    /// The global whose type or body is checked, where it has one yet: a
    /// rule computes only in a definition declared after its lemma
    /// (`lang.md` 1.5). `None` is a definition that gets its global when it
    /// ends, above every global there is, or no definition.
    defining: Option<GlobalId>,
    store: TermStore,
    signature: Signature,
    metas: MetaStore<'r>,
    defs: Vec<Def<'r>>,
    /// The value each variable is a name for, in every state the saved
    /// definitions keep.
    names: Names<'r>,
    /// How many runs of [`Cx::with_names`] are open.
    names_on: Cell<u32>,
    /// The name not written while its own definition is: a definition is
    /// written over the names before it, never with itself.
    hidden: Cell<Option<Lvl>>,
    /// How many runs of [`Cx::without_names`] are open. While one is, no
    /// value is written as a name.
    names_off: Cell<u32>,
    /// How many runs of [`Cx::printing`] are open. While one is, a quote
    /// writes a call whose rule waits as what the rule gives.
    printing: Cell<u32>,
    /// How many glued values were unfolded. It is a count and not a borrow, so
    /// a `Content` keeps `eval` on a shared reference.
    forces: Cell<u64>,
    /// How many local definitions were read. A `Lazy` watches it to learn
    /// whether its value rests on one.
    def_reads: Cell<u64>,
    /// How many times the stack of local definitions was looked at, found
    /// or not. What was computed while it stayed the same holds under any
    /// definitions.
    def_asks: Cell<u64>,
    /// How many calls may still be applied before the evaluation is cut
    /// short. A function that calls itself twice at each step goes no
    /// deeper than its argument and still never ends, so the depth alone is
    /// no limit.
    /// `None` is no limit, which is what a context is made with.
    work: Cell<Option<u64>>,
    /// The least work left any call has left since [`Cx::watch_work`]:
    /// how deep into the limit a computation went, which the work it gives
    /// back does not show.
    lowest: Cell<u64>,
    /// The number the next `push_def` takes. It only ever goes up.
    next_number: Cell<u64>,
    /// The variables of the program in scope, by level, the outermost
    /// first: the binders held at `linear` or `free` (`lang.md` 2.15). A function
    /// value stuck on one is not closed.
    program: Vec<Lvl>,
    /// The declared types whose `size` or `align` is being computed. One
    /// that is asked again inside its own layout holds itself, and has no
    /// layout (`lang.md` section 5).
    pub(crate) sizing: RefCell<Vec<TypeConId>>,
    /// How many times a layout was cut short because its type held itself.
    /// What was computed under the cut read a layout as missing that is not
    /// missing elsewhere.
    layout_cuts: Cell<u64>,
    /// The value of each transparent global, shared by every mention of it.
    globals: RefCell<Globals<'r>>,
    /// The layout of each type laid out so far, by its shape.
    layouts: RefCell<Layouts<'r>>,
    /// Each former laid out, in order, while a layout is being kept: what
    /// the kept layout read.
    pub(crate) laid: RefCell<Vec<TypeConId>>,
    /// The name of the table each global is, by the global, for the version
    /// of the builtins it was read from.
    knowns: RefCell<Knowns>,
    /// What the work of each cell of a `Lazy` filled while reads were noted
    /// read, by the place the cell keeps.
    lazy_reads: RefCell<Vec<lus_term::read_set::Deps>>,
    /// The module of the definition being checked, by its number in the run:
    /// the constructors it sees are those of that module and the exported
    /// ones (`lang.md` 2.9). `None` sees every constructor.
    here: Option<u32>,
    /// The terms of the values quoted lately.
    quoted: crate::quote::Quoted<'r>,
    /// The pairs of terms found not to convert lately.
    apart: RefCell<crate::conv::Apart>,
    /// The work of the decisions of holes, counted.
    decisions: Decisions,
    /// The inner levels named so far (`lang.md` 1.4).
    inners: RefCell<Inners>,
    /// The instances the checker wrote so far where no graph was at hand
    /// (`lang.md` 1.4).
    written: RefCell<WrittenInstances>,
}

/// The instances the checker wrote where no level graph was at hand, each
/// a run of named levels, one for each own level of the scheme it stands
/// under ([`crate::make`]). The level graph gives each run its levels, with
/// the constraints of the scheme, the first time it reads one of them.
#[derive(Clone, Default)]
pub struct WrittenInstances {
    /// Each instance: what it mentions, and the place of its first level
    /// among those named. Sorted by that place.
    runs: Vec<(crate::make::Owner, u32)>,
    /// How many levels were named.
    count: u32,
}

/// The inner levels named so far: a level a definition's body names, read at
/// the mention a level marks, one name for each pair (`lang.md` 1.4). The
/// names are made while a body is read, which only reads the store, so they
/// are kept here; the level graph gives each its level of the graph.
#[derive(Clone, Default)]
pub struct Inners {
    /// The pair of each name: the level the body names, and the mark.
    pairs: Vec<(LevelId, LevelId)>,
    /// The name of each pair.
    names: IdMap<(LevelId, LevelId), LevelId>,
}

/// What one step of a search of the checker charges against the work of a
/// definition besides the calls it evaluates: a split by case, a split of a
/// read, a move, a build, an equation of constructors taken apart. It is one
/// call, so a step that evaluates nothing still spends the budget and a
/// search ends. Every search of a definition spends this one budget
/// (`lang.md` 4.6, LUS9002), so none has a count of its own.
pub const SEARCH_STEP: u64 = 1;

impl<'r> Cx<'r> {
    /// How many levels were named so far: inner levels, and levels of
    /// instances the checker wrote.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn named_counts(&self) -> (u32, u32) {
        (
            crate::count(self.inners.borrow().pairs.len()),
            self.written.borrow().count,
        )
    }

    /// Forgets the levels named since [`Cx::named_counts`] gave `counts`: a
    /// read whose terms are taken back takes back the names it made too,
    /// so whether it ran leaves the names that follow as they were.
    ///
    /// # Cost
    ///
    /// One removal for each inner level named since, and a cut of the
    /// instances.
    pub fn rewind_named(&self, counts: (u32, u32)) {
        let mut inners = self.inners.borrow_mut();
        let at = (counts.0 as usize).min(inners.pairs.len());
        let pairs = inners.pairs.split_off(at);
        for pair in pairs {
            inners.names.remove(&pair);
        }
        drop(inners);
        let mut written = self.written.borrow_mut();
        let keep = written.runs.partition_point(|&(_, first)| first < counts.1);
        written.runs.truncate(keep);
        written.count = written.count.min(counts.1);
    }

    /// The levels named since [`Cx::named_counts`] gave `counts`, in the
    /// order they were named: the pair of each inner level, and what each
    /// instance the checker wrote mentions with how many levels it has. A
    /// run that takes a decided goal in place of deciding it names them
    /// again.
    ///
    /// # Cost
    ///
    /// One copy of each pair and each instance named since.
    #[allow(clippy::type_complexity)]
    pub fn named_since(
        &self,
        counts: (u32, u32),
    ) -> (Vec<(LevelId, LevelId)>, Vec<(crate::make::Owner, u32)>) {
        let pairs = self
            .inners
            .borrow()
            .pairs
            .get(counts.0 as usize..)
            .unwrap_or(&[])
            .to_vec();
        let written = self.written.borrow();
        let from = written.runs.partition_point(|&(_, first)| first < counts.1);
        let mut runs = Vec::new();
        for (at, &(owner, first)) in written.runs.iter().enumerate().skip(from) {
            let end = match written.runs.get(at + 1) {
                Some(&(_, next)) => next,
                None => written.count,
            };
            runs.push((owner, end.saturating_sub(first)));
        }
        (pairs, runs)
    }

    /// The level the body of a definition names as `level`, read at the
    /// mention that `mark` marks: the same for the same pair (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// One lookup; the first time, one push and one insert.
    pub fn inner_level(&self, level: LevelId, mark: LevelId) -> LevelId {
        let mut inners = self.inners.borrow_mut();
        if let Some(&name) = inners.names.get(&(level, mark)) {
            return name;
        }
        let name = LevelId::inner(crate::count(inners.pairs.len()));
        inners.pairs.push((level, mark));
        inners.names.insert((level, mark), name);
        name
    }

    /// The level of the body and the mark an inner level names, for a level
    /// that is one.
    pub fn inner_parts(&self, level: LevelId) -> Option<(LevelId, LevelId)> {
        let at = level.inner_index()?;
        self.inners.borrow().pairs.get(at as usize).copied()
    }

    /// The levels of a new instance of `owner`, `count` of them, named here
    /// until a level graph reads them (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// One push.
    pub fn name_instance(&self, owner: crate::make::Owner, count: u32) -> Vec<LevelId> {
        let mut written = self.written.borrow_mut();
        let first = written.count;
        written.runs.push((owner, first));
        written.count = first.saturating_add(count);
        (first..first.saturating_add(count))
            .map(LevelId::written)
            .collect()
    }

    /// For a level of an instance the checker wrote: what the instance
    /// mentions, the place of its first level among those named, and the
    /// place of `level` in the instance.
    ///
    /// # Cost
    ///
    /// A binary search of the instances named.
    pub fn instance_parts(&self, level: LevelId) -> Option<(crate::make::Owner, u32, u32)> {
        let at = level.written_index()?;
        let written = self.written.borrow();
        let run = written
            .runs
            .partition_point(|&(_, first)| first <= at)
            .checked_sub(1)?;
        let (owner, first) = *written.runs.get(run)?;
        Some((owner, first, at - first))
    }

    /// A context over what a run has built so far, making its values in
    /// `region`.
    ///
    /// # Cost
    ///
    /// Constant: it moves the three parts in and starts every table empty.
    pub fn new(
        region: &'r Region,
        store: TermStore,
        signature: Signature,
        metas: MetaStore<'r>,
    ) -> Cx<'r> {
        Cx {
            scope_types: None,
            rule_checked: None,
            defining: None,
            region,
            store,
            signature,
            metas,
            defs: Vec::new(),
            names: Names::default(),
            names_on: Cell::new(0),
            hidden: Cell::new(None),
            names_off: Cell::new(0),
            printing: Cell::new(0),
            forces: Cell::new(0),
            def_reads: Cell::new(0),
            def_asks: Cell::new(0),
            work: Cell::new(None),
            lowest: Cell::new(u64::MAX),
            next_number: Cell::new(0),
            program: Vec::new(),
            sizing: RefCell::new(Vec::new()),
            layout_cuts: Cell::new(0),
            globals: RefCell::new(Globals::default()),
            layouts: RefCell::new(Layouts::default()),
            laid: RefCell::new(Vec::new()),
            knowns: RefCell::new(Knowns::default()),
            lazy_reads: RefCell::new(Vec::new()),
            here: None,
            quoted: crate::quote::Quoted::default(),
            apart: RefCell::new(crate::conv::Apart::default()),
            decisions: Decisions::default(),
            inners: RefCell::new(Inners::default()),
            written: RefCell::new(WrittenInstances::default()),
        }
    }

    /// A context over nothing yet, making its values in `region`.
    ///
    /// # Cost
    ///
    /// Constant: every part and table starts empty.
    pub fn empty(region: &'r Region) -> Cx<'r> {
        Cx::new(
            region,
            TermStore::default(),
            Signature::default(),
            MetaStore::default(),
        )
    }

    /// The region the values of this context are made in.
    pub fn region(&self) -> &'r Region {
        self.region
    }

    /// Runs `run` with the type of each of the `depth` variables around it
    /// known, by level, where `types` gives them, and puts back what was
    /// known before (`lang.md` 1.5). Types of more variables than stand
    /// around were written for another scope, and are not read.
    ///
    /// # Cost
    ///
    /// Constant around `run`: the list is shared.
    pub fn with_scope_types<T>(
        &mut self,
        types: Option<Rc<Vec<Value<'r>>>>,
        depth: Lvl,
        run: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let types = types.filter(|types| types.len() <= depth.0 as usize);
        let was = std::mem::replace(&mut self.scope_types, types);
        let answer = run(self);
        self.scope_types = was;
        answer
    }

    /// Reads `rule` as a rule from now on, or no rule under check where it
    /// is `None`, and gives the one read before. The check of a rule's own
    /// pairs reads it: an instance of its left side split at a constructor
    /// computes to smaller instances of it, which the rule reads, and
    /// termination makes that an induction (`lang.md` 1.5).
    ///
    /// # Cost
    ///
    /// Constant.
    ///
    /// # Called by
    ///
    /// `lus_elab::rewrite::check`.
    pub fn check_rule(
        &mut self,
        rule: Option<lus_term::rewrite::Rule>,
    ) -> Option<lus_term::rewrite::Rule> {
        std::mem::replace(&mut self.rule_checked, rule)
    }

    /// Says which global the definition being checked is, where it has one
    /// yet, and gives the one said before, for the caller to put back.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn set_defining(&mut self, defining: Option<GlobalId>) -> Option<GlobalId> {
        std::mem::replace(&mut self.defining, defining)
    }

    /// The rules of computation whose left side calls `head`: those of the
    /// signature whose lemmas are declared before the definition being
    /// checked, and the one being checked (`lang.md` 1.5).
    ///
    /// # Cost
    ///
    /// That of [`Signature::rules_at`].
    pub fn rules_at(&self, head: GlobalId) -> Vec<lus_term::rewrite::Rule> {
        let mut found = self.signature.rules_at(&self.store, head);
        if let Some(defining) = self.defining {
            found.retain(|rule| rule.lemma.index() < defining.index());
        }
        if let Some(rule) = self.rule_checked
            && rule.head == head
            && !found.contains(&rule)
        {
            found.push(rule);
        }
        found
    }

    /// The type of the variable at `level` of the scope, where the
    /// comparison that runs knows it.
    ///
    /// # Cost
    ///
    /// Constant: one index.
    pub fn local_type(&self, level: Lvl) -> Option<Value<'r>> {
        self.scope_types
            .as_ref()
            .and_then(|types| types.get(level.0 as usize).copied())
    }

    /// This context over `region`: the store, the signature, the metas with
    /// their solutions as terms, and the counters move over; every value of
    /// the old region is left behind, and with them every table that holds
    /// one. A definition starts this way, with no local definition in force,
    /// so nothing of what is left behind was in force.
    ///
    /// # Cost
    ///
    /// One [`MetaStore::rebrand`], linear in the metas whose values are let
    /// go; the rest is moved or started empty.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::rebrand`, `lus_backend::lower::lower_entries_laid`.
    pub fn rebrand<'q>(self, region: &'q Region) -> Cx<'q> {
        Cx {
            scope_types: None,
            rule_checked: self.rule_checked,
            defining: self.defining,
            region,
            store: self.store,
            signature: self.signature,
            metas: self.metas.rebrand(),
            defs: Vec::new(),
            names: Names::default(),
            names_on: self.names_on,
            hidden: self.hidden,
            names_off: self.names_off,
            printing: self.printing,
            forces: self.forces,
            def_reads: self.def_reads,
            def_asks: self.def_asks,
            work: self.work,
            lowest: self.lowest,
            next_number: self.next_number,
            program: self.program,
            sizing: self.sizing,
            layout_cuts: self.layout_cuts,
            globals: RefCell::new(Globals::default()),
            layouts: RefCell::new(Layouts::default()),
            laid: self.laid,
            knowns: self.knowns,
            lazy_reads: RefCell::new(Vec::new()),
            here: self.here,
            quoted: crate::quote::Quoted::default(),
            apart: RefCell::new(crate::conv::Apart::default()),
            decisions: self.decisions,
            inners: self.inners,
            written: self.written,
        }
    }

    /// The name of the table a global is, when it is one: what
    /// `Builtins::known_of` says, read off a table kept by the global.
    ///
    /// # Cost
    ///
    /// Constant when the table kept by global is up to date. When the version
    /// of the builtins changed since it was built, it rebuilds the table first:
    /// one pass over every [`Known`] name.
    ///
    /// # Called by
    ///
    /// [`owes_what_fails`].
    pub fn known_of(&self, id: GlobalId) -> Option<Known> {
        self.knowns()
            .by_global
            .get(id.index() as usize)
            .copied()
            .flatten()
    }

    /// The rule of [`builtin_call`] about a global, when one is: what
    /// [`Rule::of`] says of the name [`Cx::known_of`] gives, kept by the
    /// global, so that a call of any other global is left as it is at one
    /// look.
    ///
    /// # Cost
    ///
    /// As [`Cx::known_of`].
    ///
    /// # Called by
    ///
    /// [`builtin_call`], [`apply_at`], [`force_borrowed`], [`Cx::has_rule`].
    fn rule_of(&self, id: GlobalId) -> Option<Rule> {
        let knowns = self.knowns();
        knowns.ruled.get(id.index() as usize).copied().flatten()
    }

    /// Whether the rule of a global runs when its call is forced, and not
    /// when it is made: the orders of `Natural`, whose call is the proposition
    /// that every reader reads by its head (`lang.md` 3.1).
    ///
    /// # Cost
    ///
    /// One look in the table of rules.
    pub(crate) fn rules_when_forced(&self, id: GlobalId) -> bool {
        matches!(self.rule_of(id), Some(Rule::AtMost | Rule::Below))
    }

    /// True when a rule of [`builtin_call`] is about the global.
    pub(crate) fn has_rule(&self, id: GlobalId) -> bool {
        self.rule_of(id).is_some()
    }

    /// The tables of [`Cx::known_of`] and [`Cx::rule_of`], built again when
    /// the builtins changed.
    fn knowns(&self) -> std::cell::RefMut<'_, Knowns> {
        let builtins = self.signature.builtins();
        let mut knowns = self.knowns.borrow_mut();
        if knowns.version != Some(builtins.version()) {
            let Knowns {
                by_global, ruled, ..
            } = &mut *knowns;
            by_global.clear();
            ruled.clear();
            // What each global is, is noted where it is asked.
            for known in Known::ALL.iter().copied().rev() {
                if let Some(Found::Global(global)) = builtins.found_unnoted(known) {
                    let at = global.index() as usize;
                    if by_global.len() <= at {
                        by_global.resize(at.saturating_add(1), None);
                        ruled.resize(at.saturating_add(1), None);
                    }
                    by_global[at] = Some(known);
                    ruled[at] = Rule::of(known);
                }
            }
            knowns.version = Some(builtins.version());
        }
        knowns
    }

    /// Says which module the definition being checked is in, and gives the
    /// one said before, for the caller to put back.
    pub fn set_here(&mut self, here: Option<u32>) -> Option<u32> {
        std::mem::replace(&mut self.here, here)
    }

    /// What a quote rests on besides the value it quotes.
    ///
    /// # Cost
    ///
    /// Constant: it reads three counters.
    pub(crate) fn quote_under(&self) -> crate::quote::Under {
        crate::quote::Under {
            rewrites: self.store.rewrites(),
            removals: self.metas.removals(),
            here: self.here,
        }
    }

    /// The pairs of terms found not to convert lately.
    pub(crate) fn apart(&self) -> &RefCell<crate::conv::Apart> {
        &self.apart
    }

    /// The terms of the values quoted lately.
    pub(crate) fn quoted(&self) -> &crate::quote::Quoted<'r> {
        &self.quoted
    }

    /// The same, to keep more.
    pub(crate) fn quoted_mut(&mut self) -> &mut crate::quote::Quoted<'r> {
        &mut self.quoted
    }

    /// The module of the definition being checked, when one was said.
    pub fn here(&self) -> Option<u32> {
        self.here
    }

    /// Whether the definition being checked sees the constructor.
    pub fn sees(&self, ctor: lus_term::ids::CtorId) -> bool {
        self.signature
            .ctor(ctor)
            .is_none_or(|decl| decl.visible.from(self.here))
    }

    /// Says that the variable at a level is a variable of the program: a
    /// parameter, a loop state or a name a binding or a pattern binds, held
    /// at `linear` or `free` and no key (`lang.md` 2.15). Whoever brings a binder
    /// into scope and knows the class it is held at says so, and takes it
    /// back with [`Cx::leave_program`]. A variable nothing was said of is
    /// held at `ghost` for all evaluation knows, and a term that mentions it is
    /// closed.
    ///
    /// # Cost
    ///
    /// One [`Cx::leave_program`] and a push: linear in the variables of the
    /// program in scope.
    pub fn hold_in_program(&mut self, level: Lvl) {
        // A binder takes the level of one that went out of scope.
        self.leave_program(level);
        self.program.push(level);
    }

    /// Forgets every variable of the program at `depth` and above: their
    /// scope ended.
    ///
    /// # Cost
    ///
    /// Linear in the variables of the program in scope: it filters the list.
    pub fn leave_program(&mut self, depth: Lvl) {
        self.program.retain(|level| level.0 < depth.0);
    }

    /// Takes every variable of the program away and gives them, for a scope
    /// of its own that puts them back with [`Cx::give_program`].
    ///
    /// # Cost
    ///
    /// Constant: it moves the list.
    pub fn take_program(&mut self) -> Vec<Lvl> {
        std::mem::take(&mut self.program)
    }

    /// Whether a variable of the program is in scope.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn has_program(&self) -> bool {
        !self.program.is_empty()
    }

    /// Puts back the variables of the program [`Cx::take_program`] took.
    ///
    /// # Cost
    ///
    /// Constant: it moves the list.
    pub fn give_program(&mut self, program: Vec<Lvl>) {
        self.program = program;
    }

    /// Whether the variable at a level is a variable of the program.
    ///
    /// # Cost
    ///
    /// Linear in the variables of the program in scope: it scans the list.
    pub fn in_program(&self, level: Lvl) -> bool {
        self.program.contains(&level)
    }

    /// The terms.
    pub fn store(&self) -> &TermStore {
        &self.store
    }

    /// The terms, to add to them. Quoting is what does this.
    pub fn store_mut(&mut self) -> &mut TermStore {
        &mut self.store
    }

    /// What is known about the top level.
    pub fn signature(&self) -> &Signature {
        &self.signature
    }

    /// What is known about the top level, to declare more. Evaluation never
    /// changes it.
    ///
    /// # Cost
    ///
    /// Constant itself, but it drops every shared value of a global, every term
    /// kept by [`crate::quote::Quoted`] and every pair kept by
    /// [`crate::conv::Apart`] on each call, whether or not the caller changes
    /// anything. The next evaluation of a global evaluates its body again. A
    /// caller that takes it once per declaration pays that for each of them.
    ///
    /// # Called by
    ///
    /// [`crate::zonk::zonk_type_con`], `lus_elab::ctx::Ctx::declare_global`,
    /// [`Cx::rewind_signature`],
    /// `lus_elab::top::define`.
    pub fn signature_mut(&mut self) -> &mut Signature {
        // The value of a global reads the bodies and types of others, the
        // constructors and the builtins, so any change can change it.
        self.globals.get_mut().values.clear();
        self.quoted = crate::quote::Quoted::default();
        *self.apart.get_mut() = crate::conv::Apart::default();
        &mut self.signature
    }

    /// [`Signature::mark`]. A mark changes no entry, only what a rewind
    /// will put back, so every value kept stands.
    ///
    /// # Cost
    ///
    /// That of [`Signature::mark`].
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::checkpoint`.
    pub fn mark_signature(&mut self) -> lus_term::signature::SignatureMark {
        self.signature.mark()
    }

    /// [`Signature::rewind`], where the signature changed since `mark`. One
    /// that did not is as it was there, and so is every value kept from it.
    ///
    /// # Cost
    ///
    /// [`Signature::changed_since`], and [`Cx::signature_mut`] and
    /// [`Signature::rewind`] where it changed.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::go_back`.
    pub fn rewind_signature(&mut self, mark: lus_term::signature::SignatureMark) {
        if self.signature.changed_since(&mark) {
            self.signature_mut().rewind(mark);
        }
    }

    /// The metavariables.
    pub fn metas(&self) -> &MetaStore<'r> {
        &self.metas
    }

    /// The metavariables, to make and to solve them.
    pub fn metas_mut(&mut self) -> &mut MetaStore<'r> {
        &mut self.metas
    }

    /// Gives a variable a definition while a branch is elaborated.
    /// A value made before this is still right afterwards, because its head is
    /// forced again whenever it matters.
    ///
    /// # Cost
    ///
    /// Constant (amortised): it takes the next number and pushes one entry.
    pub fn push_def(&mut self, level: Lvl, value: Value<'r>) {
        let number = self.next_number.get();
        self.next_number.set(number.saturating_add(1));
        self.defs.push(Def {
            level,
            value,
            number,
            glue: None,
            bound: None,
            ahead: false,
        });
    }

    /// Gives the binding glued to its value by `glue`, the cell of that
    /// value, the constructor `value` while a branch on it is typed. A value
    /// that read the binding reads the constructor there (`lang.md` 2.6).
    ///
    /// # Cost
    ///
    /// As [`Cx::push_def`], and one write to the definition it pushed.
    pub fn push_glued_def(&mut self, level: Lvl, value: Value<'r>, glue: usize) {
        self.push_def(level, value);
        if let Some(def) = self.defs.last_mut() {
            def.glue = Some(glue);
        }
    }

    /// Gives a variable a definition the checker knows ahead of a `match`
    /// that teaches it, whose index unification does not read it.
    ///
    /// # Cost
    ///
    /// As [`Cx::push_def`].
    pub fn push_def_ahead(&mut self, level: Lvl, value: Value<'r>) {
        self.push_def(level, value);
        if let Some(def) = self.defs.last_mut() {
            def.ahead = true;
        }
    }

    /// The definitions in force less the ones known ahead of a `match`, when
    /// there is one: what index unification reads. `None` when every
    /// definition is read.
    ///
    /// # Cost
    ///
    /// A scan of the stack; where one is known ahead, a copy of the rest.
    pub fn defs_unification_reads(&self) -> Option<SavedDefs<'r>> {
        if !self.defs.iter().any(|def| def.ahead) {
            return None;
        }
        self.ask_defs();
        Some(SavedDefs {
            defs: self.defs.iter().filter(|def| !def.ahead).cloned().collect(),
            names: self.names.at,
        })
    }

    /// Marks the innermost definition as one a branch gave a binding whose
    /// value, `bound`, computes to no constructor. A binding is its value,
    /// so that value is the constructor there too, and conversion reads it
    /// so (`lang.md` 2.6, 2.7).
    pub fn bind_innermost(&mut self, bound: Value<'r>) {
        if let Some(def) = self.defs.last_mut() {
            def.bound = Some(bound);
        }
    }

    /// What the binding at `level` glued by `glue` is defined as, the
    /// innermost definition first.
    ///
    /// # Cost
    ///
    /// A scan of the stack of definitions from the innermost: linear in the number
    /// in force, at worst. It counts a look at the stack, and one read when it
    /// finds one, as [`Cx::def`] does.
    pub fn glued_def(&self, level: Lvl, glue: usize) -> Option<&Value<'r>> {
        self.ask_defs();
        let found = self
            .defs
            .iter()
            .rev()
            .find(|def| def.level == level && def.glue == Some(glue))?;
        self.count_def_read();
        Some(&found.value)
    }

    /// The level of each binding a branch defined, the value it was bound to
    /// and the constructor the branch takes it to be, the innermost first.
    ///
    /// # Cost
    ///
    /// Lazy: each step of the iterator looks at one definition, so a walk to the
    /// end is linear in the number in force.
    pub fn bound_values(&self) -> impl Iterator<Item = (Lvl, &Value<'r>, &Value<'r>)> {
        self.defs.iter().rev().filter_map(|def| {
            def.bound
                .as_ref()
                .map(|bound| (def.level, bound, &def.value))
        })
    }

    /// The local definitions in force, less those a branch gave a binding
    /// whose value computes to no constructor: what reads that binding as
    /// its value puts these in force. Each one kept has the number it was
    /// pushed with, so a cached value is read under these only where every
    /// definition below it is the same.
    ///
    /// # Cost
    ///
    /// One pass over the definitions in force, and a clone of each kept: linear
    /// in their number.
    pub fn defs_as_values(&self) -> SavedDefs<'r> {
        self.ask_defs();
        SavedDefs {
            defs: self
                .defs
                .iter()
                .filter(|def| def.bound.is_none())
                .cloned()
                .collect(),
            names: self.names.at,
        }
    }

    /// Whether a branch defined a binding whose value computes to no
    /// constructor.
    pub fn has_bound_values(&self) -> bool {
        self.defs.iter().any(|def| def.bound.is_some())
    }

    /// Gives a variable the value it is a name for. A name holds wherever
    /// the variable is in scope, so it is no definition a branch makes and
    /// moves no cache that rests on those: the trace of a `Host` is named so
    /// (`lang.md` 4.2). An unknown may be the name itself.
    ///
    /// # Cost
    ///
    /// Constant (amortised): one node and one entry in each table. No state
    /// a saved stack of definitions keeps is copied.
    ///
    /// # Invariants
    ///
    /// The value is kept, so its identity is no other value's while the name
    /// is in force.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::push_named`.
    pub fn set_name(&mut self, level: Lvl, value: Value<'r>) {
        self.names.push(level, Some(value));
    }

    /// Drops the names of the variables at `level` and past it, which have
    /// left scope.
    ///
    /// # Cost
    ///
    /// One look at each level at or past `level` the table has held, and one
    /// node for each name dropped.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::truncate_locals`.
    pub fn drop_names_from(&mut self, level: Lvl) {
        let named: Vec<Lvl> = (level.0 as usize..self.names.by_level.len())
            .filter(|at| self.names.by_level.get(*at).is_some_and(Option::is_some))
            .filter_map(|at| u32::try_from(at).ok().map(Lvl))
            .collect();
        for level in named {
            self.names.push(level, None);
        }
    }

    /// How many nodes the table of names holds, in every state.
    pub fn name_count(&self) -> u32 {
        count(self.names.nodes.len())
    }

    /// The value a variable is a name for.
    pub fn name_of(&self, level: Lvl) -> Option<&Value<'r>> {
        self.names.value(self.names.in_force(level))
    }

    /// Runs `body` writing each value that a name in force stands for as
    /// the name (`lang.md` 4.2).
    ///
    /// # Cost
    ///
    /// That of `body`.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::quote_named`, `lus_elab::unify::rename::rename`.
    pub fn with_names<T>(&mut self, body: impl FnOnce(&mut Cx<'r>) -> T) -> T {
        self.names_on.set(self.names_on.get().saturating_add(1));
        let made = body(self);
        self.names_on.set(self.names_on.get().saturating_sub(1));
        made
    }

    /// Hides the name at `level` from [`Cx::named`], or none, and gives the
    /// one hidden before, which the caller puts back: the definition of a
    /// name is written over the names before it (`lang.md` 4.2).
    ///
    /// # Cost
    ///
    /// Constant.
    ///
    /// # Invariants
    ///
    /// One name at a time is hidden; each call is paired with one that
    /// puts back what it gave.
    ///
    /// # Called by
    ///
    /// `lus_elab::hypotheses::refinements`.
    pub fn hide_name(&self, level: Option<Lvl>) -> Option<Lvl> {
        self.hidden.replace(level)
    }

    /// Runs `body` with every value written out, never as a name: an error
    /// shows what the source wrote, and a name is the checker's own
    /// (`lang.md` 4.2).
    ///
    /// # Cost
    ///
    /// That of `body`. A value a name stood for is written whole, as long as
    /// it is.
    ///
    /// # Called by
    ///
    /// `lus_elab::error::Ctx::written_term`, where an error writes a value.
    pub fn without_names<T>(&mut self, body: impl FnOnce(&mut Cx<'r>) -> T) -> T {
        self.names_off.set(self.names_off.get().saturating_add(1));
        let made = body(self);
        self.names_off.set(self.names_off.get().saturating_sub(1));
        made
    }

    /// Runs `body` as a printer: each quote in it writes a glued call whose
    /// rule waits in its cell as what the rule gives, the number a reader
    /// expects, and keeps no term it writes for a quote outside. Evaluation
    /// leaves a rule waiting where reading its arguments would run a call,
    /// and only what is printed computes it.
    ///
    /// # Cost
    ///
    /// That of `body`, with no quote memo, plus one try of the rule of each
    /// waiting call it writes ([`waiting_rule_value`]).
    ///
    /// # Called by
    ///
    /// [`crate::quote::printed_calls`], `lus_elab::error::Ctx::written_term`,
    /// `lus_elab::dump::written`, `lus_elab::holes::Decide::show_at`,
    /// `lus_elab::holes::Decide::show_term_at`.
    pub fn printing<T>(&mut self, body: impl FnOnce(&mut Cx<'r>) -> T) -> T {
        self.printing.set(self.printing.get().saturating_add(1));
        let made = body(self);
        self.printing.set(self.printing.get().saturating_sub(1));
        made
    }

    /// True inside a run of [`Cx::printing`].
    pub(crate) fn is_printing(&self) -> bool {
        self.printing.get() > 0
    }

    /// Writes every value out, never as a name, from here until the call of
    /// [`Cx::names_back_on`] it is paired with, for a read made through
    /// more than this context, as [`Cx::without_names`] is for one made
    /// through it alone.
    ///
    /// # Cost
    ///
    /// Constant.
    ///
    /// # Invariants
    ///
    /// Each call is paired with one call of [`Cx::names_back_on`].
    ///
    /// # Called by
    ///
    /// `lus_elab::hypotheses::fields_again_are`.
    pub fn names_off(&self) {
        self.names_off.set(self.names_off.get().saturating_add(1));
    }

    /// Ends what one call of [`Cx::names_off`] began.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn names_back_on(&self) {
        self.names_off.set(self.names_off.get().saturating_sub(1));
    }

    /// Whether a variable is a name.
    pub fn is_name(&self, level: Lvl) -> bool {
        self.name_of(level).is_some()
    }

    /// The variable that is a name for this very value, where one is in
    /// force: the value it was given, or a copy that shares its parts.
    ///
    /// # Cost
    ///
    /// Constant: one hash of the identity of the value, which reads no part
    /// of it, and one look by level. Where no name is in force it reads
    /// neither: quoting asks this at every node, and most quotes stand
    /// where nothing is named.
    ///
    /// # Invariants
    ///
    /// `None` for the name [`Cx::hide_name`] hides, and for every name
    /// inside [`Cx::without_names`].
    ///
    /// # Called by
    ///
    /// [`crate::quote::quote`], [`crate::conv::convert`],
    /// `lus_elab::unify::rename::rename`, `lus_elab::unify::spine_variable`,
    /// `lus_elab::indices::name_the_indices`.
    pub fn named(&self, value: &Value<'r>) -> Option<Lvl> {
        if self.names_off.get() > 0 || self.names.by_identity.is_empty() {
            return None;
        }
        let identity = value.identity()?;
        let level = *self.names.by_identity.get(&identity)?;
        if self.hidden.get() == Some(level) {
            return None;
        }
        let kept = self.name_of(level)?;
        (kept.identity() == Some(identity)).then_some(level)
    }

    /// What a variable stands for where it is read through: its definition,
    /// or the value it is a name for.
    ///
    /// # Cost
    ///
    /// That of [`Cx::def`], a walk of the stack of definitions from its top,
    /// then one look by level.
    ///
    /// # Called by
    ///
    /// [`local_value`], [`force_loop`], and the strict evaluator.
    pub fn def_or_name(&self, level: Lvl) -> Option<&Value<'r>> {
        match self.def(level) {
            Some(value) => Some(value),
            None => self.name_of(level),
        }
    }

    /// Takes the innermost local definition back off.
    pub fn pop_def(&mut self) -> bool {
        self.defs.pop().is_some()
    }

    /// How many local definitions are in force.
    pub fn def_count(&self) -> u32 {
        self.ask_defs();
        count(self.defs.len())
    }

    /// Drops local definitions until only `count` are left. Leaving a branch
    /// does this.
    pub fn truncate_defs(&mut self, count: u32) {
        self.defs.truncate(count as usize);
    }

    /// A copy of the local definitions in force.
    ///
    /// # Cost
    ///
    /// Clones the whole stack of local definitions: linear in the number in
    /// force, one pointer copy for each value. Counts as a look at the stack.
    pub fn save_defs(&self) -> SavedDefs<'r> {
        self.ask_defs();
        SavedDefs {
            defs: self.defs.clone(),
            names: self.names.at,
        }
    }

    /// Puts saved definitions in force and gives back the ones that were. The
    /// caller swaps back when it is done. A definition keeps the number it was
    /// pushed with, and a saved stack is one that really stood, so a
    /// [`DefStamp`] still names one stack only: a cached value is never read
    /// under definitions it was not made under.
    ///
    /// # Cost
    ///
    /// It swaps two vectors, and goes from one state of the names to the
    /// other: one step for each name given or taken back between the two
    /// and the state both come from.
    pub fn swap_defs(&mut self, saved: SavedDefs<'r>) -> SavedDefs<'r> {
        let names = self.names.at;
        self.names.go_to(saved.names);
        SavedDefs {
            defs: std::mem::replace(&mut self.defs, saved.defs),
            names,
        }
    }

    /// The same for the definitions alone: the names stay in force. A type
    /// written under the binders of a metavariable reads a branch's
    /// definition nowhere, and still writes a name where the binders have
    /// it (`lang.md` 4.2).
    ///
    /// # Cost
    ///
    /// Constant: it swaps two vectors.
    pub fn swap_defs_only(&mut self, defs: SavedDefs<'r>) -> SavedDefs<'r> {
        SavedDefs {
            defs: std::mem::replace(&mut self.defs, defs.defs),
            names: self.names.at,
        }
    }

    /// What this variable is defined as, the innermost definition first. It is
    /// the one way to read a definition, so every read is counted here and a
    /// cache made over one knows it rests on it.
    ///
    /// # Cost
    ///
    /// A scan of the stack from the innermost definition: linear in the number
    /// in force, at worst. It counts a look at the stack, and one read when it
    /// finds one, which is what tells a cache that its value rests on a
    /// definition. [`force_loop`] calls it for every variable it forces.
    pub fn def(&self, level: Lvl) -> Option<&Value<'r>> {
        self.ask_defs();
        let found = self.defs.iter().rev().find(|def| def.level == level)?;
        self.count_def_read();
        Some(&found.value)
    }

    /// The first level past every variable a branch gave a definition and
    /// every variable that is a name: `Lvl(0)` when none is in force. A
    /// closed type read with its binders opened from there names no defined
    /// variable, so what a branch said of a local, or what a name stands
    /// for, is never read as said of a binder (`lang.md` 2.6, 4.2).
    ///
    /// # Cost
    ///
    /// Linear in the number of local definitions in force, and in the levels
    /// past the last name in force that the table of names has held.
    pub fn past_defs(&self) -> Lvl {
        self.ask_defs();
        let past = self
            .defs
            .iter()
            .map(|def| def.level.0.saturating_add(1))
            .max()
            .unwrap_or(0);
        Lvl(past.max(self.names.past()))
    }

    /// Allows that many more calls, and says how many were allowed before.
    /// A context is made with no limit; whoever evaluates what a program
    /// wrote sets one, and puts back what is left of the one it found.
    /// `u64::MAX` is no limit.
    pub fn set_work(&self, calls: u64) -> u64 {
        let limit = (calls != u64::MAX).then_some(calls);
        self.work.replace(limit).unwrap_or(u64::MAX)
    }

    /// How many more calls are allowed, `u64::MAX` when nothing limits them.
    pub fn work_left(&self) -> u64 {
        self.work.get().unwrap_or(u64::MAX)
    }

    /// Counts `units` against the work allowed, and is `TooDeep` when not
    /// that much is left: what a search of the checker charges for each
    /// step that evaluates nothing, so that every search of a definition
    /// spends one budget (`lang.md` 4.6, LUS9002).
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn charge(&self, units: u64) -> Result<(), CoreError> {
        match self.work.get() {
            None => Ok(()),
            Some(left) if left < units => {
                self.work.set(Some(0));
                self.lowest.set(0);
                Err(CoreError::TooDeep)
            }
            Some(left) => {
                let now = left - units;
                self.work.set(Some(now));
                if now < self.lowest.get() {
                    self.lowest.set(now);
                }
                Ok(())
            }
        }
    }

    /// Counts one call against the work allowed, and is `TooDeep` when none
    /// is left.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub(crate) fn spend(&self) -> Result<(), CoreError> {
        match self.work.get() {
            None => Ok(()),
            Some(0) => {
                self.lowest.set(0);
                Err(CoreError::TooDeep)
            }
            Some(left) => {
                let now = left - 1;
                self.work.set(Some(now));
                if now < self.lowest.get() {
                    self.lowest.set(now);
                }
                Ok(())
            }
        }
    }

    /// Starts watching the least work left, from the work left now, and
    /// gives the mark of the watch around it, which
    /// [`Cx::watched_work`] takes back. Watches nest.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn watch_work(&self) -> u64 {
        self.lowest.replace(self.work_left())
    }

    /// The least work left since the [`Cx::watch_work`] that gave `was`,
    /// which the watch around it reads as its own too.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn watched_work(&self, was: u64) -> u64 {
        let lowest = self.lowest.get();
        self.lowest.set(was.min(lowest));
        lowest
    }

    /// How many local definitions have been read. A `Lazy` notes it before and
    /// after its work.
    pub fn def_reads(&self) -> u64 {
        self.def_reads.get()
    }

    /// Counts one read of a local definition. Reading a cached value that
    /// rests on a definition is one too.
    pub(crate) fn count_def_read(&self) {
        self.def_reads.set(self.def_reads.get().saturating_add(1));
    }

    /// How many times the stack of local definitions was looked at. A value
    /// read while it did not move reads the same under any definitions.
    pub fn def_asks(&self) -> u64 {
        self.def_asks.get()
    }

    /// Counts one look at the stack of local definitions.
    fn ask_defs(&self) {
        self.def_asks.set(self.def_asks.get().saturating_add(1));
    }

    /// The level each local definition in force defines and the number it
    /// was pushed with, the outermost first. A value that mentions no
    /// variable past a level reads the same while the definitions at or
    /// below that level are the same ones.
    pub fn defs_in_force(&self) -> impl Iterator<Item = (Lvl, u64)> + '_ {
        self.ask_defs();
        self.defs.iter().map(|def| (def.level, def.number))
    }

    /// The innermost local definition of each level below `depth`, by level.
    ///
    /// # Cost
    ///
    /// One look at each definition in force, and one clone of each value
    /// kept (a shared pointer).
    ///
    /// # Called by
    ///
    /// `lus_elab::holes::unfolding`.
    pub fn defs_below(&self, depth: Lvl) -> std::collections::BTreeMap<Lvl, Value<'r>> {
        self.ask_defs();
        let mut found = std::collections::BTreeMap::new();
        for def in &self.defs {
            if def.level < depth {
                found.insert(def.level, def.value);
            }
        }
        found
    }

    /// The stamp of the innermost local definition in force, or `None` when
    /// there is none. A value computed under it is kept with this stamp.
    pub fn innermost_def(&self) -> Option<DefStamp> {
        self.ask_defs();
        self.def_stamp()
    }

    /// The same, as a look that is not counted: the stamp a quote is kept
    /// with.
    ///
    /// # Cost
    ///
    /// Constant: it reads the innermost definition.
    pub(crate) fn def_stamp(&self) -> Option<DefStamp> {
        let last = self.defs.last()?;
        Some(DefStamp::new(
            count(self.defs.len()).saturating_sub(1),
            last.number,
        ))
    }

    /// True when the definitions in force are those that were when `since`
    /// was the innermost (no definition when it is `None`), with only
    /// definitions of locals at or above `depth` pushed after it: what was
    /// read of the binders below `depth` then reads the same now.
    ///
    /// # Cost
    ///
    /// One look at the place of `since`, and one at each definition after it.
    ///
    /// # Called by
    ///
    /// `lus_elab::reads::Reads::reading`.
    pub fn defs_since_are_at_or_above(&self, since: Option<DefStamp>, depth: Lvl) -> bool {
        self.ask_defs();
        let start = match since {
            None => 0,
            Some(stamp) => {
                if self
                    .defs
                    .get(stamp.position() as usize)
                    .is_none_or(|def| def.number != stamp.number())
                {
                    return false;
                }
                stamp.position() as usize + 1
            }
        };
        self.defs
            .get(start..)
            .is_some_and(|after| after.iter().all(|def| def.level.0 >= depth.0))
    }

    /// True while that very definition is still on the stack: the same number
    /// at the same place.
    ///
    /// # Cost
    ///
    /// Constant: one look at one place of the stack.
    ///
    /// # Called by
    ///
    /// [`crate::value::Lazy::peek`].
    pub fn def_is_live(&self, stamp: DefStamp) -> bool {
        self.ask_defs();
        self.defs
            .get(stamp.position() as usize)
            .is_some_and(|def| def.number == stamp.number())
    }

    /// How many glued values `force` has unfolded: the number of `Unfold`
    /// values whose lazy part it ran for the first time. A value that was
    /// already unfolded is not counted again. Conversion is tested with it,
    /// and `--timings` will report it.
    pub fn forces(&self) -> u64 {
        self.forces.get()
    }

    /// The work of the decisions of holes, counted.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn decisions(&self) -> &Decisions {
        &self.decisions
    }

    /// Counts one unfolding.
    fn count_force(&self) {
        self.forces.set(self.forces.get().saturating_add(1));
    }

    /// What a value computed now stands on: the terms, the solutions of the
    /// metas and the layouts cut short so far.
    fn stands(&self) -> Stands {
        Stands {
            rewrites: self.store.rewrites(),
            changes: self.metas.changes(),
            layout_cuts: self.layout_cuts.get(),
        }
    }

    /// How many layouts were cut short so far.
    pub(crate) fn layout_cuts(&self) -> u64 {
        self.layout_cuts.get()
    }

    /// The layout kept for the type of this shape, while what it was
    /// computed on stands, and where no former it read is being laid out:
    /// there the type holds itself and has none. A change drops every kept
    /// layout.
    ///
    /// # Cost
    ///
    /// One hash of the shape, linear in its length, and one look at the open
    /// layouts for each former the kept one read.
    pub(crate) fn kept_layout(
        &self,
        shape: &[crate::layout::Piece],
    ) -> Option<Option<crate::layout::Laid>> {
        let stands = self.stands();
        let mut layouts = self.layouts.borrow_mut();
        if layouts.stands != stands {
            layouts.values.clear();
            layouts.shapes.clear();
            layouts.stands = stands;
        }
        let Kept {
            found, read, reads, ..
        } = layouts.values.get(shape)?;
        if read
            .iter()
            .any(|former| self.sizing.borrow().contains(former))
            || !lus_term::read_set::replay(reads)
        {
            return None;
        }
        // A layout that reads this one read its formers too.
        self.laid.borrow_mut().extend(read.iter().copied());
        Some(found.clone())
    }

    /// Keeps the layout found for the type of this shape, with the type,
    /// which holds what the shape names by address, and the formers it read.
    ///
    /// # Cost
    ///
    /// One hash of the shape, linear in its length.
    pub(crate) fn keep_layout(
        &self,
        shape: Vec<crate::layout::Piece>,
        (found, ty): (Option<crate::layout::Laid>, Value<'r>),
        (read, reads): (Rc<[TypeConId]>, lus_term::read_set::Kept),
    ) {
        let stands = self.stands();
        let mut layouts = self.layouts.borrow_mut();
        if layouts.stands != stands {
            layouts.values.clear();
            layouts.shapes.clear();
            layouts.stands = stands;
        }
        layouts.values.insert(
            shape,
            Kept {
                found,
                _ty: ty,
                read,
                reads,
            },
        );
    }

    /// The shape kept for a forced type of this identity, under the local
    /// definitions in force now.
    ///
    /// # Cost
    ///
    /// One lookup and a copy of the shape.
    pub(crate) fn kept_shape(&self, key: &ShapeKey) -> Option<Vec<crate::layout::Piece>> {
        let layouts = self.layouts.borrow();
        if layouts.stands != self.stands() {
            return None;
        }
        layouts.shapes.get(key).cloned()
    }

    /// Keeps the shape found for a forced type of this identity.
    ///
    /// # Cost
    ///
    /// One hash of the key and a copy of the shape.
    pub(crate) fn keep_shape(&self, key: ShapeKey, shape: &[crate::layout::Piece]) {
        let stands = self.stands();
        let mut layouts = self.layouts.borrow_mut();
        if layouts.stands != stands {
            layouts.values.clear();
            layouts.shapes.clear();
            layouts.stands = stands;
        }
        layouts.shapes.insert(key, shape.to_vec());
    }

    /// Keeps the reads the work of a cell of a `Lazy` made, and gives the
    /// place the cell keeps them by.
    ///
    /// # Cost
    ///
    /// One push.
    pub(crate) fn keep_lazy_reads(&self, reads: lus_term::read_set::Deps) -> u32 {
        let mut kept = self.lazy_reads.borrow_mut();
        // The two highest places say "not known" and "nothing"; past them a
        // cell keeps no reads, and is filled again where reads are noted.
        let at = u32::try_from(kept.len())
            .ok()
            .filter(|at| *at < u32::MAX - 1);
        match at {
            Some(at) => {
                kept.push(reads);
                at
            }
            None => u32::MAX,
        }
    }

    /// Notes again the reads kept at `at`: false when there are none there.
    ///
    /// # Cost
    ///
    /// One [`lus_term::read_set::rest_on`].
    pub(crate) fn replay_lazy_reads(&self, at: u32) -> bool {
        match self.lazy_reads.borrow().get(at as usize) {
            Some(reads) => lus_term::read_set::rest_on(reads),
            None => false,
        }
    }

    /// Says that a layout was cut short because its type held itself.
    pub(crate) fn cut_layout(&self) {
        self.layout_cuts
            .set(self.layout_cuts.get().saturating_add(1));
    }

    /// The work that unfolds the global `id` to its value, the same cell at
    /// every mention, so the value is computed once and shared. A global's
    /// value is a closed term's, so it stands while what it reads stands:
    /// the terms, the signature, the solutions of the metas, and no layout
    /// cut short. A change to any of these drops every shared cell. The cell
    /// itself still knows when its value rests on a local definition, and
    /// computes it again where that one is gone.
    fn global_work(&self, id: GlobalId, body: TermId, levels: Levels<'r>) -> Lazy<'r> {
        let stands = self.stands();
        let mut globals = self.globals.borrow_mut();
        if globals.stands != stands {
            globals.values.clear();
            globals.instanced.clear();
            globals.stands = stands;
        }
        // A mention at an instance reads the body at other levels than the
        // one cell of the global holds (`lang.md` 1.4): it has a cell of its
        // own, for those levels.
        if !levels.is_empty() {
            let key = (id, levels.as_slice().to_vec());
            if let Some(&(kept, work)) = globals.instanced.get(&key)
                && kept == body
            {
                return work;
            }
            let work = Lazy::new(self.region, Work::Global(id, body, levels));
            globals.instanced.insert(key, (body, work));
            return work;
        }
        let at = id.index() as usize;
        if let Some(Some((kept, work))) = globals.values.get(at)
            && *kept == body
        {
            return *work;
        }
        let work = Lazy::new(self.region, Work::Global(id, body, levels));
        if globals.values.len() <= at {
            globals.values.resize_with(at.saturating_add(1), || None);
        }
        if let Some(slot) = globals.values.get_mut(at) {
            *slot = Some((body, work));
        }
        work
    }

    /// The store, the signature and the metavariables back.
    pub fn into_parts(self) -> (TermStore, Signature, MetaStore<'r>) {
        (self.store, self.signature, self.metas)
    }
}

// ---- evaluation ------------------------------------------------------------

/// The value of a term in an environment.
///
/// # Cost
///
/// One [`eval_at`] from depth 0: see there.
pub fn eval<'r>(cx: &Cx<'r>, env: &Env<'r>, term: TermId) -> Result<Value<'r>, CoreError> {
    eval_at(cx, env, term, 0)
}

/// The same, counting from a depth a caller already reached.
///
/// # Cost
///
/// Reads the term once, as a tree, and builds the value of each node it
/// reaches. It is strict in the arguments of a call and in the value of a
/// `Let`, which it evaluates once each ([`eval_list`], and
/// [`gives_a_new_value`] per `Let`). It does not enter a binder: a `Lam`, a
/// `Pi`, a `Fix` and a tuple type are closures over `env`, and their bodies are
/// read when they are applied, so a function body is evaluated again at every
/// call. A `Match` evaluates its scrutinee and then only the branch it takes
/// ([`match_value`]); a stuck one keeps every branch unread. An `App` ends in
/// one [`apply_at`], which may run a body. A global is the shared value of
/// [`global_value`], computed once per run until the store, the metas or the
/// signature change. Depth past [`MAX_DEPTH`] is `TooDeep`, and under a limit
/// on the work each call is counted.
///
/// # Invariants
///
/// Reads the store and writes none of it; the only writes are to the counters
/// and memo tables of `cx`, which are cells.
///
/// # Mirrors
///
/// `lus_kernel::eval::eval` checks this again: evaluation of a term under an
/// environment (`lang.md` 2.3).
///
/// # Called by
///
/// [`eval`], [`apply_at`], [`close_body`], [`open_telescope`],
/// [`crate::check::action::runs_an_action`].
pub fn eval_at<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    term: TermId,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    let node = cx.store.term(term).ok_or(CoreError::BadId)?;
    match node {
        Term::Var(ix) => env.lookup(ix).cloned().ok_or(CoreError::BadId),
        Term::Global(id, written) => {
            let levels = mention_levels(cx, env, id, written)?;
            global_value(cx, id, levels)
        }
        Term::TypeCon(id, written) => {
            let levels = former_levels(cx, env, id, written)?;
            Ok(Value::TypeCon(id, no_values(), levels))
        }
        Term::Ctor(id, written) => {
            let former = cx.signature.ctor(id).ok_or(CoreError::BadId)?.type_con;
            let levels = former_levels(cx, env, former, written)?;
            ctor_value(cx, id, no_values(), levels, next)
        }
        // A solved meta is seen through by `force`, not here: the folded form
        // is what printing and the first attempt of conversion want.
        Term::Meta(id) => meta_value(cx, env, id),
        Term::MetaIn(id, args) => {
            let values = eval_list(cx, env, cx.store.terms(args), next)?;
            Ok(Value::Flex(id, Spine::one(Elim::Scope(values))))
        }
        Term::Sort(level, class) => Ok(Value::Sort(env.stands_at(cx, level), class)),
        Term::Pi(telescope, body, class) => Ok(Value::Pi(
            Closure {
                env: *env,
                telescope,
                body,
            },
            class,
        )),
        Term::Lam(telescope, body) => Ok(Value::Lam(Closure {
            env: *env,
            telescope,
            body,
        })),
        Term::App(fun, args) => {
            let head = eval_at(cx, env, fun, next)?;
            let values = eval_list(cx, env, cx.store.terms(args), next)?;
            apply_at(cx, head, values, next)
        }
        Term::Fix(id) => fix_value(cx, id, env, next),
        // A `Let` extends the environment and leaves no trace. One whose
        // value is a call that is no term has no definition: its name is a
        // new value (rule 6 of `lang.md` 1.3).
        Term::Let(id) => {
            let data = cx.store.let_data(id).ok_or(CoreError::BadId)?;
            let value = match gives_a_new_value(cx, env, data.value, next)? {
                true => Value::Rigid(Head::Bound(id, *env), Spine::new()),
                false => eval_at(cx, env, data.value, next)?,
            };
            eval_at(cx, &env.push(cx.region(), value), data.body, next)
        }
        Term::TupleTy(telescope, class) => Ok(Value::TupleTy(
            Closure {
                env: *env,
                telescope,
                // Nothing reads this as a body; it points back at the term the
                // value came from.
                body: term,
            },
            class,
        )),
        Term::Tuple(ty, fields) => {
            let values = eval_list(cx, env, cx.store.terms(fields), next)?;
            let ty = Lazy::new(cx.region(), Work::Eval(*env, ty));
            Ok(Value::Tuple(ty, values))
        }
        Term::Proj(base, field, name) => {
            let value = eval_at(cx, env, base, next)?;
            project_at(cx, value, field, name, next)
        }
        Term::Match(id) => {
            let data = cx.store.match_data(id).ok_or(CoreError::BadId)?;
            let scrutinee = eval_at(cx, env, data.scrutinee, next)?;
            match_value(cx, scrutinee, id, *env, next)
        }
        Term::Nat(id) => cx
            .store
            .nat(id)
            .cloned()
            .map(|number| Value::Nat(cx.region().nat(number)))
            .ok_or(CoreError::BadId),
        Term::Integer(ty, bits) => Ok(Value::integer(ty, bits)),
        Term::Str(id) => Ok(Value::Str(id)),
        // A decided hole has nothing to compute: it is a rigid head with no
        // spine, and a `match` on it is stuck.
        Term::Decided(id) => Ok(Value::Rigid(
            Head::Decided(id, env.levels_only(cx.region)),
            Spine::new(),
        )),
        Term::Array(elem, len) => Ok(Value::Array(
            cx.region()
                .alloc((eval_at(cx, env, elem, next)?, eval_at(cx, env, len, next)?)),
        )),
        Term::List(elem, items) => list_value(cx, env, elem, items, next),
        // The value form is what the written term computes to.
        Term::Const(_, value) => eval_at(cx, env, value, next),
        Term::Repeat(elem, item, count) => {
            let replicate = cx
                .signature
                .builtins()
                .global(Known::PreludeReplicate)
                .ok_or(CoreError::Malformed)?;
            let head = crate::make::global_value(cx, replicate)?;
            let args = eval_list(cx, env, &[elem, count, item], next)?;
            apply_at(cx, head, args, next)
        }
        Term::Form(id) => {
            let form = cx.store.form(id).ok_or(CoreError::BadId)?;
            // A view is the address it views (`lang.md` 2.10).
            if let Form::View(at, _) = form {
                return eval_at(cx, env, at, next);
            }
            // The record whose field is at an address is the record the
            // address of the field names (`lang.md` 2.10).
            if let Form::Outer(_, field, _) = form {
                let field = eval_at(cx, env, field, next)?;
                return match force_at(cx, field, next)? {
                    Value::Rigid(Head::Form(form), _) => match *form {
                        FormValue::Field(record, ..) | FormValue::Arm(record, ..) => Ok(record),
                        _ => Err(CoreError::Malformed),
                    },
                    _ => Err(CoreError::Malformed),
                };
            }
            Ok(form_value(cx.region(), form_parts(cx, env, form, next)?))
        }
        Term::Cast(parts) => {
            let data = cx.store.cast(parts).ok_or(CoreError::BadId)?;
            let from = eval_at(cx, env, data.from, next)?;
            let to = eval_at(cx, env, data.to, next)?;
            let eq = eval_at(cx, env, data.eq, next)?;
            let value = eval_at(cx, env, data.value, next)?;
            cast_of(cx, (from, to), eq, value, next)
        }
        // A proof, which nothing computes (`lang.md` 1.5).
        Term::Ap(parts) => {
            let data = cx.store.ap(parts).ok_or(CoreError::BadId)?;
            let parts = cx.region().alloc(ApValue {
                family: eval_at(cx, env, data.family, next)?,
                left: eval_at(cx, env, data.left, next)?,
                right: eval_at(cx, env, data.right, next)?,
                eq: eval_at(cx, env, data.eq, next)?,
            });
            Ok(Value::Rigid(Head::Ap(parts), Spine::new()))
        }
    }
}

/// `cast(from, to, e, value)` once its parts are evaluated (`lang.md` 1.5).
/// Where the two types are plainly one, the cast is its value: that is
/// Cast-Reflexivity where evaluation sees it without comparing. A tuple between two
/// tuple types is the tuple of its fields cast, and a constructor between
/// two applications of its `type` is the constructor of its fields cast,
/// where the indices it fixes are plainly the ones the cast gives it. A
/// cast between two function types computes when it is applied. Anything
/// else is a cast that does not compute here, and conversion takes it away
/// where the two types convert.
///
/// # Cost
///
/// One [`plainly_same`] of the two types; for a tuple or a constructor one
/// cast of each field, each with the type of its field evaluated twice.
pub fn cast_of<'r>(
    cx: &Cx<'r>,
    (from, to): (Value<'r>, Value<'r>),
    eq: Value<'r>,
    value: Value<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    if plainly_same(cx, &from, &to, next)? {
        return Ok(value);
    }
    let stuck = |cx: &Cx<'r>| {
        let parts = cx.region().alloc(CastValue {
            from,
            to,
            eq,
            value,
        });
        Value::Rigid(Head::Cast(parts), Spine::new())
    };
    let one = force_at(cx, from, next)?;
    let other = force_at(cx, to, next)?;
    match (&one, &other, force_at(cx, value, next)?) {
        (Value::TupleTy(mine, _), Value::TupleTy(theirs, _), Value::Tuple(_, fields)) => {
            match cast_fields(cx, (mine, theirs), eq, &fields, next)? {
                Some(cast) => Ok(Value::Tuple(Lazy::ready(cx.region(), other), cast)),
                None => Ok(stuck(cx)),
            }
        }
        (Value::TypeCon(..), Value::TypeCon(..), Value::Ctor(ctor, args, ..)) => {
            match cast_constructor(cx, (&one, &other), eq, (ctor, &args), next)? {
                Some((cast, true)) => Ok(cast),
                _ => Ok(stuck(cx)),
            }
        }
        _ => Ok(stuck(cx)),
    }
}

/// The fields of a tuple cast from the telescope `mine` to `theirs`, one at
/// a time: each field from its type at the earlier fields as they were to
/// its type at the earlier fields cast, along the field of `equal` that the row
/// of two tuple types gives it (`lang.md` 1.5). `None` where the two
/// telescopes are of two lengths.
fn cast_fields<'r>(
    cx: &Cx<'r>,
    (mine, theirs): (&Closure<'r>, &Closure<'r>),
    eq: Value<'r>,
    fields: &[Value<'r>],
    depth: u32,
) -> Result<Option<Args<'r>>, CoreError> {
    let source = cx
        .store
        .telescope(mine.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let target = cx
        .store
        .telescope(theirs.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if source.len() != target.len() || source.len() != fields.len() {
        return Ok(None);
    }
    let cast = cast_telescope(
        cx,
        (&mine.env, &source),
        (&theirs.env, &target),
        eq,
        fields,
        depth,
    )?;
    Ok(Some(cx.region().run(cast)))
}

/// Each of `values` cast from the type its binder has in `from`, at the
/// values before it, to the type its binder has in `to`, at the values
/// before it cast, along the field of `eq` at its place, named as in `from`
/// and applied to the values before it (`lang.md` 1.5). It is the walk of a
/// cast through a telescope that the rows of two tuple types, of two
/// applications of one `type` and of two function types share.
///
/// # Cost
///
/// For each value, its two types evaluated, one projection and one
/// application of `eq`, and one [`cast_of`].
fn cast_telescope<'r>(
    cx: &Cx<'r>,
    (from_env, from): (&Env<'r>, &[lus_term::term::Binder]),
    (to_env, to): (&Env<'r>, &[lus_term::term::Binder]),
    eq: Value<'r>,
    values: &[Value<'r>],
    depth: u32,
) -> Result<Vec<Value<'r>>, CoreError> {
    let mut cast = Vec::with_capacity(values.len());
    for (place, ((value, mine), theirs)) in values.iter().zip(from).zip(to).enumerate() {
        let before = values.get(..place).unwrap_or_default();
        let source = eval_at(
            cx,
            &from_env.extend(cx.region(), before.iter().cloned()),
            mine.ty,
            depth,
        )?;
        let target = eval_at(
            cx,
            &to_env.extend(cx.region(), cast.iter().cloned()),
            theirs.ty,
            depth,
        )?;
        let proof = project_at(cx, eq, count(place), mine.name, depth)?;
        let proof = match place {
            0 => proof,
            _ => apply_at(cx, proof, cx.region().run(before.to_vec()), depth)?,
        };
        cast.push(cast_of(cx, (source, target), proof, *value, depth)?);
    }
    Ok(cast)
}

/// A constructor cast between two applications of its `type`: the
/// constructor at the parameters of the target, with each field cast along
/// the field of `equal` its constructor gives (`lang.md` 1.5), and whether the
/// indices it then fixes are plainly the target's. `None` where the two are
/// no applications of the constructor's `type`.
///
/// # Cost
///
/// For each field, its type evaluated at the source and at the target and
/// one cast of it; for each index, its value at the cast fields and one
/// [`plainly_same`] against the target's.
pub(crate) fn cast_constructor<'r>(
    cx: &Cx<'r>,
    (from, to): (&Value<'r>, &Value<'r>),
    eq: Value<'r>,
    (ctor, args): (CtorId, &[Value<'r>]),
    depth: u32,
) -> Result<Option<(Value<'r>, bool)>, CoreError> {
    let (Value::TypeCon(id, mine, mine_levels), Value::TypeCon(other, theirs, their_levels)) =
        (from, to)
    else {
        return Ok(None);
    };
    let decl = cx.signature.ctor(ctor).ok_or(CoreError::BadId)?;
    if id != other || decl.type_con != *id {
        return Ok(None);
    }
    let owner = cx.signature.type_con(*id).ok_or(CoreError::BadId)?;
    let params = cx.store.telescope_len(owner.own_params) as usize;
    let binders = cx
        .store
        .telescope(decl.own_fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if args.len() != params.saturating_add(binders.len())
        || mine.len() < params
        || theirs.len() < params
    {
        return Ok(None);
    }
    let fields = &args[params..];
    // The equality of the fields of this constructor at the two parameters.
    let of_ctor = project_at(cx, eq, decl.number, decl.name, depth)?;
    let source =
        former_env(cx, *id, *mine_levels).extend(cx.region(), mine[..params].iter().cloned());
    let target =
        former_env(cx, *other, *their_levels).extend(cx.region(), theirs[..params].iter().cloned());
    let cast = cast_telescope(
        cx,
        (&source, &binders),
        (&target, &binders),
        of_ctor,
        fields,
        depth,
    )?;
    // The indices the constructor fixes at the target's parameters and the
    // cast fields, against the target's own.
    let under = target.extend(cx.region(), cast.iter().cloned());
    let mut fits = true;
    for (term, index) in cx
        .store
        .terms(decl.own_result_indices)
        .to_vec()
        .into_iter()
        .zip(theirs.iter().skip(params))
    {
        let fixed = eval_at(cx, &under, term, depth)?;
        if !plainly_same(cx, &fixed, index, depth)? {
            fits = false;
        }
    }
    let mut whole = theirs[..params].to_vec();
    whole.extend(cast);
    // The constructor at the levels of the type it is cast to (`lang.md` 1.4).
    Ok(Some((
        Value::Ctor(ctor, cx.region().run(whole), *their_levels),
        fits,
    )))
}

/// A cast between two function types applied to `arguments`, the parameters of
/// the target: each argument cast back to the source's parameter in order,
/// along the fields of `equal` the row of two function types gives, then the
/// function applied to them and its result cast forward (`lang.md` 1.5).
/// `None` where the two are not function types of one count and one kind.
fn cast_applied<'r>(
    cx: &Cx<'r>,
    cast: &CastValue<'r>,
    args: &Args<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let (Value::Pi(mine, one), Value::Pi(theirs, other)) = (
        force_at(cx, cast.from, depth)?,
        force_at(cx, cast.to, depth)?,
    ) else {
        return Ok(None);
    };
    let source = cx
        .store
        .telescope(mine.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let target = cx
        .store
        .telescope(theirs.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if one != other || source.len() != target.len() || args.len() != source.len() {
        return Ok(None);
    }
    // Each argument goes back, from the target's binder to the source's.
    let back = cast_telescope(
        cx,
        (&theirs.env, &target),
        (&mine.env, &source),
        cast.eq,
        args,
        depth,
    )?;
    let back = cx.region().run(back);
    let from = close_body(cx, &mine, &back, depth)?;
    let to = close_body(cx, &theirs, args, depth)?;
    let proof = project_at(cx, cast.eq, count(args.len()), Name(0), depth)?;
    let proof = apply_at(cx, proof, *args, depth)?;
    let result = apply_at(cx, cast.value, back, depth)?;
    cast_of(cx, (from, to), proof, result, depth).map(Some)
}

/// How deep [`plainly_same`] reads before it says no.
const PLAIN_DEPTH: u32 = 32;

/// Whether two values are one by their forms alone, with nothing compared
/// past what their heads say: the same variable or global applied to
/// arguments that are plainly one, the same former or constructor so
/// applied, one literal, a sort at one level, one closure. It is a part of
/// conversion that needs no unknown solved and no level written, so
/// evaluation may ask it; a `false` says nothing.
///
/// # Cost
///
/// Forces each node it reads, and reads at most [`PLAIN_DEPTH`] levels of
/// the two values.
pub fn plainly_same<'r>(
    cx: &Cx<'r>,
    left: &Value<'r>,
    right: &Value<'r>,
    depth: u32,
) -> Result<bool, CoreError> {
    plain_at(cx, left, right, depth, 0)
}

fn plain_at<'r>(
    cx: &Cx<'r>,
    left: &Value<'r>,
    right: &Value<'r>,
    depth: u32,
    walked: u32,
) -> Result<bool, CoreError> {
    if walked >= PLAIN_DEPTH {
        return Ok(false);
    }
    let walked = walked.saturating_add(1);
    let left = force_at(cx, *left, depth)?;
    let right = force_at(cx, *right, depth)?;
    let all = |xs: &[Value<'r>], ys: &[Value<'r>]| -> Result<bool, CoreError> {
        if xs.len() != ys.len() {
            return Ok(false);
        }
        for (x, y) in xs.iter().zip(ys) {
            if !plain_at(cx, x, y, depth, walked)? {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let spines = |xs: &Spine<'r>, ys: &Spine<'r>| -> Result<bool, CoreError> {
        if xs.len() != ys.len() {
            return Ok(false);
        }
        for (x, y) in xs.iter().zip(ys.iter()) {
            match (x, y) {
                (Elim::App(xs), Elim::App(ys)) => {
                    if !all(xs, ys)? {
                        return Ok(false);
                    }
                }
                (Elim::Proj(a, _), Elim::Proj(b, _)) if a == b => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    };
    let same_closure = |a: &Closure<'r>, b: &Closure<'r>| {
        a.telescope == b.telescope && a.body == b.body && a.env.address() == b.env.address()
    };
    Ok(match (&left, &right) {
        (Value::Rigid(Head::Var(a), xs), Value::Rigid(Head::Var(b), ys)) => {
            a == b && spines(xs, ys)?
        }
        (Value::Rigid(Head::Global(a, ..), xs), Value::Rigid(Head::Global(b, ..), ys)) => {
            a == b && spines(xs, ys)?
        }
        (Value::TypeCon(a, xs, ..), Value::TypeCon(b, ys, ..)) => a == b && all(xs, ys)?,
        (Value::Ctor(a, xs, ..), Value::Ctor(b, ys, ..)) => a == b && all(xs, ys)?,
        (Value::Nat(a), Value::Nat(b)) => a == b,
        (Value::Integer(a, x), Value::Integer(b, y)) => a == b && x == y,
        (Value::Str(a), Value::Str(b)) => a == b,
        (Value::Sort(a, _), Value::Sort(b, _)) => a == b,
        (Value::Array(a), Value::Array(b)) => {
            plain_at(cx, &a.0, &b.0, depth, walked)? && plain_at(cx, &a.1, &b.1, depth, walked)?
        }
        (Value::Pi(a, x), Value::Pi(b, y)) => x == y && same_closure(a, b),
        (Value::Lam(a), Value::Lam(b)) => same_closure(a, b),
        (Value::TupleTy(a, x), Value::TupleTy(b, y)) => x == y && same_closure(a, b),
        _ => false,
    })
}

/// A built-in form of memory with its parts evaluated. Nothing computes on
/// one: every form stays as it is written (`lang.md` 2.10).
fn form_parts<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    form: Form,
    depth: u32,
) -> Result<FormValue<'r>, CoreError> {
    Ok(match form {
        Form::Cell(ty) => FormValue::Cell(eval_at(cx, env, ty, depth)?),
        Form::Frame(at) => FormValue::Frame(eval_at(cx, env, at, depth)?),
        Form::End(frame, access) => FormValue::End(
            eval_at(cx, env, frame, depth)?,
            eval_at(cx, env, access, depth)?,
        ),
        Form::Field(at, field, name) => FormValue::Field(eval_at(cx, env, at, depth)?, field, name),
        Form::Arm(at, ctor, field) => FormValue::Arm(eval_at(cx, env, at, depth)?, ctor, field),
        // Read by `eval_at`, which gives the address itself.
        Form::View(..) | Form::Outer(..) => return Err(CoreError::Malformed),
        Form::Cut(access) => FormValue::Cut(eval_at(cx, env, access, depth)?),
        Form::Begin(at, access, ctor) => FormValue::Begin(
            eval_at(cx, env, at, depth)?,
            eval_at(cx, env, access, depth)?,
            ctor,
        ),
        Form::Mend(content, parts) => FormValue::Mend(
            eval_at(cx, env, content, depth)?,
            eval_list(cx, env, cx.store.terms(parts), depth)?,
        ),
        Form::Empty(access, parts) => FormValue::Empty(
            eval_at(cx, env, access, depth)?,
            eval_list(cx, env, cx.store.terms(parts), depth)?,
        ),
        Form::Bytes(id) => FormValue::Bytes(id),
        Form::Frozen(id) => FormValue::Frozen(id),
        Form::ConstantRef(id) => FormValue::ConstantRef(id),
        Form::ConstantFrozen(id) => FormValue::ConstantFrozen(id),
        Form::ValueRef(ty, value) => FormValue::ValueRef(
            eval_at(cx, env, ty, depth)?,
            eval_at(cx, env, value, depth)?,
        ),
        Form::ValueFrozen(ty, value) => FormValue::ValueFrozen(
            eval_at(cx, env, ty, depth)?,
            eval_at(cx, env, value, depth)?,
        ),
        Form::Sized(list, proof) => FormValue::Sized(
            eval_at(cx, env, list, depth)?,
            eval_at(cx, env, proof, depth)?,
        ),
        Form::At(at, values) => FormValue::At(
            eval_at(cx, env, at, depth)?,
            eval_list(cx, env, cx.store.terms(values), depth)?,
        ),
    })
}

/// A built-in form of memory as a value.
///
/// # Cost
///
/// Constant: one allocation of the form.
pub fn form_value<'r>(region: &'r Region, form: FormValue<'r>) -> Value<'r> {
    Value::Rigid(Head::Form(region.alloc(form)), Spine::new())
}

/// `[a, b]` as the prelude's list of its elements.
fn list_value<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    elem: TermId,
    items: Range<TermId>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    let builtins = cx.signature.builtins();
    let (Some(nil), Some(cons)) = (
        builtins.ctor(Known::PreludeListNil),
        builtins.ctor(Known::PreludeListPrepend),
    ) else {
        return Err(CoreError::Malformed);
    };
    let elem = eval_at(cx, env, elem, depth)?;
    let items = eval_list(cx, env, cx.store.terms(items), depth)?;
    // One mention of the list, whose every cell is of one type (`lang.md`
    // 1.4).
    let levels = crate::make::ctor_levels(cx, nil);
    let mut list = Value::Ctor(nil, cx.region().run([elem]), levels);
    for item in items.iter().rev() {
        list = Value::Ctor(cons, cx.region().run([elem, *item, list]), levels);
    }
    Ok(list)
}

/// Every term of a list, in order, as one shared run of values.
fn eval_list<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    terms: &[TermId],
    depth: u32,
) -> Result<Args<'r>, CoreError> {
    // Arguments that are the whole run of a block of the environment, in
    // order, are that run: a call that passes on what it was given shares it.
    let var = |term: &TermId| match cx.store.term(*term) {
        Some(Term::Var(ix)) => Some(ix.0),
        _ => None,
    };
    if let [first, rest @ ..] = terms
        && !rest.is_empty()
        && let Some(outer) = var(first)
        && (1u32..)
            .zip(rest)
            .all(|(at, term)| var(term).is_some_and(|ix| ix.checked_add(at) == Some(outer)))
        && let Some(run) = env.run_at(Ix(outer), terms.len())
    {
        return Ok(run);
    }
    // A short list goes into its run straight from the stack: a `ArrayList` would
    // be allocated and copied into the run, which most calls do not need.
    let one = |term: TermId| eval_at(cx, env, term, depth);
    Ok(match terms {
        [] => no_values(),
        [a] => cx.region().run([one(*a)?]),
        [a, b] => cx.region().run([one(*a)?, one(*b)?]),
        [a, b, c] => cx.region().run([one(*a)?, one(*b)?, one(*c)?]),
        [a, b, c, d] => cx.region().run([one(*a)?, one(*b)?, one(*c)?, one(*d)?]),
        _ => {
            let mut values = Vec::with_capacity(terms.len());
            for term in terms {
                values.push(one(*term)?);
            }
            cx.region().run(values)
        }
    })
}

/// A shared run of no values.
fn no_values<'r>() -> Args<'r> {
    Thin::empty()
}

/// A global: glued when it has a body and may be unfolded, stuck otherwise.
/// An action is stuck whatever its body: a call of it never reduces (rule 6
/// of `lang.md` 1.3). A constant unfolds to its value form as a type names
/// it, an array in it the list of its full cells (`lang.md` 2.10): a type
/// keeps its name, and a step that needs what it holds unfolds it.
///
/// # Cost
///
/// Constant: it makes a glued value over the cell of the global, which is the
/// same at every mention, so the body is evaluated at most once until what it
/// rests on changes ([`Cx::signature_mut`], a solved meta, a rewrite of the
/// store). It does not evaluate the body here.
///
/// # Mirrors
///
/// `lus_kernel::eval::unfoldable` checks this again: a global is glued to its
/// body only when transparent, with a body, and no action (`lang.md` 1.3).
///
/// # Called by
///
/// [`eval_at`], [`builtin_call`].
pub(crate) fn global_value<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    levels: Levels<'r>,
) -> Result<Value<'r>, CoreError> {
    let decl = cx.signature.global(id).ok_or(CoreError::BadId)?;
    match (decl.presence(), decl.unfold) {
        // A lemma never unfolds: its value is a proof, and no rule reads one
        // (`lang.md` 1.5).
        (Some(body), Unfold::Transparent)
            if !cx.signature.is_action(id) && !cx.signature.is_lemma(id) =>
        {
            Ok(Value::Unfold(
                UnfoldHead::Global(id, levels),
                Spine::new(),
                cx.global_work(id, body, levels),
            ))
        }
        _ => Ok(Value::Rigid(Head::Global(id, levels), Spine::new())),
    }
}

/// The levels a mention of `id` whose instance writes the sorts `written`
/// stands at, read in `env` (`lang.md` 1.4). An empty instance is the global
/// at its own levels, which `env` may rename too: a mention of a definition
/// in its own body, read at an instance of it.
///
/// # Cost
///
/// Nothing for an empty instance read at no instance. Otherwise one read of
/// each sort, or of each own level, a binary search of each in what `env`
/// renames, and a run of that many levels in the region.
pub(crate) fn mention_levels<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    id: GlobalId,
    written: lus_term::term::Range<TermId>,
) -> Result<Levels<'r>, CoreError> {
    let own = cx
        .signature
        .level_context(id)
        .map(|scheme| scheme.levels.as_slice());
    instance_levels(cx, env, own, written)
}

/// The levels a mention of the former `id`, or of one of its constructors,
/// whose instance writes the sorts `written` stands at, read in `env`
/// (`lang.md` 1.4). An empty instance is the former as the checker writes
/// it, and stays empty, but where `env` reads the former's own declaration
/// at an instance.
///
/// # Cost
///
/// As [`mention_levels`].
///
/// # Called by
///
/// [`eval_at`].
pub(crate) fn former_levels<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    id: lus_term::ids::TypeConId,
    written: lus_term::term::Range<TermId>,
) -> Result<Levels<'r>, CoreError> {
    let own = cx
        .signature
        .former_context(id)
        .map(|scheme| scheme.levels.as_slice());
    instance_levels(cx, env, own, written)
}

/// The declaration of a former read at a mention: its terms, and the
/// environment that reads them at the levels of the mention (`lang.md` 1.4).
/// The parameters and the indices are read under it with the parameters
/// pushed, and the level of the type is the mention's.
#[derive(Clone, Copy, Debug)]
pub struct FormerRead<'r> {
    /// The parameters.
    pub params: lus_term::ids::TelescopeId,
    /// The indices, under the parameters.
    pub indices: lus_term::ids::TelescopeId,
    /// The level of the type at the mention.
    pub level: lus_term::ids::LevelId,
    /// What the terms are read in, before any parameter is pushed.
    pub env: Env<'r>,
}

/// The declaration of a constructor read at a mention, as [`FormerRead`]:
/// the fields stand under the parameters pushed onto `env`, and the indices
/// of the result under the parameters and the fields.
#[derive(Clone, Copy, Debug)]
pub struct CtorRead<'r> {
    /// The former it belongs to.
    pub type_con: lus_term::ids::TypeConId,
    /// The fields.
    pub fields: lus_term::ids::TelescopeId,
    /// The indices of the result.
    pub result_indices: lus_term::term::Range<TermId>,
    /// What the terms are read in, before any parameter is pushed.
    pub env: Env<'r>,
}

/// The declaration of the former `id` read at the mention whose instance is
/// `levels` (`lang.md` 1.4). The empty instance reads it at the levels of its
/// own statement: inside that statement, and in the check of the declaration
/// itself.
///
/// # Cost
///
/// A lookup, and [`former_env`].
pub fn read_former<'r>(
    cx: &Cx<'r>,
    id: lus_term::ids::TypeConId,
    levels: Levels<'r>,
) -> Result<FormerRead<'r>, CoreError> {
    let decl = cx.signature.type_con(id).ok_or(CoreError::BadId)?;
    let env = former_env(cx, id, levels);
    Ok(FormerRead {
        params: decl.own_params,
        indices: decl.own_indices,
        level: env.stands_at(cx, decl.own_level),
        env,
    })
}

/// The declaration of the constructor `id` read at the mention whose
/// instance is `levels`, as [`read_former`].
///
/// # Cost
///
/// As [`read_former`].
pub fn read_ctor<'r>(
    cx: &Cx<'r>,
    id: lus_term::ids::CtorId,
    levels: Levels<'r>,
) -> Result<CtorRead<'r>, CoreError> {
    let decl = cx.signature.ctor(id).ok_or(CoreError::BadId)?;
    Ok(CtorRead {
        type_con: decl.type_con,
        fields: decl.own_fields,
        result_indices: decl.own_result_indices,
        env: former_env(cx, decl.type_con, levels),
    })
}

/// The environment the declaration of the former `id` is read in, at the
/// levels `levels` a value of it stands at (`lang.md` 1.4): its parameters
/// and its fields are pushed onto it. With no levels it renames nothing.
///
/// # Cost
///
/// Constant: one node where it renames.
///
/// # Called by
///
/// [`crate::check::typing::field_type_at`], `crate::check::typing::ctor_branch`,
/// `lus_elab::inductive::apply_constructor`.
pub fn former_env<'r>(cx: &Cx<'r>, id: lus_term::ids::TypeConId, levels: Levels<'r>) -> Env<'r> {
    if levels.is_empty() {
        return Env::empty();
    }
    match cx.signature.former_context(id) {
        Some(scheme) => Env::at_levels(
            cx.region,
            &scheme.levels,
            levels,
            &scheme.inner,
            scheme.mark,
        ),
        None => Env::empty(),
    }
}

/// The levels of an instance that writes `written`, of a declaration whose
/// own levels are `own`, read in `env`.
fn instance_levels<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    own: Option<&[lus_term::ids::LevelId]>,
    written: lus_term::term::Range<TermId>,
) -> Result<Levels<'r>, CoreError> {
    if written.is_empty() {
        if !env.renames_levels() {
            return Ok(Levels::empty());
        }
        let Some(own) = own else {
            return Ok(Levels::empty());
        };
        if own.iter().all(|&level| env.stands_at(cx, level) == level) {
            return Ok(Levels::empty());
        }
        let made: Vec<LevelId> = own.iter().map(|&level| env.stands_at(cx, level)).collect();
        return Ok(cx.region.run(made));
    }
    let mut levels = Vec::with_capacity(written.len() as usize);
    for &sort in cx.store.terms(written) {
        match cx.store.term(sort) {
            Some(Term::Sort(level, _)) => levels.push(env.stands_at(cx, level)),
            _ => return Err(CoreError::Malformed),
        }
    }
    Ok(cx.region.run_of(&levels))
}

/// The environment the body and the type of `id` are read in at the levels
/// `levels`: each own level of it at the level of its place in `levels`
/// (`lang.md` 1.4).
///
/// # Cost
///
/// Nothing for its own levels; otherwise [`Env::at_levels`].
pub fn levels_env<'r>(cx: &Cx<'r>, id: GlobalId, levels: Levels<'r>) -> Env<'r> {
    match cx.signature.level_context(id) {
        Some(scheme) if !levels.is_empty() => Env::at_levels(
            cx.region,
            &scheme.levels,
            levels,
            &scheme.inner,
            scheme.mark,
        ),
        _ => Env::empty(),
    }
}

/// A local function. A transparent one is glued to its body; an `unbounded`
/// one is rigid and never unfolds (`lang.md` 2.14).
///
/// An unapplied local function is a value: there is nothing to compute until
/// it is called, so `force` stops at one and `apply` is what runs its body.
/// This is what the order of its binders asks for: the body stands under the
/// binders and then the function itself, and no closure can extend
/// an environment with the arguments and then one value more.
///
/// # Cost
///
/// Constant time: one lookup of the function and one lazy cell, which runs
/// nothing until it is forced.
pub(crate) fn fix_value<'r>(
    cx: &Cx<'r>,
    id: FixId,
    env: &Env<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let data = cx.store.fix_data(id).ok_or(CoreError::BadId)?;
    if data.unfold == Unfold::Opaque {
        return Ok(Value::Rigid(Head::Fix(id, *env), Spine::new()));
    }
    // A loop of no state is called as soon as it is written (`lang.md` 2.14),
    // so its work is its body. A function waits for `apply`, even one of no
    // parameter (`lang.md` 2.3), and `force` leaves it.
    let work = Lazy::new(cx.region(), Work::Fix(id, *env, no_values()));
    Ok(Value::Unfold(UnfoldHead::Fix(id, *env), Spine::new(), work))
}

/// The body of a transparent local function with its arguments. The
/// environment gets the binders and then the function itself, which is index
/// zero in the body.
///
/// # Cost
///
/// One extension of the environment with the arguments and the function
/// itself (constant, through [`Env::extend_shared`]) and one [`eval_at`] of the
/// body: the cost of that evaluation, once per call of the function.
///
/// # Called by
///
/// `crate::value::Lazy::run`.
pub(crate) fn apply_fix<'r>(
    cx: &Cx<'r>,
    id: FixId,
    made_in: &Env<'r>,
    args: Args<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    let data = cx.store.fix_data(id).ok_or(CoreError::BadId)?;
    if cx.store.telescope_len(data.telescope) as usize != args.len() {
        return Err(CoreError::Arity);
    }
    let itself = fix_value(cx, id, made_in, next)?;
    let env = made_in
        .extend_shared(cx.region(), &args)
        .push(cx.region(), itself);
    eval_at(cx, &env, data.body, next)
}

/// True while a glued local function is waiting for its arguments. Forcing it
/// would be calling a function that was not called. Only a loop of no state
/// is called where it is written (`lang.md` 2.14); a function of no parameter
/// waits for its `()` (`lang.md` 2.3).
fn fix_is_waiting<'r>(cx: &Cx<'r>, id: FixId, spine: &Spine<'r>) -> bool {
    let Some(data) = cx.store.fix_data(id) else {
        return false;
    };
    spine.is_empty()
        && (data.kind == FixKind::Function || cx.store.telescope_len(data.telescope) > 0)
}

/// A constructor applied to what it holds. `zero` and `successor` of the builtins
/// make a closed number instead (`lang.md` 2.11); when they are not set, no
/// rule of theirs fires.
///
/// `successor` reads what it holds as a closed number when it is one, so that
/// `successor(pow2_64)` is one step. It runs no call to find out: `successor(natural_sum(a1, b))`
/// is the body of `natural_sum`, and running the inner call there would unfold
/// `natural_sum(2000, b)` into two thousand nested `successor` at once. When what it holds
/// is no number now, the value inside the constructor stays the one that was
/// written, so nothing is unfolded in what a reader sees.
fn ctor_value<'r>(
    cx: &Cx<'r>,
    id: CtorId,
    args: Args<'r>,
    levels: Levels<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    let (params, fields) = ctor_arity(cx, id)?;
    // A constructor that was given more than it takes is a term that cannot
    // be: the value of the field after the last one would be anybody's guess.
    if args.len() > params.saturating_add(fields) {
        return Err(CoreError::Malformed);
    }
    let builtins = cx.signature.builtins();
    if builtins.ctor(Known::PreludeNaturalZero) == Some(id) && args.is_empty() {
        return Ok(Value::Nat(cx.region().nat(BigUint::ZERO)));
    }
    if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(id)
        && let [only] = args.as_ref()
        && let Some(value) = closed_number(cx, *only, depth)?
    {
        return Ok(Value::Nat(
            cx.region().nat(nat::add(&value, &BigUint::from(1u32))),
        ));
    }
    Ok(Value::Ctor(id, args, levels))
}

/// A value of type `Natural` as the closed number it is now, in binary
/// (`lang.md` 2.11), or `None`.
///
/// It sees through what costs nothing to see through: a solved meta, a local
/// definition, a constant such as `pow2_64`, a `successor` layer, and a call of
/// `natural_sum`, `truncated_difference`, `natural_product`, `natural_total_quotient`, `natural_total_remainder`, `half`, `power_of_two` or `natural` whose
/// arguments are numbers. Any other call
/// is not run. Running it would be counting in unary: the body of `natural_sum`
/// gives `successor` of a call of `natural_sum`, one layer for each unit of the first
/// argument.
///
/// # Mirrors
///
/// `lus_kernel::eval::closed_number` checks this again: the closed number a
/// value reads as (`lang.md` 2.11).
fn closed_number<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    depth: u32,
) -> Result<Option<BigUint>, CoreError> {
    let mut layers = BigUint::ZERO;
    let mut current = value;
    // How deep the walk stands: one more for each call it unfolds. A
    // `successor` layer is peeled in the loop and costs no depth, so the
    // closed length of a long list, a chain as long as the list, is a
    // number as the same length written as a literal is.
    let mut depth = depth;
    loop {
        if depth >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let step = depth.saturating_add(1);
        // A name stands for a constructor the checker built over a smaller
        // value, which would be a number already had it been closed: the
        // walk stops there, and does not go down every name of the chain
        // (`lang.md` 4.2).
        if let Value::Rigid(Head::Var(level), spine) = &current
            && spine.is_empty()
            && cx.is_name(*level)
        {
            return Ok(None);
        }
        let builtins = cx.signature.builtins();
        match force_at_with(cx, current, step, Unfolding::No)? {
            Value::Nat(number) => return Ok(Some(nat::add(&number, &layers))),
            Value::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeNaturalZero) == Some(id) && args.is_empty() =>
            {
                return Ok(Some(layers));
            }
            Value::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(id) =>
            {
                match args.as_ref() {
                    [only] => {
                        layers = nat::add(&layers, &BigUint::from(1u32));
                        current = *only;
                    }
                    _ => return Ok(None),
                }
            }
            // A constant takes no argument, so unfolding it runs no call.
            glued @ Value::Unfold(UnfoldHead::Global(..), _, _) if glued_constant(&glued) => {
                current = force_at(cx, glued, step)?;
                depth = step;
            }
            Value::Unfold(UnfoldHead::Global(id, levels), spine, glued) => {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok(None);
                };
                match builtin_call(cx, (id, levels), args, step)? {
                    Some(Value::Nat(number)) => return Ok(Some(nat::add(&number, &layers))),
                    Some(_) => return Ok(None),
                    // A function the checker knows by name is not run: the
                    // body of `natural_sum` counts in unary.
                    None if cx.known_of(id).is_some() => return Ok(None),
                    None if !args_closed(cx, args, step)? => return Ok(None),
                    None => {}
                }
                // Any other call is read by what it computes to, a function
                // of the program on closed arguments (`lang.md` 3.1): its
                // body runs, and what it gives is read again. A call stuck
                // on what is not closed is no number.
                let unfolded = force_at(
                    cx,
                    Value::Unfold(UnfoldHead::Global(id, levels), spine, glued),
                    step,
                )?;
                if matches!(unfolded, Value::Unfold(UnfoldHead::Global(..), _, _)) {
                    return Ok(None);
                }
                current = unfolded;
                depth = step;
            }
            // `self` of a definition, a loop or a local function, on closed
            // arguments, is read the same way.
            fix @ Value::Unfold(UnfoldHead::Fix(..), _, _) => {
                let Value::Unfold(_, spine, _) = &fix else {
                    return Ok(None);
                };
                let closed = match spine.as_slice() {
                    [Elim::App(args)] => args_closed(cx, args, step)?,
                    _ => false,
                };
                if !closed {
                    return Ok(None);
                }
                let unfolded = force_at(cx, fix, step)?;
                if matches!(unfolded, Value::Unfold(UnfoldHead::Fix(..), _, _)) {
                    return Ok(None);
                }
                current = unfolded;
                depth = step;
            }
            _ => return Ok(None),
        }
    }
}

/// True when every argument is closed: a number, a literal, a constructor
/// of closed values, or a call on closed values. A call on an argument that
/// is not closed is not run: its body would count in unary on it.
///
/// The walk keeps the values still to read on a list of its own, so a long
/// chain of constructors, `successor` of `successor` a million times, is
/// read in a loop and not a recursion: its length is no depth.
///
/// # Cost
///
/// One [`force_at_with`] of each value it reaches through constructors and
/// the arguments of calls, until one is not closed.
fn args_closed<'r>(cx: &Cx<'r>, args: &[Value<'r>], depth: u32) -> Result<bool, CoreError> {
    let mut todo: Vec<Value<'r>> = args.to_vec();
    while let Some(value) = todo.pop() {
        match force_at_with(cx, value, depth, Unfolding::No)? {
            Value::Nat(_) | Value::Integer(..) => {}
            Value::Ctor(_, args, ..) => todo.extend(args.iter().copied()),
            Value::Unfold(UnfoldHead::Global(..) | UnfoldHead::Fix(..), spine, _) => {
                match spine.as_slice() {
                    [] => {}
                    [Elim::App(args)] => todo.extend(args.iter().copied()),
                    _ => return Ok(false),
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// True for a glued global with nothing applied to it.
fn glued_constant<'r>(value: &Value<'r>) -> bool {
    matches!(value, Value::Unfold(UnfoldHead::Global(..), spine, _) if spine.is_empty())
}

/// An argument of a builtin as a closed number, when it is one: forced, and
/// then read by [`closed_number`], since a forced value may be `successor` of one.
///
/// # Cost
///
/// One [`force_at`] and one [`closed_number`], which forces layer by layer
/// through `successor` and reads a call of a builtin on numbers: linear in the
/// `successor` layers it meets, and in the bits of the numbers it adds.
///
/// # Called by
///
/// [`repeat_of`], [`cells_of`], [`builtin_call`].
pub(crate) fn number_of<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    depth: u32,
) -> Result<Option<BigUint>, CoreError> {
    let forced = force_at(cx, value, depth)?;
    closed_number(cx, forced, depth)
}

/// The type, the count and the copy of a call `replicate(T, n, item)` with
/// `n` a closed number, read as it is written: the call is not unfolded, so
/// a long repeat is never its cells (`lang.md` 2.11). [`cells_of`] reads a
/// repeat the same way, off the value it forced for a write.
///
/// # Cost
///
/// One [`force_at_with`] without unfolding and one [`number_of`] of the count.
/// It reads the call as it is written: no cell is built, however long the
/// repeat.
///
/// # Called by
///
/// [`builtin_call`], [`crate::index_unify::occurs`],
/// `crate::conv::Conversion::values`, `lus_decide::proof::closed_value`.
pub fn repeat_of<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<(Value<'r>, BigUint, Value<'r>)>, CoreError> {
    let Some(replicate) = cx.signature.builtins().global(Known::PreludeReplicate) else {
        return Ok(None);
    };
    let Value::Unfold(UnfoldHead::Global(id, ..), spine, _) =
        force_at_with(cx, *value, depth, Unfolding::No)?
    else {
        return Ok(None);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    let (true, [elem, count, item]) = (id == replicate, args.as_ref()) else {
        return Ok(None);
    };
    Ok(number_of(cx, *count, depth)?.map(|count| (*elem, count, *item)))
}

/// A list read as it is written: a repeat of a closed count, with the
/// writes at closed indices that `update` made over it, the last first.
///
/// # Invariants
///
/// `writes` holds each write in the order it was found, the last made first,
/// so [`Cells::at`] takes the first match as the current content.
pub struct Cells<'r> {
    /// How many cells the list has.
    pub count: BigUint,
    /// What each cell holds that no write reached.
    pub item: Value<'r>,
    /// Each write, its index and the content written, the last first.
    pub writes: Vec<(BigUint, Value<'r>)>,
}

impl<'r> Cells<'r> {
    /// The content at a closed index: the last write there, or the copy,
    /// and `None` past the end, where `content_at` gives `.Uninitialized`.
    ///
    /// # Cost
    ///
    /// Linear in the number of writes: it scans them for the index.
    pub fn at(&self, index: &BigUint) -> Option<Value<'r>> {
        if *index >= self.count {
            return None;
        }
        let written = self.writes.iter().find(|(at, _)| at == index);
        Some(written.map_or_else(|| self.item, |(_, content)| *content))
    }
}

/// The cells of a call `update(T, c, i, v)` with `i` a closed number, over a
/// list whose cells are read the same way, down to a repeat of a closed
/// count (`lang.md` 2.11). No call is unfolded, so a long list with a write
/// in it is never its cells.
///
/// # Cost
///
/// Walks the chain of `update` calls from the outermost write down to the
/// repeat: one [`force_at_with`] per step, which reads both a write and the
/// repeat, as [`repeat_of`] reads it, off the one forced value; one
/// [`number_of`] per index and for the count, and one unit of the work
/// budget per write. Linear in the number of writes over the repeat. It
/// never builds a cell.
///
/// # Called by
///
/// [`builtin_call`], `lus_elab::memory::runs_apart`,
/// `lus_decide::proof::computed`.
pub fn cells_of<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<Cells<'r>>, CoreError> {
    let builtins = cx.signature.builtins();
    let (replicate, update) = (
        builtins.global(Known::PreludeReplicate),
        builtins.global(Known::PreludeUpdate),
    );
    if replicate.is_none() && update.is_none() {
        return Ok(None);
    }
    let mut writes = Vec::new();
    let mut current = *value;
    loop {
        let Value::Unfold(UnfoldHead::Global(id, ..), spine, _) =
            force_at_with(cx, current, depth, Unfolding::No)?
        else {
            return Ok(None);
        };
        let [Elim::App(args)] = spine.as_slice() else {
            return Ok(None);
        };
        if Some(id) == replicate {
            let [_, count, item] = args.as_ref() else {
                return Ok(None);
            };
            return Ok(number_of(cx, *count, depth)?.map(|count| Cells {
                count,
                item: *item,
                writes,
            }));
        }
        let (true, [_, under, index, content]) = (Some(id) == update, args.as_ref()) else {
            return Ok(None);
        };
        let Some(index) = number_of(cx, *index, depth)? else {
            return Ok(None);
        };
        cx.spend()?;
        writes.push((index, *content));
        current = *under;
    }
}

// ---- eliminations ----------------------------------------------------------

/// A function applied to every argument. The arguments are shared, so a
/// caller with a `ArrayList` writes `Arguments::from(values)`.
///
/// # Cost
///
/// One [`apply_at`] from depth 0: see there.
pub fn apply<'r>(cx: &Cx<'r>, fun: Value<'r>, args: Args<'r>) -> Result<Value<'r>, CoreError> {
    apply_at(cx, fun, args, 0)
}

/// The same, counting from a depth a caller already reached.
///
/// # Cost
///
/// Spends one unit of the work budget. On a `Lam` it checks the arity, extends
/// the environment with the arguments in one node and evaluates the body once
/// ([`eval_at`]): the cost of the body, at every call. On a stuck value it
/// pushes the call on the spine, which copies a spine of two or more
/// ([`crate::value::Spine::push`]); on a glued call it builds a new cell and
/// does not run it. A call of a global with an empty spine tries the builtin
/// rules ([`builtin_call`]) and asks whether the arguments are closed
/// ([`code_given`]), which forces the arguments that may hold a code address
/// and reads the declared type of the global once, then keeps it. A stuck
/// global tries its rule at once. A glued one tries it only where
/// [`arguments_stand`] says reading the arguments runs no call, one
/// [`force_at_with`] each without unfolding; elsewhere the cell of the call
/// tries the rule when it is forced ([`crate::value::Lazy::get`]).
///
/// # Mirrors
///
/// `lus_kernel::eval::apply` checks this again: the call of a value on its
/// arguments (`lang.md` 2.3).
///
/// # Called by
///
/// [`apply`], [`apply_spine`], [`eval_at`].
pub fn apply_at<'r>(
    cx: &Cx<'r>,
    fun: Value<'r>,
    args: Args<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    cx.spend()?;
    let next = depth.saturating_add(1);
    match see_through_local(cx, fun, next)? {
        Value::Lam(closure) => {
            let binders = cx
                .store
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .len();
            // Terms the elaborator made never do this: the surface language
            // has no partial application (`lang.md` 2.3).
            if binders != args.len() {
                return Err(CoreError::Arity);
            }
            let env = closure.env.extend_shared(cx.region, &args);
            eval_at(cx, &env, closure.body, next)
        }
        Value::Rigid(head, mut spine) => {
            if args.is_empty() && is_call_already(cx, &head_fix(&head), &spine) {
                return Ok(Value::Rigid(head, spine));
            }
            // A cast between two function types is a function: applied, it
            // casts its arguments back and its result forward (`lang.md`
            // 1.5).
            if spine.is_empty()
                && let Head::Cast(cast) = &head
                && let Some(value) = cast_applied(cx, cast, &args, next)?
            {
                return Ok(value);
            }
            if spine.is_empty()
                && let Head::Global(id, levels) = &head
                && let Some(value) = builtin_call(cx, (*id, *levels), &args, next)?
            {
                return Ok(value);
            }
            spine.push(cx.region(), Elim::App(args));
            Ok(Value::Rigid(head, spine))
        }
        Value::Flex(meta, mut spine) => {
            spine.push(cx.region(), Elim::App(args));
            Ok(Value::Flex(meta, spine))
        }
        Value::Unfold(head, mut spine, work) => {
            let fix = match &head {
                UnfoldHead::Fix(id, _) => Some(*id),
                UnfoldHead::Global(..) | UnfoldHead::Local(_) => None,
            };
            if args.is_empty() && is_call_already(cx, &fix, &spine) {
                return Ok(Value::Unfold(head, spine, work));
            }
            // A rule is tried now only where reading its arguments runs no
            // call. Otherwise it waits in the cell of the call, which tries
            // it when the call's value is asked, and then the body.
            let mut waits = None;
            if spine.is_empty()
                && let UnfoldHead::Global(id, levels) = &head
                && let Some(rule) = cx.rule_of(*id)
            {
                // An order of two numbers keeps its head until it is forced,
                // so every reader of a proposition sees the order: the rule
                // that computes it in binary runs when the call is unfolded.
                if cx.rules_when_forced(*id) || !arguments_stand(cx, &args, next)? {
                    waits = Some(*id);
                } else if let Some(value) = rule_call(cx, (*id, *levels), rule, &args, next)? {
                    return Ok(value);
                }
            }
            // A call that is no term never reduces: it stays the call as it
            // is written, stuck on its head (rule 6 of `lang.md` 1.3).
            if spine.is_empty()
                && let UnfoldHead::Global(id, levels) = &head
                && !arguments_are_known(cx, *id, &args, next)?
            {
                return Ok(Value::Rigid(
                    Head::Global(*id, *levels),
                    Spine::one(Elim::App(args)),
                ));
            }
            // A local function runs its body here and not through the value it
            // was: only a call knows what to put under its binders.
            if spine.is_empty()
                && let UnfoldHead::Fix(id, made_in) = &head
            {
                let glued = Lazy::new(cx.region(), Work::Fix(*id, *made_in, args));
                spine.push(cx.region(), Elim::App(args));
                return Ok(Value::Unfold(head, spine, glued));
            }
            let glued = match waits {
                Some(id) => Work::Rule(id, work, args),
                None => Work::Apply(work, args),
            };
            let glued = Lazy::new(cx.region(), glued);
            spine.push(cx.region(), Elim::App(args));
            Ok(Value::Unfold(head, spine, glued))
        }
        Value::Ctor(id, held, levels) => {
            ctor_value(cx, id, joined(cx.region, &held, &args), levels, next)
        }
        Value::TypeCon(id, held, levels) => {
            Ok(Value::TypeCon(id, joined(cx.region, &held, &args), levels))
        }
        other => {
            if args.is_empty() {
                Ok(other)
            } else {
                Err(CoreError::Arity)
            }
        }
    }
}

// ---- what is a term ----------------------------------------------------------

/// Whether a call of a global with these arguments is a term (rule 6 of
/// `lang.md` 1.3): its callee is no action, and it is a function the checker
/// runs, or every argument that holds a code address is closed and holds no
/// action. A call that is no term never reduces.
///
/// An argument is closed when it mentions no variable of the program
/// (`lang.md` 2.15), which [`Cx::hold_in_program`] says of a variable.
///
/// # Cost
///
/// Constant for an action. Otherwise [`code_given`]: it reads the declared
/// binders of the global once, then keeps them, and runs [`code_in`] on each
/// argument in a binder that may hold a code address.
///
/// # Mirrors
///
/// `lus_kernel::action::is_term` checks this again: a call is a term when its
/// callee is no action and its code-holding arguments are closed and hold no
/// action (`lang.md` 1.3).
pub fn call_is_term<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    args: &[Value<'r>],
    depth: u32,
) -> Result<bool, CoreError> {
    if cx.signature.is_action(id) {
        return Ok(false);
    }
    arguments_are_known(cx, id, args, depth)
}

/// The second half of [`call_is_term`]: what the arguments of a call of a
/// global that is no action hold.
fn arguments_are_known<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    args: &[Value<'r>],
    depth: u32,
) -> Result<bool, CoreError> {
    Ok(code_given(cx, id, args, depth)? == Code::Closed)
}

/// Whether the value of a binding gives a new value: it runs an action on
/// its way, or it runs a call that is no term, of a global or through a
/// function value that is not known, at any depth: a block that binds one,
/// a branch that does, a tuple or a constructor built of one (`lang.md` 2.7
/// and rule 6 of 1.3). Such a binding has no definition: unfolding it would
/// write the call again at each mention. The value is a term of `env`.
///
/// # Cost
///
/// Walks the whole value term as a tree (`Let`, tuple, constructor call,
/// `Match` with each of its branches) and, at each leaf, reads the call: it
/// may evaluate the callee ([`eval_at`]), force it, and run
/// [`crate::check::action::runs_an_action`], a walk of its own. A `Let` is
/// read on its value and then evaluated ([`eval_at`]) to read its body, so a
/// `Let` nested in the value of another is evaluated here and again by the
/// caller: the work multiplies with that nesting. [`eval_at`] calls it once
/// for every `Let` it evaluates, so every `Let` pays one walk of its value
/// at each evaluation of the `Let`, and a function body that has `Let`s pays
/// it at every call.
///
/// # Mirrors
///
/// `lus_kernel::action::is_action_call` checks this again: a call that is no
/// term gives a new value (`lang.md` 1.3). `lus_kernel::action::binds_action`
/// checks the rest: a block, a branch or a tuple that binds such a call gives
/// one too (`lang.md` 2.7).
///
/// # Called by
///
/// [`eval_at`], `lus_elab::block::nested`, `lus_elab::block::bring`,
/// `lus_elab::matching::walk`.
pub fn gives_a_new_value<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    value: TermId,
    depth: u32,
) -> Result<bool, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    let any = |parts: &[TermId], env: &Env<'r>| -> Result<bool, CoreError> {
        for &part in parts {
            if gives_a_new_value(cx, env, part, next)? {
                return Ok(true);
            }
        }
        Ok(false)
    };
    match cx.store.term(value).ok_or(CoreError::BadId)? {
        Term::Let(id) => {
            let data = cx.store.let_data(id).ok_or(CoreError::BadId)?;
            if gives_a_new_value(cx, env, data.value, next)? {
                return Ok(true);
            }
            let bound = eval_at(cx, env, data.value, next)?;
            return gives_a_new_value(cx, &env.push(cx.region(), bound), data.body, next);
        }
        Term::Tuple(_, fields) => return any(cx.store.terms(fields), env),
        Term::App(fun, args) if matches!(cx.store.term(fun), Some(Term::Ctor(..))) => {
            return any(cx.store.terms(args), env);
        }
        Term::Match(id) => {
            let data = cx.store.match_data(id).ok_or(CoreError::BadId)?;
            if gives_a_new_value(cx, env, data.scrutinee, next)? {
                return Ok(true);
            }
            for branch in cx.store.branches(data.branches) {
                let fields = lus_term::children::branch_fields(&cx.store, &cx.signature, branch)?;
                let under = fields.saturating_add(cx.store.telescope_len(branch.hypotheses));
                let mut inner = *env;
                for _ in 0..under {
                    inner = inner.push(cx.region(), Value::var(inner.level()));
                }
                if gives_a_new_value(cx, &inner, branch.body, next)? {
                    return Ok(true);
                }
            }
            if let Some(default) = data.default {
                return gives_a_new_value(cx, env, default, next);
            }
            return Ok(false);
        }
        _ => {}
    }
    call_gives_a_new_value(cx, env, value, depth)
}

/// The head of [`gives_a_new_value`]: the value runs an action on its way,
/// or it is itself a call that is no term.
fn call_gives_a_new_value<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    value: TermId,
    depth: u32,
) -> Result<bool, CoreError> {
    // A form that makes or takes a token gives a new value where it stands,
    // whatever the signature holds (`lang.md` 2.10).
    if let Some(Term::Form(id)) = cx.store.term(value)
        && cx.store.form(id).is_some_and(Form::acts)
    {
        return Ok(true);
    }
    // A call through a variable, or a field of one, is read by the type of
    // its callee, whatever the signature holds.
    if let Some(Term::App(fun, _)) = cx.store.term(value)
        && !matches!(cx.store.term(fun), Some(Term::Global(..) | Term::Ctor(..)))
    {
        let callee = eval_at(cx, env, fun, depth)?;
        let callee = force_at(cx, callee, depth)?;
        if crate::check::action::callee_acts(cx, env, &callee, depth)? {
            return Ok(true);
        }
    }
    // A loop that takes or gives a value used once is an action where it
    // stands, as a function of its type is (`lang.md` 2.14): this finds it
    // too, inside the bindings of a block as at the head.
    let acts = |id: GlobalId| cx.signature.is_action(id);
    let runs = crate::check::action::runs_an_action(cx, env, &acts, value, depth)?;
    if runs.is_some() {
        return Ok(true);
    }
    let Some(Term::App(fun, args)) = cx.store.term(value) else {
        return Ok(false);
    };
    let called = match cx.store.term(fun).ok_or(CoreError::BadId)? {
        Term::Global(id, ..) => Some(id),
        Term::Ctor(..) => return Ok(false),
        // A field of an instance is the definition the instance holds
        // there (`lang.md` 4.7).
        _ => {
            let callee = eval_at(cx, env, fun, depth)?;
            callee_global(cx, callee, depth)?
        }
    };
    if let Some(id) = called {
        // Only the arguments that may hold a code address say whether the
        // call is a term.
        if cx.signature.is_action(id) {
            return Ok(true);
        }
        let args = cx.store.terms(args).to_vec();
        return Ok(code_given_written(cx, id, env, &args, depth)? != Code::Closed);
    }
    // A variable of the program that is called holds a code address, and
    // which one is not known.
    let callee = eval_at(cx, env, fun, depth)?;
    Ok(match force_at(cx, callee, depth)? {
        Value::Rigid(Head::Var(level), spine) => {
            cx.in_program(level) && spine.iter().all(|elim| matches!(elim, Elim::Proj(..)))
        }
        _ => false,
    })
}

/// The definition a callee is, when it computes to the bare name of one: a
/// field of an instance is the definition the instance was built with
/// (`lang.md` 4.7). The name itself is not unfolded.
///
/// # Cost
///
/// One [`force_at_with`] without unfolding for each step along a path of
/// fields on a definition, and one read of the glued definition for each. At
/// most [`MAX_DEPTH`] steps; in practice the length of the path.
///
/// # Called by
///
/// `lus_elab::hoist::calls_an_action`, `lus_elab::hoist::runs_as_code`,
/// `crate::check::action::Scan::call`, `crate::check::closed::Walk::app`.
pub fn callee_global<'r>(
    cx: &Cx<'r>,
    callee: Value<'r>,
    depth: u32,
) -> Result<Option<GlobalId>, CoreError> {
    let mut current = callee;
    for step in 0..MAX_DEPTH {
        let at = depth.saturating_add(step);
        current = force_at_with(cx, current, at, Unfolding::No)?;
        match &current {
            Value::Rigid(Head::Global(id, ..), spine) if spine.is_empty() => return Ok(Some(*id)),
            Value::Unfold(UnfoldHead::Global(id, ..), spine, _) if spine.is_empty() => {
                return Ok(Some(*id));
            }
            // A path of fields on a definition: the definition is read.
            Value::Unfold(UnfoldHead::Global(..), spine, work)
                if spine.iter().all(|elim| matches!(elim, Elim::Proj(..))) =>
            {
                current = work.get(cx, at)?;
            }
            _ => return Ok(None),
        }
    }
    Err(CoreError::TooDeep)
}

/// What the arguments of a call of a global hold of code, in the binders
/// that may hold a code address: the worst of them.
///
/// # Cost
///
/// Reads the declared type of `id` once to learn which binders may hold a code
/// address, and keeps the answer in the signature, so the next call is a
/// lookup. Then one [`code_in`] per argument in such a binder, which forces the
/// argument and may walk the body of a function value
/// ([`crate::check::action::runs_an_action`]).
pub fn code_given<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Code, CoreError> {
    code_given_by(cx, id, args, |arg| Ok(*arg), depth)
}

/// The same for the arguments of a call as it is written, terms of `env`.
/// Only an argument in a binder that may hold a code address is read, so
/// only that one is evaluated.
///
/// # Cost
///
/// As [`code_given`], with each argument in a binder that may hold a code
/// address evaluated here ([`eval_at`]) and the others never evaluated.
///
/// # Called by
///
/// `crate::check::action::Scan::call`.
pub fn code_given_written<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    env: &Env<'r>,
    args: &[TermId],
    depth: u32,
) -> Result<Code, CoreError> {
    code_given_by(cx, id, args, |arg| eval_at(cx, env, *arg, depth), depth)
}

/// What the arguments hold of code, each made a value by `value` when its
/// binder may hold a code address, and not otherwise.
fn code_given_by<'r, T>(
    cx: &Cx<'r>,
    id: GlobalId,
    args: &[T],
    value: impl Fn(&T) -> Result<Value<'r>, CoreError>,
    depth: u32,
) -> Result<Code, CoreError> {
    let Some(flags) = code_flags(cx, id, depth)? else {
        return Ok(Code::Closed);
    };
    let mut worst = Code::Closed;
    for (holds, arg) in flags.iter().zip(args) {
        if *holds {
            worst = worst.max(code_in(cx, &value(arg)?, depth)?);
        }
    }
    Ok(worst)
}

/// Whether a call of the global may be given code, whatever its arguments:
/// [`code_given`] and [`code_given_written`] answer [`Code::Closed`] for every
/// call of a global this says no of.
///
/// # Cost
///
/// That of [`code_given`] before it reads an argument: one read of the
/// declared type of `id` the first time the run asks, and a lookup after.
pub fn may_be_given_code<'r>(cx: &Cx<'r>, id: GlobalId, depth: u32) -> Result<bool, CoreError> {
    Ok(code_flags(cx, id, depth)?.is_some_and(|flags| flags.contains(&true)))
}

/// The binders of a global that may hold a code address, as the signature
/// keeps them, read once; `None` for a global no call of which is given code.
fn code_flags<'s>(
    cx: &'s Cx<'_>,
    id: GlobalId,
    depth: u32,
) -> Result<Option<&'s [bool]>, CoreError> {
    // A function the checker runs is an action by its type only, and a call
    // of it stands for the value form it gives, whatever its arguments hold:
    // the machine of an async function at its keys is one (rule 6 of
    // `lang.md` 1.3, 2.15).
    if cx.signature.runs_in_checker(id) {
        return Ok(None);
    }
    if cx.signature.code_binders(id).is_none() {
        let (found, reads) = lus_term::read_set::capture(|| code_binders(cx, id, depth));
        cx.signature.keep_code_binders(id, found?, reads);
    }
    Ok(cx.signature.code_binders(id))
}

/// Which binders of a global may hold a code address, read off its declared
/// type under fresh variables: a binder in the program whose type is a
/// function type that runs, or holds one (`lang.md` 2.5). A key is one: it
/// is closed at every call already (`lang.md` 2.15), but what it is given
/// may hold an action, and the definition runs it. A global whose
/// type is no function type has none, and neither has one whose type is of
/// class `ghost`: a type former, an erased function and a tracked one hold
/// every binder out of the program (`lang.md` 1.2), and a function value
/// held so is closed.
fn code_binders<'r>(cx: &Cx<'r>, id: GlobalId, depth: u32) -> Result<Vec<bool>, CoreError> {
    let decl = cx.signature.global(id).ok_or(CoreError::BadId)?;
    let ty = eval_at(cx, &Env::empty(), decl.ty, depth)?;
    let forced = force_at(cx, ty, depth)?;
    let Value::Pi(closure, _) = &forced else {
        return Ok(Vec::new());
    };
    let binders = cx
        .store
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let class = crate::class::class_of(cx, crate::class::Locals::closed_in(cx), &forced)?;
    if class == crate::class::Class4::Zero {
        return Ok(vec![false; binders.len()]);
    }
    // The type is closed and is read inside a branch too: its binders are
    // opened past every local a branch defined (`lang.md` 2.6).
    let base = cx.past_defs();
    let vars: Vec<Value> = (0..binders.len())
        .map(|at| Value::var(Lvl(base.0.saturating_add(count(at)))))
        .collect();
    let opened = open_telescope(cx, closure, &vars, depth)?;
    let mut types: Vec<Value> = Vec::with_capacity(opened.len());
    let mut found = Vec::with_capacity(opened.len());
    for (binder, open) in binders.iter().zip(opened) {
        let in_program = !matches!(binder.written, Written::Ghost | Written::Tracked);
        let known = &types;
        let lookup = |level: Lvl| {
            let inner = level.0.checked_sub(base.0)?;
            known.get(inner as usize).cloned()
        };
        let under = Lvl(base.0.saturating_add(count(types.len())));
        let locals = crate::class::Locals::Lookup(under, &lookup);
        let holds = in_program && crate::class::holds_code_address(cx, locals, &open.ty)?;
        found.push(holds);
        types.push(open.ty);
    }
    Ok(found)
}

/// What a value holds of code, the worst last.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Code {
    /// No code address, or ones that are closed and are no actions.
    Closed,
    /// A code address that is not closed: a function value that is not
    /// known.
    Open,
    /// An action.
    Action,
}

/// What a value holds of code, as a call through it reads it: closed where
/// every code address it holds is closed and no action, open where one is a
/// function value that is not known, and an action where one is an action
/// (`lang.md` 1.3).
pub fn code_of<'r>(cx: &Cx<'r>, value: &Value<'r>) -> Result<Code, CoreError> {
    code_in(cx, value, 0)
}

/// Whether a value given to a key holds an action that its type does not
/// show: a code address at a place whose type takes and gives nothing used
/// once, whose code is an action, as a definition that binds a local with an
/// address is (rule 6 of `lang.md` 1.3, 2.15). `ty` is the type of the key.
/// A place whose type is an action, as `allocate` of an allocator or `step`
/// of a machine, hides nothing: a call through it is no term by its type.
/// Neither does a place of class `ghost`, which runs nothing, nor a key of
/// the caller, which holds no such action by what its own caller gave it.
///
/// # Cost
///
/// One walk of the value, which forces each part once and reads the type of
/// each field of a record, a tuple or a constructor; a lambda or a local
/// function is read by one [`crate::check::action::runs_an_action`] of its
/// body.
///
/// # Mirrors
///
/// `lus_kernel::action::hides_action` checks this again: what a key is
/// given holds no action its type does not show (`lang.md` 2.15).
pub fn hides_action<'r>(cx: &Cx<'r>, value: &Value<'r>, ty: &Value<'r>) -> Result<bool, CoreError> {
    hides_action_in(cx, value, Some(ty), 0)
}

/// [`hides_action`], `depth` steps down. `ty` is `None` where the type of
/// the place is not read: then an action by its own type hides nothing.
fn hides_action_in<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    ty: Option<&Value<'r>>,
    depth: u32,
) -> Result<bool, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    if let Some(ty) = ty {
        let closed = crate::class::Locals::closed_in(cx);
        if crate::class::class_of(cx, closed, ty)? == crate::class::Class4::Zero
            || crate::check::action::acts_by_type(cx, cx.past_defs(), &|_| None, ty)?
        {
            return Ok(false);
        }
    }
    // A definition that is no action is glued: a function is no action, and
    // a record is read by what it holds.
    if matches!(value, Value::Unfold(UnfoldHead::Global(..), spine, _) if spine.is_empty()) {
        let forced = force_at(cx, *value, next)?;
        if matches!(
            forced,
            Value::Lam(_) | Value::Unfold(UnfoldHead::Fix(..), ..)
        ) {
            return Ok(false);
        }
        return hides_action_in(cx, &forced, ty, next);
    }
    let runs = |made_in: &Env<'r>, binders: u32, body: TermId| -> Result<bool, CoreError> {
        let acts = |id: GlobalId| cx.signature.is_action(id);
        let mut env = *made_in;
        for _ in 0..binders {
            env = env.push(cx.region(), Value::var(env.level()));
        }
        Ok(crate::check::action::runs_an_action(cx, &env, &acts, body, next)?.is_some())
    };
    let forced = force_at(cx, *value, next)?;
    match &forced {
        Value::Rigid(Head::Global(id, ..), spine)
            if spine.is_empty() && cx.signature.is_action(*id) =>
        {
            match ty {
                Some(_) => Ok(true),
                None => {
                    let decl = cx.signature.global(*id).ok_or(CoreError::BadId)?;
                    Ok(!crate::check::action::action_by_type(cx, decl.ty)?)
                }
            }
        }
        Value::Lam(closure) => {
            let binders = cx.store.telescope_len(closure.telescope);
            runs(&closure.env, binders, closure.body)
        }
        Value::Unfold(UnfoldHead::Fix(id, made_in), spine, _) if spine.is_empty() => {
            let data = cx.store.fix_data(*id).ok_or(CoreError::BadId)?;
            let binders = cx.store.telescope_len(data.telescope).saturating_add(1);
            runs(made_in, binders, data.body)
        }
        Value::Ctor(ctor, args, levels) => {
            let decl = *cx.signature.ctor(*ctor).ok_or(CoreError::BadId)?;
            let params = match cx.signature.type_con(decl.type_con) {
                Some(former) => cx.store.telescope_len(former.own_params) as usize,
                None => return Err(CoreError::BadId),
            };
            let binders = cx
                .store
                .telescope(decl.own_fields)
                .ok_or(CoreError::BadId)?
                .to_vec();
            // The fields stand under the parameters of the type, which the
            // value holds first, and the fields before them.
            let mut env = former_env(cx, decl.type_con, *levels)
                .extend(cx.region(), args.iter().take(params).copied());
            for (binder, field) in binders.iter().zip(args.iter().skip(params)) {
                let field_ty = eval_at(cx, &env, binder.ty, next)?;
                if hides_action_in(cx, field, Some(&field_ty), next)? {
                    return Ok(true);
                }
                env = env.push(cx.region(), *field);
            }
            Ok(false)
        }
        Value::Tuple(_, fields) => {
            let tuple_ty = match ty {
                Some(ty) => Some(force_at(cx, *ty, next)?),
                None => None,
            };
            let binders = match &tuple_ty {
                Some(Value::TupleTy(closure, _)) => Some((
                    closure.env,
                    cx.store
                        .telescope(closure.telescope)
                        .ok_or(CoreError::BadId)?
                        .to_vec(),
                )),
                _ => None,
            };
            match binders {
                Some((mut env, binders)) => {
                    for (binder, field) in binders.iter().zip(fields.iter()) {
                        let field_ty = eval_at(cx, &env, binder.ty, next)?;
                        if hides_action_in(cx, field, Some(&field_ty), next)? {
                            return Ok(true);
                        }
                        env = env.push(cx.region(), *field);
                    }
                }
                None => {
                    for field in fields.iter() {
                        if hides_action_in(cx, field, None, next)? {
                            return Ok(true);
                        }
                    }
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// What a value given for a binder that may hold a code address holds: a
/// definition that is no action, a lambda or a local function whose body
/// runs no action, and a declared function that is no action are closed. A
/// value stuck on a variable of the program, on a new value or on a call of
/// a declared function is a function value that is not known; one stuck on
/// any other variable mentions no variable of the program, and is closed
/// (`lang.md` 2.15). A tuple and a constructor hold what their fields hold.
fn code_in<'r>(cx: &Cx<'r>, value: &Value<'r>, depth: u32) -> Result<Code, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    // A definition that is no action is glued, and an action never is. Its
    // name is closed, since top-level names are no variables (`lang.md`
    // 2.15). A function is its code address. Any other value holds what
    // its value form holds: the name of a record of functions stands for
    // the record, and holds the actions it holds.
    if matches!(value, Value::Unfold(UnfoldHead::Global(..), spine, _) if spine.is_empty()) {
        let forced = force_at(cx, *value, next)?;
        if matches!(
            forced,
            Value::Lam(_) | Value::Unfold(UnfoldHead::Fix(..), ..)
        ) {
            return Ok(Code::Closed);
        }
        return Ok(match code_in(cx, &forced, next)? {
            Code::Action => Code::Action,
            Code::Closed | Code::Open => Code::Closed,
        });
    }
    // The body stands under the environment the function was made in and
    // `binders` more variables.
    let runs = |made_in: &Env<'r>, binders: u32, body: TermId| -> Result<Code, CoreError> {
        let acts = |id: GlobalId| cx.signature.is_action(id);
        let mut env = *made_in;
        for _ in 0..binders {
            env = env.push(cx.region(), Value::var(env.level()));
        }
        let found = crate::check::action::runs_an_action(cx, &env, &acts, body, next)?;
        Ok(match found {
            Some(_) => Code::Action,
            None => Code::Closed,
        })
    };
    match force_at(cx, *value, next)? {
        // A lambda captures erased variables only (`lang.md` 2.5), so its
        // code is closed.
        Value::Lam(closure) => {
            let binders = cx.store.telescope_len(closure.telescope);
            runs(&closure.env, binders, closure.body)
        }
        // The body of a local function stands under its binders and the
        // function itself.
        Value::Unfold(UnfoldHead::Fix(id, made_in), spine, _) if spine.is_empty() => {
            let data = cx.store.fix_data(id).ok_or(CoreError::BadId)?;
            let binders = cx.store.telescope_len(data.telescope).saturating_add(1);
            runs(&made_in, binders, data.body)
        }
        Value::Rigid(Head::Global(id, ..), spine)
            if cx.signature.is_action(id) || spine.is_empty() =>
        {
            Ok(match cx.signature.is_action(id) {
                true => Code::Action,
                false => Code::Closed,
            })
        }
        Value::Rigid(Head::Var(level), _) if !cx.in_program(level) => Ok(Code::Closed),
        Value::Rigid(..) => Ok(Code::Open),
        Value::Tuple(_, fields) | Value::Ctor(_, fields, ..) => {
            let mut worst = Code::Closed;
            for field in fields.iter() {
                worst = worst.max(code_in(cx, field, next)?);
            }
            Ok(worst)
        }
        _ => Ok(Code::Closed),
    }
}

/// The local function a stuck head stands for, when it is one.
fn head_fix<'r>(head: &Head<'r>) -> Option<FixId> {
    match head {
        Head::Fix(id, _) => Some(*id),
        _ => None,
    }
}

/// True when a loop of no state stands with nothing applied: it is called
/// where it is written (`lang.md` 2.14), so the value is already the call and
/// one more `()` adds nothing. Every other head applied to no argument,
/// a local function of no parameter among them, is a call of a function of no
/// parameter (`lang.md` 2.3), and its body runs.
fn is_call_already<'r>(cx: &Cx<'r>, fix: &Option<FixId>, spine: &Spine<'r>) -> bool {
    let Some(id) = fix else {
        return false;
    };
    spine.is_empty()
        && cx.store.fix_data(*id).is_some_and(|data| {
            data.kind == FixKind::Loop && cx.store.telescope_len(data.telescope) == 0
        })
}

/// True when reading the arguments runs no call: none is a glued call whose
/// cell is still empty. A constant stands, since it takes no argument and
/// every mention shares its value, and so does a local function waiting for
/// its arguments. A rule tried on arguments that stand unfolds no call to
/// read them, so [`apply_at`] tries it at once; on any others the rule waits
/// in the cell of the call, and runs only when that call's value is asked.
///
/// # Cost
///
/// One [`force_at_with`] of each argument without unfolding, which sees
/// through a binding, a solved meta and a variable with a definition, and
/// one look at the cell of a glued call.
///
/// # Called by
///
/// [`apply_at`].
fn arguments_stand<'r>(cx: &Cx<'r>, args: &[Value<'r>], depth: u32) -> Result<bool, CoreError> {
    for arg in args {
        let Value::Unfold(head, spine, work) = force_at_with(cx, *arg, depth, Unfolding::No)?
        else {
            continue;
        };
        let stands = match &head {
            UnfoldHead::Global(..) => spine.is_empty(),
            UnfoldHead::Fix(id, _) => fix_is_waiting(cx, *id, &spine),
            // `force_at_with` reads through every binding.
            UnfoldHead::Local(_) => false,
        };
        if !stands && work.peek(cx).is_none() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// What a glued call whose rule waits in its cell is when the rule fires
/// now, with the eliminations after the call run on what it gives: the value
/// the call would have been had its rule fired when it was made. `None` for
/// any other value, and where the rule does not fire. A printer writes this
/// ([`Cx::printing`]), and a reader that walks a value reads it, as the
/// value the call was before its rule waited. The body of the global never
/// runs here, and the cell is left as it was.
///
/// # Cost
///
/// A look at the cell of the call, one step for each elimination after it
/// ([`crate::value::Lazy::made_on`]). Where the rule waits, one
/// [`builtin_call`], which forces the arguments the rule reads, and, when it
/// fires, one [`apply_spine`] of the eliminations after the call.
///
/// # Called by
///
/// `crate::quote::quote_in`, [`crate::quote::printed_calls`],
/// `lus_elab::hypotheses::speaks_of`.
pub fn waiting_rule_value<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Value::Unfold(UnfoldHead::Global(id, levels), spine, work) = value else {
        return Ok(None);
    };
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    if !work
        .made_on(rest.len())
        .is_some_and(|call| call.waits_on_rule())
    {
        return Ok(None);
    }
    let Some(fired) = builtin_call(cx, (*id, *levels), args, depth)? else {
        return Ok(None);
    };
    apply_spine(cx, fired, Spine::of(cx.region(), rest), depth).map(Some)
}

/// The value of a stuck call of one of those globals, when its arguments are
/// closed numbers now, with the eliminations that wait on it.
///
/// Only the first application is the call: what follows it stands on the
/// value the rule gives, as a `match` on `half(natural(n))` does, and the caller
/// runs it on that value.
fn numbers_now<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    spine: &Spine<'r>,
    depth: u32,
) -> Result<Option<(Value<'r>, Spine<'r>)>, CoreError> {
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    let Some(value) = builtin_call(cx, (id, Levels::empty()), args, depth)? else {
        return Ok(None);
    };
    Ok(Some((value, Spine::of(cx.region(), rest))))
}

/// The value of a call of a global the checker knows, when a rule of
/// `lang.md` 2.11 or an equation of 2.15 fires on these arguments. The strict
/// evaluator of `constant` asks this before it looks at a body.
///
/// # Cost
///
/// One [`builtin_call`]: a look at which builtin `id` is, then the rule. A
/// rule on numbers forces each argument and computes in binary
/// ([`number_of`]), so the cost grows with the bits of the numbers and the
/// `successor` layers read. The rules for lists of cells read a chain of writes
/// ([`cells_of`]). The layout rules walk the type they are asked about.
///
/// # Mirrors
///
/// `lus_kernel::eval::literal_call` checks this again: the literal rules of the
/// builtins on closed numbers (`lang.md` 2.11).
///
/// # Called by
///
/// `crate::strict::Run::call_global`, `crate::value::Lazy::run`.
pub fn reduce_builtin<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    builtin_call(cx, (id, Levels::empty()), args, depth)
}

/// A rule of [`builtin_call`]: the globals it reads by name, and the externs
/// of `fixed_integers.lus` and `floats.lus` it computes (`lang.md` 2.11, 2.15).
/// Each variant but the last is the global of the name it is called after.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rule {
    /// The layout of a type, and the representation of a value of it.
    LayoutOf,
    Rep,
    /// The arithmetic of the prelude on closed numbers, in binary.
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    /// The integer two closed numbers' difference spells.
    IntDiff,
    /// The order of two closed numbers, `NaturalLessOrEqual` and `NaturalLess`:
    /// `Unit` where it holds and `Empty` where it does not, in binary.
    AtMost,
    Below,
    Half,
    Pow2,
    /// The number of constructors a value is made of, a measure of any
    /// inductive value (`lang.md` 2.14).
    Nodes,
    /// The length and the contents of an array.
    Length,
    ContentAt,
    Contents,
    /// The lowest byte of a closed number.
    LowByte,
    /// A fixed integer literal as a `Natural` and as an `Integer`.
    MachineNat,
    MachineInt,
    /// The bits of a float literal.
    BitsOf,
    /// A lane of a vector of `simd.lus`.
    Lane,
    /// `value(number(n))` of `bytes.lus` is `n`.
    ByteValue,
    /// Any other extern the checker computes on literals.
    Machine(Computed),
}

impl Rule {
    /// The rule about the global a name of the table is, if one is.
    /// [`builtin_call`] fires no rule this says nothing of, so a rule added
    /// there is a variant here first.
    ///
    /// # Cost
    ///
    /// Constant: one match on the name, and for an extern one look in the
    /// table of what the checker computes.
    ///
    /// # Called by
    ///
    /// `Cx::knowns`.
    fn of(known: Known) -> Option<Rule> {
        Some(match known {
            Known::PreludeLayoutOf => Rule::LayoutOf,
            Known::PreludeRepOf => Rule::Rep,
            Known::PreludeNaturalSum => Rule::Add,
            Known::PreludeTruncatedDifference => Rule::Sub,
            Known::PreludeNaturalProduct => Rule::Mul,
            Known::PreludeNaturalTotalQuotient => Rule::Div,
            Known::PreludeNaturalTotalRemainder => Rule::Rem,
            Known::PreludeSignedDifference => Rule::IntDiff,
            Known::PreludeNaturalLessOrEqual => Rule::AtMost,
            Known::PreludeNaturalLess => Rule::Below,
            Known::PreludeHalf => Rule::Half,
            Known::PreludePowerOfTwo => Rule::Pow2,
            Known::PreludeLength => Rule::Length,
            Known::PreludeNodes => Rule::Nodes,
            Known::PreludeContentAt => Rule::ContentAt,
            Known::PreludeContents => Rule::Contents,
            Known::BytesLowByte => Rule::LowByte,
            Known::BytesValue => Rule::ByteValue,
            Known::FixedIntegersNatural => Rule::MachineNat,
            Known::FixedIntegersInteger => Rule::MachineInt,
            Known::FloatsBitsOf => Rule::BitsOf,
            Known::SimdLane => Rule::Lane,
            _ => match Builtins::computed_of(known)? {
                // `natural`, `integer` and `bits_of` are the rules above.
                Computed::Nat | Computed::Int | Computed::BitsOf => return None,
                computed => Rule::Machine(computed),
            },
        })
    }
}

/// A call of a global whose rule runs when the call is forced: what the
/// rule gives, or the global's value applied to the arguments where no rule
/// fires, as any glued call unfolds.
///
/// # Cost
///
/// One [`builtin_call`], and where it gives nothing one [`apply_at`] of the
/// global's value.
///
/// # Mirrors
///
/// The kernel computes the orders of two closed numbers when it reduces
/// their call, and keeps the call otherwise (`lang.md` 2.11).
///
/// # Called by
///
/// `crate::value::Lazy::get`.
pub(crate) fn forced_call<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    work: &Lazy<'r>,
    args: Args<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    if let Some(value) = builtin_call(cx, (id, Levels::empty()), &args, depth)? {
        return Ok(value);
    }
    let value = work.get(cx, depth)?;
    apply_at(cx, value, args, depth)
}

/// `NaturalLessOrEqual` or `NaturalLess` of two numbers that each carry a
/// closed offset, with the common part taken off both in one step:
/// `NaturalLessOrEqual(.Successor^k(x), .Successor^j(y))` is
/// `NaturalLessOrEqual(.Successor^(k - j)(x), y)` where `k >= j`, and the
/// other way round. An offset is what unfolding turns into `.Successor`: a
/// tower of `.Successor`, and `natural_sum(k, x)` with `k` closed, since
/// `natural_sum` recurses on its first number. So the step is the one the
/// recursion of the order takes `j` times, one unit at a time, and gives the
/// proposition it reaches, taken in binary (`lang.md` 2.11). `natural_sum(x,
/// k)` with `x` open is stuck and walks nothing: 3.1 reads it. `None` where a
/// side carries no offset: the call unfolds as any other.
///
/// # Cost
///
/// One walk down each side through its offsets, bounded by the depth, and
/// one call of the same order on what is left.
///
/// # Mirrors
///
/// `lus_kernel` takes the same common part off (`lang.md` 2.11).
///
/// # Called by
///
/// [`builtin_call`].
fn common_offset<'r>(
    cx: &Cx<'r>,
    (id, levels): (GlobalId, Levels<'r>),
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let [left, right] = args else {
        return Ok(None);
    };
    let (left_base, left_offset) = offset_of(cx, *left, depth)?;
    let (right_base, right_offset) = offset_of(cx, *right, depth)?;
    let common = std::cmp::min(&left_offset, &right_offset).clone();
    if common == BigUint::ZERO {
        return Ok(None);
    }
    let left = with_offset(cx, left_base, &(left_offset - &common), depth)?;
    let right = with_offset(cx, right_base, &(right_offset - &common), depth)?;
    // The order at the instance of the call, where it has one (`lang.md`
    // 1.4).
    let order = match levels.is_empty() {
        true => crate::make::global_value(cx, id)?,
        false => global_value(cx, id, levels)?,
    };
    let args = cx.region().run(vec![left, right]);
    apply_at(cx, order, args, depth.saturating_add(1)).map(Some)
}

/// `nodes(T, value)` where the value is a constructor or a closed number:
/// one for the constructor, and the nodes of each of its fields, each read at
/// the type the constructor gives it; a closed number `n` is `n + 1`, as
/// many `.Successor` over a `.Zero` (`lang.md` 2.14). What is closed is
/// added in binary, and what is not is left as calls, so a piece `y` of `x`
/// reads `nodes(x)` as `k + nodes(y) + ...`, which 3.1 reads as a sum.
/// `None` for a value that is neither: the call stays.
///
/// # Cost
///
/// One force of the value, and for a constructor one evaluation of the
/// type of each field and one force of the nodes of each, down to what is
/// not a constructor: linear in the constructors the value is made of.
///
/// # Mirrors
///
/// `lus_kernel::eval::nodes_rule` checks this again: the nodes of a
/// constructor (`lang.md` 2.14).
fn nodes_of<'r>(
    cx: &Cx<'r>,
    (id, levels): (GlobalId, Levels<'r>),
    value: Value<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    let (ctor, args, ctor_levels) = match force_at(cx, value, depth)? {
        Value::Nat(number) => {
            return Ok(Some(Value::Nat(
                cx.region()
                    .nat(nat::add(number.get(), &BigUint::from(1u32))),
            )));
        }
        Value::Ctor(ctor, args, ctor_levels) => (ctor, args, ctor_levels),
        _ => return Ok(None),
    };
    let decl = cx.signature.ctor(ctor).ok_or(CoreError::BadId)?;
    let owner = cx
        .signature
        .type_con(decl.type_con)
        .ok_or(CoreError::BadId)?;
    let params = cx.store.telescope_len(owner.own_params) as usize;
    let binders = cx
        .store
        .telescope(decl.own_fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if args.len() != params.saturating_add(binders.len()) {
        return Ok(None);
    }
    let fields = &args[params..];
    let at_params = former_env(cx, decl.type_con, ctor_levels)
        .extend(cx.region(), args[..params].iter().cloned());
    let nodes = match levels.is_empty() {
        true => crate::make::global_value(cx, id)?,
        false => global_value(cx, id, levels)?,
    };
    let mut closed = BigUint::from(1u32);
    let mut open: Vec<Value<'r>> = Vec::new();
    for (place, field) in fields.iter().enumerate() {
        let ty = eval_at(
            cx,
            &at_params.extend(cx.region(), fields[..place].iter().cloned()),
            binders[place].ty,
            next,
        )?;
        let call = apply_at(cx, nodes, cx.region().run(vec![ty, *field]), next)?;
        match force_at(cx, call, next)? {
            Value::Nat(number) => closed = nat::add(&closed, number.get()),
            _ => open.push(call),
        }
    }
    let Some(add) = cx.signature.builtins().global(Known::PreludeNaturalSum) else {
        return Err(CoreError::BadId);
    };
    let sum = crate::make::global_value(cx, add)?;
    let mut rest: Option<Value<'r>> = None;
    for part in open.into_iter().rev() {
        rest = Some(match rest {
            None => part,
            Some(after) => apply_at(cx, sum, cx.region().run(vec![part, after]), next)?,
        });
    }
    with_offset(cx, rest, &closed, next).map(Some)
}

/// What a number is past its closed offset, and the offset: `x` and `k` for
/// `natural_sum(k, x)` with `k` closed, which unfolds to `k` of `.Successor` over
/// `x`, for a tower of `.Successor` over `x`, and for a mix of the two; no
/// base for a closed number.
fn offset_of<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    depth: u32,
) -> Result<(Option<Value<'r>>, BigUint), CoreError> {
    let builtins = cx.signature.builtins();
    let add = builtins.global(Known::PreludeNaturalSum);
    let mut offset = BigUint::ZERO;
    let mut current = value;
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    // Each layer, a `.Successor` or a sum, is peeled in the loop and unfolds
    // nothing, so it costs no depth: each is forced as deep as the first.
    let step = depth.saturating_add(1);
    loop {
        match force_at_with(cx, current, step, Unfolding::No)? {
            Value::Nat(number) => return Ok((None, nat::add(number.get(), &offset))),
            Value::Ctor(made, args, ..)
                if builtins.ctor(Known::PreludeNaturalZero) == Some(made) && args.is_empty() =>
            {
                return Ok((None, offset));
            }
            Value::Ctor(made, args, ..)
                if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(made) =>
            {
                let [only] = args.as_ref() else {
                    return Ok((Some(current), offset));
                };
                offset = nat::add(&offset, &BigUint::from(1u32));
                current = *only;
            }
            Value::Unfold(UnfoldHead::Global(called, ..), spine, _) if add == Some(called) => {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok((Some(current), offset));
                };
                let [first, second] = args.as_ref() else {
                    return Ok((Some(current), offset));
                };
                let Some(number) = number_of(cx, *first, step)? else {
                    return Ok((Some(current), offset));
                };
                offset = nat::add(&offset, &number);
                current = *second;
            }
            _ => return Ok((Some(current), offset)),
        }
    }
}

/// A number with a closed offset put back: `natural_sum(offset, base)`, which
/// unfolds to the offset's `.Successor` over the base, the base alone where
/// the offset is zero, and the offset alone where there is no base.
fn with_offset<'r>(
    cx: &Cx<'r>,
    base: Option<Value<'r>>,
    offset: &BigUint,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    let number = Value::Nat(cx.region().nat(offset.clone()));
    let Some(base) = base else {
        return Ok(number);
    };
    if *offset == BigUint::ZERO {
        return Ok(base);
    }
    let Some(add) = cx.signature.builtins().global(Known::PreludeNaturalSum) else {
        return Err(CoreError::BadId);
    };
    let sum = crate::make::global_value(cx, add)?;
    apply_at(
        cx,
        sum,
        cx.region().run(vec![number, base]),
        depth.saturating_add(1),
    )
}

/// The literal a call of `natural` or `integer` of `fixed_integers.lus` reads, with its
/// sign and its magnitude: the last argument, forced, when it is a literal.
/// The keys of its type come before it, and the literal carries them itself.
///
/// # Cost
///
/// One [`force_at`] of the last argument.
///
/// # Called by
///
/// [`builtin_call`].
fn machine_literal<'r>(
    cx: &Cx<'r>,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<(IntegerType, bool, u64)>, CoreError> {
    let Some(last) = args.last() else {
        return Ok(None);
    };
    let forced = force_at(cx, *last, depth)?;
    Ok(literal_of(&forced).map(|(ty, bits)| {
        let (negative, magnitude) = ty.number_of(bits);
        (ty, negative, magnitude)
    }))
}

/// The rules of `lang.md` 2.11 for the globals the checker knows: on closed
/// numbers they compute in binary.
///
/// The arguments are forced first, because `truncated_difference(pow2_64, 1)` has a glued
/// global as its first argument and counting it down in unary would be `2^64`
/// steps. When a forced argument is no number, no rule fires and the caller
/// unfolds the call as it would any other, with the arguments as they were
/// written. When a builtin is not set, none of its rules fire.
///
/// A glued call tries its rule when it is made only where reading its
/// arguments runs no call ([`arguments_stand`]): forcing an argument that is
/// a call runs it, and most such runs end on no number. Elsewhere its cell
/// tries the rule when the call's value is asked
/// ([`crate::value::Lazy::get`]), and a printer tries it to write what it
/// gives ([`Cx::printing`]).
///
/// # Mirrors
///
/// `lus_kernel::integers::int_value` checks this again: int of a literal has
/// one spelling, .NonNeg(n) or .Neg(n - 1) (`lang.md` 2.11).
fn builtin_call<'r>(
    cx: &Cx<'r>,
    (id, levels): (GlobalId, Levels<'r>),
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    // A global no rule is about is left as it is called, and that is most
    // of the calls of a global the checker knows by name.
    match cx.rule_of(id) {
        Some(rule) => rule_call(cx, (id, levels), rule, args, depth),
        None => Ok(None),
    }
}

/// [`builtin_call`] with the rule about the global already found.
fn rule_call<'r>(
    cx: &Cx<'r>,
    (id, levels): (GlobalId, Levels<'r>),
    rule: Rule,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let builtins = cx.signature.builtins();
    let two = |cx: &Cx<'r>| -> Result<Option<(BigUint, BigUint)>, CoreError> {
        let [left, right] = args else {
            return Ok(None);
        };
        let Some(left) = number_of(cx, *left, depth)? else {
            return Ok(None);
        };
        Ok(number_of(cx, *right, depth)?.map(|right| (left, right)))
    };
    match rule {
        Rule::LayoutOf => {
            let [of] = args else {
                return Ok(None);
            };
            crate::layout::value(cx, of, depth)
        }
        Rule::Rep => {
            let [of, value] = args else {
                return Ok(None);
            };
            crate::layout::rep(cx, of, value, depth)
        }
        // The number of a byte that is a number (`lang.md` 3.5): a piece of
        // an address has no number the checker knows.
        Rule::ByteValue => {
            let [byte] = args else {
                return Ok(None);
            };
            let number = cx.signature().builtins().global(Known::BytesNumber);
            let forced = force_at(cx, *byte, depth)?;
            match forced.global_spine() {
                Some((head, [Elim::App(inner)])) if Some(head) == number && inner.len() == 1 => {
                    let digit = force_at(cx, inner[0], depth)?;
                    Ok(digit.as_integer().map(|_| digit))
                }
                _ => Ok(None),
            }
        }
        Rule::Add => {
            Ok(two(cx)?.map(|(left, right)| Value::Nat(cx.region().nat(nat::add(&left, &right)))))
        }
        Rule::Sub => {
            Ok(two(cx)?.map(|(left, right)| Value::Nat(cx.region().nat(nat::sub(&left, &right)))))
        }
        // `natural_product`, `natural_total_quotient` and `natural_total_remainder` compute in binary on closed numbers as well
        // (`lang.md` 2.11). Their bodies count in unary: `natural_total_remainder(13389, 65536)`
        // would run one call for each unit of `13389`. Both divisions are
        // total, `natural_total_quotient(a, 0)` is `0` and `natural_total_remainder(a, 0)` is `a`.
        Rule::Mul => Ok(two(cx)?.map(|(left, right)| Value::Nat(cx.region().nat(left * right)))),
        Rule::Div => {
            Ok(two(cx)?.map(|(left, right)| Value::Nat(cx.region().nat(nat::div(&left, &right)))))
        }
        Rule::Rem => {
            Ok(two(cx)?.map(|(left, right)| Value::Nat(cx.region().nat(nat::rem(&left, &right)))))
        }
        // `NaturalLessOrEqual` recurses on `.Successor` of both numbers, and
        // `NaturalLess` is it of the successor: at two closed numbers each is
        // `Unit` or `Empty`, compared in binary (`lang.md` 3.1), so a bound
        // such as `n < 4096` costs no step for each unit of it.
        Rule::AtMost | Rule::Below => {
            let Some((left, right)) = two(cx)? else {
                return common_offset(cx, (id, levels), args, depth);
            };
            let holds = match rule {
                Rule::AtMost => left <= right,
                _ => left < right,
            };
            let known = match holds {
                true => Known::PreludeUnit,
                false => Known::PreludeEmpty,
            };
            Ok(builtins
                .type_con(known)
                .map(|id| crate::make::type_con_value(cx, id, crate::region::Thin::empty())))
        }
        // `signed_difference` of two closed numbers is the integer it spells, in binary
        // too (`lang.md` 2.11): its body peels one unit of each at a time.
        Rule::IntDiff => {
            let (Some(non_neg), Some(neg)) = (
                builtins.ctor(Known::PreludeIntegerNonNegative),
                builtins.ctor(Known::PreludeIntegerNegative),
            ) else {
                return Ok(None);
            };
            Ok(two(cx)?.map(|(left, right)| {
                let (ctor, field) = match left >= right {
                    true => (non_neg, nat::sub(&left, &right)),
                    false => (
                        neg,
                        nat::sub(&nat::sub(&right, &left), &BigUint::from(1u32)),
                    ),
                };
                crate::make::ctor_value(
                    cx,
                    ctor,
                    cx.region().run([Value::Nat(cx.region().nat(field))]),
                )
            }))
        }
        Rule::Half => {
            let [only] = args else {
                return Ok(None);
            };
            Ok(number_of(cx, *only, depth)?
                .map(|value| Value::Nat(cx.region().nat(nat::half(&value)))))
        }
        Rule::Pow2 => {
            let [only] = args else {
                return Ok(None);
            };
            Ok(number_of(cx, *only, depth)?
                .and_then(|width| nat::pow2(&width))
                .map(|number| Value::Nat(cx.region().nat(number))))
        }
        // A repeat of a closed count, and writes at closed indices over one,
        // are kept as the calls, and `length`, `content_at` and `contents` read
        // them as their bodies would, without one cell (`lang.md` 2.11).
        Rule::Nodes => {
            let [_, value] = args else {
                return Ok(None);
            };
            nodes_of(cx, (id, levels), *value, depth)
        }
        Rule::Length => {
            let [_, items] = args else {
                return Ok(None);
            };
            Ok(cells_of(cx, items, depth)?.map(|cells| Value::Nat(cx.region().nat(cells.count))))
        }
        Rule::ContentAt => {
            let ([elem, cells, index], Some(uninit)) =
                (args, builtins.ctor(Known::PreludeContentUninitialized))
            else {
                return Ok(None);
            };
            let Some(cells) = cells_of(cx, cells, depth)? else {
                return Ok(None);
            };
            let Some(index) = number_of(cx, *index, depth)? else {
                return Ok(None);
            };
            Ok(Some(match cells.at(&index) {
                Some(content) => content,
                None => crate::make::ctor_value(cx, uninit, cx.region().run([*elem])),
            }))
        }
        Rule::Contents => {
            let ([elem, items], Some(content), Some(init), Some(replicate)) = (
                args,
                builtins.type_con(Known::PreludeContent),
                builtins.ctor(Known::PreludeContentInitialized),
                builtins.global(Known::PreludeReplicate),
            ) else {
                return Ok(None);
            };
            let Some((_, count, item)) = repeat_of(cx, items, depth)? else {
                return Ok(None);
            };
            let cell = crate::make::type_con_value(cx, content, cx.region().run([*elem]));
            let full = crate::make::ctor_value(cx, init, cx.region().run([*elem, item]));
            let head = crate::make::global_value(cx, replicate)?;
            apply_at(
                cx,
                head,
                cx.region()
                    .run([cell, Value::Nat(cx.region().nat(count)), full]),
                depth,
            )
            .map(Some)
        }
        // The lowest byte of a closed number is the `u8` of it modulo 256
        // (`lang.md` 3.5).
        Rule::LowByte => {
            let [of] = args else {
                return Ok(None);
            };
            // The number is read through every call: the place of a
            // constructor, `choice(..)`, is a `.Successor` of a call (`lang.md` 3.5).
            let mut layers = BigUint::ZERO;
            let mut current = *of;
            let number = loop {
                match force_at(cx, current, depth)? {
                    Value::Nat(number) => break nat::add(&number, &layers),
                    Value::Ctor(id, args, ..)
                        if builtins.ctor(Known::PreludeNaturalZero) == Some(id)
                            && args.is_empty() =>
                    {
                        break layers;
                    }
                    Value::Ctor(id, args, ..)
                        if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(id)
                            && args.len() == 1 =>
                    {
                        layers = nat::add(&layers, &BigUint::from(1u32));
                        current = args[0];
                    }
                    _ => return Ok(None),
                }
            };
            let low = (number % BigUint::from(256u32))
                .iter_u64_digits()
                .next()
                .unwrap_or(0);
            let ty = lus_term::integer::IntegerType {
                sign: lus_term::integer::Sign::Unsigned,
                width: lus_term::integer::Width::W8,
            };
            Ok(Some(Value::integer(ty, low)))
        }
        // `natural(x)` and `integer(x)` of a literal are that literal as a `Natural` and as
        // an `Integer` (`lang.md` 2.11).
        Rule::MachineNat => {
            let Some((ty, _, magnitude)) = machine_literal(cx, args, depth)? else {
                return Ok(None);
            };
            Ok(match ty.sign {
                lus_term::integer::Sign::Unsigned => {
                    Some(Value::Nat(cx.region().nat(BigUint::from(magnitude))))
                }
                lus_term::integer::Sign::Signed => None,
            })
        }
        Rule::MachineInt => {
            let Some((_, negative, magnitude)) = machine_literal(cx, args, depth)? else {
                return Ok(None);
            };
            // Every integer has one spelling: `.NonNegative(n)`, and `.Negative(n - 1)`
            // for `-n`.
            let (Some(non_neg), Some(neg)) = (
                builtins.ctor(Known::PreludeIntegerNonNegative),
                builtins.ctor(Known::PreludeIntegerNegative),
            ) else {
                return Ok(None);
            };
            let (ctor, field) = match negative {
                true => (neg, magnitude.saturating_sub(1)),
                false => (non_neg, magnitude),
            };
            let field = Value::Nat(cx.region().nat(BigUint::from(field)));
            Ok(Some(crate::make::ctor_value(
                cx,
                ctor,
                cx.region().run([field]),
            )))
        }
        // `bits_of` of a float literal is its bits as a `Natural` (`lang.md` 2.11).
        Rule::BitsOf => {
            let [_, x] = args else {
                return Ok(None);
            };
            Ok(crate::float::literal_at(cx, x, depth)?
                .map(|(_, bits)| Value::Nat(cx.region().nat(BigUint::from(bits)))))
        }
        Rule::Lane => lane_call(cx, args, depth),
        Rule::Machine(computed) => machine_call(cx, id, computed, args, depth),
    }
}

/// `lane(v, i)` where `v` is what `splat` or `insert` gives and `i` is
/// closed and below the count: the statement of that call at lane `i`
/// (`lang.md` 2.10). An `insert` at another lane gives the lane of the
/// vector it was given, so a vector literal, `splat` then one `insert` per
/// item, is read down to the call that wrote lane `i`. Anything else stays
/// stuck.
///
/// The count is read off each call, whose keys are closed: the keys of
/// `lane` itself may still be unknowns that its vector fixes.
fn lane_call<'r>(
    cx: &Cx<'r>,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let builtins = *cx.signature.builtins();
    let ([.., v, i], Some(lane), Some(splat), Some(insert), Some(pattern)) = (
        args,
        builtins.global(Known::SimdLane),
        builtins.global(Known::SimdSplat),
        builtins.global(Known::SimdInsert),
        builtins.global(Known::FixedIntegersPattern),
    ) else {
        return Ok(None);
    };
    let Some(index) = number_of(cx, *i, depth)? else {
        return Ok(None);
    };
    let mut vector = *v;
    // The keys and the vector of the last `insert` passed, at another lane.
    let mut passed: Option<[Value<'r>; 4]> = None;
    let stuck = |passed: Option<[Value<'r>; 4]>| -> Result<Option<Value<'r>>, CoreError> {
        let Some([sign, width, lanes, before]) = passed else {
            return Ok(None);
        };
        let head = crate::make::global_value(cx, lane)?;
        let args = cx.region().run([sign, width, lanes, before, *i]);
        apply_at(cx, head, args, depth).map(Some)
    };
    loop {
        let Value::Rigid(Head::Global(id, ..), spine) = force_at(cx, vector, depth)? else {
            return stuck(passed);
        };
        let [Elim::App(call), Elim::Proj(0, _)] = &spine[..] else {
            return stuck(passed);
        };
        let (sign, width, lanes, x) = match &call[..] {
            [sign, width, lanes, x] if id == splat => (sign, width, lanes, x),
            [sign, width, lanes, _, _, x, _] if id == insert => (sign, width, lanes, x),
            _ => return stuck(passed),
        };
        let Some(count) = crate::simd::lanes_at(cx, lanes, depth)? else {
            return stuck(passed);
        };
        if index >= BigUint::from(count.count()) {
            return stuck(passed);
        }
        if let [_, _, _, before, at, _, _] = &call[..] {
            let Some((ty, bits)) = literal_of(&force_at(cx, *at, depth)?) else {
                return stuck(passed);
            };
            if ty.sign != lus_term::integer::Sign::Unsigned {
                return stuck(passed);
            }
            if BigUint::from(bits) != index {
                let keys = [*sign, *width, *lanes, *before];
                passed = Some(keys);
                vector = *before;
                continue;
            }
        }
        let head = crate::make::global_value(cx, pattern)?;
        let args = cx.region().run([*sign, *width, *x]);
        return apply_at(cx, head, args, depth).map(Some);
    }
}

// ---- the equations of the machine externs ----------------------------------

/// The equations of `lang.md` 2.15: an extern of `fixed_integers.lus` applied to
/// literals is the value its type names. `fixed_integer_sum` of `4000` and `96` is
/// `(4096, .Reflexivity)`, `less` of `3` and `4` is `.Yes` of a proof, and
/// `checked_sum` is `.Ok` of the sum when it fits and `.Error` of the
/// refutation when not.
///
/// A proof the equation gives and no term holds is the decided hole of
/// [`Equations`](lus_term::signature::Equations) applied to the literals. When an
/// argument is no literal, or a type the rule needs is not the one
/// `fixed_integers.lus` declares, no rule fires and the call stays stuck.
///
/// # Mirrors
///
/// `lus_kernel::eval::equation` checks this again: the equation of a machine
/// extern on literals (`lang.md` 2.15).
fn machine_call<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    computed: Computed,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    match computed {
        Computed::Operation(operation) => operation_call(cx, id, operation, args, depth),
        Computed::Wrapping(form) => wrapping_call(cx, id, form, args, depth),
        Computed::Checked(form) => checked_call(cx, id, form, args, depth),
        Computed::Conversion(form) => conversion_call(cx, id, form, args, depth),
        Computed::Named(named) => named_call(cx, id, named, args, depth),
        Computed::Float(op) => float_call(cx, id, op, args, depth),
        // `natural`, `integer` and `bits_of` are read with the functions of `Natural`,
        // and are no `Rule::Machine`.
        Computed::Nat | Computed::Int | Computed::BitsOf => Ok(None),
    }
}

/// The equation of an operation of `floats.lus` (`lang.md` 2.15): on float
/// literals, and on an integer literal for `from_integer`, it is the float
/// or the integer it gives with `.Reflexivity` for its equation. A float it gives
/// is the literal of its bits, `from_bits(p, n).x`. `from_bits` has no rule:
/// its call on a literal is what a float literal is. A test and a
/// comparison are `.Yes` or `.No`, as `less` and `equal` of integers are: a test
/// claims an equation of the class or of the sign, which `.Reflexivity` proves
/// where it holds, and every other answer holds the decided hole of
/// `Builtins.equations` for it, applied to the arguments.
///
/// # Mirrors
///
/// `lus_kernel::floats::float` checks this again: the equation of an operation
/// of floats.lus on literals, with .Reflexivity (`lang.md` 2.15).
fn float_call<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    op: FloatOp,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let operands = || args.get(op.keys()..op.keys() + op.operands());
    let floats = |cx: &Cx<'r>| -> Result<Option<(Precision, Vec<u64>)>, CoreError> {
        let Some(written) = operands() else {
            return Ok(None);
        };
        let mut found: Option<Precision> = None;
        let mut bits = Vec::with_capacity(written.len());
        for operand in written {
            let Some((precision, value)) = crate::float::literal_at(cx, operand, depth)? else {
                return Ok(None);
            };
            if found.is_some_and(|other| other != precision) {
                return Ok(None);
            }
            found = Some(precision);
            bits.push(value);
        }
        Ok(found.map(|precision| (precision, bits)))
    };
    let result = || result_type(cx, id, args, depth);
    match op {
        FloatOp::ToBits => {
            let Some((precision, bits)) = floats(cx)? else {
                return Ok(None);
            };
            let [value] = bits.as_slice() else {
                return Ok(None);
            };
            let integer = literal_value(precision.bits_type(), *value);
            pair_with_refl(cx, &result()?, integer, depth)
        }
        FloatOp::Negate | FloatOp::Abs | FloatOp::Copysign => {
            let Some((precision, bits)) = floats(cx)? else {
                return Ok(None);
            };
            let a = bits.first().copied().unwrap_or(0);
            let b = bits.get(1).copied().unwrap_or(0);
            let Some(value) = crate::float::sign_op(op, precision, a, b) else {
                return Ok(None);
            };
            let Some(float) = float_literal(cx, precision, args.first(), value, depth)? else {
                return Ok(None);
            };
            pair_with_refl(cx, &result()?, float, depth)
        }
        FloatOp::ToInteger => {
            let (Some(sign), Some(width)) = (args.get(1), args.get(2)) else {
                return Ok(None);
            };
            let (Some(sign), Some(width)) = (
                crate::integer::sign_at(cx, sign, depth)?,
                crate::integer::width_at(cx, width, depth)?,
            ) else {
                return Ok(None);
            };
            let Some((precision, bits)) = floats(cx)? else {
                return Ok(None);
            };
            let [value] = bits.as_slice() else {
                return Ok(None);
            };
            let target = IntegerType { sign, width };
            let integer = crate::float::to_integer(precision, *value, target);
            pair_with_refl(cx, &result()?, literal_value(target, integer), depth)
        }
        FloatOp::Sum
        | FloatOp::Difference
        | FloatOp::Product
        | FloatOp::Quotient
        | FloatOp::SquareRoot
        | FloatOp::FusedMultiplyAdd => {
            let Some((precision, bits)) = floats(cx)? else {
                return Ok(None);
            };
            let Some(value) = crate::float::arithmetic(op, precision, &bits) else {
                return Ok(None);
            };
            let Some(float) = float_literal(cx, precision, args.first(), value, depth)? else {
                return Ok(None);
            };
            pair_with_refl(cx, &result()?, float, depth)
        }
        FloatOp::IsNegative
        | FloatOp::IsNan
        | FloatOp::IsInfinite
        | FloatOp::IsZero
        | FloatOp::IsSubnormal
        | FloatOp::Less
        | FloatOp::LessEqual
        | FloatOp::Equal
        | FloatOp::NotEqual => {
            if floats(cx)?.is_none() {
                return Ok(None);
            }
            // The claim is the one `floats.lus` states, computed at the
            // literals (`lang.md` 2.11, 3.1).
            let ty = result()?;
            let Some(claim) =
                two_ctors(cx, &ty).and_then(|(_, _, applied)| applied.first().cloned())
            else {
                return Ok(None);
            };
            let Some(holds) = crate::closed::decide(cx, claim, depth)? else {
                return Ok(None);
            };
            let equations = cx.signature.builtins().equations();
            let no = op
                .decided()
                .and_then(|at| equations.float_no.get(at).copied().flatten());
            let proof = match (holds, op.comparison()) {
                (true, Some(at)) => Proof::Held(equations.float_yes.get(at).copied().flatten()),
                (true, None) => Proof::Same,
                (false, _) => Proof::Refuted(no),
            };
            decision(cx, id, args, proof, depth)
        }
        FloatOp::ToPrecision => {
            let Some(key) = args.get(1) else {
                return Ok(None);
            };
            let Some(to) = crate::float::precision_at(cx, key, depth)? else {
                return Ok(None);
            };
            let Some((from, bits)) = floats(cx)? else {
                return Ok(None);
            };
            let [value] = bits.as_slice() else {
                return Ok(None);
            };
            let Some(value) = crate::float::converted(from, to, *value) else {
                return Ok(None);
            };
            let Some(float) = float_literal(cx, to, Some(key), value, depth)? else {
                return Ok(None);
            };
            pair_with_refl(cx, &result()?, float, depth)
        }
        FloatOp::FromInteger => {
            let (Some(key), Some(n)) = (args.get(2), args.get(3)) else {
                return Ok(None);
            };
            let Some(precision) = crate::float::precision_at(cx, key, depth)? else {
                return Ok(None);
            };
            let Some((ty, bits)) = literal_of(&force_at(cx, *n, depth)?) else {
                return Ok(None);
            };
            let value = crate::float::from_integer(number(ty, bits), precision);
            let Some(float) = float_literal(cx, precision, Some(key), value, depth)? else {
                return Ok(None);
            };
            pair_with_refl(cx, &result()?, float, depth)
        }
        _ => Ok(None),
    }
}

/// The name of the field of the float `from_bits` gives, which a float
/// literal projects: `x` of `from_bits(p, n).x` (`lang.md` 2.11).
///
/// # Cost
///
/// One [`crate::float::precision_at`] of the precision, which forces it, one
/// result type of `from_bits` at two arguments, and one lookup of a
/// telescope.
pub fn from_bits_field<'r>(cx: &Cx<'r>, precision: &Value<'r>) -> Result<Option<Name>, CoreError> {
    let Some(from_bits) = cx.signature.builtins().global(Known::FloatsFromBits) else {
        return Ok(None);
    };
    let Some(found) = crate::float::precision_at(cx, precision, 0)? else {
        return Ok(None);
    };
    let args = cx
        .region()
        .run([*precision, literal_value(found.bits_type(), 0)]);
    let Value::TupleTy(closure, _) = result_type(cx, from_bits, &args, 0)? else {
        return Ok(None);
    };
    Ok(cx
        .store
        .telescope(closure.telescope)
        .and_then(|binders| binders.first().map(|binder| binder.name)))
}

/// The float literal of these bits: the field `x` of `from_bits` of the
/// precision `key` and the integer literal of the bits.
fn float_literal<'r>(
    cx: &Cx<'r>,
    precision: Precision,
    key: Option<&Value<'r>>,
    bits: u64,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let (Some(key), Some(from_bits)) = (key, cx.signature.builtins().global(Known::FloatsFromBits))
    else {
        return Ok(None);
    };
    let integer = literal_value(precision.bits_type(), bits);
    let args = cx.region().run([*key, integer]);
    // The name of the field is the one `from_bits` gives its float.
    let Value::TupleTy(closure, _) = result_type(cx, from_bits, &args, depth)? else {
        return Ok(None);
    };
    let Some(name) = cx
        .store
        .telescope(closure.telescope)
        .and_then(|binders| binders.first().map(|binder| binder.name))
    else {
        return Ok(None);
    };
    let call = apply_at(cx, crate::make::global_value(cx, from_bits)?, args, depth)?;
    project_at(cx, call, 0, name, depth).map(Some)
}

/// The equation of an operation an operator stands for, at the type of its
/// operands (`lang.md` 2.11 and 2.12): on two literals of one integer type
/// it is the value the operation gives, with `.Reflexivity` for its equation, or
/// the side of the `Decision` a comparison decides.
///
/// The arguments are the sign, the width, the two operands, and then what
/// the operation owes, which is never read. Where what is owed does not
/// hold, a result that does not fit, a divisor that is zero, a count that
/// is not below the width, no rule fires and the call stays stuck.
///
/// # Mirrors
///
/// `lus_kernel::integers::operation` checks this again: the equation of an
/// operation an operator stands for (`lang.md` 2.12).
fn operation_call<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    operation: Operation,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Some((ty, a_bits, b_bits)) = two_literals(cx, args, depth)? else {
        return Ok(None);
    };
    let (x, y) = (number(ty, a_bits), number(ty, b_bits));
    let equations = cx.signature.builtins().equations();
    let bits = match operation {
        Operation::Lt => {
            let proof = match x < y {
                true => Proof::Held(equations.lt_yes),
                false => Proof::Refuted(equations.lt_no),
            };
            return decision(cx, id, args, proof, depth);
        }
        Operation::Le => {
            let proof = match x <= y {
                true => Proof::Held(equations.le_yes),
                false => Proof::Refuted(equations.le_no),
            };
            return decision(cx, id, args, proof, depth);
        }
        Operation::Eq => {
            let proof = match x == y {
                true => Proof::Same,
                false => Proof::Refuted(equations.eq_no),
            };
            return decision(cx, id, args, proof, depth);
        }
        Operation::Ne => {
            let proof = match x != y {
                true => Proof::Held(equations.ne_yes),
                false => Proof::Refuted(equations.ne_no),
            };
            return decision(cx, id, args, proof, depth);
        }
        operation => exact(ty, operation, a_bits, b_bits),
    };
    let Some(bits) = bits else {
        return Ok(None);
    };
    let value = literal_value(ty, bits);
    let ty = result_type(cx, id, args, depth)?;
    pair_with_refl(cx, &ty, value, depth)
}

/// The two operands of an operation of `fixed_integers.lus`, after its sign and its
/// width, when both are literals of one integer type: the type and the bits
/// of each.
///
/// # Mirrors
///
/// `lus_kernel::integers::operands` checks this again: the two literals of one
/// type an operation takes (`lang.md` 2.12).
fn two_literals<'r>(
    cx: &Cx<'r>,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<(IntegerType, u64, u64)>, CoreError> {
    let (Some(a), Some(b)) = (args.get(2), args.get(3)) else {
        return Ok(None);
    };
    let a = force_at(cx, *a, depth)?;
    let b = force_at(cx, *b, depth)?;
    let (Some((ty, a_bits)), Some((other, b_bits))) = (literal_of(&a), literal_of(&b)) else {
        return Ok(None);
    };
    Ok((ty == other).then_some((ty, a_bits, b_bits)))
}

/// The number a literal of the type with these bits is.
fn number(ty: IntegerType, bits: u64) -> i128 {
    let (negative, magnitude) = ty.number_of(bits);
    match negative {
        true => -i128::from(magnitude),
        false => i128::from(magnitude),
    }
}

/// The bits of every width of the type, set.
fn mask_of(ty: IntegerType) -> u64 {
    match ty.width {
        Width::W64 => u64::MAX,
        width => (1u64 << width.bits()) - 1,
    }
}

/// A literal of the type with these bits, as a value.
fn literal_value<'r>(ty: IntegerType, bits: u64) -> Value<'r> {
    Value::integer(ty, bits)
}

/// What an operation that gives an integer gives on two literals of the
/// type, as bits, where what it owes holds (`lang.md` 2.12). `None` where it
/// does not: a result that does not fit, a divisor that is zero, a count that
/// is not below the width. A comparison gives no integer.
fn exact(ty: IntegerType, operation: Operation, a_bits: u64, b_bits: u64) -> Option<u64> {
    let (x, y) = (number(ty, a_bits), number(ty, b_bits));
    // A number as a literal of the type, when the type holds it.
    let fitted = |value: Option<i128>| -> Option<u64> {
        let value = value?;
        let magnitude = BigUint::from(value.unsigned_abs());
        ty.bits_of(value < 0, &magnitude)
    };
    // The count of a shift, when it is not below zero and is below the
    // width.
    let count = u32::try_from(y).ok().filter(|by| *by < ty.width.bits());
    match operation {
        Operation::Lt | Operation::Le | Operation::Eq | Operation::Ne => None,
        Operation::Add => fitted(x.checked_add(y)),
        Operation::Sub => fitted(x.checked_sub(y)),
        Operation::Mul => fitted(x.checked_mul(y)),
        // The division of the machine: the quotient is rounded towards
        // zero, and the remainder has the sign of the dividend. The lowest
        // value by `-1` has no quotient in the type.
        Operation::Div => fitted(x.checked_div(y)),
        Operation::Rem => match fitted(x.checked_div(y)) {
            Some(_) => fitted(x.checked_rem(y)),
            None => None,
        },
        Operation::And => Some(a_bits & b_bits),
        Operation::Or => Some(a_bits | b_bits),
        Operation::Xor => Some(a_bits ^ b_bits),
        // The bits a shift left pushes past the width are lost.
        Operation::Shl => count.map(|by| (a_bits << by) & mask_of(ty)),
        // A shift right is the quotient by `power_of_two` of the count, rounded
        // down, which keeps the sign.
        Operation::Shr => count.and_then(|by| fitted(Some(x >> by))),
    }
}

/// True when an operation an operator stands for has no value on its two
/// operands because what it owes does not hold of them: both are literals of
/// one type, and the result does not fit, the divisor is zero or the count
/// is not below the width (`lang.md` 2.12). A conversion is the same on its
/// one operand, a literal the target does not hold.
///
/// # Cost
///
/// One lookup of the builtin and, for an operation, the reading of its
/// literal operands ([`force_at`] on each, a fixed number of them): constant
/// in the size of the values apart from that forcing.
///
/// # Mirrors
///
/// `lus_kernel::integers::misses` checks this again: the literals break what an
/// operation owes (`lang.md` 2.12).
///
/// # Called by
///
/// `crate::strict::Run::call_global`.
pub fn owes_what_fails<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    args: &[Value<'r>],
    depth: u32,
) -> Result<bool, CoreError> {
    match cx.known_of(id).and_then(Builtins::computed_of) {
        Some(Computed::Operation(operation)) if operation.compares() => Ok(false),
        Some(Computed::Operation(operation)) => {
            let Some((ty, a_bits, b_bits)) = two_literals(cx, args, depth)? else {
                return Ok(false);
            };
            Ok(exact(ty, operation, a_bits, b_bits).is_none())
        }
        // `convert`, the first conversion: the others give a value on any
        // literal.
        Some(Computed::Conversion(0)) => Ok(matches!(converted(cx, args, depth)?, Some((_, None)))),
        Some(Computed::Named(named)) => {
            let Some((ty, operands)) = named_literals(cx, named, args, depth)? else {
                return Ok(false);
            };
            Ok(named_bits(ty, named, &operands).is_none())
        }
        _ => Ok(false),
    }
}

/// The equation of a wrapping form (`lang.md` 2.11): on two literals of one
/// integer type it is the value modulo `power_of_two` of the width, with `.Reflexivity` for
/// its equation. `form` is its place among `wrapping_sum`, `wrapping_difference` and
/// `wrapping_product`.
///
/// # Mirrors
///
/// `lus_kernel::integers::wrapping` checks this again: the equation of a
/// wrapping form (`lang.md` 2.11).
fn wrapping_call<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    form: usize,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Some((ty, a_bits, b_bits)) = two_literals(cx, args, depth)? else {
        return Ok(None);
    };
    // The bits of a number below zero are its two's complement, so the low
    // bits of the result on the bits are the result modulo the width, on
    // either sign.
    let bits = match form {
        0 => a_bits.wrapping_add(b_bits),
        1 => a_bits.wrapping_sub(b_bits),
        _ => a_bits.wrapping_mul(b_bits),
    } & mask_of(ty);
    let result = result_type(cx, id, args, depth)?;
    pair_with_refl(cx, &result, literal_value(ty, bits), depth)
}

/// The equation of a checked form (`lang.md` 2.11): on two literals of one
/// integer type it is `.Ok` of what its operator gives where what the
/// operator owes holds, and `.Error` of the refutation where it does not.
/// `form` is its place among the seven of `Builtins::checked`.
///
/// # Mirrors
///
/// `lus_kernel::integers::checked` checks this again: the equation of a checked
/// form (`lang.md` 2.11).
fn checked_call<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    form: usize,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    const OPERATIONS: [Operation; 7] = [
        Operation::Add,
        Operation::Sub,
        Operation::Mul,
        Operation::Div,
        Operation::Rem,
        Operation::Shl,
        Operation::Shr,
    ];
    let Some(operation) = OPERATIONS.get(form).copied() else {
        return Ok(None);
    };
    let Some((ty, a_bits, b_bits)) = two_literals(cx, args, depth)? else {
        return Ok(None);
    };
    let result = result_type(cx, id, args, depth)?;
    let Some((ok, error, applied)) = two_ctors(cx, &result) else {
        return Ok(None);
    };
    let [held, reason] = applied.as_ref() else {
        return Ok(None);
    };
    let (ctor, field) = match exact(ty, operation, a_bits, b_bits) {
        Some(bits) => (
            ok,
            pair_with_refl(cx, held, literal_value(ty, bits), depth)?,
        ),
        None => {
            let misses = cx.signature.builtins().equations().misses;
            (
                error,
                decided_proof(cx.region(), misses.get(form).copied().flatten(), args),
            )
        }
    };
    let Some(field) = field else {
        return Ok(None);
    };
    Ok(Some(crate::make::ctor_value(
        cx,
        ctor,
        cx.region().run([*held, *reason, field]),
    )))
}

/// The operands of a named operation (`lang.md` 2.11), after its keys, when
/// all are literals of one integer type: the type and the bits of each.
fn named_literals<'r>(
    cx: &Cx<'r>,
    named: Named,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<(IntegerType, Vec<u64>)>, CoreError> {
    let Some(written) = args.get(named.keys()..named.keys() + named.operands()) else {
        return Ok(None);
    };
    let mut found: Option<IntegerType> = None;
    let mut operands = Vec::with_capacity(written.len());
    for operand in written {
        let operand = force_at(cx, *operand, depth)?;
        let Some((ty, bits)) = literal_of(&operand) else {
            return Ok(None);
        };
        if found.is_some_and(|other| other != ty) {
            return Ok(None);
        }
        found = Some(ty);
        operands.push(bits);
    }
    Ok(found.map(|ty| (ty, operands)))
}

/// What a named operation gives on literals of the type, as the bits of
/// each integer of its result in order (`lang.md` 2.11). `None` where a
/// carry or a borrow is not 0 or 1, what `sum_with_carry` and `difference_with_borrow` owe.
fn named_bits(ty: IntegerType, named: Named, operands: &[u64]) -> Option<Vec<u64>> {
    let mask = mask_of(ty);
    let width = ty.width.bits();
    // The bits of a literal stand at the bottom of the word, with zeros
    // above the width.
    let unused = u64::BITS - width;
    let &a = operands.first()?;
    let b = operands.get(1).copied();
    let wide = |value: u64| u128::from(value);
    Some(match named {
        Named::Not => vec![!a & mask],
        Named::Popcount => vec![u64::from(a.count_ones())],
        Named::Clz => vec![u64::from(a.leading_zeros() - unused)],
        Named::Ctz => vec![u64::from(a.trailing_zeros().min(width))],
        Named::Bswap => vec![a.swap_bytes() >> unused],
        Named::Bitreverse => vec![a.reverse_bits() >> unused],
        Named::Min | Named::Max => {
            let b = b?;
            let lesser = number(ty, a) <= number(ty, b);
            vec![match lesser == (named == Named::Min) {
                true => a,
                false => b,
            }]
        }
        Named::RotateLeft | Named::RotateRight => {
            // The count is the bits of `b`, modulo the width.
            let count = u32::try_from(b? % u64::from(width)).ok()?;
            let count = match named {
                Named::RotateLeft => count,
                _ => (width - count) % width,
            };
            let turned = (wide(a) << count) | (wide(a) >> (width - count));
            vec![u64::try_from(turned & wide(mask)).ok()?]
        }
        Named::MulWide => {
            let product = wide(a) * wide(b?);
            let low = u64::try_from(product & wide(mask)).ok()?;
            let high = u64::try_from(product >> width).ok()?;
            vec![low, high]
        }
        Named::AddCarry | Named::SubBorrow => {
            let (b, carry) = (b?, *operands.get(2)?);
            if carry > 1 {
                return None;
            }
            let modulus = 1i128 << width;
            let whole = match named {
                Named::AddCarry => i128::from(a) + i128::from(b) + i128::from(carry),
                _ => i128::from(a) - i128::from(b) - i128::from(carry),
            };
            let low = u64::try_from(whole.rem_euclid(modulus)).ok()?;
            let out = u64::try_from(whole.div_euclid(modulus).abs()).ok()?;
            vec![low, out]
        }
    })
}

/// The equation of a named operation (`lang.md` 2.11): on literals of one
/// integer type it is the integers it gives, with `.Reflexivity` for its equation.
/// Where a carry or a borrow is not 0 or 1 no rule fires and the call stays
/// stuck.
///
/// # Mirrors
///
/// `lus_kernel::integers::named` checks this again: the equation of a named
/// operation (`lang.md` 2.11).
fn named_call<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    named: Named,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Some((ty, operands)) = named_literals(cx, named, args, depth)? else {
        return Ok(None);
    };
    let Some(bits) = named_bits(ty, named, &operands) else {
        return Ok(None);
    };
    let values = bits
        .into_iter()
        .map(|bits| literal_value(ty, bits))
        .collect();
    let result = result_type(cx, id, args, depth)?;
    tuple_with_refl(cx, &result, values, depth)
}

/// The operand of a conversion that is a literal, read at the target the
/// call names: the target, and the bits of the same number there when the
/// target holds it. `None` when the operand is no literal or the target is
/// not closed. The arguments are the sign and the width of the source, those
/// of the target, and the operand.
fn converted<'r>(
    cx: &Cx<'r>,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<(IntegerType, Option<u64>)>, CoreError> {
    let (Some(sign), Some(width), Some(x)) = (args.get(2), args.get(3), args.get(4)) else {
        return Ok(None);
    };
    let (Some(sign), Some(width)) = (
        crate::integer::sign_at(cx, sign, depth)?,
        crate::integer::width_at(cx, width, depth)?,
    ) else {
        return Ok(None);
    };
    let target = IntegerType { sign, width };
    let x = force_at(cx, *x, depth)?;
    let Some((source, bits)) = literal_of(&x) else {
        return Ok(None);
    };
    let (negative, magnitude) = source.number_of(bits);
    Ok(Some((
        target,
        target.bits_of(negative, &BigUint::from(magnitude)),
    )))
}

/// The equation of a conversion (`lang.md` 2.11), on a literal and a closed
/// target. `convert` is the same number at the target where the target holds
/// it, and stays stuck where it does not; `checked_convert` is `.Some` of it
/// or `.None`; `wrapping_convert` is the bits of the source, extended by its sign
/// and cut to the width of the target. `form` is its place among the three.
///
/// # Mirrors
///
/// `lus_kernel::integers::conversion` checks this again: the equation of a
/// conversion (`lang.md` 2.11).
fn conversion_call<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    form: usize,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Some((target, kept)) = converted(cx, args, depth)? else {
        return Ok(None);
    };
    let result = result_type(cx, id, args, depth)?;
    match form {
        0 => match kept {
            Some(bits) => pair_with_refl(cx, &result, literal_value(target, bits), depth),
            None => Ok(None),
        },
        1 => {
            // `Option` declares `.None` and then `.Some`.
            let Some((none, some, applied)) = two_ctors(cx, &result) else {
                return Ok(None);
            };
            let [held] = applied.as_ref() else {
                return Ok(None);
            };
            match kept {
                Some(bits) => {
                    let Some(pair) = pair_with_refl(cx, held, literal_value(target, bits), depth)?
                    else {
                        return Ok(None);
                    };
                    Ok(Some(crate::make::ctor_value(
                        cx,
                        some,
                        cx.region().run([*held, pair]),
                    )))
                }
                None => Ok(Some(crate::make::ctor_value(
                    cx,
                    none,
                    cx.region().run([*held]),
                ))),
            }
        }
        _ => {
            let Some(x) = args.get(4) else {
                return Ok(None);
            };
            let x = force_at(cx, *x, depth)?;
            let Some((source, bits)) = literal_of(&x) else {
                return Ok(None);
            };
            // The two's complement of the number at 64 bits is its bits
            // extended by the sign of the source.
            let (negative, magnitude) = source.number_of(bits);
            let extended = match negative {
                true => magnitude.wrapping_neg(),
                false => magnitude,
            };
            let bits = extended & mask_of(target);
            pair_with_refl(cx, &result, literal_value(target, bits), depth)
        }
    }
}

/// What a `Decision` of an equation holds.
enum Proof {
    /// `.Yes` of the decided hole applied to the literals.
    Held(Option<DecidedId>),
    /// `.Yes(.Reflexivity)`: the proposition is an equality of two equal literals.
    Same,
    /// `.No` of the decided hole applied to the literals.
    Refuted(Option<DecidedId>),
}

/// The result type of a global applied to these arguments, as its declared
/// type says, forced.
///
/// # Mirrors
///
/// `lus_kernel::eval::result_type` checks this again: the result type of an
/// extern at its arguments (`lang.md` 2.15).
fn result_type<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    let decl = cx.signature.global(id).ok_or(CoreError::BadId)?;
    let ty = force_at(cx, eval_at(cx, &Env::empty(), decl.ty, depth)?, depth)?;
    let Value::Pi(closure, _) = ty else {
        return Err(CoreError::Malformed);
    };
    let result = close_body(cx, &closure, args, depth)?;
    force_at(cx, result, depth)
}

/// A proof of the decided hole `id` of an equation at these arguments.
fn decided_proof<'r>(
    region: &'r Region,
    id: Option<DecidedId>,
    args: &[Value<'r>],
) -> Option<Value<'r>> {
    let id = id?;
    Some(Value::Rigid(
        Head::Decided(id, Env::empty()),
        Spine::one(Elim::App(region.run(args.to_vec()))),
    ))
}

/// `.Reflexivity` of an equality type, when the type is `Equal` of the prelude.
///
/// # Cost
///
/// One [`force_at`] of the type and a clone of its parameters: linear in the
/// parameters of `Equal`.
///
/// # Mirrors
///
/// `lus_kernel::eval::refl_of` checks this again: Reflexivity of an equality whose
/// sides convert (`lang.md` 2.15).
///
/// # Called by
///
/// [`branch_proofs`], [`crate::check::nosize::by_computation`].
pub(crate) fn refl_of<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let builtins = cx.signature.builtins();
    let Value::TypeCon(id, applied, levels) = force_at(cx, *ty, depth)? else {
        return Ok(None);
    };
    if builtins.type_con(Known::PreludeEqual) != Some(id) {
        return Ok(None);
    }
    let decl = cx.signature.type_con(id).ok_or(CoreError::BadId)?;
    let Some(&refl) = decl.ctors.first() else {
        return Ok(None);
    };
    let params = cx.store.telescope_len(decl.own_params) as usize;
    let held: Vec<Value> = applied.iter().take(params).cloned().collect();
    if held.len() != params {
        return Ok(None);
    }
    // The proof of the equality at its levels (`lang.md` 1.4).
    Ok(Some(Value::Ctor(refl, cx.region().run(held), levels)))
}

/// A pair of a value and the `.Reflexivity` its second field asks for, of this tuple
/// type: `(sum, .Reflexivity)` of `(sum: u64, equal: Equal(natural(sum), ...))`. The equality
/// holds by computation once the value is a literal, which is what the
/// equation says.
fn pair_with_refl<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    value: Value<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    tuple_with_refl(cx, ty, vec![value], depth)
}

/// The same of a tuple type of several values and the equation last:
/// `(low, high, .Reflexivity)` of `wide_product`.
fn tuple_with_refl<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    values: Vec<Value<'r>>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Value::TupleTy(closure, _) = force_at(cx, *ty, depth)? else {
        return Ok(None);
    };
    let binders = cx
        .store
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?;
    let Some((last, firsts)) = binders.split_last() else {
        return Ok(None);
    };
    if firsts.len() != values.len() {
        return Ok(None);
    }
    // `.Reflexivity` holds the parameters of `Equal` and never its index, the other
    // side of the equation, so the index is not computed: a `constant` pays it
    // at every turn of a loop that adds (`lang.md` 2.15). The head is read
    // as a value, since a module may name `Equal` through a path.
    if let Some(Term::App(head, args)) = cx.store.term(last.ty)
        && last.default.given().is_none()
    {
        let env = values
            .iter()
            .fold(closure.env, |env, value| env.push(cx.region(), *value));
        if let Value::TypeCon(id, applied, levels) =
            force_at(cx, eval_at(cx, &env, head, depth)?, depth)?
            && applied.is_empty()
            && cx.signature.builtins().type_con(Known::PreludeEqual) == Some(id)
        {
            let decl = cx.signature.type_con(id).ok_or(CoreError::BadId)?;
            let params = cx.store.telescope_len(decl.own_params) as usize;
            if let (Some(&refl), Some(written)) =
                (decl.ctors.first(), cx.store.terms(args).get(..params))
            {
                let held = written
                    .iter()
                    .map(|&param| eval_at(cx, &env, param, depth))
                    .collect::<Result<Vec<_>, _>>()?;
                let mut fields = values;
                fields.push(Value::Ctor(refl, cx.region().run(held), levels));
                return Ok(Some(Value::Tuple(
                    Lazy::ready(cx.region(), *ty),
                    cx.region().run(fields),
                )));
            }
        }
    }
    // The last value is never read: no binder stands under it.
    let mut given = values.clone();
    given.push(Value::integer(IntegerType::U64, 0));
    let opened = open_telescope(cx, &closure, &given, depth)?;
    let Some(last) = opened.last() else {
        return Ok(None);
    };
    let Some(refl) = refl_of(cx, &last.ty, depth)? else {
        return Ok(None);
    };
    let mut fields = values;
    fields.push(refl);
    Ok(Some(Value::Tuple(
        Lazy::ready(cx.region(), *ty),
        cx.region().run(fields),
    )))
}

/// The two constructors of a type of two, in declaration order, with the
/// arguments of the type: `Decision` and `Result` of the prelude.
fn two_ctors<'r>(cx: &Cx<'r>, ty: &Value<'r>) -> Option<(CtorId, CtorId, Args<'r>)> {
    let Value::TypeCon(id, applied, ..) = ty else {
        return None;
    };
    let decl = cx.signature.type_con(*id)?;
    match decl.ctors.as_slice() {
        [first, second] => Some((*first, *second, *applied)),
        _ => None,
    }
}

/// `.Yes` or `.No` of the `Decision` the extern returns.
fn decision<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    args: &[Value<'r>],
    proof: Proof,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let ty = result_type(cx, id, args, depth)?;
    let Some((yes, no, applied)) = two_ctors(cx, &ty) else {
        return Ok(None);
    };
    let Some(proposition) = applied.first().cloned() else {
        return Ok(None);
    };
    let (ctor, field) = match proof {
        Proof::Held(hole) => (yes, decided_proof(cx.region(), hole, args)),
        Proof::Same => (yes, refl_of(cx, &proposition, depth)?),
        Proof::Refuted(hole) => (no, decided_proof(cx.region(), hole, args)),
    };
    let Some(field) = field else {
        return Ok(None);
    };
    Ok(Some(crate::make::ctor_value(
        cx,
        ctor,
        cx.region().run([proposition, field]),
    )))
}

/// One field of a tuple or of a one-constructor value, by its number. The name
/// rides along so that a stuck projection can be written back out.
///
/// # Cost
///
/// One [`project_at`] from depth 0.
pub fn project<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    field: u32,
    name: Name,
) -> Result<Value<'r>, CoreError> {
    project_at(cx, value, field, name, 0)
}

/// The same, counting from a depth a caller already reached.
///
/// # Cost
///
/// One [`see_through_local`] of the value, then constant for a tuple or a
/// constructor (a lookup of the field; a constructor reads the signature once
/// for its arity). A constructor under a cast costs one
/// [`field_under_cast`]. A stuck value pushes the projection on its spine,
/// which copies a spine of two or more; a glued value gets a new cell that is
/// not run.
///
/// # Mirrors
///
/// `lus_kernel::eval::project` checks this again: the projection of a field
/// from a tuple, a constructor or a constructor under a cast (`lang.md` 1.5,
/// 2.10, 2.13).
///
/// # Called by
///
/// [`project`], [`eval_at`], [`apply_spine`],
/// `crate::check::typing::field_under`.
pub fn project_at<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    field: u32,
    name: Name,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    match see_through_local(cx, value, depth.saturating_add(1))? {
        Value::Tuple(_, fields) => at(&fields, field as usize),
        Value::Ctor(id, args, ..) => {
            // The parameters of the type come before the fields.
            let (params, _) = ctor_arity(cx, id)?;
            at(&args, params.saturating_add(field as usize))
        }
        // A constructor under a cast gives its field cast along the cast,
        // as the branch of a `match` reads it, whatever the indices the cast
        // gives it (`lang.md` 1.5 and 2.10).
        Value::Rigid(Head::Cast(cast), spine)
            if spine.is_empty()
                && let Some(found) =
                    field_under_cast(cx, cast.get(), field, depth.saturating_add(1))? =>
        {
            Ok(found)
        }
        Value::Rigid(head, mut spine) => {
            spine.push(cx.region(), Elim::Proj(field, name));
            Ok(Value::Rigid(head, spine))
        }
        Value::Flex(meta, mut spine) => {
            spine.push(cx.region(), Elim::Proj(field, name));
            Ok(Value::Flex(meta, spine))
        }
        Value::Unfold(head, mut spine, work) => {
            let glued = Lazy::new(cx.region(), Work::Project(work, field, name));
            spine.push(cx.region(), Elim::Proj(field, name));
            Ok(Value::Unfold(head, spine, glued))
        }
        // A projection of anything else is a term that cannot be: `Proj` is
        // for a tuple and for a type with one constructor (2.10).
        _ => Err(CoreError::Malformed),
    }
}

/// The field `field` of a constructor under a cast between two applications
/// of its `type`: the field at the target's parameters, cast along the
/// cast's equality, as [`under_cast`] gives the branch of a `match` its
/// fields. `None` where the value cast is no constructor of that `type`.
///
/// # Cost
///
/// One [`cast_constructor`], which casts every field up to the last, since
/// the type of a field stands on the fields before it.
fn field_under_cast<'r>(
    cx: &Cx<'r>,
    cast: &CastValue<'r>,
    field: u32,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Value::Ctor(ctor, args, ..) = force_at(cx, cast.value, depth)? else {
        return Ok(None);
    };
    let from = force_at(cx, cast.from, depth)?;
    let to = force_at(cx, cast.to, depth)?;
    let Some((Value::Ctor(_, whole, ..), _)) =
        cast_constructor(cx, (&from, &to), cast.eq, (ctor, &args), depth)?
    else {
        return Ok(None);
    };
    let (params, _) = ctor_arity(cx, ctor)?;
    at(&whole, params.saturating_add(field as usize)).map(Some)
}

/// How many parameters the type of this constructor takes, and how many
/// fields the constructor itself takes. A constructor whose type the signature
/// does not hold is a bad id and not a constructor of no parameters.
///
/// # Mirrors
///
/// `lus_kernel::eval::ctor_shape` checks this again: how many parameters and
/// fields a constructor has (`lang.md` 2.4).
fn ctor_arity<'r>(cx: &Cx<'r>, id: CtorId) -> Result<(usize, usize), CoreError> {
    let decl = cx.signature.ctor(id).ok_or(CoreError::BadId)?;
    let owner = cx
        .signature
        .type_con(decl.type_con)
        .ok_or(CoreError::BadId)?;
    let params = cx.store.telescope_len(owner.own_params) as usize;
    let fields = cx.store.telescope_len(decl.own_fields) as usize;
    Ok((params, fields))
}

/// The value at a place of a list, which a well typed term always holds. A
/// field number past the end is a term that cannot be.
fn at<'r>(values: &[Value<'r>], place: usize) -> Result<Value<'r>, CoreError> {
    values.get(place).cloned().ok_or(CoreError::Malformed)
}

/// Two runs of values, one after the other. When one is empty the other is
/// the answer and is shared, not copied: a constructor or a type former is
/// evaluated with no argument and then applied to all of them.
fn joined<'r>(region: &'r Region, first: &Args<'r>, second: &Args<'r>) -> Args<'r> {
    if first.is_empty() {
        return *second;
    }
    if second.is_empty() {
        return *first;
    }
    region.run(first.iter().chain(second.iter()).copied())
}

/// What a `match` does when its scrutinee arrives. A scrutinee that is stuck
/// puts the `match` on its spine and leaves every branch unevaluated.
///
/// # Cost
///
/// One [`see_through_local`] of the scrutinee. A constructor, a number or a
/// tuple takes its branch: the branch lookup is linear in the number of
/// branches, and then one [`eval_at`] of the one body taken, after the
/// hypotheses of the branch are proved ([`branch_proofs`], one [`eval_at`] and
/// one [`refl_of`] each). The other branches are not read. A stuck scrutinee
/// puts the `match` on its spine and reads no branch.
///
/// # Mirrors
///
/// `lus_kernel::eval::take_apart` checks this again: the branch a match takes
/// on its scrutinee (`lang.md` 2.6).
///
/// # Called by
///
/// [`eval_at`], [`apply_spine`], `crate::value::Lazy::run`.
pub fn match_value<'r>(
    cx: &Cx<'r>,
    scrutinee: Value<'r>,
    id: MatchId,
    env: Env<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    let data = cx.store.match_data(id).ok_or(CoreError::BadId)?;
    match see_through_local(cx, scrutinee, next)? {
        Value::Ctor(ctor, args, ..) => {
            let (params, fields) = ctor_arity(cx, ctor)?;
            // A constructor that does not hold every field yet cannot be taken
            // apart: the branch binds the fields its declaration names.
            if args.len() != params.saturating_add(fields) {
                return Err(CoreError::Malformed);
            }
            let bound: Vec<Value> = args.iter().skip(params).cloned().collect();
            take_branch(cx, &data, Some(ctor), bound, &env, next)
        }
        // A closed number is `zero` or `successor` of the number before it.
        Value::Nat(value) => {
            let builtins = cx.signature.builtins();
            let (ctor, fields) = match nat::pred(&value) {
                None => (builtins.ctor(Known::PreludeNaturalZero), Vec::new()),
                Some(before) => (
                    builtins.ctor(Known::PreludeNaturalSuccessor),
                    vec![Value::Nat(cx.region().nat(before))],
                ),
            };
            match ctor {
                Some(ctor) => take_branch(cx, &data, Some(ctor), fields, &env, next),
                // With no `zero` and `successor` nothing says which branch of a
                // number is which, but a catch-all takes them all.
                None => match data.default {
                    Some(body) => eval_at(cx, &env, body, next),
                    None => Err(CoreError::Malformed),
                },
            }
        }
        // A tuple has one branch, which binds every field.
        Value::Tuple(_, fields) => take_branch(cx, &data, None, fields.to_vec(), &env, next),
        // A proof says nothing by its value, and a type of one constructor
        // with no field has one value: the `match` takes its one branch
        // where the indices it is at are plainly the constructor's
        // (`lang.md` 1.5, 2.3).
        other if let Some(taken) = branch_by_indices(cx, &data, other, &env, next)? => Ok(taken),
        // A constructor under a cast is that constructor, with the cast
        // pushed through its fields: its branch is taken whatever the indices
        // the cast gives it, since the equality the cast holds makes them the
        // ones the constructor fixes (`lang.md` 1.5).
        Value::Rigid(Head::Cast(cast), spine)
            if spine.is_empty()
                && let Some(taken) = under_cast(cx, &data, cast.get(), &env, next)? =>
        {
            Ok(taken)
        }
        Value::Rigid(head, mut spine) => {
            spine.push(cx.region(), Elim::Match(id, env));
            Ok(Value::Rigid(head, spine))
        }
        Value::Flex(meta, mut spine) => {
            spine.push(cx.region(), Elim::Match(id, env));
            Ok(Value::Flex(meta, spine))
        }
        Value::Unfold(head, mut spine, work) => {
            let glued = Lazy::new(cx.region(), Work::Match(work, id, env));
            spine.push(cx.region(), Elim::Match(id, env));
            Ok(Value::Unfold(head, spine, glued))
        }
        // A `match` on a function or on a sort is a term that cannot be.
        _ => Err(CoreError::Malformed),
    }
}

/// The branch a `match` takes by the indices of the type its scrutinee was
/// checked at, whatever the scrutinee is ([`by_indices`]), where evaluation
/// sees each index plainly the constructor's ([`plainly_same`]). `None`
/// where it does not take it: the `match` waits, and conversion compares the
/// indices in full.
///
/// # Cost
///
/// One [`fields_by_indices`]; the branch evaluated where it takes it.
pub(crate) fn branch_by_indices<'r>(
    cx: &Cx<'r>,
    data: &MatchData,
    scrutinee: Value<'r>,
    env: &Env<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Some((ctor, fields)) = fields_by_indices(cx, data, scrutinee, env, depth, plainly_same)?
    else {
        return Ok(None);
    };
    take_branch(cx, data, Some(ctor), fields, env, depth).map(Some)
}

/// The one constructor a `match` takes by its indices, with the projections
/// of the scrutinee as its fields, where `same` finds each index the
/// scrutinee is at equal to the one the constructor gives there.
///
/// # Cost
///
/// One [`by_indices`], and one `same` for each index.
pub(crate) fn fields_by_indices<'r>(
    cx: &Cx<'r>,
    data: &MatchData,
    scrutinee: Value<'r>,
    env: &Env<'r>,
    depth: u32,
    same: fn(&Cx<'r>, &Value<'r>, &Value<'r>, u32) -> Result<bool, CoreError>,
) -> Result<Option<(CtorId, Vec<Value<'r>>)>, CoreError> {
    let Some(indices) = by_indices(cx, data, scrutinee, env, depth)? else {
        return Ok(None);
    };
    for (written, at) in indices.pairs {
        if !same(cx, &written, &at, depth)? {
            return Ok(None);
        }
    }
    Ok(Some((indices.ctor, indices.fields)))
}

/// What [`by_indices`] reads off a `match`: the one constructor of the type
/// its scrutinee was checked at, the projections of the scrutinee as its
/// fields, and each index the constructor gives beside the one the
/// scrutinee is at.
pub(crate) struct ByIndices<'r> {
    /// The one constructor of the type.
    pub ctor: CtorId,
    /// The fields of the scrutinee, as its projections.
    pub fields: Vec<Value<'r>>,
    /// Each index the constructor gives at the fields, and the one the
    /// scrutinee is at.
    pub pairs: Vec<(Value<'r>, Value<'r>)>,
}

/// The parts a `match` is taken by its indices with (`lang.md` 1.5, 2.3):
/// a `match` on a value of a type of one constructor, where the type is a
/// claim or the constructor has no field, is that constructor's branch
/// once the indices of the type it holds ([`MatchData::of`]) convert with
/// those the constructor gives at the projections of the scrutinee. Which
/// proof, or which value of one value, stands is never read. `None` where
/// the `match` holds no type, the type has more than one constructor, or a
/// constructor of fields of a type that is no claim.
///
/// # Cost
///
/// The type the `match` holds forced, one projection of the scrutinee for
/// each field, and each index the constructor gives evaluated at them.
pub(crate) fn by_indices<'r>(
    cx: &Cx<'r>,
    data: &MatchData,
    scrutinee: Value<'r>,
    env: &Env<'r>,
    depth: u32,
) -> Result<Option<ByIndices<'r>>, CoreError> {
    let (Some(of), Some(type_con)) = (data.of, data.type_con) else {
        return Ok(None);
    };
    let decl = cx.signature.type_con(type_con).ok_or(CoreError::BadId)?;
    let [ctor] = decl.ctors.as_slice() else {
        return Ok(None);
    };
    let (ctor, claim) = (*ctor, decl.claim);
    let params = cx.store.telescope_len(decl.own_params) as usize;
    let ctor_decl = cx.signature.ctor(ctor).ok_or(CoreError::BadId)?;
    let names: Vec<Name> = cx
        .store
        .telescope(ctor_decl.own_fields)
        .ok_or(CoreError::BadId)?
        .iter()
        .map(|binder| binder.name)
        .collect();
    // The fields of a value that is no proof are data: only a constructor
    // with none is all there is of its type.
    if !claim && !names.is_empty() {
        return Ok(None);
    }
    let Value::TypeCon(found, args, levels) = force_at(cx, eval_at(cx, env, of, depth)?, depth)?
    else {
        return Ok(None);
    };
    if found != type_con || args.len() < params {
        return Ok(None);
    }
    let mut fields = Vec::with_capacity(names.len());
    for (place, name) in names.into_iter().enumerate() {
        fields.push(project_at(cx, scrutinee, count(place), name, depth)?);
    }
    let under = former_env(cx, found, levels)
        .extend(cx.region(), args.iter().take(params).cloned())
        .extend(cx.region(), fields.iter().cloned());
    let written = cx.store.terms(ctor_decl.own_result_indices).to_vec();
    if written.len() != args.len().saturating_sub(params) {
        return Err(CoreError::Malformed);
    }
    let mut pairs = Vec::with_capacity(written.len());
    for (term, at) in written.into_iter().zip(args.iter().skip(params)) {
        pairs.push((eval_at(cx, &under, term, depth)?, *at));
    }
    Ok(Some(ByIndices {
        ctor,
        fields,
        pairs,
    }))
}

/// The branch a `match` takes on a constructor under a cast: the branch of
/// that constructor, at its fields with the cast pushed through them. The
/// hypotheses of the branch are given the proof of the cast, which no rule
/// reads. `None` where the value cast is no constructor of the type the
/// `match` takes apart.
fn under_cast<'r>(
    cx: &Cx<'r>,
    data: &MatchData,
    cast: &CastValue<'r>,
    env: &Env<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Value::Ctor(ctor, args, ..) = force_at(cx, cast.value, depth)? else {
        return Ok(None);
    };
    let decl = cx.signature.ctor(ctor).ok_or(CoreError::BadId)?;
    if data.type_con != Some(decl.type_con) {
        return Ok(None);
    }
    let from = force_at(cx, cast.from, depth)?;
    let to = force_at(cx, cast.to, depth)?;
    let Some((Value::Ctor(_, whole, ..), _)) =
        cast_constructor(cx, (&from, &to), cast.eq, (ctor, &args), depth)?
    else {
        return Ok(None);
    };
    let (params, _) = ctor_arity(cx, ctor)?;
    let fields: Vec<Value<'r>> = whole.iter().skip(params).cloned().collect();
    let Some(branch) = cx
        .store
        .branches(data.branches)
        .iter()
        .find(|branch| branch.ctor == Some(ctor))
        .copied()
    else {
        return take_branch(cx, data, Some(ctor), fields, env, depth).map(Some);
    };
    let env = env.extend(cx.region(), fields);
    let env = branch_proofs_or(cx, &env, branch.hypotheses, Some(cast.eq), depth)?;
    eval_at(cx, &env, branch.body, depth).map(Some)
}

/// The branch of this constructor, or the catch-all when it has none. The body
/// stands under the fields of the constructor, not under the parameters of its
/// type.
///
/// # Cost
///
/// One look along the branches for the constructor's, then the proofs of its
/// hypotheses ([`branch_proofs`]) and one [`eval_at`] of its body.
///
/// # Called by
///
/// [`match_value`], `crate::conv::Conversion::taken_by_its_indices`.
pub(crate) fn take_branch<'r>(
    cx: &Cx<'r>,
    data: &MatchData,
    ctor: Option<CtorId>,
    fields: Vec<Value<'r>>,
    env: &Env<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    match cx
        .store
        .branches(data.branches)
        .iter()
        .find(|branch| branch.ctor == ctor)
    {
        // The body stands under the fields and then the hypotheses of its
        // branch (`lang.md` 2.6).
        Some(branch) => {
            let env = env.extend(cx.region(), fields);
            let env = branch_proofs(cx, &env, branch.hypotheses, depth)?;
            eval_at(cx, &env, branch.body, depth)
        }
        // A catch-all stands under no binder: its name is the scrutinee.
        None => match data.default {
            Some(body) => eval_at(cx, env, body, depth),
            // A constructor with no branch and no catch-all: index
            // unification said it cannot fit, and here it is.
            None => Err(CoreError::Malformed),
        },
    }
}

/// `env`, the environment of a `match` with the fields of the branch taken
/// after it, extended with the proofs of the branch's hypotheses. A value
/// that reduced to the constructor is equal to it, and its indices are the
/// constructor's, so each proof is `.Reflexivity` of its `Equal` (`lang.md` 2.6). A
/// hypothesis whose type is not an `Equal` is a term that cannot be.
///
/// # Cost
///
/// One [`eval_at`] and one [`refl_of`] per hypothesis of the branch, each under
/// the ones before it.
///
/// # Mirrors
///
/// `lus_kernel::matching::proofs` checks this again: the proofs a branch gives
/// its hypotheses (`lang.md` 2.6).
///
/// # Called by
///
/// [`take_branch`].
pub(crate) fn branch_proofs<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    hypotheses: TelescopeId,
    depth: u32,
) -> Result<Env<'r>, CoreError> {
    branch_proofs_or(cx, env, hypotheses, None, depth)
}

/// [`branch_proofs`], where a hypothesis that is no `Equal` of two sides that
/// are one takes `otherwise` as its proof, where one is given: the branch of
/// a constructor under a cast, whose equations hold by the cast.
fn branch_proofs_or<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    hypotheses: TelescopeId,
    otherwise: Option<Value<'r>>,
    depth: u32,
) -> Result<Env<'r>, CoreError> {
    let binders: Vec<TermId> = cx
        .store
        .telescope(hypotheses)
        .ok_or(CoreError::BadId)?
        .iter()
        .map(|binder| binder.ty)
        .collect();
    let mut env = *env;
    for ty in binders {
        // Each hypothesis's type stands under the ones before it.
        let ty = eval_at(cx, &env, ty, depth)?;
        let proof = match (refl_of(cx, &ty, depth)?, otherwise) {
            (Some(proof), _) | (None, Some(proof)) => proof,
            (None, None) => return Err(CoreError::Malformed),
        };
        env = env.push(cx.region(), proof);
    }
    Ok(env)
}

// ---- forcing ---------------------------------------------------------------

/// Whether a glued call may be unfolded. Conversion tries its first attempt
/// without unfolding anything.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Unfolding {
    /// Stop at a glued call: see through solved metas and defined variables
    /// only.
    No,
    /// Unfold whatever stands in the way of the head normal form, but a call
    /// of `to_bytes`: the checker reads it as it is written (`lang.md` 3.5).
    Yes,
    /// Unfold every glued call, `to_bytes` too: what conversion does with a
    /// call that the other side does not share.
    All,
}

/// The value forced as far as it is written: a glued call stays the call,
/// and a glued constant, which takes no argument, is unfolded, since its
/// name says nothing of what it is.
///
/// # Cost
///
/// One [`force_at_with`] without unfolding, and one read of the glued
/// definition for each glued constant at the head, a chain at most
/// [`MAX_DEPTH`] long: each link is the value of one definition.
///
/// # Called by
///
/// [`written_call`], `lus_elab::address::written`,
/// `lus_elab::content::written`.
pub fn force_written<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    let mut current = value;
    for _ in 0..MAX_DEPTH {
        match force_at_with(cx, current, depth, Unfolding::No)? {
            Value::Unfold(UnfoldHead::Global(..), spine, work) if spine.is_empty() => {
                current = work.get(cx, depth)?;
            }
            other => return Ok(other),
        }
    }
    Err(CoreError::TooDeep)
}

/// The global a value calls and its arguments, as the call is written: a
/// glued call is read before it unfolds, so a definition the library names,
/// as `at_cell` and `bytes_of` are, is seen by its name.
///
/// # Cost
///
/// One [`force_written`], then a look at the head and the spine; it clones the
/// shared arguments as a pointer copy.
///
/// # Called by
///
/// `lus_elab::address::call_of`.
pub fn written_call<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<(GlobalId, Args<'r>)>, CoreError> {
    Ok(match force_written(cx, *value, depth)? {
        Value::Rigid(Head::Global(id, ..), spine)
        | Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => match spine.as_slice() {
            [Elim::App(args)] => Some((id, *args)),
            _ => None,
        },
        _ => None,
    })
}

/// The value in weak head normal form: glued values are unfolded, a solved
/// meta is seen through, and a variable with a local definition is replaced by
/// it.
///
/// # Cost
///
/// One [`force_at`] from depth 0.
pub fn force<'r>(cx: &Cx<'r>, value: Value<'r>) -> Result<Value<'r>, CoreError> {
    force_at(cx, value, 0)
}

/// The same, counting from a depth a caller already reached. A chain of
/// unfoldings that never ends stops at `MAX_DEPTH`.
///
/// # Cost
///
/// One [`force_loop`] that unfolds: it steps the head only, one turn per
/// glued call, solved meta, defined variable or builtin rule at the head,
/// running the work of each glued call once ([`crate::value::Lazy::get`]),
/// and applies the spine that waited on it ([`apply_spine`]). The arguments
/// are not walked. A value already forced costs one step. It never returns
/// before the head is in weak head normal form, so a chain of unfoldings that
/// does not end is `TooDeep` at [`MAX_DEPTH`].
///
/// # Called by
///
/// [`crate::walk::Walk::judge`], [`crate::quote::quote_constant`],
/// [`number_of`], [`crate::conv::full_cells`], [`crate::walk::argument_of`].
pub fn force_at<'r>(cx: &Cx<'r>, value: Value<'r>, depth: u32) -> Result<Value<'r>, CoreError> {
    force_at_with(cx, value, depth, Unfolding::Yes)
}

/// What a binding glued to its level stands for where it is read: the
/// constructor a branch gave its level, or the value it was bound to
/// (`lang.md` 2.6, 2.7).
///
/// # Cost
///
/// One [`Cx::glued_def`] (a scan of the stack of definitions), one look at
/// the names, and, when neither is found, one [`crate::value::Lazy::get`] of
/// the binding: the cost of that work the first time.
///
/// # Called by
///
/// [`see_through_local`], [`force_loop`], `lus_elab::expr::value_of`.
pub fn local_value<'r>(
    cx: &Cx<'r>,
    level: Lvl,
    value: &Lazy<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    match cx
        .glued_def(level, value.address())
        .or_else(|| cx.name_of(level))
    {
        Some(defined) => Ok(*defined),
        None => value.get(cx, depth),
    }
}

/// The value with the glue of a binding taken off, read as
/// [`local_value`] says; any other value as it is. An elimination reads a
/// binding through it, so the glue stays on the binding alone. A binding
/// bound to another is glued twice, and both come off.
///
/// # Cost
///
/// Constant for any value but a binding. For a binding, one [`local_value`]
/// and one [`apply_spine`] of its spine.
///
/// # Called by
///
/// [`apply_at`], [`project_at`], [`match_value`], `crate::quote::quote_in`.
pub fn see_through_local<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    let mut current = value;
    let mut step = depth;
    while let Value::Unfold(UnfoldHead::Local(level), spine, work) = current {
        if step >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        step = step.saturating_add(1);
        let found = local_value(cx, level, &work, step)?;
        current = apply_spine(cx, found, spine, step)?;
    }
    Ok(current)
}

/// The same, saying whether glued calls may be unfolded.
///
/// # Cost
///
/// One [`force_loop`] with the unfolding asked: as [`force_at`], but with
/// [`Unfolding::No`] it does not run any glued call, so it stops at the first
/// one and costs only the steps that see through metas, variables and
/// builtin rules.
pub fn force_at_with<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    depth: u32,
    unfolding: Unfolding,
) -> Result<Value<'r>, CoreError> {
    force_loop(cx, value, depth, unfolding, true)
}

/// The value in weak head normal form, as [`force_at`], where a list given
/// for an array stays the form with the proof of its length: what quoting a
/// normal form keeps, since a type names the proof (`lang.md` 2.10).
///
/// # Cost
///
/// One [`force_loop`], as [`force_at`].
///
/// # Called by
///
/// `crate::quote::quote_in`.
pub fn force_keeping_lengths<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    force_loop(cx, value, depth, Unfolding::Yes, false)
}

/// [`force_keeping_lengths`], unfolding glued calls as `unfolding` says.
///
/// # Cost
///
/// One [`force_loop`], as [`force_at_with`].
pub fn force_keeping_lengths_with<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    depth: u32,
    unfolding: Unfolding,
) -> Result<Value<'r>, CoreError> {
    force_loop(cx, value, depth, unfolding, false)
}

/// True for a glued call that reading a head keeps as it is written
/// (`Unfolding::Yes`): a call of `to_bytes` (`lang.md` 3.5), and a call of
/// `bitwise` at a closed width with an operand that is no closed number.
/// `bitwise` is never computed where its arguments are not all closed
/// numbers (`lang.md` 3.1), and unfolding it at a closed width only builds
/// one level of bits for each unit of the width over operands that stay
/// unknown. Conversion still unfolds both where it compares one with a term
/// of another head (`Unfolding::All`).
///
/// # Cost
///
/// Constant but for `bitwise`: one [`number_of`] of each of its three
/// numbers.
fn read_as_written<'r>(
    cx: &Cx<'r>,
    head: &UnfoldHead<'r>,
    spine: &Spine<'r>,
    unfolding: Unfolding,
    depth: u32,
) -> Result<bool, CoreError> {
    if unfolding != Unfolding::Yes {
        return Ok(false);
    }
    let UnfoldHead::Global(id, ..) = head else {
        return Ok(false);
    };
    let builtins = cx.signature().builtins();
    if builtins.global(Known::BytesToBytes) == Some(*id) {
        return Ok(true);
    }
    if builtins.global(Known::PreludeBitwise) != Some(*id) {
        return Ok(false);
    }
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(false);
    };
    let [_, width, a, b] = &args[..] else {
        return Ok(false);
    };
    if number_of(cx, *width, depth)?.is_none() {
        return Ok(false);
    }
    Ok(number_of(cx, *a, depth)?.is_none() || number_of(cx, *b, depth)?.is_none())
}

/// [`force_loop`] on a borrowed value: the value itself when forcing would
/// give it back as it is, which is most of the time, and the forced copy
/// otherwise. What is read to tell is what the first turn of the loop
/// reads.
///
/// # Cost
///
/// Constant when the value needs no forcing, which is most of the time: one
/// look at the head, and the value is returned borrowed, with no clone. When
/// it does, one [`force_loop`] on a clone, as [`force_at_with`] says.
///
/// # Called by
///
/// `crate::conv::Conversion::values`.
pub fn force_borrowed<'a, 'r>(
    cx: &Cx<'r>,
    value: &'a Value<'r>,
    depth: u32,
    unfolding: Unfolding,
    through_lengths: bool,
) -> Result<std::borrow::Cow<'a, Value<'r>>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let forced = match value {
        Value::Unfold(UnfoldHead::Local(_), _, _) => false,
        Value::Unfold(head, spine, _) => {
            let waiting = match head {
                UnfoldHead::Fix(id, _) => fix_is_waiting(cx, *id, spine),
                UnfoldHead::Global(..) | UnfoldHead::Local(_) => false,
            };
            let written = read_as_written(cx, head, spine, unfolding, depth)?;
            waiting || written || unfolding == Unfolding::No
        }
        // A meta of a definition left behind finds no value but is solved.
        Value::Flex(meta, _) => cx.metas.lookup(*meta).is_none() && !cx.metas.has_solution(*meta),
        Value::Rigid(Head::Var(level), _) => cx.def_or_name(*level).is_none(),
        Value::Rigid(Head::Global(id, ..), spine) => {
            cx.rule_of(*id).is_none() || !matches!(spine.first(), Some(Elim::App(_)))
        }
        Value::Rigid(Head::Form(form), _) => {
            !(through_lengths && matches!(&**form, FormValue::Sized(..) | FormValue::At(..)))
        }
        _ => true,
    };
    if forced {
        return Ok(std::borrow::Cow::Borrowed(value));
    }
    let forced = force_loop(cx, *value, depth, unfolding, through_lengths)?;
    Ok(std::borrow::Cow::Owned(forced))
}

fn force_loop<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    depth: u32,
    unfolding: Unfolding,
    through_lengths: bool,
) -> Result<Value<'r>, CoreError> {
    let mut current = value;
    let mut step = depth;
    loop {
        if step >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        step = step.saturating_add(1);
        match current {
            // A binding is read through whatever the unfolding: what is
            // written is its name, and it stands for its value or for what a
            // branch made of it.
            Value::Unfold(UnfoldHead::Local(level), spine, work) => {
                let found = local_value(cx, level, &work, step)?;
                current = apply_spine(cx, found, spine, step)?;
            }
            Value::Unfold(head, spine, work) => {
                // A local function that has no arguments yet is a value: there
                // is nothing to compute until it is called.
                let waiting = match &head {
                    UnfoldHead::Fix(id, _) => fix_is_waiting(cx, *id, &spine),
                    UnfoldHead::Global(..) | UnfoldHead::Local(_) => false,
                };
                let written = read_as_written(cx, &head, &spine, unfolding, step)?;
                if waiting || written || unfolding == Unfolding::No {
                    return Ok(Value::Unfold(head, spine, work));
                }
                // A value that was unfolded once keeps its answer, so only the
                // first time is work and only that is counted. The cell is
                // read once: a second look would copy the answer only to drop
                // it.
                current = match work.peek(cx) {
                    Some(value) => value,
                    None => {
                        cx.count_force();
                        work.get(cx, step)?
                    }
                };
            }
            Value::Flex(meta, spine) => match solved(cx, meta, &spine, step)? {
                Some(value) => current = value,
                None => return Ok(Value::Flex(meta, spine)),
            },
            Value::Rigid(Head::Var(level), spine) => match cx.def_or_name(level).cloned() {
                Some(value) => current = apply_spine(cx, value, spine, step)?,
                None => return Ok(Value::Rigid(Head::Var(level), spine)),
            },
            // A rule of `lang.md` 2.11 fires on closed numbers, and an argument
            // that was an unknown when the call was made is a number once the
            // unknown is solved: `natural(?count)` is stuck, and `natural(1)` is `1`.
            // So the rule is tried again here, where a solved meta is seen
            // through. The globals it is about have no body, so this is no
            // unfolding and `Unfolding::No` does it too. The rest of the spine
            // waited on the call and runs on what the rule gives, as it does
            // for a variable with a definition right above.
            Value::Rigid(Head::Global(id, levels), spine) => {
                match numbers_now(cx, id, &spine, step)? {
                    Some((value, rest)) => current = apply_spine(cx, value, rest, step)?,
                    None => return Ok(Value::Rigid(Head::Global(id, levels), spine)),
                }
            }
            // A list with the proof of its length is the list (`lang.md`
            // 2.10): the proof is carried for the types that name it.
            // An address at the full type is the address: the values are
            // carried for the types that name them.
            Value::Rigid(Head::Form(form), spine)
                if through_lengths && matches!(*form, FormValue::Sized(..) | FormValue::At(..)) =>
            {
                let (FormValue::Sized(inner, _) | FormValue::At(inner, _)) = *form else {
                    return Err(CoreError::Malformed);
                };
                current = apply_spine(cx, inner, spine, step)?;
            }
            other => return Ok(other),
        }
    }
}

/// A meta where `env` stands: the meta alone where `env` gives its scope
/// the values it had where it was made, and otherwise the meta with the
/// values `env` gives the levels a solution may name (`lang.md` 2.3).
///
/// # Cost
///
/// Logarithmic in the depth of the scope where `env` is known to be a scope
/// the meta's scope is part of ([`MetaStore::reads_own_scope`]). Otherwise
/// one [`MetaStore::kept`] and one look in `env` for each level a solution
/// may name: linear in the scope of the meta.
///
/// # Called by
///
/// [`eval_at`].
fn meta_value<'r>(cx: &Cx<'r>, env: &Env<'r>, meta: MetaId) -> Result<Value<'r>, CoreError> {
    // A meta the store does not hold has no scope to read: it is itself.
    let Some(scope) = cx.metas.scope(meta) else {
        return Ok(Value::Flex(meta, Spine::new()));
    };
    if cx.metas.reads_own_scope(meta, env) {
        return Ok(Value::Flex(meta, Spine::new()));
    }
    let kept = cx.metas.kept(meta);
    let made_in = &scope.env;
    let mut values = Vec::with_capacity(kept.len());
    let mut same = true;
    for level in kept.iter() {
        let value = env.at_level(*level).ok_or(CoreError::BadId)?;
        // A level stands for itself where `env` gives it what the scope
        // gave it: the variable, or the very value of a name.
        same &= match (value, made_in.at_level(*level)) {
            (Value::Rigid(Head::Var(at), spine), _) if spine.is_empty() => {
                at == level
                    && matches!(made_in.at_level(*level),
                        Some(Value::Rigid(Head::Var(was), rest)) if was == level && rest.is_empty())
            }
            (value, Some(given)) => {
                value.identity().is_some() && value.identity() == given.identity()
            }
            _ => false,
        };
        values.push(*value);
    }
    // Each level a solution may name stands for itself, so the meta reads
    // its scope as it was; but for one whose solution names a binding,
    // whose value here is the variable and not what the scope gave it.
    if same && !cx.metas.names_definitions(meta) {
        return Ok(Value::Flex(meta, Spine::new()));
    }
    Ok(Value::Flex(
        meta,
        Spine::one(Elim::Scope(cx.region().run(values))),
    ))
}

/// What a meta and the eliminations that wait on it stand for, once the
/// meta is solved; `None` while it is not. A meta that reads another scope
/// than its own ([`Elim::Scope`]) is its solution with each variable it may
/// name given the value of the scope.
///
/// # Cost
///
/// One look at the solution and one [`apply_spine`]. A meta that reads
/// another scope evaluates the term of its solution once, under an
/// environment of the depth of its scope: linear in that depth and in the
/// solution.
///
/// # Called by
///
/// [`force_loop`], `crate::quote::quote_in`, [`crate::zonk::zonk_at`],
/// `crate::strict::Run::whnf`, `lus_elab::unify::rename::rename`.
pub fn solved<'r>(
    cx: &Cx<'r>,
    meta: MetaId,
    spine: &Spine<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let solution = match cx.metas.lookup(meta) {
        Some(solution) => *solution,
        // A meta of a definition left behind kept its solution as a term
        // only: it is read at the depth of its scope, each level its own
        // variable, which is what the value was written over.
        None if cx.metas.has_solution(meta) => {
            let term = cx.metas.solution_term(meta).ok_or(CoreError::BadId)?;
            let env = cx.metas.fresh_env(cx.region, cx.metas.depth(meta));
            eval_at(cx, &env, term, depth)?
        }
        None => return Ok(None),
    };
    let (value, rest) = match spine.as_slice() {
        [Elim::Scope(args), rest @ ..] => (substitute(cx, meta, args, depth)?, rest),
        all => (solution, all),
    };
    if rest.is_empty() {
        return Ok(Some(value));
    }
    Ok(Some(apply_spine(
        cx,
        value,
        Spine::of(cx.region, rest),
        depth,
    )?))
}

/// The solution of a meta with each level it may name given the value in
/// `arguments`, in the order of [`MetaStore::kept`]. Every other level of its
/// scope keeps the value it had where the meta was made: a solution never
/// names it.
///
/// # Cost
///
/// One environment of the depth of the scope, built from the one the meta
/// was made in, and one [`eval_at`] of the term of the solution under it.
fn substitute<'r>(
    cx: &Cx<'r>,
    meta: MetaId,
    args: &Args<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    let term = cx.metas.solution_term(meta).ok_or(CoreError::BadId)?;
    let scope = cx.metas.scope(meta).ok_or(CoreError::BadId)?;
    let kept = cx.metas.kept(meta);
    if kept.len() != args.len() {
        return Err(CoreError::Malformed);
    }
    let mut given = kept.iter().zip(args.iter()).peekable();
    let mut values = Vec::with_capacity(scope.depth.0 as usize);
    for level in 0..scope.depth.0 {
        let value = match given.peek() {
            Some((at, value)) if at.0 == level => {
                let value = *(*value);
                given.next();
                value
            }
            _ => scope
                .env
                .at_level(Lvl(level))
                .cloned()
                .ok_or(CoreError::BadId)?,
        };
        values.push(value);
    }
    eval_at(cx, &Env::empty().extend(cx.region(), values), term, depth)
}

/// One binder of a telescope, opened: its type is a value, under the values
/// the binders before it were given.
///
/// # Invariants
///
/// `ty` and `default` are evaluated under the environment of the closure and
/// the values of the binders before this one, so the values the telescope was
/// opened with decide them.
#[derive(Clone, Debug)]
pub struct OpenBinder<'r> {
    /// How many times the name may be used at runtime, read off `written`
    /// as `Binder::mark_shim` does.
    pub mark: Mark,
    /// The name, for printing only.
    pub name: Name,
    /// The mark written at the head of the type, when one was.
    pub written: Written,
    /// How a call gives its argument; [`Role::Implicit`] when a caller
    /// leaves it out.
    pub role: Role,
    /// True for a `constant` binder.
    pub key: bool,
    /// What its declaration writes for an argument left out, under the
    /// values before it (`lang.md` 2.3).
    pub default: lus_term::term::Default<Value<'r>>,
    /// Where it is declared in the source.
    pub declared: lus_term::ids::Origin,
    /// Its type, under the values before it.
    pub ty: Value<'r>,
}

impl OpenBinder<'_> {
    /// Whether a caller leaves the argument out and the checker infers it
    /// (`lang.md` 2.3).
    pub fn is_implicit(&self) -> bool {
        self.role == Role::Implicit
    }
}

/// Every binder of a closure's telescope, with its type evaluated under the
/// closure's environment extended by the values before it. Conversion and the
/// elaborator walk a `Pi` or a `TupleTy` with this and never build an
/// environment by hand. The values are what the binders stand for: fresh
/// variables when two types are compared, real arguments in a call.
///
/// # Cost
///
/// One [`eval_at`] of the type and one of the default of each binder, under
/// the environment extended by the values before it: linear in the binders
/// and in the size of their types. It pushes one value per binder, one node
/// each.
///
/// # Called by
///
/// [`crate::walk::Walk::parameters`],
/// [`crate::check::typing::callee_binders_at`],
/// `crate::check::closed::Walk::visit`.
pub fn open_telescope<'r>(
    cx: &Cx<'r>,
    closure: &Closure<'r>,
    values: &[Value<'r>],
    depth: u32,
) -> Result<Vec<OpenBinder<'r>>, CoreError> {
    let binders = cx
        .store
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?;
    if binders.len() != values.len() {
        return Err(CoreError::Arity);
    }
    let mut env = closure.env;
    let mut open = Vec::with_capacity(binders.len());
    for (at, (binder, value)) in binders.iter().zip(values.iter()).enumerate() {
        let ty = eval_at(cx, &env, binder.ty, depth)?;
        let default = binder
            .default
            .map(|default| eval_at(cx, &env, default, depth))?;
        open.push(OpenBinder {
            mark: binder.mark_shim(),
            name: binder.name,
            written: binder.written,
            role: binder.role,
            key: binder.key,
            default,
            declared: binder.declared,
            ty,
        });
        // No binder stands under the last value.
        if at.saturating_add(1) < binders.len() {
            env = env.push(cx.region(), *value);
        }
    }
    Ok(open)
}

/// The body of a closure under the values its binders stand for: the result of
/// a `Pi`, the body of a `Lam`. It extends the environment with the values it
/// is given, in order, and counts them itself: a local function is opened with
/// one value more, because its body stands under the function too.
///
/// The closure of a `TupleTy` has no body of its own: its `body` is the tuple
/// type it came from, so this gives that type again. A caller that walks a
/// tuple type wants `open_telescope` alone.
///
/// # Cost
///
/// One extension of the closure's environment with `values` (one node) and
/// one [`eval_at`] of the body: the cost of that evaluation.
///
/// # Called by
///
/// [`crate::walk::Walk::parameters`], [`crate::conv::decided_goal`],
/// [`crate::check::typing::type_of_at`].
pub fn close_body<'r>(
    cx: &Cx<'r>,
    closure: &Closure<'r>,
    values: &[Value<'r>],
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    let env = closure.env.extend(cx.region(), values.iter().cloned());
    eval_at(cx, &env, closure.body, depth)
}

/// Runs every elimination of a spine on a value, the first one first.
///
/// # Cost
///
/// One [`apply_at`], [`project_at`] or [`match_value`] per elimination of the
/// spine, first to last: linear in the length of the spine, each step as that
/// routine says.
///
/// # Called by
///
/// [`force_loop`], [`see_through_local`], [`waiting_rule_value`],
/// `crate::quote::quote_in`.
pub fn apply_spine<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    spine: Spine<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    let mut current = value;
    for elim in spine.iter().copied() {
        current = match elim {
            Elim::App(args) => apply_at(cx, current, args, depth)?,
            Elim::Proj(field, name) => project_at(cx, current, field, name, depth)?,
            Elim::Match(id, env) => match_value(cx, current, id, env, depth)?,
            // The values of a scope only follow a meta, which `solved`
            // reads before the rest.
            Elim::Scope(_) => return Err(CoreError::Malformed),
        };
    }
    Ok(current)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_term::ids::Ix;

    #[test]
    fn a_stamp_and_its_option_are_twelve_bytes_and_keep_their_parts() {
        assert_eq!(size_of::<Option<DefStamp>>(), 12);
        let stamp = DefStamp::new(3, (7 << 32) | 9);
        assert_eq!((stamp.position(), stamp.number()), (3, (7 << 32) | 9));
        assert_ne!(stamp, DefStamp::new(3, 7 << 32));
        assert_ne!(stamp, DefStamp::new(4, (7 << 32) | 9));
    }

    #[test]
    fn a_context_hands_its_parts_back() {
        let region = crate::region::Region::new();
        let cx = Cx::empty(&region);
        assert_eq!(cx.store().term_count(), 0);
        assert_eq!(cx.signature().global_count(), 0);
        assert_eq!(cx.metas().count(), 0);
        let (store, signature, metas) = cx.into_parts();
        assert_eq!(store.term_count(), 0);
        assert_eq!(signature.global_count(), 0);
        assert_eq!(metas.count(), 0);
    }

    #[test]
    fn a_variable_is_in_the_program_until_its_scope_ends() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        assert!(!cx.in_program(Lvl(0)));
        cx.hold_in_program(Lvl(0));
        cx.hold_in_program(Lvl(2));
        assert!(cx.in_program(Lvl(0)));
        assert!(!cx.in_program(Lvl(1)));
        assert!(cx.in_program(Lvl(2)));
        // A binder that takes the level of one that went out of scope is
        // the only one there, and the ones above it are gone.
        cx.hold_in_program(Lvl(1));
        assert!(cx.in_program(Lvl(1)));
        assert!(!cx.in_program(Lvl(2)));
        cx.leave_program(Lvl(1));
        assert!(cx.in_program(Lvl(0)));
        assert!(!cx.in_program(Lvl(1)));
        cx.leave_program(Lvl(0));
        assert!(!cx.in_program(Lvl(0)));
    }

    #[test]
    fn a_local_definition_lasts_until_it_is_popped() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        assert!(cx.def(Lvl(0)).is_none());
        cx.push_def(Lvl(0), Value::integer(IntegerType::U64, 1));
        assert_eq!(cx.def_count(), 1);
        assert!(matches!(
            cx.def(Lvl(0)).and_then(Value::as_integer),
            Some((IntegerType::U64, 1))
        ));
        assert!(cx.pop_def());
        assert!(cx.def(Lvl(0)).is_none());
        assert!(!cx.pop_def());
    }

    #[test]
    fn the_innermost_definition_of_a_variable_wins() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        cx.push_def(Lvl(2), Value::integer(IntegerType::U64, 1));
        cx.push_def(Lvl(2), Value::integer(IntegerType::U64, 2));
        assert!(matches!(
            cx.def(Lvl(2)).and_then(Value::as_integer),
            Some((IntegerType::U64, 2))
        ));
        cx.truncate_defs(1);
        assert!(matches!(
            cx.def(Lvl(2)).and_then(Value::as_integer),
            Some((IntegerType::U64, 1))
        ));
        cx.truncate_defs(0);
        assert!(cx.def(Lvl(2)).is_none());
    }

    #[test]
    fn a_term_that_is_not_in_the_store_is_an_error_and_not_a_panic() {
        let region = crate::region::Region::new();
        let cx = Cx::empty(&region);
        assert_eq!(
            eval(&cx, &Env::empty(), TermId::new(0)).err(),
            Some(CoreError::BadId)
        );
    }

    #[test]
    fn a_variable_that_the_environment_does_not_hold_is_an_error() {
        let mut store = TermStore::new();
        let term = store.add(Term::Var(Ix(0)), lus_term::ids::Origin::CHECKER);
        let region = crate::region::Region::new();
        let cx = Cx::new(&region, store, Signature::new(), MetaStore::new());
        assert_eq!(eval(&cx, &Env::empty(), term).err(), Some(CoreError::BadId));
    }

    #[test]
    fn nothing_runs_past_the_depth_limit() {
        let region = crate::region::Region::new();
        let cx = Cx::empty(&region);
        let env = Env::empty();
        assert_eq!(
            eval_at(&cx, &env, TermId::new(0), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
        assert_eq!(
            apply_at(
                &cx,
                Value::integer(IntegerType::U64, 1),
                no_values(),
                MAX_DEPTH
            )
            .err(),
            Some(CoreError::TooDeep)
        );
        assert_eq!(
            project_at(
                &cx,
                Value::integer(IntegerType::U64, 1),
                0,
                Name(0),
                MAX_DEPTH
            )
            .err(),
            Some(CoreError::TooDeep)
        );
        assert_eq!(
            force_at(&cx, Value::integer(IntegerType::U64, 1), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
    }

    #[test]
    fn a_glued_value_read_in_another_run_notes_what_its_work_read() {
        use lus_term::read_set::{self, Read};
        use lus_term::signature::{GlobalDecl, GlobalKind};

        let mut store = TermStore::new();
        let seven = store.add(
            Term::Integer(IntegerType::U64, 7),
            lus_term::ids::Origin::CHECKER,
        );
        let mut signature = Signature::new();
        let decl =
            |body| GlobalDecl::new(Name(0), seven, body, Unfold::Transparent, GlobalKind::Def);
        let inner = signature.add_global(decl(Some(seven)));
        let named = store.add(Term::own_global(inner), lus_term::ids::Origin::CHECKER);
        let outer = signature.add_global(decl(Some(named)));
        let term = store.add(Term::own_global(outer), lus_term::ids::Origin::CHECKER);
        let region = crate::region::Region::new();
        let cx = Cx::new(&region, store, signature, MetaStore::new());
        let value = eval(&cx, &Env::empty(), term).unwrap_or(Value::integer(IntegerType::U64, 0));
        read_set::start();
        assert!(force(&cx, value).is_ok());
        let first = read_set::finish();
        assert!(first.contains(&Read::Decl(inner)), "{first:?}");
        // The cells keep their values: a later run reads what filling them
        // read, the declaration of the global the outer body names.
        read_set::start();
        assert!(force(&cx, value).is_ok());
        let again = read_set::finish();
        assert_eq!(again, first);
    }

    #[test]
    fn the_force_counter_counts_each_glued_value_once() {
        use lus_term::signature::{GlobalDecl, GlobalKind};

        let mut store = TermStore::new();
        let body = store.add(
            Term::Integer(IntegerType::U64, 7),
            lus_term::ids::Origin::CHECKER,
        );
        let mut signature = Signature::new();
        let id = signature.add_global(GlobalDecl::new(
            Name(0),
            body,
            Some(body),
            Unfold::Transparent,
            GlobalKind::Def,
        ));
        let term = store.add(Term::own_global(id), lus_term::ids::Origin::CHECKER);
        let region = crate::region::Region::new();
        let cx = Cx::new(&region, store, signature, MetaStore::new());

        assert_eq!(cx.forces(), 0);
        let value = eval(&cx, &Env::empty(), term).unwrap_or(Value::integer(IntegerType::U64, 0));
        // Evaluating a global glues it; nothing is unfolded yet.
        assert_eq!(cx.forces(), 0);
        assert!(matches!(
            force(&cx, value).as_ref().map(Value::as_integer),
            Ok(Some((IntegerType::U64, 7)))
        ));
        assert_eq!(cx.forces(), 1);
        // The same value keeps its answer, so forcing it again is no work.
        assert!(matches!(
            force(&cx, value).as_ref().map(Value::as_integer),
            Ok(Some((IntegerType::U64, 7)))
        ));
        assert_eq!(cx.forces(), 1);
    }

    /// The value of a transparent global is computed once for every
    /// mention, and again once the signature changes.
    #[test]
    fn every_mention_of_a_global_shares_its_value() {
        use lus_term::signature::{GlobalDecl, GlobalKind};

        let mut store = TermStore::new();
        let seven = store.add(
            Term::Integer(IntegerType::U64, 7),
            lus_term::ids::Origin::CHECKER,
        );
        let mut signature = Signature::new();
        let decl =
            |body| GlobalDecl::new(Name(0), seven, body, Unfold::Transparent, GlobalKind::Def);
        let id = signature.add_global(decl(Some(seven)));
        let later = signature.add_global(decl(None));
        let term = store.add(Term::own_global(id), lus_term::ids::Origin::CHECKER);
        let forward = store.add(Term::own_global(later), lus_term::ids::Origin::CHECKER);
        let region = crate::region::Region::new();
        let mut cx = Cx::new(&region, store, signature, MetaStore::new());
        fn seven_of<'r>(cx: &Cx<'r>, term: TermId) -> Result<Value<'r>, CoreError> {
            let value = eval(cx, &Env::empty(), term)?;
            force(cx, value)
        }

        for _ in 0..3 {
            assert!(matches!(
                seven_of(&cx, term).as_ref().map(Value::as_integer),
                Ok(Some((IntegerType::U64, 7)))
            ));
        }
        assert_eq!(cx.forces(), 1);

        // A forward declaration is stuck until it is given its body, and the
        // body is read from then on.
        assert!(matches!(
            seven_of(&cx, forward),
            Ok(Value::Rigid(Head::Global(..), _))
        ));
        assert_eq!(cx.signature_mut().set_global_body(later, seven), Ok(()));
        assert!(matches!(
            seven_of(&cx, forward).as_ref().map(Value::as_integer),
            Ok(Some((IntegerType::U64, 7)))
        ));
        assert!(matches!(
            seven_of(&cx, term).as_ref().map(Value::as_integer),
            Ok(Some((IntegerType::U64, 7)))
        ));
        assert_eq!(cx.forces(), 3);
    }

    #[test]
    fn a_value_that_is_not_a_function_takes_no_argument() {
        let region = crate::region::Region::new();
        let cx = Cx::empty(&region);
        assert_eq!(
            apply(
                &cx,
                Value::integer(IntegerType::U64, 1),
                region.run([Value::integer(IntegerType::U64, 2)])
            )
            .err(),
            Some(CoreError::Arity)
        );
        // With no argument it stays what it was.
        assert!(matches!(
            apply(&cx, Value::integer(IntegerType::U64, 1), no_values())
                .as_ref()
                .map(Value::as_integer),
            Ok(Some((IntegerType::U64, 1)))
        ));
    }

    #[test]
    fn a_call_with_no_argument_runs_the_body() {
        use crate::testing::Builder;
        let mut b = Builder::new();
        let u64_ty = b.sort();
        let seven = b.u64_lit(7);
        let fun_ty = b.pi(&[], u64_ty);
        let fun = b.lam(&[], seven);
        let answer = b.define("answer", fun_ty, fun);
        let head = b.global(answer);
        let call = b.app(head, &[]);
        let loose = b.declare("loose", fun_ty);
        let loose_head = b.global(loose);
        let loose_call = b.app(loose_head, &[]);
        let region = crate::region::Region::new();
        let cx = b.take_cx(&region);
        let env = Env::empty();

        // `answer()` is 7, and `answer` alone is the function.
        let called = eval(&cx, &env, call).and_then(|value| force(&cx, value));
        assert!(matches!(
            called.as_ref().map(Value::as_integer),
            Ok(Some((IntegerType::U64, 7)))
        ));
        let alone = eval(&cx, &env, head).and_then(|value| force(&cx, value));
        assert!(matches!(alone, Ok(Value::Lam(_))));
        // A call of a function with no body is stuck with its `()` kept, so
        // it is never the same value as the function.
        let stuck = eval(&cx, &env, loose_call).and_then(|value| force(&cx, value));
        let Ok(Value::Rigid(Head::Global(id, ..), spine)) = stuck else {
            panic!("a call of an axiom is stuck");
        };
        assert_eq!(id, loose);
        assert!(matches!(spine.as_slice(), [Elim::App(args)] if args.is_empty()));
    }
}
