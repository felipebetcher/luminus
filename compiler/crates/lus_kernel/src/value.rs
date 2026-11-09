//! The kernel's values: what a term evaluates to, with de Bruijn levels and
//! closures. They are simpler than the checker's: no glued forms, no
//! metavariables, and a stuck `match` is an elimination waiting in a spine.

use std::cell::{Cell, OnceCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use lus_term::ids::{Class, CtorId, DecidedId, FixId, GlobalId, Ix, LevelId, Lvl, MatchId, StrId};
use lus_term::ids::{TelescopeId, TermId, TypeConId};
use lus_term::integer::IntegerType;
use lus_term::term::{Binder, PiClass, SortClass};
use num_bigint::BigUint;

use crate::level::Level;

/// A value, shared. Cloning one copies a pointer.
///
/// # Invariants
///
/// A node never changes after it is made, but for two answers kept in it once:
/// which variables it may mention ([`Value::reach`]) and its weak head normal
/// form ([`Value::known_normal`]). Both are found at most once and die with the
/// node. Identity is the pointer: [`Value::same`] and [`Value::address`] say
/// whether two values are one node, never whether they are equal.
#[derive(Clone, Debug)]
pub struct Value(Rc<Node>);

/// The shape of a value, which variables it mentions once that was asked,
/// what one step of computation at its head gives once a step was taken,
/// and its weak head normal form once `whnf` found it. A value never
/// changes, and neither do the signature and the tables `whnf` reads, so
/// these answers are kept with it and die with it.
#[derive(Debug)]
struct Node {
    kind: ValueKind,
    reach: ReachCell,
    /// The head was found to take no step, and `step` stays empty. An
    /// answer found is set once and never changes.
    no_step: Cell<bool>,
    /// The value was found to be its own weak head normal form, and
    /// `normal` stays empty, so a node never holds itself.
    own_normal: Cell<bool>,
    /// What one step at the head gives, when it gives a value.
    step: OnceCell<Value>,
    /// The weak head normal form, when it is another value.
    normal: OnceCell<Value>,
    /// What finding the step and the normal form read, when reads were
    /// noted then: a read of either notes them again.
    reads: OnceCell<Box<NodeReads>>,
}

/// What the answers kept in a node read to be found.
#[derive(Debug, Default)]
struct NodeReads {
    step: OnceCell<lus_term::read_set::Deps>,
    normal: OnceCell<lus_term::read_set::Deps>,
}

/// A [`Reach`] that may not be known yet, in twelve bytes where an
/// `Option<Reach>` takes sixteen: in place of the tags of the two `Option`s,
/// values no reach takes stand for a reach not known yet,
/// [`ReachCell::UNKNOWN`], and for no variable of a closure,
/// [`ReachCell::NO_CLOSURES`].
#[derive(Debug)]
struct ReachCell {
    context: Cell<u32>,
    low: Cell<u32>,
    high: Cell<u32>,
}

impl ReachCell {
    /// The `context` of a cell whose reach is not known yet. No reach has
    /// it, since a variable of a context is below [`FIRST_PLACEHOLDER`].
    const UNKNOWN: u32 = u32::MAX;

    /// The `low` and `high` of a reach that mentions no variable of a
    /// closure. A range whose low end is above its high end holds no
    /// variable, and [`ReachCell::get`] reads any such range as none.
    const NO_CLOSURES: (u32, u32) = (1, 0);

    /// A cell whose reach is not known yet.
    fn new() -> Self {
        let (low, high) = Self::NO_CLOSURES;
        ReachCell {
            context: Cell::new(Self::UNKNOWN),
            low: Cell::new(low),
            high: Cell::new(high),
        }
    }

    /// The reach, once it is known.
    fn get(&self) -> Option<Reach> {
        let context = self.context.get();
        if context == Self::UNKNOWN {
            return None;
        }
        let (low, high) = (self.low.get(), self.high.get());
        Some(Reach {
            context,
            closures: (low <= high).then_some((low, high)),
        })
    }

    /// Keeps the reach, or forgets it on `None`.
    fn set(&self, reach: Option<Reach>) {
        let Some(reach) = reach else {
            self.context.set(Self::UNKNOWN);
            return;
        };
        debug_assert!(reach.context < Self::UNKNOWN, "a reach past every variable");
        let (low, high) = reach.closures.unwrap_or(Self::NO_CLOSURES);
        debug_assert!(low <= high || reach.closures.is_none(), "an empty range");
        self.low.set(low);
        self.high.set(high);
        self.context.set(reach.context);
    }
}

/// Which variables a value or an environment may mention, as two bounds: a
/// variable outside them is not mentioned, and one inside them may be.
///
/// # Invariants
///
/// `context` bounds the variables of a context, below [`FIRST_PLACEHOLDER`], and
/// `closures` the variables of closures, from it on. Joining two reaches only
/// widens the bounds, so an answer of "may" is never wrong and an answer of "not"
/// is always right.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Reach {
    /// One past the highest variable of a context mentioned, a level below
    /// [`FIRST_PLACEHOLDER`]; zero when none is.
    context: u32,
    /// The lowest and the highest variable of a closure mentioned, levels
    /// from [`FIRST_PLACEHOLDER`] on; `None` when none is.
    closures: Option<(u32, u32)>,
}

impl Reach {
    /// What mentions the variable `lvl` alone.
    fn of(lvl: Lvl) -> Self {
        if lvl.0 < FIRST_PLACEHOLDER {
            Reach {
                context: lvl.0.saturating_add(1),
                closures: None,
            }
        } else {
            Reach {
                context: 0,
                closures: Some((lvl.0, lvl.0)),
            }
        }
    }

    /// What mentions the variables of both.
    fn join(self, other: Reach) -> Self {
        let closures = match (self.closures, other.closures) {
            (Some((low, high)), Some((also_low, also_high))) => {
                Some((low.min(also_low), high.max(also_high)))
            }
            (one, other) => one.or(other),
        };
        Reach {
            context: self.context.max(other.context),
            closures,
        }
    }

    /// True when every variable mentioned is one of the first `depth`
    /// variables of a context, and no variable of a closure is.
    pub fn within(self, depth: Lvl) -> bool {
        self.context <= depth.0 && self.closures.is_none()
    }

    /// False when no variable that `map` binds is mentioned. True says
    /// nothing, as for one variable.
    ///
    /// # Cost
    ///
    /// Two range queries on `map`, so logarithmic in its size.
    ///
    /// # Called by
    ///
    /// [`crate::eval::substitute`].
    pub fn may_mention_any<T>(self, map: &BTreeMap<Lvl, T>) -> bool {
        let context = map.range(..Lvl(self.context)).next().is_some();
        let closures = self
            .closures
            .is_some_and(|(low, high)| map.range(Lvl(low)..=Lvl(high)).next().is_some());
        context || closures
    }

    /// One past the highest variable of a context that may be mentioned: a
    /// depth above every such variable.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Called by
    ///
    /// `crate::size::several`.
    pub fn context_end(self) -> Lvl {
        Lvl(self.context)
    }

    /// One past the highest variable of a context that either of two may
    /// mention: a depth above every such variable of both.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Called by
    ///
    /// `crate::eval::step_at_head`.
    pub fn join_end(self, other: Reach) -> Lvl {
        Lvl(self.context.max(other.context))
    }

    /// True when every variable mentioned is a variable of a closure from
    /// `first` to before `end`. False says nothing: the bounds may hold a
    /// variable that is not mentioned.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Called by
    ///
    /// `crate::size::names_only`.
    pub fn among(self, first: Lvl, end: Lvl) -> bool {
        self.context == 0
            && self
                .closures
                .is_none_or(|(low, high)| first.0 <= low && high < end.0)
    }

    /// False when the variable `lvl` is not mentioned. True says nothing:
    /// the variable is inside the bounds, and may be mentioned or not.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn may_mention(self, lvl: Lvl) -> bool {
        if lvl.0 < FIRST_PLACEHOLDER {
            lvl.0 < self.context
        } else {
            self.closures
                .is_some_and(|(low, high)| low <= lvl.0 && lvl.0 <= high)
        }
    }
}

/// A value or an environment whose reach is being found.
#[derive(Clone, Copy)]
enum Part<'v> {
    Value(&'v Value),
    Env(&'v Env),
}

impl Part<'_> {
    /// The reach of the part, when it is known already.
    fn known(&self) -> Option<Reach> {
        match self {
            Part::Value(value) => value.0.reach.get(),
            Part::Env(env) => match &env.0 {
                None => Some(Reach::default()),
                Some(cell) => cell.reach.get(),
            },
        }
    }
}

/// Gives `visit` each value and each environment that `spine` holds.
fn spine_parts<'v>(spine: &'v [Elim], visit: &mut dyn FnMut(Part<'v>)) {
    for elim in spine {
        match elim {
            Elim::App(args) => args.iter().for_each(|arg| visit(Part::Value(arg))),
            Elim::Proj(_) => {}
            Elim::Match(_, env) => visit(Part::Env(env)),
        }
    }
}

/// Gives `visit` each value and each environment that `telescope` holds.
fn telescope_parts<'v>(telescope: &'v Telescope, visit: &mut dyn FnMut(Part<'v>)) {
    visit(Part::Env(&telescope.env));
    if let Some(made) = &telescope.made {
        made.types.iter().for_each(|ty| visit(Part::Value(ty)));
    }
}

/// Gives `visit` the environment or the value that `closure` holds.
fn closure_parts<'v>(closure: &'v Closure, visit: &mut dyn FnMut(Part<'v>)) {
    match closure {
        Closure::Term { env, .. } => visit(Part::Env(env)),
        Closure::Value { value, .. } => visit(Part::Value(value)),
    }
}

/// Gives `visit` each value and each environment that a value of this
/// shape holds directly, and gives back the variable at its head, when it
/// has one.
fn kind_parts<'v>(kind: &'v ValueKind, visit: &mut dyn FnMut(Part<'v>)) -> Option<Lvl> {
    match kind {
        ValueKind::Var(lvl, spine) => {
            spine_parts(spine, visit);
            return Some(*lvl);
        }
        ValueKind::Global(_, spine, ..) | ValueKind::Decided(_, spine, _) => {
            spine_parts(spine, visit)
        }
        ValueKind::Sort(..)
        | ValueKind::Nat(_)
        | ValueKind::Integer(..)
        | ValueKind::Str(_)
        | ValueKind::Bytes(_)
        | ValueKind::FrozenStr(_)
        | ValueKind::ConstantAt(_)
        | ValueKind::FrozenConstant(_) => {}
        ValueKind::Pi(telescope, closure, _) | ValueKind::Lam(telescope, closure) => {
            telescope_parts(telescope, visit);
            closure_parts(closure, visit);
        }
        ValueKind::TupleTy(telescope, _) => telescope_parts(telescope, visit),
        ValueKind::Tuple(args) | ValueKind::TypeCon(_, args, ..) | ValueKind::Ctor(_, args, ..) => {
            args.iter().for_each(|arg| visit(Part::Value(arg)));
        }
        ValueKind::Fix(_, env, spine) => {
            visit(Part::Env(env));
            spine_parts(spine, visit);
        }
        ValueKind::Array(elem, len) => {
            visit(Part::Value(elem));
            visit(Part::Value(len));
        }
        ValueKind::Frame(at) | ValueKind::FieldAt(at, _) | ValueKind::ArmAt(at, ..) => {
            visit(Part::Value(at));
        }
        ValueKind::ValueAt(ty, at) | ValueKind::FrozenValue(ty, at) => {
            visit(Part::Value(ty));
            visit(Part::Value(at));
        }
        ValueKind::Cast(cast) => {
            visit(Part::Value(&cast.from));
            visit(Part::Value(&cast.to));
            visit(Part::Value(&cast.value));
            spine_parts(&cast.spine, visit);
        }
        ValueKind::Proof(proof) => {
            visit(Part::Env(&proof.env));
            spine_parts(&proof.spine, visit);
        }
    }
    None
}

impl Value {
    /// True when the value may name a variable of one of `levels`: a
    /// closure counts every value of its environment, and a value too large
    /// to walk counts as naming them.
    ///
    /// # Cost
    ///
    /// One walk of the value and the environments it holds, each node once
    /// per path, at most [`MOST_WALKED`] nodes.
    ///
    /// # Called by
    ///
    /// `crate::instances::check_instances`.
    pub(crate) fn names_any_of(&self, levels: &std::collections::BTreeSet<u32>) -> bool {
        if levels.is_empty() {
            return false;
        }
        let mut stack: Vec<Part<'_>> = vec![Part::Value(self)];
        let mut walked = 0usize;
        while let Some(part) = stack.pop() {
            walked = walked.saturating_add(1);
            if walked > MOST_WALKED {
                return true;
            }
            match part {
                Part::Value(value) => {
                    let head = kind_parts(&value.0.kind, &mut |inner| stack.push(inner));
                    if head.is_some_and(|lvl| levels.contains(&lvl.0)) {
                        return true;
                    }
                }
                Part::Env(env) => {
                    if let Some(cell) = &env.0 {
                        for value in cell.values.as_slice() {
                            stack.push(Part::Value(value));
                        }
                        stack.push(Part::Env(&cell.rest));
                    }
                }
            }
        }
        false
    }
}

/// How many nodes [`Value::names_any_of`] walks before it takes the value as
/// naming every level asked.
const MOST_WALKED: usize = 1 << 16;

/// Finds and keeps the reach of `part` and of everything it holds. It keeps
/// its own stack, so a deep value and a long environment cost none of the
/// program's.
fn find_reach<'v>(part: Part<'v>) -> Reach {
    let mut stack: Vec<Part<'v>> = vec![part];
    let mut last = Reach::default();
    while let Some(&top) = stack.last() {
        if let Some(known) = top.known() {
            last = known;
            stack.pop();
            continue;
        }
        // The parts whose reach is not known yet are found first. When
        // every one is known, the reach of this one is their join.
        let mut reach = Reach::default();
        let mut missing: Vec<Part<'v>> = Vec::new();
        let mut visit = |part: Part<'v>| match part.known() {
            Some(known) => reach = reach.join(known),
            None => missing.push(part),
        };
        match top {
            Part::Value(value) => {
                let head = kind_parts(&value.0.kind, &mut visit);
                if let Some(lvl) = head {
                    reach = reach.join(Reach::of(lvl));
                }
                if missing.is_empty() {
                    value.0.reach.set(Some(reach));
                }
            }
            Part::Env(env) => {
                if let Some(cell) = &env.0 {
                    for value in cell.values.as_slice() {
                        visit(Part::Value(value));
                    }
                    visit(Part::Env(&cell.rest));
                    if missing.is_empty() {
                        cell.reach.set(Some(reach));
                    }
                }
            }
        }
        stack.extend(missing);
    }
    last
}

impl Node {
    /// True when the weak head normal form was found.
    fn normal_known(&self) -> bool {
        self.normal.get().is_some() || self.own_normal.get()
    }

    /// Keeps that the value is its own weak head normal form, unless one was
    /// kept already.
    fn keep_own_normal(&self) {
        if !self.normal_known() {
            self.own_normal.set(true);
        }
    }
}

impl Value {
    /// A value of this shape.
    ///
    /// # Cost
    ///
    /// Constant time: one allocation.
    pub fn new(kind: ValueKind) -> Self {
        Value(Rc::new(Node {
            kind,
            reach: ReachCell::new(),
            no_step: Cell::new(false),
            own_normal: Cell::new(false),
            step: OnceCell::new(),
            normal: OnceCell::new(),
            reads: OnceCell::new(),
        }))
    }

    /// Keeps `reads` as what finding an answer of the node read.
    fn keep_reads(
        &self,
        reads: lus_term::read_set::Kept,
        which: fn(&NodeReads) -> &OnceCell<lus_term::read_set::Deps>,
    ) {
        if let Some(reads) = reads {
            let _ = which(self.0.reads.get_or_init(Box::default)).set(reads);
        }
    }

    /// Notes again what finding an answer of the node read: false when a
    /// run notes reads and the answer was found with none noted.
    fn replay(&self, which: fn(&NodeReads) -> &OnceCell<lus_term::read_set::Deps>) -> bool {
        if !lus_term::read_set::on() {
            return true;
        }
        match self.0.reads.get().and_then(|reads| which(reads).get()) {
            Some(reads) => lus_term::read_set::rest_on(reads),
            None => false,
        }
    }

    /// The weak head normal form of the value, when `whnf` found it.
    ///
    /// # Cost
    ///
    /// One read of the node and a clone of a pointer.
    ///
    /// # Called by
    ///
    /// [`crate::eval::whnf`].
    pub(crate) fn known_normal(&self) -> Option<Value> {
        let found = match self.0.normal.get() {
            Some(normal) => normal.clone(),
            None if self.0.own_normal.get() => self.clone(),
            None => return None,
        };
        self.replay(|reads| &reads.normal).then_some(found)
    }

    /// What one step at the head of the value gives, when a step was
    /// taken: `Some(None)` when the head takes none.
    ///
    /// # Cost
    ///
    /// One read of the node and a clone of a pointer.
    pub(crate) fn known_step(&self) -> Option<Option<Value>> {
        let found = match self.0.step.get() {
            Some(step) => Some(step.clone()),
            None if self.0.no_step.get() => None,
            None => return None,
        };
        self.replay(|reads| &reads.step).then_some(found)
    }

    /// Keeps what one step at the head of the value gives, and what taking
    /// it read.
    ///
    /// # Cost
    ///
    /// One read and one write of the node, and a clone of a pointer.
    pub(crate) fn keep_step(&self, step: Option<&Value>, reads: lus_term::read_set::Kept) {
        self.keep_reads(reads, |reads| &reads.step);
        if self.0.step.get().is_some() || self.0.no_step.get() {
            return;
        }
        match step {
            Some(step) => {
                let _ = self.0.step.set(step.clone());
            }
            None => self.0.no_step.set(true),
        }
    }

    /// Keeps `normal` as the weak head normal form of the value, and says
    /// that `normal` is one.
    ///
    /// # Cost
    ///
    /// Constant time: it sets two cells of the nodes, once each.
    ///
    /// # Invariants
    ///
    /// A node never holds itself: a value that is its own normal form keeps `None`,
    /// and `normal` keeps `None` as well, so the next `whnf` of either is a read.
    ///
    /// # Called by
    ///
    /// [`crate::eval::whnf`].
    pub(crate) fn keep_normal(&self, normal: &Value, reads: lus_term::read_set::Kept) {
        // That the form found takes no step was read in finding it.
        normal.keep_reads(reads, |reads| &reads.normal);
        if normal.same(self) {
            self.0.keep_own_normal();
        } else {
            self.keep_reads(reads, |reads| &reads.normal);
            normal.0.keep_own_normal();
            if !self.0.normal_known() {
                let _ = self.0.normal.set(normal.clone());
            }
        }
    }

    /// The shape of the value.
    pub fn kind(&self) -> &ValueKind {
        &self.0.kind
    }

    /// Which variables the value may mention: in its spines, its arguments,
    /// and the environments of its closures.
    ///
    /// # Cost
    ///
    /// A value asked before is one read. Otherwise it walks the parts that have no
    /// reach yet, with a stack of its own, and keeps the reach of each; so over the
    /// whole run every node is walked once, however many times it is asked, and a
    /// deep value or a long environment costs no stack of the program.
    ///
    /// # Called by
    ///
    /// [`crate::eval::substitute`], `crate::eval::subst_value`,
    /// `crate::matching::mentions`, `crate::size::several`,
    /// `crate::size::names_only`, `crate::arith::Translation::depth`.
    pub fn reach(&self) -> Reach {
        match self.0.reach.get() {
            Some(known) => known,
            None => find_reach(Part::Value(self)),
        }
    }

    /// Which variables the value may mention, when that was asked already;
    /// `None` when it was not, and then nothing is walked.
    ///
    /// # Cost
    ///
    /// One read of the node.
    ///
    /// # Called by
    ///
    /// [`crate::class::class_of`].
    pub fn known_reach(&self) -> Option<Reach> {
        self.0.reach.get()
    }

    /// The variable at level `lvl`, with nothing waiting on it. Such a value
    /// is its own weak head normal form and mentions itself alone, so below
    /// [`SHARED_VARS`] one value stands for every variable of its level: a
    /// walk makes one at each binder it goes under, and two of one level
    /// are then found the same without a comparison.
    ///
    /// # Cost
    ///
    /// Constant time once the table of shared variables reaches `lvl`; the first
    /// call at a level makes every variable below it, so linear in the level, once
    /// per thread. At [`SHARED_VARS`] and above it makes a node each time.
    ///
    /// # Called by
    ///
    /// `crate::forms::record_of`, `crate::class::Walk::formula_of_type`,
    /// `crate::typing::path_type`.
    pub fn var(lvl: Lvl) -> Self {
        if lvl.0 >= SHARED_VARS {
            return Value::new(ValueKind::Var(lvl, Few::new()));
        }
        VARS.with(|vars| {
            let mut vars = vars.borrow_mut();
            while vars.len() <= lvl.0 as usize {
                let next = Lvl(u32::try_from(vars.len()).unwrap_or(u32::MAX));
                vars.push(Value::new(ValueKind::Var(next, Few::new())));
            }
            vars[lvl.0 as usize].clone()
        })
    }

    /// True when the two are one value, not two equal ones.
    pub fn same(&self, other: &Value) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    /// A number that is the same for two clones of one value and differs
    /// between two values alive at once.
    pub fn address(&self) -> usize {
        Rc::as_ptr(&self.0).addr()
    }
}

/// The levels below which [`Value::var`] gives one value for each level.
/// A context is rarely deeper, and a deeper one makes its own.
const SHARED_VARS: u32 = 1 << 12;

thread_local! {
    /// The variables [`Value::var`] gives, by level. A value is held by one
    /// thread, as an `Rc` is, so the table is the thread's.
    static VARS: std::cell::RefCell<Vec<Value>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The level of the first variable that stands for a binder inside a
/// `Closure::Value`. No context is that deep, so such a variable never meets
/// a variable of a context.
pub const FIRST_PLACEHOLDER: u32 = 1 << 31;

/// The nodes a mention of a global stands at: one for each own level of its
/// scheme, in the order of the scheme (`lang.md` 1.4). `None` is the global at
/// its own levels.
pub type Instance = Option<Rc<Vec<Level>>>;

/// The shapes a value takes. Functions and tuples are n-ary, as the terms
/// are (`lang.md` 2.3).
#[derive(Debug)]
pub enum ValueKind {
    /// A variable, with the eliminations waiting on it.
    Var(Lvl, Spine),
    /// A global with no body, an opaque one, or a transparent one not unfolded
    /// yet, with the eliminations waiting on it, at the levels of its mention
    /// (`lang.md` 1.4).
    Global(GlobalId, Spine, Instance),
    /// `Type` at a node of the kernel's level graph, with the types it admits
    /// by their class (`lang.md` 1.4).
    Sort(Level, SortClass),
    /// A function type: its binders, the result under all of them, and how
    /// it has its class (`lang.md` 2.5).
    Pi(Telescope, Closure, PiClass),
    /// A function: its binders, and the body under all of them.
    Lam(Telescope, Closure),
    /// A tuple type, with the class written in front of it when one was
    /// (`lang.md` 2.13).
    TupleTy(Telescope, Option<Class>),
    /// A tuple, every field, the erased ones too. Its type is not kept: the
    /// kernel typed it already.
    Tuple(Few<Value>),
    /// A type former applied to its parameters and then its indices, at the
    /// nodes of its mention (`lang.md` 1.4): `None` where the mention wrote
    /// no instance.
    TypeCon(TypeConId, Few<Value>, Instance),
    /// A constructor applied to the parameters of its type and then its
    /// fields, at the nodes of its mention.
    Ctor(CtorId, Few<Value>, Instance),
    /// A closed natural number, in binary (`lang.md` 2.12).
    Nat(BigUint),
    /// A literal of an integer type: the type, then its bits, zero above
    /// the width (`lang.md` 2.11).
    Integer(IntegerType, u64),
    /// A string literal.
    Str(StrId),
    /// A local function or loop that is opaque or not unfolded yet, in the
    /// environment it was made in, with the eliminations waiting on it.
    Fix(FixId, Env, Spine),
    /// A decided hole, with the eliminations waiting on it. Its goal is
    /// closed, so it needs no environment.
    Decided(DecidedId, Spine, Env),
    /// The type `Array(T, n)`: the element type and the length, a `Natural`
    /// (`lang.md` 2.10).
    Array(Value, Value),
    /// The type of the frame mark of the cell at that address (`lang.md`
    /// 2.10): the right to end the cell of a local.
    Frame(Value),
    /// The address of the field of that number of the record at that
    /// address (`lang.md` 2.10).
    FieldAt(Value, u32),
    /// The address of the field of that number of that constructor, in the
    /// cell at that address of a variant (`lang.md` 2.10). It names that
    /// field whatever the cell holds.
    ArmAt(Value, CtorId, u32),
    /// The bytes of a string literal, a `Text`: what the literal is in an
    /// erased position (`lang.md` 2.11).
    Bytes(StrId),
    /// The fact `Frozen` that holds of a string literal.
    FrozenStr(StrId),
    /// `.pointer` of a constant: the address of the value of that top-level
    /// definition in read-only static data (`lang.md` 2.15).
    ConstantAt(GlobalId),
    /// The fact `Frozen` that holds of the address of a constant
    /// (`lang.md` 4.6).
    FrozenConstant(GlobalId),
    /// `.pointer` of a key or of a local constant: the address of that closed
    /// value in read-only static data, with the type of the constant beside
    /// the value (`lang.md` 2.15). The value of an array is a list, whose own
    /// type says no length, so the address keeps the type it was checked at.
    ValueAt(Value, Value),
    /// The fact `Frozen` that holds of the address of such a value: the
    /// type and the value, as the address has them.
    FrozenValue(Value, Value),
    /// A `cast` that does not reduce (`lang.md` 1.5). Its proof is not kept:
    /// no rule reads a proof. It is boxed, being rare, so that it does not
    /// widen every value.
    Cast(Box<CastValue>),
    /// A proof that a former of proofs made, `ap`, which nothing reduces. No
    /// rule reads a proof (`lang.md` 1.5). It is boxed, being rare, so that
    /// it does not widen every value.
    Proof(Box<ProofValue>),
}

impl ValueKind {
    /// The former `id` applied to `args`, at no instance (`lang.md` 1.4).
    pub fn type_con(id: TypeConId, args: Few<Value>) -> ValueKind {
        ValueKind::TypeCon(id, args, None)
    }

    /// The constructor `id` applied to `args`, at no instance.
    pub fn ctor(id: CtorId, args: Few<Value>) -> ValueKind {
        ValueKind::Ctor(id, args, None)
    }
}

/// A list of values or eliminations, most often of one or two. Up to two
/// are kept in place, so a call with one or two arguments, or a head with
/// one or two eliminations waiting, is one allocation with its value rather
/// than three; a longer list is a vector. It reads as a slice.
///
/// # Invariants
///
/// The items keep the order they were pushed in. Where they are kept is not
/// visible but in the cost: a push that makes the third item moves the first
/// two into a vector.
#[derive(Clone, Debug)]
pub struct Few<T>(Held<T>);

/// Where the items of a [`Few`] are.
#[derive(Clone, Debug)]
enum Held<T> {
    Zero,
    One([T; 1]),
    Two([T; 2]),
    Many(Vec<T>),
}

impl<T> Few<T> {
    /// The list with no item.
    pub const fn new() -> Self {
        Few(Held::Zero)
    }

    /// An empty list with room for `capacity` items.
    ///
    /// # Cost
    ///
    /// Allocates a vector only for a capacity past two; no item is made.
    pub fn with_capacity(capacity: usize) -> Self {
        if capacity <= 2 {
            Few::new()
        } else {
            Few(Held::Many(Vec::with_capacity(capacity)))
        }
    }

    /// The list with `item` added at its end.
    ///
    /// # Cost
    ///
    /// Constant time, but the push that makes a third item moves the two in place
    /// into a vector. A list built by `n` pushes costs linear in `n`.
    pub fn push(&mut self, item: T) {
        self.0 = match std::mem::replace(&mut self.0, Held::Zero) {
            Held::Zero => Held::One([item]),
            Held::One([first]) => Held::Two([first, item]),
            Held::Two([first, second]) => {
                let mut items = Vec::with_capacity(4);
                items.extend([first, second, item]);
                Held::Many(items)
            }
            Held::Many(mut items) => {
                items.push(item);
                Held::Many(items)
            }
        };
    }

    /// The items, as a slice.
    pub fn as_slice(&self) -> &[T] {
        self
    }

    /// The items, as a slice that can be written.
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self
    }

    /// The items, in a vector.
    ///
    /// # Cost
    ///
    /// Moves the items; allocates unless the list already is a vector.
    pub fn into_vec(self) -> Vec<T> {
        match self.0 {
            Held::Zero => Vec::new(),
            Held::One(items) => Vec::from(items),
            Held::Two(items) => Vec::from(items),
            Held::Many(items) => items,
        }
    }
}

impl<T> Default for Few<T> {
    fn default() -> Self {
        Few::new()
    }
}

impl<T> std::ops::Deref for Few<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        match &self.0 {
            Held::Zero => &[],
            Held::One(items) => items,
            Held::Two(items) => items,
            Held::Many(items) => items,
        }
    }
}

impl<T> std::ops::DerefMut for Few<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        match &mut self.0 {
            Held::Zero => &mut [],
            Held::One(items) => items,
            Held::Two(items) => items,
            Held::Many(items) => items,
        }
    }
}

impl<T> From<Vec<T>> for Few<T> {
    fn from(items: Vec<T>) -> Self {
        if items.len() > 2 {
            return Few(Held::Many(items));
        }
        items.into_iter().collect()
    }
}

impl<T> From<[T; 1]> for Few<T> {
    fn from(items: [T; 1]) -> Self {
        Few(Held::One(items))
    }
}

impl<T> From<[T; 2]> for Few<T> {
    fn from(items: [T; 2]) -> Self {
        Few(Held::Two(items))
    }
}

impl<T> FromIterator<T> for Few<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        let mut few = Few::new();
        few.extend(items);
        few
    }
}

impl<T> Extend<T> for Few<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, items: I) {
        let items = items.into_iter();
        if let Held::Many(held) = &mut self.0 {
            held.extend(items);
            return;
        }
        let (lower, _) = items.size_hint();
        if self.len().saturating_add(lower) > 2 {
            let mut held = std::mem::take(self).into_vec();
            held.extend(items);
            self.0 = Held::Many(held);
            return;
        }
        for item in items {
            self.push(item);
        }
    }
}

impl<T: Clone> Few<T> {
    /// The list with `items` added at its end.
    pub fn extend_from_slice(&mut self, items: &[T]) {
        self.extend(items.iter().cloned());
    }
}

/// A [`Few`] of the items written, as `array_list!` makes a vector.
macro_rules! few {
    () => {
        $crate::value::Few::new()
    };
    ($one:expr $(,)?) => {
        $crate::value::Few::from([$one])
    };
    ($one:expr, $two:expr $(,)?) => {
        $crate::value::Few::from([$one, $two])
    };
    ($($item:expr),+ $(,)?) => {
        $crate::value::Few::from(vec![$($item),+])
    };
}
pub(crate) use few;

/// The items of a [`Few`], taken out of it.
pub struct FewIter<T>(Taken<T>);

enum Taken<T> {
    One(std::array::IntoIter<T, 1>),
    Two(std::array::IntoIter<T, 2>),
    Many(std::vec::IntoIter<T>),
}

impl<T> Iterator for FewIter<T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        match &mut self.0 {
            Taken::One(items) => items.next(),
            Taken::Two(items) => items.next(),
            Taken::Many(items) => items.next(),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match &self.0 {
            Taken::One(items) => items.size_hint(),
            Taken::Two(items) => items.size_hint(),
            Taken::Many(items) => items.size_hint(),
        }
    }
}

impl<T> IntoIterator for Few<T> {
    type Item = T;
    type IntoIter = FewIter<T>;

    fn into_iter(self) -> FewIter<T> {
        FewIter(match self.0 {
            Held::Zero => Taken::Many(Vec::new().into_iter()),
            Held::One(items) => Taken::One(items.into_iter()),
            Held::Two(items) => Taken::Two(items.into_iter()),
            Held::Many(items) => Taken::Many(items.into_iter()),
        })
    }
}

impl<'f, T> IntoIterator for &'f Few<T> {
    type Item = &'f T;
    type IntoIter = std::slice::Iter<'f, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// The eliminations waiting on a stuck head, first one first.
pub type Spine = Few<Elim>;

/// A `cast` that does not reduce: the type it is from, the type it is to
/// and the value it casts, with the eliminations waiting on it
/// (`lang.md` 1.5).
#[derive(Clone, Debug)]
pub struct CastValue {
    pub from: Value,
    pub to: Value,
    pub value: Value,
    pub spine: Spine,
}

/// A proof that a former of proofs made, `ap`, which nothing reduces: the
/// term, the environment it was written in, and what waits on it.
#[derive(Clone, Debug)]
pub struct ProofValue {
    pub term: TermId,
    pub env: Env,
    pub spine: Spine,
}

impl ValueKind {
    /// A proof `ap` made, of `term` written in `env`, with `spine` waiting
    /// on it.
    pub fn proof(term: TermId, env: Env, spine: Spine) -> ValueKind {
        ValueKind::Proof(Box::new(ProofValue { term, env, spine }))
    }

    /// A `cast` that does not reduce, of `value` from `from` to `to`, with
    /// `spine` waiting on it.
    ///
    /// # Cost
    ///
    /// One allocation of the parts.
    pub fn cast(from: Value, to: Value, value: Value, spine: Spine) -> ValueKind {
        ValueKind::Cast(Box::new(CastValue {
            from,
            to,
            value,
            spine,
        }))
    }
}

/// One elimination of a spine.
#[derive(Clone, Debug)]
pub enum Elim {
    /// A call with every argument.
    App(Few<Value>),
    /// The field of that number.
    Proj(u32),
    /// A `match` that waits on its scrutinee, with the environment its motive
    /// and branches are under.
    Match(MatchId, Env),
}

/// What stands under the binders of a function or a function type: a term
/// under an environment, or a value that typing computed.
///
/// The kernel adds no term to the store, so the type of a `Lam` (the type of
/// its body under its binders) and the types of a type former and of a
/// constructor (made of several telescopes) are values. In such a value each
/// binder is a variable of its own, at a level no context reaches, so
/// opening the closure substitutes the arguments for them without capture.
#[derive(Clone, Debug)]
pub enum Closure {
    /// A term, and the values of the variables it mentions from outside.
    Term {
        /// The values of the variables the term mentions from outside.
        env: Env,
        /// The term, under the environment and then the binders.
        term: TermId,
    },
    /// A value whose binders are the variables `first`, `first + 1`, and so
    /// on, `count` of them, in the order of the binders.
    Value {
        /// The variable of the first binder.
        first: Lvl,
        /// How many binders there are.
        count: u32,
        /// The value, in which those variables stand for the binders.
        value: Value,
    },
}

/// A telescope under an environment: the binders of a function, a function
/// type or a tuple type, each type under the ones before it.
///
/// The type of a type former runs over its parameters and then its indices,
/// and the type of a constructor over the parameters of its type and then
/// its fields: two telescopes of the store, the second under the first. So
/// a telescope has a second part, which the terms never need.
///
/// A constructor never writes its type's parameters (`lang.md` 2.3), so in
/// the type of a constructor they are erased and implicit, whatever the
/// binders of the type former say. The kernel adds no telescope to the
/// store, so the value says it instead.
///
/// # Invariants
///
/// The binders are those of `made` when it is set, and then `id` names nothing;
/// otherwise they are those of `id`, then those of `rest`. `env` holds the
/// values of the variables the binders mention from outside, and is shared with
/// the closure beside it, not copied.
#[derive(Clone, Debug)]
pub struct Telescope {
    /// The values of the variables the binders mention from outside.
    pub env: Env,
    /// The binders.
    pub id: TelescopeId,
    /// More binders, after those and under them.
    pub rest: Option<TelescopeId>,
    /// True when every binder of the first part is read as erased and
    /// implicit: the parameters of a type in the type of its constructor.
    pub implicit_first: bool,
    /// The binders themselves, when no telescope of the store writes them:
    /// `id` then names nothing.
    pub made: Option<Rc<Made>>,
}

/// The binders of a tuple type that typing computed and no term writes: what
/// the cut of an access gives, and the type of the cell of a field whose
/// type mentions other fields (`lang.md` 2.10). The kernel adds no telescope
/// to the store, so the value holds them.
///
/// # Invariants
///
/// `binders` and `types` have one entry for each field. The type of the binder
/// of number `i` mentions the variables `first` to `first + i - 1` for the
/// binders before it and no other variable of its own, so [`crate::eval::binder_type`]
/// substitutes the values of those binders for them.
#[derive(Debug)]
pub struct Made {
    /// One binder for each field. The type of each is in `types`: its `ty`
    /// is a term the store does not hold.
    pub binders: Vec<Binder>,
    /// The variable that stands for the first binder in `types`; the binder
    /// of number `i` is `first + i`. No context reaches these levels.
    pub first: Lvl,
    /// The type of each binder, in which those variables stand for the
    /// binders before it.
    pub types: Vec<Value>,
    /// True when the tuple type is a some-type: its last binder is the
    /// value, and the others are the parameters left out (`lang.md` 2.3).
    pub some: bool,
}

impl Telescope {
    /// The binders of a term's telescope, under `env`.
    ///
    /// # Cost
    ///
    /// Constant time: it keeps the pointer to `env`.
    ///
    /// # Called by
    ///
    /// `crate::eval::eval_term`.
    pub fn of_term(env: Env, id: TelescopeId) -> Self {
        Telescope {
            env,
            id,
            rest: None,
            implicit_first: false,
            made: None,
        }
    }

    /// The binders `made`, which no telescope of the store writes.
    ///
    /// # Cost
    ///
    /// Constant time: one allocation for `made`.
    pub fn of_made(made: Made) -> Self {
        Telescope {
            env: Env::new(),
            id: TelescopeId::new(u32::MAX),
            rest: None,
            implicit_first: false,
            made: Some(Rc::new(made)),
        }
    }
}

/// An environment: the value of each variable in scope, the last bound first.
/// It is a shared list, so extending one keeps the other and two closures
/// made in one scope share it. A call binds every argument at once, so the
/// variables bound together are one cell of the list.
///
/// # Invariants
///
/// Cells are never changed after they are made, so the environments that share
/// a tail share it for good. `count` of a cell is the number of variables in it and
/// in every cell below; the jump pointer of a cell names a cell below it, so a
/// variable is found in a number of steps that grows as the logarithm of its
/// distance. Identity is the pointer of the last cell ([`Env::same`],
/// [`Env::address`]), and the empty environment is the null pointer.
///
/// A cell also holds the levels of a mention of a declaration whose every
/// mention stands at levels of its own (`lang.md` 1.4): what the type of
/// the mention reads, in its parts too, is read at them. Every cell of one
/// environment holds the same levels, so a closure made under it reads them
/// too. An environment with no variable that reads such levels is one cell
/// that binds none; with no levels it is the null pointer. So an
/// environment is one pointer, and so is the `match` that waits in a spine.
#[derive(Clone, Debug, Default)]
pub struct Env(Option<Rc<EnvCell>>);

/// The levels a mention of a declaration stands at: each free level of the
/// declaration, with the node of the kernel's graph the mention gives it
/// (`lang.md` 1.4), and, for a definition with inner levels, the definition
/// and the node of the mark of the mention, which an inner level is read
/// at. A level not in it is read as it is.
#[derive(Debug, PartialEq, Eq)]
pub struct Renaming {
    /// The node of each own level.
    pub own: BTreeMap<LevelId, Level>,
    /// The context of the member mentioned and the node of the mark, where
    /// it has inner levels.
    pub inner: Option<(lus_term::ids::ContextId, Level)>,
}

/// The variables bound last at once, and the ones bound before them.
#[derive(Debug)]
struct EnvCell {
    values: Block,
    rest: Env,
    /// A cell further down `rest`, chosen as Myers' jump pointers are, so
    /// that a variable bound long before is found in a number of steps
    /// that grows as the logarithm of its distance: a body of many
    /// bindings reads its parameters at every mention.
    jump: Env,
    len: u32,
    /// How many cells the environment has, this one included. A cell
    /// that binds no variable, the one that only holds levels, is not
    /// counted.
    cells: u32,
    /// Which variables the values of this environment may mention, once
    /// that was asked.
    reach: ReachCell,
    /// The levels a mention stands at, the same in every cell of the
    /// environment.
    renaming: Option<Rc<Renaming>>,
}

/// The values of one cell, the first bound first: up to four in place, as
/// most calls take, and more in a vector.
#[derive(Debug)]
enum Block {
    One([Value; 1]),
    Two([Value; 2]),
    Three([Value; 3]),
    Four([Value; 4]),
    Many(Vec<Value>),
}

impl Block {
    /// The block of `values`, of which there is one at least.
    fn of(values: &[Value]) -> Self {
        match values {
            [one] => Block::One([one.clone()]),
            [one, two] => Block::Two([one.clone(), two.clone()]),
            [one, two, three] => Block::Three([one.clone(), two.clone(), three.clone()]),
            [one, two, three, four] => {
                Block::Four([one.clone(), two.clone(), three.clone(), four.clone()])
            }
            _ => Block::Many(values.to_vec()),
        }
    }

    fn as_slice(&self) -> &[Value] {
        match self {
            Block::One(values) => values,
            Block::Two(values) => values,
            Block::Three(values) => values,
            Block::Four(values) => values,
            Block::Many(values) => values,
        }
    }

    /// Gives `take` each value, the block left holding none.
    fn take_each(self, mut take: impl FnMut(Value)) {
        match self {
            Block::One(values) => values.into_iter().for_each(&mut take),
            Block::Two(values) => values.into_iter().for_each(&mut take),
            Block::Three(values) => values.into_iter().for_each(&mut take),
            Block::Four(values) => values.into_iter().for_each(&mut take),
            Block::Many(values) => values.into_iter().for_each(&mut take),
        }
    }
}

impl Env {
    /// The environment with no variable.
    pub fn new() -> Self {
        Env(None)
    }

    /// The environment with no variable that reads `renaming`.
    fn bare(renaming: Option<Rc<Renaming>>) -> Self {
        match renaming {
            None => Env(None),
            Some(renaming) => Env(Some(Rc::new(EnvCell {
                values: Block::Many(Vec::new()),
                rest: Env(None),
                jump: Env(None),
                len: 0,
                cells: 0,
                reach: ReachCell::new(),
                renaming: Some(renaming),
            }))),
        }
    }

    /// The levels this environment reads a mention at, if any.
    fn renaming(&self) -> Option<&Rc<Renaming>> {
        self.0.as_ref()?.renaming.as_ref()
    }

    /// The environment with no variable, under which a sort at a level of
    /// `renaming` stands at the node it gives (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// Constant: one shared node for the renaming.
    pub fn renamed(renaming: BTreeMap<LevelId, Level>) -> Self {
        Env::bare(Some(Rc::new(Renaming {
            own: renaming,
            inner: None,
        })))
    }

    /// As [`Env::renamed`], for a mention of the definition `global` whose
    /// mark stands at `mark`: an inner level of it is read at that mark
    /// (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// Constant: one shared node for the renaming.
    pub fn renamed_at(
        renaming: BTreeMap<LevelId, Level>,
        inner: Option<(lus_term::ids::ContextId, Level)>,
    ) -> Self {
        Env::bare(Some(Rc::new(Renaming {
            own: renaming,
            inner,
        })))
    }

    /// The levels this environment reads a mention at, if it does.
    pub fn levels(&self) -> Option<&Renaming> {
        self.renaming().map(|renaming| renaming.as_ref())
    }

    /// The environment of no variable that reads levels as this one does:
    /// what a decided hole read here keeps, so that its goal is read at the
    /// levels of the instance it was read at (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// Constant: one node shares the renaming.
    pub fn levels_only(&self) -> Self {
        match self.renaming() {
            None => Env(None),
            Some(_) if self.is_empty() => self.clone(),
            Some(renaming) => Env::bare(Some(Rc::clone(renaming))),
        }
    }

    /// True when this environment reads a mention at levels of its own.
    pub fn is_renamed(&self) -> bool {
        self.renaming().is_some()
    }

    /// The node a sort at `level` stands at under this environment, where it
    /// reads a mention at levels of its own; `None` where the level is read
    /// as it is.
    pub fn level(&self, level: LevelId) -> Option<Level> {
        self.renaming()?.own.get(&level).copied()
    }

    /// This environment with one more variable, bound last.
    ///
    /// # Cost
    ///
    /// Constant time: one cell, and the cells below are shared.
    pub fn push(&self, value: Value) -> Self {
        self.cell(Block::One([value]), 1)
    }

    /// This environment with the variables of `values` bound after it.
    fn cell(&self, values: Block, count: u32) -> Self {
        // The jump of a cell skips as far as the jump of the cell before it
        // and that one's jump together, when the two skip the same distance;
        // otherwise it is the cell before.
        let jump = match self.0.as_deref() {
            Some(before) => {
                let once = &before.jump;
                match once.0.as_deref() {
                    Some(skipped)
                        if before.cells - skipped.cells == skipped.cells - skipped.jump.cells() =>
                    {
                        skipped.jump.clone()
                    }
                    _ => self.clone(),
                }
            }
            None => self.clone(),
        };
        Env(Some(Rc::new(EnvCell {
            values,
            rest: self.clone(),
            jump,
            len: self.len().saturating_add(count),
            cells: self.cells().saturating_add(1),
            reach: ReachCell::new(),
            renaming: self.renaming().cloned(),
        })))
    }

    /// Which variables the values of this environment may mention.
    ///
    /// # Cost
    ///
    /// As [`Value::reach`]: asked once per cell over the whole run, then one read.
    /// The walk covers the values of every cell below that has no reach yet.
    ///
    /// # Called by
    ///
    /// `crate::eval::subst_env`, `crate::matching::mentions`.
    pub fn reach(&self) -> Reach {
        match Part::Env(self).known() {
            Some(known) => known,
            None => find_reach(Part::Env(self)),
        }
    }

    /// How many cells the environment has.
    fn cells(&self) -> u32 {
        self.0.as_ref().map_or(0, |cell| cell.cells)
    }

    /// How many variables are in scope.
    pub fn len(&self) -> u32 {
        self.0.as_ref().map_or(0, |cell| cell.len)
    }

    /// True when no variable is in scope.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The value of the variable that the index `ix` means, or `None` when it
    /// reaches past the environment.
    ///
    /// # Cost
    ///
    /// Logarithmic in the distance of the variable from the last one: it follows
    /// jump pointers, then reads one value of a cell.
    ///
    /// # Called by
    ///
    /// [`crate::eval::eval`], `crate::eval::eval_term`.
    pub fn get(&self, ix: Ix) -> Option<&Value> {
        let lvl = self.len().checked_sub(ix.0.checked_add(1)?)?;
        let at = self.holding(lvl).0.as_deref()?;
        at.values
            .as_slice()
            .get(lvl.checked_sub(at.rest.len())? as usize)
    }

    /// The environment down to the cell that binds the variable of level
    /// `lvl`; the empty one when that variable is not in scope.
    fn holding(&self, lvl: u32) -> &Env {
        let mut at = self;
        while let Some(cell) = at.0.as_deref()
            && cell.rest.len() > lvl
        {
            at = if cell.jump.len() > lvl {
                &cell.jump
            } else {
                &cell.rest
            };
        }
        at
    }

    /// This environment with `values` bound after it, the first one first.
    ///
    /// # Cost
    ///
    /// Clones each of `values` into one new cell, so linear in their number; the
    /// environment below is shared, not copied. An empty `values` gives the
    /// environment itself.
    ///
    /// # Called by
    ///
    /// [`crate::eval::open`], [`crate::eval::take_apart`], `crate::eval::unfold_fix`.
    pub fn extend(&self, values: &[Value]) -> Self {
        if values.is_empty() {
            return self.clone();
        }
        let count = u32::try_from(values.len()).unwrap_or(u32::MAX);
        self.cell(Block::of(values), count)
    }

    /// The variables bound last at once, the first one first, and the
    /// environment before them; `None` when no variable is in scope.
    ///
    /// # Cost
    ///
    /// Constant: a look at the first cell.
    ///
    /// # Called by
    ///
    /// `crate::eval::subst_env`, `crate::matching::mentions`,
    /// `crate::strict::env_values`.
    pub fn split(&self) -> Option<(&[Value], &Env)> {
        self.0
            .as_deref()
            .filter(|cell| cell.len > 0)
            .map(|cell| (cell.values.as_slice(), &cell.rest))
    }

    /// The environment of the first `count` variables of this one.
    ///
    /// # Cost
    ///
    /// Finds the cell by jump pointers, so logarithmic in the distance, and, when the
    /// cut falls inside a cell, clones the values of the part kept into a new cell:
    /// linear in the width of that cell.
    ///
    /// # Called by
    ///
    /// `crate::typing::env_below`.
    pub fn first(&self, len: u32) -> Env {
        let Some(last) = len.checked_sub(1) else {
            return Env::bare(self.renaming().cloned());
        };
        if self.len() <= len {
            return self.clone();
        }
        let at = self.holding(last);
        let Some(cell) = at.0.as_deref() else {
            return Env::bare(self.renaming().cloned());
        };
        if cell.len == len {
            return at.clone();
        }
        // The cell binds the variable at `count - 1` with some after it.
        let kept = len.saturating_sub(cell.rest.len()) as usize;
        cell.rest
            .extend(cell.values.as_slice().get(..kept).unwrap_or_default())
    }

    /// The value of every variable, the last bound first.
    ///
    /// # Cost
    ///
    /// Walks every cell and clones every value into a new vector, so linear in the
    /// number of variables on each call.
    ///
    /// # Called by
    ///
    /// `crate::forms::occurring_in`, `crate::conv::envs`,
    /// `crate::arith::Frac::whole`.
    pub fn values(&self) -> Vec<Value> {
        let mut out = Vec::with_capacity(self.len() as usize);
        let mut at = self;
        while let Some((values, rest)) = at.split() {
            out.extend(values.iter().rev().cloned());
            at = rest;
        }
        out
    }

    /// A number that is the same for two clones of one environment and
    /// differs between two environments alive at once. The empty one is zero.
    pub fn address(&self) -> usize {
        self.0.as_ref().map_or(0, |cell| Rc::as_ptr(cell).addr())
    }

    /// True when the two are the same environment, not two equal ones. This is
    /// the identity the cache of `whnf` keys on.
    ///
    /// # Cost
    ///
    /// Constant time: one pointer comparison.
    ///
    /// # Called by
    ///
    /// [`crate::eval::whnf_term`], [`crate::eval::eval`].
    pub fn same(&self, other: &Env) -> bool {
        match (&self.0, &other.0) {
            (None, None) => true,
            (Some(one), Some(two)) => Rc::ptr_eq(one, two),
            _ => false,
        }
    }
}

impl Value {
    /// The values a memory value holds directly, apart from its spine: the
    /// parts of an `Array`, the type of a frame mark, the address of a
    /// field, or the type and the value of the address of a closed value;
    /// and the two types and the value of a `cast`. Any other value has
    /// none.
    ///
    /// # Cost
    ///
    /// Clones at most two pointers into a new vector.
    ///
    /// # Called by
    ///
    /// `crate::strict::children_of`, `crate::positivity::Walker::occurs_value_inner`,
    /// `crate::matching::mentions`, `crate::forms::occurring_in`.
    pub fn memory_parts(&self) -> Vec<Value> {
        match self.kind() {
            ValueKind::Array(elem, len) => vec![elem.clone(), len.clone()],
            ValueKind::Frame(at) | ValueKind::FieldAt(at, _) | ValueKind::ArmAt(at, ..) => {
                vec![at.clone()]
            }
            ValueKind::ValueAt(ty, at) | ValueKind::FrozenValue(ty, at) => {
                vec![ty.clone(), at.clone()]
            }
            ValueKind::Cast(cast) => vec![cast.from.clone(), cast.to.clone(), cast.value.clone()],
            _ => Vec::new(),
        }
    }
}

// The default `Drop` of a value or an environment drops what it holds
// recursively: one frame of stack for each level of a deep value, such as a
// long `.Prepend` chain, a long spine or a long environment. So a drop that
// runs inside [`NESTED_DROPS`] others takes the value or the environment
// apart instead, its parts kept on a list of the drop's own, and each part
// dropped with nothing left in it. A shallower one drops its parts in
// place, as the default would, which most drops are: a part still shared
// elsewhere, or one that holds nothing, costs one count and no frame.

/// How many drops of values and environments may run one inside the other
/// before the next takes its value apart on a list: a few tens of
/// kilobytes of stack at most.
const NESTED_DROPS: u32 = 64;

thread_local! {
    /// How many drops of values and environments run one inside the other
    /// on this thread. A value is held by one thread, as an `Rc` is.
    static NESTED: Cell<u32> = const { Cell::new(0) };
}

/// A value or an environment held by nothing else, whose parts are still to
/// be taken out before it is dropped.
enum Unique {
    Value(Value),
    Env(Rc<EnvCell>),
}

/// The parts still to be taken apart. The first waits outside the list, so
/// a chain where each level holds one part to take apart needs no list.
#[derive(Default)]
struct Dismantle {
    next: Option<Unique>,
    more: Vec<Unique>,
}

impl Dismantle {
    /// Keeps `value` to take apart when nothing else holds it and it has
    /// parts; drops it otherwise.
    fn value(&mut self, mut value: Value) {
        if Rc::get_mut(&mut value.0).is_some_and(|node| node_holds_parts(node)) {
            self.keep(Unique::Value(value));
        }
    }

    /// Keeps the last cell of `env` to take apart when nothing else holds
    /// it; drops it otherwise.
    fn env(&mut self, mut env: Env) {
        self.cell(env.0.take());
    }

    /// The same for a cell taken out of an environment. The cell, not an
    /// `Env`, is dropped when it is shared, so this drop does not call itself.
    fn cell(&mut self, cell: Option<Rc<EnvCell>>) {
        if let Some(cell) = cell.filter(|cell| Rc::strong_count(cell) == 1) {
            self.keep(Unique::Env(cell));
        }
    }

    fn keep(&mut self, unique: Unique) {
        match self.next {
            None => self.next = Some(unique),
            Some(_) => self.more.push(unique),
        }
    }

    fn spine(&mut self, spine: Spine) {
        for elim in spine {
            match elim {
                Elim::App(args) => args.into_iter().for_each(|arg| self.value(arg)),
                Elim::Proj(_) => {}
                Elim::Match(_, env) => self.env(env),
            }
        }
    }

    fn telescope(&mut self, telescope: Telescope) {
        self.env(telescope.env);
        if let Some(made) = telescope.made.and_then(|made| Rc::try_unwrap(made).ok()) {
            made.types.into_iter().for_each(|ty| self.value(ty));
        }
    }

    fn closure(&mut self, closure: Closure) {
        match closure {
            Closure::Term { env, .. } => self.env(env),
            Closure::Value { value, .. } => self.value(value),
        }
    }

    /// Takes the parts out of `kind`, which is left holding none.
    /// Takes out the parts of a node: those of its shape, and the step and
    /// the weak head normal form kept with it.
    fn node(&mut self, node: &mut Node) {
        if let Some(step) = node.step.take() {
            self.value(step);
        }
        if let Some(normal) = node.normal.take() {
            self.value(normal);
        }
        self.kind(&mut node.kind);
    }

    fn kind(&mut self, kind: &mut ValueKind) {
        match std::mem::replace(kind, EMPTIED) {
            ValueKind::Var(_, spine)
            | ValueKind::Global(_, spine, ..)
            | ValueKind::Decided(_, spine, _) => self.spine(spine),
            ValueKind::Sort(..)
            | ValueKind::Nat(_)
            | ValueKind::Integer(..)
            | ValueKind::Str(_)
            | ValueKind::Bytes(_)
            | ValueKind::FrozenStr(_)
            | ValueKind::ConstantAt(_)
            | ValueKind::FrozenConstant(_) => {}
            ValueKind::Pi(telescope, closure, _) | ValueKind::Lam(telescope, closure) => {
                self.telescope(telescope);
                self.closure(closure);
            }
            ValueKind::TupleTy(telescope, _) => self.telescope(telescope),
            ValueKind::Tuple(args)
            | ValueKind::TypeCon(_, args, ..)
            | ValueKind::Ctor(_, args, ..) => {
                args.into_iter().for_each(|arg| self.value(arg));
            }
            ValueKind::Fix(_, env, spine) => {
                self.env(env);
                self.spine(spine);
            }
            ValueKind::Frame(at) | ValueKind::FieldAt(at, _) | ValueKind::ArmAt(at, ..) => {
                self.value(at);
            }
            ValueKind::Array(one, two)
            | ValueKind::ValueAt(one, two)
            | ValueKind::FrozenValue(one, two) => {
                self.value(one);
                self.value(two);
            }
            ValueKind::Cast(cast) => {
                let CastValue {
                    from,
                    to,
                    value,
                    spine,
                } = *cast;
                self.value(from);
                self.value(to);
                self.value(value);
                self.spine(spine);
            }
            ValueKind::Proof(proof) => {
                let ProofValue { env, spine, .. } = *proof;
                self.env(env);
                self.spine(spine);
            }
        }
    }

    /// Takes apart every part kept, and the parts they hold, until none is
    /// left. Each one is dropped once it holds nothing, so no drop nests.
    fn run(&mut self) {
        while let Some(unique) = self.next.take().or_else(|| self.more.pop()) {
            match unique {
                Unique::Value(mut value) => {
                    if let Some(node) = Rc::get_mut(&mut value.0) {
                        self.node(node);
                    }
                }
                Unique::Env(cell) => {
                    if let Ok(EnvCell {
                        values, rest, jump, ..
                    }) = Rc::try_unwrap(cell)
                    {
                        values.take_each(|value| self.value(value));
                        // The cell `jump` names is held by `rest` too, so
                        // dropping it here frees nothing.
                        self.env(jump);
                        self.env(rest);
                    }
                }
            }
        }
    }
}

/// What a value taken apart holds once its parts are out: a shape with
/// nothing to drop.
const EMPTIED: ValueKind = ValueKind::Integer(IntegerType::U64, 0);

/// False when a node holds no other value and no environment, in its shape,
/// as its step or as its weak head normal form, so dropping it frees no part.
fn node_holds_parts(node: &Node) -> bool {
    holds_parts(&node.kind) || node.step.get().is_some() || node.normal.get().is_some()
}

/// False when a value of this shape holds no other value and no
/// environment, so dropping it frees no part.
fn holds_parts(kind: &ValueKind) -> bool {
    match kind {
        ValueKind::Var(_, spine)
        | ValueKind::Global(_, spine, ..)
        | ValueKind::Decided(_, spine, _) => !spine.is_empty(),
        ValueKind::Tuple(args) | ValueKind::TypeCon(_, args, ..) | ValueKind::Ctor(_, args, ..) => {
            !args.is_empty()
        }
        ValueKind::Sort(..)
        | ValueKind::Nat(_)
        | ValueKind::Integer(..)
        | ValueKind::Str(_)
        | ValueKind::Bytes(_)
        | ValueKind::FrozenStr(_)
        | ValueKind::ConstantAt(_)
        | ValueKind::FrozenConstant(_) => false,
        ValueKind::Pi(..)
        | ValueKind::Lam(..)
        | ValueKind::TupleTy(..)
        | ValueKind::Fix(..)
        | ValueKind::Cast(..)
        | ValueKind::Proof(..)
        | ValueKind::Array(..)
        | ValueKind::Frame(_)
        | ValueKind::FieldAt(..)
        | ValueKind::ArmAt(..)
        | ValueKind::ValueAt(..)
        | ValueKind::FrozenValue(..) => true,
    }
}

impl Drop for Value {
    #[inline]
    fn drop(&mut self) {
        // Most values dropped are held elsewhere too, and lose a count.
        if Rc::strong_count(&self.0) == 1 {
            self.drop_held_alone();
        }
    }
}

impl Value {
    /// The drop of a value nothing else holds.
    #[inline(never)]
    fn drop_held_alone(&mut self) {
        let Some(node) = Rc::get_mut(&mut self.0) else {
            return;
        };
        if !node_holds_parts(node) {
            return;
        }
        let nested = NESTED.get();
        if nested < NESTED_DROPS {
            NESTED.set(nested.saturating_add(1));
            drop(std::mem::replace(&mut node.kind, EMPTIED));
            drop(node.step.take());
            drop(node.normal.take());
            NESTED.set(nested);
            return;
        }
        let mut dismantle = Dismantle::default();
        dismantle.node(node);
        dismantle.run();
    }
}

impl Drop for Env {
    #[inline]
    fn drop(&mut self) {
        // A cell held elsewhere too only loses a count.
        if self
            .0
            .as_ref()
            .is_some_and(|cell| Rc::strong_count(cell) == 1)
        {
            self.drop_held_alone();
        }
    }
}

impl Env {
    /// The drop of an environment whose last cell nothing else holds.
    #[inline(never)]
    fn drop_held_alone(&mut self) {
        let Some(cell) = self.0.take() else {
            return;
        };
        let nested = NESTED.get();
        if nested < NESTED_DROPS {
            NESTED.set(nested.saturating_add(1));
            drop(cell);
            NESTED.set(nested);
            return;
        }
        let mut dismantle = Dismantle::default();
        dismantle.cell(Some(cell));
        dismantle.run();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn number(n: u64) -> Value {
        Value::new(ValueKind::Integer(IntegerType::U64, n))
    }

    #[test]
    fn a_node_is_a_hundred_and_four_bytes() {
        // With the two counts of its `Rc` it takes 120 bytes, a size class
        // of the allocator below 128.
        assert_eq!(size_of::<Node>(), 104);
    }

    #[test]
    fn a_reach_cell_gives_back_what_was_set() {
        let cell = ReachCell::new();
        assert_eq!(cell.get(), None);
        let alone = Reach::of(Lvl(4));
        cell.set(Some(alone));
        assert_eq!(cell.get(), Some(alone));
        let both = alone.join(Reach::of(Lvl(FIRST_PLACEHOLDER + 2)));
        cell.set(Some(both));
        assert_eq!(cell.get(), Some(both));
        cell.set(None);
        assert_eq!(cell.get(), None);
    }

    #[test]
    fn a_step_and_a_normal_form_are_kept_once_whether_or_not_they_are_values() {
        let value = number(1);
        let other = number(2);
        assert!(value.known_step().is_none());
        value.keep_step(None, None);
        value.keep_step(Some(&other), None);
        assert!(matches!(value.known_step(), Some(None)));
        assert!(value.known_normal().is_none());
        value.keep_normal(&value, None);
        value.keep_normal(&other, None);
        assert!(
            value
                .known_normal()
                .is_some_and(|normal| normal.same(&value))
        );
        let third = number(3);
        third.keep_normal(&other, None);
        assert!(
            third
                .known_normal()
                .is_some_and(|normal| normal.same(&other))
        );
        assert!(
            other
                .known_normal()
                .is_some_and(|normal| normal.same(&other))
        );
    }

    fn read(value: Option<&Value>) -> Option<u64> {
        match value?.kind() {
            ValueKind::Integer(IntegerType::U64, n) => Some(*n),
            _ => None,
        }
    }

    #[test]
    fn an_index_counts_from_the_last_variable_bound() {
        let env = Env::new().push(number(0)).push(number(1)).push(number(2));
        assert_eq!(env.len(), 3);
        assert_eq!(read(env.get(Ix(0))), Some(2));
        assert_eq!(read(env.get(Ix(2))), Some(0));
        assert!(env.get(Ix(3)).is_none());
        assert!(Env::new().get(Ix(0)).is_none());
        assert!(Env::new().is_empty());
    }

    #[test]
    fn pushing_keeps_the_environment_it_extends() {
        let base = Env::new().push(number(5));
        let longer = base.push(number(6));
        assert_eq!(base.len(), 1);
        assert_eq!(longer.len(), 2);
        assert_eq!(read(base.get(Ix(0))), Some(5));
        assert_eq!(read(longer.get(Ix(1))), Some(5));
    }

    #[test]
    fn two_environments_are_the_same_only_when_shared() {
        let one = Env::new().push(number(1));
        let copy = one.clone();
        let other = Env::new().push(number(1));
        assert!(one.same(&copy));
        assert!(!one.same(&other));
        assert!(Env::new().same(&Env::new()));
        assert!(!one.same(&Env::new()));
    }

    #[test]
    fn an_environment_extends_and_reads_back_in_order() {
        let base = Env::new().push(number(1));
        let env = base.extend(&[number(2), number(3)]);
        let found: Vec<Option<u64>> = env.values().iter().map(|v| read(Some(v))).collect();
        assert_eq!(found, vec![Some(3), Some(2), Some(1)]);
        let (last, rest) = env
            .split()
            .map_or((None, 0), |(v, r)| (read(v.last()), r.len()));
        assert_eq!((last, rest), (Some(3), 1));
        assert_eq!(read(env.first(2).get(Ix(0))), Some(2));
        assert_eq!(env.first(2).len(), 2);
        assert!(env.first(3).same(&env));
        assert!(env.first(1).same(&base));
        assert!(Env::new().split().is_none());
        assert_eq!(env.address(), env.clone().address());
        assert_ne!(env.address(), base.address());
        assert_eq!(Env::new().address(), 0);
    }

    #[test]
    fn a_value_is_the_same_only_as_its_clones() {
        let one = number(4);
        let other = number(4);
        assert!(one.same(&one.clone()));
        assert!(!one.same(&other));
        assert_eq!(one.address(), one.clone().address());
    }

    #[test]
    fn a_value_knows_which_variables_it_may_mention() {
        let closed = Value::new(ValueKind::Tuple(few![number(1), number(2)]));
        assert!(!closed.reach().may_mention(Lvl(0)));
        assert!(!closed.reach().may_mention(Lvl(FIRST_PLACEHOLDER)));
        // A variable in an argument of a spine, and one in an environment.
        let applied = Value::new(ValueKind::Var(
            Lvl(2),
            few![Elim::App(few![Value::var(Lvl(5))])],
        ));
        assert!(applied.reach().may_mention(Lvl(2)));
        assert!(applied.reach().may_mention(Lvl(5)));
        assert!(!applied.reach().may_mention(Lvl(6)));
        let env = Env::new().push(number(0)).push(Value::var(Lvl(7)));
        assert!(env.reach().may_mention(Lvl(7)));
        assert!(!env.reach().may_mention(Lvl(8)));
        assert!(!Env::new().reach().may_mention(Lvl(0)));
        let waiting = Value::new(ValueKind::Global(
            GlobalId::new(0),
            few![Elim::Match(MatchId::new(0), env)],
            None,
        ));
        assert!(waiting.reach().may_mention(Lvl(7)));
        assert!(!waiting.reach().may_mention(Lvl(8)));
    }

    #[test]
    fn a_variable_of_a_closure_is_apart_from_the_variables_of_a_context() {
        let own = Value::var(Lvl(FIRST_PLACEHOLDER + 4));
        let pair = Value::new(ValueKind::Tuple(few![Value::var(Lvl(1)), own]));
        let reach = pair.reach();
        assert!(reach.may_mention(Lvl(1)));
        assert!(reach.may_mention(Lvl(FIRST_PLACEHOLDER + 4)));
        // No variable of a context above the highest one is mentioned, and
        // no variable of a closure outside the two it has.
        assert!(!reach.may_mention(Lvl(2)));
        assert!(!reach.may_mention(Lvl(FIRST_PLACEHOLDER + 3)));
        assert!(!reach.may_mention(Lvl(FIRST_PLACEHOLDER + 5)));
        let map: BTreeMap<Lvl, ()> = BTreeMap::from([(Lvl(2), ()), (Lvl(9), ())]);
        assert!(!reach.may_mention_any(&map));
        let map: BTreeMap<Lvl, ()> = BTreeMap::from([(Lvl(0), ())]);
        assert!(reach.may_mention_any(&map));
        let map: BTreeMap<Lvl, ()> = BTreeMap::from([(Lvl(FIRST_PLACEHOLDER + 4), ())]);
        assert!(reach.may_mention_any(&map));
    }

    #[test]
    fn the_reach_of_a_long_environment_is_found_without_a_deep_stack() {
        let mut env = Env::new().push(Value::var(Lvl(3)));
        for n in 0..200_000 {
            env = env.push(number(n));
        }
        assert!(env.reach().may_mention(Lvl(3)));
        assert!(!env.reach().may_mention(Lvl(4)));
    }

    /// Variables bound one at a time and in blocks of every size are each
    /// found by their index, and the environment of the first ones is the
    /// one that was extended, or its prefix.
    #[test]
    fn every_variable_of_an_environment_of_blocks_is_found() {
        let mut env = Env::new();
        let mut kept = vec![Env::new()];
        let mut next = 0u64;
        for size in (0..120).map(|step| step % 7) {
            let values: Vec<Value> = (next..next + size).map(number).collect();
            next += size;
            env = env.extend(&values);
            kept.push(env.clone());
        }
        assert_eq!(u64::from(env.len()), next);
        for ix in 0..next {
            let found = read(env.get(Ix(u32::try_from(ix).unwrap_or(u32::MAX))));
            assert_eq!(found, Some(next - 1 - ix));
        }
        assert!(
            env.get(Ix(u32::try_from(next).unwrap_or(u32::MAX)))
                .is_none()
        );
        for len in 0..=env.len() {
            let first = env.first(len);
            assert_eq!(first.len(), len);
            if let Some(last) = len.checked_sub(1) {
                assert_eq!(read(first.get(Ix(0))), Some(u64::from(last)));
            }
            if let Some(same) = kept.iter().find(|kept| kept.len() == len) {
                assert!(first.same(same));
            }
        }
    }

    #[test]
    fn a_long_environment_is_dropped_without_a_deep_stack() {
        let mut env = Env::new();
        for n in 0..200_000 {
            env = env.push(number(n));
        }
        assert_eq!(env.len(), 200_000);
        drop(env);
    }

    /// A value a million levels deep, each level holding the one below in a
    /// different kind of part: an argument of a constructor, an argument in a
    /// spine, a closure's environment, a closure's value, a computed
    /// telescope, a part of a memory value, a `match` in a spine. It is
    /// dropped on a thread whose stack holds a few thousand frames at most.
    #[test]
    fn a_deep_value_is_dropped_without_a_deep_stack() {
        let dropped = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut value = number(0);
                for n in 0..1_000_000u32 {
                    let below = value;
                    value = Value::new(match n % 8 {
                        0 => ValueKind::ctor(CtorId::new(0), few![number(1), below]),
                        1 => ValueKind::Var(Lvl(0), few![Elim::Proj(0), Elim::App(few![below])]),
                        2 => ValueKind::Lam(
                            Telescope::of_term(Env::new(), TelescopeId::new(0)),
                            Closure::Term {
                                env: Env::new().push(number(2)).push(below),
                                term: TermId::new(0),
                            },
                        ),
                        3 => ValueKind::Pi(
                            Telescope::of_term(Env::new().push(below), TelescopeId::new(0)),
                            Closure::Value {
                                first: Lvl(FIRST_PLACEHOLDER),
                                count: 0,
                                value: number(3),
                            },
                            PiClass::Computed,
                        ),
                        4 => ValueKind::TupleTy(
                            Telescope::of_made(Made {
                                binders: Vec::new(),
                                first: Lvl(FIRST_PLACEHOLDER),
                                types: vec![number(4), below],
                                some: false,
                            }),
                            None,
                        ),
                        5 => ValueKind::ValueAt(number(5), below),
                        6 => ValueKind::Global(
                            GlobalId::new(0),
                            few![Elim::Match(MatchId::new(0), Env::new().push(below))],
                            None,
                        ),
                        _ => ValueKind::Lam(
                            Telescope::of_term(Env::new(), TelescopeId::new(0)),
                            Closure::Value {
                                first: Lvl(FIRST_PLACEHOLDER),
                                count: 1,
                                value: below,
                            },
                        ),
                    });
                }
                drop(value);
            })
            .and_then(|thread| thread.join().map_err(|_| std::io::Error::other("panicked")));
        assert!(dropped.is_ok());
    }

    /// A value whose parts are shared keeps them when it is dropped.
    #[test]
    fn dropping_a_value_keeps_the_parts_still_shared() {
        let shared = Value::new(ValueKind::Tuple(few![number(7), number(8)]));
        let env = Env::new().push(shared.clone());
        let outer = Value::new(ValueKind::ctor(
            CtorId::new(0),
            few![
                shared.clone(),
                Value::new(ValueKind::Fix(FixId::new(0), env.clone(), Few::new())),
            ],
        ));
        drop(outer);
        match shared.kind() {
            ValueKind::Tuple(fields) => assert_eq!(read(fields.get(1)), Some(8)),
            _ => panic!("the shared value lost its shape"),
        }
        assert_eq!(
            read(env.get(Ix(0)).and_then(|v| match v.kind() {
                ValueKind::Tuple(fields) => fields.first(),
                _ => None,
            })),
            Some(7)
        );
    }
}
