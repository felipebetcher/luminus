//! The strict evaluator of `constant` (`lang.md` 2.15): a closed term is run
//! to its value form, as the machine would run it, and the value is written
//! back as a term.
//!
//! Evaluation in `eval.rs` is lazy: a call is glued and unfolded when someone
//! looks. That is what conversion wants, and it is wrong for running a
//! program: a `loop` of ten thousand turns would be ten thousand glued calls
//! nested in one another. Here what runs is evaluated before it is passed,
//! and a call in tail position is taken by iteration, so a loop turns in
//! place and never deepens the stack.
//!
//! **What is erased is not run and not carried.** An argument, a binding or
//! a hypothesis whose binder is erased is not evaluated at all: its variable
//! holds the term and the variables of the run the term names, and the lazy
//! evaluator makes its value only when a type, a class or the value written
//! back reads it. So the erased `fuel.below(_)` of a loop costs one small
//! cell a turn and keeps of its turn only what it names, and running it
//! could only get stuck where the program does not. The fuel of a turn is a
//! field of the fuel of the turn before, which it keeps unless the field is
//! bound apart, as below. When the lazy evaluator makes a value, it is given
//! the variables the term names and nothing else, so a value it makes holds
//! no erased chain it does not need. A type is read for its class by its
//! head first, as it is written, so that a class never runs a call that a
//! type names (`lang.md` 1.1). A `match` on a value of a type of class `ghost`
//! with one constructor, the fuel of a loop, takes that branch without
//! running its scrutinee, and each field is delayed too (`lang.md` 1.3). A
//! run first binds those fields apart from the scrutinee, so that the fuel of
//! a turn does not keep the fuel of the turn before, and runs again with each
//! field projected only where it reads one ([`Fields`]).
//! A binding whose value is a call that is no term, or the end of the cell
//! of a local, is never erased: it runs where it is written, in the order of
//! its block, as `close_checker_heap` does (rule 6 of 1.3, 2.15).
//!
//! **One step is one reduction**: a function called on its arguments, a
//! global unfolded, a `match` that takes a branch, a projection, a rule of a
//! builtin on its literals. A cell of an array that is built, read or
//! written whole is a step too, at every depth of an array of arrays
//! (`lang.md` 2.15), and so is the cell of a local made or ended. Building
//! a constructor or a tuple, binding a value, reading a variable and
//! calling a tracked function, which runs nothing, take none. Past the
//! limit the evaluation is cut short, which is a limit of the compiler and
//! not an error of the program (LUS9005). A head that stops the evaluation
//! is named: a runtime variable, an `external` with no equation, a definition
//! that may not end, a function that needs a cell.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::class::{Locals, class_of};
use crate::eval::{self, Cx, force, open_telescope, reduce_builtin};
use crate::nat;
use crate::quote::{QuoteMode, quote};
use crate::rebuild::map_children;
use crate::value::{Args, Closure, Elim, Env, Head, Lazy, Spine, UnfoldHead, Value};
use lus_term::children::{Child, children, push_children};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{
    Class, CtorId, FixId, GlobalId, IdSet, Lvl, MatchId, MetaId, Name, Origin, TelescopeId, TermId,
    TypeConId,
};
use lus_term::library::Known;
use lus_term::signature::ClassFormula;
use lus_term::signature::{Computed, GlobalKind};
use lus_term::store::{Read, Reads, TermStore};
use lus_term::term::{Binder, FixKind, PiClass, SortClass, Term, Unfold, Written};

mod memory;

/// How many steps a `constant` may take before it is cut short (`lang.md`
/// 2.15).
pub const STEP_LIMIT: u64 = 10_000_000;

/// How deep the strict evaluator nests on the machine stack: a call that is
/// not in tail position, an argument, a scrutinee. A tail call does not
/// count, so a loop of any length stays at one level.
pub const NESTING_LIMIT: u32 = 2_000;

/// The head a `constant` stopped at (`lang.md` 2.15, LUS2029).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stuck {
    /// A variable of the scope the `constant` stands in, by its level.
    Var(Lvl),
    /// An `external` function with no equation.
    Extern(GlobalId),
    /// A definition that may not end (`lang.md` 2.8).
    MayNotEnd(GlobalId),
    /// A call of an erased definition the checker reads as it is written
    /// and never runs, as `to_bytes` of `bytes.lus` (`lang.md` 3.5), where
    /// a value of it is asked.
    AsWritten(GlobalId),
    /// An `unbounded` loop.
    Unbounded(FixId),
    /// An unknown the elaborator did not solve.
    Meta(MetaId),
    /// An operation of `fixed_integers.lus` on literals that what it owes does not
    /// hold of: the result does not fit, the divisor is zero, the count is
    /// not below the width (`lang.md` 2.12). It has no value to compute. Or
    /// a function of the checker's memory whose arguments do not meet what
    /// it owes: an index past the end, a read of a place that is not full
    /// (`lang.md` 2.10, 2.15).
    Owes(GlobalId),
    /// An address of the checker's memory, or a token of it, in the value
    /// that leaves: neither has a value form (`lang.md` 2.15, LUS2035).
    Memory,
}

/// Why a strict evaluation did not give a value form.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    /// It stopped at a head.
    Stuck(Stuck),
    /// It reached a limit of the checker.
    CutShort(Limit),
    /// The core found its own data wrong.
    Core(CoreError),
}

/// The limit a strict evaluation reached (`lang.md` 2.15, section 8).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Limit {
    /// More steps than the scope allows, [`STEP_LIMIT`] for a `constant`.
    Steps,
    /// More than [`NESTING_LIMIT`] calls nested that are not in tail
    /// position.
    Calls,
    /// More cells and elements in the checker's memory than it holds.
    Cells,
    /// A term or a path nested deeper than the checker reads.
    Depth,
}

impl From<CoreError> for Stop {
    fn from(error: CoreError) -> Stop {
        match error {
            // A lazy part nested past the depth of the core is a limit of the
            // compiler too.
            // The core gives up at its budget of work, or at its depth:
            // both are the steps of the run.
            CoreError::TooDeep => Stop::CutShort(Limit::Steps),
            other => Stop::Core(other),
        }
    }
}

/// The value form a strict evaluation gave, as a term, and how many steps it
/// took.
///
/// # Invariants
///
/// `term` stands under the binders of the [`Scope`] it was made in, and
/// `steps` is at most the `limit` of that scope.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Normal {
    /// The value form, under the binders of the scope.
    pub term: TermId,
    /// How many steps the evaluation took.
    pub steps: u64,
}

/// Where a strict evaluation stands: the environment of its scope, the types
/// of the variables of that scope, and which globals may not end.
///
/// # Invariants
///
/// `types` has one entry for each variable of `env`, by level, so a variable
/// the run meets is always typed. The scope only borrows: a run never writes
/// to it, and calls `may_not_end` at most once for each global it reads.
pub struct Scope<'a, 'r> {
    /// What the variables of the scope stand for: a variable, or the value of
    /// a transparent binding.
    pub env: &'a Env<'r>,
    /// The type of each variable of the scope, by its level.
    pub types: &'a [Value<'r>],
    /// Whether a global may not end (`lang.md` 2.8).
    pub may_not_end: &'a dyn Fn(GlobalId) -> bool,
    /// How many steps it may take.
    pub limit: u64,
}

/// Runs `term` strictly in the scope to a value form, and gives it with the
/// number of steps it took (`lang.md` 2.15).
///
/// # Cost
///
/// One run: at most `scope.limit` reductions, each of which is one step, and
/// past that [`Stop::CutShort`]. Between reductions a tail call is taken by
/// iteration and the rest nests on the machine stack, at most
/// [`NESTING_LIMIT`] deep. An erased part is not run; the lazy evaluator
/// makes it once, when something reads it. The tables of the run (globals
/// run, declared types, the variables a term names, the class of a type) are
/// built empty on every call and dropped with it, so a caller that runs many
/// terms pays for each global again. Then [`Run::value_form`] walks the value
/// once, with a list of its own. The scope is cloned in constant time, since
/// an [`Env`] is shared. The store is only read.
///
/// # Invariants
///
/// Never writes to the store: the value is given back as a value, not as a
/// term. [`write_back`] writes it.
///
/// # Mirrors
///
/// `lus_kernel::strict::normalize` checks this again: the strict evaluation of
/// a const (`lang.md` 2.15).
/// `lus_kernel::strict::normalize_within` checks this again: the strict
/// evaluation of a const within a limit (`lang.md` 2.15).
///
/// # Called by
///
/// [`normalize`], `lus_elab::constant::run`,
/// `lus_backend::lower::body::Lowering::closed_form`.
pub fn evaluate<'r>(
    cx: &Cx<'r>,
    scope: &Scope<'_, 'r>,
    term: TermId,
) -> Result<(Value<'r>, u64), Stop> {
    let mut apart = Run::new(cx, scope, Fields::Apart);
    let answer = apart.evaluate(term);
    if !apart.read_apart.get() {
        return answer;
    }
    drop(apart);
    Run::new(cx, scope, Fields::Projected).evaluate(term)
}

/// Writes a value form back as a term under the binders of a scope of that
/// many variables.
///
/// A function in it is written as the term it was made from, with the value
/// of what it captures in place of each variable that reads it
/// ([`captured_in`]). Quoting it would evaluate its body over fresh
/// variables, which reads through every binding of the body and writes a
/// `match` on the call a binding held, where the program matches on a name
/// (`lang.md` 2.6, 2.7): the body is code, and it runs as it was written.
///
/// # Cost
///
/// One walk of the parts of the value that hold a function, and one
/// [`crate::quote::quote`] in `Folded` mode of each other part, so the term
/// is as large as the value. A function adds one walk of its term and one
/// written value for each path it reads of what it captures. A constructor
/// that holds a function is walked again for each of its parts, so a list
/// of functions costs the square of its length.
///
/// # Invariants
///
/// `depth` is the number of variables of the scope the value was run in.
///
/// # Called by
///
/// [`normalize`], `lus_elab::constant::settle_one`,
/// `lus_elab::constant::check_key`,
/// `lus_backend::lower::body::Lowering::closed_form`.
pub fn write_back<'r>(cx: &mut Cx<'r>, depth: Lvl, value: &Value<'r>) -> Result<TermId, Stop> {
    Ok(written(cx, depth, value, 0)?)
}

/// [`write_back`] of one value, at depth `rec` of the walk.
fn written<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    value: &Value<'r>,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    if !holds_function(value) {
        return quote(cx, depth, value, QuoteMode::Folded);
    }
    let made = match value {
        Value::Lam(closure) => Some((closure.env, Term::Lam(closure.telescope, closure.body))),
        Value::Unfold(UnfoldHead::Fix(id, made_in), _, _) => Some((*made_in, Term::Fix(*id))),
        _ => None,
    };
    if let Some((env, node)) = made {
        let term = cx.store_mut().add(node, Origin::CHECKER);
        return match captured_in(cx, depth, &env, term, next)? {
            Some(term) => Ok(term),
            None => quote(cx, depth, value, QuoteMode::Folded),
        };
    }
    match value {
        Value::Ctor(id, args, ..) => {
            let mut terms = Vec::with_capacity(args.len());
            for arg in args.iter() {
                terms.push(written(cx, depth, arg, next)?);
            }
            let base = crate::make::add_ctor(cx, *id, Origin::CHECKER);
            let range = cx.store_mut().add_terms(&terms);
            Ok(cx.store_mut().add(Term::App(base, range), Origin::CHECKER))
        }
        Value::Tuple(ty, fields) => {
            // A tuple keeps the type it was written with, as quoting it does.
            let ty = ty.get(cx, rec)?;
            let ty = quote(cx, depth, &ty, QuoteMode::Folded)?;
            let mut terms = Vec::with_capacity(fields.len());
            for field in fields.iter() {
                terms.push(written(cx, depth, field, next)?);
            }
            let range = cx.store_mut().add_terms(&terms);
            Ok(cx.store_mut().add(Term::Tuple(ty, range), Origin::CHECKER))
        }
        _ => quote(cx, depth, value, QuoteMode::Folded),
    }
}

/// Whether a value form holds a function, itself or in a field of a
/// constructor or a tuple: the parts [`written`] does not quote. The walk
/// keeps its own list, so a long list of values costs no stack.
fn holds_function(value: &Value<'_>) -> bool {
    let mut todo = vec![*value];
    while let Some(value) = todo.pop() {
        match value {
            Value::Lam(_) => return true,
            Value::Unfold(UnfoldHead::Fix(..), spine, _) if spine.is_empty() => return true,
            Value::Ctor(_, parts, ..) | Value::Tuple(_, parts) => {
                todo.extend(parts.iter().copied())
            }
            _ => {}
        }
    }
    false
}

/// The term `term`, which stands under the variables of `env`, written
/// under `depth` binders: each path it reads of a variable of `env`, the
/// variable alone or fields taken off it, is the value of that path
/// written back, and every other node is the term's own. A path is taken
/// to its value before it is written, so a field of a captured record is
/// the value the field holds: a field is read off a path, and a record
/// written out is none (`lang.md` 2.10). `None` where the term holds a
/// meta, whose scope is levels this does not move.
///
/// # Cost
///
/// One walk of `term` as a tree, and one [`written`] and one
/// [`crate::weaken::weaken`] for each path of `env` it reads: the value of
/// a path is written once and moved under the binders of each place that
/// reads it. A subterm that reads nothing of `env` is kept as the id it
/// was.
fn captured_in<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    env: &Env<'r>,
    term: TermId,
    rec: u32,
) -> Result<Option<TermId>, CoreError> {
    let mut put = Captured {
        depth,
        env: *env,
        paths: BTreeMap::new(),
        meta: false,
    };
    let term = put.term(cx, term, 0, rec)?;
    Ok((!put.meta).then_some(term))
}

/// What [`captured_in`] puts in place of the variables of a function.
struct Captured<'r> {
    /// The binders the function is written under.
    depth: Lvl,
    /// The values the function captured.
    env: Env<'r>,
    /// Each path of `env` read so far, written under `depth` binders.
    paths: BTreeMap<(u32, Vec<Step>), TermId>,
    /// Whether the term holds a meta.
    meta: bool,
}

impl<'r> Captured<'r> {
    /// `term`, standing under `inside` binders of the function's term.
    fn term(
        &mut self,
        cx: &mut Cx<'r>,
        term: TermId,
        inside: u32,
        rec: u32,
    ) -> Result<TermId, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        if let Term::Meta(_) | Term::MetaIn(..) = node {
            self.meta = true;
            return Ok(term);
        }
        if let Some((ix, path)) = path_of(cx, term)?
            && let Some(outer) = ix.checked_sub(inside)
        {
            let at = self.path(cx, outer, path, next)?;
            return crate::weaken::weaken(cx, at, self.depth, inside);
        }
        let mut one = |cx: &mut Cx<'r>, child: Child| {
            self.term(cx, child.term, inside.saturating_add(child.binders), next)
        };
        let moved = map_children(cx, node, &mut one)?;
        // The copy stands where the term it was copied from stood.
        let origin = cx.store().origin(term).unwrap_or(Origin::CHECKER);
        // The checker writes the value form of a key over its `Const` node
        // once it has run the key (`lang.md` 2.15), so the node of the
        // program is shared with no value form: this one is a copy apart,
        // and what is written over either leaves the other as it was.
        if let Term::Const(..) = node {
            return Ok(cx.store_mut().add_apart(moved.unwrap_or(node), origin));
        }
        let Some(moved) = moved else {
            return Ok(term);
        };
        Ok(cx.store_mut().add(moved, origin))
    }

    /// The value of the variable `outer` of the environment with the fields
    /// of `path` taken off it, the first first, written under `depth`
    /// binders.
    fn path(
        &mut self,
        cx: &mut Cx<'r>,
        outer: u32,
        path: Vec<Step>,
        rec: u32,
    ) -> Result<TermId, CoreError> {
        let key = (outer, path);
        if let Some(&found) = self.paths.get(&key) {
            return Ok(found);
        }
        let mut value = *self
            .env
            .lookup(lus_term::ids::Ix(outer))
            .ok_or(CoreError::BadId)?;
        for &(field, name) in &key.1 {
            value = eval::project(cx, value, field, name)?;
        }
        let at = written(cx, self.depth, &value, rec)?;
        self.paths.insert(key, at);
        Ok(at)
    }
}

/// Whether a value form holds a lambda whose body runs an action, itself
/// or in a field of a constructor or a tuple. Such a body is code that is
/// not run to write it back: run again, a binding of a call that is no term
/// is read through, and two runs of one such call are two values (`lang.md`
/// 1.3, 2.15).
///
/// # Cost
///
/// One walk of the parts of the value, and one
/// [`crate::check::action::runs_an_action`] of the body of each lambda.
///
/// # Called by
///
/// `lus_elab::constant::form_of`.
pub fn holds_acting_lambda<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    match value {
        Value::Lam(closure) => {
            let count = cx.store().telescope_len(closure.telescope);
            let level = closure.env.level();
            let fresh = (0..count).map(|step| Value::var(Lvl(level.0.saturating_add(step))));
            let env = closure.env.extend(cx.region(), fresh);
            let acts = |id: GlobalId| cx.signature().is_action(id);
            Ok(
                crate::check::action::runs_an_action(cx, &env, &acts, closure.body, next)?
                    .is_some(),
            )
        }
        Value::Ctor(_, parts, ..) | Value::Tuple(_, parts) => {
            for part in parts.iter() {
                if holds_acting_lambda(cx, part, next)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// Runs `term` strictly in the scope and writes its value form back as a
/// term under the binders of the scope (`lang.md` 2.15).
///
/// # Cost
///
/// One [`evaluate`], then one [`write_back`] of its value: the cost of the run
/// plus the size of the value form it gave.
///
/// # Called by
///
/// Only the tests: `lus_elab::constant::run`, `lus_elab::constant::settle_one`
/// and `lus_backend::lower::body::Lowering::closed_form` call [`evaluate`] and
/// [`write_back`] apart, since they keep the value in between.
pub fn normalize<'r>(cx: &mut Cx<'r>, scope: &Scope<'_, 'r>, term: TermId) -> Result<Normal, Stop> {
    let (value, steps) = evaluate(cx, scope, term)?;
    let term = write_back(cx, Lvl(scope.env.len()), &value)?;
    Ok(Normal { term, steps })
}

// ---- the variables of a run -------------------------------------------------

/// What a variable of the run stands for.
#[derive(Clone)]
enum Slot<'r> {
    /// A value: what runs, or an erased value already made.
    Ready(Value<'r>),
    /// An erased part that nothing has read yet.
    Delayed(Rc<Delayed<'r>>),
}

/// How a delayed part is made once something reads it.
#[derive(Clone, Copy)]
enum Make {
    /// The value of the term.
    Value,
    /// The proof of a hypothesis of a branch, whose type the term is: `.Reflexivity`,
    /// as the lazy evaluator gives it (`lang.md` 2.6).
    Refl,
    /// A field of the value of the term, by its number and its name: what a
    /// branch binds from an erased scrutinee it never ran.
    Field(u32, Name),
    /// The same, in a run that reads the fields of such a scrutinee apart
    /// from it ([`Fields::Apart`]): it names nothing, and a run that makes it
    /// is run again with each field projected from its scrutinee.
    Apart,
}

/// How a run binds the fields of an erased scrutinee of one constructor that
/// it never ran (`lang.md` 1.3).
///
/// The fuel of a loop is one: each turn takes it apart and gives the next
/// turn a field of it, applied. A field that names its scrutinee keeps the
/// fuel of the turn before, which keeps the one before it, so a loop of `n`
/// turns would hold `n` fuels while it runs, though nothing reads them. A
/// run first binds such fields apart, naming nothing, and only where it
/// reads one is it run again with each field projected: the value and the
/// steps are those of the second run then, and of the first otherwise,
/// which are the same whenever no field is read.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fields {
    /// Each field names nothing; making one is noted, and the run is run
    /// again.
    Apart,
    /// Each field is its scrutinee's, made when it is read.
    Projected,
}

/// An erased part, kept as the term and what it stands under. Its value is
/// made by the lazy evaluator the first time it is read, and kept.
///
/// It keeps the variables of the run its term names and no other: a part
/// delayed in one turn of a loop, the fuel of the next turn among them,
/// holds the few values it reads and not every variable of its turn, so
/// what a long run keeps of its past turns is the parts that read one
/// another and nothing beside them.
///
/// Once made, the part lets its variables go: the value holds what it needs
/// of them.
///
/// # Invariants
///
/// The term stands under `base` and then `bound` variables of the run;
/// until the part is made, `named` holds the slot of each of those the term
/// names, by its index where the term stands, in increasing order, and it is
/// empty after. A variable of the run not in `named` is not read when the
/// part is made.
struct Delayed<'r> {
    base: Env<'r>,
    bound: u32,
    named: RefCell<Vec<(u32, Slot<'r>)>>,
    term: TermId,
    make: Make,
    made: OnceCell<Value<'r>>,
}

impl<'r> Delayed<'r> {
    /// How many binders the term stands under.
    fn depth(&self) -> Lvl {
        Lvl(self.base.len().saturating_add(self.bound))
    }

    /// The slot of the variable of the run at `ix`, when the term names it.
    fn named(&self, ix: u32) -> Option<Slot<'r>> {
        let named = self.named.borrow();
        let at = named.binary_search_by_key(&ix, |(at, _)| *at).ok()?;
        named.get(at).map(|(_, slot)| slot.clone())
    }
}

// A delayed part may name one made in the turn before it, and so on as far
// back as the loop has run, so the chain is let go one part at a time rather
// than by a recursion as deep as the chain.
impl<'r> Drop for Delayed<'r> {
    fn drop(&mut self) {
        let mut stack: Vec<Rc<Delayed>> = Vec::new();
        take_delayed(self.named.get_mut(), &mut stack);
        while let Some(delayed) = stack.pop() {
            if let Ok(mut delayed) = Rc::try_unwrap(delayed) {
                take_delayed(delayed.named.get_mut(), &mut stack);
            }
        }
    }
}

/// Moves the delayed parts among `named` onto `stack`.
fn take_delayed<'r>(named: &mut Vec<(u32, Slot<'r>)>, stack: &mut Vec<Rc<Delayed<'r>>>) {
    for (_, slot) in named.drain(..) {
        if let Slot::Delayed(delayed) = slot {
            stack.push(delayed);
        }
    }
}

/// The variables of one body: those the run bound, innermost first, over the
/// environment of the closure or of the scope the body stands in.
#[derive(Clone)]
struct Vars<'r> {
    base: Env<'r>,
    top: Option<Rc<VarNode<'r>>>,
}

/// One variable the run bound.
struct VarNode<'r> {
    slot: Slot<'r>,
    /// How many variables this node and the ones under it hold.
    len: u32,
    rest: Option<Rc<VarNode<'r>>>,
}

/// What a variable holds, read without making anything.
enum Held<'a, 'r> {
    Value(&'a Value<'r>),
    Delayed(&'a Rc<Delayed<'r>>),
}

impl<'r> Vars<'r> {
    fn over(base: Env<'r>) -> Vars<'r> {
        Vars { base, top: None }
    }

    /// How many variables the run bound over the base.
    fn bound(&self) -> u32 {
        self.top.as_ref().map_or(0, |node| node.len)
    }

    /// How many binders a term read here stands under.
    fn depth(&self) -> Lvl {
        Lvl(self.base.len().saturating_add(self.bound()))
    }

    fn push(&self, slot: Slot<'r>) -> Vars<'r> {
        Vars {
            base: self.base,
            top: Some(Rc::new(VarNode {
                slot,
                len: self.bound().saturating_add(1),
                rest: self.top.clone(),
            })),
        }
    }

    /// The variables with every slot of `slots`, the first one outermost.
    fn extend(&self, slots: impl IntoIterator<Item = Slot<'r>>) -> Vars<'r> {
        let mut vars = self.clone();
        for slot in slots {
            vars = vars.push(slot);
        }
        vars
    }

    fn get(&self, ix: u32) -> Option<Held<'_, 'r>> {
        let mut node = self.top.as_deref();
        let mut left = ix;
        while let Some(here) = node {
            if left == 0 {
                return Some(match &here.slot {
                    Slot::Ready(value) => Held::Value(value),
                    Slot::Delayed(delayed) => Held::Delayed(delayed),
                });
            }
            left -= 1;
            node = here.rest.as_deref();
        }
        self.base.lookup(lus_term::ids::Ix(left)).map(Held::Value)
    }
}

// A list of variables is as long as the body that bound them, so it is let
// go one node at a time rather than by a recursion as deep as the list.
impl<'r> Drop for VarNode<'r> {
    fn drop(&mut self) {
        let mut next = self.rest.take();
        while let Some(node) = next {
            match Rc::try_unwrap(node) {
                Ok(mut node) => next = node.rest.take(),
                Err(_) => return,
            }
        }
    }
}

/// What stands in an environment the lazy evaluator is given for a variable
/// the term does not name. Nothing reads it.
fn unread<'r>() -> Value<'r> {
    Value::var(Lvl(u32::MAX))
}

// ---- the run ----------------------------------------------------------------

/// What a node in tail position leaves: a value, or a call still to make.
enum Next<'r> {
    /// The value.
    Done(Value<'r>),
    /// A call in tail position, which the caller makes by iteration.
    Call(Value<'r>, Vec<Slot<'r>>),
}

/// One strict evaluation.
struct Run<'c, 's, 'r> {
    cx: &'c Cx<'r>,
    scope: &'s Scope<'s, 'r>,
    steps: u64,
    nesting: u32,
    /// The value of each top-level name already run: a constant, and the
    /// function the body of a top-level function is (`lang.md` 2.2).
    globals: BTreeMap<GlobalId, Value<'r>>,
    /// The declared type of each global read, forced.
    types: BTreeMap<GlobalId, Value<'r>>,
    /// The variables each term names, by index at the term.
    free: BTreeMap<(TermId, Lvl), Rc<[u32]>>,
    /// The class of a binder of a type, for a type whose head says it or
    /// that names no variable.
    heads: BTreeMap<TermId, Class>,
    /// The first head in a term that may not end, if it has one (`lang.md`
    /// 2.8).
    ends: BTreeMap<TermId, Option<Stuck>>,
    /// Whether each global read is erased by its type.
    erased_globals: BTreeMap<GlobalId, bool>,
    /// The checker's memory (`lang.md` 2.15).
    memory: memory::Memory<'r>,
    /// How the fields of an erased scrutinee of one constructor are bound.
    fields: Fields,
    /// Whether a field bound apart was read: the run is then to be run
    /// again with each field projected.
    read_apart: Cell<bool>,
}

/// How many turns [`Run::whnf`] takes that are no reduction, such as seeing
/// through a solved unknown, before it gives up: none of them repeats.
const SEEING_LIMIT: u32 = 100_000;

impl<'c, 's, 'r> Run<'c, 's, 'r> {
    fn new(cx: &'c Cx<'r>, scope: &'s Scope<'s, 'r>, fields: Fields) -> Self {
        Run {
            cx,
            scope,
            steps: 0,
            nesting: 0,
            globals: BTreeMap::new(),
            types: BTreeMap::new(),
            free: BTreeMap::new(),
            heads: BTreeMap::new(),
            ends: BTreeMap::new(),
            erased_globals: BTreeMap::new(),
            memory: memory::Memory::default(),
            fields,
            read_apart: Cell::new(false),
        }
    }

    /// The run of `term` to its value form, and the steps it took.
    fn evaluate(&mut self, term: TermId) -> Result<(Value<'r>, u64), Stop> {
        let vars = Vars::over(*self.scope.env);
        let value = self.eval(&vars, term)?;
        let value = self.whnf(value)?;
        self.value_form(&value)?;
        Ok((value, self.steps))
    }

    /// Counts one reduction, and cuts the evaluation short past the limit.
    fn step(&mut self) -> Result<(), Stop> {
        self.spend(1)
    }

    /// Counts `steps` steps: a cell of an array built, read or written
    /// whole is one (`lang.md` 2.15).
    fn spend(&mut self, steps: u64) -> Result<(), Stop> {
        self.steps = self.steps.saturating_add(steps);
        if self.steps > self.scope.limit {
            return Err(Stop::CutShort(Limit::Steps));
        }
        Ok(())
    }

    // ---- what is erased ----

    /// The value of an erased term by the lazy evaluator, given the variables
    /// it names.
    fn lazy(&mut self, vars: &Vars<'r>, term: TermId) -> Result<Value<'r>, Stop> {
        let env = self.env_for(vars, term)?;
        Ok(eval::eval(self.cx, &env, term)?)
    }

    /// The environment the lazy evaluator reads `term` in: the base, and the
    /// value of every variable of the run the term names.
    fn env_for(&mut self, vars: &Vars<'r>, term: TermId) -> Result<Env<'r>, Stop> {
        if vars.top.is_none() {
            return Ok(vars.base);
        }
        let free = self.free(term, vars.depth())?;
        self.env_with(vars, &free)
    }

    /// The same, for the variables `deallocate` names.
    fn env_with(&mut self, vars: &Vars<'r>, free: &[u32]) -> Result<Env<'r>, Stop> {
        // A term that names no variable, a literal or a closed type, reads
        // nothing of them.
        if free.is_empty() {
            return Ok(vars.base);
        }
        let mut values = Vec::with_capacity(vars.bound() as usize);
        let mut node = vars.top.as_deref();
        let mut ix = 0u32;
        while let Some(here) = node {
            let value = if free.binary_search(&ix).is_ok() {
                match &here.slot {
                    Slot::Ready(value) => *value,
                    Slot::Delayed(delayed) => self.made(delayed)?,
                }
            } else {
                unread()
            };
            values.push(value);
            ix = ix.saturating_add(1);
            node = here.rest.as_deref();
        }
        Ok(vars.base.extend(self.cx.region(), values.into_iter().rev()))
    }

    /// An erased part of `term` read in `vars`, made only when something
    /// reads it. It keeps the variables of the run the term names.
    ///
    /// # Cost
    ///
    /// One lookup of the variables the term names, kept for the run, and a
    /// walk of the variables of the run down to the outermost of them.
    fn delay(&mut self, vars: &Vars<'r>, term: TermId, make: Make) -> Result<Slot<'r>, Stop> {
        let bound = vars.bound();
        let free = self.free(term, vars.depth())?;
        let mut named = Vec::new();
        let mut node = vars.top.as_deref();
        let mut ix = 0u32;
        for &wanted in free.iter().take_while(|&&at| at < bound) {
            while let Some(here) = node {
                if ix == wanted {
                    named.push((ix, here.slot.clone()));
                    break;
                }
                ix = ix.saturating_add(1);
                node = here.rest.as_deref();
            }
        }
        Ok(Slot::Delayed(Rc::new(Delayed {
            base: vars.base,
            bound,
            named: RefCell::new(named),
            term,
            make,
            made: OnceCell::new(),
        })))
    }

    /// The value of a delayed part, made now if nothing made it before. What
    /// it names that is delayed too is made first, oldest first, with a list
    /// of its own: a chain of them is as long as a loop.
    fn made(&mut self, delayed: &Rc<Delayed<'r>>) -> Result<Value<'r>, Stop> {
        if let Some(value) = delayed.made.get() {
            return Ok(*value);
        }
        let mut todo = vec![Rc::clone(delayed)];
        while let Some(next) = todo.last().cloned() {
            if next.made.get().is_some() {
                todo.pop();
                continue;
            }
            if let Make::Apart = next.make {
                self.read_apart.set(true);
                return Err(Stop::Core(CoreError::Malformed));
            }
            let free = self.free(next.term, next.depth())?;
            let before = todo.len();
            for &ix in free.iter() {
                if let Some(Slot::Delayed(earlier)) = next.named(ix)
                    && earlier.made.get().is_none()
                {
                    todo.push(earlier);
                }
            }
            if todo.len() > before {
                continue;
            }
            let env = self.env_of(&next)?;
            let value = eval::eval(self.cx, &env, next.term)?;
            let value = match next.make {
                Make::Apart => return Err(Stop::Core(CoreError::Malformed)),
                Make::Value => value,
                Make::Refl => eval::refl_of(self.cx, &value, 0)?.ok_or(CoreError::Malformed)?,
                Make::Field(field, name) => eval::project(self.cx, value, field, name)?,
            };
            // Nothing set it in between: this is the only place that sets it.
            let _ = next.made.set(value);
            // The value holds what it needs of what the part named.
            next.named.borrow_mut().clear();
            todo.pop();
        }
        Ok(delayed.made.get().cloned().ok_or(CoreError::Malformed)?)
    }

    /// The environment the lazy evaluator reads the term of a delayed part
    /// in: its base, and the value of every variable of the run the term
    /// names, made already.
    fn env_of(&mut self, delayed: &Delayed<'r>) -> Result<Env<'r>, Stop> {
        let named = delayed.named.borrow().clone();
        // The term stands under the variables of the run, named or not, so
        // each has its place, even where the term reads only the base.
        let mut values = vec![unread(); delayed.bound as usize];
        for (ix, slot) in named {
            let value = match slot {
                Slot::Ready(value) => value,
                Slot::Delayed(earlier) => self.made(&earlier)?,
            };
            if let Some(place) = values.get_mut(ix as usize) {
                *place = value;
            }
        }
        Ok(delayed
            .base
            .extend(self.cx.region(), values.into_iter().rev()))
    }

    /// The value of every slot, a delayed one made now: what a constructor,
    /// a type former or a rule of a builtin is given.
    fn values(&mut self, slots: &[Slot<'r>]) -> Result<Args<'r>, Stop> {
        let mut values = Vec::with_capacity(slots.len());
        for slot in slots {
            values.push(match slot {
                Slot::Ready(value) => *value,
                Slot::Delayed(delayed) => self.made(delayed)?,
            });
        }
        Ok(self.cx.region().run(values))
    }

    /// The variables `term` names, by their index where the term stands,
    /// under `depth` binders, in order.
    fn free(&mut self, term: TermId, depth: Lvl) -> Result<Rc<[u32]>, Stop> {
        if let Some(found) = self.free.get(&(term, depth)) {
            return Ok(Rc::clone(found));
        }
        let found: Rc<[u32]> = free_variables(self.cx, vec![(term, 0)], depth)?
            .into_iter()
            .collect();
        self.free.insert((term, depth), Rc::clone(&found));
        Ok(found)
    }

    /// True when a binder with this mark, whose type is the term `ty` read
    /// in `vars`, is erased: written `ghost`, or of a type of class `ghost` (`lang.md`
    /// 1.1). A class that is not known runs.
    fn erased(&mut self, written: Written, ty: TermId, vars: &Vars<'r>) -> Result<bool, Stop> {
        if written == Written::Ghost {
            return Ok(true);
        }
        if let Some(class) = self.class_by_head(ty)? {
            return Ok(!class.in_program());
        }
        let ty = self.lazy(vars, ty)?;
        self.erased_value(&ty)
    }

    /// True when a binder that is not in the program holds a token: it is
    /// written `tracked`, or its type is of class `tracked` (`lang.md` 1.1).
    /// What gives a token may write, so it runs where it is written, in the
    /// order of its block (`lang.md` 2.15); only what is of class `ghost` waits
    /// to be read.
    fn token(&mut self, written: Written, ty: TermId, vars: &Vars<'r>) -> Result<bool, Stop> {
        match written {
            Written::Tracked => Ok(true),
            Written::Ghost => Ok(false),
            Written::Once | Written::None => {
                if let Some(class) = self.class_by_head(ty)? {
                    return Ok(class == Class::Tracked);
                }
                let ty = self.lazy(vars, ty)?;
                let class = class_of(self.cx, Locals::Types(self.scope.types), &ty)?;
                Ok(class.counts_as() == Class::Tracked)
            }
        }
    }

    /// True when a binder is neither in the program nor a token: nothing of
    /// it runs.
    fn waits(&mut self, written: Written, ty: TermId, vars: &Vars<'r>) -> Result<bool, Stop> {
        Ok(self.erased(written, ty, vars)? && !self.token(written, ty, vars)?)
    }

    /// True when `term` is a call of an action, a call that is no term: it
    /// runs where it is written, whatever its binder (rule 6 of `lang.md`
    /// 1.3, 2.15).
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::strict::cells::Machine::acts` checks this again: a call
    /// that is no term runs where it is written (`lang.md` 1.3).
    fn acts(&self, term: TermId) -> bool {
        let store = self.cx.store();
        let Some(Term::App(fun, _)) = store.term(term) else {
            return false;
        };
        matches!(store.term(fun), Some(Term::Global(id, ..)) if self.cx.signature().is_action(id))
    }

    /// True when a value of the type `ty` is erased.
    fn erased_value(&self, ty: &Value<'r>) -> Result<bool, Stop> {
        let class = class_of(self.cx, Locals::Types(self.scope.types), ty)?;
        Ok(!class.counts_as().in_program())
    }

    /// True when a global of the type `ty` is erased, kept for each global:
    /// its type is of class `ghost`, or it is a ghost constant, written `ghost T`
    /// (`lang.md` 1.2).
    fn erased_global(&mut self, id: GlobalId, ty: &Value<'r>) -> Result<bool, Stop> {
        if let Some(&erased) = self.erased_globals.get(&id) {
            return Ok(erased);
        }
        let locals = Locals::closed_in(self.cx);
        let erased = self.cx.signature().is_ghost(id)
            || !class_of(self.cx, locals, ty)?.counts_as().in_program();
        self.erased_globals.insert(id, erased);
        Ok(erased)
    }

    /// The class of a binder of the type `ty`, when the type as it is
    /// written says it: a sort, a former whose class is written, a function
    /// type written `ghost` or `tracked`, a tuple type with a class written or
    /// whose fields say it, a global alone, or a type that names no
    /// variable. Anything else is `None` and is evaluated. The answer is the one `class_of` gives, as it counts: a
    /// class read off the head does not look at the arguments. Of a class
    /// that runs only that it runs is read, and `Many` stands for it, since
    /// what runs is neither erased nor a token.
    fn class_by_head(&mut self, ty: TermId) -> Result<Option<Class>, Stop> {
        if let Some(&known) = self.heads.get(&ty) {
            return Ok(Some(known));
        }
        let mut found = self.class_by_head_at(ty, &mut Vec::new(), 0)?;
        // A type that names no variable is the same value wherever it is
        // read, and so is its class: `FixedInteger(Unsigned, Bits64)`, whose head
        // is a `match` on the width, is read once.
        // A meta names its scope, which no depth reaches here, so a type
        // with one is never read as closed.
        if found.is_none() && self.free(ty, Lvl(u32::MAX))?.is_empty() {
            let value = eval::eval(self.cx, &Env::empty(), ty)?;
            found = Some(class_of(self.cx, Locals::closed_in(self.cx), &value)?.counts_as());
        }
        // No other answer is kept: the formula of a former is kept by the
        // signature the first time a class asks for it, and then the head
        // says it.
        if let Some(known) = found {
            self.heads.insert(ty, known);
        }
        Ok(found)
    }

    /// The same under the globals whose bodies the reading is in: one met
    /// again is a type that holds itself, whose class its head does not say.
    fn class_by_head_at(
        &mut self,
        ty: TermId,
        within: &mut Vec<GlobalId>,
        rec: u32,
    ) -> Result<Option<Class>, Stop> {
        if rec >= MAX_DEPTH {
            return Err(Stop::CutShort(Limit::Depth));
        }
        let store = self.cx.store();
        let node = store.term(ty).ok_or(CoreError::BadId)?;
        let signature = self.cx.signature();
        // A former's class is written, or it is a formula over its arguments
        // that may be the same at every instance.
        let former = |id: TypeConId| -> Result<Option<Class>, Stop> {
            let decl = signature.type_con(id).ok_or(CoreError::BadId)?;
            Ok(match (decl.class, signature.class_formula(id)) {
                (Some(class), _) | (None, Some(&ClassFormula::Constant(class))) => Some(class),
                _ => None,
            })
        };
        match node {
            Term::Sort(..) => Ok(Some(Class::Zero)),
            Term::TypeCon(id, ..) => former(id),
            Term::App(head, args) => match store.term(head) {
                Some(Term::TypeCon(id, ..)) => former(id),
                // A function that gives a type, `NaturalLess`, has the class of the
                // type its body gives when that body's head says it, whatever
                // the arguments. One that does not reduce, as `FixedInteger`, has
                // the class of the sort its type ends in.
                Some(Term::Global(id, ..)) => {
                    let decl = signature.global(id).ok_or(CoreError::BadId)?;
                    // A sort `ghost Type` or `free Type` holds types of that class
                    // only, and the body was checked against it (rule 2 of
                    // `lang.md` 1.3): a call has that class whatever it
                    // computes to. `Filled` of a closed array is a tuple as
                    // deep as the array, and is never read.
                    if let Some(class @ (Class::Zero | Class::Many)) =
                        declared_sort(store, decl.ty, args.len())
                    {
                        return Ok(Some(class));
                    }
                    let reduces = decl.kind == GlobalKind::Def
                        && decl.unfold == Unfold::Transparent
                        && !(self.scope.may_not_end)(id);
                    match decl.body().map(|body| store.term(body)) {
                        Some(Some(Term::Lam(_, inner))) if reduces => {
                            if within.contains(&id) {
                                return Ok(None);
                            }
                            within.push(id);
                            let found = self.class_by_head_at(inner, within, rec.saturating_add(1));
                            within.pop();
                            found
                        }
                        _ if reduces => Ok(None),
                        _ => Ok(declared_sort(store, decl.ty, args.len())),
                    }
                }
                _ => Ok(None),
            },
            // A `match` has the class its branches share, whichever one it
            // takes: `FixedInteger(sign, width)` is a word of some width.
            Term::Match(id) => {
                let data = store.match_data(id).ok_or(CoreError::BadId)?;
                let bodies: Vec<TermId> = store
                    .branches(data.branches)
                    .iter()
                    .map(|branch| branch.body)
                    .chain(data.default)
                    .collect();
                let mut shared = None;
                for body in bodies {
                    let Some(class) = self.class_by_head_at(body, within, rec.saturating_add(1))?
                    else {
                        return Ok(None);
                    };
                    let class = match class.in_program() {
                        true => Class::Many,
                        false => class,
                    };
                    if shared.is_some_and(|before| before != class) {
                        return Ok(None);
                    }
                    shared = Some(class);
                }
                Ok(shared)
            }
            Term::Pi(_, _, PiClass::Zero) => Ok(Some(Class::Zero)),
            Term::Pi(_, _, PiClass::Tracked) => Ok(Some(Class::Tracked)),
            Term::TupleTy(_, Some(class)) => Ok(Some(class)),
            Term::TupleTy(telescope, None) => {
                let binders = store.telescope(telescope).ok_or(CoreError::BadId)?.to_vec();
                // The class of a tuple type is the largest of its fields, so
                // one field that runs decides it whatever the others are, and
                // of fields that do not run one that is a token does.
                let mut unknown = false;
                let mut class = Class::Zero;
                for binder in binders {
                    let field = match binder.written {
                        Written::Ghost => Some(Class::Zero),
                        Written::Tracked => Some(Class::Tracked),
                        Written::Once => Some(Class::One),
                        Written::None => {
                            self.class_by_head_at(binder.ty, within, rec.saturating_add(1))?
                        }
                    };
                    match field {
                        Some(found) if found.in_program() => return Ok(Some(Class::Many)),
                        Some(Class::Tracked) => class = Class::Tracked,
                        Some(_) => {}
                        None => unknown = true,
                    }
                }
                Ok(if unknown { None } else { Some(class) })
            }
            // A global is closed, so its class is the same wherever it is
            // written.
            Term::Global(..) => {
                let value = eval::eval(self.cx, &Env::empty(), ty)?;
                let class = class_of(self.cx, Locals::closed_in(self.cx), &value)?;
                Ok(Some(class.counts_as()))
            }
            _ => Ok(None),
        }
    }

    /// The first head in `term` that may not end, in the order its parts are
    /// written: a mention of a definition that may not end, or an
    /// `unbounded` loop (`lang.md` 2.8: a mention is enough).
    fn never_ends(&mut self, term: TermId) -> Result<Option<Stuck>, Stop> {
        if let Some(&known) = self.ends.get(&term) {
            return Ok(known);
        }
        let mut todo = vec![term];
        let mut seen = BTreeSet::new();
        let mut parts = Parts::default();
        let mut found = None;
        while let Some(at) = todo.pop() {
            if !seen.insert(at) {
                continue;
            }
            match self.cx.store().term(at).ok_or(CoreError::BadId)? {
                Term::Global(id, ..) if self.may_not_end(id)? => {
                    found = Some(Stuck::MayNotEnd(id));
                    break;
                }
                Term::Fix(id)
                    if self.cx.store().fix_data(id).ok_or(CoreError::BadId)?.unfold
                        == Unfold::Opaque =>
                {
                    found = Some(Stuck::Unbounded(id));
                    break;
                }
                _ => {}
            }
            parts.clear();
            parts.of_term(self.cx, at)?;
            // The first part written is taken up first.
            todo.extend(parts.terms.iter().rev().map(|child| child.term));
        }
        self.ends.insert(term, found);
        Ok(found)
    }

    /// True when a global is a definition that may not end (`lang.md` 2.8):
    /// the table says so, or it is opaque.
    fn may_not_end(&self, id: GlobalId) -> Result<bool, Stop> {
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        Ok(decl.unfold == Unfold::Opaque || (self.scope.may_not_end)(id))
    }

    // ---- what runs ----

    /// The value of a term, with every call in tail position taken by
    /// iteration.
    fn eval(&mut self, vars: &Vars<'r>, term: TermId) -> Result<Value<'r>, Stop> {
        if self.nesting >= NESTING_LIMIT {
            return Err(Stop::CutShort(Limit::Calls));
        }
        self.nesting = self.nesting.saturating_add(1);
        let answer = self.eval_nested(vars, term);
        self.nesting = self.nesting.saturating_sub(1);
        answer
    }

    fn eval_nested(&mut self, vars: &Vars<'r>, term: TermId) -> Result<Value<'r>, Stop> {
        let mut next = self.eval_tail(vars.clone(), term)?;
        loop {
            match next {
                Next::Done(value) => return Ok(value),
                Next::Call(fun, args) => next = self.apply_tail(fun, args)?,
            }
        }
    }

    /// The value of a term in tail position. A `Let` body and a branch are in
    /// tail position too, so they are taken here by iteration.
    fn eval_tail(&mut self, vars: Vars<'r>, term: TermId) -> Result<Next<'r>, Stop> {
        let mut vars = vars;
        let mut term = term;
        loop {
            let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
            match node {
                Term::Var(ix) => {
                    let value = match vars.get(ix.0) {
                        Some(Held::Value(value)) => *value,
                        // An erased variable read where something runs: its
                        // value is made now.
                        Some(Held::Delayed(delayed)) => {
                            let delayed = Rc::clone(delayed);
                            self.made(&delayed)?
                        }
                        None => return Err(Stop::Core(CoreError::BadId)),
                    };
                    return Ok(Next::Done(value));
                }
                Term::Global(id, ..) => return Ok(Next::Done(self.global(id)?)),
                // A cast runs as its value: nothing of it is in the program
                // (`lang.md` 1.5).
                Term::Cast(parts) => {
                    let data = self.cx.store().cast(parts).ok_or(CoreError::BadId)?;
                    term = data.value;
                }
                Term::App(fun, args) => {
                    let head = self.eval(&vars, fun)?;
                    let head = self.whnf(head)?;
                    let terms = self.cx.store().terms(args).to_vec();
                    let slots = self.arguments(&vars, &head, &terms)?;
                    return Ok(Next::Call(head, slots));
                }
                Term::Let(id) => {
                    let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
                    self.end_of_let(&vars, data.value)?;
                    let slot = if let Some(cell) = self.cell_of_let(&vars, data.value, data.ty)? {
                        cell
                    } else if !self.acts(data.value) && self.waits(data.written, data.ty, &vars)? {
                        // A call that is no term runs where it is written,
                        // whatever it gives (`lang.md` 2.15), so it is never
                        // erased. A binding whose value may not end runs where
                        // it is written, whatever its class, so it is not
                        // erased, and what reaches it is stuck there
                        // (`lang.md` 2.8).
                        if let Some(stuck) = self.never_ends(data.value)? {
                            return Err(Stop::Stuck(stuck));
                        }
                        self.delay(&vars, data.value, Make::Value)?
                    } else {
                        let value = self.eval(&vars, data.value)?;
                        Slot::Ready(self.whnf(value)?)
                    };
                    vars = vars.push(slot);
                    term = data.body;
                }
                Term::Tuple(ty, fields) => {
                    let ty_value = self.lazy(&vars, ty)?;
                    let terms = self.cx.store().terms(fields).to_vec();
                    let values = self.tuple_fields(&vars, &ty_value, &terms)?;
                    return Ok(Next::Done(Value::Tuple(Lazy::ready(self.cx.region(), ty_value), values)));
                }
                Term::Proj(base, field, name) => {
                    let value = self.eval(&vars, base)?;
                    let value = self.whnf(value)?;
                    return Ok(Next::Done(self.project(value, field, name)?));
                }
                Term::Match(id) => {
                    let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
                    if let Some(ctor) = self.erased_only_ctor(data.type_con)? {
                        let (body_vars, body) = self.erased_branch(&vars, id, ctor)?;
                        vars = body_vars;
                        term = body;
                        continue;
                    }
                    let scrutinee = self.eval(&vars, data.scrutinee)?;
                    let scrutinee = self.whnf(scrutinee)?;
                    let (body_vars, body) = self.branch(&vars, id, scrutinee)?;
                    vars = body_vars;
                    term = body;
                }
                Term::Fix(id) => {
                    let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                    let value = self.lazy(&vars, term)?;
                    // A loop of no state is called where it is written
                    // (`lang.md` 2.14); a function waits for its call.
                    let stateless = data.kind == FixKind::Loop
                        && self.cx.store().telescope_len(data.telescope) == 0;
                    if !stateless {
                        return Ok(Next::Done(value));
                    }
                    if data.unfold == Unfold::Opaque {
                        return Err(Stop::Stuck(Stuck::Unbounded(id)));
                    }
                    self.step()?;
                    vars = vars.push(Slot::Ready(value));
                    term = data.body;
                }
                // `[a, b]` and `[e; n]` that run: the list of their elements,
                // each one run (`lang.md` 2.10 and 2.11).
                Term::List(elem, items) => {
                    return Ok(Next::Done(self.list_term(&vars, elem, items)?));
                }
                Term::Repeat(elem, item, count) => {
                    return Ok(Next::Done(self.repeat_term(&vars, term, [elem, item, count])?));
                }
                // What is left is a type, a literal, a function, a constructor
                // alone or a proof: the lazy evaluator's value is the value.
                Term::Ctor(..)
                | Term::TypeCon(..)
                | Term::Meta(_)
                | Term::MetaIn(..)
                | Term::Sort(..)
                | Term::Pi(..)
                | Term::Lam(..)
                | Term::TupleTy(..)
                | Term::Nat(_)
                | Term::Integer(..)
                | Term::Str(_)
                | Term::Decided(_)
                | Term::Ap(_)
                // An array type and a built-in form of memory evaluate as
                // erased evaluation has them. A `constant` is its value form.
                | Term::Array(..)
                | Term::Form(_)
                | Term::Const(..) => return Ok(Next::Done(self.lazy(&vars, term)?)),
            }
        }
    }

    /// The cell of a local with an address, when the value of a binding is
    /// one: it is made in the checker's memory (`lang.md` 2.10 and 2.15).
    /// It is apart from [`Run::eval_tail`] so that the frame of that one
    /// stays small.
    #[inline(never)]
    fn cell_of_let(
        &mut self,
        vars: &Vars<'r>,
        value: TermId,
        ty: TermId,
    ) -> Result<Option<Slot<'r>>, Stop> {
        let Some(Term::Form(form)) = self.cx.store().term(value) else {
            return Ok(None);
        };
        let Some(lus_term::term::Form::Cell(cell)) = self.cx.store().form(form) else {
            return Ok(None);
        };
        let cell = self.lazy(vars, cell)?;
        let env = self.env_for(vars, ty)?;
        Ok(Some(Slot::Ready(self.new_cell(env, cell, ty)?)))
    }

    /// The end of the cell of a local, when the value of a binding is one:
    /// the cell leaves the checker's memory (`lang.md` 2.10 and 2.15), a
    /// step, as its making is. It runs whatever the binder. The binding
    /// itself is taken as any other.
    #[inline(never)]
    fn end_of_let(&mut self, vars: &Vars<'r>, value: TermId) -> Result<(), Stop> {
        let Some(Term::Form(form)) = self.cx.store().term(value) else {
            return Ok(());
        };
        let Some(lus_term::term::Form::End(frame, _)) = self.cx.store().form(form) else {
            return Ok(());
        };
        self.step()?;
        // The frame mark is read, not run: its reading is no step of its
        // own.
        let frame = self.lazy(vars, frame)?;
        let frame = self.whnf(frame)?;
        self.end_frame(&frame)
    }

    /// `[a, b]` that runs: the list of its elements, each one run.
    #[inline(never)]
    fn list_term(
        &mut self,
        vars: &Vars<'r>,
        elem: TermId,
        items: lus_term::term::Range<TermId>,
    ) -> Result<Value<'r>, Stop> {
        let elem = self.lazy(vars, elem)?;
        let terms = self.cx.store().terms(items).to_vec();
        let mut values = Vec::with_capacity(terms.len());
        for term in terms {
            let value = self.eval(vars, term)?;
            values.push(self.whnf(value)?);
        }
        // Each cell built is a step (`lang.md` 2.15).
        self.spend(u64::try_from(values.len()).map_err(|_| Stop::CutShort(Limit::Steps))?)?;
        self.list_of(elem, values)
    }

    /// `[e; n]` that runs, by its element type, its element and its count:
    /// the list of `n` times the value of `e`. A count that is no number is
    /// left as the lazy evaluator has it.
    #[inline(never)]
    fn repeat_term(
        &mut self,
        vars: &Vars<'r>,
        term: TermId,
        parts: [TermId; 3],
    ) -> Result<Value<'r>, Stop> {
        let [elem, item, count] = parts;
        let elem = self.lazy(vars, elem)?;
        let count = self.lazy(vars, count)?;
        let Some(count) = eval::number_of(self.cx, count, 0)? else {
            return self.lazy(vars, term);
        };
        let count = usize::try_from(count).map_err(|_| Stop::CutShort(Limit::Cells))?;
        let item = self.eval(vars, item)?;
        let item = self.whnf(item)?;
        self.repeated(elem, item, count)
    }

    /// The declared type of a global, forced.
    fn global_type(&mut self, id: GlobalId) -> Result<Value<'r>, Stop> {
        if let Some(ty) = self.types.get(&id) {
            return Ok(*ty);
        }
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let ty = force(self.cx, eval::eval(self.cx, &Env::empty(), decl.ty)?)?;
        self.types.insert(id, ty);
        Ok(ty)
    }

    /// A top-level name: a function stands for itself and is called by
    /// [`Run::apply_tail`]; a constant is its value, run once, and each
    /// mention of it is a step, the unfolding of a global.
    fn global(&mut self, id: GlobalId) -> Result<Value<'r>, Stop> {
        if let Some(value) = self.globals.get(&id).cloned()
            && !matches!(self.global_type(id)?, Value::Pi(..))
        {
            self.step()?;
            return Ok(value);
        }
        let decl = *self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let name = Value::Rigid(
            Head::Global(
                id,
                crate::make::levels(self.cx, crate::make::Owner::Global(id)),
            ),
            Spine::new(),
        );
        let ty = self.global_type(id)?;
        if matches!(ty, Value::Pi(..)) {
            return Ok(name);
        }
        let Some(body) = decl.body() else {
            // A declared value: a symbol, or a ghost. Either is its name.
            return Ok(name);
        };
        if self.may_not_end(id)? {
            return Err(Stop::Stuck(Stuck::MayNotEnd(id)));
        }
        self.step()?;
        let value = if self.erased_global(id, &ty)? {
            // A ghost or a type is the checker's, and never runs.
            eval::eval(self.cx, &Env::empty(), body)?
        } else {
            let value = self.eval(&Vars::over(Env::empty()), body)?;
            self.whnf(value)?
        };
        self.globals.insert(id, value);
        Ok(value)
    }

    /// The arguments of a call, each taken as its binder asks: evaluated when
    /// it runs, and delayed when it is erased. An erased argument of a
    /// constructor or a type former is made now, since the value holds it.
    fn arguments(
        &mut self,
        vars: &Vars<'r>,
        head: &Value<'r>,
        terms: &[TermId],
    ) -> Result<Vec<Slot<'r>>, Stop> {
        let (binder_env, binders, lazy_first, delay) = self.binders_of(head)?;
        let mut binder_vars = Vars::over(binder_env);
        let mut slots = Vec::with_capacity(terms.len());
        for (at, &term) in terms.iter().enumerate() {
            let erased = match at.checked_sub(lazy_first) {
                None => true,
                Some(place) => match binders.get(place) {
                    Some(binder) => self.waits(binder.written, binder.ty, &binder_vars)?,
                    None => false,
                },
            };
            let slot = if !erased {
                let value = self.eval(vars, term)?;
                Slot::Ready(self.whnf(value)?)
            } else if delay {
                self.delay(vars, term, Make::Value)?
            } else {
                Slot::Ready(self.lazy(vars, term)?)
            };
            // A constructor's fields stand under the parameters of its type,
            // so every argument goes into the variables of the binders.
            binder_vars = binder_vars.push(slot.clone());
            slots.push(slot);
        }
        Ok(slots)
    }

    /// The binders a callee takes, the environment their types are read in,
    /// how many arguments before them are erased whatever they are (the
    /// parameters of a constructor's type), and whether an erased argument is
    /// delayed. A callee whose binders cannot be read takes every argument
    /// strictly.
    fn binders_of(
        &mut self,
        head: &Value<'r>,
    ) -> Result<(Env<'r>, Vec<Binder>, usize, bool), Stop> {
        let store = self.cx.store();
        let telescope = |id| -> Result<Vec<Binder>, Stop> {
            Ok(store.telescope(id).ok_or(CoreError::BadId)?.to_vec())
        };
        match head {
            Value::Lam(closure) => Ok((closure.env, telescope(closure.telescope)?, 0, true)),
            Value::Unfold(UnfoldHead::Fix(id, made_in), spine, _) if spine.is_empty() => {
                let data = store.fix_data(*id).ok_or(CoreError::BadId)?;
                Ok((*made_in, telescope(data.telescope)?, 0, true))
            }
            Value::Rigid(Head::Global(id, ..), spine) if spine.is_empty() => {
                match self.global_type(*id)? {
                    Value::Pi(closure, _) => {
                        Ok((closure.env, telescope(closure.telescope)?, 0, true))
                    }
                    _ => Ok((Env::empty(), Vec::new(), 0, true)),
                }
            }
            Value::Ctor(id, held, levels) if held.is_empty() => {
                let decl = self.cx.signature().ctor(*id).ok_or(CoreError::BadId)?;
                let owner = self
                    .cx
                    .signature()
                    .type_con(decl.type_con)
                    .ok_or(CoreError::BadId)?;
                let params = store.telescope_len(owner.own_params) as usize;
                // The fields stand under the parameters, which are types and
                // are read lazily; the binder environment is filled as the
                // arguments come, so it starts from the parameters' values.
                Ok((
                    crate::eval::former_env(self.cx, decl.type_con, *levels),
                    telescope(decl.own_fields)?,
                    params,
                    false,
                ))
            }
            // A type former's arguments are types.
            Value::TypeCon(..) => Ok((Env::empty(), Vec::new(), usize::MAX, false)),
            _ => Ok((Env::empty(), Vec::new(), 0, false)),
        }
    }

    /// The fields of a tuple, each evaluated as the tuple type asks. An
    /// erased field is made now: the tuple holds it.
    fn tuple_fields(
        &mut self,
        vars: &Vars<'r>,
        ty: &Value<'r>,
        terms: &[TermId],
    ) -> Result<Args<'r>, Stop> {
        let (binder_env, binders) = match force(self.cx, *ty)? {
            Value::TupleTy(closure, _) => (
                closure.env,
                self.cx
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec(),
            ),
            _ => (Env::empty(), Vec::new()),
        };
        let mut binder_vars = Vars::over(binder_env);
        let mut values = Vec::with_capacity(terms.len());
        for (at, &term) in terms.iter().enumerate() {
            let erased = match binders.get(at) {
                Some(binder) => self.waits(binder.written, binder.ty, &binder_vars)?,
                None => false,
            };
            let value = if erased {
                self.lazy(vars, term)?
            } else {
                let value = self.eval(vars, term)?;
                self.whnf(value)?
            };
            binder_vars = binder_vars.push(Slot::Ready(value));
            values.push(value);
        }
        Ok(self.cx.region().run(values))
    }

    /// A call in tail position.
    fn apply_tail(&mut self, fun: Value<'r>, args: Vec<Slot<'r>>) -> Result<Next<'r>, Stop> {
        match fun {
            Value::Lam(closure) => self.enter(&closure, args),
            Value::Unfold(UnfoldHead::Fix(id, made_in), spine, work) if spine.is_empty() => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                if self.cx.store().telescope_len(data.telescope) as usize != args.len() {
                    return Err(Stop::Core(CoreError::Arity));
                }
                self.step()?;
                let itself = Value::Unfold(UnfoldHead::Fix(id, made_in), spine, work);
                let vars = Vars::over(made_in).extend(args).push(Slot::Ready(itself));
                self.eval_tail(vars, data.body)
            }
            Value::Rigid(Head::Global(id, ..), spine) if spine.is_empty() => {
                self.call_global(id, args)
            }
            Value::Rigid(Head::Fix(id, _), _) => Err(Stop::Stuck(Stuck::Unbounded(id))),
            Value::Ctor(..) | Value::TypeCon(..) | Value::Rigid(Head::Decided(_), _) => {
                let values = self.values(&args)?;
                Ok(Next::Done(eval::apply(self.cx, fun, values)?))
            }
            other => {
                let other = self.whnf(other)?;
                match other {
                    Value::Lam(_) | Value::Unfold(UnfoldHead::Fix(..), _, _) => {
                        self.apply_tail(other, args)
                    }
                    Value::Rigid(Head::Global(..), ref spine) if spine.is_empty() => {
                        self.apply_tail(other, args)
                    }
                    stuck => Err(Stop::Stuck(self.stuck_at(&stuck)?)),
                }
            }
        }
    }

    /// The body of a lambda under its arguments.
    fn enter(&mut self, closure: &Closure<'r>, args: Vec<Slot<'r>>) -> Result<Next<'r>, Stop> {
        if self.cx.store().telescope_len(closure.telescope) as usize != args.len() {
            return Err(Stop::Core(CoreError::Arity));
        }
        self.step()?;
        let vars = Vars::over(closure.env).extend(args);
        self.eval_tail(vars, closure.body)
    }

    /// True for a global a rule of `lang.md` 2.11 or 2.15 computes on its
    /// literals.
    fn has_rule(&self, id: GlobalId) -> bool {
        let builtins = self.cx.signature().builtins();
        builtins.computed(id).is_some()
            || [
                builtins.global(Known::PreludeNaturalSum),
                builtins.global(Known::PreludeTruncatedDifference),
                builtins.global(Known::PreludeHalf),
                builtins.global(Known::BytesValue),
            ]
            .contains(&Some(id))
    }

    /// True for `splat` and `insert` of `simd.lus`, which give a vector
    /// literal on closed keys and literals (`lang.md` 2.15).
    fn builds_vector(&self, id: GlobalId) -> bool {
        let builtins = self.cx.signature().builtins();
        [
            builtins.global(Known::SimdSplat),
            builtins.global(Known::SimdInsert),
        ]
        .contains(&Some(id))
    }

    /// How many keys an extern of `fixed_integers.lus` that computes takes before
    /// its operands (`lang.md` 2.11): the sign and the width of an operation,
    /// of a wrapping form and of a checked form, and those of the source and
    /// of the target of a conversion. Zero for any other global.
    fn keys_of_rule(&self, id: GlobalId) -> usize {
        let builtins = self.cx.signature().builtins();
        builtins.computed(id).map_or(0, Computed::keys)
    }

    /// A call of a top-level function: a rule of `lang.md` 2.11 or 2.15 when
    /// one fires, the body when there is one that may be run, and stuck
    /// otherwise.
    fn call_global(&mut self, id: GlobalId, args: Vec<Slot<'r>>) -> Result<Next<'r>, Stop> {
        if let Some(op) = self.memory_op(id) {
            return self.run_memory(op, id, args);
        }
        if let Some(view) = self.view_of(id, &args)? {
            return Ok(Next::Done(view));
        }
        if let Some(byte) = self.byte_of(id, &args)? {
            return Ok(Next::Done(byte));
        }
        if let Some(value) = self.checker_heap(id)? {
            return Ok(Next::Done(value));
        }
        if self.has_rule(id) {
            // A rule reads the literals it computes on and never a proof
            // among the arguments, so an erased argument is not made for it:
            // the proof a `-` is given names every variable in scope, the
            // fuel of a loop among them.
            // The keys are erased and are read all the same: the type of
            // the result, and what the operation gives, depend on them
            // (`lang.md` 2.11).
            let keys = self.keys_of_rule(id);
            let mut values = Vec::with_capacity(args.len());
            for (at, slot) in args.iter().enumerate() {
                values.push(match slot {
                    Slot::Ready(value) => *value,
                    Slot::Delayed(delayed) if at < keys => self.made(delayed)?,
                    Slot::Delayed(_) => unread(),
                });
            }
            let values = self.cx.region().run(values);
            if let Some(value) = reduce_builtin(self.cx, id, &values, 0)? {
                self.step()?;
                return Ok(Next::Done(value));
            }
            // `from_bits` of an integer literal is a float literal: the call
            // stands as its own value form (`lang.md` 2.11).
            let call = eval::apply(
                self.cx,
                Value::Rigid(
                    Head::Global(
                        id,
                        crate::make::levels(self.cx, crate::make::Owner::Global(id)),
                    ),
                    Spine::new(),
                ),
                values,
            )?;
            if crate::float::literal_call(self.cx, &call, 0)? {
                self.step()?;
                return Ok(Next::Done(call));
            }
            if eval::owes_what_fails(self.cx, id, &values, 0)? {
                return Err(Stop::Stuck(Stuck::Owes(id)));
            }
        }
        if self.builds_vector(id) {
            // `splat` and `insert` of closed keys and literals are a vector
            // literal, which stands as its own value form (`lang.md` 2.15).
            let values = self.values(&args)?;
            let call = eval::apply(
                self.cx,
                Value::Rigid(
                    Head::Global(
                        id,
                        crate::make::levels(self.cx, crate::make::Owner::Global(id)),
                    ),
                    Spine::new(),
                ),
                values,
            )?;
            if crate::simd::literal_call(self.cx, &call, 0)? {
                self.step()?;
                return Ok(Next::Done(call));
            }
        }
        let decl = *self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let ty = self.global_type(id)?;
        let Value::Pi(..) = &ty else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        if self.erased_global(id, &ty)? {
            // A definition that may not end never reduces, erased or not
            // (`lang.md` 2.8).
            if self.may_not_end(id)? {
                return Err(Stop::Stuck(Stuck::MayNotEnd(id)));
            }
            // A `ghost function` or a function to a type never runs: its call is
            // the checker's, and it stays as it was written.
            let values = self.values(&args)?;
            return Ok(Next::Done(eval::apply(
                self.cx,
                Value::Rigid(
                    Head::Global(
                        id,
                        crate::make::levels(self.cx, crate::make::Owner::Global(id)),
                    ),
                    Spine::new(),
                ),
                values,
            )?));
        }
        if self.may_not_end(id)? {
            return Err(Stop::Stuck(Stuck::MayNotEnd(id)));
        }
        match (decl.kind, decl.body()) {
            (GlobalKind::Def, Some(body)) => {
                self.step()?;
                let fun = match self.globals.get(&id) {
                    Some(fun) => *fun,
                    None => {
                        let fun = self.eval(&Vars::over(Env::empty()), body)?;
                        let fun = self.whnf(fun)?;
                        self.globals.insert(id, fun);
                        fun
                    }
                };
                self.apply_tail(fun, args)
            }
            _ => {
                // An argument that is a variable of the scope is what stopped
                // a machine operation, and it is the better name for it.
                for arg in &args {
                    match arg {
                        // A symbol of the checker's memory is no variable
                        // of the scope: the function is what has no equation.
                        Slot::Ready(Value::Rigid(Head::Var(level), _))
                            if !memory::is_symbol(*level) =>
                        {
                            return Err(Stop::Stuck(Stuck::Var(*level)));
                        }
                        // A declared value is a symbol whose value only the
                        // linker knows.
                        Slot::Ready(Value::Rigid(Head::Global(value, ..), spine))
                            if spine.is_empty() && self.declared_value(*value)? =>
                        {
                            return Err(Stop::Stuck(Stuck::Extern(*value)));
                        }
                        _ => {}
                    }
                }
                Err(Stop::Stuck(Stuck::Extern(id)))
            }
        }
    }

    /// True for a declared value that is not a function or a type.
    fn declared_value(&mut self, id: GlobalId) -> Result<bool, Stop> {
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        if decl.has_body() {
            return Ok(false);
        }
        let ty = self.global_type(id)?;
        Ok(!matches!(ty, Value::Pi(..) | Value::Sort(..)))
    }

    /// A field of a value that runs, a step: of a tuple, or
    /// of a constructor given all it takes. Anything else is stuck at its
    /// head.
    fn project(
        &mut self,
        value: Value<'r>,
        field: u32,
        name: lus_term::ids::Name,
    ) -> Result<Value<'r>, Stop> {
        // The field `x` of a float literal call is the float literal
        // (`lang.md` 2.11), and the vector field of a vector literal call is
        // the vector literal (2.15).
        if crate::float::literal_call(self.cx, &value, 0)?
            || crate::simd::literal_call(self.cx, &value, 0)?
        {
            self.step()?;
            return Ok(eval::project(self.cx, value, field, name)?);
        }
        let value = match value {
            Value::Tuple(..) | Value::Ctor(..) => value,
            other => self.opened(other)?,
        };
        let full = match &value {
            Value::Tuple(..) => true,
            Value::Ctor(id, args, ..) => {
                let (params, fields) = self.ctor_arity(*id)?;
                args.len() == params.saturating_add(fields)
            }
            _ => false,
        };
        if !full {
            // A field of a token, or of what a tracked function gave, is a
            // name as the whole is.
            if self.is_a_name(&value)? {
                return Ok(eval::project(self.cx, value, field, name)?);
            }
            return Err(Stop::Stuck(self.stuck_at(&value)?));
        }
        self.step()?;
        Ok(eval::project(self.cx, value, field, name)?)
    }

    /// An erased value that what runs takes apart, as the checker computes
    /// it: the fuel of a loop is a proof of one constructor, and a `match`
    /// on it runs each turn (`lang.md` 1.3). The call of an erased function
    /// is kept as it was written, since it never runs, and it is unfolded
    /// here by the lazy evaluator, which computes no more than its head. A
    /// definition that may not end is never unfolded (`lang.md` 2.8).
    fn opened(&mut self, value: Value<'r>) -> Result<Value<'r>, Stop> {
        match value {
            Value::Rigid(Head::Global(id, levels), spine) if !spine.is_empty() => {
                if self.may_not_end(id)? {
                    return Ok(Value::Rigid(Head::Global(id, levels), spine));
                }
                let head = eval::global_value(self.cx, id, levels)?;
                Ok(force(self.cx, eval::apply_spine(self.cx, head, spine, 0)?)?)
            }
            other => Ok(force(self.cx, other)?),
        }
    }

    /// The branch a `match` takes on a value, a step, and the variables its
    /// body stands under: the fields, then a proof of each hypothesis,
    /// delayed.
    fn branch(
        &mut self,
        vars: &Vars<'r>,
        id: MatchId,
        scrutinee: Value<'r>,
    ) -> Result<(Vars<'r>, TermId), Stop> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        let builtins = *self.cx.signature().builtins();
        let scrutinee = match scrutinee {
            Value::Ctor(..) | Value::Nat(_) | Value::Tuple(..) => scrutinee,
            other => self.opened(other)?,
        };
        let (ctor, fields): (Option<CtorId>, Vec<Value>) = match scrutinee {
            Value::Ctor(ctor, args, ..) => {
                let (params, _) = self.ctor_arity(ctor)?;
                (Some(ctor), args.iter().skip(params).cloned().collect())
            }
            Value::Nat(value) => match nat::pred(&value) {
                None => (builtins.ctor(Known::PreludeNaturalZero), Vec::new()),
                Some(before) => (
                    builtins.ctor(Known::PreludeNaturalSuccessor),
                    vec![Value::Nat(self.cx.region().nat(before))],
                ),
            },
            Value::Tuple(_, fields) => (None, fields.to_vec()),
            other => {
                // A proof of a type of one constructor with no field, `Equal`,
                // is taken apart with nothing to read: its branch is the
                // only one (`lang.md` 2.6).
                if let Some((ctor, 0)) = self.only_ctor(data.type_con)? {
                    (Some(ctor), Vec::new())
                } else if data.type_con.is_none() && self.is_a_name(&other)? {
                    // A tuple of tokens that a tracked function gave: each
                    // field is a name, as the whole is.
                    let branches = self.cx.store().branches(data.branches);
                    let names = match branches.first() {
                        Some(branch) => self.cx.store().names(branch.names).to_vec(),
                        None => Vec::new(),
                    };
                    let mut fields = Vec::with_capacity(names.len());
                    for (at, name) in names.into_iter().enumerate() {
                        let at = u32::try_from(at).map_err(|_| CoreError::Malformed)?;
                        fields.push(eval::project(self.cx, other, at, name)?);
                    }
                    (None, fields)
                } else {
                    return Err(Stop::Stuck(self.stuck_at(&other)?));
                }
            }
        };
        let branches = self.cx.store().branches(data.branches).to_vec();
        let taken = match branches.iter().find(|branch| branch.ctor == ctor) {
            Some(branch) => {
                // What a branch knows past its fields is erased and never
                // read by what runs; a proof of it is made only if the value
                // written back holds one.
                let mut body_vars = vars.extend(fields.into_iter().map(Slot::Ready));
                let hypotheses = self
                    .cx
                    .store()
                    .telescope(branch.hypotheses)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                for hypothesis in hypotheses {
                    let proof = self.delay(&body_vars, hypothesis.ty, Make::Refl)?;
                    body_vars = body_vars.push(proof);
                }
                (body_vars, branch.body)
            }
            None => match data.default {
                Some(body) => (vars.clone(), body),
                None => return Err(Stop::Core(CoreError::Malformed)),
            },
        };
        self.step()?;
        Ok(taken)
    }

    /// The one constructor of a type of class `ghost` that has exactly one: a
    /// `match` on a value of it takes its branch without running the
    /// scrutinee, which is erased (`lang.md` 1.3). The fuel of a loop is one,
    /// taken apart each turn.
    fn erased_only_ctor(&self, type_con: Option<TypeConId>) -> Result<Option<CtorId>, Stop> {
        let Some(id) = type_con else {
            return Ok(None);
        };
        let signature = self.cx.signature();
        let decl = signature.type_con(id).ok_or(CoreError::BadId)?;
        let class = match (decl.class, signature.class_formula(id)) {
            (Some(class), _) | (None, Some(&ClassFormula::Constant(class))) => Some(class),
            _ => None,
        };
        match (class, decl.ctors.as_slice()) {
            (Some(lus_term::ids::Class::Zero), [only]) => Ok(Some(*only)),
            _ => Ok(None),
        }
    }

    /// The branch of the one constructor of an erased scrutinee, a step, and
    /// the variables its body stands under: each field and each hypothesis
    /// delayed, made from the scrutinee only if something reads it.
    fn erased_branch(
        &mut self,
        vars: &Vars<'r>,
        id: MatchId,
        ctor: CtorId,
    ) -> Result<(Vars<'r>, TermId), Stop> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        let branches = self.cx.store().branches(data.branches).to_vec();
        let taken = match branches.iter().find(|branch| branch.ctor == Some(ctor)) {
            Some(branch) => {
                let decl = self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
                let fields = self
                    .cx
                    .store()
                    .telescope(decl.own_fields)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                let mut body_vars = vars.clone();
                for (at, field) in fields.iter().enumerate() {
                    let at = u32::try_from(at).map_err(|_| CoreError::Malformed)?;
                    let slot = match self.fields {
                        Fields::Projected => {
                            self.delay(vars, data.scrutinee, Make::Field(at, field.name))?
                        }
                        Fields::Apart => Slot::Delayed(Rc::new(Delayed {
                            base: Env::empty(),
                            bound: 0,
                            named: RefCell::new(Vec::new()),
                            term: data.scrutinee,
                            make: Make::Apart,
                            made: OnceCell::new(),
                        })),
                    };
                    body_vars = body_vars.push(slot);
                }
                let hypotheses = self
                    .cx
                    .store()
                    .telescope(branch.hypotheses)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                for hypothesis in hypotheses {
                    let proof = self.delay(&body_vars, hypothesis.ty, Make::Refl)?;
                    body_vars = body_vars.push(proof);
                }
                (body_vars, branch.body)
            }
            None => match data.default {
                Some(body) => (vars.clone(), body),
                None => return Err(Stop::Core(CoreError::Malformed)),
            },
        };
        self.step()?;
        Ok(taken)
    }

    /// The one constructor of a type and how many fields it takes, when the
    /// type has exactly one.
    fn only_ctor(&self, type_con: Option<TypeConId>) -> Result<Option<(CtorId, u32)>, Stop> {
        let Some(id) = type_con else {
            return Ok(None);
        };
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let [only] = decl.ctors.as_slice() else {
            return Ok(None);
        };
        let ctor = self.cx.signature().ctor(*only).ok_or(CoreError::BadId)?;
        Ok(Some((
            *only,
            self.cx.store().telescope_len(ctor.own_fields),
        )))
    }

    /// How many parameters the type of a constructor takes, and how many
    /// fields the constructor takes.
    fn ctor_arity(&self, id: CtorId) -> Result<(usize, usize), Stop> {
        let decl = self.cx.signature().ctor(id).ok_or(CoreError::BadId)?;
        let owner = self
            .cx
            .signature()
            .type_con(decl.type_con)
            .ok_or(CoreError::BadId)?;
        Ok((
            self.cx.store().telescope_len(owner.own_params) as usize,
            self.cx.store().telescope_len(decl.own_fields) as usize,
        ))
    }

    /// A value in the form the strict evaluator works on: a glued call a
    /// lazy part left is run strictly now, a solved unknown is its solution,
    /// and a variable a `match` gave a definition is that definition. Only
    /// the reductions it runs are steps.
    fn whnf(&mut self, value: Value<'r>) -> Result<Value<'r>, Stop> {
        let mut current = value;
        for _ in 0..SEEING_LIMIT {
            match current {
                Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => {
                    let mut value = self.global(id)?;
                    for elim in spine.iter().copied() {
                        value = self.eliminate(value, elim)?;
                    }
                    current = value;
                    if !matches!(current, Value::Unfold(UnfoldHead::Global(..), _, _)) {
                        return Ok(current);
                    }
                }
                Value::Unfold(UnfoldHead::Local(level), spine, work) => {
                    let found = eval::local_value(self.cx, level, &work, 0)?;
                    current = eval::apply_spine(self.cx, found, spine, 0)?;
                }
                Value::Unfold(UnfoldHead::Fix(id, made_in), spine, work) => {
                    if spine.is_empty() {
                        return Ok(Value::Unfold(UnfoldHead::Fix(id, made_in), spine, work));
                    }
                    let mut value = Value::Unfold(UnfoldHead::Fix(id, made_in), Spine::new(), work);
                    for elim in spine.iter().copied() {
                        value = self.eliminate(value, elim)?;
                    }
                    return Ok(value);
                }
                Value::Flex(meta, spine) => match eval::solved(self.cx, meta, &spine, 0)? {
                    Some(value) => current = value,
                    None => return Ok(Value::Flex(meta, spine)),
                },
                Value::Rigid(Head::Var(level), spine) => {
                    match self.cx.def_or_name(level).cloned() {
                        Some(value) => current = eval::apply_spine(self.cx, value, spine, 0)?,
                        None => return Ok(Value::Rigid(Head::Var(level), spine)),
                    }
                }
                // A float literal and a vector literal are value forms, made
                // already: neither is called again, so its steps are counted
                // once (`lang.md` 2.11 and 2.15).
                Value::Rigid(Head::Global(..), _)
                    if crate::float::literal_call(self.cx, &current, 0)?
                        || crate::simd::literal_call(self.cx, &current, 0)? =>
                {
                    return Ok(current);
                }
                Value::Rigid(Head::Global(id, levels), spine) if !spine.is_empty() => {
                    // A call the lazy evaluator left stuck: the rule of a
                    // machine extern fires once its arguments are literals.
                    let mut value = Value::Rigid(Head::Global(id, levels), Spine::new());
                    for elim in spine.iter().copied() {
                        value = self.eliminate(value, elim)?;
                    }
                    return Ok(value);
                }
                other => return Ok(other),
            }
        }
        Err(Stop::CutShort(Limit::Depth))
    }

    /// One elimination of a spine, run strictly.
    fn eliminate(&mut self, value: Value<'r>, elim: Elim<'r>) -> Result<Value<'r>, Stop> {
        match elim {
            // The values of a scope only follow a meta, and a solved meta is
            // read with them before any elimination.
            Elim::Scope(_) => Err(Stop::Core(CoreError::Malformed)),
            Elim::App(args) => {
                let slots = args.iter().cloned().map(Slot::Ready).collect();
                let mut next = self.apply_tail(value, slots)?;
                loop {
                    match next {
                        Next::Done(value) => return self.whnf_once(value),
                        Next::Call(fun, args) => next = self.apply_tail(fun, args)?,
                    }
                }
            }
            Elim::Proj(field, name) => {
                let value = self.whnf(value)?;
                self.project(value, field, name)
            }
            Elim::Match(id, env) => {
                let value = self.whnf(value)?;
                let (vars, body) = self.branch(&Vars::over(env), id, value)?;
                let value = self.eval(&vars, body)?;
                self.whnf(value)
            }
        }
    }

    /// [`Run::whnf`] for a value a call gave, which holds no glued call at
    /// its head unless a lazy part left one.
    fn whnf_once(&mut self, value: Value<'r>) -> Result<Value<'r>, Stop> {
        match value {
            Value::Unfold(..) | Value::Flex(..) => self.whnf(value),
            other => Ok(other),
        }
    }

    /// The head a stuck value stopped at.
    fn stuck_at(&self, value: &Value<'r>) -> Result<Stuck, Stop> {
        match value {
            // An address inside a cell of the checker's memory.
            _ if self.inside_memory(value) => Ok(Stuck::Memory),
            Value::Rigid(Head::Var(level), _) if memory::is_symbol(*level) => Ok(Stuck::Memory),
            Value::Rigid(Head::Var(level), _) => Ok(Stuck::Var(*level)),
            // A call the checker reads as it is written, `to_bytes`, stays a
            // call, and nothing that runs gets a value of it.
            Value::Unfold(UnfoldHead::Global(id, ..), ..) => Ok(Stuck::AsWritten(*id)),
            Value::Rigid(Head::Global(id, ..), _) => {
                let decl = self.cx.signature().global(*id).ok_or(CoreError::BadId)?;
                if decl.has_body() {
                    Ok(Stuck::MayNotEnd(*id))
                } else {
                    Ok(Stuck::Extern(*id))
                }
            }
            Value::Rigid(Head::Fix(id, _), _) => Ok(Stuck::Unbounded(*id)),
            Value::Flex(meta, _) => Ok(Stuck::Meta(*meta)),
            _ => Err(Stop::Core(CoreError::Malformed)),
        }
    }

    // ---- the value form ----

    /// Checks that a value is a value form (`lang.md` 2.15): what runs in it
    /// is a literal, a constructor or tuple of value forms, a function that
    /// captures no runtime variable, a type or a declared value. What is
    /// erased in it may be anything. The walk keeps its own list, so a long
    /// list costs no stack.
    fn value_form(&mut self, value: &Value<'r>) -> Result<(), Stop> {
        let mut todo = vec![Look::Form(*value)];
        while let Some(look) = todo.pop() {
            match look {
                Look::Form(value) => self.form(value, &mut todo)?,
                Look::Captured(value) => self.captured(value, &mut todo)?,
                Look::Erased(value) => self.no_symbol(value, &mut todo)?,
            }
        }
        Ok(())
    }

    /// One part that runs of a value form.
    fn form(&mut self, value: Value<'r>, todo: &mut Vec<Look<'r>>) -> Result<(), Stop> {
        match value {
            Value::Integer(..)
            | Value::Nat(_)
            | Value::Str(_)
            | Value::Sort(..)
            | Value::Pi(..)
            | Value::TupleTy(..)
            | Value::TypeCon(..) => Ok(()),
            // A function is a code address only when it captures no runtime
            // variable (`lang.md` 2.5, 2.15).
            Value::Lam(closure) => self.captures_of_lambda(&closure, todo),
            Value::Unfold(UnfoldHead::Fix(id, made_in), spine, _) if spine.is_empty() => {
                self.captures_of_fix(id, &made_in, todo)
            }
            Value::Unfold(UnfoldHead::Global(..), spine, _) if spine.is_empty() => Ok(()),
            Value::Rigid(Head::Global(..) | Head::Decided(_), spine) if spine.is_empty() => Ok(()),
            Value::Ctor(id, args, ..) => {
                for field in self.running_fields(id, &args)? {
                    todo.push(Look::Form(field));
                }
                todo.extend(args.iter().cloned().map(Look::Erased));
                Ok(())
            }
            Value::Tuple(ty, fields) => {
                for field in self.running_tuple_fields(&ty, &fields)? {
                    todo.push(Look::Form(field));
                }
                todo.extend(fields.iter().cloned().map(Look::Erased));
                Ok(())
            }
            other => {
                if self.inside_memory(&other) {
                    return Err(Stop::Stuck(Stuck::Memory));
                }
                // An address inside static memory is a symbol and a constant
                // offset (`lang.md` 2.15): `at_cell` is read as it is
                // written, before it unfolds.
                if crate::check::closed::is_static_address_value(self.cx, &other, 0)? {
                    return Ok(());
                }
                // A float literal is the float `from_bits` gives of an
                // integer literal, and that call is its value form too
                // (`lang.md` 2.11). The call has no rule, so it is read as
                // it stands.
                if crate::float::literal_call(self.cx, &other, 0)? {
                    return Ok(());
                }
                // So is a vector literal, `splat` then `insert` of literals
                // (`lang.md` 2.15).
                if crate::simd::literal_call(self.cx, &other, 0)? {
                    return Ok(());
                }
                let forced = self.whnf(other)?;
                if crate::check::closed::is_static_address_value(self.cx, &forced, 0)? {
                    return Ok(());
                }
                if matches!(
                    forced,
                    Value::Rigid(..) | Value::Flex(..) | Value::Unfold(..)
                ) {
                    return Err(Stop::Stuck(self.stuck_at(&forced)?));
                }
                todo.push(Look::Form(forced));
                Ok(())
            }
        }
    }

    /// A value a function captures: a runtime variable of the scope in what
    /// runs of it stops the `constant` there. A lazy value, a proof or a type
    /// is erased and captured freely.
    fn captured(&mut self, value: Value<'r>, todo: &mut Vec<Look<'r>>) -> Result<(), Stop> {
        match value {
            ref other if self.inside_memory(other) => Err(Stop::Stuck(Stuck::Memory)),
            Value::Rigid(Head::Var(level), _) => {
                if self.runs(level)? {
                    return Err(Stop::Stuck(Stuck::Var(level)));
                }
                Ok(())
            }
            Value::Lam(closure) => self.captures_of_lambda(&closure, todo),
            Value::Unfold(UnfoldHead::Fix(id, made_in), spine, _) if spine.is_empty() => {
                self.captures_of_fix(id, &made_in, todo)
            }
            Value::Ctor(id, args, ..) => {
                for field in self.running_fields(id, &args)? {
                    todo.push(Look::Captured(field));
                }
                Ok(())
            }
            Value::Tuple(ty, fields) => {
                for field in self.running_tuple_fields(&ty, &fields)? {
                    todo.push(Look::Captured(field));
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// A part of a value form that may be erased: anything but a name of the
    /// run, which no term writes, so a value that holds one cannot leave the
    /// run, erased or not (`lang.md` 2.15).
    fn no_symbol(&mut self, value: Value<'r>, todo: &mut Vec<Look<'r>>) -> Result<(), Stop> {
        match value {
            ref other if self.inside_memory(other) => Err(Stop::Stuck(Stuck::Memory)),
            Value::Rigid(Head::Var(level), _) if memory::is_symbol(level) => {
                Err(Stop::Stuck(Stuck::Memory))
            }
            Value::Ctor(_, parts, ..) | Value::Tuple(_, parts) => {
                todo.extend(parts.iter().cloned().map(Look::Erased));
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// True when a variable of the scope runs: its type is not of class `ghost`.
    /// A variable whose type is not known runs.
    fn runs(&self, level: Lvl) -> Result<bool, Stop> {
        match self.scope.types.get(level.0 as usize) {
            Some(ty) => Ok(!self.erased_value(ty)?),
            None => Ok(true),
        }
    }

    /// Adds what a lambda captures to `todo`: the value of every variable of
    /// its environment that its binders or its body name.
    fn captures_of_lambda(
        &mut self,
        closure: &Closure<'r>,
        todo: &mut Vec<Look<'r>>,
    ) -> Result<(), Stop> {
        let lambda = Term::Lam(closure.telescope, closure.body);
        let free = free_variables(self.cx, roots(self.cx, lambda)?, closure.env.level())?;
        for ix in free {
            let value = closure
                .env
                .lookup(lus_term::ids::Ix(ix))
                .ok_or(CoreError::BadId)?;
            todo.push(Look::Captured(*value));
        }
        Ok(())
    }

    /// The same for a local function: its body stands under its binders and
    /// then the function itself.
    fn captures_of_fix(
        &mut self,
        id: FixId,
        made_in: &Env<'r>,
        todo: &mut Vec<Look<'r>>,
    ) -> Result<(), Stop> {
        let free = free_variables(self.cx, roots(self.cx, Term::Fix(id))?, made_in.level())?;
        for ix in free {
            let value = made_in
                .lookup(lus_term::ids::Ix(ix))
                .ok_or(CoreError::BadId)?;
            todo.push(Look::Captured(*value));
        }
        Ok(())
    }

    /// The fields of a constructor value that run. A constructor given only
    /// its parameters, or not all its fields, is a function, and has none.
    fn running_fields(&mut self, id: CtorId, args: &[Value<'r>]) -> Result<Vec<Value<'r>>, Stop> {
        let (params, fields) = self.ctor_arity(id)?;
        if args.len() != params.saturating_add(fields) {
            return Ok(Vec::new());
        }
        let decl = *self.cx.signature().ctor(id).ok_or(CoreError::BadId)?;
        let binders = self
            .cx
            .store()
            .telescope(decl.own_fields)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut vars =
            Vars::over(Env::empty().extend(self.cx.region(), args.iter().take(params).cloned()));
        let mut running = Vec::new();
        for (binder, field) in binders.iter().zip(args.iter().skip(params)) {
            if !self.erased(binder.written, binder.ty, &vars)? {
                running.push(*field);
            }
            vars = Vars::over(vars.base.push(self.cx.region(), *field));
        }
        Ok(running)
    }

    /// The fields of a tuple value that run, by the type it was written with.
    fn running_tuple_fields(
        &mut self,
        ty: &Lazy<'r>,
        fields: &[Value<'r>],
    ) -> Result<Vec<Value<'r>>, Stop> {
        let ty = ty.get(self.cx, 0)?;
        let Value::TupleTy(closure, _) = force(self.cx, ty)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        if self.cx.store().telescope_len(closure.telescope) as usize != fields.len() {
            return Err(Stop::Core(CoreError::Malformed));
        }
        let opened = open_telescope(self.cx, &closure, fields, 0)?;
        let mut running = Vec::new();
        for (binder, field) in opened.iter().zip(fields.iter()) {
            let erased = binder.written == Written::Ghost || self.erased_value(&binder.ty)?;
            if !erased {
                running.push(*field);
            }
        }
        Ok(running)
    }
}

/// What is left to look at of a value form.
enum Look<'r> {
    /// A part that runs, which has to be a value form.
    Form(Value<'r>),
    /// A value a function captures, which has to hold no runtime variable.
    Captured(Value<'r>),
    /// A part that may be erased, which has to hold no name of the run.
    Erased(Value<'r>),
}

// ---- the variables a term names ---------------------------------------------

/// The parts of one node of a term: each term it holds, with how many binders
/// past the node it stands under, and each variable it names itself, by its
/// index and the binders past the node.
#[derive(Default)]
struct Parts {
    terms: Vec<Child>,
    vars: Vec<(u32, u32)>,
}

impl Parts {
    fn clear(&mut self) {
        self.terms.clear();
        self.vars.clear();
    }

    /// The parts of the node `term`. The goal of a decided hole is closed,
    /// so it names nothing of the scope.
    fn of_term<'r>(&mut self, cx: &Cx<'r>, term: TermId) -> Result<(), Stop> {
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        if let Term::Var(ix) = node {
            self.vars.push((ix.0, 0));
        }
        push_children(cx.store(), cx.signature(), node, &mut self.terms)?;
        Ok(())
    }
}

/// The variables a term names, by their index where the term stands: the
/// ones it does not bind itself.
///
/// # Cost
///
/// One walk of the term, as [`free_variables`] does: each node is read once
/// for each number of binders it stands under, and a node that is a leaf is
/// not entered. The cost is the size of the term as a graph, so a part shared
/// in the store is read once. Its caller writes the type of an entry back
/// and calls this on it, once for each entry the record leaves out.
///
/// # Called by
///
/// `crate::check::tokens::Record::left_out`.
pub(crate) fn names<'r>(cx: &Cx<'r>, term: TermId) -> Result<BTreeSet<u32>, CoreError> {
    // The core holds no meta, so no part names a scope it does not write.
    free_variables(cx, vec![(term, 0)], Lvl(0)).map_err(|stop| match stop {
        Stop::Core(error) => error,
        Stop::CutShort(_) | Stop::Stuck(_) => CoreError::TooDeep,
    })
}

/// The entries a stuck `match` reads in the environment it waits with,
/// of `depth` values, by their index there, and how: the ones its motive, its branches and its
/// catch-all name. The scrutinee is not among them: it is the value the
/// `match` waits on. An entry of the environment that none of them names is
/// one no branch ever reads, and a field no path reaches is one no branch
/// reads of an entry it names.
///
/// The answer rests on the terms of the `match` alone, so the store keeps
/// it until one of them changes.
///
/// # Cost
///
/// A hit in the store is one lookup. A miss walks the motive, the branches and
/// the catch-all once, as [`free_variables`] does, and keeps the answer, so
/// each `match` is walked once while its terms stand. [`crate::conv`] asks for
/// it at every comparison of two stuck `match`es, which is then one lookup
/// after the first.
///
/// # Invariants
///
/// The answer is shared, not copied: callers read it through the
/// [`std::sync::Arc`].
///
/// # Called by
///
/// `crate::conv::Conversion::named_envs`, `crate::index_unify::in_spine`.
pub(crate) fn match_reads<'r>(
    cx: &Cx<'r>,
    id: MatchId,
    depth: Lvl,
) -> Result<std::sync::Arc<Reads>, CoreError> {
    if let Some(reads) = cx.store().match_reads(id) {
        return Ok(reads);
    }
    let parts = roots(cx, Term::Match(id))?;
    let reads =
        free_reads(cx, parts.into_iter().skip(1).collect(), depth).map_err(|stop| match stop {
            Stop::Core(error) => error,
            Stop::CutShort(_) | Stop::Stuck(_) => CoreError::TooDeep,
        })?;
    let reads = std::sync::Arc::new(reads);
    cx.store().keep_match_reads(id, reads.clone());
    Ok(reads)
}

/// What the terms `roots` read of the variables they do not bind, by their
/// index where the roots stand, as [`free_variables`] finds them. A chain
/// of projections down to such a variable is a read of those fields; the
/// variable met anywhere else is a read of the whole, and so is each
/// variable of the scope of a meta met, the roots standing under `depth`
/// binders.
fn free_reads<'r>(cx: &Cx<'r>, roots: Vec<(TermId, u32)>, depth: Lvl) -> Result<Reads, Stop> {
    let mut found = Reads::new();
    let whole = |ix: u32, under: u32, found: &mut Reads| {
        if let Some(free) = ix.checked_sub(under) {
            found.insert(free, Read::Whole);
        }
    };
    let scope = |meta: MetaId, found: &mut Reads| {
        for level in cx.metas().kept(meta).iter() {
            if let Some(ix) = level.to_index(depth) {
                found.insert(ix.0, Read::Whole);
            }
        }
    };
    let mut todo = roots;
    let mut seen: IdSet<(TermId, u32)> = IdSet::default();
    let mut parts = Parts::default();
    while let Some((term, under)) = todo.pop() {
        if !seen.insert((term, under)) {
            continue;
        }
        if let Some((ix, path)) = field_path(cx.store(), term) {
            if let Some(free) = ix.checked_sub(under) {
                let read = found
                    .entry(free)
                    .or_insert_with(|| Read::Fields(BTreeSet::new()));
                if let Read::Fields(paths) = read {
                    paths.insert(path);
                }
            }
            continue;
        }
        parts.clear();
        parts.of_term(cx, term)?;
        for &(ix, past) in &parts.vars {
            whole(ix, under.saturating_add(past), &mut found);
        }
        if let Some(Term::Meta(meta)) = cx.store().term(term) {
            scope(meta, &mut found);
        }
        for child in &parts.terms {
            let under = under.saturating_add(child.binders);
            match cx.store().term(child.term) {
                Some(Term::Var(ix)) => whole(ix.0, under, &mut found),
                Some(Term::Meta(meta)) => scope(meta, &mut found),
                Some(
                    Term::Global(..)
                    | Term::TypeCon(..)
                    | Term::Ctor(..)
                    | Term::Sort(..)
                    | Term::Nat(_)
                    | Term::Integer(..)
                    | Term::Str(_)
                    | Term::Decided(_),
                ) => {}
                _ => todo.push((child.term, under)),
            }
        }
    }
    Ok(found)
}

/// The variable a chain of one or more projections starts from, and the
/// fields it takes, the first taken first.
fn field_path(store: &TermStore, term: TermId) -> Option<(u32, Vec<(u32, Name)>)> {
    let mut path = Vec::new();
    let mut at = term;
    loop {
        match store.term(at)? {
            Term::Proj(inner, field, name) => {
                path.push((field, name));
                at = inner;
            }
            Term::Var(ix) if !path.is_empty() => {
                path.reverse();
                return Some((ix.0, path));
            }
            _ => return None,
        }
    }
}

/// The terms a node holds, as roots of [`free_variables`].
fn roots<'r>(cx: &Cx<'r>, node: Term) -> Result<Vec<(TermId, u32)>, CoreError> {
    let parts = children(cx.store(), cx.signature(), node)?;
    Ok(parts
        .into_iter()
        .map(|child| (child.term, child.binders))
        .collect())
}

/// Every lambda inside a term, the term itself included: its telescope, its
/// body, how many binders of the term it stands under, and its place.
///
/// # Cost
///
/// One walk of the term, each node read once for each number of binders it
/// stands under, and every node is entered, leaves included. It builds a list
/// as long as the number of lambdas. Its caller calls it for each branch it
/// cannot open and for each type, motive or memory form it meets, on the whole
/// of that term, so a lambda that stands in a term the caller reaches again
/// from an enclosing one is walked once for each of them.
///
/// # Called by
///
/// `crate::check::usage::Walk::facts_under`.
pub(crate) fn lambdas_in<'r>(
    cx: &Cx<'r>,
    term: TermId,
) -> Result<Vec<(TelescopeId, TermId, u32, lus_term::ids::Origin)>, CoreError> {
    let mut found = Vec::new();
    let mut todo = vec![(term, 0u32)];
    let mut seen = BTreeSet::new();
    let mut parts = Parts::default();
    while let Some((term, under)) = todo.pop() {
        if !seen.insert((term, under)) {
            continue;
        }
        if let Some(Term::Lam(telescope, body)) = cx.store().term(term) {
            let origin = cx
                .store()
                .origin(term)
                .unwrap_or(lus_term::ids::Origin::CHECKER);
            found.push((telescope, body, under, origin));
        }
        parts.clear();
        parts.of_term(cx, term).map_err(|stop| match stop {
            Stop::Core(error) => error,
            Stop::CutShort(_) | Stop::Stuck(_) => CoreError::TooDeep,
        })?;
        for child in &parts.terms {
            todo.push((child.term, under.saturating_add(child.binders)));
        }
    }
    Ok(found)
}

/// A field read off a variable: its number, and its name for printing.
pub(crate) type Step = (u32, Name);

/// The paths a decided hole names of one of its locals, `None` for a
/// local it does not name.
type HeldPaths = Option<BTreeSet<Vec<Step>>>;

/// What [`mentions_outside`] found of each decided hole it read, by the hole
/// and the number of locals it is applied to: the paths of each local. The
/// goal of a hole is closed, so this is the same wherever the hole stands,
/// and a hole nested in the goals of others is read once.
///
/// # Invariants
///
/// An entry is keyed by the hole and the count of locals it is applied to, and
/// is made once: it is the same wherever the hole stands, so the table is
/// never invalidated and may be kept across calls of [`mentions_outside`].
#[derive(Default)]
pub(crate) struct HolePaths(BTreeMap<(lus_term::ids::DecidedId, usize), Option<Rc<[HeldPaths]>>>);

/// The paths bound outside that the term `body` names, where it stands under
/// `under` binders of its own: each a variable by its index past those
/// binders and the fields read off it, with the place of a node that names
/// it. A path `v.f` names the field and not all of `v` (`lang.md` 2.10).
/// A mention inside an erased argument counts; one in a type position, as
/// [`lus_term::children::term_children`] reads them, is no capture and does
/// not (`lang.md` 2.5).
///
/// # Cost
///
/// One walk of `body`, each node read once for each number of binders it
/// stands under. At each application of a decided hole it reads the goal and
/// the hypotheses of that hole once, and `holes` keeps the answer, so a hole is
/// read once for all the calls that share the table. The depth of holes nested
/// in holes is limited by [`MAX_DEPTH`]. The paths of one variable are each
/// kept, so the answer is as large as the number of distinct paths named.
///
/// # Called by
///
/// `crate::check::usage::Walk::facts_mentioned`.
pub(crate) fn mentions_outside<'r>(
    cx: &Cx<'r>,
    body: TermId,
    under: u32,
    holes: &mut HolePaths,
) -> Result<BTreeMap<(u32, Vec<Step>), lus_term::ids::Origin>, CoreError> {
    paths_named(cx, vec![(body, under)], (0, true), holes)
}

/// The paths that the terms `roots` name, each with how many binders it
/// stands under, by the index of their variable where the roots stand.
///
/// With `terms_only` a child in a type position is not read.
fn paths_named<'r>(
    cx: &Cx<'r>,
    roots: Vec<(TermId, u32)>,
    (rec, terms_only): (u32, bool),
    holes: &mut HolePaths,
) -> Result<BTreeMap<(u32, Vec<Step>), lus_term::ids::Origin>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let mut found = BTreeMap::new();
    let note =
        |found: &mut BTreeMap<_, lus_term::ids::Origin>, key, origin: lus_term::ids::Origin| {
            let at = found.entry(key).or_insert(origin);
            // A place the source wrote is what a reader is shown.
            if at.is_checker() {
                *at = origin;
            }
        };
    let mut todo = roots;
    let mut seen = BTreeSet::new();
    let mut parts = Parts::default();
    while let Some((term, under)) = todo.pop() {
        if !seen.insert((term, under)) {
            continue;
        }
        let origin = cx
            .store()
            .origin(term)
            .unwrap_or(lus_term::ids::Origin::CHECKER);
        if let Some((ix, path)) = path_of(cx, term)? {
            if let Some(free) = ix.checked_sub(under) {
                note(&mut found, (free, path), origin);
            }
            continue;
        }
        // A decided hole is applied to the scope it was closed over, and
        // mentions of it what its goal and the hypotheses it holds mention
        // (`lang.md` 2.5): of a local given as a path whose fields alone
        // they name, those fields.
        if let Some(held) = decided_paths(cx, term, rec, holes)? {
            let Some(Term::App(_, args)) = cx.store().term(term) else {
                return Err(CoreError::Malformed);
            };
            let args = cx.store().terms(args).to_vec();
            for (arg, paths) in args.into_iter().zip(held.iter().cloned()) {
                let Some(paths) = paths else {
                    continue;
                };
                if !paths.iter().any(Vec::is_empty)
                    && let Some((ix, base)) = path_of(cx, arg)?
                {
                    if let Some(free) = ix.checked_sub(under) {
                        for path in paths {
                            let whole = base.iter().chain(&path).copied().collect();
                            note(&mut found, (free, whole), origin);
                        }
                    }
                    continue;
                }
                todo.push((arg, under));
            }
            continue;
        }
        if terms_only {
            let node = cx.store().term(term).ok_or(CoreError::BadId)?;
            lus_term::children::term_children(cx.store(), cx.signature(), node, &mut |child| {
                todo.push((child.term, under.saturating_add(child.binders)));
            })?;
            continue;
        }
        parts.clear();
        parts.of_term(cx, term).map_err(|stop| match stop {
            Stop::Core(error) => error,
            Stop::CutShort(_) | Stop::Stuck(_) => CoreError::TooDeep,
        })?;
        for child in &parts.terms {
            todo.push((child.term, under.saturating_add(child.binders)));
        }
    }
    Ok(found)
}

/// The variable a term is, or reads fields of, by its index, with the
/// fields read off it in order.
fn path_of<'r>(cx: &Cx<'r>, term: TermId) -> Result<Option<(u32, Vec<Step>)>, CoreError> {
    let mut path = Vec::new();
    let mut at = cx.store().term(term).ok_or(CoreError::BadId)?;
    for _ in 0..MAX_DEPTH {
        match at {
            Term::Proj(base, field, name) => {
                path.push((field, name));
                at = cx.store().term(base).ok_or(CoreError::BadId)?;
            }
            Term::Var(ix) => {
                path.reverse();
                return Ok(Some((ix.0, path)));
            }
            _ => return Ok(None),
        }
    }
    Err(CoreError::TooDeep)
}

/// For a decided hole applied to the locals its goal is closed over, the
/// paths of each local that its goal and the hypotheses it holds name, and
/// the ones that the type of a local named names, and so on (`lang.md`
/// 3.1): the empty one for the whole local, and `None` for a local none of
/// them names. `None` for any other term, and for the holes
/// [`decided_reads`] reads no local of. Each hole is read once, and `holes`
/// keeps it.
fn decided_paths<'r>(
    cx: &Cx<'r>,
    term: TermId,
    rec: u32,
    holes: &mut HolePaths,
) -> Result<Option<Rc<[HeldPaths]>>, CoreError> {
    let store = cx.store();
    let Some(Term::App(fun, args)) = store.term(term) else {
        return Ok(None);
    };
    let Some(Term::Decided(id)) = store.term(fun) else {
        return Ok(None);
    };
    let count = store.terms(args).len();
    if let Some(found) = holes.0.get(&(id, count)) {
        return Ok(found.clone());
    }
    let found = paths_of_hole(cx, id, count, rec, holes)?;
    holes.0.insert((id, count), found.clone());
    Ok(found)
}

/// What [`decided_paths`] gives of the hole `id` applied to `count` locals,
/// read from its goal and its hypotheses. The conditions are those of
/// [`decided_reads`].
fn paths_of_hole<'r>(
    cx: &Cx<'r>,
    id: lus_term::ids::DecidedId,
    count: usize,
    rec: u32,
    holes: &mut HolePaths,
) -> Result<Option<Rc<[HeldPaths]>>, CoreError> {
    let store = cx.store();
    let data = store.decided(id).ok_or(CoreError::BadId)?;
    let Some(Term::Pi(telescope, result, _)) = store.term(data.goal) else {
        return Ok(None);
    };
    if store.telescope_len(telescope) as usize != count
        || matches!(store.term(result), Some(Term::Pi(..)))
    {
        return Ok(None);
    }
    let types: Vec<TermId> = store
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .iter()
        .map(|binder| binder.ty)
        .collect();
    let mut roots = vec![(result, 0)];
    roots.extend(store.terms(data.hypotheses).iter().map(|&proof| (proof, 0)));
    // A term under the first `under` binders of the goal names the binder
    // `under - 1 - ix` by the index `ix`.
    let locals = |found: BTreeMap<(u32, Vec<Step>), lus_term::ids::Origin>, under: usize| {
        found
            .into_keys()
            .filter_map(move |(ix, path)| {
                Some((under.checked_sub((ix as usize).saturating_add(1))?, path))
            })
            .collect::<Vec<(usize, Vec<Step>)>>()
    };
    let mut waiting = locals(
        paths_named(cx, roots, (rec.saturating_add(1), false), holes)?,
        count,
    );
    let mut held: Vec<HeldPaths> = vec![None; count];
    let mut typed = BTreeSet::new();
    while let Some((at, path)) = waiting.pop() {
        if let Some(slot) = held.get_mut(at) {
            slot.get_or_insert_with(BTreeSet::new).insert(path);
        }
        // The goal is closed over the locals the type of a local it names
        // names in turn, and the hole stands applied to them.
        if typed.insert(at)
            && let Some(&ty) = types.get(at)
        {
            let found = paths_named(cx, vec![(ty, 0)], (rec.saturating_add(1), false), holes)?;
            waiting.extend(locals(found, at));
        }
    }
    Ok(Some(Rc::from(held)))
}

/// For a decided hole applied to the locals its goal is closed over, which
/// of those locals the hole reads: the ones that its goal and the hypotheses
/// of its decision mention. The type of a local is not read, as the type of
/// a variable that a term names is not. `None` for any other term, and for a
/// goal that has parameters of its own, whose hypotheses may stand under
/// them.
///
/// # Cost
///
/// One walk of the goal and the hypotheses of the hole, as [`free_variables`]
/// does, and a vector of one flag for each local. Nothing is kept: a caller
/// that asks for the same hole again walks it again.
///
/// # Called by
///
/// `lus_decide::closed::names`.
pub fn decided_reads<'r>(cx: &Cx<'r>, term: TermId) -> Result<Option<Vec<bool>>, CoreError> {
    let store = cx.store();
    let Some(Term::App(fun, args)) = store.term(term) else {
        return Ok(None);
    };
    let Some(Term::Decided(id)) = store.term(fun) else {
        return Ok(None);
    };
    let Some(data) = store.decided(id) else {
        return Ok(None);
    };
    let Some(Term::Pi(telescope, result, _)) = store.term(data.goal) else {
        return Ok(None);
    };
    let count = store.telescope_len(telescope) as usize;
    if count != store.terms(args).len() || matches!(store.term(result), Some(Term::Pi(..))) {
        return Ok(None);
    }
    let named = |roots: Vec<(TermId, u32)>| {
        // The goal of a decided hole is closed.
        free_variables(cx, roots, Lvl(0)).map_err(|stop| match stop {
            Stop::Core(error) => error,
            Stop::CutShort(_) | Stop::Stuck(_) => CoreError::TooDeep,
        })
    };
    let mut roots = vec![(result, 0)];
    roots.extend(store.terms(data.hypotheses).iter().map(|&proof| (proof, 0)));
    let mut read = vec![false; count];
    // A term under the binders of the goal names the binder `count - 1 - ix`
    // by the index `ix`.
    for ix in named(roots)? {
        let at = count.checked_sub((ix as usize).saturating_add(1));
        if let Some(slot) = at.and_then(|at| read.get_mut(at)) {
            *slot = true;
        }
    }
    Ok(Some(read))
}

/// The variables a term that stands under `depth` binders names, each by
/// its index there. A variable it does not name is one no reading of the
/// term looks up.
///
/// # Cost
///
/// One walk of the term, as [`free_variables`] does: the size of the term as
/// a graph, with a part shared under the same binders read once, and a part
/// whose summary in the store names its variables exactly read in one step.
/// Nothing else is kept between calls, so a caller that calls it for each
/// variable of a context on that variable's type walks each type once, and
/// one that calls it for each hole walks the goal of each hole.
///
/// # Called by
///
/// `lus_elab::constant::settle_now`, `lus_elab::facts::levels_of`,
/// `lus_elab::holes::levels_named`, `lus_elab::holes::mentioned_by_each`,
/// `lus_elab::holes::unknown_read`, `lus_decide::contents::named`.
pub fn variables_named<'r>(
    cx: &Cx<'r>,
    term: TermId,
    depth: Lvl,
) -> Result<BTreeSet<u32>, CoreError> {
    free_variables(cx, vec![(term, 0)], depth).map_err(|stop| match stop {
        Stop::Core(error) => error,
        Stop::CutShort(_) | Stop::Stuck(_) => CoreError::TooDeep,
    })
}

/// The variables that the terms `roots` name, each with how many binders it
/// stands under, by their index where the roots stand, under `depth`
/// binders. The walk keeps its own list, a part shared under the same
/// binders is read once, and a part whose summary in the store names its
/// variables exactly is read off the summary. A meta names each level of
/// its scope a solution may name, which is below `depth` or bound by the
/// roots (`lang.md` 2.3).
fn free_variables<'r>(
    cx: &Cx<'r>,
    roots: Vec<(TermId, u32)>,
    depth: Lvl,
) -> Result<BTreeSet<u32>, Stop> {
    free_variables_by(cx, roots, depth, true)
}

/// The same, reading the summaries of the store or not: the build with
/// debug assertions walks each part a summary answered for again and
/// compares.
fn free_variables_by<'r>(
    cx: &Cx<'r>,
    roots: Vec<(TermId, u32)>,
    depth: Lvl,
    summaries: bool,
) -> Result<BTreeSet<u32>, Stop> {
    let mut found = BTreeSet::new();
    let note = |ix: u32, under: u32, found: &mut BTreeSet<u32>| {
        if let Some(free) = ix.checked_sub(under) {
            found.insert(free);
        }
    };
    let scope = |meta: MetaId, found: &mut BTreeSet<u32>| {
        for level in cx.metas().kept(meta).iter() {
            if let Some(ix) = level.to_index(depth) {
                found.insert(ix.0);
            }
        }
    };
    let mut todo = roots;
    // Only asked whether a part was read, never walked in order, so a hash
    // of the ids serves where an ordered set paid for a search per node.
    let mut seen: IdSet<(TermId, u32)> = IdSet::default();
    let mut parts = Parts::default();
    while let Some((term, under)) = todo.pop() {
        // The summary of a node that names its variables exactly answers
        // for the whole node.
        if summaries && let Some(bits) = cx.store().exact_variables(term) {
            debug_assert!(
                {
                    let walked = free_variables_by(cx, vec![(term, 0)], depth, false);
                    let named: BTreeSet<u32> = (0..32).filter(|ix| bits & (1 << ix) != 0).collect();
                    walked.is_err() || walked.ok() == Some(named)
                },
                "the summary of a term names other variables than the term"
            );
            let mut bits = bits.checked_shr(under).unwrap_or(0);
            while bits != 0 {
                found.insert(bits.trailing_zeros());
                bits &= bits - 1;
            }
            continue;
        }
        if !seen.insert((term, under)) {
            continue;
        }
        parts.clear();
        parts.of_term(cx, term)?;
        for &(ix, past) in &parts.vars {
            note(ix, under.saturating_add(past), &mut found);
        }
        if let Some(Term::Meta(meta)) = cx.store().term(term) {
            scope(meta, &mut found);
        }
        for child in &parts.terms {
            let under = under.saturating_add(child.binders);
            // A leaf, a node `each_child` gives no child, names at most
            // itself, so it is read here and never enters the list or
            // `seen`.
            match cx.store().term(child.term) {
                Some(Term::Var(ix)) => note(ix.0, under, &mut found),
                Some(Term::Meta(meta)) => scope(meta, &mut found),
                Some(
                    Term::Global(..)
                    | Term::TypeCon(..)
                    | Term::Ctor(..)
                    | Term::Sort(..)
                    | Term::Nat(_)
                    | Term::Integer(..)
                    | Term::Str(_)
                    | Term::Decided(_),
                ) => {}
                _ => todo.push((child.term, under)),
            }
        }
    }
    Ok(found)
}

/// The class a call of a function that does not reduce has, given `count`
/// arguments: the class of the sort its type ends in, when that type is a
/// function type of `count` binders to a sort with a class written
/// (`lang.md` 1.3). A sort that admits every type says nothing.
fn declared_sort(store: &TermStore, ty: TermId, count: u32) -> Option<Class> {
    let Some(Term::Pi(telescope, result, _)) = store.term(ty) else {
        return None;
    };
    if store.telescope_len(telescope) != count {
        return None;
    }
    match store.term(result)? {
        Term::Sort(_, SortClass::Zero) => Some(Class::Zero),
        Term::Sort(_, SortClass::One) => Some(Class::One),
        Term::Sort(_, SortClass::Many) => Some(Class::Many),
        Term::Sort(_, SortClass::Tracked) => Some(Class::Tracked),
        _ => None,
    }
}
