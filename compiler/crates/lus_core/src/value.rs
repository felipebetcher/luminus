//! The values of the core (m2.md A5): what a term evaluates to. Evaluation is
//! normalization by evaluation with glued values, so no substitution on a term
//! happens anywhere in the crate.
//!
//! **The environment is a persistent list**: one cons cell behind an `Rc`.
//! Extending it costs one allocation and sharing it costs a pointer copy,
//! which is what every closure does at every binder. An `Rc<Vec<Value>>` would
//! instead copy the whole vector at each binder, since a closure keeps the
//! environment it was made in while the caller goes on extending its own. A
//! lookup walks the list, and a context is short: the cost is on the operation
//! that is rare, not on the one that happens at every node.
//!
//! The crate is single-threaded, so the glued part of an `Unfold` is an
//! `Rc<OnceCell<Value>>` with the work to run: `Lazy`.

use std::cell::OnceCell;
use std::fmt;
use std::rc::Rc;

use crate::error::CoreError;
use crate::eval::Cx;
use crate::ids::{CtorId, FixId, GlobalId, Ix, LevelId, Lvl, MatchId};
use crate::ids::{MetaId, Name, StrId, TelescopeId, TermId, TypeConId};
use crate::nat::BigUint;

/// What a term evaluates to. A value is in weak head normal form only after
/// `force` (m2.md A6): `Unfold`, a solved `Flex` and a defined variable are
/// what `force` sees through.
#[derive(Clone, Debug)]
pub enum Value {
    /// A variable or a stuck thing, with the eliminations that wait on it.
    Rigid(Head, Spine),
    /// An unsolved metavariable, with the eliminations that wait on it.
    Flex(MetaId, Spine),
    /// Glued: the call as it was written, and what it unfolds to. Printing,
    /// and conversion in its first attempt, read the head and the spine and
    /// never force the third part.
    Unfold(UnfoldHead, Spine, Lazy<Value>),
    /// `Type` at a level.
    Sort(LevelId),
    /// A function type: its telescope and its result, with the environment.
    Pi(Closure),
    /// A function: its telescope and its body, with the environment.
    Lam(Closure),
    /// A tuple type, and the self name the source gave it. The closure's body
    /// is the `TupleTy` term itself, which nothing reads as a body.
    TupleTy(Closure, Option<Name>),
    /// A tuple: the type it was written with, and every field. The type is
    /// evaluated only if someone quotes the tuple; conversion ignores it
    /// (m2.md A3).
    Tuple(Lazy<Value>, Vec<Value>),
    /// An inductive type former applied to its parameters and then its
    /// indices. It may hold fewer than it takes.
    TypeCon(TypeConId, Vec<Value>),
    /// A constructor applied to the parameters of its type and then its
    /// fields. It may hold fewer than it takes.
    Ctor(CtorId, Vec<Value>),
    /// A closed natural number, in binary (`lang.md` 2.11).
    Nat(BigUint),
    /// A machine integer.
    U64(u64),
    /// A string literal, by the id the store interned it under.
    Str(StrId),
}

impl Value {
    /// The value of a variable that nothing has defined.
    pub fn var(level: Lvl) -> Value {
        Value::Rigid(Head::Var(level), Spine::new())
    }
}

/// What a stuck value is stuck on.
#[derive(Clone, Debug)]
pub enum Head {
    /// A local variable, by de Bruijn level.
    Var(Lvl),
    /// A global with no body, or an opaque one.
    Global(GlobalId),
    /// An opaque `Fix`: a loop that is `unbounded`, which never unfolds. The
    /// environment is the one it was made in, so that quoting can write it
    /// back out.
    Fix(FixId, Env),
}

/// What a glued value would unfold to if someone asked.
#[derive(Clone, Debug)]
pub enum UnfoldHead {
    /// A transparent global with a body.
    Global(GlobalId),
    /// A transparent `Fix`, with the environment it was made in.
    Fix(FixId, Env),
    /// A variable that a `match` gave a local definition (m2.md A7).
    LocalDef(Lvl),
}

/// One thing that waits on a stuck value.
#[derive(Clone, Debug)]
pub enum Elim {
    /// A call with every argument.
    App(Vec<Value>),
    /// A field by its number; the name rides along for printing.
    Proj(u32, Name),
    /// A `match` whose scrutinee is this value, with the environment its
    /// branches need. The branches are not evaluated until a constructor
    /// arrives.
    Match(MatchId, Env),
}

/// The eliminations that wait on a stuck value, the first one applied first.
pub type Spine = Vec<Elim>;

/// A telescope and a body, with the environment they are read in.
#[derive(Clone, Debug)]
pub struct Closure {
    /// What the binders of the telescope stand on.
    pub env: Env,
    /// The binders.
    pub telescope: TelescopeId,
    /// The body, under every binder.
    pub body: TermId,
}

/// The values the free variables of a term stand for, innermost first. It is a
/// persistent list, so extending it is cheap and sharing it is free.
#[derive(Clone, Default, Debug)]
pub struct Env(Option<Rc<Node>>);

/// One cell of the list.
#[derive(Debug)]
struct Node {
    value: Value,
    /// How many values this cell and the ones under it hold.
    len: u32,
    rest: Env,
}

impl Env {
    /// An environment that holds nothing.
    pub fn empty() -> Env {
        Env(None)
    }

    /// How many values it holds.
    pub fn len(&self) -> u32 {
        self.0.as_ref().map_or(0, |node| node.len)
    }

    /// True when it holds nothing.
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// The level a new binder over this environment would have.
    pub fn level(&self) -> Lvl {
        Lvl(self.len())
    }

    /// The environment with one more value, innermost. The old one stays
    /// valid, which is what lets a closure keep it.
    pub fn push(&self, value: Value) -> Env {
        Env(Some(Rc::new(Node {
            value,
            len: self.len().saturating_add(1),
            rest: self.clone(),
        })))
    }

    /// The environment with every value of `values`, the first one outermost.
    pub fn extend(&self, values: impl IntoIterator<Item = Value>) -> Env {
        let mut env = self.clone();
        for value in values {
            env = env.push(value);
        }
        env
    }

    /// What the variable at this index stands for, or `None` when the index
    /// reaches past the environment.
    pub fn lookup(&self, ix: Ix) -> Option<&Value> {
        let mut current = self;
        let mut left = ix.0;
        loop {
            let node = current.0.as_deref()?;
            if left == 0 {
                return Some(&node.value);
            }
            left -= 1;
            current = &node.rest;
        }
    }
}

/// What a `Lazy` runs to get its value: the context to read, and the depth it
/// is called at, so that a chain of unfoldings counts against `MAX_DEPTH` like
/// any other recursion.
type Work<T> = Rc<dyn Fn(&Cx, u32) -> Result<T, CoreError>>;

/// A value that is computed the first time someone asks for it, and then kept.
pub struct Lazy<T: 'static> {
    cell: Rc<OnceCell<T>>,
    /// `None` when the cell was filled at the start.
    work: Option<Work<T>>,
}

impl<T: Clone + 'static> Lazy<T> {
    /// A value that `work` computes when someone first asks.
    pub fn new(work: impl Fn(&Cx, u32) -> Result<T, CoreError> + 'static) -> Lazy<T> {
        Lazy {
            cell: Rc::new(OnceCell::new()),
            work: Some(Rc::new(work)),
        }
    }

    /// A value that is already there.
    pub fn ready(value: T) -> Lazy<T> {
        let cell = OnceCell::new();
        let _ = cell.set(value);
        Lazy {
            cell: Rc::new(cell),
            work: None,
        }
    }

    /// The value, computed now if this is the first call. Every copy of this
    /// `Lazy` shares the answer.
    pub fn get(&self, cx: &Cx, depth: u32) -> Result<T, CoreError> {
        if let Some(value) = self.cell.get() {
            return Ok(value.clone());
        }
        // A `Lazy` with no work and an empty cell cannot be made here: `ready`
        // fills the cell and `new` gives the work.
        let work = self.work.as_ref().ok_or(CoreError::Malformed)?;
        let value = work(cx, depth)?;
        // The work may have asked for this very value again. Then the cell is
        // already filled with an equal value and this one is dropped.
        let _ = self.cell.set(value.clone());
        Ok(value)
    }

    /// The value when it has been computed, and `None` before that. It is what
    /// lets a printer show a glued value without forcing it.
    pub fn peek(&self) -> Option<&T> {
        self.cell.get()
    }
}

// The work is a closure, so neither trait can be derived.
impl<T: 'static> Clone for Lazy<T> {
    fn clone(&self) -> Self {
        Lazy {
            cell: Rc::clone(&self.cell),
            work: self.work.clone(),
        }
    }
}

impl<T: 'static> fmt::Debug for Lazy<T> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(if self.cell.get().is_some() {
            "<forced>"
        } else {
            "<lazy>"
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nat(value: u64) -> Value {
        Value::U64(value)
    }

    fn as_u64(value: Option<&Value>) -> Option<u64> {
        match value {
            Some(Value::U64(value)) => Some(*value),
            _ => None,
        }
    }

    #[test]
    fn an_empty_environment_holds_nothing() {
        let env = Env::empty();
        assert!(env.is_empty());
        assert_eq!(env.len(), 0);
        assert_eq!(env.level(), Lvl(0));
        assert!(env.lookup(Ix(0)).is_none());
    }

    #[test]
    fn the_last_value_pushed_is_the_first_index() {
        let env = Env::empty().push(nat(1)).push(nat(2));
        assert_eq!(as_u64(env.lookup(Ix(0))), Some(2));
        assert_eq!(as_u64(env.lookup(Ix(1))), Some(1));
        assert_eq!(env.len(), 2);
        assert_eq!(env.level(), Lvl(2));
    }

    #[test]
    fn an_index_past_the_environment_gives_nothing() {
        let env = Env::empty().push(nat(1));
        assert!(env.lookup(Ix(1)).is_none());
        assert!(env.lookup(Ix(9)).is_none());
    }

    #[test]
    fn extending_keeps_the_order_it_was_given() {
        // The first value of the list is the outermost binder, so it has the
        // largest index, as a telescope does.
        let env = Env::empty().extend([nat(1), nat(2), nat(3)]);
        assert_eq!(as_u64(env.lookup(Ix(0))), Some(3));
        assert_eq!(as_u64(env.lookup(Ix(2))), Some(1));
    }

    #[test]
    fn the_old_environment_stays_after_a_push() {
        let outer = Env::empty().push(nat(1));
        let inner = outer.push(nat(2));
        assert_eq!(outer.len(), 1);
        assert_eq!(inner.len(), 2);
        assert_eq!(as_u64(outer.lookup(Ix(0))), Some(1));
    }

    #[test]
    fn a_lazy_that_is_ready_needs_no_work() {
        let cx = Cx::default();
        let lazy = Lazy::ready(nat(7));
        assert!(lazy.peek().is_some());
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(7));
    }

    #[test]
    fn a_lazy_runs_its_work_once_and_keeps_the_answer() {
        let cx = Cx::default();
        let runs = Rc::new(std::cell::Cell::new(0u32));
        let counter = Rc::clone(&runs);
        let lazy = Lazy::new(move |_, _| {
            counter.set(counter.get() + 1);
            Ok(nat(4))
        });
        assert!(lazy.peek().is_none());
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(4));
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(4));
        // A copy shares the answer with the one it was copied from.
        assert_eq!(as_u64(lazy.clone().get(&cx, 0).ok().as_ref()), Some(4));
        assert_eq!(runs.get(), 1);
    }

    #[test]
    fn a_lazy_that_fails_reports_and_does_not_keep_an_answer() {
        let cx = Cx::default();
        let lazy: Lazy<Value> = Lazy::new(|_, _| Err(CoreError::BadId));
        assert_eq!(lazy.get(&cx, 0).err(), Some(CoreError::BadId));
        assert!(lazy.peek().is_none());
    }
}
