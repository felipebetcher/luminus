//! The kernel's values: what a term evaluates to, with de Bruijn levels and
//! closures. They are simpler than the checker's: no glued forms, no
//! metavariables, and a stuck `match` is an elimination waiting in a spine.

use std::rc::Rc;

use lus_core::ids::{Class, CtorId, DecidedId, FixId, GlobalId, Ix, Lvl, MatchId, StrId};
use lus_core::ids::{TelescopeId, TermId, TypeConId};
use lus_core::integer::IntegerType;
use lus_core::term::{Binder, PiClass, SortClass};
use num_bigint::BigUint;

use crate::level::Level;

/// A value, shared. Cloning one copies a pointer.
#[derive(Clone, Debug)]
pub struct Value(Rc<ValueKind>);

impl Value {
    /// A value of this shape.
    pub fn new(kind: ValueKind) -> Self {
        Value(Rc::new(kind))
    }

    /// The shape of the value.
    pub fn kind(&self) -> &ValueKind {
        &self.0
    }

    /// The variable at level `lvl`, with nothing waiting on it.
    pub fn var(lvl: Lvl) -> Self {
        Value::new(ValueKind::Var(lvl, Vec::new()))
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

/// The level of the first variable that stands for a binder inside a
/// `Closure::Value`. No context is that deep, so such a variable never meets
/// a variable of a context.
pub const FIRST_PLACEHOLDER: u32 = 1 << 31;

/// The shapes a value takes. Functions and tuples are n-ary, as the terms
/// are (`lang.md` 2.3).
#[derive(Debug)]
pub enum ValueKind {
    /// A variable, with the eliminations waiting on it.
    Var(Lvl, Spine),
    /// A global with no body, an opaque one, or a transparent one not unfolded
    /// yet, with the eliminations waiting on it.
    Global(GlobalId, Spine),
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
    Tuple(Vec<Value>),
    /// A type former applied to its parameters and then its indices.
    TypeCon(TypeConId, Vec<Value>),
    /// A constructor applied to the parameters of its type and then its
    /// fields.
    Ctor(CtorId, Vec<Value>),
    /// A closed natural number, in binary (`lang.md` 2.12).
    Nat(BigUint),
    /// A machine integer.
    U64(u64),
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
    Decided(DecidedId, Spine),
    /// The type `Array(T, n)`: the element type and the length, a `Nat`
    /// (`lang.md` 2.10).
    Array(Value, Value),
    /// A `Part` literal in lowest terms, neither number zero, so two
    /// literals that are one fraction are one value (`lang.md` 2.11).
    Part(BigUint, BigUint),
    /// The type of the frame mark of the cell at that address (`lang.md`
    /// 2.10): the right to end the cell of a local.
    Frame(Value),
    /// The address of the field of that number of the record at that
    /// address (`lang.md` 2.10).
    FieldAt(Value, u32),
    /// The bytes of a string literal, a `Str`: what the literal is in an
    /// erased position (`lang.md` 2.11).
    Bytes(StrId),
    /// The fact `Frozen` that holds of a string literal.
    FrozenStr(StrId),
}

/// The eliminations waiting on a stuck head, first one first.
pub type Spine = Vec<Elim>;

/// One elimination of a spine.
#[derive(Clone, Debug)]
pub enum Elim {
    /// A call with every argument.
    App(Vec<Value>),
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
/// made in one scope share it.
#[derive(Clone, Debug, Default)]
pub struct Env(Option<Rc<EnvCell>>);

/// One variable of an environment and the ones bound before it.
#[derive(Debug)]
struct EnvCell {
    value: Value,
    rest: Env,
    len: u32,
}

impl Env {
    /// The environment with no variable.
    pub fn new() -> Self {
        Env(None)
    }

    /// This environment with one more variable, bound last.
    pub fn push(&self, value: Value) -> Self {
        let len = self.len().saturating_add(1);
        Env(Some(Rc::new(EnvCell {
            value,
            rest: self.clone(),
            len,
        })))
    }

    /// How many variables are in scope.
    pub fn len(&self) -> u32 {
        self.0.as_ref().map_or(0, |cell| cell.len)
    }

    /// True when no variable is in scope.
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// The value of the variable that the index `ix` means, or `None` when it
    /// reaches past the environment.
    pub fn get(&self, ix: Ix) -> Option<&Value> {
        let mut at = self.0.as_deref()?;
        for _ in 0..ix.0 {
            at = at.rest.0.as_deref()?;
        }
        Some(&at.value)
    }

    /// This environment with `values` bound after it, the first one first.
    pub fn extend(&self, values: &[Value]) -> Self {
        let mut env = self.clone();
        for value in values {
            env = env.push(value.clone());
        }
        env
    }

    /// The variable bound last and the environment before it, or `None` when
    /// no variable is in scope.
    pub fn split(&self) -> Option<(&Value, &Env)> {
        self.0.as_deref().map(|cell| (&cell.value, &cell.rest))
    }

    /// The value of every variable, the last bound first.
    pub fn values(&self) -> Vec<Value> {
        let mut out = Vec::with_capacity(self.len() as usize);
        let mut at = self;
        while let Some((value, rest)) = at.split() {
            out.push(value.clone());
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
    /// parts of an `Array`, the type of a frame mark, or the address of a
    /// field. Any other value has none.
    pub fn memory_parts(&self) -> Vec<Value> {
        match self.kind() {
            ValueKind::Array(elem, len) => vec![elem.clone(), len.clone()],
            ValueKind::Frame(at) | ValueKind::FieldAt(at, _) => vec![at.clone()],
            _ => Vec::new(),
        }
    }
}

// A long environment dropped by the default recursive `Drop` would use one
// frame of stack for each variable, so the list is taken apart in a loop.
impl Drop for Env {
    fn drop(&mut self) {
        let mut next = self.0.take();
        while let Some(cell) = next {
            match Rc::try_unwrap(cell) {
                Ok(mut cell) => next = cell.rest.0.take(),
                Err(_) => break,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn number(n: u64) -> Value {
        Value::new(ValueKind::U64(n))
    }

    fn read(value: Option<&Value>) -> Option<u64> {
        match value?.kind() {
            ValueKind::U64(n) => Some(*n),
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
            .map_or((None, 0), |(v, r)| (read(Some(v)), r.len()));
        assert_eq!((last, rest), (Some(3), 2));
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
    fn a_long_environment_is_dropped_without_a_deep_stack() {
        let mut env = Env::new();
        for n in 0..200_000 {
            env = env.push(number(n));
        }
        assert_eq!(env.len(), 200_000);
        drop(env);
    }
}
