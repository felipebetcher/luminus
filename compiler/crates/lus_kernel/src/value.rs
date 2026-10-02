//! The kernel's values: what a term evaluates to, with de Bruijn levels and
//! closures. They are simpler than the checker's: no glued forms, no
//! metavariables, and a stuck `match` is an elimination waiting in a spine.

use std::rc::Rc;

use lus_core::ids::{Class, CtorId, DecidedId, FixId, GlobalId, Ix, Lvl, MatchId, StrId};
use lus_core::ids::{TelescopeId, TermId, TypeConId};
use lus_core::term::{Binder, LendKind, PiClass, SortClass};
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
    /// The type `Ref e` of a reader of the cell at the place (`lang.md`
    /// 4.6): the type the cell holds and the cell.
    Ref(Value, PlaceValue),
    /// The type `Mut e` of the owner of the cell at the place for a while:
    /// the type the cell holds and the cell.
    Mut(Value, PlaceValue),
    /// `ref place` or `mut place` as a value: the address of a cell.
    Lent(LendKind, PlaceValue),
    /// A place as a term of the prelude's `Place`.
    Place(PlaceValue),
    /// An operation on a cell that evaluation cannot run, with the
    /// eliminations waiting on it.
    Memory(MemoryHead, Spine),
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

/// A place whose parts are evaluated: what a `Place` of the store names under
/// an environment (`lang.md` 2.10). A local is named by its level, so a place
/// means the same cell under any longer environment.
#[derive(Clone, Debug)]
pub enum PlaceValue {
    /// The cell of the local at that level.
    Cell(Lvl),
    /// A variable of type `Place`, by its value: a variable, or the stuck
    /// term that stands for one.
    Abstract(Value),
    /// The cell a pointer in that place points to.
    Val(Rc<PlaceValue>),
    /// A field of the record that place holds, by its number.
    Proj(Rc<PlaceValue>, u32),
    /// A cell of the array that place holds, at that index.
    Index(Rc<PlaceValue>, Value),
    /// A place a stuck term of type `Place` stands for.
    Term(Value),
    /// The place of static data.
    Static,
}

/// What an operation on a cell is, when it is stuck.
///
/// A cell's content changes at each write, and each write binds a new twin
/// (`lang.md` 2.10). So a stuck `Val` or read stands for the content at one
/// time: under no twin of the cell at all, or at the twin it waited on, the
/// innermost twin in scope that keys the cell, a cell under it or a place
/// it lies under. Two of them are one value only at the same time.
#[derive(Clone, Debug)]
pub enum MemoryHead {
    /// The content of the cell a pointer or a lend in this place points to,
    /// with no twin of the cell in scope.
    Val(PlaceValue),
    /// A read of the cell at the place, with no twin of the cell in scope.
    Read(PlaceValue),
    /// The content of the cell a pointer or a lend in this place points to,
    /// at the twin it waited on: the variable of that twin's binder.
    ValAt(PlaceValue, Value),
    /// A read of the cell at the place, at the twin it waited on, which is
    /// not full: the variable of that twin's binder.
    ReadAt(PlaceValue, Value),
    /// A write of the value into the cell at the place.
    Write(PlaceValue, Value),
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
    /// The place whose content this variable is, when it is a twin.
    twin_of: Option<Rc<PlaceValue>>,
    /// The cell the variable's type says it lends, when its type is a lend.
    lends: Option<Rc<PlaceValue>>,
    /// The local whose cell this variable's cell is, when the variable is a
    /// field of a tuple being built and the field is that local.
    cell_of: Option<Lvl>,
    /// The content of the cell this twin stands for, when it is not the
    /// variable itself: a twin that holds the value of a full cell, not
    /// its content, stands for `.Init` of that value.
    content: Option<Value>,
}

impl Env {
    /// The environment with no variable.
    pub fn new() -> Self {
        Env(None)
    }

    /// This environment with one more variable, bound last.
    pub fn push(&self, value: Value) -> Self {
        self.push_noted(value, None, None)
    }

    /// This environment with one more variable, bound last, that is the twin
    /// of `place`: the content of that cell from here on. The place is
    /// resolved first, so a twin of `p.deref` with `p` a lend is a twin of the
    /// cell the lend names.
    pub fn push_twin(&self, value: Value, place: PlaceValue) -> Self {
        let place = self.resolve(&place);
        self.push_noted(value, Some(Rc::new(place)), None)
    }

    /// This environment with one more variable, bound last, with what is
    /// known of it besides its value: the place it is a twin of, and the
    /// cell its type says it lends.
    pub fn push_noted(
        &self,
        value: Value,
        twin_of: Option<Rc<PlaceValue>>,
        lends: Option<Rc<PlaceValue>>,
    ) -> Self {
        let len = self.len().saturating_add(1);
        Env(Some(Rc::new(EnvCell {
            value,
            rest: self.clone(),
            len,
            twin_of,
            lends,
            cell_of: None,
            content: None,
        })))
    }

    /// This environment with one more variable, bound last, that is the twin
    /// of `place` and holds the value of the full cell: the content of the
    /// cell is `content`, `.Init` of the variable (`lang.md` 2.14).
    pub fn push_twin_holding(&self, value: Value, place: PlaceValue, content: Value) -> Self {
        let place = self.resolve(&place);
        let len = self.len().saturating_add(1);
        Env(Some(Rc::new(EnvCell {
            value,
            rest: self.clone(),
            len,
            twin_of: Some(Rc::new(place)),
            lends: None,
            cell_of: None,
            content: Some(content),
        })))
    }

    /// This environment with one more variable, bound last, that is the
    /// local at `local` given as a field of a tuple: a place that names the
    /// field's cell names the local's (`lang.md` 2.10, 4.6).
    pub fn push_cell_of(&self, value: Value, local: Lvl) -> Self {
        let len = self.len().saturating_add(1);
        Env(Some(Rc::new(EnvCell {
            value,
            rest: self.clone(),
            len,
            twin_of: None,
            lends: None,
            cell_of: Some(local),
            content: None,
        })))
    }

    /// The cell a place of the variable at `lvl` names: that of the local the
    /// variable stands for, when it is one, and its own otherwise.
    pub fn cell_of(&self, lvl: Lvl) -> Lvl {
        self.node_at(lvl)
            .and_then(|cell| cell.cell_of)
            .unwrap_or(lvl)
    }

    /// The place the variable at level `lvl` is a twin of, and the cell its
    /// type says it lends, when it has them.
    pub fn notes(&self, lvl: Lvl) -> (Option<Rc<PlaceValue>>, Option<Rc<PlaceValue>>) {
        match self.node_at(lvl) {
            Some(cell) => (cell.twin_of.clone(), cell.lends.clone()),
            None => (None, None),
        }
    }

    /// What the variable bound last is a twin of, and the cell its type says
    /// it lends.
    pub fn top_notes(&self) -> (Option<Rc<PlaceValue>>, Option<Rc<PlaceValue>>) {
        match self.0.as_deref() {
            Some(cell) => (cell.twin_of.clone(), cell.lends.clone()),
            None => (None, None),
        }
    }

    fn node_at(&self, lvl: Lvl) -> Option<&EnvCell> {
        let ix = self.len().checked_sub(1)?.checked_sub(lvl.0)?;
        let mut at = self.0.as_deref()?;
        for _ in 0..ix {
            at = at.rest.0.as_deref()?;
        }
        Some(at)
    }

    /// The same place, with every `Val` of a variable that holds a lend
    /// replaced by the cell the lend names: by the type of the variable when
    /// it says one, and by the value of the variable, or of a field of a
    /// tuple it holds, when that is a lend (`lang.md` 2.10, 4.6). A place that names its own cell is unchanged.
    pub fn resolve(&self, place: &PlaceValue) -> PlaceValue {
        match place {
            PlaceValue::Val(inner) => {
                let inner = self.resolve(inner);
                if let PlaceValue::Cell(lvl) = &inner
                    && let Some(cell) = self.node_at(*lvl)
                    && let Some(named) = &cell.lends
                {
                    return (**named).clone();
                }
                if let Some(held) = self.value_at(&inner)
                    && let ValueKind::Lent(_, target) = held.kind()
                {
                    return self.resolve(target);
                }
                PlaceValue::Val(Rc::new(inner))
            }
            PlaceValue::Proj(inner, field) => {
                PlaceValue::Proj(Rc::new(self.resolve(inner)), *field)
            }
            PlaceValue::Index(inner, index) => {
                PlaceValue::Index(Rc::new(self.resolve(inner)), index.clone())
            }
            other => other.clone(),
        }
    }

    /// The value held at a path of a local: the local's value, or a field of
    /// a tuple it holds. `None` for any other place, or a field of a value
    /// that is no tuple yet.
    fn value_at(&self, place: &PlaceValue) -> Option<Value> {
        match place {
            PlaceValue::Cell(lvl) => self.node_at(*lvl).map(|cell| cell.value.clone()),
            PlaceValue::Proj(inner, field) => match self.value_at(inner)?.kind() {
                ValueKind::Tuple(fields) => fields.get(*field as usize).cloned(),
                _ => None,
            },
            _ => None,
        }
    }

    /// The innermost twin of the cell at `place`: the value its content is
    /// bound to, or `None` when no variable is a twin of it. Every operation
    /// on a cell binds a new twin after it, so the innermost is the content
    /// now (`lang.md` 2.10).
    pub fn twin(&self, place: &PlaceValue) -> Option<Value> {
        self.twin_at(place).map(|(_, value)| value)
    }

    /// The level of the innermost twin of the cell at `place`, and its value,
    /// as [`Env::twin`] finds it. A newer twin of a place the cell lies under,
    /// or of a cell under it, ends the search with `None`: the write changed
    /// what the cells under it are, or a part of this cell, so a twin bound
    /// before it says nothing. So does a newer twin keyed at a place a stuck
    /// `match` computes, which may be any cell in scope (`lang.md` 2.10).
    pub fn twin_at(&self, place: &PlaceValue) -> Option<(Lvl, Value)> {
        let place = self.resolve(place);
        let mut at = self.0.as_deref();
        while let Some(cell) = at {
            if let Some(of) = &cell.twin_of {
                if of.same_cell(&place) {
                    let content = cell.content.as_ref().unwrap_or(&cell.value);
                    return Some((Lvl(cell.len.saturating_sub(1)), content.clone()));
                }
                if place.is_under(of) || of.is_under(&place) || of.names_any_cell() {
                    return None;
                }
            }
            at = cell.rest.0.as_deref();
        }
        None
    }

    /// The level of the twin an operation on the cell at `place` waits on:
    /// the innermost twin in scope keyed at that cell, at a place the cell
    /// lies under, at a cell under it, or at a place a stuck `match`
    /// computes. `None` when no twin in scope is any of them. It is where
    /// [`Env::twin_at`] stops its search.
    pub fn waited_on(&self, place: &PlaceValue) -> Option<Lvl> {
        let place = self.resolve(place);
        let mut at = self.0.as_deref();
        while let Some(cell) = at {
            if let Some(of) = &cell.twin_of
                && (of.same_cell(&place)
                    || place.is_under(of)
                    || of.is_under(&place)
                    || of.names_any_cell())
            {
                return Some(Lvl(cell.len.saturating_sub(1)));
            }
            at = cell.rest.0.as_deref();
        }
        None
    }

    /// The indices of every `Index` step on the array at `array` in the keys
    /// of the twins in scope, newest first. The search stops at a twin of the
    /// array or of a place it lies under, and at a twin keyed at a place a
    /// stuck `match` computes: a twin bound before it is no longer found.
    pub fn index_twins(&self, array: &PlaceValue) -> Vec<Value> {
        let mut out = Vec::new();
        let mut at = self.0.as_deref();
        while let Some(cell) = at {
            if let Some(of) = &cell.twin_of {
                if of.same_cell(array) || array.is_under(of) || of.names_any_cell() {
                    break;
                }
                out.extend(of.indices_on(array));
            }
            at = cell.rest.0.as_deref();
        }
        out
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

impl PlaceValue {
    /// True when both name the same cell by what is known without computing:
    /// the same variable, the same fields, and indices that are the same
    /// number or the same variable. An index nothing decides finds no twin,
    /// and the content stays stuck.
    pub fn same_cell(&self, other: &PlaceValue) -> bool {
        match (self, other) {
            (PlaceValue::Cell(one), PlaceValue::Cell(two)) => one == two,
            (PlaceValue::Abstract(one), PlaceValue::Abstract(two))
            | (PlaceValue::Term(one), PlaceValue::Term(two)) => same_index(one, two),
            (PlaceValue::Val(one), PlaceValue::Val(two)) => one.same_cell(two),
            (PlaceValue::Proj(one, first), PlaceValue::Proj(two, second)) => {
                first == second && one.same_cell(two)
            }
            (PlaceValue::Index(one, first), PlaceValue::Index(two, second)) => {
                one.same_cell(two) && same_index(first, second)
            }
            // Static data is no cell: nothing writes it, and two places
            // of it are never known to be one (`lang.md` 4.6).
            _ => false,
        }
    }

    /// True when this place lies strictly under `other`: `other` is one of
    /// its prefixes and not the place itself.
    pub fn is_under(&self, other: &PlaceValue) -> bool {
        let mut current = self;
        loop {
            current = match current {
                PlaceValue::Val(inner)
                | PlaceValue::Proj(inner, _)
                | PlaceValue::Index(inner, _) => inner,
                PlaceValue::Cell(_)
                | PlaceValue::Abstract(_)
                | PlaceValue::Term(_)
                | PlaceValue::Static => return false,
            };
            if current.same_cell(other) {
                return true;
            }
        }
    }
}

impl PlaceValue {
    /// The index of every `Index` step of this place that is on the array at
    /// `array`, outermost first.
    pub fn indices_on(&self, array: &PlaceValue) -> Vec<Value> {
        let mut out = Vec::new();
        let mut current = self;
        loop {
            current = match current {
                PlaceValue::Val(inner) | PlaceValue::Proj(inner, _) => inner,
                PlaceValue::Index(inner, index) => {
                    if inner.same_cell(array) {
                        out.push(index.clone());
                    }
                    inner
                }
                PlaceValue::Cell(_)
                | PlaceValue::Abstract(_)
                | PlaceValue::Term(_)
                | PlaceValue::Static => break,
            };
        }
        out.reverse();
        out
    }

    /// Every `Index` step of this place, as the array it is on and the index.
    pub fn index_steps(&self) -> Vec<(PlaceValue, Value)> {
        let mut out = Vec::new();
        let mut current = self;
        loop {
            current = match current {
                PlaceValue::Val(inner) | PlaceValue::Proj(inner, _) => inner,
                PlaceValue::Index(inner, index) => {
                    out.push(((**inner).clone(), index.clone()));
                    inner
                }
                PlaceValue::Cell(_)
                | PlaceValue::Abstract(_)
                | PlaceValue::Term(_)
                | PlaceValue::Static => break,
            };
        }
        out
    }

    /// The place this one starts from: a variable, an identity, a stuck
    /// `match` of places, or static data.
    pub fn root(&self) -> &PlaceValue {
        let mut current = self;
        loop {
            current = match current {
                PlaceValue::Val(inner)
                | PlaceValue::Proj(inner, _)
                | PlaceValue::Index(inner, _) => inner,
                root => return root,
            };
        }
    }

    /// True when the place starts from a stuck `match` of places: its
    /// branches may name any cell in scope, so a twin keyed at it hides
    /// every twin bound before it.
    pub fn names_any_cell(&self) -> bool {
        matches!(self.root(), PlaceValue::Term(_))
    }

    /// The values a place holds: an abstract variable, the indices, and the
    /// stuck term of a place computed by a `match`.
    pub fn values(&self) -> Vec<Value> {
        match self {
            PlaceValue::Abstract(value) | PlaceValue::Term(value) => vec![value.clone()],
            PlaceValue::Val(inner) | PlaceValue::Proj(inner, _) => inner.values(),
            PlaceValue::Index(inner, index) => {
                let mut all = inner.values();
                all.push(index.clone());
                all
            }
            PlaceValue::Cell(_) | PlaceValue::Static => Vec::new(),
        }
    }
}

impl MemoryHead {
    /// The place the operation names.
    pub fn place(&self) -> &PlaceValue {
        match self {
            MemoryHead::Val(cell)
            | MemoryHead::Read(cell)
            | MemoryHead::ValAt(cell, _)
            | MemoryHead::ReadAt(cell, _)
            | MemoryHead::Write(cell, _) => cell,
        }
    }
}

impl Value {
    /// The values a memory value holds directly, apart from its spine: the
    /// parts of an `Array`, a `Ref`, a `Mut`, a lend, a place, a stuck
    /// operation on a cell, the type of a frame mark, or the address of a
    /// field. Any other value has none.
    pub fn memory_parts(&self) -> Vec<Value> {
        match self.kind() {
            ValueKind::Array(elem, len) => vec![elem.clone(), len.clone()],
            ValueKind::Frame(at) | ValueKind::FieldAt(at, _) => vec![at.clone()],
            ValueKind::Ref(ty, cell) | ValueKind::Mut(ty, cell) => {
                let mut all = vec![ty.clone()];
                all.extend(cell.values());
                all
            }
            ValueKind::Lent(_, cell) | ValueKind::Place(cell) => cell.values(),
            ValueKind::Memory(head, _) => {
                let mut all = head.place().values();
                match head {
                    MemoryHead::Write(_, other)
                    | MemoryHead::ValAt(_, other)
                    | MemoryHead::ReadAt(_, other) => all.push(other.clone()),
                    MemoryHead::Val(_) | MemoryHead::Read(_) => {}
                }
                all
            }
            _ => Vec::new(),
        }
    }
}

/// True when the two values are one number, one variable, or one constructor
/// of such: the equality that needs no reduction.
pub fn same_index(one: &Value, two: &Value) -> bool {
    if one.same(two) {
        return true;
    }
    match (one.kind(), two.kind()) {
        (ValueKind::Nat(a), ValueKind::Nat(b)) => a == b,
        (ValueKind::U64(a), ValueKind::U64(b)) => a == b,
        (ValueKind::Var(a, s), ValueKind::Var(b, t)) => a == b && s.is_empty() && t.is_empty(),
        (ValueKind::Ctor(a, xs), ValueKind::Ctor(b, ys)) => {
            a == b && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same_index(x, y))
        }
        _ => false,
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
