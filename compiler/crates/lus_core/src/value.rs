//! The values of the core: what a term evaluates to. Evaluation is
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
//! **Lists of values are `Rc<[Value]>`**, so a clone of a value is one step.
//! With a `Vec` the clone of a constructor copied every field and the field's
//! fields, and a unary `add` was quadratic.
//!
//! The crate is single-threaded, so the glued part of an `Unfold` is a shared
//! cell with the work to run: `Lazy`. **A cache is an inference rule**, so the
//! cell knows what its value rests on: see `Lazy::get`.

use std::cell::Cell;
use std::fmt;
use std::rc::Rc;

use crate::arith::rational::Rational;
use crate::error::CoreError;
use crate::eval::{Cx, DefStamp};
use crate::ids::{Class, CtorId, DecidedId, FixId, GlobalId, Ix, LetId, LevelId, Lvl, MatchId};
use crate::ids::{MetaId, Name, StrId, TelescopeId, TermId, TypeConId};
use crate::integer::IntegerType;
use crate::nat::BigUint;
use crate::term::{LendKind, PiClass, SortClass};

/// What a term evaluates to. A value is in weak head normal form only after
/// `force`: `Unfold`, a solved `Flex` and a defined variable are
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
    /// `Type` at a level, and the types it admits.
    Sort(LevelId, SortClass),
    /// A function type: its telescope and its result, with the environment,
    /// and how it has its class.
    Pi(Closure, PiClass),
    /// A function: its telescope and its body, with the environment.
    Lam(Closure),
    /// A tuple type, and the class written in front of it. The closure's body
    /// is the `TupleTy` term itself, which nothing reads as a body.
    TupleTy(Closure, Option<Class>),
    /// A tuple: the type it was written with, and every field. The type is
    /// evaluated only if someone quotes the tuple; conversion ignores it.
    Tuple(Lazy<Value>, Rc<[Value]>),
    /// An inductive type former applied to its parameters and then its
    /// indices. It may hold fewer than it takes.
    TypeCon(TypeConId, Rc<[Value]>),
    /// A constructor applied to the parameters of its type and then its
    /// fields. It may hold fewer than it takes, and never more.
    Ctor(CtorId, Rc<[Value]>),
    /// A closed natural number, in binary (`lang.md` 2.11).
    Nat(BigUint),
    /// A machine integer of type `u64`.
    U64(u64),
    /// A literal of an integer type that is not `u64`: the type and the
    /// bits (`lang.md` 2.11).
    Integer(IntegerType, u64),
    /// A string literal, by the id the store interned it under.
    Str(StrId),
    /// The array type `[T; n]`: the element type and the length.
    Array(Rc<(Value, Value)>),
    /// The type `ref T` or `mut T`: the type of the cell and the cell
    /// (`lang.md` 4.6).
    Lent(LendKind, Rc<(Value, PlaceValue)>),
    /// A concrete place, where a term of the prelude's `Place` is expected.
    Place(Rc<PlaceValue>),
}

/// A place whose parts are evaluated: what a `Place` of the store names under
/// one environment.
#[derive(Clone, Debug)]
pub enum PlaceValue {
    /// A local or a parameter, by the position of its binder in the
    /// environment it was read in. A cell is its binder and never the value
    /// the binder holds: `y = x` makes two cells that hold one value, so the
    /// twin map, conversion and quoting all read the position (`lang.md`
    /// 4.6).
    Cell(Lvl),
    /// A variable of type `Place`, by its value.
    Abstract(Value),
    /// The cell a pointer in that place points to.
    Val(Rc<PlaceValue>),
    /// A field of the record that place holds, by its number.
    Proj(Rc<PlaceValue>, u32, Name),
    /// A cell of the array that place holds, at that index.
    Index(Rc<PlaceValue>, Value),
    /// A place a term gives that evaluation could not reduce to one: a stuck
    /// `match` whose branches are places.
    Term(Value),
    /// The place of static data. It names no cell and overlaps nothing.
    Static,
}

impl PlaceValue {
    /// True when both name one cell by the positions of their binders: the
    /// test the twin map runs, which needs no conversion. An index is the same
    /// only when both are the same closed number or the same variable, so an
    /// index nothing decides finds no twin and the content stays stuck.
    pub fn same_cell(&self, other: &PlaceValue) -> bool {
        match (self, other) {
            (PlaceValue::Cell(one), PlaceValue::Cell(two)) => one == two,
            (PlaceValue::Abstract(one), PlaceValue::Abstract(two)) => same_index(one, two),
            (PlaceValue::Val(one), PlaceValue::Val(two)) => one.same_cell(two),
            (PlaceValue::Proj(one, first, _), PlaceValue::Proj(two, second, _)) => {
                first == second && one.same_cell(two)
            }
            (PlaceValue::Index(one, first), PlaceValue::Index(two, second)) => {
                same_index(first, second) && one.same_cell(two)
            }
            // Static data names no cell, so it is no cell twice, and a stuck
            // term names one that is not known.
            _ => false,
        }
    }
}

impl PlaceValue {
    /// True when `other` lies strictly under this place: it is reached from
    /// it through `Val`, `Proj` or `Index`, however many steps.
    pub fn is_under(&self, other: &PlaceValue) -> bool {
        let mut current = other;
        loop {
            current = match current {
                PlaceValue::Val(inner)
                | PlaceValue::Proj(inner, ..)
                | PlaceValue::Index(inner, _) => inner,
                PlaceValue::Cell(_)
                | PlaceValue::Abstract(_)
                | PlaceValue::Term(_)
                | PlaceValue::Static => return false,
            };
            if self.same_cell(current) {
                return true;
            }
        }
    }

    /// True when `other` is a part of the content of this place: a field or
    /// an element of it, however deep, reached through no `Val`. The cell a
    /// pointer points to is no part of the cell that holds the pointer.
    pub fn holds(&self, other: &PlaceValue) -> bool {
        let mut current = other;
        loop {
            current = match current {
                PlaceValue::Proj(inner, ..) | PlaceValue::Index(inner, _) => inner,
                _ => return false,
            };
            if self.same_cell(current) {
                return true;
            }
        }
    }

    /// True when the two places may be one cell, or one may lie inside the
    /// other, for all the twin map knows: they differ only at indices that
    /// are not the same closed number or variable, or at a stuck term. Two
    /// cells of one array at indices nothing tells apart may be one cell.
    pub fn may_be(&self, other: &PlaceValue) -> bool {
        let mine = self.steps();
        let theirs = other.steps();
        let (Some(my_root), Some(their_root)) = (mine.first(), theirs.first()) else {
            return false;
        };
        let roots = match (my_root, their_root) {
            (PlaceValue::Term(_), _) | (_, PlaceValue::Term(_)) => return true,
            (one, two) => one.same_cell(two),
        };
        if !roots {
            return false;
        }
        for (one, two) in mine.iter().zip(theirs.iter()).skip(1) {
            match (one, two) {
                (PlaceValue::Val(_), PlaceValue::Val(_)) => {}
                (PlaceValue::Proj(_, first, _), PlaceValue::Proj(_, second, _)) => {
                    if first != second {
                        return false;
                    }
                }
                (PlaceValue::Index(_, first), PlaceValue::Index(_, second)) => {
                    if apart_numbers(first, second) {
                        return false;
                    }
                }
                // A place that goes on in another way is not the same path:
                // the typing of places keeps one shape per cell.
                _ => return false,
            }
        }
        true
    }

    /// The place and every place it is reached from, from the root outwards.
    fn steps(&self) -> Vec<&PlaceValue> {
        let mut found = vec![self];
        let mut current = self;
        loop {
            current = match current {
                PlaceValue::Val(inner)
                | PlaceValue::Proj(inner, ..)
                | PlaceValue::Index(inner, _) => inner,
                _ => break,
            };
            found.push(current);
        }
        found.reverse();
        found
    }

    /// The root of the place: the cell, the abstract place, the term or the
    /// static data every step of it starts from.
    pub fn root(&self) -> &PlaceValue {
        let mut current = self;
        loop {
            current = match current {
                PlaceValue::Val(inner)
                | PlaceValue::Proj(inner, ..)
                | PlaceValue::Index(inner, _) => inner,
                root => return root,
            };
        }
    }

    /// True when the place stands on a term that did not reduce to a place:
    /// it may name any cell its branches name.
    pub fn is_unknown(&self) -> bool {
        matches!(self.root(), PlaceValue::Term(_))
    }

    /// Every value the place holds, from its binder outwards: the variable
    /// of its cell or the value of its abstract place, then each index. A walk
    /// that looks for a variable or a meta reads these.
    pub fn values(&self) -> Vec<Value> {
        let mut found = Vec::new();
        let mut current = self;
        let mut indices = Vec::new();
        loop {
            match current {
                PlaceValue::Cell(level) => {
                    found.push(Value::var(*level));
                    break;
                }
                PlaceValue::Abstract(value) | PlaceValue::Term(value) => {
                    found.push(value.clone());
                    break;
                }
                PlaceValue::Static => break,
                PlaceValue::Val(inner) | PlaceValue::Proj(inner, ..) => current = inner,
                PlaceValue::Index(inner, index) => {
                    indices.push(index.clone());
                    current = inner;
                }
            }
        }
        found.extend(indices.into_iter().rev());
        found
    }
}

impl MemoryHead {
    /// Every value the operation holds: those of its place, then the value
    /// written.
    pub fn values(&self) -> Vec<Value> {
        match self {
            MemoryHead::Val(place)
            | MemoryHead::Read(place)
            | MemoryHead::ValAt(place, _)
            | MemoryHead::ReadAt(place, _)
            | MemoryHead::Lend(_, place) => place.values(),
            MemoryHead::Write(place, value) => {
                let mut found = place.values();
                found.push(value.clone());
                found
            }
        }
    }
}

/// True when two values are one variable or one closed number, read without
/// forcing: the cheap equality the twin map uses for an index.
fn same_index(one: &Value, two: &Value) -> bool {
    match (one, two) {
        (Value::Rigid(Head::Var(first), left), Value::Rigid(Head::Var(second), right)) => {
            first == second && left.is_empty() && right.is_empty()
        }
        (Value::Nat(first), Value::Nat(second)) => first == second,
        (Value::U64(first), Value::U64(second)) => first == second,
        (Value::Integer(ty, first), Value::Integer(same, second)) => ty == same && first == second,
        _ => false,
    }
}

/// True when two indices are closed numbers that differ.
fn apart_numbers(one: &Value, two: &Value) -> bool {
    match (one, two) {
        (Value::Nat(first), Value::Nat(second)) => first != second,
        (Value::U64(first), Value::U64(second)) => first != second,
        (Value::Integer(ty, first), Value::Integer(same, second)) => ty == same && first != second,
        _ => false,
    }
}

/// A memory operation that evaluation cannot run: it waits on the place it
/// names (`lang.md` 2.10).
#[derive(Clone, Debug)]
pub enum MemoryHead {
    /// The content of the cell a pointer or a lend in this place points to,
    /// when the environment holds no twin for it: the place of the pointer.
    /// Facts equate it.
    Val(PlaceValue),
    /// A runtime read of the cell, whose content is not known to be full.
    Read(PlaceValue),
    /// `Val` under a twin: the content of the cell a pointer in this place
    /// points to, where the twin bound at the level stopped the search for
    /// it. A cell's content changes at each write, so the operation is
    /// the content at the time of that twin (`lang.md` 2.10).
    ValAt(PlaceValue, Lvl),
    /// `Read` under a twin: a read of the cell, whose content the twin
    /// bound at the level does not know to be full. It is the read at the
    /// time of that twin (`lang.md` 2.10).
    ReadAt(PlaceValue, Lvl),
    /// A runtime write of the value into the cell.
    Write(PlaceValue, Value),
    /// `ref place` or `mut place`.
    Lend(LendKind, PlaceValue),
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
    /// A hole the checker decided. It has nothing to compute and
    /// its goal is closed, so it carries no environment; two of them are
    /// convertible whatever their ids (`lang.md` 3.1).
    Decided(DecidedId),
    /// A memory operation, which erased evaluation leaves as it is.
    Memory(Rc<MemoryHead>),
    /// What a binding whose value is a call that is no term names: a new
    /// value that only its type speaks of (rule 6 of `lang.md` 1.3). It is
    /// the binding and the environment it was read in, so two bindings are
    /// two values whatever they call, and it never unfolds.
    Bound(LetId, Env),
    /// A built-in form of memory (`lang.md` 2.10), with its parts evaluated.
    /// Nothing computes on one.
    Form(Rc<FormValue>),
}

/// A built-in form of memory with its parts evaluated: what `Form` of the
/// terms is under one environment.
#[derive(Clone, Debug)]
pub enum FormValue {
    /// A part, in lowest terms, so that `2/4` and `1/2` are one value.
    Part(Rational),
    /// The cell of a local of that type.
    Cell(Value),
    /// The type of the frame mark of the cell at that address.
    Frame(Value),
    /// The end of a cell: its frame mark and the access to it.
    End(Value, Value),
    /// The address of a field of the record at that address.
    Field(Value, u32, Name),
    /// The cut by field of that access.
    Cut(Value),
    /// The mend of an access to a record: its content, then the shell and
    /// what stands for each field.
    Mend(Value, Rc<[Value]>),
    /// The bytes of a string literal.
    Bytes(StrId),
    /// The fact `Frozen` of a string literal.
    Frozen(StrId),
}

impl FormValue {
    /// Every value the form holds, in the order it is written. A walk that
    /// looks for a variable or a meta reads these.
    pub fn values(&self) -> Vec<Value> {
        match self {
            FormValue::Part(_) | FormValue::Bytes(_) | FormValue::Frozen(_) => Vec::new(),
            FormValue::Cell(part)
            | FormValue::Frame(part)
            | FormValue::Field(part, ..)
            | FormValue::Cut(part) => vec![part.clone()],
            FormValue::End(frame, access) => vec![frame.clone(), access.clone()],
            FormValue::Mend(content, parts) => {
                let mut found = vec![content.clone()];
                found.extend(parts.iter().cloned());
                found
            }
        }
    }
}

/// What a glued value would unfold to if someone asked. A variable with a
/// local definition is not one of these: it stays `Rigid` and `force` looks it
/// up, because when the variable is evaluated the definition may not be in
/// force yet.
#[derive(Clone, Debug)]
pub enum UnfoldHead {
    /// A transparent global with a body.
    Global(GlobalId),
    /// A transparent `Fix`, with the environment it was made in.
    Fix(FixId, Env),
}

/// The arguments of one call. They are shared, so putting them on a spine and
/// keeping them for a glued call costs a pointer copy.
pub type Args = Rc<[Value]>;

/// One thing that waits on a stuck value.
#[derive(Clone, Debug)]
pub enum Elim {
    /// A call with every argument.
    App(Args),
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
    /// The place this value is the content of, when its binder is a twin.
    /// It sits behind an `Rc` so that a node that is no twin grows by one
    /// word only.
    twin_of: Option<Rc<TwinOf>>,
    /// The local this value is, when a telescope binder was given a bare
    /// variable: a place of the binder names that local's cell.
    cell_of: Option<Lvl>,
    /// The type of the variable this value is, when whoever brought the
    /// binder into scope said it: what a call through the variable is read
    /// by (rule 6 of `lang.md` 1.3).
    ty: Option<Rc<Value>>,
    /// How many values this cell and the ones under it hold.
    len: u32,
    rest: Env,
}

/// The cell a twin binder is the content of, and, for a binder that holds
/// the value inside a full cell, the content `.Init(v)` it stands for
/// (`lang.md` 2.14).
#[derive(Debug)]
struct TwinOf {
    place: PlaceValue,
    held: Option<Value>,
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
        self.push_with(value, None)
    }

    /// The environment with one more value, the content of the cell at the
    /// place: a twin, which `twin` finds again.
    pub fn push_twin(&self, value: Value, place: PlaceValue) -> Env {
        let place = self.resolved(&place).unwrap_or(place);
        self.push_with(value, Some(Rc::new(TwinOf { place, held: None })))
    }

    /// The environment with one more value, the value inside the full cell
    /// at the place: the twin of that cell is `content`, its `.Init`, which
    /// `twin` finds (`lang.md` 2.14).
    pub fn push_twin_holding(&self, value: Value, content: Value, place: PlaceValue) -> Env {
        let place = self.resolved(&place).unwrap_or(place);
        let twin = TwinOf {
            place,
            held: Some(content),
        };
        self.push_with(value, Some(Rc::new(twin)))
    }

    /// The environment with one more value, a variable given to a binder
    /// of a telescope: a place of that binder names the cell of the local at
    /// `local` (`lang.md` 2.10 and 4.6).
    pub fn push_cell_of(&self, value: Value, local: Lvl) -> Env {
        Env(Some(Rc::new(Node {
            value,
            twin_of: None,
            cell_of: Some(local),
            ty: None,
            len: self.len().saturating_add(1),
            rest: self.clone(),
        })))
    }

    /// The environment with every value of `values`, the first one
    /// outermost, where a bare variable stands for that local's cell as well
    /// as its value (`lang.md` 2.10 and 4.6).
    pub fn extend_cells(&self, values: impl IntoIterator<Item = Value>) -> Env {
        let mut env = self.clone();
        for value in values {
            env = match &value {
                Value::Rigid(Head::Var(local), spine) if spine.is_empty() => {
                    let local = *local;
                    env.push_cell_of(value, local)
                }
                _ => env.push(value),
            };
        }
        env
    }

    /// The local a binder at that position stands for as a cell, when it was
    /// given a bare variable.
    pub fn cell_of(&self, position: Lvl) -> Option<Lvl> {
        let back = self.len().checked_sub(1)?.checked_sub(position.0)?;
        let mut at = self.0.as_deref()?;
        for _ in 0..back {
            at = at.rest.0.as_deref()?;
        }
        at.cell_of
    }

    fn push_with(&self, value: Value, twin_of: Option<Rc<TwinOf>>) -> Env {
        Env(Some(Rc::new(Node {
            value,
            twin_of,
            cell_of: None,
            ty: None,
            len: self.len().saturating_add(1),
            rest: self.clone(),
        })))
    }

    /// The innermost twin of the cell at the place: the value its content is
    /// bound to, or `None` when no binder of the environment is its twin.
    /// Every operation on a cell binds a new twin after it, so the innermost
    /// one is the content now (`lang.md` 2.10).
    ///
    /// A newer twin of a place the cell lies under ends the search with
    /// `None`: writing a pointer, or an element of an array, changes what the
    /// cells under it are, so a twin bound before that write says nothing
    /// about them now.
    ///
    /// A newer twin of a field or an element of the place ends it too: the
    /// content of the place is then partly that twin's, which a twin bound
    /// before it does not hold. A newer twin keyed at a place a stuck term
    /// gives may be any cell, so it ends every search.
    pub fn twin(&self, place: &PlaceValue) -> Option<&Value> {
        self.twin_at(place).map(|(_, value)| value)
    }

    /// The innermost twin of the cell at the place, as [`Env::twin`] finds
    /// it, with the level of its binder: the type of that binder is the type
    /// the cell holds now (`lang.md` 2.10).
    pub fn twin_at(&self, place: &PlaceValue) -> Option<(Lvl, &Value)> {
        self.twin_entry(place)
            .map(|(level, content, _)| (level, content))
    }

    /// The innermost twin of the cell at the place, as [`Env::twin_at`]
    /// finds it, and whether its binder holds the value inside the full cell
    /// rather than the content: its type is then the type of the cell, not
    /// `Content` of it (`lang.md` 2.14).
    pub fn twin_entry(&self, place: &PlaceValue) -> Option<(Lvl, &Value, bool)> {
        let resolved = self.resolved(place);
        let place = resolved.as_ref().unwrap_or(place);
        let mut current = self;
        loop {
            let node = current.0.as_deref()?;
            if let Some(twin) = node.twin_of.as_ref() {
                let of = &twin.place;
                if of.same_cell(place) {
                    let content = twin.held.as_ref().unwrap_or(&node.value);
                    let holds = twin.held.is_some();
                    return Some((Lvl(node.len.saturating_sub(1)), content, holds));
                }
                if of.is_under(place) || place.holds(of) || of.is_unknown() {
                    return None;
                }
            }
            current = &node.rest;
        }
    }

    /// The level of the innermost twin that decides what the cell at the
    /// place holds now: its own twin, or a newer twin of a place it lies
    /// under, of a part of it, or of a cell that may be it. `None` when no
    /// twin of the environment touches the cell. A stuck read of the cell
    /// is the read at the time of that twin (`lang.md` 2.10).
    pub fn waited_on(&self, place: &PlaceValue) -> Option<Lvl> {
        let resolved = self.resolved(place);
        let place = resolved.as_ref().unwrap_or(place);
        let mut current = self;
        loop {
            let node = current.0.as_deref()?;
            if let Some(of) = node.twin_of.as_ref().map(|twin| &twin.place)
                && (of.same_cell(place)
                    || of.is_under(place)
                    || place.holds(of)
                    || of.is_unknown()
                    || place.may_be(of))
            {
                return Some(Lvl(node.len.saturating_sub(1)));
            }
            current = &node.rest;
        }
    }

    /// The environment with one more value, a variable of that type.
    pub fn push_typed(&self, value: Value, ty: Value) -> Env {
        Env(Some(Rc::new(Node {
            value,
            twin_of: None,
            cell_of: None,
            ty: Some(Rc::new(ty)),
            len: self.len().saturating_add(1),
            rest: self.clone(),
        })))
    }

    /// The type of the variable bound at a level, when it was said.
    pub fn type_at(&self, level: Lvl) -> Option<&Value> {
        let mut back = self.len().checked_sub(1)?.checked_sub(level.0)?;
        let mut current = self;
        loop {
            let node = current.0.as_deref()?;
            if back == 0 {
                return node.ty.as_deref();
            }
            back -= 1;
            current = &node.rest;
        }
    }

    /// The value bound at a level, as it was pushed and without forcing it.
    pub fn at_level(&self, level: Lvl) -> Option<&Value> {
        let back = self.len().checked_sub(1)?.checked_sub(level.0)?;
        self.lookup(Ix(back))
    }

    /// The place with every `Val` of a cell that holds a lend replaced by the
    /// cell the lend names: the cell a lend points to is the place its type
    /// names, and the value of a lend is that place (`lang.md` 4.6). `None`
    /// when nothing changes. Only a lend that is already a value is seen; one
    /// behind a definition is seen by evaluation, which forces.
    pub fn resolved(&self, place: &PlaceValue) -> Option<PlaceValue> {
        match place {
            PlaceValue::Val(inner) => {
                let moved = self.resolved(inner);
                if let PlaceValue::Cell(level) = moved.as_ref().unwrap_or(inner)
                    && let Some(Value::Rigid(Head::Memory(operation), spine)) =
                        self.at_level(*level)
                    && spine.is_empty()
                    && let MemoryHead::Lend(_, target) = &**operation
                {
                    return Some(target.clone());
                }
                moved.map(|inner| PlaceValue::Val(Rc::new(inner)))
            }
            PlaceValue::Proj(inner, field, name) => self
                .resolved(inner)
                .map(|inner| PlaceValue::Proj(Rc::new(inner), *field, *name)),
            PlaceValue::Index(inner, index) => self
                .resolved(inner)
                .map(|inner| PlaceValue::Index(Rc::new(inner), index.clone())),
            PlaceValue::Cell(_)
            | PlaceValue::Abstract(_)
            | PlaceValue::Term(_)
            | PlaceValue::Static => None,
        }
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

/// A value that was computed, and what it rests on.
struct Cache<T> {
    value: T,
    /// `None`: the work read no local definition, so the value holds wherever
    /// it is used. `Some(stamp)`: it holds only while that definition is in
    /// force.
    rests_on: Option<DefStamp>,
}

/// A value that is computed the first time someone asks for it, and then kept.
///
/// A cache is an inference rule, so the cell knows what its value rests on.
/// The work of a glued call reads the local definitions of `Cx`:
/// `add(a, b)` is `7` while `a` is `3` and `b` is `4`, and stuck once
/// the branch that said so is left. So `get` watches the count of reads: a
/// work that read none is kept for good, and one that read some is kept with
/// the stamp of the innermost definition in force and used again only while
/// that very definition is still there.
pub struct Lazy<T: 'static> {
    cell: Rc<Cell<Option<Cache<T>>>>,
    /// `None` when the cell was filled at the start.
    work: Option<Work<T>>,
}

impl<T: Clone + 'static> Lazy<T> {
    /// A value that `work` computes when someone first asks.
    pub fn new(work: impl Fn(&Cx, u32) -> Result<T, CoreError> + 'static) -> Lazy<T> {
        Lazy {
            cell: Rc::new(Cell::new(None)),
            work: Some(Rc::new(work)),
        }
    }

    /// A value that is already there and rests on nothing.
    pub fn ready(value: T) -> Lazy<T> {
        Lazy {
            cell: Rc::new(Cell::new(Some(Cache {
                value,
                rests_on: None,
            }))),
            work: None,
        }
    }

    /// The value, computed now if the cell holds none that still stands. Every
    /// copy of this `Lazy` shares the answer.
    pub fn get(&self, cx: &Cx, depth: u32) -> Result<T, CoreError> {
        if let Some(value) = self.peek(cx) {
            return Ok(value);
        }
        // A `Lazy` with no work and an empty cell cannot be made here: `ready`
        // fills the cell and `new` gives the work.
        let work = self.work.as_ref().ok_or(CoreError::Malformed)?;
        let before = cx.def_reads();
        let value = work(cx, depth)?;
        let rests_on = if cx.def_reads() == before {
            None
        } else {
            match cx.innermost_def() {
                Some(stamp) => Some(stamp),
                // A read means a definition was in force, so this cannot
                // happen. Keeping nothing is the safe answer if it ever does.
                None => return Ok(value),
            }
        };
        self.cell.set(Some(Cache {
            value: value.clone(),
            rests_on,
        }));
        Ok(value)
    }

    /// The value when it has been computed and still stands, and `None`
    /// otherwise. It is what lets a printer show a glued value without forcing
    /// it, and what says whether `get` has work to do.
    pub fn peek(&self, cx: &Cx) -> Option<T> {
        // The cell is taken and put back: a `Content` cannot lend what it holds,
        // and a `RefCell` would fail if the work asked for this very value
        // again. Here that call finds an empty cell and computes it again.
        let cache = self.cell.take()?;
        let value = match cache.rests_on {
            None => Some(cache.value.clone()),
            // Reading a value that rests on a definition is a read of that
            // definition, so the cell around this one is stamped too.
            Some(stamp) if cx.def_is_live(stamp) => {
                cx.count_def_read();
                Some(cache.value.clone())
            }
            // The definition it rested on is gone: the work runs again.
            Some(_) => None,
        };
        if value.is_some() {
            self.cell.set(Some(cache));
        }
        value
    }
}

impl<T: 'static> Lazy<T> {
    /// True when the cell holds a value, whatever it rests on. Only the
    /// `Debug` form asks.
    fn is_computed(&self) -> bool {
        let cache = self.cell.take();
        let held = cache.is_some();
        self.cell.set(cache);
        held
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
        out.write_str(if self.is_computed() {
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
        assert!(lazy.peek(&cx).is_some());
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
        assert!(lazy.peek(&cx).is_none());
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(4));
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(4));
        // A copy shares the answer with the one it was copied from.
        assert_eq!(as_u64(lazy.clone().get(&cx, 0).ok().as_ref()), Some(4));
        assert_eq!(runs.get(), 1);
    }

    /// A work that says how many times it ran and reads what the variable at
    /// level 0 is defined as, as `force` does.
    fn reading_work(
        runs: &Rc<Cell<u32>>,
    ) -> impl Fn(&Cx, u32) -> Result<Value, CoreError> + 'static {
        let runs = Rc::clone(runs);
        move |cx: &Cx, depth: u32| {
            runs.set(runs.get().saturating_add(1));
            crate::eval::force_at(cx, Value::var(Lvl(0)), depth)
        }
    }

    #[test]
    fn a_value_that_rests_on_no_definition_is_computed_once() {
        let mut cx = Cx::default();
        let runs = Rc::new(Cell::new(0u32));
        let counted = Rc::clone(&runs);
        let lazy = Lazy::new(move |_: &Cx, _| {
            counted.set(counted.get() + 1);
            Ok(nat(4))
        });
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(4));
        // A definition comes and goes and the value stands through both.
        cx.push_def(Lvl(0), nat(9));
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(4));
        assert!(cx.pop_def());
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(4));
        assert_eq!(runs.get(), 1);
    }

    #[test]
    fn a_value_that_read_a_definition_is_computed_again_once_it_is_gone() {
        let mut cx = Cx::default();
        let runs = Rc::new(Cell::new(0u32));
        let lazy = Lazy::new(reading_work(&runs));

        cx.push_def(Lvl(0), nat(3));
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(3));
        // While that definition is in force the answer is kept.
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(3));
        assert_eq!(runs.get(), 1);

        // Once it is gone the work runs again, and the answer is the variable
        // itself. A value that rests on nothing holds everywhere, so a
        // definition pushed after it does not make the work run a third time:
        // whoever forces the variable reads the definition then.
        assert!(cx.pop_def());
        assert!(matches!(
            lazy.get(&cx, 0),
            Ok(Value::Rigid(Head::Var(_), _))
        ));
        assert_eq!(runs.get(), 2);
        cx.push_def(Lvl(0), nat(5));
        assert!(matches!(
            lazy.get(&cx, 0),
            Ok(Value::Rigid(Head::Var(_), _))
        ));
        assert_eq!(runs.get(), 2);
    }

    #[test]
    fn a_definition_at_the_same_place_is_another_definition() {
        let mut cx = Cx::default();
        let runs = Rc::new(Cell::new(0u32));
        let lazy = Lazy::new(reading_work(&runs));
        cx.push_def(Lvl(0), nat(3));
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(3));
        // Another branch pushes at the same place with another value: the
        // number it was pushed with differs, so the cache does not stand.
        assert!(cx.pop_def());
        cx.push_def(Lvl(0), nat(5));
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(5));
        assert_eq!(runs.get(), 2);
    }

    #[test]
    fn a_cell_that_reads_a_stamped_cell_is_stamped_too() {
        let mut cx = Cx::default();
        let inner_runs = Rc::new(Cell::new(0u32));
        let outer_runs = Rc::new(Cell::new(0u32));
        let inner = Lazy::new(reading_work(&inner_runs));
        let counted = Rc::clone(&outer_runs);
        let nested = inner.clone();
        let outer = Lazy::new(move |cx: &Cx, depth: u32| {
            counted.set(counted.get() + 1);
            nested.get(cx, depth)
        });

        cx.push_def(Lvl(0), nat(3));
        assert_eq!(as_u64(outer.get(&cx, 0).ok().as_ref()), Some(3));
        assert_eq!((inner_runs.get(), outer_runs.get()), (1, 1));
        // The outer cell read no definition itself, only the inner one, and
        // that read counts: both are kept while the definition is in force.
        assert_eq!(as_u64(outer.get(&cx, 0).ok().as_ref()), Some(3));
        assert_eq!((inner_runs.get(), outer_runs.get()), (1, 1));

        assert!(cx.pop_def());
        cx.push_def(Lvl(0), nat(5));
        assert_eq!(as_u64(outer.get(&cx, 0).ok().as_ref()), Some(5));
        assert_eq!((inner_runs.get(), outer_runs.get()), (2, 2));
    }

    #[test]
    fn a_lazy_that_fails_reports_and_does_not_keep_an_answer() {
        let cx = Cx::default();
        let lazy: Lazy<Value> = Lazy::new(|_, _| Err(CoreError::BadId));
        assert_eq!(lazy.get(&cx, 0).err(), Some(CoreError::BadId));
        assert!(lazy.peek(&cx).is_none());
    }
}
