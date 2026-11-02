//! The values of the core: what a term evaluates to. Evaluation is
//! normalization by evaluation with glued values, so no substitution on a term
//! happens anywhere in the crate.
//!
//! **The environment is a skew-binary random-access list** (Okasaki, *Purely
//! Functional Data Structures*, 9.3). Extending it costs one allocation and
//! sharing it costs a pointer copy, which is what every closure does at every
//! binder. An `Rc<Vec<Value>>` would instead copy the whole vector at each
//! binder, since a closure keeps the environment it was made in while the
//! caller goes on extending its own. A cons list has the same cheap push, but
//! reading a variable walks one cell per binder above it, so a body with `n`
//! locals pays `n` per read. Here a read is `O(log n)`.
//!
//! **Lists of values are a shared [`ThinRc`]**, so a clone of a value is one
//! step, and a list is one word in the value that holds it.
//! With a `Vec` the clone of a constructor copied every field and the field's
//! fields, and a unary `add` was quadratic.
//!
//! The crate is single-threaded, so the glued part of an `Unfold` is a shared
//! cell with the work to run: `Lazy`. **A cache is an inference rule**, so the
//! cell knows what its value rests on: see `Lazy::get`.

use std::cell::{Cell, OnceCell};
use std::fmt;
use std::rc::Rc;

use crate::count;
use crate::error::CoreError;
use crate::eval::{self, Cx, DefStamp};
use crate::ids::{Class, CtorId, DecidedId, FixId, GlobalId, Ix, LetId, LevelId, Lvl, MatchId};
use crate::ids::{MetaId, Name, StrId, TelescopeId, TermId, TypeConId};
use crate::integer::IntegerType;
use crate::meta::ScopeId;
use crate::nat::BigUint;
use crate::term::{PiClass, SortClass};
use crate::thin::ThinRc;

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
    Unfold(UnfoldHead, Spine, Lazy),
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
    Tuple(Lazy, ThinRc<Value>),
    /// An inductive type former applied to its parameters and then its
    /// indices. It may hold fewer than it takes.
    TypeCon(TypeConId, ThinRc<Value>),
    /// A constructor applied to the parameters of its type and then its
    /// fields. It may hold fewer than it takes, and never more.
    Ctor(CtorId, ThinRc<Value>),
    /// A closed natural number, in binary (`lang.md` 2.11).
    Nat(BigUint),
    /// A literal of an integer type: the type and the bits (`lang.md` 2.11).
    Integer(IntegerType, u64),
    /// A string literal, by the id the store interned it under.
    Str(StrId),
    /// The array type `[T; n]`: the element type and the length.
    Array(Rc<(Value, Value)>),
}

impl Value {
    /// The value of a variable that nothing has defined.
    pub fn var(level: Lvl) -> Value {
        Value::Rigid(Head::Var(level), Spine::new())
    }

    /// The global a stuck value is stuck on and what waits on it, glued or
    /// not.
    ///
    /// # Cost
    ///
    /// Constant: it reads the head and the spine of the one value and copies
    /// nothing.
    ///
    /// # Called by
    ///
    /// [`Value::call`], `crate::strict::memory::call_of`.
    pub fn global_spine(&self) -> Option<(GlobalId, &[Elim])> {
        match self {
            Value::Rigid(Head::Global(id), spine) => Some((*id, spine)),
            Value::Unfold(UnfoldHead::Global(id), spine, _) => Some((*id, spine)),
            _ => None,
        }
    }

    /// A global applied once to its arguments, glued or not.
    ///
    /// # Cost
    ///
    /// Constant, through [`Value::global_spine`].
    pub fn call(&self) -> Option<(GlobalId, &[Value])> {
        match self.global_spine()? {
            (id, [Elim::App(args)]) => Some((id, args)),
            _ => None,
        }
    }
}

/// Which value a value is among those alive with it: its tag, the ids it
/// holds, and the address of each shared part it holds, read without going
/// through any. Every part of a value is immutable, so two values with the
/// same identity read the same, while one of them is kept alive to keep the
/// addresses from being reused.
pub type Identity = [usize; 6];

impl Value {
    /// The identity of the value, or `None` for one that holds no shared
    /// part and is written as one node: it is as cheap to quote again as to
    /// look up.
    ///
    /// # Cost
    ///
    /// Constant: it reads the tag of the value and the addresses of the shared
    /// parts it holds one level down, and never walks into them.
    ///
    /// # Invariants
    ///
    /// Two values with the same identity read the same only while one of them
    /// is kept alive, because an address can be reused once its part is freed.
    /// The tables of [`crate::quote::Quoted`] keep a copy of each value they
    /// key on.
    ///
    /// # Called by
    ///
    /// [`crate::quote::unsolved_metas`], `crate::quote::quote_kept`,
    /// `crate::arith::translate::identities`.
    pub(crate) fn identity(&self) -> Option<Identity> {
        let (tag, a, b, c, spine) = match self {
            Value::Rigid(Head::Var(_) | Head::Global(_) | Head::Decided(_), spine)
                if spine.is_empty() =>
            {
                return None;
            }
            Value::Rigid(head, spine) => {
                let (tag, a, b) = match head {
                    Head::Var(level) => (0, level.0 as usize, 0),
                    Head::Global(id) => (1, id.index() as usize, 0),
                    Head::Fix(id, env) => (2, id.index() as usize, env.address()),
                    Head::Decided(id) => (3, id.index() as usize, 0),
                    Head::Bound(id, env) => (4, id.index() as usize, env.address()),
                    Head::Form(form) => (5, Rc::as_ptr(form).addr(), 0),
                };
                (tag, a, b, 0, Some(spine))
            }
            Value::Flex(meta, spine) => (6, meta.index() as usize, 0, 0, Some(spine)),
            // The cell is made with the call, so it tells the call apart.
            Value::Unfold(_, spine, lazy) => (7, lazy.address(), 0, 0, Some(spine)),
            Value::Pi(closure, class) => {
                let (a, b, c) = closure.identity();
                (8 + *class as usize, a, b, c, None)
            }
            Value::Lam(closure) => {
                let (a, b, c) = closure.identity();
                (11, a, b, c, None)
            }
            Value::TupleTy(closure, class) => {
                let (a, b, c) = closure.identity();
                (
                    12 + class.map_or(0, |class| class as usize + 1),
                    a,
                    b,
                    c,
                    None,
                )
            }
            Value::Tuple(lazy, fields) => (17, lazy.address(), fields.as_ptr().addr(), 0, None),
            Value::TypeCon(_, args) | Value::Ctor(_, args) if args.is_empty() => return None,
            Value::TypeCon(id, args) => (18, id.index() as usize, args.as_ptr().addr(), 0, None),
            Value::Ctor(id, args) => (19, id.index() as usize, args.as_ptr().addr(), 0, None),
            Value::Array(parts) => (20, Rc::as_ptr(parts).addr(), 0, 0, None),
            Value::Sort(..) | Value::Nat(_) | Value::Integer(..) | Value::Str(_) => return None,
        };
        let (d, e) = spine.map_or((0, 0), Spine::identity);
        Some([tag, a, b, c, d, e])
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
    /// The cell of a local of that type.
    Cell(Value),
    /// The type of the frame mark of the cell at that address.
    Frame(Value),
    /// The end of a cell: its frame mark and the access to it.
    End(Value, Value),
    /// The address of a field of the record at that address.
    Field(Value, u32, Name),
    /// The address of a field of a constructor in the cell at that address.
    Arm(Value, CtorId, u32),
    /// The cut by field of that access.
    Cut(Value),
    /// The mend of an access to a record: its content, then the shell and
    /// what stands for each field.
    Mend(Value, ThinRc<Value>),
    /// An empty cell at the other type: the access, then the some-type and
    /// the values of the parameters it leaves out.
    Empty(Value, ThinRc<Value>),
    /// The bytes of a string literal.
    Bytes(StrId),
    /// The fact `Frozen` of a string literal.
    Frozen(StrId),
    /// The address of a constant in read-only static data.
    ConstantRef(GlobalId),
    /// The fact `Frozen` of the address of a constant.
    ConstantFrozen(GlobalId),
    /// The address of a closed value in read-only static data: its type,
    /// then the value.
    ValueRef(Value, Value),
    /// The fact `Frozen` of the address of a closed value.
    ValueFrozen(Value, Value),
    /// A list given for an array, with the proof of its length. Forcing it
    /// gives the list.
    Sized(Value, Value),
}

impl FormValue {
    /// Every value the form holds, in the order it is written. A walk that
    /// looks for a variable or a meta reads these.
    ///
    /// # Cost
    ///
    /// Linear in the number of parts the form holds, at most the parts of a
    /// `Mend`: it builds a new vector and clones each value, a pointer copy per
    /// part. Does not walk into the values.
    ///
    /// # Called by
    ///
    /// [`crate::index_unify::occurs`], `crate::zonk::unsolved_in_value`,
    /// `crate::conv::Conversion::forms`.
    pub fn values(&self) -> Vec<Value> {
        match self {
            FormValue::Bytes(_)
            | FormValue::Frozen(_)
            | FormValue::ConstantRef(_)
            | FormValue::ConstantFrozen(_) => Vec::new(),
            FormValue::ValueRef(ty, value) | FormValue::ValueFrozen(ty, value) => {
                vec![ty.clone(), value.clone()]
            }
            FormValue::Cell(part)
            | FormValue::Frame(part)
            | FormValue::Field(part, ..)
            | FormValue::Arm(part, ..)
            | FormValue::Cut(part) => vec![part.clone()],
            FormValue::End(frame, access) => vec![frame.clone(), access.clone()],
            FormValue::Sized(list, proof) => vec![list.clone(), proof.clone()],
            FormValue::Mend(content, parts) | FormValue::Empty(content, parts) => {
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
    /// A binding of the scope, by its level, glued to its value. It reads
    /// as that value everywhere, but where a branch gave its level a
    /// definition: there it is the constructor the branch takes, in every
    /// value that read the binding (`lang.md` 2.6, 2.7).
    Local(Lvl),
}

/// The arguments of one call. They are shared, so putting them on a spine and
/// keeping them for a glued call costs a pointer copy.
pub type Args = ThinRc<Value>;

/// A former of tokens the checker knows by name: a declared one, a global
/// with no body such as `Access`, or a `type` such as `Device` (`lang.md`
/// 2.4, 4.2). A token of either is found and taken apart the same way, by
/// the former and its arguments.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Former {
    /// A declared former, rigid once applied.
    Global(GlobalId),
    /// A `type`, applied to its parameters and then its indices.
    Type(TypeConId),
}

impl Former {
    /// The former and the arguments of `forced`, a forced value, when it is
    /// a former applied to arguments.
    ///
    /// # Cost
    ///
    /// Constant: it reads the head and the spine, and clones the shared
    /// arguments as a pointer copy.
    ///
    /// # Called by
    ///
    /// [`Former::arguments`], `lus_elab::tokens::open_part`,
    /// `lus_elab::moves::parted_of`.
    pub fn of(forced: &Value) -> Option<(Former, Args)> {
        match forced {
            Value::Rigid(Head::Global(id), spine) => match spine.as_slice() {
                [Elim::App(args)] => Some((Former::Global(*id), args.clone())),
                _ => None,
            },
            Value::TypeCon(id, args) => Some((Former::Type(*id), args.clone())),
            _ => None,
        }
    }

    /// The arguments of `forced`, a forced value, when it is this former
    /// applied to them.
    ///
    /// # Cost
    ///
    /// Constant, through [`Former::of`].
    pub fn arguments(self, forced: &Value) -> Option<Args> {
        match Former::of(forced) {
            Some((former, args)) if former == self => Some(args),
            _ => None,
        }
    }

    /// This former applied to `args`, as it stands once forced.
    ///
    /// # Cost
    ///
    /// Constant: it builds the value of one call from the shared arguments.
    pub fn applied(self, args: Args) -> Value {
        match self {
            Former::Global(id) => Value::Rigid(Head::Global(id), Spine::one(Elim::App(args))),
            Former::Type(id) => Value::TypeCon(id, args),
        }
    }
}

impl From<GlobalId> for Former {
    fn from(id: GlobalId) -> Former {
        Former::Global(id)
    }
}

impl From<TypeConId> for Former {
    fn from(id: TypeConId) -> Former {
        Former::Type(id)
    }
}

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
    /// The values of the scope of the meta at the head, where it is read in
    /// another scope: one for each level its solution may name, the
    /// outermost first (`lang.md` 2.3). It is only ever the first
    /// elimination of a `Flex`; a `Flex` with none reads its scope as it was
    /// where it was made.
    Scope(Args),
}

/// The eliminations that wait on a stuck value, the first one applied first.
///
/// A spine is shared, not copied: a copy of a stuck value counts, and a
/// push onto a short spine makes a new run with one more, since every copy
/// keeps its own. Spines are short and copies are many, so this is the cheap
/// side. Most spines hold one elimination, a call of a global, so that one is
/// kept in place and costs no allocation of its own.
///
/// A spine of [`LONG`] or more eliminations is extended by sharing instead:
/// the new spine holds the one it extends and the elimination after it. The
/// projections that reach a field of a record `n` deep, which a walk over
/// the record pushes one at a time, then cost `n` and not its square, and
/// the spines of the fields on one path share one chain. Such a spine is
/// read as one run the first time something reads it as a slice, and that
/// run is kept with it.
///
/// # Invariants
///
/// [`Run::None`] is an empty spine, [`Run::One`] has exactly one elimination,
/// [`Run::Many`] two or more and [`Run::Long`] more than [`LONG`], in the order
/// they are applied. Every way to build one ([`Spine::push`], [`Extend`],
/// `From<Vec<Elim>>`) keeps that, so no `Many` holds fewer than two, and the
/// `len` and `first` of a `Long` are those of its run.
#[derive(Clone, Default)]
pub struct Spine(Run);

/// How many eliminations a spine holds in one run at most before a push
/// shares it instead of copying it.
const LONG: usize = 8;

/// How a spine holds its eliminations.
#[derive(Clone, Default)]
enum Run {
    #[default]
    None,
    One(Elim),
    /// Two or more, up to [`LONG`] when made by pushes.
    Many(ThinRc<Elim>),
    /// More than [`LONG`]: the spine it extends and one elimination after it.
    Long(Rc<Long>),
}

/// A spine that shares the spine it extends.
struct Long {
    /// The spine extended, which holds at least [`LONG`] eliminations.
    rest: Spine,
    /// The elimination after it.
    last: Elim,
    /// The first elimination of the whole, kept here so that it is read in
    /// constant time.
    first: Elim,
    /// How many eliminations the whole holds.
    len: usize,
    /// The eliminations in one run, made the first time they are read so.
    flat: OnceCell<ThinRc<Elim>>,
}

impl Long {
    /// The eliminations in one run: the run of the nearest spine below that
    /// has one, then each elimination pushed after it. It walks the chain in
    /// a loop, since one may be as long as a record is deep.
    fn run(&self) -> ThinRc<Elim> {
        let mut pushed = vec![&self.last];
        let mut below = &self.rest;
        let base: &[Elim] = loop {
            match &below.0 {
                Run::Long(long) => match long.flat.get() {
                    Some(flat) => break flat,
                    None => {
                        pushed.push(&long.last);
                        below = &long.rest;
                    }
                },
                _ => break below.as_slice(),
            }
        };
        base.iter()
            .chain(pushed.into_iter().rev())
            .cloned()
            .collect()
    }
}

// A chain of shared spines is as long as the pushes that made it, so it is
// let go one link at a time rather than by a recursion as deep as the chain.
impl Drop for Long {
    fn drop(&mut self) {
        let mut next = std::mem::take(&mut self.rest.0);
        while let Run::Long(long) = next {
            match Rc::try_unwrap(long) {
                Ok(mut long) => next = std::mem::take(&mut long.rest.0),
                Err(_) => break,
            }
        }
    }
}

impl Spine {
    /// No elimination.
    pub fn new() -> Spine {
        Spine(Run::None)
    }

    /// One elimination.
    pub fn one(elim: Elim) -> Spine {
        Spine(Run::One(elim))
    }

    /// The eliminations, the first one applied first.
    ///
    /// # Cost
    ///
    /// Constant: it borrows the one elimination or the shared run, and copies
    /// nothing. A shared spine read so for the first time makes its run,
    /// linear in its length, and keeps it; the spines it extends keep none.
    pub fn as_slice(&self) -> &[Elim] {
        match &self.0 {
            Run::None => &[],
            Run::One(elim) => std::slice::from_ref(elim),
            Run::Many(elims) => elims,
            Run::Long(long) => long.flat.get_or_init(|| long.run()),
        }
    }

    /// How many eliminations wait.
    ///
    /// # Cost
    ///
    /// Constant: a shared run keeps its length.
    pub fn len(&self) -> usize {
        match &self.0 {
            Run::None => 0,
            Run::One(_) => 1,
            Run::Many(elims) => elims.len(),
            Run::Long(long) => long.len,
        }
    }

    /// True when no elimination waits.
    pub fn is_empty(&self) -> bool {
        matches!(self.0, Run::None)
    }

    /// The elimination applied first.
    ///
    /// # Cost
    ///
    /// Constant: a shared run keeps its first elimination.
    pub fn first(&self) -> Option<&Elim> {
        match &self.0 {
            Run::None => None,
            Run::One(elim) => Some(elim),
            Run::Many(elims) => elims.first(),
            Run::Long(long) => Some(&long.first),
        }
    }

    /// The elimination applied last.
    ///
    /// # Cost
    ///
    /// Constant: a shared run keeps its last elimination.
    pub fn last(&self) -> Option<&Elim> {
        match &self.0 {
            Run::None => None,
            Run::One(elim) => Some(elim),
            Run::Many(elims) => elims.last(),
            Run::Long(long) => Some(&long.last),
        }
    }

    /// Which spine this is, as two words: no elimination, one elimination
    /// by what it holds, or the address of a run of them.
    fn identity(&self) -> (usize, usize) {
        match &self.0 {
            Run::None => (0, 0),
            Run::One(Elim::App(args)) => (1, args.as_ptr().addr()),
            Run::One(Elim::Proj(field, name)) => (2 | (*field as usize) << 2, name.0 as usize),
            Run::One(Elim::Match(id, env)) => (3 | (id.index() as usize) << 2, env.address()),
            Run::One(Elim::Scope(args)) => (5, args.as_ptr().addr()),
            Run::Many(elims) => (4, elims.as_ptr().addr()),
            Run::Long(long) => (6, Rc::as_ptr(long).addr()),
        }
    }

    /// The spine with one more elimination after the others.
    ///
    /// # Cost
    ///
    /// Constant on an empty spine and on one with one elimination, where it
    /// allocates the run of two. On a spine of two to [`LONG`] it builds a new
    /// run and clones every elimination into it, a pointer copy for each:
    /// linear in the length of the spine, with no sharing of the old run. On
    /// a longer spine it allocates one link that shares the spine: constant,
    /// so a spine built by `k` pushes costs `k`.
    ///
    /// # Called by
    ///
    /// [`crate::eval::apply_at`], [`crate::eval::project_at`],
    /// [`crate::eval::match_value`].
    pub fn push(&mut self, elim: Elim) {
        self.0 = match std::mem::take(&mut self.0) {
            Run::None => Run::One(elim),
            Run::One(first) => Run::Many([first, elim].into_iter().collect()),
            Run::Many(run) if run.len() < LONG => {
                Run::Many(run.iter().cloned().chain([elim]).collect())
            }
            Run::Many(run) => Run::Long(Rc::new(Long {
                first: run[0].clone(),
                len: run.len().saturating_add(1),
                rest: Spine(Run::Many(run)),
                last: elim,
                flat: OnceCell::new(),
            })),
            Run::Long(long) => Run::Long(Rc::new(Long {
                first: long.first.clone(),
                len: long.len.saturating_add(1),
                rest: Spine(Run::Long(long)),
                last: elim,
                flat: OnceCell::new(),
            })),
        };
    }
}

impl std::ops::Deref for Spine {
    type Target = [Elim];

    fn deref(&self) -> &[Elim] {
        self.as_slice()
    }
}

impl fmt::Debug for Spine {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), out)
    }
}

impl From<Vec<Elim>> for Spine {
    fn from(mut elims: Vec<Elim>) -> Spine {
        Spine(match elims.len() {
            0 => Run::None,
            1 => elims.pop().map_or(Run::None, Run::One),
            _ => Run::Many(ThinRc::from(elims)),
        })
    }
}

impl FromIterator<Elim> for Spine {
    fn from_iter<I: IntoIterator<Item = Elim>>(elims: I) -> Spine {
        let mut spine = Spine::new();
        spine.extend(elims);
        spine
    }
}

impl Extend<Elim> for Spine {
    fn extend<I: IntoIterator<Item = Elim>>(&mut self, elims: I) {
        for elim in elims {
            self.push(elim);
        }
    }
}

impl<'a> IntoIterator for &'a Spine {
    type Item = &'a Elim;
    type IntoIter = std::slice::Iter<'a, Elim>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl IntoIterator for Spine {
    type Item = Elim;
    type IntoIter = Elims;

    fn into_iter(self) -> Elims {
        let run = match self.0 {
            Run::Long(long) => Run::Many(ThinRc::clone(long.flat.get_or_init(|| long.run()))),
            run => run,
        };
        Elims { run, at: 0 }
    }
}

/// The eliminations of a spine taken by value. A shared run is read in
/// place, one copy of an elimination at a time, and never copied whole.
pub struct Elims {
    run: Run,
    at: usize,
}

impl Iterator for Elims {
    type Item = Elim;

    fn next(&mut self) -> Option<Elim> {
        match &self.run {
            Run::None => None,
            Run::One(_) => match std::mem::take(&mut self.run) {
                Run::One(elim) => Some(elim),
                _ => None,
            },
            Run::Many(run) => {
                let elim = run.get(self.at).cloned();
                self.at = self.at.saturating_add(1);
                elim
            }
            // A shared spine is read as its run before it is taken.
            Run::Long(_) => None,
        }
    }
}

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

impl Closure {
    /// Which closure this is: its environment by where it is kept, and its
    /// telescope and body by their ids. Kept as a key, the closure is kept
    /// too, so that no other environment takes the address.
    ///
    /// # Cost
    ///
    /// Constant: one address and two ids, and nothing is walked.
    pub(crate) fn identity(&self) -> (usize, usize, usize) {
        (
            self.env.address(),
            self.telescope.index() as usize,
            self.body.index() as usize,
        )
    }
}

/// The values the free variables of a term stand for, innermost first. It is a
/// persistent skew-binary random-access list of blocks: a push is one
/// allocation, whether it brings one value or the arguments of a whole call,
/// a lookup is `O(log n)` in the blocks, and an environment shares every
/// block with the ones pushed onto it.
///
/// The list is a sequence of complete binary trees of blocks whose sizes are
/// `2^k - 1` and grow from the front, where only the first two may be equal.
/// A push either joins those first two under the new block or starts a tree
/// of one. So every node is the root of the first tree at the moment it is
/// pushed, and that is how it is stored: each node is an environment of its
/// own. Its `prev` is the environment it was pushed onto, which is also the
/// first half of its tree, and the second half of its tree is `prev.next`.
///
/// # Invariants
///
/// Every node is the head of an environment of its own: `len` is the number of
/// values of the environment it heads, `prev` is the environment it was pushed
/// onto, and the trees follow the skew-binary sizes, only the first two of
/// which may be equal. Nothing mutates a node once it is made, so a closure
/// that kept an environment sees the same values for ever, and `address` of an
/// environment is its identity while a copy lives. The one exception is
/// [`Spares`], which takes a node back only when no copy of its environment is
/// alive.
///
/// `lineage` of a node says, when it is known, which scope the environment
/// is: the values the elaborator gave the binders of the scope ending at a
/// node of the tree of scopes ([`crate::meta::ScopeId`]), then a run of
/// variables each at its own level. A metavariable made in a scope on that
/// path reads its scope here as it was ([`Env::lineage`]).
#[derive(Clone, Default)]
pub struct Env(Option<Rc<Node>>);

/// Which scope an environment is: the values the elaborator gave the
/// binders of the scope ending at `top`, none where `top` is `None`, then
/// `vars` variables, each at its own level.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Lineage {
    pub top: Option<ScopeId>,
    pub vars: u32,
}

/// One block of the list, and the root of the first tree of the environment
/// it heads.
struct Node {
    held: Held,
    /// How many values the environment this node heads holds.
    len: u32,
    /// Which scope the environment is, when it is known.
    lineage: Option<Lineage>,
    /// How many values the tree rooted here holds.
    count: u32,
    /// How many blocks the tree rooted here holds: `2^k - 1`.
    size: u32,
    /// The environment this node was pushed onto. When `size` is above one,
    /// its first node is the root of the first half of this tree.
    prev: Env,
    /// The trees after this one: `prev` for a tree of one, and what came
    /// after the two joined trees otherwise.
    next: Env,
}

/// What one block holds.
enum Held {
    /// One value, with the type of the variable it is when whoever brought
    /// the binder into scope said it: what a call through the variable is
    /// read by (rule 6 of `lang.md` 1.3).
    One(Value, Option<Rc<Value>>),
    /// The values of a shared run, at least one, the first outermost. The
    /// run is the one its maker holds, so pushing it copies no value. A
    /// variable among them has no said type.
    Many(Args),
}

impl Held {
    /// How many values it holds.
    fn len(&self) -> u32 {
        match self {
            Held::One(..) => 1,
            Held::Many(values) => count(values.len()),
        }
    }

    /// The value `back` places in from its innermost one.
    fn value(&self, back: u32) -> Option<&Value> {
        match self {
            Held::One(value, _) => (back == 0).then_some(value),
            Held::Many(values) => {
                let at = values.len().checked_sub(1)?.checked_sub(back as usize)?;
                values.get(at)
            }
        }
    }

    /// The type of the variable, when it is one and it was said.
    fn ty(&self) -> Option<&Value> {
        match self {
            Held::One(_, ty) => ty.as_deref(),
            Held::Many(_) => None,
        }
    }
}

impl Env {
    /// An environment that holds nothing.
    pub fn empty() -> Env {
        Env(None)
    }

    /// How many values it holds.
    ///
    /// # Cost
    ///
    /// Constant: the head node holds the length.
    pub fn len(&self) -> u32 {
        self.first().map_or(0, |node| node.len)
    }

    /// True when it holds nothing.
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// True when the two are one environment, not two that hold equal
    /// values: what is read in one is what is read in the other.
    ///
    /// # Cost
    ///
    /// Constant: one pointer comparison, never a walk of the values.
    pub fn is_same(&self, other: &Env) -> bool {
        match (&self.0, &other.0) {
            (Some(one), Some(two)) => Rc::ptr_eq(one, two),
            (None, None) => true,
            _ => false,
        }
    }

    /// The address of its first cell, `0` when it holds nothing: two copies
    /// of one environment have the same one. No other environment has it
    /// while a copy is alive, so whoever keys on it keeps a copy.
    pub fn address(&self) -> usize {
        self.0.as_ref().map_or(0, |node| Rc::as_ptr(node).addr())
    }

    /// The level a new binder over this environment would have.
    pub fn level(&self) -> Lvl {
        Lvl(self.len())
    }

    /// The environment with one more value, innermost. The old one stays
    /// valid, which is what lets a closure keep it.
    pub fn push(&self, value: Value) -> Env {
        self.cons(Held::One(value, None))
    }

    /// The environment with one more value, a variable of that type.
    pub fn push_typed(&self, value: Value, ty: Value) -> Env {
        self.cons(Held::One(value, Some(Rc::new(ty))))
    }

    /// The environment with the value the elaborator gives the binder of
    /// the node `scope` of the tree of scopes, whose parent is `parent`.
    /// Where this environment is the scope of `parent`, the new one is the
    /// scope of `scope`.
    ///
    /// # Cost
    ///
    /// As [`Env::push`]: one node.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::push`.
    pub fn push_in_scope(
        &self,
        value: Value,
        ty: Option<Value>,
        (scope, parent): (ScopeId, Option<ScopeId>),
    ) -> Env {
        let held = Held::One(value, ty.map(Rc::new));
        let lineage = match self.lineage() {
            Some(Lineage { top, vars: 0 }) if top == parent => Some(Lineage {
                top: Some(scope),
                vars: 0,
            }),
            _ => self.lineage_after(&held),
        };
        Env(Some(Rc::new(self.node_with(held, lineage))))
    }

    /// Which scope the environment is, when it is known: a metavariable
    /// made in a scope on that path reads its scope here as it was
    /// (`lang.md` 2.3).
    ///
    /// # Cost
    ///
    /// Constant: the head node keeps it.
    pub fn lineage(&self) -> Option<Lineage> {
        match self.first() {
            Some(node) => node.lineage,
            None => Some(Lineage { top: None, vars: 0 }),
        }
    }

    /// The push itself: when the first two trees have one size, the new block
    /// joins them into a tree of twice that size and one more; otherwise it
    /// is a tree of one in front.
    fn cons(&self, held: Held) -> Env {
        Env(Some(Rc::new(self.node(held))))
    }

    /// Which scope the environment is once `held` is pushed with no node of
    /// the tree of scopes: one more variable of the run, where each value of
    /// `held` is the variable of its own level, and not known otherwise.
    fn lineage_after(&self, held: &Held) -> Option<Lineage> {
        let Lineage { top, vars } = self.lineage()?;
        let len = self.len();
        let itself = |at: u32, value: &Value| {
            matches!(value, Value::Rigid(Head::Var(level), spine)
                if level.0 == at && spine.is_empty())
        };
        let all = match held {
            Held::One(value, _) => itself(len, value),
            Held::Many(values) => values
                .iter()
                .zip(len..)
                .all(|(value, at)| itself(at, value)),
        };
        all.then(|| Lineage {
            top,
            vars: vars.saturating_add(held.len()),
        })
    }

    /// The node that heads this environment with `held` pushed onto it.
    fn node(&self, held: Held) -> Node {
        let lineage = self.lineage_after(&held);
        self.node_with(held, lineage)
    }

    /// The same, of a known lineage.
    fn node_with(&self, held: Held, lineage: Option<Lineage>) -> Node {
        let own = held.len();
        let joined = self.first().and_then(|first| {
            let second = first.next.first()?;
            (second.size == first.size).then(|| {
                let size = first.size * 2 + 1;
                let count = first.count.saturating_add(second.count);
                (size, count, second.next.clone())
            })
        });
        let (size, below, next) = joined.unwrap_or_else(|| (1, 0, self.clone()));
        Node {
            held,
            len: self.len().saturating_add(own),
            lineage,
            count: below.saturating_add(own),
            size,
            prev: self.clone(),
            next,
        }
    }

    /// The type of the variable bound at a level, when it was said.
    ///
    /// # Cost
    ///
    /// One [`Env::slot`] walk: logarithmic in the number of blocks of the
    /// environment.
    pub fn type_at(&self, level: Lvl) -> Option<&Value> {
        let back = self.len().checked_sub(1)?.checked_sub(level.0)?;
        let (node, back) = self.slot(Ix(back))?;
        (back == 0).then(|| node.held.ty()).flatten()
    }

    /// The value bound at a level, as it was pushed and without forcing it.
    ///
    /// # Cost
    ///
    /// One [`Env::lookup`]: logarithmic in the number of blocks of the
    /// environment.
    pub fn at_level(&self, level: Lvl) -> Option<&Value> {
        let back = self.len().checked_sub(1)?.checked_sub(level.0)?;
        self.lookup(Ix(back))
    }

    /// The environment with every value of `values`, the first one outermost.
    /// Two or more go in as one block, so the push costs the run and one
    /// node, however many values there are.
    ///
    /// # Cost
    ///
    /// Linear in the number of values given, to collect them into one run, and
    /// one node allocation, however many they are. No value is copied beyond a
    /// pointer copy. Zero values or one go in with no run.
    ///
    /// # Called by
    ///
    /// [`crate::eval::close_body`].
    pub fn extend(&self, values: impl IntoIterator<Item = Value>) -> Env {
        let mut values = values.into_iter();
        match values.size_hint() {
            (0, Some(0)) => return self.clone(),
            (1, Some(1)) => {
                return match values.next() {
                    Some(value) => self.push(value),
                    None => self.clone(),
                };
            }
            _ => {}
        }
        // A run of known length is collected straight into its allocation.
        let run: Args = values.collect();
        self.extend_shared(&run)
    }

    /// The same for a shared run of values, which goes in as one block: one
    /// allocation for the run, and no value copied. A run of none leaves the
    /// environment as it is.
    ///
    /// # Cost
    ///
    /// Constant: one node allocation that shares the run, and no value is
    /// copied. It reads at most the first two nodes of `self` to see whether
    /// the trees join.
    ///
    /// # Called by
    ///
    /// [`Env::extend`], [`crate::eval::apply_fix`].
    pub fn extend_shared(&self, values: &Args) -> Env {
        if values.is_empty() {
            return self.clone();
        }
        self.cons(Held::Many(ThinRc::clone(values)))
    }

    /// The shared run of `len` values whose outermost is at index `first`,
    /// when one block of the environment is exactly those values.
    ///
    /// # Cost
    ///
    /// One [`Env::slot`] walk: logarithmic in the number of blocks, and a
    /// pointer copy of the run when it is found.
    ///
    /// # Called by
    ///
    /// `crate::eval::eval_list`.
    pub(crate) fn run_at(&self, first: Ix, len: usize) -> Option<Args> {
        let (node, back) = self.slot(first)?;
        match &node.held {
            Held::Many(run) if run.len() == len && back as usize + 1 == len => {
                Some(ThinRc::clone(run))
            }
            _ => None,
        }
    }

    /// What the variable at this index stands for, or `None` when the index
    /// reaches past the environment.
    ///
    /// # Cost
    ///
    /// One [`Env::slot`] walk: logarithmic in the number of blocks of the
    /// environment, never linear in the number of values.
    pub fn lookup(&self, ix: Ix) -> Option<&Value> {
        let (node, back) = self.slot(ix)?;
        node.held.value(back)
    }

    /// The block that holds the value at this index, and how many places in
    /// from the innermost value of the block it is. The walk goes along the
    /// trees until the one that holds the index, then down that tree, whose
    /// values in index order are those of its root, its first half, its
    /// second half.
    fn slot(&self, ix: Ix) -> Option<(&Node, u32)> {
        let mut node = self.first()?;
        let mut left = ix.0;
        while left >= node.count {
            left -= node.count;
            node = node.next.first()?;
        }
        loop {
            let own = node.held.len();
            if left < own {
                return Some((node, left));
            }
            left -= own;
            let first_half = node.prev.first()?;
            node = if left < first_half.count {
                first_half
            } else {
                left -= first_half.count;
                first_half.next.first()?
            };
        }
    }

    /// The node this environment starts with.
    fn first(&self) -> Option<&Node> {
        self.0.as_deref()
    }
}

/// The values innermost first, each with its type when it has one. Each node
/// is reached twice through the structure, so a derived form would print the
/// list over and over.
impl fmt::Debug for Env {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = out.debug_list();
        for ix in 0..self.len() {
            match self.slot(Ix(ix)) {
                Some((node, back)) => match (node.held.value(back), node.held.ty()) {
                    (Some(value), Some(ty)) => list.entry(&(value, ty)),
                    (Some(value), None) => list.entry(value),
                    (None, _) => list.entry(&"<missing>"),
                },
                None => list.entry(&"<missing>"),
            };
        }
        list.finish()
    }
}

/// Nodes that headed the environment of a call and that nothing held once
/// the call returned, emptied and kept for the next call. A call pushes its
/// arguments as one node, and most calls leave no closure over it behind,
/// so the allocation of one call serves the next.
///
/// # Invariants
///
/// A node kept in `nodes` holds nothing ([`Node::spare`]) and is owned by
/// `Spares` alone, since [`Spares::keep`] stores it only when no other copy of
/// its environment is alive. `kept` is the number of the first slots that
/// hold one, and never passes [`Spares::MOST`].
pub(crate) struct Spares {
    nodes: [Cell<Option<Rc<Node>>>; Spares::MOST],
    kept: Cell<usize>,
}

/// A copy keeps no spare node: each node is owned by one `Spares` alone.
impl Clone for Spares {
    fn clone(&self) -> Spares {
        Spares::default()
    }
}

impl Default for Spares {
    fn default() -> Spares {
        Spares {
            nodes: std::array::from_fn(|_| Cell::new(None)),
            kept: Cell::new(0),
        }
    }
}

impl Spares {
    /// How many nodes are kept. Calls return in the order opposite to the
    /// one they were made in, so the node a call gives back is the one the
    /// next call takes, and a few are enough at any depth.
    const MOST: usize = 16;

    /// [`Env::extend_shared`], in a node kept here when there is one.
    ///
    /// # Cost
    ///
    /// Constant: as [`Env::extend_shared`], with the node written into a kept
    /// allocation when one is there and no other copy of it is held.
    ///
    /// # Called by
    ///
    /// [`crate::eval::apply_at`].
    pub(crate) fn extend_shared(&self, env: &Env, values: &Args) -> Env {
        if values.is_empty() {
            return env.clone();
        }
        let node = env.node(Held::Many(ThinRc::clone(values)));
        let kept = self.kept.get();
        let spare = kept
            .checked_sub(1)
            .and_then(|last| self.nodes.get(last))
            .and_then(Cell::take);
        match spare {
            Some(mut spare) => {
                self.kept.set(kept - 1);
                match Rc::get_mut(&mut spare) {
                    Some(slot) => {
                        *slot = node;
                        Env(Some(spare))
                    }
                    None => Env(Some(Rc::new(node))),
                }
            }
            None => Env(Some(Rc::new(node))),
        }
    }

    /// Keeps the node `env` starts with when no other copy of `env` is
    /// alive, after dropping what it held. Nothing can read the node again
    /// or know its address: a copy would have been one more count.
    ///
    /// # Cost
    ///
    /// Constant, but dropping what the node held can free a chain of nodes that
    /// nothing else holds, which costs one step for each of them.
    ///
    /// # Called by
    ///
    /// [`crate::eval::apply_at`].
    pub(crate) fn keep(&self, env: Env) {
        let Env(Some(mut node)) = env else {
            return;
        };
        let kept = self.kept.get();
        let (Some(free), Some(slot)) = (self.nodes.get(kept), Rc::get_mut(&mut node)) else {
            return;
        };
        drop(std::mem::replace(slot, Node::spare()));
        free.set(Some(node));
        self.kept.set(kept + 1);
    }
}

impl Node {
    /// A node that holds nothing that has to be dropped.
    fn spare() -> Node {
        Node {
            held: Held::One(Value::Integer(IntegerType::U64, 0), None),
            len: 0,
            lineage: None,
            count: 0,
            size: 0,
            prev: Env::empty(),
            next: Env::empty(),
        }
    }
}

/// A value that was computed, and what it rests on.
struct Cache {
    value: Value,
    /// `None`: the work read no local definition, so the value holds wherever
    /// it is used. `Some(stamp)`: it holds only while that definition is in
    /// force.
    rests_on: Option<DefStamp>,
}

/// The work that fills the cell of a `Lazy`: one of the steps of evaluation
/// that may be put off. They are named here and not kept as a closure, so a
/// `Lazy` is one thin pointer and a glued value takes no more room than one
/// that is not. Each takes the context to read and the depth it is run at,
/// so that a chain of unfoldings counts against `MAX_DEPTH` like any other
/// recursion.
pub enum Work {
    /// None: the cell was filled when it was made.
    Ready,
    /// The body of a global, read in no environment.
    Global(GlobalId, TermId),
    /// A term read in an environment.
    Eval(Env, TermId),
    /// The body of a local function made in that environment, called with
    /// those arguments.
    Fix(FixId, Env, Args),
    /// The value of another cell, applied to those arguments.
    Apply(Lazy, Args),
    /// One field of the value of another cell.
    Project(Lazy, u32, Name),
    /// A `match` on the value of another cell, with its environment.
    Match(Lazy, MatchId, Env),
    /// Any work at all, for a test that counts how often it runs.
    #[cfg(test)]
    Test(Box<TestWork>),
}

/// The work of a test.
#[cfg(test)]
type TestWork = dyn Fn(&Cx, u32) -> Result<Value, CoreError>;

/// What every copy of a `Lazy` shares: the cell, and the work that fills it.
/// The work and the cell are one allocation, so a glued value costs one and
/// a copy of it one count.
struct Glued {
    cell: Cell<Option<Cache>>,
    work: Work,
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
///
/// # Invariants
///
/// Every copy shares one cell. The cell holds a value only when the work that
/// filled it was run, and then with the stamp of the local definition it
/// read, if any; it is used again only while that definition is in force. The
/// cell is taken and put back while it is read, so a work that asks for its
/// own cell finds it empty and computes it again.
#[derive(Clone)]
pub struct Lazy {
    glued: Rc<Glued>,
}

impl Lazy {
    /// A value that `work` computes when someone first asks.
    ///
    /// # Cost
    ///
    /// Constant: one allocation for the cell and its work. The work is not run.
    pub fn new(work: Work) -> Lazy {
        Lazy {
            glued: Rc::new(Glued {
                cell: Cell::new(None),
                work,
            }),
        }
    }

    /// A value that is already there and rests on nothing.
    ///
    /// # Cost
    ///
    /// Constant: one allocation, holding the value already computed.
    pub fn ready(value: Value) -> Lazy {
        Lazy {
            glued: Rc::new(Glued {
                cell: Cell::new(Some(Cache {
                    value,
                    rests_on: None,
                })),
                work: Work::Ready,
            }),
        }
    }

    /// The value, computed now if the cell holds none that still stands. Every
    /// copy of this `Lazy` shares the answer.
    ///
    /// # Cost
    ///
    /// A [`Lazy::peek`] when the cell is full, which is constant and clones the
    /// value as a pointer copy. Otherwise it runs the work once and keeps the
    /// value: the cost of that evaluation, one [`crate::eval::eval_at`], one
    /// [`crate::eval::apply_at`] and so on, as its `Work` names. A work that
    /// read a local definition is kept only for as long as that definition
    /// stands, so it runs again when the definition is gone and comes back. The
    /// work of a chain of `Apply`, `Project` and `Match` forces the cell it is
    /// made on first, so a call built on a call pays for each link once.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::eval::whnf` checks this again: a transparent global unfolds
    /// to its body (`lang.md` 2.2).
    ///
    /// # Called by
    ///
    /// [`crate::eval::callee_global`], [`crate::eval::force_written`],
    /// [`crate::eval::local_value`], `crate::quote::quote_in`.
    pub fn get(&self, cx: &Cx, depth: u32) -> Result<Value, CoreError> {
        if let Some(value) = self.peek(cx) {
            return Ok(value);
        }
        let before = cx.def_reads();
        let value = self.run(cx, depth)?;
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
        self.glued.cell.set(Some(Cache {
            value: value.clone(),
            rests_on,
        }));
        Ok(value)
    }

    /// The value the work computes.
    fn run(&self, cx: &Cx, depth: u32) -> Result<Value, CoreError> {
        match &self.glued.work {
            // A `Lazy` with no work and an empty cell cannot be made: `ready`
            // fills the cell and `new` gives the work.
            Work::Ready => Err(CoreError::Malformed),
            Work::Global(id, body) => {
                let value = eval::eval_at(cx, &Env::empty(), *body, depth)?;
                crate::named::named_constant(cx, *id, value, depth)
            }
            Work::Eval(env, term) => eval::eval_at(cx, env, *term, depth),
            Work::Fix(id, made_in, args) => eval::apply_fix(cx, *id, made_in, args.clone(), depth),
            Work::Apply(work, args) => {
                let value = work.get(cx, depth)?;
                eval::apply_at(cx, value, args.clone(), depth)
            }
            Work::Project(work, field, name) => {
                let value = work.get(cx, depth)?;
                eval::project_at(cx, value, *field, *name, depth)
            }
            Work::Match(work, id, env) => {
                let value = work.get(cx, depth)?;
                eval::match_value(cx, value, *id, env.clone(), depth)
            }
            #[cfg(test)]
            Work::Test(work) => work(cx, depth),
        }
    }

    /// The value when it has been computed and still stands, and `None`
    /// otherwise. It is what lets a printer show a glued value without forcing
    /// it, and what says whether `get` has work to do.
    ///
    /// # Cost
    ///
    /// Constant: it takes the cell and puts it back, and clones the value as a
    /// pointer copy. When the value rests on a local definition it asks
    /// [`crate::eval::Cx::def_is_live`], and counts the read.
    ///
    /// # Called by
    ///
    /// [`Lazy::get`], [`crate::eval::force_at`].
    pub fn peek(&self, cx: &Cx) -> Option<Value> {
        // The cell is taken and put back: a `Content` gives no reference to what it holds,
        // and a `RefCell` would fail if the work asked for this very value
        // again. Here that call finds an empty cell and computes it again.
        let cell = &self.glued.cell;
        let cache = cell.take()?;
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
            cell.set(Some(cache));
        }
        value
    }

    /// The address of the cell every copy of this `Lazy` shares: two copies
    /// of one value have the same one. No other `Lazy` has it while a copy
    /// is alive, so whoever keys on it keeps a copy.
    pub fn address(&self) -> usize {
        Rc::as_ptr(&self.glued).addr()
    }

    /// True when the cell holds a value, whatever it rests on. Only the
    /// `Debug` form asks.
    fn is_computed(&self) -> bool {
        let cell = &self.glued.cell;
        let cache = cell.take();
        let held = cache.is_some();
        cell.set(cache);
        held
    }
}

impl fmt::Debug for Lazy {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(if self.is_computed() {
            "<forced>"
        } else {
            "<lazy>"
        })
    }
}

lus_image::image_enum!(Value {
    0 = Rigid(head, spine),
    1 = Flex(meta, spine),
    2 = Unfold(head, spine, lazy),
    3 = Sort(level, class),
    4 = Pi(closure, class),
    5 = Lam(closure),
    6 = TupleTy(closure, class),
    7 = Tuple(lazy, fields),
    8 = TypeCon(id, args),
    9 = Ctor(id, args),
    10 = Nat(n),
    11 = Integer(ty, bits),
    12 = Str(id),
    13 = Array(parts),
});
lus_image::image_enum!(Head { 0 = Var(a0), 1 = Global(a0), 2 = Fix(a0, a1), 3 = Decided(a0), 4 = Bound(a0, a1), 5 = Form(a0) });
lus_image::image_enum!(FormValue {
    0 = Cell(a0), 1 = Frame(a0), 2 = End(a0, a1), 3 = Field(a0, a1, a2), 4 = Arm(a0, a1, a2),
    5 = Cut(a0), 6 = Mend(a0, a1), 7 = Empty(a0, a1), 8 = Bytes(a0), 9 = Frozen(a0),
    10 = ConstantRef(a0), 11 = ConstantFrozen(a0), 12 = ValueRef(a0, a1), 13 = ValueFrozen(a0, a1),
    14 = Sized(a0, a1),
});
lus_image::image_enum!(UnfoldHead { 0 = Global(a0), 1 = Fix(a0, a1), 2 = Local(a0) });
lus_image::image_enum!(Elim { 0 = App(a0), 1 = Proj(a0, a1), 2 = Match(a0, a1), 3 = Scope(a0) });
lus_image::image_tuple!(Spine(0: run));
lus_image::image_enum!(Run { 0 = None, 1 = One(a0), 2 = Many(a0), 3 = Long(a0) });
lus_image::image_struct!(Long {
    rest,
    last,
    first,
    len,
    flat
});
lus_image::image_struct!(Closure {
    env,
    telescope,
    body
});
lus_image::image_tuple!(Env(0: node));
lus_image::image_struct!(Lineage { top, vars });
lus_image::image_struct!(Node {
    held,
    len,
    lineage,
    count,
    size,
    prev,
    next
});
lus_image::image_enum!(Held { 0 = One(a0, a1), 1 = Many(a0) });
lus_image::image_struct!(Cache { value, rests_on });
lus_image::image_struct!(Lazy { glued });

/// The cell is written as it stands, with the work that fills it: a value
/// that was computed is read back computed, and rests on the same stamp.
impl lus_image::Image for Glued {
    fn put(&self, w: &mut lus_image::Writer) {
        let cache = self.cell.take();
        cache.put(w);
        self.cell.set(cache);
        self.work.put(w);
    }

    fn get(r: &mut lus_image::Reader) -> lus_image::Read<Self> {
        use lus_image::Image;
        let cache: Option<Cache> = Image::get(r)?;
        Ok(Glued {
            cell: Cell::new(cache),
            work: Image::get(r)?,
        })
    }
}

impl lus_image::Image for Work {
    fn put(&self, w: &mut lus_image::Writer) {
        match self {
            Work::Ready => w.u8(0),
            Work::Global(id, term) => {
                w.u8(1);
                id.put(w);
                term.put(w);
            }
            Work::Eval(env, term) => {
                w.u8(2);
                env.put(w);
                term.put(w);
            }
            Work::Fix(id, env, args) => {
                w.u8(3);
                id.put(w);
                env.put(w);
                args.put(w);
            }
            Work::Apply(lazy, args) => {
                w.u8(4);
                lazy.put(w);
                args.put(w);
            }
            Work::Project(lazy, field, name) => {
                w.u8(5);
                lazy.put(w);
                field.put(w);
                name.put(w);
            }
            Work::Match(lazy, id, env) => {
                w.u8(6);
                lazy.put(w);
                id.put(w);
                env.put(w);
            }
            #[cfg(test)]
            Work::Test(_) => w.refuse("the work of a test"),
        }
    }

    fn get(r: &mut lus_image::Reader) -> lus_image::Read<Self> {
        use lus_image::Image;
        Ok(match r.u8()? {
            0 => Work::Ready,
            1 => Work::Global(Image::get(r)?, Image::get(r)?),
            2 => Work::Eval(Image::get(r)?, Image::get(r)?),
            3 => Work::Fix(Image::get(r)?, Image::get(r)?, Image::get(r)?),
            4 => Work::Apply(Image::get(r)?, Image::get(r)?),
            5 => Work::Project(Image::get(r)?, Image::get(r)?, Image::get(r)?),
            6 => Work::Match(Image::get(r)?, Image::get(r)?, Image::get(r)?),
            _ => return Err(lus_image::Bad),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nat(value: u64) -> Value {
        Value::Integer(IntegerType::U64, value)
    }

    fn as_u64(value: Option<&Value>) -> Option<u64> {
        match value {
            Some(Value::Integer(IntegerType::U64, value)) => Some(*value),
            _ => None,
        }
    }

    #[test]
    fn extending_keeps_the_order_it_was_given() {
        // The first value of the list is the outermost binder, so it has the
        // largest index, as a telescope does.
        let env = Env::empty().extend([nat(1), nat(2), nat(3)]);
        assert_eq!(as_u64(env.lookup(Ix(0))), Some(3));
        assert_eq!(as_u64(env.lookup(Ix(2))), Some(1));
    }

    /// Every environment on the way from empty to `n` values, each with its
    /// value `k` at level `k`, typed when `k` is a multiple of three.
    fn every_prefix(n: u64) -> Vec<Env> {
        let mut envs = vec![Env::empty()];
        for k in 0..n {
            let last = envs.last().cloned().unwrap_or_default();
            envs.push(if k % 3 == 0 {
                last.push_typed(nat(k), nat(k + 1000))
            } else {
                last.push(nat(k))
            });
        }
        envs
    }

    #[test]
    fn every_index_reads_its_value_after_any_number_of_pushes() {
        // The sizes 1, 3, 7, 15, 31, 63, 127 and the pushes between them are
        // where the trees join, so every shape up to seven levels is read.
        for (n, env) in every_prefix(300).iter().enumerate() {
            let n = n as u32;
            assert_eq!(env.len(), n);
            assert_eq!(env.is_empty(), n == 0);
            assert_eq!(env.level(), Lvl(n));
            for ix in 0..n {
                let level = n - 1 - ix;
                assert_eq!(as_u64(env.lookup(Ix(ix))), Some(u64::from(level)));
                assert_eq!(as_u64(env.at_level(Lvl(level))), Some(u64::from(level)));
            }
            assert!(env.lookup(Ix(n)).is_none());
            assert!(env.at_level(Lvl(n)).is_none());
        }
    }

    /// Every environment on the way from empty to about `n` values, each
    /// with its value `k` at level `k`: pushed one at a time, typed when `k`
    /// is a multiple of three, and as a shared run of two to four when `k`
    /// is a multiple of five.
    fn every_prefix_in_blocks(n: u64) -> Vec<Env> {
        let mut envs = vec![Env::empty()];
        let mut k = 0;
        while k < n {
            let last = envs.last().cloned().unwrap_or_default();
            let next = if k % 5 == 0 {
                let run: Args = (k..k + 2 + k % 3).map(nat).collect();
                k += run.len() as u64;
                last.extend_shared(&run)
            } else if k % 3 == 0 {
                k += 1;
                last.push_typed(nat(k - 1), nat(k - 1 + 1000))
            } else {
                k += 1;
                last.push(nat(k - 1))
            };
            envs.push(next);
        }
        envs
    }

    #[test]
    fn a_shared_run_goes_in_as_one_block_and_reads_as_its_values() {
        for env in every_prefix_in_blocks(300) {
            let n = env.len();
            assert_eq!(env.level(), Lvl(n));
            for ix in 0..n {
                let level = n - 1 - ix;
                assert_eq!(as_u64(env.lookup(Ix(ix))), Some(u64::from(level)));
                assert_eq!(as_u64(env.at_level(Lvl(level))), Some(u64::from(level)));
            }
            assert!(env.lookup(Ix(n)).is_none());
            assert!(env.at_level(Lvl(n)).is_none());
        }
        // A run goes in as one block, and a run of none is no block at all.
        let base = every_prefix(10).pop().unwrap_or_default();
        let run: Args = [nat(10), nat(11), nat(12)].into_iter().collect();
        let inner = base.extend_shared(&run);
        assert_eq!(inner.len(), 13);
        assert!(inner.first().is_some_and(|node| node.prev.is_same(&base)));
        assert!(inner.type_at(Lvl(11)).is_none());
        assert_eq!(as_u64(inner.type_at(Lvl(9))), Some(1009));
        assert!(base.extend_shared(&Args::from(Vec::new())).is_same(&base));
    }

    #[test]
    fn a_type_is_kept_with_its_value() {
        for (n, env) in every_prefix(100).iter().enumerate() {
            let n = n as u64;
            for level in 0..n {
                let ty = as_u64(env.type_at(Lvl(level as u32)));
                assert_eq!(ty, (level % 3 == 0).then_some(level + 1000));
            }
            assert!(env.type_at(Lvl(n as u32)).is_none());
        }
    }

    #[test]
    fn a_push_shares_the_environment_it_was_pushed_onto() {
        let envs = every_prefix(64);
        for pair in envs.windows(2) {
            let (outer, inner) = (&pair[0], &pair[1]);
            let shared = match (&outer.0, inner.first()) {
                (Some(outer), Some(inner)) => inner
                    .prev
                    .0
                    .as_ref()
                    .is_some_and(|prev| Rc::ptr_eq(prev, outer)),
                (None, Some(inner)) => inner.prev.is_empty(),
                _ => false,
            };
            assert!(shared);
        }
        // Two environments pushed onto one base each read their own value
        // and the whole base, and the base is untouched.
        let base = envs[40].clone();
        let left = base.push(nat(500));
        let right = base.push(nat(600)).push(nat(601));
        assert_eq!(base.len(), 40);
        assert_eq!(as_u64(left.lookup(Ix(0))), Some(500));
        assert_eq!(as_u64(right.lookup(Ix(1))), Some(600));
        for level in 0..40 {
            assert_eq!(as_u64(left.at_level(Lvl(level))), Some(u64::from(level)));
            assert_eq!(as_u64(right.at_level(Lvl(level))), Some(u64::from(level)));
            assert_eq!(as_u64(base.at_level(Lvl(level))), Some(u64::from(level)));
        }
    }

    #[test]
    fn the_debug_form_lists_the_values_innermost_first() {
        let env = Env::empty().push(nat(1)).push_typed(nat(2), nat(3));
        let expected = format!("[{:?}, {:?}]", (nat(2), nat(3)), nat(1));
        assert_eq!(format!("{env:?}"), expected);
        // Each value is printed once, however the trees share it.
        let long = every_prefix(64).pop().unwrap_or_default();
        let per_value = format!("{:?}", nat(0)).matches("Integer").count();
        assert_eq!(
            format!("{long:?}").matches("Integer").count(),
            per_value * (64 + 22)
        );
    }

    #[test]
    fn a_lazy_runs_its_work_once_and_keeps_the_answer() {
        let cx = Cx::default();
        let runs = Rc::new(std::cell::Cell::new(0u32));
        let counter = Rc::clone(&runs);
        let lazy = Lazy::new(Work::Test(Box::new(move |_, _| {
            counter.set(counter.get() + 1);
            Ok(nat(4))
        })));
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
        let lazy = Lazy::new(Work::Test(Box::new(move |_: &Cx, _| {
            counted.set(counted.get() + 1);
            Ok(nat(4))
        })));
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
        let lazy = Lazy::new(Work::Test(Box::new(reading_work(&runs))));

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
        let lazy = Lazy::new(Work::Test(Box::new(reading_work(&runs))));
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
        let inner = Lazy::new(Work::Test(Box::new(reading_work(&inner_runs))));
        let counted = Rc::clone(&outer_runs);
        let nested = inner.clone();
        let outer = Lazy::new(Work::Test(Box::new(move |cx: &Cx, depth: u32| {
            counted.set(counted.get() + 1);
            nested.get(cx, depth)
        })));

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
        let lazy = Lazy::new(Work::Test(Box::new(|_, _| Err(CoreError::BadId))));
        assert_eq!(lazy.get(&cx, 0).err(), Some(CoreError::BadId));
        assert!(lazy.peek(&cx).is_none());
    }
}
