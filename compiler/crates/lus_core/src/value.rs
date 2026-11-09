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
//! **A value lives in the region of its definition** ([`Region`]): every part
//! it shares, a run of values, a node of an environment, the cell of a glued
//! call, is a reference into the region, so a value is copied by its bytes
//! and dropped by nothing. A reference into a region is a [`Ref`], the
//! four-byte offset of the part in the address space every region takes its
//! chunks from, so a value is 28 bytes aligned at four, and a list of values
//! is a [`Thin`] run, four bytes in the value that holds it. With a `Vec` the
//! copy of a constructor copied every field and the field's fields, and a
//! unary `natural_sum` was quadratic.
//!
//! The crate is single-threaded, so the glued part of an `Unfold` is a shared
//! cell with the work to run: `Lazy`. **A cache is an inference rule**, so the
//! cell knows what its value rests on: see `Lazy::get`.

use std::cell::{Cell, OnceCell};
use std::fmt;

use crate::count;
use crate::eval::{self, Cx, DefStamp};
use crate::meta::ScopeId;
use crate::nat::BigUint;
use crate::region::{Ref, Region, Thin};
use lus_term::error::CoreError;
use lus_term::ids::{Class, CtorId, DecidedId, FixId, GlobalId, Ix, LetId, LevelId, Lvl, MatchId};
use lus_term::ids::{MetaId, Name, StrId, TelescopeId, TermId, TypeConId};
use lus_term::integer::IntegerType;
use lus_term::term::{PiClass, SortClass};

/// What a term evaluates to. A value is in weak head normal form only after
/// `force`: `Unfold`, a solved `Flex` and a defined variable are
/// what `force` sees through. It lives in the region `'r` and is copied by
/// its bytes.
#[derive(Clone, Copy, Debug)]
pub enum Value<'r> {
    /// A variable or a stuck thing, with the eliminations that wait on it.
    Rigid(Head<'r>, Spine<'r>),
    /// An unsolved metavariable, with the eliminations that wait on it.
    Flex(MetaId, Spine<'r>),
    /// Glued: the call as it was written, and what it unfolds to. Printing,
    /// and conversion in its first attempt, read the head and the spine and
    /// never force the third part.
    Unfold(UnfoldHead<'r>, Spine<'r>, Lazy<'r>),
    /// `Type` at a level, and the types it admits.
    Sort(LevelId, SortClass),
    /// A function type: its telescope and its result, with the environment,
    /// and how it has its class.
    Pi(Closure<'r>, PiClass),
    /// A function: its telescope and its body, with the environment.
    Lam(Closure<'r>),
    /// A tuple type, and the class written in front of it. The closure's body
    /// is the `TupleTy` term itself, which nothing reads as a body.
    TupleTy(Closure<'r>, Option<Class>),
    /// A tuple: the type it was written with, and every field. The type is
    /// evaluated only if someone quotes the tuple; conversion ignores it.
    Tuple(Lazy<'r>, Args<'r>),
    /// An inductive type former applied to its parameters and then its
    /// indices, at the levels of its mention (`lang.md` 1.4): none where the
    /// checker wrote it, which stands at levels of its own at each typing.
    /// It may hold fewer than it takes.
    TypeCon(TypeConId, Args<'r>, Levels<'r>),
    /// A constructor applied to the parameters of its type and then its
    /// fields, at the levels of its mention. It may hold fewer than it takes,
    /// and never more.
    Ctor(CtorId, Args<'r>, Levels<'r>),
    /// A closed natural number, in binary (`lang.md` 2.11).
    Nat(Ref<'r, BigUint>),
    /// A literal of an integer type: the type and the bits (`lang.md` 2.11).
    Integer(IntegerType, Bits),
    /// A string literal, by the id the store interned it under.
    Str(StrId),
    /// The array type `[T; n]`: the element type and the length.
    Array(Ref<'r, (Value<'r>, Value<'r>)>),
}

/// The bits of an integer literal, in two halves: a `u64` would align every
/// value at eight, and a value is otherwise made of four-byte parts. The low
/// half comes first in memory, so on a little-endian machine the two halves
/// read back as one load of eight bytes.
///
/// Only this module splits and joins the halves: a literal is made with
/// [`Value::integer`] and read with [`Value::as_integer`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct Bits {
    low: u32,
    high: u32,
}

impl Bits {
    /// The bits of `word`.
    #[inline]
    const fn new(word: u64) -> Bits {
        Bits {
            low: word as u32,
            high: (word >> 32) as u32,
        }
    }

    /// The bits, as one `u64`.
    #[inline]
    fn get(self) -> u64 {
        u64::from(self.high) << 32 | u64::from(self.low)
    }
}

impl fmt::Debug for Bits {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.get(), out)
    }
}

impl<'r> Value<'r> {
    /// The former `id` applied to `args` with no instance: at the levels of
    /// its own statement (`lang.md` 1.4). A mention from another statement
    /// is made by `crate::make::type_con_value`.
    pub fn own_type_con(id: TypeConId, args: Args<'r>) -> Value<'r> {
        Value::TypeCon(id, args, Levels::empty())
    }

    /// The constructor `id` applied to `args` with no instance, as
    /// [`Value::own_type_con`].
    pub fn own_ctor(id: CtorId, args: Args<'r>) -> Value<'r> {
        Value::Ctor(id, args, Levels::empty())
    }

    /// The value of a variable that nothing has defined.
    pub fn var(level: Lvl) -> Value<'r> {
        Value::Rigid(Head::Var(level), Spine::new())
    }

    /// The literal of the integer type `ty` with these bits (`lang.md`
    /// 2.11).
    ///
    /// # Cost
    ///
    /// Constant: the bits are split in two halves.
    #[inline]
    pub const fn integer(ty: IntegerType, bits: u64) -> Value<'r> {
        Value::Integer(ty, Bits::new(bits))
    }

    /// The type and the bits of an integer literal, or `None` for any other
    /// value.
    ///
    /// # Cost
    ///
    /// Constant: the two halves are joined.
    #[inline]
    pub fn as_integer(&self) -> Option<(IntegerType, u64)> {
        match self {
            Value::Integer(ty, bits) => Some((*ty, bits.get())),
            _ => None,
        }
    }

    /// The closed number, for as long as its region, or `None` for any other
    /// value.
    ///
    /// # Cost
    ///
    /// Constant: it reads the place of the number.
    #[inline]
    pub fn as_nat(&self) -> Option<&'r BigUint> {
        match self {
            Value::Nat(number) => Some(number.get()),
            _ => None,
        }
    }

    /// The built-in form of memory, for as long as its region, when the
    /// value is one that nothing waits on, and `None` otherwise.
    ///
    /// # Cost
    ///
    /// Constant: it reads the head and the length of the spine.
    #[inline]
    pub fn as_form(&self) -> Option<&'r FormValue<'r>> {
        match self {
            Value::Rigid(Head::Form(form), spine) if spine.is_empty() => Some(form.get()),
            _ => None,
        }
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
    pub fn global_spine(&self) -> Option<(GlobalId, &[Elim<'r>])> {
        match self {
            Value::Rigid(Head::Global(id, ..), spine) => Some((*id, spine)),
            Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => Some((*id, spine)),
            _ => None,
        }
    }

    /// The levels of the instance a global stands at, glued or not.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn global_levels(&self) -> Option<Levels<'r>> {
        match self {
            Value::Rigid(Head::Global(_, levels), _) => Some(*levels),
            Value::Unfold(UnfoldHead::Global(_, levels), _, _) => Some(*levels),
            _ => None,
        }
    }

    /// A global applied once to its arguments, glued or not.
    ///
    /// # Cost
    ///
    /// Constant, through [`Value::global_spine`].
    pub fn call(&self) -> Option<(GlobalId, &[Value<'r>])> {
        match self.global_spine()? {
            (id, [Elim::App(args)]) => Some((id, args)),
            _ => None,
        }
    }

    /// [`Value::call`], with a global applied to nothing as a call of no
    /// argument. A projection or a `match` on the call is no call.
    ///
    /// # Cost
    ///
    /// Constant, through [`Value::global_spine`].
    pub fn applied(&self) -> Option<(GlobalId, &[Value<'r>])> {
        match self.global_spine()? {
            (id, []) => Some((id, &[])),
            (id, [Elim::App(args)]) => Some((id, args)),
            _ => None,
        }
    }
}

/// Which value a value is among those alive with it: its tag, the ids it
/// holds, and the address of each shared part it holds, read without going
/// through any. Every part of a value is immutable and a region reuses no
/// address, so two values of one region with the same identity read the
/// same.
pub type Identity = [usize; 6];

impl Value<'_> {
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
    /// Two values of one region with the same identity read the same: no part
    /// of a region is freed before the region is, so no address is reused.
    ///
    /// # Called by
    ///
    /// [`crate::quote::unsolved_metas`], `crate::quote::quote_kept`,
    /// `crate::arith::translate::identities`.
    pub(crate) fn identity(&self) -> Option<Identity> {
        let (tag, a, b, c, spine) = match self {
            Value::Rigid(Head::Var(_) | Head::Global(..) | Head::Decided(..), spine)
                if spine.is_empty() =>
            {
                return None;
            }
            Value::Rigid(head, spine) => {
                let (tag, a, b) = match head {
                    Head::Var(level) => (0, level.0 as usize, 0),
                    Head::Global(id, ..) => (1, id.index() as usize, 0),
                    Head::Fix(id, env) => (2, id.index() as usize, env.address()),
                    Head::Decided(id, env) => (3, id.index() as usize, env.address()),
                    Head::Bound(id, env) => (4, id.index() as usize, env.address()),
                    Head::Form(form) => (5, form.offset(), 0),
                    Head::Cast(cast) => (21, cast.offset(), 0),
                    Head::Ap(ap) => (22, ap.offset(), 0),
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
            Value::TypeCon(_, args, ..) | Value::Ctor(_, args, ..) if args.is_empty() => {
                return None;
            }
            Value::TypeCon(id, args, ..) => {
                (18, id.index() as usize, args.as_ptr().addr(), 0, None)
            }
            Value::Ctor(id, args, ..) => (19, id.index() as usize, args.as_ptr().addr(), 0, None),
            Value::Array(parts) => (20, parts.offset(), 0, 0, None),
            Value::Sort(..) | Value::Nat(_) | Value::Integer(..) | Value::Str(_) => return None,
        };
        let (d, e) = spine.map_or((0, 0), Spine::identity);
        Some([tag, a, b, c, d, e])
    }
}

/// What a stuck value is stuck on.
#[derive(Clone, Copy, Debug)]
pub enum Head<'r> {
    /// A local variable, by de Bruijn level.
    Var(Lvl),
    /// A global with no body, or an opaque one, at the levels of its
    /// mention (`lang.md` 1.4).
    Global(GlobalId, Levels<'r>),
    /// An opaque `Fix`: a loop that is `unbounded`, which never unfolds. The
    /// environment is the one it was made in, so that quoting can write it
    /// back out.
    Fix(FixId, Env<'r>),
    /// A hole the checker decided. It has nothing to compute and its goal
    /// is closed, so it carries no value; it carries the levels it was read
    /// at, an environment of no value, at which its goal is read (`lang.md`
    /// 1.4). Two of them are convertible whatever their ids (`lang.md` 3.1).
    Decided(DecidedId, Env<'r>),
    /// What a binding whose value is a call that is no term names: a new
    /// value that only its type speaks of (rule 6 of `lang.md` 1.3). It is
    /// the binding and the environment it was read in, so two bindings are
    /// two values whatever they call, and it never unfolds.
    Bound(LetId, Env<'r>),
    /// A built-in form of memory (`lang.md` 2.10), with its parts evaluated.
    /// Nothing computes on one.
    Form(Ref<'r, FormValue<'r>>),
    /// A `cast` that does not compute: its two types are not found to be
    /// one, and it is no cast that computes on the structure of its types
    /// (`lang.md` 1.5). Conversion takes it away by Cast-Reflexivity where its two
    /// types convert.
    Cast(Ref<'r, CastValue<'r>>),
    /// An `ap`: a proof, which nothing computes (`lang.md` 1.5).
    Ap(Ref<'r, ApValue<'r>>),
}

/// The parts of an `ap`, evaluated.
#[derive(Clone, Copy, Debug)]
pub struct ApValue<'r> {
    /// The function of one binder whose result is a sort.
    pub family: Value<'r>,
    /// The argument on the left.
    pub left: Value<'r>,
    /// The argument on the right.
    pub right: Value<'r>,
    /// The proof that the two arguments are equal. No rule reads it.
    pub eq: Value<'r>,
}

/// The parts of a cast that does not compute, evaluated.
#[derive(Clone, Copy, Debug)]
pub struct CastValue<'r> {
    /// The type the value has.
    pub from: Value<'r>,
    /// The type the cast gives it.
    pub to: Value<'r>,
    /// The proof that the two are equal. No rule reads it.
    pub eq: Value<'r>,
    /// The value cast.
    pub value: Value<'r>,
}

/// A built-in form of memory with its parts evaluated: what `Form` of the
/// terms is under one environment.
#[derive(Clone, Copy, Debug)]
pub enum FormValue<'r> {
    /// The cell of a local of that type.
    Cell(Value<'r>),
    /// The type of the frame mark of the cell at that address.
    Frame(Value<'r>),
    /// The end of a cell: its frame mark and the access to it.
    End(Value<'r>, Value<'r>),
    /// The address of a field of the record at that address.
    Field(Value<'r>, u32, Name),
    /// The address of a field of a constructor in the cell at that address.
    Arm(Value<'r>, CtorId, u32),
    /// The cut by field of that access.
    Cut(Value<'r>),
    /// The mend of an access to a record: its content, then the shell and
    /// what stands for each field.
    Mend(Value<'r>, Args<'r>),
    /// An empty cell at the other type: the access, then the some-type and
    /// the values of the parameters it leaves out.
    Empty(Value<'r>, Args<'r>),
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
    ValueRef(Value<'r>, Value<'r>),
    /// The fact `Frozen` of the address of a closed value.
    ValueFrozen(Value<'r>, Value<'r>),
    /// A list given for an array, with the proof of its length. Forcing it
    /// gives the list.
    Sized(Value<'r>, Value<'r>),
}

impl<'r> FormValue<'r> {
    /// Every value the form holds, in the order it is written. A walk that
    /// looks for a variable or a meta reads these.
    ///
    /// # Cost
    ///
    /// Linear in the number of parts the form holds, at most the parts of a
    /// `Mend`: it builds a new vector and copies each value into it. Does not
    /// walk into the values.
    ///
    /// # Called by
    ///
    /// [`crate::index_unify::occurs`], `crate::zonk::unsolved_in_value`,
    /// `crate::conv::Conversion::forms`.
    pub fn values(&self) -> Vec<Value<'r>> {
        match self {
            FormValue::Bytes(_)
            | FormValue::Frozen(_)
            | FormValue::ConstantRef(_)
            | FormValue::ConstantFrozen(_) => Vec::new(),
            FormValue::ValueRef(ty, value) | FormValue::ValueFrozen(ty, value) => {
                vec![*ty, *value]
            }
            FormValue::Cell(part)
            | FormValue::Frame(part)
            | FormValue::Field(part, ..)
            | FormValue::Arm(part, ..)
            | FormValue::Cut(part) => vec![*part],
            FormValue::End(frame, access) => vec![*frame, *access],
            FormValue::Sized(list, proof) => vec![*list, *proof],
            FormValue::Mend(content, parts) | FormValue::Empty(content, parts) => {
                let mut found = vec![*content];
                found.extend(parts.iter().copied());
                found
            }
        }
    }
}

/// What a glued value would unfold to if someone asked. A variable with a
/// local definition is not one of these: it stays `Rigid` and `force` looks it
/// up, because when the variable is evaluated the definition may not be in
/// force yet.
#[derive(Clone, Copy, Debug)]
pub enum UnfoldHead<'r> {
    /// A transparent global with a body, at the levels of its mention
    /// (`lang.md` 1.4).
    Global(GlobalId, Levels<'r>),
    /// A transparent `Fix`, with the environment it was made in.
    Fix(FixId, Env<'r>),
    /// A binding of the scope, by its level, glued to its value. It reads
    /// as that value everywhere, but where a branch gave its level a
    /// definition: there it is the constructor the branch takes, in every
    /// value that read the binding (`lang.md` 2.6, 2.7).
    Local(Lvl),
}

/// The levels a mention of a global stands at: one for each own level of
/// its scheme, in the order of the scheme (`lang.md` 1.4). The run of none
/// is the global at its own levels.
pub type Levels<'r> = Thin<'r, LevelId>;

/// The arguments of one call. They are a run in the region, so putting them
/// on a spine and keeping them for a glued call costs a copy of four bytes.
pub type Args<'r> = Thin<'r, Value<'r>>;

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
    /// Constant: it reads the head and the spine, and copies the run of the
    /// arguments, four bytes.
    ///
    /// # Called by
    ///
    /// [`Former::arguments`], `lus_elab::tokens::open_part`,
    /// `lus_elab::moves::parted_of`.
    pub fn of<'r>(forced: &Value<'r>) -> Option<(Former, Args<'r>)> {
        match forced {
            Value::Rigid(Head::Global(id, ..), spine) => match spine.as_slice() {
                [Elim::App(args)] => Some((Former::Global(*id), *args)),
                _ => None,
            },
            Value::TypeCon(id, args, ..) => Some((Former::Type(*id), *args)),
            _ => None,
        }
    }

    /// The arguments of `forced`, a forced value, when it is this former
    /// applied to them.
    ///
    /// # Cost
    ///
    /// Constant, through [`Former::of`].
    pub fn arguments<'r>(self, forced: &Value<'r>) -> Option<Args<'r>> {
        match Former::of(forced) {
            Some((former, args)) if former == self => Some(args),
            _ => None,
        }
    }

    /// This former applied to `arguments`, as it stands once forced.
    ///
    /// # Cost
    ///
    /// Constant: it builds the value of one call from the shared arguments.
    pub fn applied<'r>(self, cx: &crate::eval::Cx<'r>, args: Args<'r>) -> Value<'r> {
        match self {
            Former::Global(id) => Value::Rigid(
                Head::Global(id, crate::make::levels(cx, crate::make::Owner::Global(id))),
                Spine::one(Elim::App(args)),
            ),
            Former::Type(id) => crate::make::type_con_value(cx, id, args),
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
#[derive(Clone, Copy, Debug)]
pub enum Elim<'r> {
    /// A call with every argument.
    App(Args<'r>),
    /// A field by its number; the name rides along for printing.
    Proj(u32, Name),
    /// A `match` whose scrutinee is this value, with the environment its
    /// branches need. The branches are not evaluated until a constructor
    /// arrives.
    Match(MatchId, Env<'r>),
    /// The values of the scope of the meta at the head, where it is read in
    /// another scope: one for each level its solution may name, the
    /// outermost first (`lang.md` 2.3). It is only ever the first
    /// elimination of a `Flex`; a `Flex` with none reads its scope as it was
    /// where it was made.
    Scope(Args<'r>),
}

/// The eliminations that wait on a stuck value, the first one applied first.
///
/// A spine is shared, not copied: a copy of a stuck value is a copy of its
/// bytes, and a push onto a short spine makes a new run with one more, since
/// every copy keeps its own. Spines are short and copies are many, so this is
/// the cheap side. Most spines hold one elimination, a call of a global, so
/// that one is kept in place and takes no space in the region.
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
/// they are applied. Every way to build one ([`Spine::push`],
/// [`Spine::extend`], [`Spine::of`]) keeps that, so no `Many` holds fewer than
/// two, and the `count` and `first` of a `Long` are those of its run.
#[derive(Clone, Copy, Default)]
pub struct Spine<'r>(Run<'r>);

/// How many eliminations a spine holds in one run at most before a push
/// shares it instead of copying it.
const LONG: usize = 8;

/// How a spine holds its eliminations.
#[derive(Clone, Copy, Default)]
enum Run<'r> {
    #[default]
    None,
    One(Elim<'r>),
    /// Two or more, up to [`LONG`] when made by pushes.
    Many(Thin<'r, Elim<'r>>),
    /// More than [`LONG`]: the spine it extends and one elimination after it.
    Long(Ref<'r, Long<'r>>),
}

/// A spine that shares the spine it extends.
struct Long<'r> {
    /// The spine extended, which holds at least [`LONG`] eliminations.
    rest: Spine<'r>,
    /// The elimination after it.
    last: Elim<'r>,
    /// The first elimination of the whole, kept here so that it is read in
    /// constant time.
    first: Elim<'r>,
    /// How many eliminations the whole holds.
    len: usize,
    /// The eliminations in one run, made the first time they are read so.
    flat: OnceCell<Thin<'r, Elim<'r>>>,
    /// The region the run is made in.
    region: &'r Region,
}

impl<'r> Long<'r> {
    /// The eliminations in one run: the run of the nearest spine below that
    /// has one, then each elimination pushed after it. It walks the chain in
    /// a loop, since one may be as long as a record is deep.
    fn run(&self) -> Thin<'r, Elim<'r>> {
        let mut pushed = vec![self.last];
        let mut below = self.rest;
        let base: &[Elim<'r>] = loop {
            match below.0 {
                Run::Long(long) => match long.flat.get() {
                    Some(flat) => break flat.as_slice(),
                    None => {
                        pushed.push(long.last);
                        below = long.rest;
                    }
                },
                Run::None => break &[],
                Run::One(_) => {
                    pushed.extend(below.first());
                    break &[];
                }
                Run::Many(run) => break run.as_slice(),
            }
        };
        self.region
            .run(base.iter().copied().chain(pushed.into_iter().rev()))
    }

    /// The run, made once.
    fn flat(&self) -> Thin<'r, Elim<'r>> {
        *self.flat.get_or_init(|| self.run())
    }
}

impl<'r> Spine<'r> {
    /// No elimination.
    pub fn new() -> Spine<'r> {
        Spine(Run::None)
    }

    /// One elimination.
    pub fn one(elim: Elim<'r>) -> Spine<'r> {
        Spine(Run::One(elim))
    }

    /// The spine of `elims`, in order.
    ///
    /// # Cost
    ///
    /// Constant for none or one; otherwise one run in `region` that copies
    /// them.
    pub fn of(region: &'r Region, elims: &[Elim<'r>]) -> Spine<'r> {
        Spine(match elims {
            [] => Run::None,
            [one] => Run::One(*one),
            _ => Run::Many(region.run_of(elims)),
        })
    }

    /// The eliminations, the first one applied first.
    ///
    /// # Cost
    ///
    /// Constant: it borrows the one elimination or the run, and copies
    /// nothing. A shared spine read so for the first time makes its run in
    /// the region, linear in its length, and keeps it; the spines it extends
    /// keep none.
    pub fn as_slice(&self) -> &[Elim<'r>] {
        match &self.0 {
            Run::None => &[],
            Run::One(elim) => std::slice::from_ref(elim),
            Run::Many(elims) => elims.as_slice(),
            Run::Long(long) => long.flat().as_slice(),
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
    pub fn first(&self) -> Option<&Elim<'r>> {
        match &self.0 {
            Run::None => None,
            Run::One(elim) => Some(elim),
            Run::Many(elims) => elims.as_slice().first(),
            Run::Long(long) => Some(&long.first),
        }
    }

    /// The elimination applied last.
    ///
    /// # Cost
    ///
    /// Constant: a shared run keeps its last elimination.
    pub fn last(&self) -> Option<&Elim<'r>> {
        match &self.0 {
            Run::None => None,
            Run::One(elim) => Some(elim),
            Run::Many(elims) => elims.as_slice().last(),
            Run::Long(long) => Some(&long.last),
        }
    }

    /// Which spine this is, as two words: no elimination, one elimination
    /// by what it holds, or the address of a run of them.
    fn identity(&self) -> (usize, usize) {
        match &self.0 {
            Run::None => (0, 0),
            Run::One(Elim::App(args)) => (1, args.address()),
            Run::One(Elim::Proj(field, name)) => (2 | (*field as usize) << 2, name.0 as usize),
            Run::One(Elim::Match(id, env)) => (3 | (id.index() as usize) << 2, env.address()),
            Run::One(Elim::Scope(args)) => (5, args.address()),
            Run::Many(elims) => (4, elims.address()),
            Run::Long(long) => (6, long.offset()),
        }
    }

    /// The spine with one more elimination after the others.
    ///
    /// # Cost
    ///
    /// Constant on an empty spine. On a spine with one elimination it makes
    /// the run of two in `region`. On a spine of two to [`LONG`] it makes a
    /// new run and copies every elimination into it: linear in the length of
    /// the spine, with no sharing of the old run. On a longer spine it makes
    /// one link that shares the spine: constant, so a spine built by `k`
    /// pushes costs `k`.
    ///
    /// # Called by
    ///
    /// [`crate::eval::apply_at`], [`crate::eval::project_at`],
    /// [`crate::eval::match_value`].
    pub fn push(&mut self, region: &'r Region, elim: Elim<'r>) {
        self.0 = match self.0 {
            Run::None => Run::One(elim),
            Run::One(first) => Run::Many(region.run([first, elim])),
            Run::Many(run) if run.len() < LONG => {
                Run::Many(region.run(run.iter().copied().chain([elim])))
            }
            Run::Many(run) => Run::Long(region.alloc(Long {
                first: run[0],
                len: run.len().saturating_add(1),
                rest: Spine(Run::Many(run)),
                last: elim,
                flat: OnceCell::new(),
                region,
            })),
            Run::Long(long) => Run::Long(region.alloc(Long {
                first: long.first,
                len: long.len.saturating_add(1),
                rest: Spine(Run::Long(long)),
                last: elim,
                flat: OnceCell::new(),
                region,
            })),
        };
    }

    /// The spine with each of `elims` after the others, in order.
    ///
    /// # Cost
    ///
    /// One [`Spine::push`] for each.
    pub fn extend(&mut self, region: &'r Region, elims: impl IntoIterator<Item = Elim<'r>>) {
        for elim in elims {
            self.push(region, elim);
        }
    }
}

impl<'r> std::ops::Deref for Spine<'r> {
    type Target = [Elim<'r>];

    fn deref(&self) -> &[Elim<'r>] {
        self.as_slice()
    }
}

impl fmt::Debug for Spine<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), out)
    }
}

impl<'a, 'r> IntoIterator for &'a Spine<'r> {
    type Item = &'a Elim<'r>;
    type IntoIter = std::slice::Iter<'a, Elim<'r>>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

/// A telescope and a body, with the environment they are read in.
#[derive(Clone, Copy, Debug)]
pub struct Closure<'r> {
    /// What the binders of the telescope stand on.
    pub env: Env<'r>,
    /// The binders.
    pub telescope: TelescopeId,
    /// The body, under every binder.
    pub body: TermId,
}

impl Closure<'_> {
    /// Which closure this is: its environment by where it is kept, and its
    /// telescope and body by their ids.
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
/// persistent skew-binary random-access list of blocks: a push is one node in
/// the region, whether it brings one value or the arguments of a whole call,
/// a lookup is `O(log n)` in the blocks, and an environment shares every
/// block with the ones pushed onto it.
///
/// The list is a sequence of complete binary trees of blocks whose sizes are
/// `2^k - 1` and grow from the front, where only the first two may be equal.
/// A push either joins those first two under the new block or starts a tree
/// of one. So every node is the root of the first tree at the moment it is
/// pushed, and that is how it is stored: each node is an environment of its
/// own. Its `previous` is the environment it was pushed onto, which is also the
/// first half of its tree, and the second half of its tree is `previous.next`.
///
/// # Invariants
///
/// Every node is the head of an environment of its own: `count` is the number of
/// values of the environment it heads, `previous` is the environment it was pushed
/// onto, and the trees follow the skew-binary sizes, only the first two of
/// which may be equal. Nothing mutates a node once it is made, so a closure
/// that kept an environment sees the same values for ever, and `address` of an
/// environment is its identity in its region.
///
/// `lineage` of a node says, when it is known, which scope the environment
/// is: the values the elaborator gave the binders of the scope ending at a
/// node of the tree of scopes ([`crate::meta::ScopeId`]), then a run of
/// variables each at its own level. A metavariable made in a scope on that
/// path reads its scope here as it was ([`Env::lineage`]).
#[derive(Clone, Copy, Default)]
pub struct Env<'r>(Option<Ref<'r, Node<'r>>>);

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
struct Node<'r> {
    held: Held<'r>,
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
    prev: Env<'r>,
    /// The trees after this one: `previous` for a tree of one, and what came
    /// after the two joined trees otherwise.
    next: Env<'r>,
    /// The levels a sort of a term read in this environment stands at,
    /// where it is read as the body or the type of a global at an instance
    /// (`lang.md` 1.4). Every node of an environment holds the same.
    levels: Option<Ref<'r, Renaming<'r>>>,
}

/// The own levels of a global, sorted, and the level each stands at in one
/// mention of it (`lang.md` 1.4). A level that is not among them stands at
/// itself.
#[derive(Clone, Copy)]
struct Renaming<'r> {
    own: Thin<'r, LevelId>,
    to: Levels<'r>,
    /// The inner levels of the definition, sorted, each read as the inner
    /// level the mark of the mention names.
    inner: Thin<'r, LevelId>,
    /// The level that marks the mention, where the definition has inner
    /// levels.
    mark: Option<LevelId>,
}

/// A renaming of levels as [`Env::level_renaming`] gives it: each own level
/// at its level, and the inner levels with the level that marks them.
pub type LevelReading<'r> = (
    std::collections::BTreeMap<LevelId, LevelId>,
    Option<(&'r [LevelId], LevelId)>,
);

/// What one block holds.
#[derive(Clone, Copy)]
enum Held<'r> {
    /// One value, with the type of the variable it is when whoever brought
    /// the binder into scope said it: what a call through the variable is
    /// read by (rule 6 of `lang.md` 1.3).
    One(Value<'r>, Option<Ref<'r, Value<'r>>>),
    /// The values of a shared run, at least one, the first outermost. The
    /// run is the one its maker holds, so pushing it copies no value. A
    /// variable among them has no said type.
    Many(Args<'r>),
}

impl<'r> Held<'r> {
    /// How many values it holds.
    fn len(&self) -> u32 {
        match self {
            Held::One(..) => 1,
            Held::Many(values) => count(values.len()),
        }
    }

    /// The value `back` places in from its innermost one.
    fn value(&self, back: u32) -> Option<&Value<'r>> {
        match self {
            Held::One(value, _) => (back == 0).then_some(value),
            Held::Many(values) => {
                let at = values.len().checked_sub(1)?.checked_sub(back as usize)?;
                values.as_slice().get(at)
            }
        }
    }

    /// The type of the variable, when it is one and it was said.
    fn ty(&self) -> Option<&'r Value<'r>> {
        match self {
            Held::One(_, ty) => ty.map(Ref::get),
            Held::Many(_) => None,
        }
    }
}

impl<'r> Env<'r> {
    /// An environment that holds nothing.
    pub fn empty() -> Env<'r> {
        Env(None)
    }

    /// The environment in which a term written at `depth` reads each
    /// variable as itself.
    ///
    /// # Cost
    ///
    /// One value made for each of the `depth` variables, in `region`.
    pub fn identity(region: &'r crate::region::Region, depth: Lvl) -> Env<'r> {
        Env::empty().extend(region, (0..depth.0).map(|level| Value::var(Lvl(level))))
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
    pub fn is_same(&self, other: &Env<'r>) -> bool {
        match (self.0, other.0) {
            (Some(one), Some(two)) => one.offset() == two.offset(),
            (None, None) => true,
            _ => false,
        }
    }

    /// The address of its first cell, `0` when it holds nothing: two copies
    /// of one environment have the same one, and no other environment of
    /// its region has it.
    pub fn address(&self) -> usize {
        self.0.map_or(0, Ref::offset)
    }

    /// The level a new binder over this environment would have.
    pub fn level(&self) -> Lvl {
        Lvl(self.len())
    }

    /// The environment with one more value, innermost, its node made in
    /// `region`. The old one stays valid, which is what lets a closure keep
    /// it.
    pub fn push(&self, region: &'r Region, value: Value<'r>) -> Env<'r> {
        self.cons(region, Held::One(value, None))
    }

    /// The environment with one more value, a variable of that type.
    pub fn push_typed(&self, region: &'r Region, value: Value<'r>, ty: Value<'r>) -> Env<'r> {
        self.cons(region, Held::One(value, Some(region.alloc(ty))))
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
        region: &'r Region,
        value: Value<'r>,
        ty: Option<Value<'r>>,
        (scope, parent): (ScopeId, Option<ScopeId>),
    ) -> Env<'r> {
        let held = Held::One(value, ty.map(|ty| region.alloc(ty)));
        let lineage = match self.lineage() {
            Some(Lineage { top, vars: 0 }) if top == parent => Some(Lineage {
                top: Some(scope),
                vars: 0,
            }),
            _ => self.lineage_after(&held),
        };
        Env(Some(region.alloc(self.node_with(held, lineage))))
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
    fn cons(&self, region: &'r Region, held: Held<'r>) -> Env<'r> {
        Env(Some(region.alloc(self.node(held))))
    }

    /// Which scope the environment is once `held` is pushed with no node of
    /// the tree of scopes: one more variable of the run, where each value of
    /// `held` is the variable of its own level, and not known otherwise.
    fn lineage_after(&self, held: &Held<'r>) -> Option<Lineage> {
        let Lineage { top, vars } = self.lineage()?;
        let len = self.len();
        let itself = |at: u32, value: &Value| {
            matches!(value, Value::Rigid(Head::Var(level), spine)
                if level.0 == at && spine.is_empty())
        };
        let all = match held {
            Held::One(value, _) => itself(len, value),
            Held::Many(values) => values
                .as_slice()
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
    fn node(&self, held: Held<'r>) -> Node<'r> {
        let lineage = self.lineage_after(&held);
        self.node_with(held, lineage)
    }

    /// The same, of a known lineage.
    fn node_with(&self, held: Held<'r>, lineage: Option<Lineage>) -> Node<'r> {
        let own = held.len();
        let joined = self.first().and_then(|first| {
            let second = first.next.first()?;
            (second.size == first.size).then(|| {
                let size = first.size * 2 + 1;
                let count = first.count.saturating_add(second.count);
                (size, count, second.next)
            })
        });
        let (size, below, next) = joined.unwrap_or((1, 0, *self));
        Node {
            held,
            len: self.len().saturating_add(own),
            lineage,
            count: below.saturating_add(own),
            size,
            prev: *self,
            next,
            levels: self.first().and_then(|first| first.levels),
        }
    }

    /// The environment of no value in which a sort at an own level of a
    /// global, one of `own`, sorted, stands at the level of `to` at its
    /// place, as in the body and the type of the global at that instance
    /// (`lang.md` 1.4); a sort at one of its inner levels `inner`, sorted,
    /// stands at the inner level that the level `mark`, an own level, stands
    /// at there names. An empty instance is the global at its own levels,
    /// and gives the empty environment.
    ///
    /// # Cost
    ///
    /// A copy of `own` and `inner` into the region and one node, which holds
    /// no value: a tree of no value at the end of the list, which no walk to
    /// a value goes into.
    pub fn at_levels(
        region: &'r Region,
        own: &[LevelId],
        to: Levels<'r>,
        inner: &[LevelId],
        mark: Option<LevelId>,
    ) -> Env<'r> {
        if to.is_empty() {
            return Env::empty();
        }
        let mark = mark.and_then(|mark| {
            let at = own.binary_search(&mark).ok()?;
            to.as_slice().get(at).copied()
        });
        let renaming = Renaming {
            own: region.run_of(own),
            to,
            inner: region.run_of(inner),
            mark,
        };
        Env(Some(region.alloc(Node {
            held: Held::Many(Thin::empty()),
            len: 0,
            lineage: Some(Lineage { top: None, vars: 0 }),
            count: 0,
            size: 1,
            prev: Env::empty(),
            next: Env::empty(),
            levels: Some(region.alloc(renaming)),
        })))
    }

    /// The level a sort at `level` stands at in a term read in this
    /// environment (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// A binary search of the own levels of the instance it reads, when it
    /// reads one.
    pub fn stands_at(&self, cx: &crate::eval::Cx<'r>, level: LevelId) -> LevelId {
        let Some(renaming) = self.first().and_then(|first| first.levels) else {
            debug_trace_level(level);
            return level;
        };
        let renaming = renaming.get();
        if let Ok(at) = renaming.own.as_slice().binary_search(&level) {
            if at >= renaming.to.as_slice().len() {
                debug_trace_empty(u32::MAX - 2);
            }
            return renaming.to.as_slice().get(at).copied().unwrap_or(level);
        }
        match renaming.mark {
            Some(mark) if renaming.inner.as_slice().binary_search(&level).is_ok() => {
                cx.inner_level(level, mark)
            }
            _ => level,
        }
    }

    /// The environment of no value that reads levels as this one does: what
    /// a decided hole read here keeps, so that its goal is read at the
    /// levels of the instance it was read at (`lang.md` 1.4). The empty one
    /// where this one renames no level.
    ///
    /// # Cost
    ///
    /// Constant: one node in the region where a level is renamed.
    pub fn levels_only(&self, region: &'r Region) -> Env<'r> {
        let Some(levels) = self.first().and_then(|first| first.levels) else {
            return Env::empty();
        };
        if self.is_empty() {
            return *self;
        }
        Env(Some(region.alloc(Node {
            held: Held::Many(Thin::empty()),
            len: 0,
            lineage: Some(Lineage { top: None, vars: 0 }),
            count: 0,
            size: 1,
            prev: Env::empty(),
            next: Env::empty(),
            levels: Some(levels),
        })))
    }

    /// The renaming of levels this environment reads by, as a map of each
    /// own level to its level and the inner levels with the level that
    /// marks them: `None` where it renames none.
    ///
    /// # Cost
    ///
    /// Linear in the own levels of the renaming.
    pub fn level_renaming(&self) -> Option<LevelReading<'r>> {
        let renaming = self.first().and_then(|first| first.levels)?.get();
        let map = renaming
            .own
            .as_slice()
            .iter()
            .copied()
            .zip(renaming.to.as_slice().iter().copied())
            .collect();
        let inner = renaming.mark.map(|mark| (renaming.inner.as_slice(), mark));
        Some((map, inner))
    }

    /// True when a sort read in this environment may stand at another level
    /// than its own: the environment reads a global at an instance.
    pub fn renames_levels(&self) -> bool {
        self.first().is_some_and(|first| first.levels.is_some())
    }

    /// The type of the variable bound at a level, when it was said.
    ///
    /// # Cost
    ///
    /// One [`Env::slot`] walk: logarithmic in the number of blocks of the
    /// environment.
    pub fn type_at(&self, level: Lvl) -> Option<&'r Value<'r>> {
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
    pub fn at_level(&self, level: Lvl) -> Option<&'r Value<'r>> {
        let back = self.len().checked_sub(1)?.checked_sub(level.0)?;
        self.lookup(Ix(back))
    }

    /// The environment with every value of `values`, the first one outermost.
    /// Two or more go in as one block, so the push costs the run and one
    /// node, however many values there are.
    ///
    /// # Cost
    ///
    /// Linear in the number of values given, to copy them into one run, and
    /// one node, however many they are. Zero values or one go in with no run.
    ///
    /// # Called by
    ///
    /// [`crate::eval::close_body`].
    pub fn extend(
        &self,
        region: &'r Region,
        values: impl IntoIterator<Item = Value<'r>>,
    ) -> Env<'r> {
        let mut values = values.into_iter();
        match values.size_hint() {
            (0, Some(0)) => return *self,
            (1, Some(1)) => {
                return match values.next() {
                    Some(value) => self.push(region, value),
                    None => *self,
                };
            }
            _ => {}
        }
        // A run of known length is written straight into the region.
        let run: Args<'r> = region.run(values);
        self.extend_shared(region, &run)
    }

    /// The same for a run of values, which goes in as one block: the node
    /// shares the run, and no value is copied. A run of none leaves the
    /// environment as it is.
    ///
    /// # Cost
    ///
    /// Constant: one node in the region that shares the run. It reads at most
    /// the first two nodes of `self` to see whether the trees join.
    ///
    /// # Called by
    ///
    /// [`Env::extend`], [`crate::eval::apply_fix`], [`crate::eval::apply_at`].
    pub fn extend_shared(&self, region: &'r Region, values: &Args<'r>) -> Env<'r> {
        if values.is_empty() {
            return *self;
        }
        self.cons(region, Held::Many(*values))
    }

    /// The shared run of `count` values whose outermost is at index `first`,
    /// when one block of the environment is exactly those values.
    ///
    /// # Cost
    ///
    /// One [`Env::slot`] walk: logarithmic in the number of blocks, and a copy
    /// of the word of the run when it is found.
    ///
    /// # Called by
    ///
    /// `crate::eval::eval_list`.
    pub(crate) fn run_at(&self, first: Ix, len: usize) -> Option<Args<'r>> {
        let (node, back) = self.slot(first)?;
        match &node.held {
            Held::Many(run) if run.len() == len && back as usize + 1 == len => Some(*run),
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
    pub fn lookup(&self, ix: Ix) -> Option<&'r Value<'r>> {
        let (node, back) = self.slot(ix)?;
        node.held.value(back)
    }

    /// The block that holds the value at this index, and how many places in
    /// from the innermost value of the block it is. The walk goes along the
    /// trees until the one that holds the index, then down that tree, whose
    /// values in index order are those of its root, its first half, its
    /// second half.
    fn slot(&self, ix: Ix) -> Option<(&'r Node<'r>, u32)> {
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
    fn first(&self) -> Option<&'r Node<'r>> {
        self.0.map(Ref::get)
    }
}

/// The values innermost first, each with its type when it has one. Each node
/// is reached twice through the structure, so a derived form would print the
/// list over and over.
impl fmt::Debug for Env<'_> {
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

/// A value that was computed, and what it rests on.
#[derive(Clone, Copy)]
struct Cache<'r> {
    value: Value<'r>,
    /// `None`: the work read no local definition, so the value holds wherever
    /// it is used. `Some(stamp)`: it holds only while that definition is in
    /// force.
    rests_on: Option<DefStamp>,
    /// What the work read, by its place in the reads the context keeps
    /// ([`Cx::keep_lazy_reads`]), or [`READ_UNKNOWN`] for a work run with
    /// no read noted, or [`READ_NOTHING`].
    reads: u32,
}

/// The reads of a cell filled with no read noted, which are not known.
const READ_UNKNOWN: u32 = u32::MAX;

/// The reads of a cell that read nothing.
const READ_NOTHING: u32 = u32::MAX - 1;

/// The work that fills the cell of a `Lazy`: one of the steps of evaluation
/// that may be put off. They are named here and not kept as a closure, so a
/// `Lazy` is one pointer and a glued value takes no more room than one that
/// is not. Each takes the context to read and the depth it is run at,
/// so that a chain of unfoldings counts against `MAX_DEPTH` like any other
/// recursion.
pub enum Work<'r> {
    /// None: the cell was filled when it was made.
    Ready,
    /// The body of a global, read in no environment but the levels of its
    /// mention.
    Global(GlobalId, TermId, Levels<'r>),
    /// A term read in an environment.
    Eval(Env<'r>, TermId),
    /// The body of a local function made in that environment, called with
    /// those arguments.
    Fix(FixId, Env<'r>, Args<'r>),
    /// The value of another cell, applied to those arguments.
    Apply(Lazy<'r>, Args<'r>),
    /// A call of a global whose rule the checker takes when the call is
    /// forced: what the rule gives, or the global's value in the cell
    /// applied to those arguments where no rule fires.
    Rule(GlobalId, Lazy<'r>, Args<'r>),
    /// One field of the value of another cell.
    Project(Lazy<'r>, u32, Name),
    /// A `match` on the value of another cell, with its environment.
    Match(Lazy<'r>, MatchId, Env<'r>),
    /// Any work at all, for a test that counts how often it runs.
    #[cfg(test)]
    Test(&'r TestWork<'r>),
}

/// The work of a test.
#[cfg(test)]
type TestWork<'r> = dyn Fn(&Cx<'r>, u32) -> Result<Value<'r>, CoreError> + 'r;

/// What every copy of a `Lazy` shares: the cell, and the work that fills it.
/// The work and the cell are one place in the region, so a glued value takes
/// one and a copy of it none.
struct Glued<'r> {
    cell: Cell<Option<Cache<'r>>>,
    work: Work<'r>,
}

/// A value that is computed the first time someone asks for it, and then kept.
///
/// A cache is an inference rule, so the cell knows what its value rests on.
/// The work of a glued call reads the local definitions of `Cx`:
/// `natural_sum(a, b)` is `7` while `a` is `3` and `b` is `4`, and stuck once
/// the branch that said so is left. So `get` watches the count of reads: a
/// work that read none is kept for good, and one that read some is kept with
/// the stamp of the innermost definition in force and used again only while
/// that very definition is still there.
///
/// # Invariants
///
/// Every copy shares one cell. The cell holds a value only when the work that
/// filled it was run, and then with the stamp of the local definition it
/// read, if any; it is used again only while that definition is in force. A
/// cell whose value no longer stands is emptied before the work runs again,
/// so a work that asks for its own cell finds it empty and computes it again.
#[derive(Clone, Copy)]
pub struct Lazy<'r> {
    glued: Ref<'r, Glued<'r>>,
}

impl<'r> Lazy<'r> {
    /// A value that `work` computes when someone first asks.
    ///
    /// # Cost
    ///
    /// Constant: one place in `region` for the cell and its work. The work is
    /// not run.
    pub fn new(region: &'r Region, work: Work<'r>) -> Lazy<'r> {
        Lazy {
            glued: region.alloc(Glued {
                cell: Cell::new(None),
                work,
            }),
        }
    }

    /// A value that is already there and rests on nothing.
    ///
    /// # Cost
    ///
    /// Constant: one place in `region`, holding the value already computed.
    pub fn ready(region: &'r Region, value: Value<'r>) -> Lazy<'r> {
        Lazy {
            glued: region.alloc(Glued {
                cell: Cell::new(Some(Cache {
                    value,
                    rests_on: None,
                    reads: READ_NOTHING,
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
    /// A [`Lazy::peek`] when the cell is full, which is constant and copies the
    /// value. Otherwise it runs the work once and keeps the
    /// value: the cost of that evaluation, one [`crate::eval::eval_at`], one
    /// [`crate::eval::apply_at`] and so on, as its `Work` names. A work that
    /// read a local definition is kept only for as long as that definition
    /// stands, so it runs again when the definition is gone and comes back. The
    /// work of a chain of `Apply`, `Project` and `Match` forces the cell it is
    /// made on first, so a call built on a call pays for each link once. The
    /// work of a `Rule` tries the rule first ([`crate::eval::reduce_builtin`]),
    /// and forces the global's cell only when the rule does not fire.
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
    pub fn get(&self, cx: &Cx<'r>, depth: u32) -> Result<Value<'r>, CoreError> {
        if let Some(value) = self.peek(cx) {
            return Ok(value);
        }
        let before = cx.def_reads();
        // A run that reads the value later, in another run of
        // `lus_term::read_set`, reads what the work read.
        let (value, reads) = lus_term::read_set::capture(|| self.run(cx, depth));
        let value = value?;
        let reads = match reads {
            Some(reads) if reads.is_empty() => READ_NOTHING,
            Some(reads) => cx.keep_lazy_reads(reads),
            None => READ_UNKNOWN,
        };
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
            value,
            rests_on,
            reads,
        }));
        Ok(value)
    }

    /// True when the work of this cell is a rule that waits for the value
    /// of its call to be asked (`Work::Rule`).
    #[inline]
    pub(crate) fn waits_on_rule(&self) -> bool {
        matches!(self.glued.work, Work::Rule(..))
    }

    /// The cell of the call a glued value stands on, with `links`
    /// eliminations after the call: this one when there are none, and
    /// otherwise, one link at a time, the cell the work of an `Apply`, a
    /// `Project` or a `Match` is made on. Each elimination of a glued value
    /// makes one such cell.
    ///
    /// # Cost
    ///
    /// Linear in `links`.
    ///
    /// # Called by
    ///
    /// `crate::quote::quote_in`.
    #[inline]
    pub(crate) fn made_on(&self, links: usize) -> Option<Lazy<'r>> {
        let mut cell = *self;
        for _ in 0..links {
            cell = match &cell.glued.work {
                Work::Apply(made_on, _) | Work::Project(made_on, ..) | Work::Match(made_on, ..) => {
                    *made_on
                }
                _ => return None,
            };
        }
        Some(cell)
    }

    /// The value the work computes.
    fn run(&self, cx: &Cx<'r>, depth: u32) -> Result<Value<'r>, CoreError> {
        match &self.glued.work {
            // A `Lazy` with no work and an empty cell cannot be made: `ready`
            // fills the cell and `new` gives the work.
            Work::Ready => Err(CoreError::Malformed),
            Work::Global(id, body, levels) => {
                lus_term::read_set::body(*id);
                let env = eval::levels_env(cx, *id, *levels);
                let value = eval::eval_at(cx, &env, *body, depth)?;
                crate::named::named_constant(cx, *id, value, depth)
            }
            Work::Eval(env, term) => eval::eval_at(cx, env, *term, depth),
            Work::Fix(id, made_in, args) => eval::apply_fix(cx, *id, made_in, *args, depth),
            Work::Apply(work, args) => {
                let value = work.get(cx, depth)?;
                eval::apply_at(cx, value, *args, depth)
            }
            Work::Rule(id, work, args) => eval::forced_call(cx, *id, work, *args, depth),
            Work::Project(work, field, name) => {
                let value = work.get(cx, depth)?;
                eval::project_at(cx, value, *field, *name, depth)
            }
            // The `match` waits on the head of its scrutinee, so the
            // scrutinee is computed as far as `force` goes, through the cells
            // it filled already. Taken one cell at a time, each glued step of
            // it would be put under a new glued `match`: a scrutinee that is
            // stuck `n` calls deep, as `f(n)` of `natural_sum(f(n - 1), x)` is, would
            // cost `n` new cells at each `match` that waits on it.
            Work::Match(work, id, env) => {
                let value = eval::force_at(cx, work.get(cx, depth)?, depth)?;
                eval::match_value(cx, value, *id, *env, depth)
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
    /// Constant: it reads the cell and copies the value. When the value rests
    /// on a local definition it asks [`crate::eval::Cx::def_is_live`], and
    /// counts the read; one that no longer stands is emptied out.
    ///
    /// # Called by
    ///
    /// [`Lazy::get`], [`crate::eval::force_at`].
    pub fn peek(&self, cx: &Cx<'r>) -> Option<Value<'r>> {
        if let Work::Global(id, ..) = &self.glued.work {
            lus_term::read_set::body(*id);
        }
        let cell = &self.glued.cell;
        let cache = cell.get()?;
        // The reads the work made are noted again in each run that reads the
        // value, once: `lus_term::read_set` keeps what it noted lately. A value
        // whose reads are not known is computed again where they are noted.
        if lus_term::read_set::on()
            && cache.reads != READ_NOTHING
            && !cx.replay_lazy_reads(cache.reads)
        {
            return None;
        }
        match cache.rests_on {
            None => Some(cache.value),
            // Reading a value that rests on a definition is a read of that
            // definition, so the cell around this one is stamped too.
            Some(stamp) if cx.def_is_live(stamp) => {
                cx.count_def_read();
                Some(cache.value)
            }
            // The definition it rested on is gone: the work runs again, on
            // an empty cell, so a work that asks for this very value
            // computes it again.
            Some(_) => {
                cell.set(None);
                None
            }
        }
    }

    /// The address of the cell every copy of this `Lazy` shares: two copies
    /// of one value have the same one, and no other `Lazy` of the region has
    /// it.
    pub fn address(&self) -> usize {
        self.glued.offset()
    }

    /// True when the cell holds a value, whatever it rests on. Only the
    /// `Debug` form asks.
    fn is_computed(&self) -> bool {
        self.glued.cell.get().is_some()
    }
}

impl fmt::Debug for Lazy<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(if self.is_computed() {
            "<forced>"
        } else {
            "<lazy>"
        })
    }
}

/// DEBUG: a backtrace where a sort at the level `LUS_TRACE_LEVEL` names is
/// read with no renaming, the first few times.
pub fn debug_trace_level(level: LevelId) {
    thread_local! {
        static SEEN: std::cell::Cell<(Option<u32>, u32)> = const { std::cell::Cell::new((None, 0)) };
    }
    SEEN.with(|seen| {
        let (wanted, count) = seen.get();
        let wanted = match wanted {
            Some(wanted) => wanted,
            None => {
                let wanted = std::env::var("LUS_TRACE_LEVEL")
                    .ok()
                    .and_then(|text| text.parse().ok())
                    .unwrap_or(u32::MAX);
                seen.set((Some(wanted), count));
                wanted
            }
        };
        let closed = crate::level::DEBUG_OWNED.with(|owned| owned.borrow().0.contains(&level));
        if level.index() == wanted && closed && count < 400 {
            seen.set((Some(wanted), count + 1));
            eprintln!(
                "LUSLEVELREAD {} {}",
                level.index(),
                std::backtrace::Backtrace::force_capture()
            );
        }
    });
}

/// DEBUG: a backtrace where a global with a closed context is read at no
/// instance, the first few times.
pub fn debug_trace_empty(id: u32) {
    thread_local! {
        static COUNT: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    }
    COUNT.with(|count| {
        if count.get() < 300 {
            count.set(count.get() + 1);
            eprintln!(
                "LUSEMPTYREAD {} {}",
                id,
                std::backtrace::Backtrace::force_capture()
            );
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;

    #[test]
    fn a_value_and_what_holds_one_are_made_of_four_byte_parts() {
        assert_eq!((size_of::<Value>(), align_of::<Value>()), (28, 4));
        assert_eq!(size_of::<Option<Value>>(), 28);
        // A node holds the levels its terms are read at, the same in every
        // node of an environment, so a sort reads them in one step.
        assert_eq!(size_of::<Node>(), 68);
        // The cell of a glued value, with the place of the reads its work
        // made.
        assert_eq!(size_of::<Cell<Option<Cache>>>(), 44);
        assert_eq!(size_of::<FormValue>(), 60);
        assert_eq!(Bits::new(u64::MAX - 3).get(), u64::MAX - 3);
    }

    fn nat<'r>(value: u64) -> Value<'r> {
        Value::Integer(IntegerType::U64, Bits::new(value))
    }

    fn as_u64(value: Option<&Value>) -> Option<u64> {
        match value {
            Some(Value::Integer(IntegerType::U64, value)) => Some(value.get()),
            _ => None,
        }
    }

    #[test]
    fn extending_keeps_the_order_it_was_given() {
        // The first value of the list is the outermost binder, so it has the
        // largest index, as a telescope does.
        let region = Region::new();
        let env = Env::empty().extend(&region, [nat(1), nat(2), nat(3)]);
        assert_eq!(as_u64(env.lookup(Ix(0))), Some(3));
        assert_eq!(as_u64(env.lookup(Ix(2))), Some(1));
    }

    /// Every environment on the way from empty to `n` values, each with its
    /// value `k` at level `k`, typed when `k` is a multiple of three.
    fn every_prefix(region: &Region, n: u64) -> Vec<Env<'_>> {
        let mut envs = vec![Env::empty()];
        for k in 0..n {
            let last = envs.last().copied().unwrap_or_default();
            envs.push(if k % 3 == 0 {
                last.push_typed(region, nat(k), nat(k + 1000))
            } else {
                last.push(region, nat(k))
            });
        }
        envs
    }

    #[test]
    fn every_index_reads_its_value_after_any_number_of_pushes() {
        // The sizes 1, 3, 7, 15, 31, 63, 127 and the pushes between them are
        // where the trees join, so every shape up to seven levels is read.
        let region = Region::new();
        for (n, env) in every_prefix(&region, 300).iter().enumerate() {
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
    fn every_prefix_in_blocks(region: &Region, n: u64) -> Vec<Env<'_>> {
        let mut envs = vec![Env::empty()];
        let mut k = 0;
        while k < n {
            let last = envs.last().copied().unwrap_or_default();
            let next = if k % 5 == 0 {
                let run: Args = region.run((k..k + 2 + k % 3).map(nat));
                k += run.len() as u64;
                last.extend_shared(region, &run)
            } else if k % 3 == 0 {
                k += 1;
                last.push_typed(region, nat(k - 1), nat(k - 1 + 1000))
            } else {
                k += 1;
                last.push(region, nat(k - 1))
            };
            envs.push(next);
        }
        envs
    }

    #[test]
    fn a_shared_run_goes_in_as_one_block_and_reads_as_its_values() {
        let region = Region::new();
        for env in every_prefix_in_blocks(&region, 300) {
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
        let base = every_prefix(&region, 10).pop().unwrap_or_default();
        let run: Args = region.run([nat(10), nat(11), nat(12)]);
        let inner = base.extend_shared(&region, &run);
        assert_eq!(inner.len(), 13);
        assert!(inner.first().is_some_and(|node| node.prev.is_same(&base)));
        assert!(inner.type_at(Lvl(11)).is_none());
        assert_eq!(as_u64(inner.type_at(Lvl(9))), Some(1009));
        assert!(
            base.extend_shared(&region, &region.run(Vec::new()))
                .is_same(&base)
        );
    }

    #[test]
    fn a_type_is_kept_with_its_value() {
        let region = Region::new();
        for (n, env) in every_prefix(&region, 100).iter().enumerate() {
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
        let region = Region::new();
        let envs = every_prefix(&region, 64);
        for pair in envs.windows(2) {
            let (outer, inner) = (&pair[0], &pair[1]);
            let shared = match (outer.first(), inner.first()) {
                (Some(outer), Some(inner)) => inner
                    .prev
                    .first()
                    .is_some_and(|prev| std::ptr::eq(prev, outer)),
                (None, Some(inner)) => inner.prev.is_empty(),
                _ => false,
            };
            assert!(shared);
        }
        // Two environments pushed onto one base each read their own value
        // and the whole base, and the base is untouched.
        let base = envs[40];
        let left = base.push(&region, nat(500));
        let right = base.push(&region, nat(600)).push(&region, nat(601));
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
        let region = Region::new();
        let env = Env::empty()
            .push(&region, nat(1))
            .push_typed(&region, nat(2), nat(3));
        let expected = format!("[{:?}, {:?}]", (nat(2), nat(3)), nat(1));
        assert_eq!(format!("{env:?}"), expected);
        // Each value is printed once, however the trees share it.
        let long = every_prefix(&region, 64).pop().unwrap_or_default();
        let per_value = format!("{:?}", nat(0)).matches("FixedInteger").count();
        assert_eq!(
            format!("{long:?}").matches("FixedInteger").count(),
            per_value * (64 + 22)
        );
    }

    #[test]
    fn a_lazy_runs_its_work_once_and_keeps_the_answer() {
        let runs = Rc::new(std::cell::Cell::new(0u32));
        let counter = Rc::clone(&runs);
        let work = test_work(move |_, _| {
            counter.set(counter.get() + 1);
            Ok(nat(4))
        });
        let region = Region::new();
        let cx = Cx::empty(&region);
        let lazy = Lazy::new(&region, Work::Test(&work));
        assert!(lazy.peek(&cx).is_none());
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(4));
        assert_eq!(as_u64(lazy.get(&cx, 0).ok().as_ref()), Some(4));
        // A copy shares the answer with the one it was copied from.
        let copy = lazy;
        assert_eq!(as_u64(copy.get(&cx, 0).ok().as_ref()), Some(4));
        assert_eq!(runs.get(), 1);
    }

    /// The closure as the work of a test: the bound gives the closure the
    /// signature a `Lazy` of the region calls it with.
    fn test_work<'r, F>(work: F) -> F
    where
        F: Fn(&Cx<'r>, u32) -> Result<Value<'r>, CoreError> + 'r,
    {
        work
    }

    /// A work that says how many times it ran and reads what the variable at
    /// level 0 is defined as, as `force` does.
    ///
    /// A macro and not a function: a closure returned as `impl Fn` might
    /// read the region when it is dropped, as far as the borrow checker
    /// knows, and the region holds a reference to it.
    macro_rules! reading_work {
        ($runs:expr) => {{
            let runs = Rc::clone($runs);
            test_work(move |cx, depth| {
                runs.set(runs.get().saturating_add(1));
                crate::eval::force_at(cx, Value::var(Lvl(0)), depth)
            })
        }};
    }

    #[test]
    fn a_value_that_rests_on_no_definition_is_computed_once() {
        let runs = Rc::new(Cell::new(0u32));
        let counted = Rc::clone(&runs);
        let work = test_work(move |_, _| {
            counted.set(counted.get() + 1);
            Ok(nat(4))
        });
        let region = Region::new();
        let mut cx = Cx::empty(&region);
        let lazy = Lazy::new(&region, Work::Test(&work));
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
        let region = Region::new();
        let runs = Rc::new(Cell::new(0u32));
        let work = reading_work!(&runs);
        let mut cx = Cx::empty(&region);
        let lazy = Lazy::new(&region, Work::Test(&work));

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
        let region = Region::new();
        let runs = Rc::new(Cell::new(0u32));
        let work = reading_work!(&runs);
        let mut cx = Cx::empty(&region);
        let lazy = Lazy::new(&region, Work::Test(&work));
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
        let region = Region::new();
        let inner_runs = Rc::new(Cell::new(0u32));
        let outer_runs = Rc::new(Cell::new(0u32));
        let inner_work = reading_work!(&inner_runs);
        let inner = Lazy::new(&region, Work::Test(&inner_work));
        let counted = Rc::clone(&outer_runs);
        let nested = inner;
        let outer_work = test_work(move |cx, depth| {
            counted.set(counted.get() + 1);
            nested.get(cx, depth)
        });
        let outer = Lazy::new(&region, Work::Test(&outer_work));
        let mut cx = Cx::empty(&region);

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
        let work = test_work(|_, _| Err(CoreError::BadId));
        let region = Region::new();
        let cx = Cx::empty(&region);
        let lazy = Lazy::new(&region, Work::Test(&work));
        assert_eq!(lazy.get(&cx, 0).err(), Some(CoreError::BadId));
        assert!(lazy.peek(&cx).is_none());
    }
}
