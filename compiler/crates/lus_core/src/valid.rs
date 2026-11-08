//! `Valid` (`lang.md` 3.5): whether a list of contents of `Byte` is a value
//! of a type. It is decided by looking at the type, then at the bytes:
//!
//! - at an integer type and at `Byte`, every byte is full;
//! - at a `Pointer(T)`, the bytes are the eight pieces of one address, in
//!   order;
//! - at an `Array(T, n)`, the bytes of each element are read at `T`;
//! - at a tuple type and at a `type` with one constructor, the bytes of
//!   each field are read at the type of the field, and the bytes of padding
//!   are free;
//! - at a `type` with a tag, the bytes of the tag are closed numbers that
//!   make the number of one constructor, lowest byte first, the bytes of
//!   the fields of that constructor are read at their types, and every
//!   other byte is free;
//! - at a type of the one-word shape, the bytes are the eight pieces of one
//!   address, in order, or eight zeros;
//! - at `Unaligned(T)`, the bytes are read at `T`;
//! - at a function type, never;
//! - at a type whose layout is not known, it is not decided;
//! - `to_bytes(value)` with `value: T` is a value of `T`.
//!
//! A type with a field that is erased or tracked is no type of bytes: a
//! proof or a token is not made from them. In a type with a tag, the bytes
//! whose tag names a constructor with such a field are no value.
//!
//! The layouts are those of `lang.md` section 5: the fields in the program
//! in the order they are declared, each at the next offset its alignment
//! divides, and the size rounded up to the largest alignment. A type of two
//! constructors, one with no field in the program and one whose one leaf in
//! the program is a `Pointer`, is one word. Every other type of several
//! constructors is a tag, one word, then the fields of each constructor as
//! a struct of its own, every one at the first offset after the tag that
//! the largest alignment among them divides.
//!
//! The bytes are read as far as they are known: a list written out, the
//! `contents` of a list of bytes, an `append`, a `replicate`, and
//! `to_bytes(value)` by the layout of the type of `value`. Where the length
//! of a part is no number, `Equal(length(bytes), size(T))` is owed first, and
//! who asks proves it by `lang.md` 3.1. The bytes before that part are read
//! at their place. The place of what follows is not known, and those bytes
//! are a value only where the type asks no more of them than to be full.

use crate::class::{Class4, Locals, class_of};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::count;
use crate::eval::{Cx, Unfolding, apply, eval_at, force_at, force_at_with};
use crate::integer::{Integer, integer_at};
use crate::level::LevelGraph;
use crate::nat::BigUint;
use crate::value::{Elim, Env, Head, Spine, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Lvl, Name, Origin, TypeConId};
use lus_term::library::Known;
use lus_term::term::{Binder, Written};

/// The most runs a layout or a list of bytes is read as. A type or a list
/// past it is not decided.
const MAX_RUNS: usize = 1 << 16;

/// What `Valid` says of a type and bytes.
#[derive(Clone, Debug)]
pub enum Valid<'r> {
    /// The bytes are a value of the type.
    Yes,
    /// The bytes are `to_bytes` of a value of the type, and this proves the
    /// value filled (`lang.md` 3.5, `Kept`).
    Filled(Value<'r>),
    /// They are not, or no bytes are.
    No(Fails<'r>),
    /// It is not decided.
    Open(Fails<'r>),
    /// The length of a part of the bytes is no number, and
    /// `Equal(length(bytes), size(T))` is owed before they are read (`lang.md`
    /// 3.5, "The length").
    Length(Length<'r>),
    /// The bytes are a value of the type once each of these is proved: a
    /// `Pointer` read from the pieces of an address whose cell is not known to
    /// end below `2^64` at the type it is read at (`lang.md` 3.5, "The
    /// bound of an address").
    Bounds(Vec<Bound<'r>>),
}

/// What a `Pointer(T)` read from the pieces of the address `of: Pointer(U)` owes:
/// `NaturalLess(natural_sum(natural(address(of)), size(T)), power_of_two(64))`.
#[derive(Clone, Debug)]
pub struct Bound<'r> {
    /// The address whose pieces the bytes are.
    pub of: Value<'r>,
    /// `U`, the type it points to.
    pub from: Value<'r>,
    /// `T`, the type the `Pointer` that is read points to.
    pub to: Value<'r>,
    /// `size(T)`, a `Natural`: a number where the layout of `T` is closed.
    pub size: Value<'r>,
    /// The field the `Pointer` is in.
    pub path: Vec<Name>,
    /// Its first byte.
    pub byte: u64,
}

/// How many the bytes are, where a part of them has a length that is no
/// number, and how many the type has.
#[derive(Clone, Debug)]
pub struct Length<'r> {
    /// The bytes that are counted one by one.
    pub counted: u64,
    /// The length of each part that is not, in order: a `Natural`.
    pub counts: Vec<Value<'r>>,
    /// The size of the type.
    pub size: u64,
}

impl<'r> Valid<'r> {
    /// Whether the bytes are a value of the type.
    pub fn is_yes(&self) -> bool {
        matches!(self, Valid::Yes)
    }
}

/// Where a reading stopped, and why.
#[derive(Clone, Debug)]
pub struct Fails<'r> {
    /// The fields the walk went into, the outermost first.
    pub path: Vec<Name>,
    /// The byte that no rule reads, counted from the first, when its place
    /// is known.
    pub byte: Option<u64>,
    /// Why.
    pub why: Why<'r>,
}

/// What an integer type and `Byte` ask of a byte: that it is full.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Leaf {
    /// A byte of an integer.
    Integer,
    /// A `Byte`.
    Byte,
}

/// What a byte is, where a type asks a piece of an address or a closed
/// number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Found {
    /// `.Uninitialized`.
    Uninit,
    /// A number.
    Number,
    /// A byte that nothing says is what the type asks.
    NotKnown,
    /// A piece of an address, where a closed number is asked.
    Piece,
    /// A piece of an address, but not the next one of the address the
    /// first byte names.
    OtherPiece,
}

/// What a type asks of bytes that is read at a place, and of no bytes
/// whose place is not known.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Placed {
    /// The pieces of an address: a `Pointer`.
    Address,
    /// A tag.
    Tag,
    /// The niche of a type of the niche shape.
    Niche,
}

/// Why a reading stopped.
#[derive(Clone, Debug)]
pub enum Why<'r> {
    /// A byte is `.Uninitialized` where the type asks a full one.
    Uninit(Leaf),
    /// This part of the bytes is not known to be full.
    NotFull(Leaf, Value<'r>),
    /// A byte is not the piece a `Pointer` asks. The number is the piece.
    NotPiece(Found, u64),
    /// The bytes are the pieces of an address that a value holds in a field
    /// and that no term names, and a cell of the type the `Pointer` is read at
    /// is not known to be at most as large as the cell it points to. The
    /// type that is read, and the type the address points to.
    NoBound(Value<'r>, Value<'r>),
    /// The bytes are fewer than the type has: how many, and the size.
    Short(u64, u64),
    /// The bytes are more than the type has: the size.
    Long(u64),
    /// The length of this part of the bytes is no number, so the place of
    /// each byte after it is not known.
    NoPlace(Value<'r>),
    /// The same, where the type asks there what is read at a place.
    NoPlaceOf(Value<'r>, Placed),
    /// The type is, or holds, a function type.
    Function,
    /// A field is erased.
    Erased,
    /// A field is tracked.
    Tracked,
    /// An array of this many cells, not zero, whose cells have no size: one
    /// list of bytes is the value of every such array.
    NoSizeCells(u64),
    /// A type of several constructors with no tag: no bytes tell which
    /// constructor a value is.
    NoTag,
    /// A byte of a tag is no closed number.
    NotTag(Found),
    /// The tag is this number, and the type has this many constructors.
    NoConstructor(u64, u64),
    /// This value, whose type has a tag, computes to no constructor: no
    /// rule reads its bytes at another type.
    NotConstructor(Value<'r>),
    /// The layout of this part of the type is not known. The names are
    /// those of the variables it stands under, past those of the type.
    Layout(Value<'r>, Vec<Name>),
    /// Below part 1, a byte of an integer is not a number: a piece of an
    /// address, or a byte not known to be either. The integer it makes has
    /// bytes that are numbers, so they are not these.
    NotNumber(Found),
    /// Below part 1, a byte of padding is not `.Uninitialized`: the value it makes
    /// has no byte there.
    Padding(Found),
}

/// The `T` and the `bytes` of a type that is `Valid(T, bytes)`.
///
/// # Cost
///
/// One [`force_at`] of `ty`: its head is unfolded and its arguments are not
/// walked. The two arguments are cloned, which shares them.
///
/// # Called by
///
/// `lus_elab::holes::Decide::valid_hole`,
/// `lus_elab::holes::Decide::plain_array`.
pub fn valid_of<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<Option<(Value<'r>, Value<'r>)>, CoreError> {
    let Some(former) = cx.signature().builtins().type_con(Known::BytesValid) else {
        return Ok(None);
    };
    let Value::TypeCon(id, args, ..) = force_at(cx, *ty, rec)? else {
        return Ok(None);
    };
    if id != former {
        return Ok(None);
    }
    Ok(match &args[..] {
        [of, bytes] => Some((*of, *bytes)),
        _ => None,
    })
}

/// The type `Kept(T, bytes, part)`.
///
/// # Cost
///
/// Constant time: it looks up the former of `Kept` and builds the type from
/// three shared values.
///
/// # Called by
///
/// `lus_elab::holes::Decide::kept_hole`.
pub fn kept_goal<'r>(
    cx: &mut Cx<'r>,
    (ty, bytes, part): (&Value<'r>, &Value<'r>, &Value<'r>),
) -> Result<Option<Value<'r>>, CoreError> {
    let Some(former) = cx.signature().builtins().type_con(Known::BytesKept) else {
        return Ok(None);
    };
    let args = vec![*ty, *bytes, *part];
    Ok(Some(crate::make::type_con_value(
        cx,
        former,
        cx.region().run(args),
    )))
}

/// Whether `bytes` is a value of the type `ty`. Both stand under `locals`.
/// `levels` takes the edges that comparing two sorts records.
///
/// Bytes with a part whose length is no number are read once `long` says
/// that `Equal(length(bytes), size(T))` is proved. Until then the answer is
/// that length, which is owed first.
///
/// `held` says, by level, which variables are held in the program: an array
/// in hand is `n` values, so the bytes of one are full where its type asks
/// (`lang.md` 2.10, 3.5).
///
/// # Cost
///
/// One reading of the type and the bytes, with nothing kept between calls. It
/// lays out `ty` with one walk of the type, which clones the telescope of a
/// record at each level and expands an array into one run of the layout for
/// each cell, so a layout past [`MAX_RUNS`] runs is not decided. It forces the
/// bytes once to see whether they are `to_bytes(value)`, and then converts the
/// type of that value with `ty` in full, which is one [`convert_at`]. The bytes
/// are then read as runs, a list as written, `append`, `replicate`, `contents`
/// or `to_bytes`, at most [`MAX_RUNS`] runs and [`MAX_DEPTH`] steps deep, and
/// `fit` compares the runs of the layout with the runs of the bytes once each,
/// so it is linear in the two. A `Pointer` it reads from the pieces of an address
/// adds a [`Bound`] and no work. The caller calls it a second time with `long`
/// set when the first answer is [`Valid::Length`], so that case costs two
/// readings.
///
/// # Invariants
///
/// Never writes the context. `levels` only takes the edges that comparing two
/// sorts records. It reads a type that stands under `locals` and the bytes
/// under the same.
///
/// # Called by
///
/// `lus_elab::holes::Decide::valid_body`.
pub fn valid<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: Locals<'_, 'r>,
    held: &[bool],
    ty: &Value<'r>,
    bytes: &Value<'r>,
    long: bool,
) -> Result<Valid<'r>, CoreError> {
    let mut judge = Judge {
        cx,
        levels,
        held,
        walk: Walk::new(locals),
        unread: None,
        bounds: Vec::new(),
        exact: true,
        bounded: true,
        padding: false,
    };
    let layout = judge.walk.layout(judge.cx, *ty, 0)?;
    // A type that is never one of bytes has no value among them, whatever
    // they are. Nor has a type a constructor of which keeps a field that no
    // bytes give: the bytes give all of a value or none (`lang.md` 3.5).
    match &layout {
        Err((true, fails)) => return Ok(Valid::No(fails.clone())),
        Ok(Layout {
            never: Some(fails), ..
        })
        | Ok(Layout {
            partial: Some(fails),
            ..
        }) => return Ok(Valid::No(fails.clone())),
        _ => {}
    }
    // The bytes of a value of the type are that value. Where no bytes make
    // one of its constructors, they are read: the value has to be another.
    let own = match judge.value_bytes(bytes)? {
        Some((of, _)) => judge.same(&of, ty)?,
        None => false,
    };
    let partial = match &layout {
        Ok(layout) => layout.partial.clone(),
        Err(_) => None,
    };
    if own && partial.is_none() {
        return Ok(Valid::Yes);
    }
    let layout = match layout {
        Ok(layout) => layout,
        Err((_, fails)) => return Ok(Valid::Open(fails)),
    };
    let mut given = Vec::new();
    judge.read(*bytes, &mut given, 0)?;
    if let Some(fails) = judge.unread.take() {
        return Ok(match partial {
            Some(partial) if own => Valid::No(partial),
            _ => Valid::Open(fails),
        });
    }
    if !long && let Some(owed) = owed(&layout, &given) {
        return Ok(owed);
    }
    Ok(match judge.fit(&layout, &given)? {
        Valid::Yes if !judge.bounds.is_empty() => Valid::Bounds(judge.bounds),
        read => read,
    })
}

/// Whether an access at `part` to `bytes` may become a cell of the type
/// `ty` (`lang.md` 3.5, `Kept`). The move writes no byte, so the bytes are
/// those of the value they make: `to_bytes(value)` at the type of a filled
/// `value`, or bytes where a byte of an integer is a number, at any part,
/// and below part 1 a byte of padding is `.Uninitialized`. Every other byte is
/// read as `Valid` reads it, and the bound of an address is not asked here:
/// `Valid` asks it. `part` stands under `locals` too, and so does each fact
/// of `known`, which may say that `value` is filled. `held` is as `valid`
/// reads it.
///
/// # Cost
///
/// As [`valid`], one layout of the type and one reading of the bytes, plus,
/// when the bytes are `to_bytes(value)` at `ty`, one [`crate::filled::filled`]
/// of that value, which walks the value and its type, and one conversion of the
/// part with the whole. It does not ask the bound of an address.
///
/// # Invariants
///
/// Never writes the context. `known` is read for facts that say a value is
/// filled, and `held` is read as [`valid`] reads it.
///
/// # Called by
///
/// `lus_elab::holes::Decide::kept_hole`.
pub fn kept<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: Locals<'_, 'r>,
    held: &[bool],
    (ty, bytes, part): (&Value<'r>, &Value<'r>, &Value<'r>),
    long: bool,
    known: &[crate::filled::Known<'r>],
) -> Result<Valid<'r>, CoreError> {
    let whole = crate::check::tokens::whole(cx)?;
    let mut judge = Judge {
        cx,
        levels,
        held,
        walk: Walk::new(locals),
        unread: None,
        bounds: Vec::new(),
        exact: true,
        bounded: false,
        padding: false,
    };
    // A part is below 1 unless it is 1 by conversion.
    judge.padding = !judge.same(part, &whole)?;
    // The bytes of a filled value of the type are the bytes of that value.
    // A value with an empty cell in it may have the bytes of another.
    if let Some((of, value)) = judge.value_bytes(bytes)?
        && judge.same(&of, ty)?
    {
        let filled =
            crate::filled::filled(judge.cx, judge.levels, locals, held, ty, &value, known)?;
        if let crate::filled::Filled::Yes(proof) = filled {
            return Ok(Valid::Filled(proof));
        }
    }
    let layout = match judge.walk.layout(judge.cx, *ty, 0)? {
        Ok(layout) => layout,
        Err((true, fails)) => return Ok(Valid::No(fails)),
        Err((false, fails)) => return Ok(Valid::Open(fails)),
    };
    let mut given = Vec::new();
    judge.read(*bytes, &mut given, 0)?;
    if let Some(fails) = judge.unread.take() {
        return Ok(Valid::Open(fails));
    }
    if !long && let Some(owed) = owed(&layout, &given) {
        return Ok(owed);
    }
    judge.fit(&layout, &given)
}

/// The length that is owed, when a part of the bytes has one that is no
/// number.
fn owed<'r>(layout: &Layout<'r>, given: &[Given<'r>]) -> Option<Valid<'r>> {
    let mut counted = 0u64;
    let mut counts = Vec::new();
    for run in given {
        match (run.count, &run.long) {
            (Some(count), _) => counted = counted.saturating_add(count),
            (None, Some(long)) => counts.push(*long),
            // Nothing says how many these are.
            (None, None) => {
                return Some(Valid::Open(Fails {
                    path: Vec::new(),
                    byte: None,
                    why: Why::NoPlace(run.from),
                }));
            }
        }
    }
    (!counts.is_empty()).then_some(Valid::Length(Length {
        counted,
        counts,
        size: layout.size,
    }))
}

/// What the type asks of a run of its bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Need {
    /// Each is full.
    Full(Leaf),
    /// Each is free: padding.
    Free,
    /// The eight pieces of one address, in order.
    Address,
    /// A type with a tag, whole: the tag, then what the constructor it
    /// names asks. The number is the place of its `Choice` in the walk.
    Tag(usize),
    /// A type of the niche shape: the scalar of its niche says which
    /// constructor it is. The number is the place of its `Choice`.
    Niche(usize),
    /// The bytes of an array in a value that is not written out: nothing
    /// says which of its cells are full. Only a walk that lays the bytes of
    /// a value gives it.
    Open,
}

/// What a type of several constructors asks, by constructor.
#[derive(Clone, Debug)]
struct Choice<'r> {
    /// Which shape the type has, and where its tag is.
    shape: Shape,
    /// The offset where the fields of every constructor start.
    fields_at: u64,
    /// For each constructor, by its number: what it asks of the bytes past
    /// the tag, up to the size of the type, or the field of it that no
    /// bytes make.
    alternatives: Vec<Result<Vec<Asked<'r>>, Fails<'r>>>,
}

/// The shape of a type that needs a tag (`lang.md` section 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    /// The tag shape, with a tag of this many bytes at offset 0.
    Tag(u32),
    /// The niche shape: the constructor held, the offset and the bytes of
    /// the niche, whether it is an address, and the lowest value taken. The
    /// `j`-th other constructor is that value plus `j`.
    Niche {
        held: usize,
        at: u64,
        width: u32,
        address: bool,
        low: u64,
    },
}

impl Shape {
    /// The value the niche takes for the constructor at `number`, or `None`
    /// for the one held and for the tag shape.
    fn taken(&self, number: usize) -> Option<u64> {
        let Shape::Niche {
            held, width, low, ..
        } = *self
        else {
            return None;
        };
        let j = match number.cmp(&held) {
            std::cmp::Ordering::Less => number,
            std::cmp::Ordering::Equal => return None,
            std::cmp::Ordering::Greater => number - 1,
        };
        Some(wrap(low.wrapping_add(j as u64), width))
    }

    /// The constructor a value of the niche names: the one whose value it is,
    /// or the one held.
    fn named(&self, value: u64, count: usize) -> usize {
        let Shape::Niche {
            held, width, low, ..
        } = *self
        else {
            return 0;
        };
        let j = wrap(value.wrapping_sub(low), width);
        match usize::try_from(j) {
            Ok(j) if j < count.saturating_sub(1) => match j < held {
                true => j,
                false => j + 1,
            },
            _ => held,
        }
    }
}

/// `value` below `2^(8 width)`.
fn wrap(value: u64, width: u32) -> u64 {
    match width {
        8.. => value,
        _ => value & ((1u64 << (8 * width)) - 1),
    }
}

/// What a type holds in the program, as far as the one-word shape asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Holds {
    /// No field in the program.
    Nothing,
    /// One leaf, a `Pointer`.
    Address,
    /// Anything else.
    More,
}

/// A run of bytes of a layout that the type asks one thing of.
#[derive(Clone, Debug)]
struct Asked<'r> {
    need: Need,
    count: u64,
    /// The field it is in.
    path: Vec<Name>,
    /// What the address points to, where the run is a `Pointer` or the word of
    /// a type of one word.
    target: Option<Target<'r>>,
}

/// The type a `Pointer` points to, as the bound of 3.5 reads it.
#[derive(Clone, Debug)]
struct Target<'r> {
    ty: Value<'r>,
    /// Its size, where its layout is closed.
    size: Option<u64>,
    /// Whether it stands under the caller's variables alone: under a field
    /// the walk opened it is no type of the caller's scope.
    outer: bool,
}

/// The layout of a type: its size, its alignment, and what it asks of each
/// byte, in order. The counts of the runs add up to the size.
#[derive(Clone, Debug)]
struct Layout<'r> {
    size: u64,
    align: u64,
    runs: Vec<Asked<'r>>,
    /// A field of it that is erased or tracked: no bytes are a value of
    /// the type. The field is laid out as nothing.
    never: Option<Fails<'r>>,
    /// Such a field in a constructor of a type with a tag in it: no bytes
    /// are a value of that constructor.
    partial: Option<Fails<'r>>,
    holds: Holds,
    /// What the one `Pointer` it holds points to, where `holds` is `Address`.
    target: Option<Target<'r>>,
}

/// What is known of a byte.
#[derive(Clone, Debug)]
enum Kind<'r> {
    /// `.Uninitialized`.
    Uninit,
    /// A number, and which where it is closed.
    Number(Option<u8>),
    /// This piece of this address, and the type the address points to.
    Piece(Value<'r>, Value<'r>, u64),
    /// This piece of the address that this value holds in the field at
    /// this offset, and what that address points to.
    Held(Value<'r>, u64, u64, Target<'r>),
    /// Full, and no more is known.
    Full,
    /// Nothing is known.
    Unknown,
}

/// A run of bytes that are all of one kind. A count that is no number is
/// `None`.
#[derive(Clone, Debug)]
struct Given<'r> {
    kind: Kind<'r>,
    count: Option<u64>,
    /// The count where it is no number: a `Natural`.
    long: Option<Value<'r>>,
    /// The part of the list it was read from.
    from: Value<'r>,
}

/// A layout, or why there is none: `true` when no bytes are a value of the
/// type, and `false` when it is not decided.
type Laid<'r> = Result<Layout<'r>, (bool, Fails<'r>)>;

/// One reading of bytes at a type: the walk over the type, and what the
/// bytes are compared with.
struct Judge<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    /// Which variables are held in the program, by level.
    held: &'a [bool],
    walk: Walk<'a, 'r>,
    /// The first part of the bytes that no rule reads.
    unread: Option<Fails<'r>>,
    /// The bound each `Pointer` read so far owes.
    bounds: Vec<Bound<'r>>,
    /// Whether a byte of an integer is a number: the integer it makes has
    /// no other bytes (`lang.md` 3.5). `Valid` and `Kept` both ask it.
    exact: bool,
    /// Whether `Valid` is read and not `Kept`: an address owes its bound.
    bounded: bool,
    /// Whether `Kept` is read below part 1: a byte of padding is `.Uninitialized`
    /// too, since another holder keeps the bytes.
    padding: bool,
}

/// One walk over a type, which gives what 3.5 asks of each of its bytes.
/// It holds what a [`crate::layout::Laid`] does not: the name of each
/// field, the type behind each `Pointer`, whether a field no bytes make is
/// erased or tracked, and which part of the type has no known layout. It
/// stops at the first field that no bytes make or whose layout is not
/// known, so it places the fields of a record itself, by the rule of
/// section 5. A function type and a `Thread` are read as 3.5 reads them:
/// no bytes are a function, and a handle is not decided. Where a type has
/// several constructors, its shape and its numbers are those of
/// [`crate::layout::laid`]. The variables below `outer.depth()` are the
/// caller's; the ones above are the fields the walk opened.
struct Walk<'a, 'r> {
    outer: Locals<'a, 'r>,
    /// The type of each field the walk opened.
    inner: Vec<Option<Value<'r>>>,
    /// Their names.
    names: Vec<Name>,
    /// The fields the walk is inside of.
    path: Vec<Name>,
    /// The formers whose fields the walk is reading: one that holds itself
    /// has no layout.
    formers: Vec<TypeConId>,
    /// What each type of several constructors met asks.
    choices: Vec<Choice<'r>>,
    /// Whether the bytes of a value are laid: an array in it is a list of
    /// contents (`lang.md` 2.10), so its bytes are one run nothing is known
    /// of.
    values: bool,
}

impl<'a, 'r> Walk<'a, 'r> {
    fn new(outer: Locals<'a, 'r>) -> Walk<'a, 'r> {
        Walk {
            outer,
            inner: Vec::new(),
            names: Vec::new(),
            path: Vec::new(),
            formers: Vec::new(),
            choices: Vec::new(),
            values: false,
        }
    }
}

/// The next offset that `align` divides, at or past `offset`.
fn round_up(offset: u64, align: u64) -> Option<u64> {
    let rest = offset.checked_rem(align)?;
    if rest == 0 {
        return Some(offset);
    }
    offset.checked_add(align.checked_sub(rest)?)
}

impl<'r> Walk<'_, 'r> {
    fn level(&self) -> Lvl {
        let opened = count(self.inner.len());
        Lvl(self.outer.depth().saturating_add(opened))
    }

    fn type_of(&self, level: Lvl) -> Option<Value<'r>> {
        match level.0.checked_sub(self.outer.depth()) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).cloned().flatten(),
        }
    }

    /// The class of a type under the fields the walk opened.
    fn class(&self, cx: &Cx<'r>, ty: &Value<'r>) -> Result<Class4, CoreError> {
        let lookup = |level: Lvl| self.type_of(level);
        let seen = Locals::Lookup(self.level(), &lookup);
        class_of(cx, seen, ty)
    }

    fn fails(&self, why: Why<'r>) -> Fails<'r> {
        Fails {
            path: self.path.clone(),
            byte: None,
            why,
        }
    }

    fn no(&self, why: Why<'r>) -> Result<Laid<'r>, CoreError> {
        Ok(Err((true, self.fails(why))))
    }

    /// A part whose layout is not known.
    fn open(&self, ty: Value<'r>) -> Result<Laid<'r>, CoreError> {
        let why = Why::Layout(ty, self.names.clone());
        Ok(Err((false, self.fails(why))))
    }

    fn one(&self, need: Need, count: u64, align: u64) -> Result<Laid<'r>, CoreError> {
        self.leaf(need, count, align, None)
    }

    fn leaf(
        &self,
        need: Need,
        count: u64,
        align: u64,
        target: Option<Target<'r>>,
    ) -> Result<Laid<'r>, CoreError> {
        Ok(Ok(Layout {
            size: count,
            align,
            runs: vec![Asked {
                need,
                count,
                path: self.path.clone(),
                target: target.clone(),
            }],
            never: None,
            partial: None,
            holds: match need {
                Need::Address => Holds::Address,
                _ => Holds::More,
            },
            target,
        }))
    }

    /// What a `Pointer` points to: the type, and its size where its layout is
    /// known.
    fn target(&self, cx: &Cx<'r>, ty: &Value<'r>) -> Result<Option<Target<'r>>, CoreError> {
        let lookup = |level: Lvl| self.type_of(level);
        let seen = Locals::Lookup(self.level(), &lookup);
        let size = crate::layout::size_align(cx, seen, ty)?
            .and_then(|(size, _)| u64::try_from(&size).ok());
        Ok(Some(Target {
            ty: *ty,
            size,
            outer: self.inner.is_empty(),
        }))
    }

    /// The layout of a type (`lang.md` section 5).
    fn layout(&mut self, cx: &Cx<'r>, ty: Value<'r>, rec: u32) -> Result<Laid<'r>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let forced = force_at(cx, ty, rec)?;
        match integer_at(cx, &forced, rec)? {
            Integer::Closed(integer) => {
                let bytes = u64::from(integer.width.bytes());
                return self.one(Need::Full(Leaf::Integer), bytes, bytes);
            }
            Integer::Open => return self.open(forced),
            Integer::Other => {}
        }
        let builtins = *cx.signature().builtins();
        if let Value::Pi(..) = &forced {
            return self.no(Why::Function);
        }
        // A type of class `ghost` or `tracked` that is no array, no `Unaligned`
        // and no declared scalar is laid out with a part no byte holds,
        // wherever it stands (`lang.md` 3.5, section 5).
        let laid_by_class = !matches!(&forced, Value::Array(..))
            && !matches!(&forced, Value::Rigid(Head::Global(id, ..), _)
                if crate::layout::declared(cx, *id).is_some());
        if laid_by_class {
            match self.class(cx, &forced)? {
                Class4::Zero => return self.no(Why::Erased),
                Class4::Tracked => return self.no(Why::Tracked),
                Class4::One | Class4::Many | Class4::Unknown => {}
            }
        }
        match &forced {
            Value::TupleTy(closure, _) => {
                let binders = cx.store().telescope(closure.telescope);
                let binders = binders.ok_or(CoreError::BadId)?.to_vec();
                self.fields(cx, &binders, closure.env, next)
            }
            Value::TypeCon(id, args, ..) => self.former(cx, *id, args, forced, next),
            Value::Array(parts) => self.array(cx, parts.0, &parts.1, forced, next),
            Value::Rigid(Head::Global(id, ..), spine) => {
                let args: &[Value] = match spine.as_slice() {
                    [] => &[],
                    [Elim::App(args)] => args,
                    _ => return self.open(forced),
                };
                match args {
                    [] if builtins.global(Known::PreludeByte) == Some(*id) => {
                        self.one(Need::Full(Leaf::Byte), 1, 1)
                    }
                    [to] if builtins.global(Known::MemoryPointer) == Some(*id) => {
                        let target = self.target(cx, to)?;
                        self.leaf(Need::Address, 8, 8, target)
                    }
                    [of] if builtins.global(Known::BytesUnaligned) == Some(*id) => {
                        Ok(self.layout(cx, *of, next)?.map(|laid| Layout {
                            align: 1,
                            holds: Holds::More,
                            ..laid
                        }))
                    }
                    [elem, length] if builtins.global(Known::PreludeArray) == Some(*id) => {
                        self.array(cx, *elem, length, forced, next)
                    }
                    _ => self.open(forced),
                }
            }
            _ => self.open(forced),
        }
    }

    /// `Array(T, n)`: `n` times the layout of `T`, at its alignment.
    fn array(
        &mut self,
        cx: &Cx<'r>,
        elem: Value<'r>,
        length: &Value<'r>,
        whole: Value<'r>,
        rec: u32,
    ) -> Result<Laid<'r>, CoreError> {
        let length = match force_at(cx, *length, rec)? {
            Value::Nat(number) => u64::try_from(&*number).ok(),
            Value::Ctor(id, args, ..)
                if cx.signature().builtins().ctor(Known::PreludeNaturalZero) == Some(id)
                    && args.is_empty() =>
            {
                Some(0)
            }
            _ => None,
        };
        // Cells of no size, an erased cell among them, make an array no
        // bytes give the cells of, unless it has none (`lang.md` 3.5).
        let of_one = match (self.layout(cx, elem, rec)?, length) {
            (Ok(of_one), Some(count)) if of_one.size == 0 && count > 0 => {
                return self.no(Why::NoSizeCells(count));
            }
            (Err((true, fails)), Some(count))
                if count > 0 && matches!(fails.why, Why::Erased | Why::Tracked) =>
            {
                return self.no(Why::NoSizeCells(count));
            }
            (Ok(of_one), _) => of_one,
            (Err(fails), _) => return Ok(Err(fails)),
        };
        let Some(length) = length else {
            return self.open(whole);
        };
        let Some(size) = of_one.size.checked_mul(length) else {
            return self.open(whole);
        };
        let runs = match of_one.runs.as_slice() {
            _ if size == 0 => Vec::new(),
            _ if self.values => vec![Asked {
                need: Need::Open,
                count: size,
                path: self.path.clone(),
                target: None,
            }],
            // One run of each element is one run of the array.
            [only] if matches!(only.need, Need::Full(_) | Need::Free) => vec![Asked {
                need: only.need,
                count: size,
                path: only.path.clone(),
                target: None,
            }],
            runs => {
                let fits = usize::try_from(length)
                    .ok()
                    .and_then(|length| length.checked_mul(runs.len()))
                    .filter(|total| *total <= MAX_RUNS);
                let Some(total) = fits else {
                    return self.open(whole);
                };
                let mut all = Vec::with_capacity(total);
                for _ in 0..length {
                    all.extend(runs.iter().cloned());
                }
                all
            }
        };
        Ok(Ok(Layout {
            size,
            align: of_one.align,
            runs,
            never: of_one.never,
            partial: of_one.partial,
            holds: Holds::More,
            target: None,
        }))
    }

    /// A `type` at its arguments. With one constructor it is its fields;
    /// with several it has a tag or is one word, and with none it has no
    /// value.
    fn former(
        &mut self,
        cx: &Cx<'r>,
        id: TypeConId,
        args: &[Value<'r>],
        whole: Value<'r>,
        rec: u32,
    ) -> Result<Laid<'r>, CoreError> {
        // A record holds the address of its own type and never the type, so
        // a former met again inside itself is another instance, as the inner
        // `Option` of `Option(Option(u8))`, where that instance has a layout.
        // Where it has none it holds itself, and the walk would not end.
        if self.formers.contains(&id) {
            let lookup = |level: Lvl| self.type_of(level);
            let seen = Locals::Lookup(self.level(), &lookup);
            if crate::layout::laid(cx, seen, &whole)?.is_none() {
                return self.open(whole);
            }
        }
        let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let params = cx.store().telescope_len(decl.own_params) as usize;
        let ctors = decl.ctors.clone();
        let Some(given) = args.get(..params) else {
            return self.open(whole);
        };
        if ctors.is_empty() {
            return self.open(whole);
        }
        // The fields at the levels of the mention (`lang.md` 1.4).
        let levels = match whole {
            Value::TypeCon(_, _, levels) => levels,
            _ => crate::value::Levels::empty(),
        };
        let env =
            crate::eval::former_env(cx, id, levels).extend(cx.region(), given.iter().cloned());
        self.formers.push(id);
        let mut records = Vec::with_capacity(ctors.len());
        for ctor in &ctors {
            let fields = crate::layout::ctor_fields(cx, *ctor)?;
            match self.fields(cx, &fields, env, rec)? {
                Ok(laid) => records.push(laid),
                Err(fails) => {
                    self.formers.pop();
                    return Ok(Err(fails));
                }
            }
        }
        self.formers.pop();
        if records.len() == 1 {
            return Ok(Ok(records.pop().ok_or(CoreError::Malformed)?));
        }
        // Whether the type has a tag, is one word, or has no tag, and where
        // its fields start, is what its layout says.
        let lookup = |level: Lvl| self.type_of(level);
        let seen = Locals::Lookup(self.level(), &lookup);
        let laid = crate::layout::laid(cx, seen, &whole)?;
        let (shape, start) = match &laid {
            Some(crate::layout::Laid::Niche(_, held, free, _, _)) => {
                let (Ok(at), Ok(low)) = (u64::try_from(&free.at), u64::try_from(&free.lo)) else {
                    return self.open(whole);
                };
                let shape = Shape::Niche {
                    held: *held,
                    at,
                    width: free.width,
                    address: free.address,
                    low,
                };
                (shape, BigUint::ZERO)
            }
            Some(crate::layout::Laid::Tagged(_, tag, start, _, _)) => {
                (Shape::Tag(*tag), start.clone())
            }
            // Bytes with no tag tell no constructor (`lang.md` 3.5).
            Some(crate::layout::Laid::Untagged(..)) => return self.no(Why::NoTag),
            _ => return self.open(whole),
        };
        let number = |of: &BigUint| u64::try_from(of).ok();
        let numbers =
            laid.map(|laid| (number(&start), number(&laid.size()), number(&laid.align())));
        let Some((Some(fields_at), Some(size), Some(align))) = numbers else {
            return self.open(whole);
        };
        Ok(Ok(self.several(records, shape, fields_at, size, align)))
    }

    /// A type of several constructors, whose fields are laid out as
    /// `records`, one struct each (`lang.md` section 5): of the tag shape,
    /// a tag then the fields of each constructor at `fields_at`; of the
    /// niche shape, the record of the one held, or the niche alone.
    fn several(
        &mut self,
        records: Vec<Layout<'r>>,
        shape: Shape,
        fields_at: u64,
        size: u64,
        align: u64,
    ) -> Layout<'r> {
        let partial = records
            .iter()
            .find_map(|laid| laid.never.clone().or_else(|| laid.partial.clone()));
        let free = |count: u64, path: &[Name]| Asked {
            need: Need::Free,
            count,
            path: path.to_vec(),
            target: None,
        };
        let mut alternatives = Vec::with_capacity(records.len());
        for (number, laid) in records.into_iter().enumerate() {
            if let Some(fails) = laid.never {
                alternatives.push(Err(fails));
                continue;
            }
            let mut runs = Vec::with_capacity(laid.runs.len().saturating_add(2));
            // The bytes past the tag up to the fields, and past the fields
            // to the size, are free. A constructor of a niche taken has no
            // byte: its value is read where the choice is.
            let (from, at_end) = match shape {
                Shape::Tag(tag) => (u64::from(tag), fields_at.saturating_add(laid.size)),
                Shape::Niche { held, .. } if held == number => (0, laid.size),
                Shape::Niche { .. } => (0, 0),
            };
            if fields_at > from {
                runs.push(free(fields_at.saturating_sub(from), &self.path));
            }
            runs.extend(laid.runs);
            if size > at_end {
                runs.push(free(size.saturating_sub(at_end), &self.path));
            }
            alternatives.push(Ok(runs));
        }
        let choice = self.choices.len();
        self.choices.push(Choice {
            shape,
            fields_at,
            alternatives,
        });
        Layout {
            size,
            align,
            runs: vec![Asked {
                need: match shape {
                    Shape::Niche { .. } => Need::Niche(choice),
                    Shape::Tag(_) => Need::Tag(choice),
                },
                count: size,
                path: self.path.clone(),
                target: None,
            }],
            never: None,
            partial,
            holds: Holds::More,
            target: None,
        }
    }

    /// A run of fields, laid out as a C struct: each at the next offset its
    /// alignment divides, and the size rounded up to the largest alignment.
    /// A field that is erased or tracked has no representation, and is kept
    /// as what no bytes make: a proof or a token is not made from them.
    fn fields(
        &mut self,
        cx: &Cx<'r>,
        binders: &[Binder],
        env: Env<'r>,
        rec: u32,
    ) -> Result<Laid<'r>, CoreError> {
        let before = self.inner.len();
        let laid = self.fields_in(cx, binders, env, rec);
        self.inner.truncate(before);
        self.names.truncate(before);
        laid
    }

    fn fields_in(
        &mut self,
        cx: &Cx<'r>,
        binders: &[Binder],
        mut env: Env<'r>,
        rec: u32,
    ) -> Result<Laid<'r>, CoreError> {
        let here = self.path.clone();
        let mut made = Layout {
            size: 0,
            align: 1,
            runs: Vec::new(),
            never: None,
            partial: None,
            holds: Holds::Nothing,
            target: None,
        };
        let pad = |made: &mut Layout, to: u64| {
            if to > made.size {
                made.runs.push(Asked {
                    need: Need::Free,
                    count: to.saturating_sub(made.size),
                    path: here.clone(),
                    target: None,
                });
                made.size = to;
            }
        };
        for binder in binders {
            let ty = eval_at(cx, &env, binder.ty, rec)?;
            self.path.push(binder.name);
            let class = match binder.written {
                Written::Ghost => Class4::Zero,
                Written::Tracked => Class4::Tracked,
                Written::Once | Written::None => self.class(cx, &ty)?,
            };
            let laid = match class {
                Class4::Zero | Class4::Tracked => {
                    let why = match class {
                        Class4::Zero => Why::Erased,
                        _ => Why::Tracked,
                    };
                    let fails = self.fails(why);
                    made.never.get_or_insert(fails);
                    None
                }
                Class4::One | Class4::Many | Class4::Unknown => Some(self.layout(cx, ty, rec)?),
            };
            self.path.pop();
            let field = match laid {
                Some(Ok(field)) => field,
                Some(Err(fails)) => return Ok(Err(fails)),
                None => {
                    env = env.push(cx.region(), Value::var(self.level()));
                    self.inner.push(Some(ty));
                    self.names.push(binder.name);
                    continue;
                }
            };
            if made.never.is_none() {
                made.never = field.never;
            }
            if made.partial.is_none() {
                made.partial = field.partial;
            }
            made.holds = match (made.holds, field.holds) {
                (held, Holds::Nothing) => held,
                (Holds::Nothing, held) => {
                    made.target = field.target.clone();
                    held
                }
                _ => Holds::More,
            };
            let end = round_up(made.size, field.align)
                .and_then(|start| Some((start, start.checked_add(field.size)?)));
            let Some((start, end)) = end else {
                return self.open(ty);
            };
            pad(&mut made, start);
            made.runs.extend(field.runs);
            made.size = end;
            made.align = made.align.max(field.align);
            if made.runs.len() > MAX_RUNS {
                return self.open(ty);
            }
            env = env.push(cx.region(), Value::var(self.level()));
            self.inner.push(Some(ty));
            self.names.push(binder.name);
        }
        if let Some(end) = round_up(made.size, made.align) {
            pad(&mut made, end);
        }
        Ok(Ok(made))
    }
}

impl<'r> Judge<'_, 'r> {
    /// Whether the niche of the choice at `choice` is an address that is
    /// the whole of a type of `count` bytes: its bytes are then full
    /// whichever constructor it is, the pieces of the address or zeros.
    fn word_alone(&self, choice: usize, count: u64) -> bool {
        self.walk.choices.get(choice).is_some_and(|choice| {
            matches!(choice.shape, Shape::Niche { address: true, at: 0, width, .. } if u64::from(width) == count)
        })
    }

    /// Whether two values under the caller's variables convert.
    fn same(&mut self, one: &Value<'r>, other: &Value<'r>) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth: Lvl(self.walk.outer.depth()),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let same = convert_at(self.cx, self.levels, at, one, other, &mut NoSolving, 0)?;
        Ok(same.is_equal())
    }

    /// The type and the value of bytes that are `to_bytes(value)`.
    fn value_bytes(
        &mut self,
        bytes: &Value<'r>,
    ) -> Result<Option<(Value<'r>, Value<'r>)>, CoreError> {
        let Some(to_bytes) = self.cx.signature().builtins().global(Known::BytesToBytes) else {
            return Ok(None);
        };
        // Forcing stops at a call of `to_bytes`: it is read as it is written.
        let forced = force_at(self.cx, *bytes, 0)?;
        Ok(match forced.call() {
            Some((id, [of, value])) if id == to_bytes => Some((*of, *value)),
            _ => None,
        })
    }

    /// Reads a list of contents of `Byte` as runs.
    fn read(
        &mut self,
        bytes: Value<'r>,
        into: &mut Vec<Given<'r>>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let builtins = *self.cx.signature().builtins();
        // The type of each entry: `Content(Byte)`.
        let entry = match (
            builtins.type_con(Known::PreludeContent),
            builtins.global(Known::PreludeByte),
        ) {
            (Some(content), Some(byte)) => {
                let byte = Value::Rigid(
                    Head::Global(
                        byte,
                        crate::make::levels(self.cx, crate::make::Owner::Global(byte)),
                    ),
                    Spine::new(),
                );
                Some(crate::make::type_con_value(
                    self.cx,
                    content,
                    self.cx.region().run(vec![byte]),
                ))
            }
            _ => None,
        };
        self.list(bytes, entry, true, into, rec)
    }

    /// The `n` of a list that is a variable of type `Array(T, n)`: the
    /// content of an array, which has `n` cells.
    fn cells_of(&mut self, list: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
        let Value::Rigid(Head::Var(level), spine) = list else {
            return Ok(None);
        };
        if !spine.is_empty() {
            return Ok(None);
        }
        let Some(ty) = self.walk.outer.type_of(*level) else {
            return Ok(None);
        };
        let array = self.cx.signature().builtins().global(Known::PreludeArray);
        let length = match force_at(self.cx, ty, 0)? {
            Value::Array(parts) => parts.1,
            Value::Rigid(Head::Global(id, ..), spine) if array == Some(id) => {
                match spine.as_slice() {
                    [Elim::App(args)] => match &args[..] {
                        [_, length] => *length,
                        _ => return Ok(None),
                    },
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(force_at(self.cx, length, 0)?))
    }

    /// `length(list)` of a list of entries of type `entry`.
    fn length_of(
        &mut self,
        entry: Option<&Value<'r>>,
        list: &Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let (Some(length), Some(entry)) = (
            self.cx.signature().builtins().global(Known::PreludeLength),
            entry,
        ) else {
            return Ok(None);
        };
        let length = crate::make::add_global(self.cx, length, Origin::CHECKER);
        let length = eval_at(self.cx, &Env::empty(), length, 0)?;
        let args = vec![*entry, *list];
        Ok(Some(apply(self.cx, length, self.cx.region().run(args))?))
    }

    /// Reads a list as runs: of contents of `Byte`, or of `Byte` where it
    /// stands under `contents`, and every entry is then full. `entry` is the
    /// type of its entries.
    fn list(
        &mut self,
        list: Value<'r>,
        entry: Option<Value<'r>>,
        contents: bool,
        into: &mut Vec<Given<'r>>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let builtins = *self.cx.signature().builtins();
        let mut list = list;
        let mut steps = rec;
        // The list as it was written, where what is read is what a
        // definition unfolds to.
        let mut written: Option<Value> = None;
        // Whether the list is `numbers` of a list, which unfolds to the
        // bytes it reads.
        let mut numbers = false;
        loop {
            if steps >= MAX_DEPTH || into.len() > MAX_RUNS {
                into.push(Given {
                    kind: Kind::Unknown,
                    count: None,
                    long: None,
                    from: list,
                });
                return Ok(());
            }
            steps = steps.saturating_add(1);
            // A function of the prelude over a list is read as it is
            // written: unfolded, it is a `match` on what it was given.
            let folded = force_at_with(self.cx, list, 0, Unfolding::No)?;
            if let Some((id, args)) = folded.call() {
                match args {
                    [of, values]
                        if contents && builtins.global(Known::PreludeContents) == Some(id) =>
                    {
                        let of = Some(*of);
                        return self.list(*values, of, false, into, steps);
                    }
                    [_, left, right] if builtins.global(Known::PreludeAppend) == Some(id) => {
                        self.list(*left, entry, contents, into, steps)?;
                        list = *right;
                        written = None;
                        continue;
                    }
                    [_, times, item] if builtins.global(Known::PreludeReplicate) == Some(id) => {
                        let count = match force_at(self.cx, *times, 0)? {
                            Value::Nat(number) => u64::try_from(&*number).ok(),
                            _ => None,
                        };
                        let kind = self.entry(item, contents)?;
                        into.push(Given {
                            kind,
                            long: count.is_none().then_some(*times),
                            count,
                            from: folded,
                        });
                        return Ok(());
                    }
                    [of, value] if contents && builtins.global(Known::BytesToBytes) == Some(id) => {
                        let (of, value) = (*of, *value);
                        return self.bytes_of_value(of, value, folded, into, steps);
                    }
                    // Each byte of `numbers(values)` is a number.
                    [_] if !contents
                        && self.exact
                        && builtins.global(Known::BytesNumbers) == Some(id) =>
                    {
                        numbers = true;
                    }
                    _ => {}
                }
            }
            if let Value::Unfold(_, _, work) = &folded {
                list = work.get(self.cx, 0)?;
                written.get_or_insert(folded);
                continue;
            }
            match force_at(self.cx, folded, 0)? {
                Value::Ctor(id, args, ..)
                    if builtins.ctor(Known::PreludeListNil) == Some(id) && args.len() <= 1 =>
                {
                    return Ok(());
                }
                Value::Ctor(id, args, ..)
                    if builtins.ctor(Known::PreludeListPrepend) == Some(id) =>
                {
                    let [_, head, tail] = args.as_ref() else {
                        return Err(CoreError::Malformed);
                    };
                    let kind = self.entry(head, contents)?;
                    into.push(Given {
                        kind,
                        count: Some(1),
                        long: None,
                        from: *head,
                    });
                    list = *tail;
                    written = None;
                }
                _ => {
                    // A list of bytes that is not written out: each is a
                    // `Byte`, so each is full.
                    let kind = match (contents, numbers) {
                        (true, _) => Kind::Unknown,
                        (false, true) => Kind::Number(None),
                        (false, false) => Kind::Full,
                    };
                    let from = written.unwrap_or(folded);
                    // The content of an array is as many cells as the array
                    // has (`lang.md` 2.10, "The length of a content").
                    let cells = match contents {
                        true => self.cells_of(&from)?,
                        false => None,
                    };
                    let count = match &cells {
                        Some(Value::Nat(number)) => u64::try_from(&**number).ok(),
                        _ => None,
                    };
                    let long = match (count, cells) {
                        (Some(_), _) => None,
                        (None, Some(cells)) => Some(cells),
                        (None, None) => self.length_of(entry.as_ref(), &from)?,
                    };
                    into.push(Given {
                        kind,
                        count,
                        long,
                        from,
                    });
                    return Ok(());
                }
            }
        }
    }

    /// What one entry of a list is: a content of `Byte`, or a `Byte`.
    fn entry(&mut self, entry: &Value<'r>, content: bool) -> Result<Kind<'r>, CoreError> {
        if !content {
            return self.byte(entry);
        }
        let builtins = *self.cx.signature().builtins();
        match force_at(self.cx, *entry, 0)? {
            Value::Ctor(id, _, ..)
                if builtins.ctor(Known::PreludeContentUninitialized) == Some(id) =>
            {
                Ok(Kind::Uninit)
            }
            Value::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeContentInitialized) == Some(id) =>
            {
                match args.last() {
                    Some(byte) => self.byte(byte),
                    None => Ok(Kind::Unknown),
                }
            }
            _ => Ok(Kind::Unknown),
        }
    }

    /// What a `Byte` is: a number, a piece of an address, or one of the two
    /// that is not told apart.
    fn byte(&mut self, byte: &Value<'r>) -> Result<Kind<'r>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let forced = force_at(self.cx, *byte, 0)?;
        Ok(match forced.call() {
            Some((id, [number])) if builtins.global(Known::BytesNumber) == Some(id) => {
                Kind::Number(
                    force_at(self.cx, *number, 0)?
                        .as_integer()
                        .and_then(|(_, bits)| u8::try_from(bits).ok()),
                )
            }
            Some((id, [points, of, piece])) if builtins.global(Known::BytesPiece) == Some(id) => {
                let piece = match force_at(self.cx, *piece, 0)? {
                    Value::Nat(number) => u64::try_from(&*number).ok(),
                    Value::Ctor(id, args, ..)
                        if builtins.ctor(Known::PreludeNaturalZero) == Some(id)
                            && args.is_empty() =>
                    {
                        Some(0)
                    }
                    _ => None,
                };
                match piece {
                    Some(piece) => Kind::Piece(*of, *points, piece),
                    None => Kind::Full,
                }
            }
            _ => Kind::Full,
        })
    }

    /// The bytes of a value, by the layout of its type: a byte of padding
    /// is `.Uninitialized`, the bytes of an address are its eight pieces, and any
    /// other is full (`lang.md` 3.5). Where the value computes to a
    /// constructor of a type with a tag, the tag is the bytes of its
    /// number, its fields are read by the layout of that constructor, and
    /// every other byte is `.Uninitialized`.
    fn bytes_of_value(
        &mut self,
        of: Value<'r>,
        value: Value<'r>,
        from: Value<'r>,
        into: &mut Vec<Given<'r>>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let kept = (
            std::mem::take(&mut self.walk.inner),
            std::mem::take(&mut self.walk.names),
            std::mem::take(&mut self.walk.path),
            std::mem::take(&mut self.walk.formers),
        );
        let laying = std::mem::replace(&mut self.walk.values, true);
        let read = self.value_runs(&of, &value, &from, into, rec);
        self.walk.values = laying;
        (
            self.walk.inner,
            self.walk.names,
            self.walk.path,
            self.walk.formers,
        ) = kept;
        if !read? {
            into.push(Given {
                kind: Kind::Unknown,
                count: None,
                long: None,
                from,
            });
        }
        Ok(())
    }

    /// The bytes of `value: of` as runs. False when a part of them is read
    /// by no rule.
    fn value_runs(
        &mut self,
        of: &Value<'r>,
        value: &Value<'r>,
        from: &Value<'r>,
        into: &mut Vec<Given<'r>>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        // A value in hand holds no empty cell: an array in it is laid as the
        // values it is, and not as a list of contents nothing is known of.
        let held = self.held;
        let in_hand = crate::filled::in_hand_typed(
            self.cx,
            self.walk.outer,
            &|level: Lvl| held.get(level.0 as usize) == Some(&true),
            value,
            of,
            rec,
        )?;
        let laying = self.walk.values;
        self.walk.values = laying && !in_hand;
        let read = self.value_runs_laid(of, value, in_hand, from, into, rec);
        self.walk.values = laying;
        read
    }

    fn value_runs_laid(
        &mut self,
        of: &Value<'r>,
        value: &Value<'r>,
        in_hand: bool,
        from: &Value<'r>,
        into: &mut Vec<Given<'r>>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let next = rec.saturating_add(1);
        let Ok(laid) = self.walk.layout(self.cx, *of, rec)? else {
            return Ok(false);
        };
        let run = |kind: Kind<'r>, count: u64| Given {
            kind,
            count: Some(count),
            long: None,
            from: *from,
        };
        let forced = force_at(self.cx, *of, rec)?;
        let made = force_at(self.cx, *value, rec)?;
        // An array is the list of the contents of its cells.
        let array = self.cx.signature().builtins().global(Known::PreludeArray);
        let cells = match &forced {
            Value::Array(parts) => Some((parts.0, parts.1)),
            Value::Rigid(Head::Global(id, ..), spine) if array == Some(*id) => {
                match spine.as_slice() {
                    [Elim::App(args)] => match &args[..] {
                        [elem, length] => Some((*elem, *length)),
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some((elem, _)) = cells
            && !in_hand
        {
            let Ok(each) = self.walk.layout(self.cx, elem, rec)? else {
                return Ok(false);
            };
            let mut left = match each.size {
                0 => 0,
                size => laid.size.checked_div(size).unwrap_or(0),
            };
            let cell = (&elem, &each);
            return self.cells_runs(cell, *value, (&mut left, true), from, into, next);
        }
        match (&forced, &made) {
            // A value that is written out is read field by field.
            (Value::TupleTy(closure, _), Value::Tuple(_, values)) => {
                let binders = self.cx.store().telescope(closure.telescope);
                let binders = binders.ok_or(CoreError::BadId)?.to_vec();
                if binders.len() == values.len() {
                    let env = closure.env;
                    return self.field_runs(&binders, env, values, laid.size, from, into, next);
                }
            }
            (Value::TypeCon(id, args, levels), Value::Ctor(ctor, values, ..)) => {
                let decl = self.cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
                let params = self.cx.store().telescope_len(decl.own_params) as usize;
                let ctors = decl.ctors.clone();
                let number = ctors.iter().position(|known| known == ctor);
                let fields = crate::layout::ctor_fields(self.cx, *ctor)?;
                if let Some(number) = number
                    && let Some(given) = args.get(..params)
                    && let Some(values) = values.get(params..)
                    && values.len() == fields.len()
                {
                    let env = crate::eval::former_env(self.cx, *id, *levels)
                        .extend(self.cx.region(), given.iter().cloned());
                    let choice = match laid.runs.as_slice() {
                        [only] => match only.need {
                            Need::Tag(choice) | Need::Niche(choice) => {
                                self.walk.choices.get(choice)
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    let choice = choice.map(|choice| (choice.shape, choice.fields_at));
                    match choice {
                        Some((Shape::Tag(width), fields_at)) if ctors.len() > 1 => {
                            let tag = u64::try_from(number).map_err(|_| CoreError::Malformed)?;
                            let width = u64::from(width);
                            for byte in tag.to_le_bytes().into_iter().take(width as usize) {
                                into.push(run(Kind::Number(Some(byte)), 1));
                            }
                            if fields_at > width {
                                into.push(run(Kind::Uninit, fields_at.saturating_sub(width)));
                            }
                            let left = laid.size.saturating_sub(fields_at);
                            return self.field_runs(&fields, env, values, left, from, into, next);
                        }
                        // A constructor of a niche taken is its value in the
                        // scalar of the niche, and no other byte.
                        Some((shape @ Shape::Niche { at, width, .. }, _)) if ctors.len() > 1 => {
                            let Some(value) = shape.taken(number) else {
                                return self
                                    .field_runs(&fields, env, values, laid.size, from, into, next);
                            };
                            if at > 0 {
                                into.push(run(Kind::Uninit, at));
                            }
                            for byte in value.to_le_bytes().into_iter().take(width as usize) {
                                into.push(run(Kind::Number(Some(byte)), 1));
                            }
                            let end = at.saturating_add(u64::from(width));
                            if laid.size > end {
                                into.push(run(Kind::Uninit, laid.size.saturating_sub(end)));
                            }
                            return Ok(true);
                        }
                        None if ctors.len() == 1 => {
                            return self
                                .field_runs(&fields, env, values, laid.size, from, into, next);
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        // A value that is not written out is read as its type is laid: a
        // field that is erased or tracked has no bytes.
        // The pieces are those of the value where the value is the address,
        // and those of the address it holds where one stands in a field.
        // An `Unaligned` of an address is no `Pointer`: no term of it is one.
        let is_ref = matches!(
            &forced,
            Value::Rigid(Head::Global(id, ..), _)
                if self.cx.signature().builtins().global(Known::MemoryPointer) == Some(*id)
        );
        let whole = is_ref && matches!(laid.runs.as_slice(), [only] if only.need == Need::Address);
        let mut offset = 0u64;
        for asked in &laid.runs {
            match asked.need {
                Need::Address => {
                    let Some(target) = &asked.target else {
                        return Err(CoreError::Malformed);
                    };
                    for piece in 0..asked.count {
                        let kind = match whole {
                            true => Kind::Piece(*value, target.ty, piece),
                            false => Kind::Held(*value, offset, piece, target.clone()),
                        };
                        into.push(run(kind, 1));
                    }
                }
                // The bytes of an integer are numbers. `Valid` does not
                // tell them apart from a full byte.
                Need::Full(Leaf::Integer) if self.exact => {
                    into.push(run(Kind::Number(None), asked.count));
                }
                // The word of a niche that fills its type is an address or
                // zero.
                Need::Niche(choice) if self.word_alone(choice, asked.count) => {
                    into.push(run(Kind::Full, asked.count));
                }
                Need::Full(_) => into.push(run(Kind::Full, asked.count)),
                Need::Free => into.push(run(Kind::Uninit, asked.count)),
                Need::Open => into.push(run(Kind::Unknown, asked.count)),
                Need::Tag(_) | Need::Niche(_) => {
                    self.unread.get_or_insert(Fails {
                        path: asked.path.clone(),
                        byte: None,
                        why: Why::NotConstructor(*value),
                    });
                    return Ok(false);
                }
            }
            offset = offset.saturating_add(asked.count);
        }
        Ok(true)
    }

    /// The bytes of the cells of an array, `list`, a list of contents of
    /// the type `cell.0` whose layout is `cell.1` (`lang.md` 2.10, 3.5): a
    /// cell `.Initialized(x)` is the bytes of `x`, a cell `.Uninitialized` is as many
    /// `.Uninitialized` bytes as the type has, and of a cell that is not written
    /// nothing is known. `left` is how many cells are still to read, and
    /// `last` holds where nothing follows `list` in the array. False when a
    /// part of them is read by no rule.
    fn cells_runs(
        &mut self,
        cell: (&Value<'r>, &Layout<'r>),
        list: Value<'r>,
        (left, last): (&mut u64, bool),
        from: &Value<'r>,
        into: &mut Vec<Given<'r>>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let builtins = *self.cx.signature().builtins();
        let (_, each) = cell;
        let run = |kind: Kind<'r>, count: u64| Given {
            kind,
            count: Some(count),
            long: None,
            from: *from,
        };
        let mut list = list;
        let mut steps = 0usize;
        while *left > 0 {
            steps = steps.saturating_add(1);
            if steps > MAX_RUNS || into.len() > MAX_RUNS {
                break;
            }
            let folded = force_at_with(self.cx, list, 0, Unfolding::No)?;
            if let Some((id, args)) = folded.call() {
                match args {
                    // Every cell is full, of a value that is not named.
                    // Where more of the array follows, nothing says how
                    // many they are, so no cell from here on has a place
                    // (`lang.md` 3.5).
                    [_, _] if builtins.global(Known::PreludeContents) == Some(id) && !last => break,
                    [_, _] if builtins.global(Known::PreludeContents) == Some(id) => {
                        for _ in 0..(*left).min(MAX_RUNS as u64) {
                            for asked in &each.runs {
                                let kind = match asked.need {
                                    Need::Niche(choice) if self.word_alone(choice, asked.count) => {
                                        Kind::Full
                                    }
                                    Need::Full(_) | Need::Address => Kind::Full,
                                    Need::Free => Kind::Uninit,
                                    Need::Open => Kind::Unknown,
                                    Need::Tag(_) | Need::Niche(_) => return Ok(false),
                                };
                                into.push(run(kind, asked.count));
                            }
                            *left = left.saturating_sub(1);
                        }
                        break;
                    }
                    [_, first, second] if builtins.global(Known::PreludeAppend) == Some(id) => {
                        if !self.cells_runs(cell, *first, (left, false), from, into, next)? {
                            return Ok(false);
                        }
                        list = *second;
                        continue;
                    }
                    [_, times, item] if builtins.global(Known::PreludeReplicate) == Some(id) => {
                        let count = match force_at(self.cx, *times, 0)? {
                            Value::Nat(number) => u64::try_from(&*number).ok(),
                            _ => None,
                        };
                        let Some(count) = count else {
                            break;
                        };
                        let count = count.min(*left);
                        let uninit = matches!(
                            force_at(self.cx, *item, 0)?,
                            Value::Ctor(id, _, ..) if builtins.ctor(Known::PreludeContentUninitialized) == Some(id)
                        );
                        if uninit {
                            into.push(run(Kind::Uninit, count.saturating_mul(each.size)));
                        } else if count > MAX_RUNS as u64 {
                            break;
                        } else {
                            for _ in 0..count {
                                if !self.cell_runs(cell, item, from, into, next)? {
                                    return Ok(false);
                                }
                            }
                        }
                        *left = left.saturating_sub(count);
                        // Its length is known: what follows has a place.
                        if !last {
                            return Ok(true);
                        }
                        break;
                    }
                    _ => {}
                }
            }
            if let Value::Unfold(_, _, work) = &folded {
                list = work.get(self.cx, 0)?;
                continue;
            }
            match force_at(self.cx, folded, 0)? {
                Value::Ctor(id, args, ..)
                    if builtins.ctor(Known::PreludeListNil) == Some(id) && args.len() <= 1 =>
                {
                    return Ok(true);
                }
                Value::Ctor(id, args, ..)
                    if builtins.ctor(Known::PreludeListPrepend) == Some(id) =>
                {
                    let [_, head, tail] = args.as_ref() else {
                        return Err(CoreError::Malformed);
                    };
                    if !self.cell_runs(cell, head, from, into, next)? {
                        return Ok(false);
                    }
                    *left = left.saturating_sub(1);
                    list = *tail;
                }
                // Cells that are not written: nothing says they are full.
                _ => break,
            }
        }
        if *left > 0 {
            into.push(run(Kind::Unknown, left.saturating_mul(each.size)));
            *left = 0;
        }
        Ok(true)
    }

    /// The bytes of one cell of an array, a content of the type `cell.0`.
    fn cell_runs(
        &mut self,
        cell: (&Value<'r>, &Layout<'r>),
        content: &Value<'r>,
        from: &Value<'r>,
        into: &mut Vec<Given<'r>>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let (elem, each) = cell;
        let kind = match force_at(self.cx, *content, 0)? {
            Value::Ctor(id, _, ..)
                if builtins.ctor(Known::PreludeContentUninitialized) == Some(id) =>
            {
                Kind::Uninit
            }
            Value::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeContentInitialized) == Some(id) =>
            {
                match args.last() {
                    Some(item) => return self.value_runs(elem, item, from, into, rec),
                    None => Kind::Unknown,
                }
            }
            _ => Kind::Unknown,
        };
        if each.size > 0 {
            into.push(Given {
                kind,
                count: Some(each.size),
                long: None,
                from: *from,
            });
        }
        Ok(true)
    }

    /// The bytes of the fields `binders` at the values `values`, as a C
    /// struct, then `.Uninitialized` up to `total` bytes. A field that is erased
    /// or tracked has no bytes.
    #[allow(clippy::too_many_arguments)]
    fn field_runs(
        &mut self,
        binders: &[Binder],
        mut env: Env<'r>,
        values: &[Value<'r>],
        total: u64,
        from: &Value<'r>,
        into: &mut Vec<Given<'r>>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let run = |count: u64| Given {
            kind: Kind::Uninit,
            count: Some(count),
            long: None,
            from: *from,
        };
        let mut size = 0u64;
        for (binder, value) in binders.iter().zip(values) {
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            env = env.push(self.cx.region(), *value);
            let class = match binder.written {
                Written::Ghost => Class4::Zero,
                Written::Tracked => Class4::Tracked,
                Written::Once | Written::None => self.walk.class(self.cx, &ty)?,
            };
            if matches!(class, Class4::Zero | Class4::Tracked) {
                continue;
            }
            let Ok(laid) = self.walk.layout(self.cx, ty, rec)? else {
                return Ok(false);
            };
            let Some(start) = round_up(size, laid.align) else {
                return Ok(false);
            };
            if start > size {
                into.push(run(start.saturating_sub(size)));
            }
            if !self.value_runs(&ty, value, from, into, rec)? {
                return Ok(false);
            }
            size = start.saturating_add(laid.size);
        }
        if total > size {
            into.push(run(total.saturating_sub(size)));
        }
        Ok(true)
    }

    /// Reads the bytes at the layout.
    fn fit(&mut self, layout: &Layout<'r>, given: &[Given<'r>]) -> Result<Valid<'r>, CoreError> {
        // The bytes before the first part whose length is no number have a
        // place, and the ones from it on have none.
        let placed = given.iter().position(|run| run.count.is_none());
        let (given, rest) = given.split_at(placed.unwrap_or(given.len()));
        let mut bytes = Cursor {
            runs: given,
            at: 0,
            used: 0,
            offset: 0,
        };
        // What is left to read, the next run last.
        let mut todo: Vec<Asked> = layout.runs.iter().rev().cloned().collect();
        let exact = (self.exact, self.padding);
        while let Some(asked) = todo.pop() {
            let after = |todo: &[Asked<'r>]| todo.iter().rev().cloned().collect::<Vec<_>>();
            let short = |byte: u64, todo: &[Asked<'r>]| match rest.is_empty() {
                true => Valid::No(Fails {
                    path: asked.path.clone(),
                    byte: Some(byte),
                    why: Why::Short(byte, layout.size),
                }),
                false => Self::fit_rest(exact, Some(&asked), &after(todo), rest, byte),
            };
            let (tagged, choice) = match asked.need {
                Need::Tag(choice) => (true, self.walk.choices.get(choice)),
                Need::Niche(choice) => (false, self.walk.choices.get(choice)),
                _ => (false, None),
            };
            // A type with a tag: the tag is read from closed numbers, the
            // lowest byte first, and the constructor it names says what is
            // asked next.
            if let Some(choice) = choice
                && tagged
            {
                let start = bytes.offset;
                let width = match choice.shape {
                    Shape::Tag(width) => width as usize,
                    Shape::Niche { .. } => return Err(CoreError::Malformed),
                };
                let mut tag = [0u8; 8];
                for known in tag.iter_mut().take(width) {
                    let byte = bytes.offset;
                    let Some((run, _)) = bytes.peek() else {
                        return Ok(short(byte, &todo));
                    };
                    let found = match &run.kind {
                        Kind::Number(Some(number)) => {
                            *known = *number;
                            None
                        }
                        Kind::Uninit => Some(Found::Uninit),
                        Kind::Piece(..) | Kind::Held(..) => Some(Found::Piece),
                        Kind::Number(None) | Kind::Full | Kind::Unknown => Some(Found::NotKnown),
                    };
                    if let Some(found) = found {
                        let fails = Fails {
                            path: asked.path.clone(),
                            byte: Some(byte),
                            why: Why::NotTag(found),
                        };
                        return Ok(match found {
                            Found::NotKnown => Valid::Open(fails),
                            _ => Valid::No(fails),
                        });
                    }
                    bytes.take(1);
                }
                let number = u64::from_le_bytes(tag);
                let chosen = usize::try_from(number)
                    .ok()
                    .and_then(|number| choice.alternatives.get(number));
                match chosen {
                    Some(Ok(runs)) => todo.extend(runs.iter().rev().cloned()),
                    Some(Err(fails)) => return Ok(Valid::No(fails.clone())),
                    None => {
                        let count = u64::try_from(choice.alternatives.len()).unwrap_or(u64::MAX);
                        return Ok(Valid::No(Fails {
                            path: asked.path.clone(),
                            byte: Some(start),
                            why: Why::NoConstructor(number, count),
                        }));
                    }
                }
                continue;
            }
            // A type of the niche shape: its niche is read ahead, from the
            // bytes at its offset, and names the constructor; the bytes are
            // then read from where they stand. A value taken is closed
            // numbers; any other value of the scalar, and the pieces of an
            // address, are the constructor held.
            if let Shape::Niche {
                at, width, address, ..
            } = choice.map(|choice| choice.shape).unwrap_or(Shape::Tag(0))
                && let Some(choice) = choice
            {
                let mut ahead = Cursor {
                    runs: bytes.runs,
                    at: bytes.at,
                    used: bytes.used,
                    offset: bytes.offset,
                };
                if !ahead.skip(at) {
                    return Ok(short(ahead.offset, &todo));
                }
                let mut value = [0u8; 8];
                let mut held = false;
                for known in value.iter_mut().take(width as usize) {
                    let byte = ahead.offset;
                    let Some((run, _)) = ahead.peek() else {
                        return Ok(short(byte, &todo));
                    };
                    let found = match &run.kind {
                        Kind::Number(Some(number)) => {
                            *known = *number;
                            None
                        }
                        Kind::Piece(..) | Kind::Held(..) if address => {
                            held = true;
                            None
                        }
                        Kind::Uninit => Some(Found::Uninit),
                        Kind::Piece(..) | Kind::Held(..) => Some(Found::Piece),
                        Kind::Number(None) | Kind::Full | Kind::Unknown => Some(Found::NotKnown),
                    };
                    if let Some(found) = found {
                        let fails = Fails {
                            path: asked.path.clone(),
                            byte: Some(byte),
                            why: Why::NotTag(found),
                        };
                        return Ok(match found {
                            Found::NotKnown => Valid::Open(fails),
                            _ => Valid::No(fails),
                        });
                    }
                    ahead.take(1);
                }
                let count = choice.alternatives.len();
                let which = match (held, &choice.shape) {
                    (true, Shape::Niche { held, .. }) => *held,
                    (_, shape) => shape.named(u64::from_le_bytes(value), count),
                };
                match choice.alternatives.get(which) {
                    Some(Ok(runs)) => todo.extend(runs.iter().rev().cloned()),
                    Some(Err(fails)) => return Ok(Valid::No(fails.clone())),
                    None => return Err(CoreError::Malformed),
                }
                continue;
            }
            let mut left = asked.count;
            let start = bytes.offset;
            let mut address: Option<(Value, Option<u64>)> = None;
            let mut source: Option<Source> = None;
            while left > 0 {
                let byte = bytes.offset;
                let stops = |why: Why<'r>| Fails {
                    path: asked.path.clone(),
                    byte: Some(byte),
                    why,
                };
                let Some((run, there)) = bytes.peek() else {
                    return Ok(short(byte, &todo));
                };
                let taken = match asked.need {
                    Need::Full(_) | Need::Free => there.min(left),
                    _ => 1,
                };
                match (asked.need, &run.kind) {
                    // Below part 1 a byte of padding is `.Uninitialized`: the
                    // value has none there.
                    (Need::Free, Kind::Uninit) => {}
                    (Need::Free, kind) if self.padding => {
                        let found = match kind {
                            Kind::Unknown => Found::NotKnown,
                            Kind::Piece(..) | Kind::Held(..) => Found::Piece,
                            _ => Found::Number,
                        };
                        let fails = stops(Why::Padding(found));
                        return Ok(match found {
                            Found::NotKnown => Valid::Open(fails),
                            _ => Valid::No(fails),
                        });
                    }
                    (Need::Free, _) => {}
                    // A byte of an integer is a number: the integer it
                    // makes has no other bytes, and the cell keeps these.
                    (Need::Full(Leaf::Integer), Kind::Piece(..) | Kind::Held(..)) if self.exact => {
                        return Ok(Valid::No(stops(Why::NotNumber(Found::Piece))));
                    }
                    (Need::Full(Leaf::Integer), Kind::Full) if self.exact => {
                        return Ok(Valid::Open(stops(Why::NotNumber(Found::NotKnown))));
                    }
                    (Need::Tag(_) | Need::Niche(_) | Need::Open, _) => {
                        return Err(CoreError::Malformed);
                    }
                    (
                        Need::Full(_),
                        Kind::Number(_) | Kind::Piece(..) | Kind::Held(..) | Kind::Full,
                    ) => {}
                    (Need::Full(leaf), Kind::Uninit) => {
                        return Ok(Valid::No(stops(Why::Uninit(leaf))));
                    }
                    (Need::Full(leaf), Kind::Unknown) => {
                        let why = Why::NotFull(leaf, run.from);
                        return Ok(Valid::Open(stops(why)));
                    }
                    (Need::Address, kind) => {
                        let piece = asked.count.saturating_sub(left);
                        let found = match kind {
                            Kind::Uninit => Some(Found::Uninit),
                            Kind::Number(_) => Some(Found::Number),
                            Kind::Full | Kind::Unknown => Some(Found::NotKnown),
                            Kind::Piece(..) | Kind::Held(..) => {
                                let (of, field, number) = match kind {
                                    Kind::Held(of, field, number, points) => {
                                        source.get_or_insert(Source::Held(points.clone()));
                                        (of, Some(*field), *number)
                                    }
                                    Kind::Piece(of, points, number) => {
                                        source.get_or_insert(Source::Named(*points));
                                        (of, None, *number)
                                    }
                                    _ => return Err(CoreError::Malformed),
                                };
                                let of = *of;
                                let first = address.get_or_insert((of, field));
                                let first = *first;
                                let same = number == piece
                                    && first.1 == field
                                    && self.same(&first.0, &of)?;
                                match same {
                                    true => None,
                                    false => Some(Found::OtherPiece),
                                }
                            }
                        };
                        if let Some(found) = found {
                            let fails = stops(Why::NotPiece(found, piece));
                            return Ok(match found {
                                Found::NotKnown => Valid::Open(fails),
                                _ => Valid::No(fails),
                            });
                        }
                    }
                }
                bytes.take(taken);
                left = left.saturating_sub(taken);
            }
            if asked.need == Need::Address
                && self.bounded
                && let Some((of, _)) = address
                && let Some(fails) = self.bound(&asked, of, source, start)?
            {
                return Ok(Valid::Open(fails));
            }
        }
        if bytes.peek().is_some() {
            return Ok(Valid::No(Fails {
                path: Vec::new(),
                byte: Some(layout.size),
                why: Why::Long(layout.size),
            }));
        }
        match rest.is_empty() {
            true => Ok(Valid::Yes),
            false => Ok(Self::fit_rest(
                (self.exact, self.padding),
                None,
                &[],
                rest,
                layout.size,
            )),
        }
    }

    /// The bound of a `Pointer(T)` read from the pieces of the address `of`
    /// (`lang.md` 3.5, "The bound of an address"): a cell of `T` at that
    /// address ends below `2^64`. It holds where `T` is the type the
    /// address points to, and where the two sizes are numbers and the size
    /// of `T` is at most the other. Elsewhere it is a goal of 3.1, kept for
    /// who asked, and where no term names the address it is not decided.
    fn bound(
        &mut self,
        asked: &Asked<'r>,
        of: Value<'r>,
        source: Option<Source<'r>>,
        byte: u64,
    ) -> Result<Option<Fails<'r>>, CoreError> {
        let (Some(target), Some(source)) = (&asked.target, source) else {
            return Err(CoreError::Malformed);
        };
        let (from, from_size, named) = match source {
            Source::Named(from) => {
                let size = crate::layout::size_align(self.cx, self.walk.outer, &from)?
                    .and_then(|(size, _)| u64::try_from(&size).ok());
                (from, size, true)
            }
            Source::Held(points) => (points.ty, points.size, false),
        };
        if let (Some(to), Some(from)) = (target.size, from_size)
            && to <= from
        {
            return Ok(None);
        }
        if named && target.outer && self.same(&target.ty, &from)? {
            return Ok(None);
        }
        let size = match (
            target.size,
            self.cx.signature().builtins().global(Known::MemorySize),
        ) {
            (Some(size), _) => Some(Value::Nat(self.cx.region().nat(size.into()))),
            (None, Some(size)) if target.outer => {
                let size = crate::make::global_value(self.cx, size)?;
                Some(apply(self.cx, size, self.cx.region().run(vec![target.ty]))?)
            }
            _ => None,
        };
        match (size, named) {
            (Some(size), true) => {
                self.bounds.push(Bound {
                    of,
                    from,
                    to: target.ty,
                    size,
                    path: asked.path.clone(),
                    byte,
                });
                Ok(None)
            }
            _ => Ok(Some(Fails {
                path: asked.path.clone(),
                byte: Some(byte),
                why: Why::NoBound(target.ty, from),
            })),
        }
    }

    /// The bytes from the first part whose length is no number on, against
    /// what the type asks past the bytes with a place: `first`, a run they
    /// stop in, and the runs `after` it. No byte here has a place, so they
    /// are a value where the type asks no more than a full byte and every
    /// byte is full (`lang.md` 3.5, "The length").
    ///
    /// Read for `Kept`, where the type asks an integer every such byte is a
    /// number. Below part 1 a byte with no place is no byte of padding
    /// either, so the type has none past the bytes with a place.
    fn fit_rest(
        (exact, padded): (bool, bool),
        first: Option<&Asked<'r>>,
        after: &[Asked<'r>],
        rest: &[Given<'r>],
        offset: u64,
    ) -> Valid<'r> {
        let asked = || first.into_iter().chain(after);
        let no_place = || rest.first().map(|run| Why::NoPlace(run.from));
        // An address, a tag and the word of a type of one word are read at
        // a place.
        let placed = |need: Need| !matches!(need, Need::Full(_) | Need::Free | Need::Open);
        if let Some(address) = asked().find(|asked| placed(asked.need))
            && let Some(run) = rest.first()
        {
            let what = match address.need {
                Need::Tag(_) => Placed::Tag,
                Need::Niche(_) => Placed::Niche,
                _ => Placed::Address,
            };
            return Valid::Open(Fails {
                path: address.path.clone(),
                byte: None,
                why: Why::NoPlaceOf(run.from, what),
            });
        }
        let free = asked().any(|asked| asked.need == Need::Free);
        let leaf = asked().find_map(|asked| match asked.need {
            Need::Full(leaf) => Some((leaf, asked.path.clone())),
            _ => None,
        });
        if padded
            && let Some(padding) = asked().find(|asked| asked.need == Need::Free)
            && let Some(run) = rest.first()
        {
            return Valid::Open(Fails {
                path: padding.path.clone(),
                byte: None,
                why: Why::NoPlace(run.from),
            });
        }
        let integer = exact && asked().any(|asked| asked.need == Need::Full(Leaf::Integer));
        let mut offset = Some(offset);
        for run in rest {
            let fails = |why: Why<'r>| Fails {
                path: leaf
                    .as_ref()
                    .map(|(_, path)| path.clone())
                    .unwrap_or_default(),
                byte: offset,
                why,
            };
            let why = match (&run.kind, &leaf) {
                (Kind::Piece(..) | Kind::Held(..), _) if integer => {
                    return Valid::No(fails(Why::NotNumber(Found::Piece)));
                }
                (Kind::Full, _) if integer => {
                    return Valid::Open(fails(Why::NotNumber(Found::NotKnown)));
                }
                (Kind::Number(_) | Kind::Piece(..) | Kind::Held(..) | Kind::Full, _) => None,
                (Kind::Unknown, Some((leaf, _))) => {
                    return Valid::Open(fails(Why::NotFull(*leaf, run.from)));
                }
                // With padding in the type, an empty byte may stand there.
                (Kind::Uninit, Some((leaf, _))) if !free => {
                    return Valid::No(fails(Why::Uninit(*leaf)));
                }
                (Kind::Unknown | Kind::Uninit, _) => no_place(),
            };
            if let Some(why) = why {
                return Valid::Open(fails(why));
            }
            offset = match (offset, run.count) {
                (Some(offset), Some(count)) => offset.checked_add(count),
                _ => None,
            };
        }
        Valid::Yes
    }
}

/// Where the pieces of an address come from.
enum Source<'r> {
    /// A term names the address: what it points to.
    Named(Value<'r>),
    /// A value holds it in a field, and no term names it.
    Held(Target<'r>),
}

/// Where a reading stands in the bytes.
struct Cursor<'a, 'r> {
    runs: &'a [Given<'r>],
    /// The run it is in.
    at: usize,
    /// How many bytes of that run are read.
    used: u64,
    /// How many bytes are read in all.
    offset: u64,
}

impl<'r> Cursor<'_, 'r> {
    /// The run of the next byte, and how many of its bytes are left.
    fn peek(&mut self) -> Option<(&Given<'r>, u64)> {
        loop {
            let run = self.runs.get(self.at)?;
            let left = run.count.unwrap_or(0).saturating_sub(self.used);
            if left > 0 {
                return Some((run, left));
            }
            self.at = self.at.saturating_add(1);
            self.used = 0;
        }
    }

    fn take(&mut self, count: u64) {
        self.used = self.used.saturating_add(count);
        self.offset = self.offset.saturating_add(count);
    }

    /// Passes over `count` bytes, across runs: `false` where the bytes end
    /// first.
    fn skip(&mut self, mut count: u64) -> bool {
        while count > 0 {
            let Some((_, left)) = self.peek() else {
                return false;
            };
            let step = left.min(count);
            self.take(step);
            count -= step;
        }
        true
    }
}
