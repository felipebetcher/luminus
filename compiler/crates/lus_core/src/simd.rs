//! The vector types of the machine (`lang.md` 2.11): `Vector(sign, width,
//! lanes)` of `simd.lus`, a count of lanes of one integer type side by side.
//!
//! A vector is one scalar of the backend's table (section 5): a number of
//! `count(lanes)` times the bytes of its width, unsigned, aligned to its
//! size up to 16 bytes, what `malloc` gives. Its bytes are the digits of `vector_bits` of it, which unfolds to
//! its lanes. Of the externs of `simd.lus`, only `lane` computes in the checker,
//! on what `splat` and `insert` give (`lang.md` 2.10). `splat` and `insert`
//! of closed keys, integer literals and such a vector are a value form, a
//! vector literal, and stand as they are written (`lang.md` 2.15).

use crate::eval::{Cx, force_at};
use crate::integer::{sign_at, width_at};
use crate::value::{Elim, Head, Value};
use lus_term::error::CoreError;
use lus_term::ids::TermId;
use lus_term::integer::{IntegerType, Sign, Width};
use lus_term::library::Known;
use lus_term::term::Term;

/// A count of lanes, `Lanes` of `simd.lus`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Lanes {
    /// `.X2`.
    X2,
    /// `.X4`.
    X4,
    /// `.X8`.
    X8,
    /// `.X16`.
    X16,
    /// `.X32`.
    X32,
    /// `.X64`.
    X64,
}

impl Lanes {
    /// The six counts, in the order of [`Known::LANES`].
    pub const ALL: [Lanes; 6] = [
        Lanes::X2,
        Lanes::X4,
        Lanes::X8,
        Lanes::X16,
        Lanes::X32,
        Lanes::X64,
    ];

    /// The number of lanes, `count(lanes)` of `simd.lus`.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn count(self) -> u32 {
        match self {
            Lanes::X2 => 2,
            Lanes::X4 => 4,
            Lanes::X8 => 8,
            Lanes::X16 => 16,
            Lanes::X32 => 32,
            Lanes::X64 => 64,
        }
    }

    /// The name of its constructor in `simd.lus`.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn name(self) -> &'static str {
        match self {
            Lanes::X2 => "X2",
            Lanes::X4 => "X4",
            Lanes::X8 => "X8",
            Lanes::X16 => "X16",
            Lanes::X32 => "X32",
            Lanes::X64 => "X64",
        }
    }
}

/// The shape of a vector type whose width and count are closed. The sign
/// changes no byte of it, so it is not read here.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct VectorShape {
    /// The width of each lane.
    pub width: Width,
    /// How many lanes it has.
    pub lanes: Lanes,
}

impl VectorShape {
    /// Its size in bytes: `count(lanes)` times the bytes of the width, at
    /// most 512. Its alignment is that size up to 16.
    pub fn bytes(self) -> u32 {
        self.lanes.count() * self.width.bytes()
    }
}

/// What a type is to the vector types.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Vector {
    /// `Vector(sign, width, lanes)` with its width and its count closed.
    Closed(VectorShape),
    /// `Vector(sign, width, lanes)` where the width or the count is not a
    /// constructor.
    Open,
    /// Any other type.
    Other,
}

/// Reads a type as a vector type. The type is forced, and so are its width
/// and its count.
///
/// # Cost
///
/// One [`force_at`] of the type, then one of its width and one of its count;
/// the cost of each is that of forcing the value.
pub fn vector_at<'r>(cx: &Cx<'r>, ty: &Value<'r>, rec: u32) -> Result<Vector, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::Rigid(Head::Global(id, ..), spine) = force_at(cx, *ty, rec)? else {
        return Ok(Vector::Other);
    };
    if builtins.global(Known::SimdVector) != Some(id) {
        return Ok(Vector::Other);
    }
    let [Elim::App(keys)] = &spine[..] else {
        return Ok(Vector::Other);
    };
    let [_, width, lanes] = &keys[..] else {
        return Ok(Vector::Other);
    };
    let width = width_at(cx, width, rec)?;
    let lanes = lanes_at(cx, lanes, rec)?;
    Ok(match (width, lanes) {
        (Some(width), Some(lanes)) => Vector::Closed(VectorShape { width, lanes }),
        _ => Vector::Open,
    })
}

/// A key of `Vector` read as a count of lanes: the value is forced, and
/// `None` when it is not one of the six constructors of `Lanes`.
///
/// # Cost
///
/// One [`force_at`] of the value, then a look at each of the six constructors.
pub fn lanes_at<'r>(cx: &Cx<'r>, value: &Value<'r>, rec: u32) -> Result<Option<Lanes>, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::Ctor(ctor, args, ..) = force_at(cx, *value, rec)? else {
        return Ok(None);
    };
    if !args.is_empty() {
        return Ok(None);
    }
    Ok(Lanes::ALL
        .into_iter()
        .zip(builtins.ctors(Known::LANES))
        .find(|(_, known)| *known == Some(ctor))
        .map(|(lanes, _)| lanes))
}

/// A vector literal of integer literals, its value form (`lang.md` 2.15):
/// the type of its lanes, its count, and the bits of each lane.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Literal {
    /// The type of each lane, `FixedInteger(sign, width)`.
    pub lane: IntegerType,
    /// The count of lanes.
    pub lanes: Lanes,
    /// The bits of each lane, lane 0 first, with zeros above the width.
    pub items: Vec<u64>,
}

/// One call of a vector literal, read off a value or a term: the keys, the
/// item, and for an `insert` its index and the vector it inserts into.
struct Link<T> {
    keys: (Sign, Width, Lanes),
    item: u64,
    insert: Option<(u64, T)>,
}

/// True when a value is a vector literal as a value form (`lang.md` 2.15):
/// `splat` of closed keys and an integer literal of the lane type, or
/// `insert` of the same keys, a `u64` literal below the count and such an
/// item into one, or the vector field of either. Neither call has a rule, so
/// each stands as its own value, as `from_bits` of an integer literal does.
///
/// # Cost
///
/// One [`force_at`] for each call of the chain, `insert` down to `splat`, and
/// a look at its keys and its item: linear in the number of lanes written.
pub fn literal_call<'r>(cx: &Cx<'r>, value: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
    let mut value = force_at(cx, *value, rec)?;
    let mut outer = true;
    let mut keys = None;
    loop {
        let Some(link) = link_of_value(cx, &value, outer, rec)? else {
            return Ok(false);
        };
        if keys.is_some_and(|keys| keys != link.keys) {
            return Ok(false);
        }
        keys = Some(link.keys);
        let Some((_, before)) = link.insert else {
            return Ok(true);
        };
        value = force_at(cx, before, rec)?;
        outer = false;
    }
}

/// The call of a vector literal a forced value is, or the field of it read
/// where `bare` is false.
fn link_of_value<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    bare: bool,
    rec: u32,
) -> Result<Option<Link<Value<'r>>>, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::Rigid(Head::Global(id, ..), spine) = value else {
        return Ok(None);
    };
    let args = match &spine[..] {
        [Elim::App(args), Elim::Proj(0, _)] => args,
        [Elim::App(args)] if bare => args,
        _ => return Ok(None),
    };
    let (keys, item, insert) = match &args[..] {
        [sign, width, lanes, x] if builtins.global(Known::SimdSplat) == Some(*id) => {
            ([sign, width, lanes], x, None)
        }
        [sign, width, lanes, v, i, x, _] if builtins.global(Known::SimdInsert) == Some(*id) => {
            ([sign, width, lanes], x, Some((i, v)))
        }
        _ => return Ok(None),
    };
    let (Some(sign), Some(width), Some(lanes)) = (
        sign_at(cx, keys[0], rec)?,
        width_at(cx, keys[1], rec)?,
        lanes_at(cx, keys[2], rec)?,
    ) else {
        return Ok(None);
    };
    let lane = IntegerType { sign, width };
    let Some((ty, item)) = force_at(cx, *item, rec)?.as_integer() else {
        return Ok(None);
    };
    if ty != lane {
        return Ok(None);
    }
    let insert = match insert {
        None => None,
        Some((i, v)) => match force_at(cx, *i, rec)?.as_integer() {
            Some((IntegerType::U64, at)) if at < u64::from(lanes.count()) => Some((at, *v)),
            _ => return Ok(None),
        },
    };
    Ok(Some(Link {
        keys: (sign, width, lanes),
        item,
        insert,
    }))
}

/// A vector literal as it is written, when a term is one (`lang.md` 2.15):
/// the field of `splat` or of `insert` read down to the `splat`, each key a
/// constructor, each item an integer literal of the lane type and each index
/// a `u64` literal below the count. The outermost term may be the call
/// itself. Lane `i` is the item of the outermost call that writes it.
///
/// # Cost
///
/// One look at each term of the chain, `insert` down to `splat`, then one
/// write of each item: linear in the number of lanes.
pub fn literal_term(cx: &Cx, term: TermId) -> Option<Literal> {
    let mut links = Vec::new();
    let mut at = term;
    let mut bare = true;
    loop {
        let link = link_of_term(cx, at, bare)?;
        if links
            .last()
            .is_some_and(|last: &Link<TermId>| last.keys != link.keys)
        {
            return None;
        }
        let before = link.insert.as_ref().map(|(_, before)| *before);
        links.push(link);
        let Some(before) = before else {
            break;
        };
        at = before;
        bare = false;
    }
    let splat = links.pop()?;
    let (sign, width, lanes) = splat.keys;
    let mut items = vec![splat.item; lanes.count() as usize];
    for link in links.iter().rev() {
        let (index, _) = link.insert.as_ref()?;
        *items.get_mut(usize::try_from(*index).ok()?)? = link.item;
    }
    Some(Literal {
        lane: IntegerType { sign, width },
        lanes,
        items,
    })
}

/// True when a term is a vector literal as it is written: a value form
/// (`lang.md` 2.15).
pub fn is_literal_term(cx: &Cx, term: TermId) -> bool {
    literal_term(cx, term).is_some()
}

/// The call of a vector literal a term is, or the field of it read where
/// `bare` is false.
fn link_of_term(cx: &Cx, term: TermId, bare: bool) -> Option<Link<TermId>> {
    let store = cx.store();
    let builtins = cx.signature().builtins();
    let call = match store.term(term)? {
        Term::Proj(call, 0, _) => call,
        _ if bare => term,
        _ => return None,
    };
    let Term::App(head, args) = store.term(call)? else {
        return None;
    };
    let Term::Global(id, ..) = store.term(head)? else {
        return None;
    };
    let (keys, item, insert) = match store.terms(args) {
        [sign, width, lanes, x] if builtins.global(Known::SimdSplat) == Some(id) => {
            ([*sign, *width, *lanes], *x, None)
        }
        [sign, width, lanes, v, i, x, _] if builtins.global(Known::SimdInsert) == Some(id) => {
            ([*sign, *width, *lanes], *x, Some((*i, *v)))
        }
        _ => return None,
    };
    let ctor = |at: TermId| match store.term(at) {
        Some(Term::Ctor(ctor, ..)) => Some(ctor),
        _ => None,
    };
    let sign = match ctor(keys[0])? {
        found if builtins.ctor(Known::FixedIntegersSignUnsigned) == Some(found) => Sign::Unsigned,
        found if builtins.ctor(Known::FixedIntegersSignSigned) == Some(found) => Sign::Signed,
        _ => return None,
    };
    let width = ctor(keys[1])?;
    let width = Width::ALL
        .into_iter()
        .zip(builtins.ctors(Known::WIDTHS))
        .find(|(_, known)| *known == Some(width))?
        .0;
    let lanes = ctor(keys[2])?;
    let lanes = Lanes::ALL
        .into_iter()
        .zip(builtins.ctors(Known::LANES))
        .find(|(_, known)| *known == Some(lanes))?
        .0;
    let Some(Term::Integer(ty, item)) = store.term(item) else {
        return None;
    };
    if ty != (IntegerType { sign, width }) {
        return None;
    }
    let insert = match insert {
        None => None,
        Some((i, v)) => match store.term(i)? {
            Term::Integer(IntegerType::U64, at) if at < u64::from(lanes.count()) => Some((at, v)),
            _ => return None,
        },
    };
    Some(Link {
        keys: (sign, width, lanes),
        item,
        insert,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The widest vector is 64 lanes of 8 bytes, and each count is a power
    /// of two, so every size is one, and the alignment is the size up to 16.
    #[test]
    fn a_vector_is_a_power_of_two_of_at_most_512_bytes() {
        for lanes in Lanes::ALL {
            for width in Width::ALL {
                let bytes = VectorShape { width, lanes }.bytes();
                assert!(bytes.is_power_of_two() && (2..=512).contains(&bytes));
                let align = crate::layout::scalar_align(bytes);
                assert_eq!(align, bytes.min(16));
                assert!(align.is_power_of_two() && bytes.is_multiple_of(align));
            }
        }
        assert_eq!(Lanes::ALL.len(), Known::LANES.len());
    }
}
