//! The vector types of the machine (`lang.md` 2.11): `Vector(sign, width,
//! lanes)` of `simd.lus`, a count of lanes of one integer type side by side.
//!
//! A vector is one scalar of the backend's table (section 5): a number of
//! `count(lanes)` times the bytes of its width, unsigned, aligned to its
//! size up to 16 bytes, what `malloc` gives. Its bytes are the digits of `vector_bits` of it, which unfolds to
//! its lanes. Of the externs of `simd.lus`, only `lane` computes in the checker,
//! on what `splat` and `insert` give (`lang.md` 2.10).

use crate::error::CoreError;
use crate::eval::{Cx, force_at};
use crate::integer::{Width, width_at};
use crate::library::Known;
use crate::value::{Elim, Head, Value};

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
pub fn vector_at(cx: &Cx, ty: &Value, rec: u32) -> Result<Vector, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::Rigid(Head::Global(id), spine) = force_at(cx, ty.clone(), rec)? else {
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
pub fn lanes_at(cx: &Cx, value: &Value, rec: u32) -> Result<Option<Lanes>, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::Ctor(ctor, args) = force_at(cx, value.clone(), rec)? else {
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
