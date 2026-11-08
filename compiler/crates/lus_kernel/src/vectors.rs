//! Vector constants (`lang.md` 2.10, 2.15).
//!
//! A vector literal whose items are all closed is a value form, as a float
//! literal is. Its value form is read as it is written: `splat(sign, width,
//! lanes, x).v`, and `insert(sign, width, lanes, v, i, x, inside).result`
//! with `v` a value form of the same keys. The keys are constructors, each
//! `x` is an integer literal of the lane type, `i` is a `u64` literal below
//! the count, and `inside` is any proof: it is erased, and never read here.
//! As a value the call is one too, as `from_bits(p, n)` is beside its field
//! `x`.

use lus_core::ids::{CtorId, GlobalId, TermId};
use lus_core::integer::{IntegerType, Sign, Width};
use lus_core::library::Known;
use lus_core::signature::Builtins;
use lus_core::store::Terms;
use lus_core::term::Term;

use crate::eval::whnf;
use crate::integers::{keys_type, literal};
use crate::size::lane_count;
use crate::value::{Elim, Value, ValueKind};
use crate::{Kernel, Refusal};

/// A vector `splat` or `insert` gave: `splat(sign, width, lanes, x).v` or
/// `insert(sign, width, lanes, v, k, x, inside).result`, read by its parts.
pub(crate) struct VectorCall<'a> {
    pub(crate) sign: &'a Value,
    pub(crate) width: &'a Value,
    pub(crate) lanes: &'a Value,
    pub(crate) x: &'a Value,
    /// The `v` and the `k` of an `insert`.
    pub(crate) over: Option<(&'a Value, &'a Value)>,
}

impl<'a> VectorCall<'a> {
    /// The parts of `value` when it is the field 0 of a call of `splat` or
    /// of `insert`.
    ///
    /// # Cost
    ///
    /// Constant: a look at the head and the spine.
    pub(crate) fn read(value: &'a Value, splat: GlobalId, insert: GlobalId) -> Option<Self> {
        let ValueKind::Global(head, spine, ..) = value.kind() else {
            return None;
        };
        let [Elim::App(args), Elim::Proj(0)] = spine.as_slice() else {
            return None;
        };
        VectorCall::of(*head, args, splat, insert)
    }

    /// The parts of a call of `head` on `arguments`, when `head` is `splat` or
    /// `insert` and the call has all its arguments.
    fn of(head: GlobalId, args: &'a [Value], splat: GlobalId, insert: GlobalId) -> Option<Self> {
        let (sign, width, lanes, x, over) = match args {
            [sign, width, lanes, x] if head == splat => (sign, width, lanes, x, None),
            [sign, width, lanes, v, k, x, _] if head == insert => {
                (sign, width, lanes, x, Some((v, k)))
            }
            _ => return None,
        };
        Some(VectorCall {
            sign,
            width,
            lanes,
            x,
            over,
        })
    }
}

/// A vector constant read off its value form: the lane type and the count
/// of its keys, and from the outermost call in, the lane each `insert`
/// writes, `None` for the `splat`, with the bits of its item. Two value
/// forms are one constant when they read the same: `inside` is a proof, and
/// no part of what runs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Constant {
    /// The lane type, `FixedInteger(sign, width)`.
    pub ty: IntegerType,
    /// `count(lanes)`.
    pub count: u32,
    /// True for the field of the outermost call, false for the call.
    pub projected: bool,
    /// The lane and the bits of each item, the outermost call first.
    pub items: Vec<(Option<u64>, u64)>,
}

/// `splat` and `insert` of `simd.lus`, when the library declares both.
fn makers(builtins: &Builtins) -> Option<(GlobalId, GlobalId)> {
    Some((
        builtins.global(Known::SimdSplat)?,
        builtins.global(Known::SimdInsert)?,
    ))
}

/// The vector constant `value` computes to: a call of `splat` or `insert`
/// of value form, or the field 0 of one. `None` when it is no such value.
/// The chain of `insert`s is walked in a loop, so a literal of 64 lanes
/// costs no stack.
///
/// # Cost
///
/// One [`whnf`] for each call of the chain, `insert` down to `splat`, with a
/// look at its keys, its item and its index: linear in the number of lanes.
pub fn constant<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<Constant>, Refusal> {
    let Some((splat, insert)) = makers(kernel.signature.builtins()) else {
        return Ok(None);
    };
    let mut at = whnf(kernel, value)?;
    let mut found: Option<Constant> = None;
    loop {
        let ValueKind::Global(head, spine, ..) = at.kind() else {
            return Ok(None);
        };
        let (args, projected) = match spine.as_slice() {
            // Only the outermost value may be the call itself: `v` of an
            // `insert` is a vector, the field of the call.
            [Elim::App(args)] if found.is_none() => (args, false),
            [Elim::App(args), Elim::Proj(0)] => (args, true),
            _ => return Ok(None),
        };
        let Some(call) = VectorCall::of(*head, args, splat, insert) else {
            return Ok(None);
        };
        let Some(ty) = keys_type(kernel, call.sign, call.width)? else {
            return Ok(None);
        };
        let Some(count) = lane_count(kernel, call.lanes)? else {
            return Ok(None);
        };
        let constant = found.get_or_insert_with(|| Constant {
            ty,
            count,
            projected,
            items: Vec::new(),
        });
        if constant.ty != ty || constant.count != count {
            return Ok(None);
        }
        let x = match literal(kernel, call.x)? {
            Some((of, bits)) if of == ty => bits,
            _ => return Ok(None),
        };
        let Some((v, k)) = call.over else {
            constant.items.push((None, x));
            return Ok(found);
        };
        // `u64` is `u64` (`lang.md` 2.11).
        let lane = match literal(kernel, k)? {
            Some((of, bits)) if of == IntegerType::U64 && bits < u64::from(count) => bits,
            _ => return Ok(None),
        };
        constant.items.push((Some(lane), x));
        let next = whnf(kernel, v)?;
        at = next;
    }
}

/// True when `value` is a vector constant: a call of `splat` or `insert`
/// of value form, or the field 0 of one.
pub fn is_value<S: Terms>(kernel: &mut Kernel<'_, S>, value: &Value) -> Result<bool, Refusal> {
    Ok(constant(kernel, value)?.is_some())
}

/// True when `value` is a call of `splat` or `insert` of value form, the
/// call itself: its field 0 is a vector constant.
///
/// # Cost
///
/// That of [`constant`].
pub fn is_value_call<S: Terms>(kernel: &mut Kernel<'_, S>, value: &Value) -> Result<bool, Refusal> {
    let ValueKind::Global(_, spine, ..) = value.kind() else {
        return Ok(false);
    };
    if !matches!(spine.as_slice(), [Elim::App(_)]) {
        return Ok(false);
    }
    Ok(constant(kernel, value)?.is_some_and(|constant| !constant.projected))
}

/// True when the term `at` is a vector constant as it is written: a call of
/// `splat` or `insert` of value form, or the field 0 of one. The keys are
/// constructors, written the same at every call of the chain.
///
/// # Cost
///
/// A look at each term of the chain, `insert` down to `splat`: linear in the
/// number of lanes written. Nothing is evaluated.
pub fn is_value_term<S: Terms>(kernel: &Kernel<'_, S>, at: TermId) -> bool {
    let store = kernel.store;
    let builtins = kernel.signature.builtins();
    let Some((splat, insert)) = makers(builtins) else {
        return false;
    };
    let mut call = match store.term(at) {
        Some(Term::Proj(target, 0, _)) => target,
        _ => at,
    };
    let mut keys: Option<(CtorId, CtorId, CtorId)> = None;
    loop {
        let Some(Term::App(head, args)) = store.term(call) else {
            return false;
        };
        let Some(Term::Global(head, ..)) = store.term(head) else {
            return false;
        };
        let (sign, width, lanes, x, over) = match *store.terms(args) {
            [sign, width, lanes, x] if head == splat => (sign, width, lanes, x, None),
            [sign, width, lanes, v, k, x, _] if head == insert => {
                (sign, width, lanes, x, Some((v, k)))
            }
            _ => return false,
        };
        let (Some(Term::Ctor(sign, ..)), Some(Term::Ctor(width, ..)), Some(Term::Ctor(lanes, ..))) =
            (store.term(sign), store.term(width), store.term(lanes))
        else {
            return false;
        };
        if keys.is_some_and(|keys| keys != (sign, width, lanes)) {
            return false;
        }
        keys = Some((sign, width, lanes));
        let (Some(ty), Some(count)) = (lane_type(builtins, sign, width), count(builtins, lanes))
        else {
            return false;
        };
        if !matches!(store.term(x), Some(Term::Integer(of, _)) if of == ty) {
            return false;
        }
        let Some((v, k)) = over else {
            return true;
        };
        let lane = matches!(
            store.term(k),
            Some(Term::Integer(of, bits)) if of == IntegerType::U64 && bits < u64::from(count)
        );
        if !lane {
            return false;
        }
        let Some(Term::Proj(target, 0, _)) = store.term(v) else {
            return false;
        };
        call = target;
    }
}

/// `FixedInteger(sign, width)` of two constructors of `Sign` and `Width`.
fn lane_type(builtins: &Builtins, sign: CtorId, width: CtorId) -> Option<IntegerType> {
    let sign = if builtins.ctor(Known::FixedIntegersSignUnsigned) == Some(sign) {
        Sign::Unsigned
    } else if builtins.ctor(Known::FixedIntegersSignSigned) == Some(sign) {
        Sign::Signed
    } else {
        return None;
    };
    let at = builtins
        .ctors(Known::WIDTHS)
        .iter()
        .position(|known| *known == Some(width))?;
    let width = *Width::ALL.get(at)?;
    Some(IntegerType { sign, width })
}

/// `count(lanes)` of a constructor of `Lanes`, `.X2` to `.X64`: 2 to 64,
/// each twice the one before.
fn count(builtins: &Builtins, lanes: CtorId) -> Option<u32> {
    let at = builtins
        .ctors(Known::LANES)
        .iter()
        .position(|known| *known == Some(lanes))?;
    u32::try_from(at).ok().map(|at| 2u32 << at)
}
