//! Whether a type has a size (`lang.md` 3.3): a field occupies a cell when
//! it is in the program and its type has a size (2.10). A token, a value of
//! a type of class `tracked`, has none.
//!
//! And how many bytes a closed type takes, at which alignment, by the
//! layouts of section 5: what `size(T)` and `align(T)` are to the
//! arithmetic of 3.1. From the same layouts, what `layout(T)` and
//! `rep(T, value)` of the prelude compute to in conversion: the layout of a
//! type as data, and a value seen through it (2.10, 3.5).

use lus_term::store::Terms;
use num_bigint::BigUint;

use lus_term::ids::{Class, CtorId, GlobalId, Ix, Lvl, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::{GlobalKind, Signature};
use lus_term::term::{Binder, SortClass, Term};

use crate::eval::{self, binders, eval, fresh, open, whnf};
use crate::matching::{self, Unified};
use crate::typing::{Context, Local};
use crate::value::Few;
use crate::value::few;
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why, class};

/// True when the type `ty`, under the locals of `cx`, has no byte: its
/// layout, read with the classes of those locals, is known and of size 0
/// (`lang.md` 3.3). A value of it holds no tag.
///
/// # Cost
///
/// One [`laid`] of `ty`. It reads the whole layout of the type, to the budget
/// of [`laid`], to find only whether its size is 0.
///
/// # Mirrors
///
/// `lus_core::layout::no_byte`, whether a type has no byte (`lang.md` 3.3).
///
/// # Called by
///
/// `crate::marks::Walk::count_match`.
pub fn no_byte<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<bool, Refusal> {
    Ok(laid(kernel, cx, ty)?.is_some_and(|laid| laid.numbers().size == BigUint::ZERO))
}

/// True when a field or a binder of type `ty`, with `written` at the head of
/// its type, is not in the program that runs: it is held at `ghost` or
/// `tracked` (`lang.md` 1.1).
///
/// # Cost
///
/// One [`crate::class::counting`], which reads the class of the type.
///
/// # Mirrors
///
/// `lus_core::check::nosize::is_runtime`, whether a field is there at runtime:
/// held at zero, or tracked, is not (`lang.md` 1.3, rule 2).
///
/// # Called by
///
/// `crate::arith::open_goal`, [`crate::cells::in_hand`],
/// `crate::cells::given_values`, `crate::matching::bind_fields`,
/// [`record_layout`].
pub fn is_erased<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    binder: &Binder,
    ty: &Value,
) -> Result<bool, Refusal> {
    Ok(matches!(
        class::counting(kernel, cx, binder.written, ty)?,
        Class::Zero | Class::Tracked
    ))
}

/// True when `ty` is a `type` of several constructors that needs no tag
/// (`lang.md` 3.3): no two of their result types unify, so its bytes tell
/// no constructor (section 5).
///
/// # Cost
///
/// One [`whnf`] of `ty` and one [`constructors`], then [`may_unify`] for each
/// pair of constructors until one pair unifies. A type that needs no tag costs
/// every pair: for `c` constructors, `c(c - 1) / 2` unifications, each of the
/// cost given at [`may_unify`].
///
/// # Mirrors
///
/// `lus_core::class::needs_tag`, whether a type of several constructors needs
/// a tag: this is true when the core says it does not (`lang.md` 3.3).
///
/// # Called by
///
/// `crate::marks::Walk::count_match`.
pub fn untagged<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    ty: &Value,
) -> Result<bool, Refusal> {
    let ty = whnf(kernel, ty)?;
    let ValueKind::TypeCon(id, args, ..) = ty.kind() else {
        return Ok(false);
    };
    let Some((params, ctors)) = constructors(kernel, *id, args)? else {
        return Ok(false);
    };
    if ctors.len() < 2 {
        return Ok(false);
    }
    for (at, &first) in ctors.iter().enumerate() {
        for &second in ctors.iter().skip(at + 1) {
            if may_unify(kernel, depth, &params, first, second)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Whether the result types of two constructors unify, as `lang.md` 2.6 asks
/// it, with the fields of both as the only variables. An equation left open
/// counts as "may unify".
///
/// # Cost
///
/// One [`unified`].
///
/// # Mirrors
///
/// `lus_core::class::Walk::may_unify`, whether the result indices of two
/// constructors unify, as `lang.md` 2.6 asks. The core reads equality on
/// constructors, numbers and variables only, and leaves any other equation
/// open. This one takes the weak head normal form of each side and converts, so
/// a side that computes to a constructor can clash here and stay open there.
///
/// # Called by
///
/// [`untagged`], `crate::class::Walk::needs_tag`.
pub(crate) fn may_unify<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    params: &[Value],
    first: CtorId,
    second: CtorId,
) -> Result<bool, Refusal> {
    Ok(matches!(
        unified(kernel, depth, params, first, second)?.0,
        Unified::Solved(_)
    ))
}

/// The unification of the result types of two constructors, as `lang.md` 2.6
/// asks it, with the fields of both as the only variables, and the levels the
/// fields stand at: from the first to before the second.
///
/// # Cost
///
/// Two [`ctor_fields`], which copy the fields of each constructor, one
/// [`crate::matching::result_indices`] for each of the two, and one
/// [`crate::matching::unify`] of one equation for each result index.
/// Unification substitutes the solution so far into both sides of each
/// equation, takes the weak head normal form of each side and converts them, so
/// it walks the whole value of each index once for each equation before it. The
/// number of its steps is bounded by `MAX_STEPS`, past which it refuses with
/// [`Why::Limit`].
///
/// # Invariants
///
/// Takes fresh placeholders for the fields of both constructors, which no other
/// value names.
///
/// # Called by
///
/// [`may_unify`], [`meeting`].
fn unified<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    params: &[Value],
    first: CtorId,
    second: CtorId,
) -> Result<(Unified, Lvl, Lvl), Refusal> {
    let one = ctor_fields(kernel, first)?.len();
    let two = ctor_fields(kernel, second)?.len();
    let total = u32::try_from(one + two).unwrap_or(u32::MAX);
    let start = eval::placeholders(kernel, total, Origin::CHECKER)?;
    let vars = fresh(start, one + two);
    let (first_fields, second_fields) = vars.split_at(one);
    // Two constructors of one former at one set of parameters are compared at
    // one instance of it, the one a value with none stands at (`lang.md` 1.4).
    let former = kernel
        .signature
        .ctor(first)
        .map(|decl| decl.type_con)
        .ok_or_else(|| kernel.refuse(Origin::CHECKER, Why::Malformed))?;
    let instance = eval::former_standing(kernel, former, &None);
    let left = matching::result_indices(kernel, first, &instance, params, first_fields)?;
    let right = matching::result_indices(kernel, second, &instance, params, second_fields)?;
    if left.len() != right.len() {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    }
    let end = Lvl(start.0.saturating_add(total));
    let solvable = |lvl: Lvl| lvl.0 >= start.0 && lvl.0 < end.0;
    let equations = left.into_iter().zip(right).collect();
    let found = matching::unify(kernel, depth, equations, &solvable)?;
    Ok((found, start, end))
}

/// The fields of a constructor.
///
/// # Cost
///
/// Copies the list of fields: linear in their number.
///
/// # Called by
///
/// [`unified`], [`ctor_types`], [`built`], `crate::cells::named_at`.
pub(crate) fn ctor_fields<S: Terms>(
    kernel: &Kernel<'_, S>,
    ctor: CtorId,
) -> Result<Vec<Binder>, Refusal> {
    let store = kernel.store;
    let found = kernel
        .signature
        .ctor(ctor)
        .and_then(|decl| store.telescope(decl.own_fields));
    match found {
        Some(list) => Ok(list.to_vec()),
        None => Err(kernel.refuse(Origin::CHECKER, Why::Malformed)),
    }
}

// ---- the layout of a type --------------------------------------------------------

/// The bytes a type takes and the alignment of its address, by the layouts
/// of `lang.md` section 5.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Layout {
    /// The size in bytes, padding included: `size(T)`.
    pub size: BigUint,
    /// The alignment in bytes: `align(T)`.
    pub align: BigUint,
}

impl Layout {
    fn of(size: u32, align: u32) -> Layout {
        Layout {
            size: BigUint::from(size),
            align: BigUint::from(align),
        }
    }
}

/// What the bits of a scalar are, as `Scalar` of the prelude names them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scalar {
    /// An integer, signed when it says so.
    Number(bool),
    /// A byte.
    Byte,
    /// The address of a cell, a `Pointer`.
    Address,
    /// The address of the block of a thread, a `Thread`. It is written as an
    /// address.
    Handle,
    /// The address of a function that runs.
    Code,
}

/// The layout of a type with every number of it known, as `Layout` of the
/// prelude writes it (`lang.md` 2.10, section 5).
#[derive(Clone, Debug)]
pub enum Laid {
    /// A scalar, with its size and its alignment.
    Scalar(Scalar, Layout),
    /// `n` elements side by side.
    Array(Box<Laid>, BigUint),
    /// A layout at alignment 1.
    Unaligned(Box<Laid>),
    /// A record: each field in the order it is declared, at its offset with
    /// its layout, or `None` where it has no bytes.
    Record(Vec<Option<(BigUint, Laid)>>, Layout),
    /// The tag shape (`lang.md` section 5): the number of the constructor
    /// in the `tag` bytes at offset 0, and the record of each constructor,
    /// in the order they are declared, at `start`.
    Tagged {
        ctors: Vec<Laid>,
        tag: u32,
        start: BigUint,
        numbers: Layout,
    },
    /// Each constructor as a record at offset 0.
    Untagged(Vec<Laid>, Layout),
    /// A field of a record of an unsigned integer type that the proofs of
    /// its record bound (`lang.md` section 5): the layout of the integer,
    /// which holds `lo ..= hi` only.
    Bounded {
        scalar: Box<Laid>,
        lo: BigUint,
        hi: BigUint,
    },
    /// The niche shape (`lang.md` section 5): the record of each
    /// constructor, in the order they are declared, at offset 0. The
    /// constructor at `held` is its record. The `j`-th other is the number
    /// `low + j` in the `width` bytes at `at`, and takes no byte else.
    Niche {
        ctors: Vec<Laid>,
        held: usize,
        at: BigUint,
        width: u32,
        low: BigUint,
        numbers: Layout,
    },
}

/// The niche of a layout (`lang.md` section 5): the scalar of `width` bytes
/// at offset `at`, and the range `lo ..= hi` of its valid values, which may
/// wrap past `2^(8 width) - 1` to 0. Every other value is left out.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Niche {
    /// The offset of the scalar in the layout.
    pub at: BigUint,
    /// The bytes of the scalar.
    pub width: u32,
    /// The lowest valid value, where the range starts.
    pub lo: BigUint,
    /// The highest valid value, where the range ends.
    pub hi: BigUint,
}

impl Niche {
    /// `2^(8 width)`, the count of the values of the scalar.
    fn values(&self) -> BigUint {
        BigUint::from(1u32) << (8 * self.width)
    }

    /// How many values it leaves out: those of the scalar less the valid
    /// ones, counted from `lo` up to `hi`, past the top and from 0 where
    /// the range wraps.
    pub fn left_out(&self) -> BigUint {
        let all = self.values();
        let valid = (&self.hi + &all - &self.lo) % &all + 1u32;
        all - valid
    }

    /// The first of `count` values just below `lo`, counting down and
    /// wrapping: the values taken are it and the `count - 1` above it, and
    /// the scalar then holds it up to `hi` (`lang.md` section 5).
    fn low(&self, count: &BigUint) -> BigUint {
        let all = self.values();
        (&self.lo + &all - count % &all) % &all
    }
}

/// The niche of the layout `laid` (`lang.md` section 5). An address of a
/// `Pointer` or of a `Thread` is never 0. The tag of the tag shape holds no
/// number past the last constructor. The scalar of the niche shape holds the
/// values it took and those it held. An integer that the proofs of its
/// record bound holds what they leave ([`proven`]). A record has the niche
/// of its field that leaves the most values out, the first of those that
/// leave as many, and an `Unaligned` that of what it holds. Any other
/// integer, a byte, a code address, an array and a type that needs no tag
/// have none.
///
/// # Cost
///
/// A walk down the fields of records, through `Unaligned` and into the
/// record `held` of the niche shape, once each, with one comparison of
/// numbers for each field that has a niche: linear in the fields of the
/// records nested in it.
///
/// # Mirrors
///
/// `lus_core::layout::Laid::free`, the niche of a layout (`lang.md` section
/// 5).
///
/// # Called by
///
/// [`niche_shape`], and itself.
pub fn niche(laid: &Laid) -> Option<Niche> {
    match laid {
        Laid::Scalar(Scalar::Address | Scalar::Handle, numbers) => {
            let width = u32::try_from(&numbers.size).ok()?;
            let top = (BigUint::from(1u32) << (8 * width)) - 1u32;
            Some(Niche {
                at: BigUint::ZERO,
                width,
                lo: BigUint::from(1u32),
                hi: top,
            })
        }
        Laid::Scalar(..) | Laid::Array(..) | Laid::Untagged(..) => None,
        Laid::Bounded { scalar, lo, hi } => Some(Niche {
            at: BigUint::ZERO,
            width: u32::try_from(&scalar.numbers().size).ok()?,
            lo: lo.clone(),
            hi: hi.clone(),
        }),
        Laid::Unaligned(inner) => niche(inner),
        Laid::Record(fields, _) => {
            let mut best: Option<Niche> = None;
            for (offset, field) in fields.iter().flatten() {
                let Some(mut found) = niche(field) else {
                    continue;
                };
                found.at += offset;
                if best
                    .as_ref()
                    .is_none_or(|best| found.left_out() > best.left_out())
                {
                    best = Some(found);
                }
            }
            best
        }
        Laid::Tagged { ctors, tag, .. } => Some(Niche {
            at: BigUint::ZERO,
            width: *tag,
            lo: BigUint::ZERO,
            hi: BigUint::from(ctors.len().checked_sub(1)?),
        }),
        Laid::Niche {
            ctors,
            held,
            at,
            low,
            ..
        } => {
            let mut found = niche(ctors.get(*held)?)?;
            found.at = at.clone();
            found.lo = low.clone();
            Some(found)
        }
    }
}

impl Laid {
    /// Its size and its alignment.
    ///
    /// # Cost
    ///
    /// Copies the pair of a scalar, a record or a tagged type. An array
    /// multiplies the numbers of its element by its count, and an `Unaligned`
    /// takes the size of what it holds, so the walk goes down a chain of arrays
    /// and `Unaligned` only, as deep as it is nested, and never into the fields
    /// of a record.
    ///
    /// # Mirrors
    ///
    /// `lus_core::layout::Laid::size` and `lus_core::layout::Laid::align`,
    /// the size and the alignment of a layout (`lang.md` section 5).
    ///
    /// # Called by
    ///
    /// [`no_byte`], [`record_layout`], [`several`], [`built_alone`].
    pub fn numbers(&self) -> Layout {
        match self {
            Laid::Scalar(_, numbers)
            | Laid::Record(_, numbers)
            | Laid::Tagged { numbers, .. }
            | Laid::Untagged(_, numbers)
            | Laid::Niche { numbers, .. } => numbers.clone(),
            Laid::Array(element, count) => {
                let one = element.numbers();
                Layout {
                    size: one.size * count,
                    align: one.align,
                }
            }
            Laid::Unaligned(inner) => Layout {
                size: inner.numbers().size,
                align: BigUint::from(1u32),
            },
            Laid::Bounded { scalar, .. } => scalar.numbers(),
        }
    }

    /// A type with no bytes: a record of no field.
    fn nothing() -> Laid {
        Laid::Record(Vec::new(), Layout::of(0, 1))
    }

    /// A type of class `ghost` or `tracked`: no bytes, as a record whose one
    /// field has none, so that its layout is not whole (`lang.md` 3.5,
    /// section 5).
    fn erased() -> Laid {
        Laid::Record(vec![None], Layout::of(0, 1))
    }
}

/// How many bytes a word is: an address is a number below `power_of_two(64)`
/// (`lang.md` 2.10).
const WORD: u32 = 8;

/// How deep a layout is read through the fields of records and the elements
/// of arrays, and how many types one reading visits. A record that holds
/// itself has no layout (`lang.md` section 5), and the reading of one stops
/// here.
const LAYOUT_DEPTH: u32 = 64;
const LAYOUT_TYPES: u32 = 4096;

/// The declared types whose layout section 5 states (`lang.md` 2.2). Every
/// other declared type has no bytes: a declaration of one of class `free` or
/// `linear` is refused (LUS6009, [`check_table`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Declared {
    Integer,
    Float,
    Vector,
    Byte,
    Ref,
    Array,
    Unaligned,
    Thread,
    /// The bytes of a string, which have no size of their own and are held
    /// behind a `Pointer`.
    Str,
}

fn declared(signature: &Signature, id: GlobalId) -> Option<Declared> {
    let builtins = signature.builtins();
    [
        (
            builtins.global(Known::FixedIntegersFixedInteger),
            Declared::Integer,
        ),
        (builtins.global(Known::FloatsFloat), Declared::Float),
        (builtins.global(Known::SimdVector), Declared::Vector),
        (builtins.global(Known::PreludeByte), Declared::Byte),
        (builtins.global(Known::MemoryPointer), Declared::Ref),
        (builtins.global(Known::PreludeArray), Declared::Array),
        (builtins.global(Known::BytesUnaligned), Declared::Unaligned),
        (builtins.global(Known::ThreadsThread), Declared::Thread),
        (builtins.global(Known::EffectsText), Declared::Str),
    ]
    .into_iter()
    .find(|(known, _)| *known == Some(id))
    .map(|(_, declared)| declared)
}

/// True when section 5 states the layout of the declared type `id`: a
/// declaration of class `free` or `linear` is one of these or is refused.
///
/// # Mirrors
///
/// `lus_core::layout::declared`, whether section 5 states the layout of a
/// declared type (`lang.md` 2.2).
pub fn laid_out(signature: &Signature, id: GlobalId) -> bool {
    declared(signature, id).is_some()
}

/// How many binders deep the type of a declared former is read.
const DECLARED_DEPTH: usize = 256;

/// Refuses the global `id` when it is a declared type or former of class
/// `free` or `linear` whose layout section 5 does not state (LUS6009, `lang.md` 2.2):
/// a value of it would be in the program with bytes nobody knows. The class
/// is the sort its type gives, under every binder of a former.
///
/// # Cost
///
/// Evaluates the declared type of `id` once. Then it goes under the binders of
/// that type, one [`crate::eval::binder_count`], one [`crate::eval::open`] and
/// one [`whnf`] for each list of binders, at most `DECLARED_DEPTH` lists, 256,
/// past which it refuses with [`Why::Limit`]. A declaration that is not an
/// extern, or is in the table, costs nothing more.
///
/// # Called by
///
/// [`crate::check_rest`].
pub fn check_table<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.global(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if decl.kind != GlobalKind::Extern || declared(kernel.signature, id).is_some() {
        return Ok(());
    }
    let ty = decl.ty;
    let written = eval(kernel, &Env::new(), ty)?;
    let mut at = whnf(kernel, &written)?;
    let mut depth = 0usize;
    for _ in 0..DECLARED_DEPTH {
        match at.kind() {
            ValueKind::Pi(telescope, closure, _) => {
                let count = eval::binder_count(kernel, telescope, Origin::CHECKER)?;
                let level = Lvl(u32::try_from(depth).unwrap_or(u32::MAX));
                let vars = fresh(level, count);
                depth = depth.saturating_add(count);
                let result = open(kernel, closure, &vars, Origin::CHECKER)?;
                at = whnf(kernel, &result)?;
            }
            ValueKind::Sort(_, SortClass::Many | SortClass::One) => {
                return Err(kernel.refuse_at(ty, Why::Table));
            }
            _ => return Ok(()),
        }
    }
    Err(kernel.refuse_at(ty, Why::Limit))
}

/// `layout(ty)` as conversion computes it (`lang.md` 2.10): the value of
/// `Layout` that section 5 gives the type, or `None` where the call is stuck.
/// It is computed one former at a time. An array and an `Unaligned` give the
/// layout of what they hold as a call of `layout`, whatever it is; a `Pointer`, a
/// `Thread`, a byte, an integer of a closed sign and width and a function
/// that runs are one scalar whatever their arguments. A record is laid out
/// where the layout of each of its fields is known, and a `type` of several
/// constructors where its parameters name no variable too. Conversion knows
/// no context, so the fields are read under no local, and a field whose
/// layout reads a variable is stuck.
///
/// A declared type that is asked inside its own layout holds itself, and
/// has none.
///
/// # Cost
///
/// One [`whnf`] of `ty`. An array and an `Unaligned` give a call of `layout` on
/// what they hold, in constant time. Any other type costs one [`closed_laid`],
/// to its budget, and then one pass over the layout it found to write it as a
/// value.
///
/// # Mirrors
///
/// `lus_core::layout::value`, the layout of a type as conversion computes it
/// (`lang.md` 2.10).
///
/// # Called by
///
/// `crate::eval::layout_rule`.
pub(crate) fn layout_value<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<Value>, Refusal> {
    let Some(writer) = Writer::new(kernel) else {
        return Ok(None);
    };
    let ty = whnf(kernel, ty)?;
    let call = |of: &Value| writer.call(of);
    match ty.kind() {
        ValueKind::Array(elem, len) => return Ok(Some(writer.array(call(elem), len.clone()))),
        ValueKind::Global(id, spine, ..) => {
            let args: &[Value] = match spine.as_slice() {
                [] => &[],
                [Elim::App(args)] => args,
                _ => return Ok(None),
            };
            match (declared(kernel.signature, *id), args) {
                (Some(Declared::Array), [elem, len]) => {
                    return Ok(Some(writer.array(call(elem), len.clone())));
                }
                (Some(Declared::Unaligned), [of]) => return Ok(Some(writer.unaligned(call(of)))),
                _ => {}
            }
        }
        _ => {}
    }
    Ok(closed_laid(kernel, &ty)?.map(|laid| writer.write(&laid)))
}

/// `rep(ty, value)` as conversion computes it (`lang.md` 2.10): `value`
/// seen through the layout of `ty`, or `None` where the call is stuck. An
/// array gives `rep_cells` of its cells, and an `Unaligned` what `pack` was
/// given. A scalar gives its bytes, as [`scalar_rep`] writes them. A record
/// gives the chain of `rep` of each
/// of its fields in the program, read by projection, so it computes on a
/// value that is not written. A type of several constructors computes on a
/// constructor alone: which one it is, and its record.
///
/// # Cost
///
/// One [`whnf`] of `ty`. An array and an `Unaligned` are constant time. Any
/// other type costs one [`closed_laid`], to its budget, and one [`fields_of`],
/// which evaluates the type of each field and projects each field of the value:
/// linear in the fields. A type of several constructors also wraps the record
/// once for each constructor before the one chosen, and each wrapper writes the
/// layouts of the constructors after it, so it is quadratic in the number of
/// constructors.
///
/// # Mirrors
///
/// `lus_core::layout::rep`, a value seen through the layout of its type, as
/// conversion computes it (`lang.md` 2.10).
///
/// # Called by
///
/// `crate::eval::layout_rule`.
pub(crate) fn rep_value<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    let (Some(writer), Some(rep)) = (Writer::new(kernel), Reps::new(kernel)) else {
        return Ok(None);
    };
    let ty = whnf(kernel, ty)?;
    let cells = |elem: &Value| Reps::call(rep.cells, vec![elem.clone(), value.clone()]);
    if let ValueKind::Array(elem, _) = ty.kind() {
        return Ok(Some(cells(elem)));
    }
    if let ValueKind::Global(id, spine, ..) = ty.kind()
        && let [Elim::App(args)] = spine.as_slice()
    {
        let pack = kernel.signature.builtins().global(Known::BytesPack);
        match (declared(kernel.signature, *id), args.as_slice()) {
            (Some(Declared::Array), [elem, _]) => return Ok(Some(cells(elem))),
            (Some(Declared::Unaligned), [of]) => {
                let packed = eval::whnf_to(kernel, value, &[pack])?;
                return Ok(match packed.kind() {
                    ValueKind::Global(id, spine, ..) if Some(*id) == pack => match spine.as_slice()
                    {
                        [Elim::App(given)] => given
                            .get(1)
                            .map(|item| Reps::call(rep.rep, vec![of.clone(), item.clone()])),
                        _ => None,
                    },
                    _ => None,
                });
            }
            _ => {}
        }
    }
    let Some(laid) = closed_laid(kernel, &ty)? else {
        return Ok(None);
    };
    let several = !matches!(laid, Laid::Record(..));
    if let Laid::Scalar(_, numbers) = &laid {
        if let Some(view) = vector_rep(kernel, &ty, value, &numbers.size)? {
            return Ok(Some(view));
        }
        return Ok(scalar_rep(kernel, &ty, value));
    }
    let Some((at, types, values)) = fields_of(kernel, &ty, value, several)? else {
        return Ok(None);
    };
    let record = |laid: Option<&Laid>| match laid {
        Some(Laid::Record(fields, _)) => Some(rep.record(fields, &types, &values)),
        _ => None,
    };
    match &laid {
        Laid::Record(..) => Ok(record(Some(&laid))),
        // The tag shape, the niche shape and a type that needs no tag are
        // seen alike (`lang.md` 2.10).
        Laid::Tagged { ctors: records, .. }
        | Laid::Niche { ctors: records, .. }
        | Laid::Untagged(records, ..) => {
            let Some(mut chosen) = record(records.get(at)) else {
                return Ok(None);
            };
            // `.Error` past each constructor before it, then `.Ok`, but at
            // the last, whose record stands alone.
            for from in (0..=at).rev() {
                if from + 1 == records.len() {
                    continue;
                }
                let Some(one) = records.get(from) else {
                    return Ok(None);
                };
                let rest = writer.choices(records.get(from + 1..).unwrap_or(&[]));
                let side = rep.results[usize::from(from != at)];
                let types = vec![rep.of(&writer.write(one)), rep.of(&rest)];
                chosen = rep.ctor(side, [types, vec![chosen]].concat());
            }
            Ok(Some(chosen))
        }
        _ => Ok(None),
    }
}

/// The place of a constructor, the types of its fields and the fields.
type Fields = (usize, Vec<Value>, Vec<Value>);

/// The fields of `value`, of the type `ty`, each with its type read under
/// the fields before it, and the place of its constructor. Of a type of
/// `several` constructors, the value must be one; of a record, each field
/// is its projection.
pub(crate) fn fields_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    value: &Value,
    several: bool,
) -> Result<Option<Fields>, Refusal> {
    let (env, list, telescope, at, values) = match ty.kind() {
        ValueKind::TupleTy(telescope, _) if !several => {
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            (Env::new(), list, Some(telescope.clone()), 0, None)
        }
        ValueKind::TypeCon(id, args, ..) => {
            let Some((params, ctors)) = constructors(kernel, *id, args)? else {
                return Ok(None);
            };
            let (at, values) = match several {
                true => {
                    let written = whnf(kernel, value)?;
                    let ValueKind::Ctor(ctor, values, ..) = written.kind() else {
                        return Ok(None);
                    };
                    let at = ctors.iter().position(|known| known == ctor);
                    let values = values.get(params.len()..).unwrap_or(&[]).to_vec();
                    (at, Some(values))
                }
                false => (Some(0).filter(|_| ctors.len() == 1), None),
            };
            let (Some(at), Some(&ctor)) = (at, at.and_then(|at| ctors.get(at))) else {
                return Ok(None);
            };
            (
                Env::new().extend(&params),
                ctor_fields(kernel, ctor)?,
                None,
                at,
                values,
            )
        }
        _ => return Ok(None),
    };
    let mut types = Vec::with_capacity(list.len());
    let mut before = Vec::with_capacity(list.len());
    for (number, binder) in list.iter().enumerate() {
        types.push(match &telescope {
            Some(telescope) => eval::binder_type(kernel, telescope, binder, &before)?,
            None => eval(kernel, &env.extend(&before), binder.ty)?,
        });
        before.push(match &values {
            Some(values) => match values.get(number) {
                Some(field) => field.clone(),
                None => return Ok(None),
            },
            None => {
                let number = u32::try_from(number).unwrap_or(u32::MAX);
                eval::project(kernel, value, number, Origin::CHECKER)?
            }
        });
    }
    Ok(Some((at, types, before)))
}

/// A vector seen through its layout (`lang.md` 2.10): the `size` bytes of
/// the number of its lanes, `digits(vector_bits(v, count(lanes)), size)`,
/// lane 0 the lowest. `None` for any other scalar.
fn vector_rep<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    value: &Value,
    size: &BigUint,
) -> Result<Option<Value>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let ValueKind::Global(id, spine, ..) = ty.kind() else {
        return Ok(None);
    };
    let (Some(Declared::Vector), [Elim::App(args)]) =
        (declared(kernel.signature, *id), spine.as_slice())
    else {
        return Ok(None);
    };
    let [sign, width, lanes] = args.as_slice() else {
        return Ok(None);
    };
    let Some(count) = lane_count(kernel, lanes)? else {
        return Ok(None);
    };
    let (Some(digits), Some(vector_bits)) = (
        builtins.global(Known::BytesDigits),
        builtins.global(Known::SimdVectorBits),
    ) else {
        return Ok(None);
    };
    let nat = |n: BigUint| Value::new(ValueKind::Nat(n));
    let bits = Reps::call(
        vector_bits,
        vec![
            sign.clone(),
            width.clone(),
            lanes.clone(),
            value.clone(),
            nat(BigUint::from(count)),
        ],
    );
    Ok(Some(Reps::call(digits, vec![bits, nat(size.clone())])))
}

/// `count(lanes)` of `simd.lus` where `lanes` computes to one of the
/// constructors of `Lanes`, `.X2` to `.X64`: 2 to 64, each twice the one
/// before.
///
/// # Cost
///
/// One [`whnf`] of `lanes`, then a look at each of the six constructors.
pub fn lane_count<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    lanes: &Value,
) -> Result<Option<u32>, Refusal> {
    let lanes = whnf(kernel, lanes)?;
    let ValueKind::Ctor(ctor, ..) = lanes.kind() else {
        return Ok(None);
    };
    let at = kernel
        .signature
        .builtins()
        .ctors(Known::LANES)
        .iter()
        .position(|known| *known == Some(*ctor));
    Ok(at
        .and_then(|at| u32::try_from(at).ok())
        .map(|at| 2u32 << at))
}

/// A scalar seen through its layout (`lang.md` 2.10): an integer is
/// `fixed_integer_bytes` of it, a float `digits` of its bits, a `Byte` the list
/// of that one byte, and an address
/// `at: Pointer(T)` is `address_rep(T, at)`, its number, the size of a cell of
/// `T` and its pieces. No rule gives the view of another scalar.
fn scalar_rep<S: Terms>(kernel: &Kernel<'_, S>, ty: &Value, value: &Value) -> Option<Value> {
    let builtins = kernel.signature.builtins();
    let ValueKind::Global(id, spine, ..) = ty.kind() else {
        return None;
    };
    let args = match spine.as_slice() {
        [] => &[][..],
        [Elim::App(args)] => args.as_slice(),
        _ => return None,
    };
    match (declared(kernel.signature, *id), args) {
        (Some(Declared::Integer), [sign, width]) => Some(Reps::call(
            builtins.global(Known::BytesFixedIntegerBytes)?,
            vec![sign.clone(), width.clone(), value.clone()],
        )),
        // A float is seen as the first bytes of its bits, four or eight.
        (Some(Declared::Float), [precision]) => {
            let ValueKind::Ctor(ctor, ..) = precision.kind() else {
                return None;
            };
            let at = builtins
                .ctors(Known::PRECISIONS)
                .iter()
                .position(|known| *known == Some(*ctor))?;
            let count = Value::new(ValueKind::Nat(BigUint::from(4u32 << at)));
            let bits = Reps::call(
                builtins.global(Known::FloatsBitsOf)?,
                vec![precision.clone(), value.clone()],
            );
            Some(Reps::call(
                builtins.global(Known::BytesDigits)?,
                vec![bits, count],
            ))
        }
        (Some(Declared::Byte), []) => {
            let byte = Value::new(ValueKind::Global(
                builtins.global(Known::PreludeByte)?,
                Few::new(),
                None,
            ));
            let nil = Value::new(ValueKind::ctor(
                builtins.ctor(Known::PreludeListNil)?,
                few![byte.clone()],
            ));
            Some(Value::new(ValueKind::ctor(
                builtins.ctor(Known::PreludeListPrepend)?,
                few![byte, value.clone(), nil],
            )))
        }
        (Some(Declared::Ref), [target]) => Some(Reps::call(
            builtins.global(Known::BytesAddressRep)?,
            vec![target.clone(), value.clone()],
        )),
        _ => None,
    }
}

/// What writes a value seen through a layout: the names of the prelude it is
/// written with.
struct Reps {
    rep: GlobalId,
    rep_type: GlobalId,
    cells: GlobalId,
    unit: CtorId,
    results: [CtorId; 2],
}

impl Reps {
    fn new<S: Terms>(kernel: &Kernel<'_, S>) -> Option<Reps> {
        let builtins = kernel.signature.builtins();
        let [ok, error] = builtins.ctors(Known::RESULTS);
        Some(Reps {
            rep: builtins.global(Known::PreludeRepOf)?,
            rep_type: builtins.global(Known::PreludeRep)?,
            cells: builtins.global(Known::PreludeRepCells)?,
            unit: builtins.ctor(Known::PreludeUnitUnit)?,
            results: [ok?, error?],
        })
    }

    fn call(id: GlobalId, args: Vec<Value>) -> Value {
        Value::new(ValueKind::Global(id, few![Elim::App(args.into())], None))
    }

    fn ctor(&self, ctor: CtorId, args: Vec<Value>) -> Value {
        Value::new(ValueKind::ctor(ctor, args.into()))
    }

    /// `Rep(layout)`, the type of a value seen through `layout`.
    fn of(&self, layout: &Value) -> Value {
        Reps::call(self.rep_type, vec![layout.clone()])
    }

    /// The chain of `rep` of each field in the program at its type, to
    /// `.Unit`.
    fn record(
        &self,
        fields: &[Option<(BigUint, Laid)>],
        types: &[Value],
        values: &[Value],
    ) -> Value {
        let mut chain = self.ctor(self.unit, Vec::new());
        for ((field, ty), value) in fields.iter().zip(types).zip(values).rev() {
            if field.is_some() {
                let here = Reps::call(self.rep, vec![ty.clone(), value.clone()]);
                chain = Value::new(ValueKind::Tuple(few![here, chain]));
            }
        }
        chain
    }
}

/// The layout of the type `ty`, as `layout` computes it whole: `None` where
/// the call is stuck, or at a type that has no layout. Its fields are read
/// under no local. What the backend compares its own layouts with
/// (`lang.md` section 5).
///
/// # Cost
///
/// One [`whnf`] of `ty`, then one [`lay`] with a budget of its own: at most
/// `LAYOUT_TYPES`, 4096, types read, to a depth of `LAYOUT_DEPTH`, 64. Past
/// either it gives `None`. Each type read costs one [`whnf`] and one class,
/// [`crate::class::class_of`]. A record costs one [`crate::class::counting`]
/// for each field. A type of several constructors costs one [`decided`], which
/// unifies every pair of constructors, so it is quadratic in the constructors.
/// The budget is for the call: a caller that asks of many types pays it for
/// each.
///
/// # Invariants
///
/// Leaves `kernel.sizing` as it was, on a refusal as well. A type that is
/// asked again inside its own layout holds itself, and has none.
///
/// # Mirrors
///
/// `lus_core::layout::closed_laid`, the layout of a type with every number
/// known, under no local (`lang.md` section 5). The core stops at the depth it
/// allows a term and has no count of types read.
///
/// # Called by
///
/// [`layout_value`], [`rep_value`], [`crate::layouts`],
/// `crate::arith::Translation::size`.
pub fn closed_laid<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<Laid>, Refusal> {
    let ty = whnf(kernel, ty)?;
    let former = match ty.kind() {
        ValueKind::TypeCon(id, ..) => Some(*id),
        _ => None,
    };
    if let Some(id) = former {
        if kernel.sizing.contains(&id) {
            return Ok(None);
        }
        kernel.sizing.push(id);
    }
    let mut left = LAYOUT_TYPES;
    let found = lay(kernel, &Context::new(), &ty, LAYOUT_DEPTH, &mut left);
    if former.is_some() {
        kernel.sizing.pop();
    }
    found
}

/// The layout of the type `ty` under the locals of `cx`, by the rules of
/// `lang.md` section 5, with every number of it known: `None` where it has
/// none, or where a number of it is not known.
///
/// # Cost
///
/// One [`lay`] with a budget of its own: at most 4096 types read, to a depth of
/// 64. Each type read costs what [`closed_laid`] says. Nothing is kept: the
/// same type asked twice is read twice.
///
/// # Mirrors
///
/// `lus_core::layout::laid`, the layout of a type with every number known
/// (`lang.md` section 5).
///
/// # Called by
///
/// [`no_byte`].
pub fn laid<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<Option<Laid>, Refusal> {
    let mut left = LAYOUT_TYPES;
    lay(kernel, cx, ty, LAYOUT_DEPTH, &mut left)
}

/// The layout of the type `ty` under the locals of `cx`, by the rules of
/// `lang.md` section 5. `None` where it has none, or where a number of it is
/// not known.
fn lay<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    depth: u32,
    left: &mut u32,
) -> Result<Option<Laid>, Refusal> {
    if depth == 0 || *left == 0 {
        return Ok(None);
    }
    *left -= 1;
    let depth = depth - 1;
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let ty = whnf(kernel, ty)?;
    match ty.kind() {
        ValueKind::Array(elem, len) => array_layout(kernel, cx, elem, len, depth, left),
        // A type variable of a sort of class `ghost` or `tracked` holds types
        // that have no byte (`lang.md` 3.3, section 5).
        ValueKind::Var(..) => Ok(match in_program(kernel, cx, &ty)? {
            Some(false) => Some(Laid::erased()),
            _ => None,
        }),
        ValueKind::Global(id, spine, ..) => {
            let args: &[Value] = match spine.as_slice() {
                [] => &[],
                [Elim::App(args)] => args,
                _ => return Ok(None),
            };
            let word = Laid::Scalar(Scalar::Address, Layout::of(WORD, WORD));
            match (declared(kernel.signature, *id), args) {
                (Some(Declared::Byte), []) => {
                    Ok(Some(Laid::Scalar(Scalar::Byte, Layout::of(1, 1))))
                }
                (Some(Declared::Integer), [sign, width]) => {
                    let (sign, width) = (whnf(kernel, sign)?, whnf(kernel, width)?);
                    let signed = match sign.kind() {
                        ValueKind::Ctor(ctor, ..)
                            if Some(*ctor) == builtins.ctor(Known::FixedIntegersSignSigned) =>
                        {
                            true
                        }
                        ValueKind::Ctor(ctor, ..)
                            if Some(*ctor) == builtins.ctor(Known::FixedIntegersSignUnsigned) =>
                        {
                            false
                        }
                        _ => return Ok(None),
                    };
                    let ValueKind::Ctor(ctor, ..) = width.kind() else {
                        return Ok(None);
                    };
                    let at = builtins
                        .ctors(Known::WIDTHS)
                        .iter()
                        .position(|known| *known == Some(*ctor));
                    Ok(at.and_then(|at| u32::try_from(at).ok()).map(|at| {
                        Laid::Scalar(Scalar::Number(signed), Layout::of(1 << at, 1 << at))
                    }))
                }
                // A float is a number of its bits, unsigned, of four bytes
                // or eight at the alignment of its size.
                (Some(Declared::Float), [precision]) => {
                    let precision = whnf(kernel, precision)?;
                    let ValueKind::Ctor(ctor, ..) = precision.kind() else {
                        return Ok(None);
                    };
                    let at = builtins
                        .ctors(Known::PRECISIONS)
                        .iter()
                        .position(|known| *known == Some(*ctor));
                    Ok(at.and_then(|at| u32::try_from(at).ok()).map(|at| {
                        let bytes = 4 << at;
                        Laid::Scalar(Scalar::Number(false), Layout::of(bytes, bytes))
                    }))
                }
                // A vector is one number of `count(lanes)` lanes of the
                // width, unsigned whatever the sign, at the alignment of its
                // size but never past 16 bytes, which `malloc` gives on both
                // targets (`lang.md` section 5).
                (Some(Declared::Vector), [_, width, lanes]) => {
                    let width = whnf(kernel, width)?;
                    let ValueKind::Ctor(ctor, ..) = width.kind() else {
                        return Ok(None);
                    };
                    let at = builtins
                        .ctors(Known::WIDTHS)
                        .iter()
                        .position(|known| *known == Some(*ctor));
                    let Some(bytes) = at.and_then(|at| u32::try_from(at).ok()).map(|at| 1 << at)
                    else {
                        return Ok(None);
                    };
                    Ok(lane_count(kernel, lanes)?.map(|count| {
                        let size = count * bytes;
                        Laid::Scalar(Scalar::Number(false), Layout::of(size, size.min(16)))
                    }))
                }
                (Some(Declared::Ref), [_]) => Ok(Some(word)),
                (Some(Declared::Thread), [_]) => {
                    Ok(Some(Laid::Scalar(Scalar::Handle, Layout::of(WORD, WORD))))
                }
                (Some(Declared::Array), [elem, len]) => {
                    array_layout(kernel, cx, elem, len, depth, left)
                }
                (Some(Declared::Unaligned), [of]) => {
                    Ok(lay(kernel, cx, of, depth, left)?
                        .map(|inner| Laid::Unaligned(Box::new(inner))))
                }
                // Every other declared type of class `ghost` or `tracked` has no
                // bytes; one of class `free` or `linear` has no layout, and its
                // declaration is refused. A definition that is stuck says
                // nothing.
                (None, _) => match kernel.signature.global(*id).map(|decl| decl.kind) {
                    Some(GlobalKind::Extern) => Ok(match in_program(kernel, cx, &ty)? {
                        Some(false) => Some(Laid::erased()),
                        _ => None,
                    }),
                    _ => Ok(None),
                },
                _ => Ok(None),
            }
        }
        // A type and a frame mark have no bytes.
        ValueKind::Sort(..) | ValueKind::Frame(_) => Ok(Some(Laid::erased())),
        // A function that runs is a code address, and an erased one is
        // nothing.
        ValueKind::Pi(..) => Ok(match in_program(kernel, cx, &ty)? {
            Some(true) => Some(Laid::Scalar(Scalar::Code, Layout::of(WORD, WORD))),
            Some(false) => Some(Laid::erased()),
            None => None,
        }),
        ValueKind::TupleTy(telescope, _) => {
            // A class not known may still leave the layout known: the
            // fields say it, each as section 5 lays it out.
            if in_program(kernel, cx, &ty)? == Some(false) {
                return Ok(Some(Laid::erased()));
            }
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            let fields = fresh(cx.depth(), list.len());
            let mut types = Vec::with_capacity(list.len());
            for (at, binder) in list.iter().enumerate() {
                let before = fields.get(..at).unwrap_or(&[]);
                types.push(eval::binder_type(kernel, telescope, binder, before)?);
            }
            // A tuple type is read by its fields, and proofs narrow none of
            // them: a structural type laid out by its proofs would take two
            // layouts at two terms conversion makes one (`lang.md` 5).
            record_layout(kernel, cx, &list, &types, false, depth, left)
        }
        ValueKind::TypeCon(id, args, ..) => {
            let Some((params, ctors)) = constructors(kernel, *id, args)? else {
                return Ok(None);
            };
            // A type of no constructor has no value, and no byte.
            if ctors.is_empty() {
                return Ok(Some(Laid::nothing()));
            }
            // `gate: K.Gate` at a variable `K` leaves the class of the type
            // not known and its layout known: such a field has no byte at
            // any `K` (`lang.md` section 5).
            if in_program(kernel, cx, &ty)? == Some(false) {
                return Ok(Some(Laid::erased()));
            }
            match ctors.as_slice() {
                [ctor] => {
                    let (list, types) = ctor_types(kernel, cx, &params, *ctor)?;
                    record_layout(kernel, cx, &list, &types, true, depth, left)
                }
                _ => {
                    let fixed = kernel.signature.type_con(*id).and_then(|decl| decl.tagged);
                    several(kernel, cx, &params, &ctors, fixed, depth, left)
                }
            }
        }
        _ => Ok(None),
    }
}

/// Whether a type is in the program: of class `free` or `linear`, where it has
/// bytes, or of class `ghost` or `tracked`, where it has none (`lang.md` 3.3,
/// section 5). `None` where its class is not known.
fn in_program<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<Option<bool>, Refusal> {
    Ok(match class::class_of(kernel, cx, ty)? {
        class::Class4::Many | class::Class4::One => Some(true),
        class::Class4::Zero | class::Class4::Tracked | class::Class4::Absent => Some(false),
        class::Class4::Unknown | class::Class4::Once => None,
    })
}

/// The parameters a type is applied to, and its constructors in the order
/// they are declared.
pub(crate) type Constructors = (Vec<Value>, Vec<CtorId>);

/// The parameters and the constructors of the type `id` applied to `arguments`.
/// `None` when the former is short of arguments.
///
/// # Cost
///
/// Copies the parameters and the constructor ids: linear in their number.
///
/// # Called by
///
/// [`untagged`], [`built_alone`], [`fields_of`], [`lay`],
/// `crate::cells::named_at`.
pub(crate) fn constructors<S: Terms>(
    kernel: &Kernel<'_, S>,
    id: TypeConId,
    args: &[Value],
) -> Result<Option<Constructors>, Refusal> {
    let store = kernel.store;
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let params = store.telescope_len(decl.own_params) as usize;
    let arity = params + store.telescope_len(decl.own_indices) as usize;
    if args.len() != arity {
        return Ok(None);
    }
    let params = args.get(..params).unwrap_or(&[]).to_vec();
    Ok(Some((params, decl.ctors.clone())))
}

/// The fields of the constructor `ctor` of a type at the parameters
/// `params`, and the type of each, read under the fields before it.
///
/// # Cost
///
/// One [`ctor_fields`] and one [`crate::eval::eval`] of the type of each field,
/// under the parameters and the variables of the fields before it: linear in
/// the fields.
///
/// # Called by
///
/// [`built_alone`], [`lay`], [`several`], [`crate::cells::in_hand`].
pub(crate) fn ctor_types<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    params: &[Value],
    ctor: CtorId,
) -> Result<(Vec<Binder>, Vec<Value>), Refusal> {
    let list = ctor_fields(kernel, ctor)?;
    let types = types_at(kernel, params, &list, cx.depth())?;
    Ok((list, types))
}

/// The type of each field of `list` at the parameters `params`, the fields
/// standing as variables from `first` on.
fn types_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    params: &[Value],
    list: &[Binder],
    first: Lvl,
) -> Result<Vec<Value>, Refusal> {
    let env = Env::new().extend(params);
    let fields = fresh(first, list.len());
    let mut types = Vec::with_capacity(list.len());
    for (at, binder) in list.iter().enumerate() {
        let before = fields.get(..at).unwrap_or(&[]);
        types.push(eval(kernel, &env.extend(before), binder.ty)?);
    }
    Ok(types)
}

/// The one constructor of `ty` that is built, when `ty` is a type of several
/// constructors of which every one but one has a field of a type of no
/// constructor: that one is the only value there is, laid out alone
/// (`lang.md` section 5), and nothing tells it apart.
///
/// # Cost
///
/// One [`whnf`] of `ty` and one [`constructors`], then for each constructor one
/// [`ctor_types`] and one [`holds_nothing`], which is one [`whnf`] for each
/// field type until one has no constructor: constructors times fields.
///
/// # Mirrors
///
/// `lus_core::layout::built_alone`, the one constructor a type is laid out as
/// when the others have a field of a type of no constructor (`lang.md` section
/// 5).
///
/// # Called by
///
/// `crate::marks::Walk::count_match`, `lus_backend::lower::judge`.
pub fn built_alone<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<Option<CtorId>, Refusal> {
    let ty = whnf(kernel, ty)?;
    let ValueKind::TypeCon(id, args, ..) = ty.kind() else {
        return Ok(None);
    };
    let Some((params, ctors)) = constructors(kernel, *id, args)? else {
        return Ok(None);
    };
    if ctors.len() < 2 {
        return Ok(None);
    }
    let mut built = Vec::new();
    for ctor in ctors {
        let (_, types) = ctor_types(kernel, cx, &params, ctor)?;
        if !holds_nothing(kernel, &types)? {
            built.push(ctor);
        }
    }
    Ok(match built.as_slice() {
        [only] => Some(*only),
        _ => None,
    })
}

/// Whether one of these types has no constructor, so that no value holds a
/// field of it.
fn holds_nothing<S: Terms>(kernel: &mut Kernel<'_, S>, types: &[Value]) -> Result<bool, Refusal> {
    for ty in types {
        if let ValueKind::TypeCon(id, ..) = whnf(kernel, ty)?.kind()
            && kernel
                .signature
                .type_con(*id)
                .is_some_and(|decl| decl.ctors.is_empty())
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// What a type of several constructors asks of its parameters, where the
/// answer is the same whatever the variables they name (`lang.md` 2.10).
struct Decided {
    /// Whether two of its constructors need a tag (`lang.md` 3.3).
    needs_tag: bool,
    /// The place of the one constructor that is built, where only one is
    /// (`lang.md` section 5).
    alone: Option<usize>,
}

/// Whether a type of several constructors at the parameters `params` needs a
/// tag, and which of its constructors is built alone, where each answer is
/// the same whatever the variables the parameters name (`lang.md` 2.10):
/// `None` where one is not. The third question of 2.10, the layout of each
/// field, is asked by [`record_layout`]. Where the parameters name no
/// variable, each answer is decided.
///
/// Each answer is one for the whole type. A tag is needed whatever the
/// variables where two constructors meet whatever they are, so a pair a
/// variable decides beside them changes nothing. No constructor is alone
/// where two are built whatever the variables, so a constructor a variable
/// decides beside them changes nothing either.
///
/// # Cost
///
/// One [`meeting`] for each pair of constructors, every pair, so quadratic in
/// the constructors, then one [`built`] for each constructor. `depth` is above
/// every variable of a context the parameters name, for the conversions the
/// unification asks.
///
/// # Mirrors
///
/// `lus_core::layout::decided`, whether the tag and the constructors that are
/// built of a type of several constructors are the same whatever its
/// variables (`lang.md` 2.10).
///
/// # Called by
///
/// [`several`].
fn decided<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    params: &[Value],
    ctors: &[CtorId],
) -> Result<Option<Decided>, Refusal> {
    let (mut needs_tag, mut stuck) = (false, false);
    for (at, &first) in ctors.iter().enumerate() {
        for &second in ctors.iter().skip(at + 1) {
            match meeting(kernel, depth, params, first, second)? {
                Meeting::Apart => {}
                Meeting::Meet => needs_tag = true,
                Meeting::Stuck => stuck = true,
            }
        }
    }
    // A pair that meets whatever the variables asks a tag whatever the
    // others say.
    if stuck && !needs_tag {
        return Ok(None);
    }
    let (mut made, mut waiting) = (Vec::new(), false);
    for (place, &ctor) in ctors.iter().enumerate() {
        match built(kernel, params, ctor)? {
            Some(true) => made.push(place),
            Some(false) => {}
            None => waiting = true,
        }
    }
    // Two constructors built whatever the variables leave none alone,
    // whatever a third one is.
    let alone = match made.as_slice() {
        [_, _, ..] => None,
        _ if waiting => return Ok(None),
        [only] => Some(*only),
        _ => None,
    };
    Ok(Some(Decided { needs_tag, alone }))
}

/// What the unification of the result types of two constructors says,
/// whatever the variables of the parameters.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Meeting {
    /// They never unify: the two need no tag between them.
    Apart,
    /// They may unify, at every value of the variables: a tag.
    Meet,
    /// A value of a variable may decide it either way.
    Stuck,
}

/// What the unification of the result types of `first` and `second` says
/// whatever the variables the parameters name (`lang.md` 2.10). It clashes,
/// or it ends with no equation left open, or it stops at an equation that,
/// with what it solved put in, names no variable but the fields: each is the
/// same at every value of the variables. An equation that names another
/// variable, as `n` against `ghost`, is stuck.
///
/// # Cost
///
/// One [`unified`], then one [`names_only`] of each side of the equation it
/// stops at.
///
/// # Called by
///
/// [`decided`].
fn meeting<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    params: &[Value],
    first: CtorId,
    second: CtorId,
) -> Result<Meeting, Refusal> {
    let (found, start, end) = unified(kernel, depth, params, first, second)?;
    let Unified::Solved(solution) = found else {
        return Ok(Meeting::Apart);
    };
    let Some(stopped) = solution.open.first() else {
        return Ok(Meeting::Meet);
    };
    if names_only(kernel, &stopped.left, start, end)?
        && names_only(kernel, &stopped.right, start, end)?
    {
        Ok(Meeting::Meet)
    } else {
        Ok(Meeting::Stuck)
    }
}

/// Whether the constructor `ctor` at the parameters `params` is built,
/// where that is the same whatever the variables they name (`lang.md` 2.10,
/// section 5): `None` where it is not. It is not built where one of its
/// fields is of a `type` of no constructor, whatever the others are. It is
/// built where the type of each of its fields, held at `ghost` or not, has a
/// former at its head, or names no variable but the fields before it. A type
/// variable, an application of one, or a call stuck on a variable may be a
/// type of no constructor once the variable has a value.
///
/// # Cost
///
/// One [`ctor_fields`] and one [`crate::eval::eval`] of the type of each field,
/// one [`holds_nothing`], then one [`whnf`] of each and, where no former is
/// at its head, one [`names_only`].
///
/// # Invariants
///
/// Takes fresh placeholders for the fields, which no other value names: the
/// variables of the parameters may stand at any level of a context.
///
/// # Called by
///
/// [`decided`].
fn built<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    params: &[Value],
    ctor: CtorId,
) -> Result<Option<bool>, Refusal> {
    let list = ctor_fields(kernel, ctor)?;
    let count = u32::try_from(list.len()).unwrap_or(u32::MAX);
    let start = eval::placeholders(kernel, count, Origin::CHECKER)?;
    let end = Lvl(start.0.saturating_add(count));
    let types = types_at(kernel, params, &list, start)?;
    if holds_nothing(kernel, &types)? {
        return Ok(Some(false));
    }
    for ty in &types {
        let ty = whnf(kernel, ty)?;
        if !former_at_head(kernel, &ty) && !names_only(kernel, &ty, start, end)? {
            return Ok(None);
        }
    }
    Ok(Some(true))
}

/// Whether a type in weak head normal form has a former at its head whose
/// constructors no variable changes (`lang.md` 2.10): a `type`, a declared
/// type, an array, a function type, a tuple type or a sort. A variable, a
/// definition that is stuck and any other neutral value are not one.
fn former_at_head<S: Terms>(kernel: &Kernel<'_, S>, ty: &Value) -> bool {
    match ty.kind() {
        ValueKind::TypeCon(..)
        | ValueKind::Array(..)
        | ValueKind::Pi(..)
        | ValueKind::TupleTy(..)
        | ValueKind::Sort(..) => true,
        ValueKind::Global(id, spine, ..) => {
            matches!(spine.as_slice(), [] | [Elim::App(_)])
                && kernel
                    .signature
                    .global(*id)
                    .is_some_and(|decl| decl.kind == GlobalKind::Extern)
        }
        _ => false,
    }
}

/// Whether `value` names no variable but those from `start` to before `end`,
/// the fields (`lang.md` 2.10). It is read through its weak head normal form:
/// a variable and the arguments waiting on it, the arguments of a
/// constructor, of a type former, of a tuple and of a global, an element and
/// a length. A part it cannot read through names a variable unless what it
/// may mention is among the fields.
///
/// # Cost
///
/// One [`whnf`] of each part read, and one walk of each part's reach, which
/// is kept once found: linear in the parts read, beside what [`whnf`] costs.
///
/// # Called by
///
/// [`meeting`], [`built`].
fn names_only<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    start: Lvl,
    end: Lvl,
) -> Result<bool, Refusal> {
    if value.reach().among(start, end) {
        return Ok(true);
    }
    eval::enter(kernel, Origin::CHECKER)?;
    let found = names_only_whnf(kernel, value, start, end);
    eval::leave(kernel);
    found
}

/// [`names_only`] of the weak head normal form of `value`.
fn names_only_whnf<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    start: Lvl,
    end: Lvl,
) -> Result<bool, Refusal> {
    let value = whnf(kernel, value)?;
    if value.reach().among(start, end) {
        return Ok(true);
    }
    let parts: Vec<Value> = match value.kind() {
        ValueKind::Var(lvl, spine) => {
            if lvl.0 < start.0 || lvl.0 >= end.0 {
                return Ok(false);
            }
            let Some(args) = arguments(spine) else {
                return Ok(false);
            };
            args
        }
        ValueKind::Global(_, spine, ..) => {
            let Some(args) = arguments(spine) else {
                return Ok(false);
            };
            args
        }
        ValueKind::Ctor(_, args, ..) | ValueKind::TypeCon(_, args, ..) | ValueKind::Tuple(args) => {
            args.to_vec()
        }
        ValueKind::Array(element, length) => vec![element.clone(), length.clone()],
        _ => return Ok(false),
    };
    for part in &parts {
        if !names_only(kernel, part, start, end)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The arguments of a spine of calls and projections: `None` where a `match`
/// waits on it, which is read no further.
fn arguments(spine: &[Elim]) -> Option<Vec<Value>> {
    let mut args = Vec::new();
    for elim in spine {
        match elim {
            Elim::App(more) => args.extend(more.iter().cloned()),
            Elim::Proj(_) => {}
            Elim::Match(..) => return None,
        }
    }
    Some(args)
}

/// The layout of a type of several constructors at the parameters `params`
/// (`lang.md` 3.3, section 5), where [`decided`] says its tag and the
/// constructors that are built whatever the variables. Where one constructor
/// only is built, the type is that one alone, a record. One whose
/// constructors' result types do not unify needs no tag: each constructor is
/// a record at offset 0. Every other one has the niche shape
/// ([`niche_shape`]) where it applies, which is always the smaller, and the
/// tag shape ([`tag_shape`]) everywhere else. A type whose definition fixes
/// the width of its tag, `fixed`, by `#[tagged(W)]`, has the tag shape at
/// that width; a width that does not hold the number of its last
/// constructor is refused (`lang.md` 2.2).
fn several<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    params: &[Value],
    ctors: &[CtorId],
    fixed: Option<u32>,
    depth: u32,
    left: &mut u32,
) -> Result<Option<Laid>, Refusal> {
    // The unification converts under binders from a depth above every
    // variable its sides name: the locals of `cx` and those of the
    // parameters, which `closed_laid` reads under no local.
    let mut above = cx.depth();
    for param in params {
        above = above.max(param.reach().context_end());
    }
    let Some(Decided { needs_tag, alone }) = decided(kernel, above, params, ctors)? else {
        return Ok(None);
    };
    let mut records = Vec::with_capacity(ctors.len());
    for &ctor in ctors {
        let (list, types) = ctor_types(kernel, cx, params, ctor)?;
        let Some(record) = record_layout(kernel, cx, &list, &types, true, depth, left)? else {
            return Ok(None);
        };
        records.push(record);
    }
    // Where one constructor only is built, the type is laid out as it
    // alone, a record with no tag.
    if let Some(only) = alone.and_then(|place| records.get(place)) {
        return Ok(Some(only.clone()));
    }
    let mut among = BigUint::from(1u32);
    let mut largest = BigUint::ZERO;
    for record in &records {
        let numbers = record.numbers();
        among = among.max(numbers.align);
        largest = largest.max(numbers.size);
    }
    if !needs_tag {
        let size = rounded_up(&largest, &among);
        return Ok(Some(Laid::Untagged(records, Layout { size, align: among })));
    }
    if let Some(width) = fixed
        && !tag_holds(width, records.len())
    {
        return Err(kernel.refuse(Origin::CHECKER, Why::Tagged));
    }
    // No tag of 8 bytes holds the number of the last constructor: no
    // declaration has that many.
    let Some((tag, start, tagged)) = tag_shape(records.len(), &among, &largest, fixed) else {
        return Ok(None);
    };
    if fixed.is_none()
        && let Some((held, niche, low, numbers)) = niche_shape(&records, &among)
    {
        return Ok(Some(Laid::Niche {
            ctors: records,
            held,
            at: niche.at,
            width: niche.width,
            low,
            numbers,
        }));
    }
    Ok(Some(Laid::Tagged {
        ctors: records,
        tag,
        start,
        numbers: tagged,
    }))
}

/// The widths a tag may have, in bytes, the smallest first.
const TAG_WIDTHS: [u32; 4] = [1, 2, 4, 8];

/// Whether a tag of `width` bytes, one of the widths a tag may have, holds
/// the number of the last of `count` constructors, `count - 1` (`lang.md`
/// section 5).
///
/// # Cost
///
/// One shift and one comparison of numbers: constant time.
///
/// # Called by
///
/// [`several`], [`tag_shape`], [`crate::typing::check_type_con`].
pub(crate) fn tag_holds(width: u32, count: usize) -> bool {
    let last = BigUint::from(count.saturating_sub(1));
    TAG_WIDTHS.contains(&width) && last < (BigUint::from(1u32) << (8 * width))
}

/// The tag shape of a type of `count` constructors whose records have the
/// largest alignment `among` and the largest size `largest` (`lang.md`
/// section 5): the width of its tag, the offset where every record starts,
/// and its size and alignment. `None` where no tag of 8 bytes holds the
/// number of the last constructor.
///
/// The tag is `fixed`, the width `#[tagged(W)]` gives, which the caller has
/// found to hold the number of the last constructor; else the smallest
/// width that holds it. The records start at the first offset after it that
/// `among` divides; the bytes between are padding. Where no record has a
/// field in the program, each is of no byte at alignment 1: the records
/// start right after the tag, and the type is the tag alone.
///
/// # Cost
///
/// A few operations on numbers: constant time.
///
/// # Called by
///
/// [`several`].
fn tag_shape(
    count: usize,
    among: &BigUint,
    largest: &BigUint,
    fixed: Option<u32>,
) -> Option<(u32, BigUint, Layout)> {
    let tag = match fixed {
        Some(width) => width,
        None => TAG_WIDTHS
            .into_iter()
            .find(|&width| tag_holds(width, count))?,
    };
    let start = rounded_up(&BigUint::from(tag), among);
    let align = among.clone().max(BigUint::from(tag));
    let size = rounded_up(&(&start + largest), &align);
    Some((tag, start, Layout { size, align }))
}

/// The niche shape of a type whose constructors have the records `records`,
/// of the largest alignment `among`, where it applies (`lang.md` section 5):
/// every record but one, `held`, takes no byte, and the niche of `held`
/// leaves out at least as many values as there are other constructors. It
/// gives the place of `held`, its niche, the lowest value taken, and the size
/// and the alignment of the type: the size of `held` rounded up to `among`.
/// `None` where it does not apply.
///
/// The values taken are the ones just below the lowest valid value of the
/// niche, counting down and wrapping, and the `j`-th other constructor in the
/// declaration is the lowest of them plus `j`.
///
/// # Cost
///
/// One [`Laid::numbers`] of each record and one [`niche`] of `held`:
/// linear in the records and in the fields nested in `held`.
///
/// # Called by
///
/// [`several`].
fn niche_shape(records: &[Laid], among: &BigUint) -> Option<(usize, Niche, BigUint, Layout)> {
    let mut with_bytes = records
        .iter()
        .enumerate()
        .filter(|(_, record)| record.numbers().size != BigUint::ZERO);
    let (held, record) = with_bytes.next()?;
    if with_bytes.next().is_some() {
        return None;
    }
    let niche = niche(record)?;
    let others = BigUint::from(records.len().checked_sub(1)?);
    if niche.left_out() < others {
        return None;
    }
    let low = niche.low(&others);
    let size = rounded_up(&record.numbers().size, among);
    Some((
        held,
        niche,
        low,
        Layout {
            size,
            align: among.clone(),
        },
    ))
}

/// `n` times the layout of `T`, with the alignment of `T`.
fn array_layout<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    elem: &Value,
    len: &Value,
    depth: u32,
    left: &mut u32,
) -> Result<Option<Laid>, Refusal> {
    let Some(count) = eval::closed_number(kernel, len)? else {
        return Ok(None);
    };
    Ok(lay(kernel, cx, elem, depth, left)?.map(|inner| Laid::Array(Box::new(inner), count)))
}

/// The layout of a record whose fields are `list`, of the types `types`,
/// each read under the fields before it: a C struct of the fields that are
/// in the program, each at the next offset its alignment divides, rounded up
/// to the largest alignment (`lang.md` section 5). A field held at `ghost` or
/// tracked has no bytes, and a record of none takes no byte, at alignment
/// one. A field of no size (3.3) takes no byte at alignment one, so it moves
/// no other field. Where `proofs` holds, in the constructor of a named
/// `type`, a field of an unsigned integer type that the proofs of the record
/// bound is [`Laid::Bounded`].
fn record_layout<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    list: &[Binder],
    types: &[Value],
    proofs: bool,
    depth: u32,
    left: &mut u32,
) -> Result<Option<Laid>, Refusal> {
    let mut inner = cx.clone();
    let mut end = BigUint::ZERO;
    let mut largest = BigUint::from(1u32);
    let mut fields = Vec::with_capacity(list.len());
    for (place, (binder, field)) in list.iter().zip(types).enumerate() {
        let erased = is_erased(kernel, &inner, binder, field)?;
        inner = inner.push(Local {
            ty: field.clone(),
            definition: None,
        });
        if erased {
            fields.push(None);
            continue;
        }
        let Some(mut held) = lay(kernel, &inner, field, depth, left)? else {
            return Ok(None);
        };
        let numbers = held.numbers();
        if proofs
            && let Laid::Scalar(Scalar::Number(false), _) = held
            && unsigned(kernel, field)?
            && let Ok(bytes) = u32::try_from(&numbers.size)
            && let Some((lo, hi)) = proven(kernel, list, place, 8 * bytes)
        {
            held = Laid::Bounded {
                scalar: Box::new(held),
                lo,
                hi,
            };
        }
        let offset = rounded_up(&end, &numbers.align);
        end = &offset + numbers.size;
        largest = largest.max(numbers.align);
        fields.push(Some((offset, held)));
    }
    Ok(Some(Laid::Record(
        fields,
        Layout {
            size: rounded_up(&end, &largest),
            align: largest,
        },
    )))
}

/// Whether `ty` is an unsigned integer type, `FixedInteger(.Unsigned, width)`.
fn unsigned<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<bool, Refusal> {
    let ty = whnf(kernel, ty)?;
    let ValueKind::Global(id, spine, ..) = ty.kind() else {
        return Ok(false);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(false);
    };
    if declared(kernel.signature, *id) != Some(Declared::Integer) {
        return Ok(false);
    }
    let Some(sign) = args.first() else {
        return Ok(false);
    };
    let sign = whnf(kernel, sign)?;
    let unsigned = kernel
        .signature
        .builtins()
        .ctor(Known::FixedIntegersSignUnsigned);
    Ok(matches!(sign.kind(), ValueKind::Ctor(ctor, ..) if Some(*ctor) == unsigned))
}

/// The values that the field at `field` of the record whose fields are
/// `list`, an unsigned integer of `bits` bits, holds by the proofs of the
/// record (`lang.md` section 5): `lo ..= hi`, with no wrap. A field after it
/// whose type is written in the declaration as `NaturalLess(natural(f), c)`,
/// `NaturalLessOrEqual(natural(f), c)`, `NaturalLess(c, natural(f))` or `NaturalLessOrEqual(c, natural(f))`, `f` that field and `c`
/// a numeral, leaves `0 ..= c - 1`, `0 ..= c`, `c + 1 ..= 2^bits - 1` or
/// `c ..= 2^bits - 1`, and several leave what they all leave. `NaturalLess` and `NaturalLessOrEqual`
/// are propositions, so such a field is held at `ghost`. Each is read as the
/// call it is written, a global ([`names_le`]).
///
/// Only the declaration is read, as it is written: a bound that is a
/// parameter of the type, or that only a value put in would make a numeral,
/// says nothing, since a layout is the same at every value of what is
/// erased. `None` where nothing bounds the field, where the bounds leave
/// every value, or where they leave none: a record of no value has no niche
/// to give.
///
/// # Cost
///
/// One look at the head of the declared type of each field after `field`,
/// and at its two arguments: linear in the fields.
///
/// # Mirrors
///
/// `lus_core::layout::proven`, the values the proofs of a record leave an
/// integer field (`lang.md` section 5).
///
/// # Called by
///
/// [`record_layout`].
pub fn proven<S: Terms>(
    kernel: &Kernel<'_, S>,
    list: &[Binder],
    field: usize,
    bits: u32,
) -> Option<(BigUint, BigUint)> {
    let top = (BigUint::from(1u32) << bits) - 1u32;
    let (mut lo, mut hi) = (BigUint::ZERO, top.clone());
    let mut bounded = false;
    let mut empty = false;
    for (place, binder) in list.iter().enumerate().skip(field + 1) {
        // The field stands `place - 1 - field` binders out from the type of
        // the field at `place`.
        let Ok(ix) = u32::try_from(place - 1 - field) else {
            break;
        };
        let Some(found) = bound(kernel, binder.ty, Ix(ix)) else {
            continue;
        };
        bounded = true;
        match found {
            Bound::Below(c) => lo = lo.max(c),
            Bound::Above(Some(c)) => hi = hi.min(c),
            Bound::Above(None) => empty = true,
        }
    }
    let full = lo == BigUint::ZERO && hi == top;
    (bounded && !empty && !full && lo <= hi).then_some((lo, hi))
}

/// A bound a proof gives a field.
enum Bound {
    /// The field is at least this.
    Below(BigUint),
    /// The field is at most this; `None` where it is below 0.
    Above(Option<BigUint>),
}

/// The bound the declared type `ty` gives the field `f` that stands at `ix`
/// from it: `ty` is `NaturalLess(natural(f), c)`, `NaturalLessOrEqual(natural(f), c)`, `NaturalLess(c, natural(f))` or
/// `NaturalLessOrEqual(c, natural(f))` as written, `c` a numeral (`lang.md` section 5). `None`
/// where it is no such type.
fn bound<S: Terms>(kernel: &Kernel<'_, S>, ty: TermId, ix: Ix) -> Option<Bound> {
    let store = kernel.store;
    let builtins = kernel.signature.builtins();
    let Some(Term::App(head, args)) = store.term(ty) else {
        return None;
    };
    let strict = match store.term(head)? {
        Term::Global(id, ..) if Some(id) == builtins.global(Known::PreludeNaturalLess) => true,
        term if names_le(kernel, term) => false,
        _ => return None,
    };
    let [left, right] = store.terms(args) else {
        return None;
    };
    let numeral = |term: TermId| match store.term(term) {
        Some(Term::Nat(id)) => store.nat(id).cloned(),
        _ => None,
    };
    // `natural(width, f)`, whatever the width the declaration gives.
    let names_field = |term: TermId| {
        let Some(Term::App(head, args)) = store.term(term) else {
            return false;
        };
        let nat = builtins.global(Known::FixedIntegersNatural);
        matches!(store.term(head), Some(Term::Global(id, ..)) if Some(id) == nat)
            && matches!(store.terms(args), [_, x] if store.term(*x) == Some(Term::Var(ix)))
    };
    if names_field(*left) {
        let c = numeral(*right)?;
        return Some(Bound::Above(match strict {
            true => (c > BigUint::ZERO).then(|| c - 1u32),
            false => Some(c),
        }));
    }
    if names_field(*right) {
        let c = numeral(*left)?;
        return Some(Bound::Below(c + u32::from(strict)));
    }
    None
}

/// Whether `term`, as written, names `NaturalLessOrEqual` of the prelude, a
/// function by recursion on its two numbers (`lang.md` 1.3, section 5).
fn names_le<S: Terms>(kernel: &Kernel<'_, S>, term: Term) -> bool {
    let le = kernel
        .signature
        .builtins()
        .global(Known::PreludeNaturalLessOrEqual);
    matches!(term, Term::Global(id, ..) if Some(id) == le)
}

/// The least multiple of `by` that is at least `offset`. An alignment is
/// never zero.
///
/// # Cost
///
/// One remainder and at most one sum, on numbers of any size: linear in their
/// bits.
///
/// # Mirrors
///
/// `lus_core::layout::round_up`, the offset rounded up to a multiple of the
/// alignment (`lang.md` section 5).
///
/// # Called by
///
/// [`several`], [`record_layout`].
pub(crate) fn rounded_up(offset: &BigUint, by: &BigUint) -> BigUint {
    let over = offset % by;
    if over == BigUint::ZERO {
        offset.clone()
    } else {
        offset + by - over
    }
}

/// What writes a layout as a value of `Layout` of the prelude: the
/// constructors of the prelude it is written with.
struct Writer {
    layout: GlobalId,
    layouts: [CtorId; 12],
    scalars: [CtorId; 4],
    yes: CtorId,
    no: CtorId,
}

impl Writer {
    /// `None` when the prelude declares no `Layout`: then `layout` never
    /// computes.
    fn new<S: Terms>(kernel: &Kernel<'_, S>) -> Option<Writer> {
        let builtins = kernel.signature.builtins();
        let all = |list: &[Option<CtorId>]| list.iter().copied().collect::<Option<Vec<_>>>();
        Some(Writer {
            layout: builtins.global(Known::PreludeLayoutOf)?,
            layouts: all(&builtins.ctors(Known::LAYOUTS))?.try_into().ok()?,
            scalars: all(&builtins.ctors(Known::SCALARS))?.try_into().ok()?,
            yes: builtins.ctor(Known::PreludeBoolYes)?,
            no: builtins.ctor(Known::PreludeBoolNo)?,
        })
    }

    fn ctor(&self, ctor: CtorId, args: Vec<Value>) -> Value {
        Value::new(ValueKind::ctor(ctor, args.into()))
    }

    fn number(&self, n: &BigUint) -> Value {
        Value::new(ValueKind::Nat(n.clone()))
    }

    /// The call `layout(of)`, which computes when it is asked.
    fn call(&self, of: &Value) -> Value {
        Value::new(ValueKind::Global(
            self.layout,
            few![Elim::App(few![of.clone()])],
            None,
        ))
    }

    fn array(&self, element: Value, count: Value) -> Value {
        self.ctor(self.layouts[1], vec![element, count])
    }

    fn unaligned(&self, inner: Value) -> Value {
        self.ctor(self.layouts[2], vec![inner])
    }

    /// The chain of the records of several constructors, `.Choice` to
    /// `.Last`.
    fn choices(&self, ctors: &[Laid]) -> Value {
        let mut written: Vec<Value> = ctors.iter().map(|laid| self.write(laid)).collect();
        let Some(last) = written.pop() else {
            return self.ctor(self.layouts[6], Vec::new());
        };
        let mut chain = self.ctor(self.layouts[10], vec![last]);
        while let Some(record) = written.pop() {
            chain = self.ctor(self.layouts[9], vec![record, chain]);
        }
        chain
    }

    fn write(&self, laid: &Laid) -> Value {
        match laid {
            Laid::Scalar(kind, numbers) => {
                let kind = match kind {
                    Scalar::Number(signed) => {
                        let sign = self.ctor(if *signed { self.yes } else { self.no }, Vec::new());
                        self.ctor(self.scalars[0], vec![sign])
                    }
                    Scalar::Byte => self.ctor(self.scalars[1], Vec::new()),
                    Scalar::Address | Scalar::Handle => self.ctor(self.scalars[2], Vec::new()),
                    Scalar::Code => self.ctor(self.scalars[3], Vec::new()),
                };
                let (size, align) = (self.number(&numbers.size), self.number(&numbers.align));
                self.ctor(self.layouts[0], vec![kind, size, align])
            }
            Laid::Array(element, count) => self.array(self.write(element), self.number(count)),
            // `Layout` has no form for a bound: the integer is written.
            Laid::Bounded { scalar, .. } => self.write(scalar),
            Laid::Unaligned(inner) => self.unaligned(self.write(inner)),
            Laid::Record(fields, numbers) => {
                let mut chain = self.ctor(self.layouts[6], Vec::new());
                for field in fields.iter().rev() {
                    chain = match field {
                        Some((offset, laid)) => self.ctor(
                            self.layouts[4],
                            vec![self.number(offset), self.write(laid), chain],
                        ),
                        None => self.ctor(self.layouts[5], vec![chain]),
                    };
                }
                let (size, align) = (self.number(&numbers.size), self.number(&numbers.align));
                self.ctor(self.layouts[3], vec![chain, size, align])
            }
            Laid::Tagged {
                ctors,
                tag,
                start,
                numbers,
            } => {
                let (size, align) = (self.number(&numbers.size), self.number(&numbers.align));
                let tag = self.number(&BigUint::from(*tag));
                self.ctor(
                    self.layouts[7],
                    vec![self.choices(ctors), tag, self.number(start), size, align],
                )
            }
            Laid::Untagged(ctors, numbers) => {
                let (size, align) = (self.number(&numbers.size), self.number(&numbers.align));
                self.ctor(self.layouts[8], vec![self.choices(ctors), size, align])
            }
            Laid::Niche {
                ctors,
                held,
                at,
                width,
                low,
                numbers,
            } => {
                let (size, align) = (self.number(&numbers.size), self.number(&numbers.align));
                let held = self.number(&BigUint::from(*held));
                let width = self.number(&BigUint::from(*width));
                self.ctor(
                    self.layouts[11],
                    vec![
                        self.choices(ctors),
                        held,
                        self.number(at),
                        width,
                        self.number(low),
                        size,
                        align,
                    ],
                )
            }
        }
    }
}
