//! The forms of memory the language has built in (`lang.md` 0, 2.10, 2.11):
//! a `Part` literal, the cell of a local with its frame mark and its end,
//! the address of a field, of a record or of a constructor of a variant,
//! the cut of an access to a record or a variant by field and its mend,
//! with the shell, and the three readings of a string literal. The cell
//! a `match` on an address reads its tag from is checked here too (2.6).
//! `Splits`, the judgment on a type that a split by part asks, is here too
//! (3.7).
//!
//! An address is a value and the right to use it is a token, so each rule
//! here is a rule of typing: what a form takes and what it gives. The count
//! of uses says that a token given is used once.
//!
//! What a cut gives is a tuple, and the cell of a field whose type mentions
//! other fields has a tuple type, that no term of the store writes. The
//! kernel adds no term, so it holds the binders of such a type in the value
//! (`value::Made`). A cut and the address of a field are typed from their
//! parts, wherever they stand, and checked piece by piece where their place
//! states the type. The cell of a local is typed where it is bound and
//! nowhere else: only there does its frame mark have an end.

use lus_term::store::Terms;
use std::collections::{BTreeMap, BTreeSet};

use lus_term::ids::{Class, CtorId, GlobalId, Ix, Lvl, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, CELL_FRAME, Form, InPlace, Range, SortClass, Term, Written};
use num_bigint::BigUint;

use crate::class::{self, Class4};
use crate::conv::conv;
use crate::eval::{self, binder_type, binders, closed_number, enter, eval, fresh, leave, whnf};
use crate::formation::{Judgment, Walk};
use crate::typing::{self, Closedness, Context, Local, Position, check, type_of};
use crate::value::Few;
use crate::value::few;
use crate::value::{Elim, FIRST_PLACEHOLDER, Made, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, ending};

// ---- the names the forms are read against ------------------------------------

/// The declarations of the library a form speaks of, each known by its name
/// (`lang.md` 2.10, 2.11). A form in a program that lacks one cannot be.
fn named<T, S: Terms>(kernel: &Kernel<'_, S>, id: Option<T>, at: Origin) -> Result<T, Refusal> {
    id.ok_or_else(|| kernel.refuse(at, Why::Malformed))
}

/// A former of tokens the kernel reads by name: a declared one, a global
/// such as `Access`, or a `type` such as `Device` (`lang.md` 4.2). A token
/// of either is taken apart the same way, by the former and its arguments.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Former {
    /// A declared former, rigid once applied.
    Global(GlobalId),
    /// A `type`, applied to its parameters and then its indices.
    Type(TypeConId),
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

/// A list given for an array with the proof of its length (`lang.md`
/// 2.10). It stands in an erased position only. The list is a
/// `List(Content(T))` and the proof proves `Equal(length(list), n)`, and the
/// form is then an `Array(T, n)`.
fn sized_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    list: TermId,
    proof: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    if cx.position() != Position::Erased {
        return Err(kernel.refuse(at, Why::ErasedUse));
    }
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let (Some(list_id), Some(content), Some(eq)) = (
        builtins.type_con(Known::PreludeList),
        builtins.type_con(Known::PreludeContent),
        builtins.type_con(Known::PreludeEqual),
    ) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let length = named(kernel, builtins.global(Known::PreludeLength), at)?;
    // An array in an erased position is the list of the contents of its
    // cells, so it is such a list here too.
    let listed = type_of(kernel, cx, list)?;
    let listed = whnf(kernel, &listed)?;
    let cell = match listed.kind() {
        ValueKind::TypeCon(id, args, ..) if *id == list_id => match args.as_slice() {
            [cell] => cell.clone(),
            _ => return Err(kernel.refuse(at, Why::Mismatch)),
        },
        ValueKind::Array(elem, _) => Value::new(ValueKind::type_con(content, few![elem.clone()])),
        _ => return Err(kernel.refuse(at, Why::Mismatch)),
    };
    let held = whnf(kernel, &cell)?;
    let elem = match held.kind() {
        ValueKind::TypeCon(id, args, ..) if *id == content => match args.as_slice() {
            [elem] => elem.clone(),
            _ => return Err(kernel.refuse(at, Why::Mismatch)),
        },
        _ => return Err(kernel.refuse(at, Why::Mismatch)),
    };
    // The proof is the checker's decision of a goal of 3.1 (`lang.md`
    // 2.10): it mentions what that goal mentions, and a lambda in it is no
    // capture of the program (2.5).
    kernel.in_evidence = kernel.in_evidence.saturating_add(1);
    let proven = type_of(kernel, cx, proof);
    kernel.in_evidence = kernel.in_evidence.saturating_sub(1);
    let proven = whnf(kernel, &proven?)?;
    let (long, count) = match proven.kind() {
        ValueKind::TypeCon(id, args, ..) if *id == eq => match args.as_slice() {
            [_, long, count] => (long.clone(), count.clone()),
            _ => return Err(kernel.refuse(at, Why::Mismatch)),
        },
        _ => return Err(kernel.refuse(at, Why::Mismatch)),
    };
    let items = crate::action::value_of(kernel, cx, list)?;
    let measured = applied_to(length, vec![cell, items]);
    if !conv(kernel, cx.depth(), &measured, &long)? {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    Ok(Value::new(ValueKind::Array(elem, count)))
}

/// A former applied to every argument.
fn applied_to(former: impl Into<Former>, args: Vec<Value>) -> Value {
    match former.into() {
        Former::Global(id) => Value::new(ValueKind::Global(id, few![Elim::App(args.into())], None)),
        Former::Type(id) => Value::new(ValueKind::type_con(id, args.into())),
    }
}

/// The arguments of `ty` when it computes to the former `id` applied to
/// `count` of them.
fn arguments<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    id: Option<impl Into<Former>>,
    count: usize,
) -> Result<Option<Vec<Value>>, Refusal> {
    let Some(id) = id else {
        return Ok(None);
    };
    let normal = whnf(kernel, ty)?;
    Ok(match (id.into(), normal.kind()) {
        (Former::Global(id), ValueKind::Global(head, spine, ..)) if *head == id => {
            match spine.as_slice() {
                [Elim::App(args)] if args.len() == count => Some(args.to_vec()),
                _ => None,
            }
        }
        (Former::Type(id), ValueKind::TypeCon(head, args, ..))
            if *head == id && args.len() == count =>
        {
            Some(args.to_vec())
        }
        _ => None,
    })
}

/// True when `part` is the whole, by conversion.
fn is_whole<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    part: &Value,
) -> Result<bool, Refusal> {
    let whole = whole(kernel, Origin::CHECKER)?;
    conv(kernel, depth, part, &whole)
}

/// `Pointer(ty)`.
fn ref_to<S: Terms>(kernel: &Kernel<'_, S>, ty: Value, at: Origin) -> Result<Value, Refusal> {
    let id = named(
        kernel,
        kernel.signature.builtins().global(Known::MemoryPointer),
        at,
    )?;
    Ok(applied_to(id, vec![ty]))
}

/// `Access(ty, at, content, part)`.
fn access_to<S: Terms>(
    kernel: &Kernel<'_, S>,
    parts: [Value; 4],
    at: Origin,
) -> Result<Value, Refusal> {
    let id = named(
        kernel,
        kernel.signature.builtins().global(Known::MemoryAccess),
        at,
    )?;
    Ok(applied_to(id, parts.to_vec()))
}

/// `.Uninitialized`, the content of an empty cell of `ty`.
fn uninit<S: Terms>(kernel: &Kernel<'_, S>, ty: &Value, at: Origin) -> Result<Value, Refusal> {
    match kernel
        .signature
        .builtins()
        .ctor(Known::PreludeContentUninitialized)
    {
        Some(ctor) => Ok(Value::new(ValueKind::ctor(ctor, few![ty.clone()]))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// `.Initialized(value)`, the content of a full cell of `ty`.
fn init<S: Terms>(
    kernel: &Kernel<'_, S>,
    ty: &Value,
    value: Value,
    at: Origin,
) -> Result<Value, Refusal> {
    match kernel
        .signature
        .builtins()
        .ctor(Known::PreludeContentInitialized)
    {
        Some(ctor) => Ok(Value::new(ValueKind::ctor(ctor, few![ty.clone(), value]))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// What a content is, once it computes to a constructor of `Content`.
enum Held {
    /// `.Uninitialized`: the cell is empty.
    Empty,
    /// `.Initialized(v)`: the cell holds `v`.
    Full(Value),
}

/// Reads a content: `.Uninitialized`, `.Initialized(v)`, or `None` when it is stuck on
/// something else.
fn held<S: Terms>(kernel: &mut Kernel<'_, S>, content: &Value) -> Result<Option<Held>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let normal = whnf(kernel, content)?;
    Ok(match normal.kind() {
        ValueKind::Ctor(id, ..)
            if Some(*id) == builtins.ctor(Known::PreludeContentUninitialized) =>
        {
            Some(Held::Empty)
        }
        ValueKind::Ctor(id, args, ..)
            if Some(*id) == builtins.ctor(Known::PreludeContentInitialized) =>
        {
            match args.as_slice() {
                [_, value] => Some(Held::Full(value.clone())),
                _ => None,
            }
        }
        _ => None,
    })
}

// ---- parts ----------------------------------------------------------------------

/// The fraction a value of type `Part` stands for, as its top and its bottom
/// in lowest terms, when it computes to the spelling of a part over closed
/// numbers (`lang.md` 2.10). A part is its continued fraction: `.Whole(n)` is
/// `n + 1` and `.Fraction(w, rest)` is `w + 1/rest`, and a rest is above 1:
/// `.Last(n)` is `n + 2` and `.More(n, rest)` is `n + 1 + 1/rest`. `None` for
/// anything else.
///
/// # Cost
///
/// One [`crate::eval::whnf`] of `value`, then one per term of the continued
/// fraction, and one [`crate::eval::closed_number`] per term, so linear in the
/// number of terms of the spelling. The arithmetic is on big integers, one
/// multiplication and one addition for each term, on numbers that grow with the
/// terms.
///
/// # Mirrors
///
/// `lus_core::part::value`, the rational a part computes to
/// (`lang.md` 2.10).
///
/// # Called by
///
/// `crate::arith::Translation::read_part`,
/// `crate::arith::Translation::product`.
pub(crate) fn part_fraction<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<(BigUint, BigUint)>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let (Some(whole), Some(frac), Some(last), Some(more)) = (
        builtins.ctor(Known::MemoryPartWhole),
        builtins.ctor(Known::MemoryPartFraction),
        builtins.ctor(Known::MemoryAboveLast),
        builtins.ctor(Known::MemoryAboveMore),
    ) else {
        return Ok(None);
    };
    let one = BigUint::from(1u32);
    let normal = whnf(kernel, value)?;
    let (first, mut rest) = match normal.kind() {
        ValueKind::Ctor(id, args, ..) if *id == whole => match args.as_slice() {
            [n] => {
                return Ok(closed_number(kernel, n)?.map(|n| (n + &one, one.clone())));
            }
            _ => return Ok(None),
        },
        ValueKind::Ctor(id, args, ..) if *id == frac => match args.as_slice() {
            [w, rest] => match closed_number(kernel, w)? {
                Some(w) => (w, rest.clone()),
                None => return Ok(None),
            },
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    // The terms of the rest, outermost first, and the last one.
    let mut terms = Vec::new();
    let last_term = loop {
        let normal = whnf(kernel, &rest)?;
        let (id, args) = match normal.kind() {
            ValueKind::Ctor(id, args, ..) => (*id, args.clone()),
            _ => return Ok(None),
        };
        match args.as_slice() {
            [n] if id == last => match closed_number(kernel, n)? {
                Some(n) => break n + BigUint::from(2u32),
                None => return Ok(None),
            },
            [n, inner] if id == more => match closed_number(kernel, n)? {
                Some(n) => {
                    terms.push(n + &one);
                    rest = inner.clone();
                }
                None => return Ok(None),
            },
            _ => return Ok(None),
        }
    };
    // From the inside out, `t + 1/(top/bottom)` is `(t * top + bottom) / top`.
    let (mut top, mut bottom) = (last_term, one);
    for term in terms.iter().rev() {
        let next = term * &top + &bottom;
        bottom = top;
        top = next;
    }
    Ok(Some((&first * &top + &bottom, top)))
}

/// The part 1, the whole: `.Whole(0)`.
///
/// # Cost
///
/// Constant time: builds one value.
///
/// # Called by
///
/// [`crate::statics::check_cell`], `crate::held::check_device`.
pub(crate) fn whole<S: Terms>(kernel: &Kernel<'_, S>, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().ctor(Known::MemoryPartWhole) {
        Some(whole) => Ok(Value::new(ValueKind::ctor(
            whole,
            few![Value::new(ValueKind::Nat(BigUint::ZERO))],
        ))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

// ---- a record in a cell ---------------------------------------------------------

/// What stands for a field or for a parameter left out in the type of
/// another field.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Slot {
    /// A parameter left out of a some-type, by its number.
    Out(usize),
    /// A field, by its number.
    Field(usize),
}

/// True when the binders of a tuple type are those of a some-type.
///
/// # Cost
///
/// One [`crate::eval::binders`] of the telescope, which reads its binders into a
/// vector, and one pass over them: linear in the number of fields.
///
/// # Mirrors
///
/// `lus_core::check::tokens::is_some_type`, the some-type of `lang.md` 2.3 and
/// 2.13.
///
/// # Called by
///
/// `crate::conv::structural`, `crate::strict::cells::Machine::some_type`.
pub(crate) fn is_some_type<S: Terms>(
    kernel: &Kernel<'_, S>,
    telescope: &Telescope,
) -> Result<bool, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    Ok(some_type(kernel, telescope, &list).is_some())
}

/// The type of a cell read as a record (`lang.md` 2.10): its fields, each a
/// variable of a context that extends the one the type stands in, so that
/// the type of a field is read with the fields before it as unknowns.
///
/// A some-type is the tuple type of its parameters left out, each erased,
/// and of the value (2.3). The cut of a cell of one goes through to the
/// fields of the value, and the parameters left out are variables as the
/// fields are.
struct Record {
    /// The constructor of a variant whose fields these are, or `None` for a
    /// record of one constructor and a tuple type (`lang.md` 2.10).
    arm: Option<CtorId>,
    /// The context with the parameters left out and then the fields in
    /// scope.
    inner: Context,
    /// The variable of each parameter left out, and its type.
    outs: Vec<(Value, Value)>,
    /// The binder of each field.
    fields: Vec<Binder>,
    /// The variable of each field, and its type.
    vars: Vec<(Value, Value)>,
    /// The class each field is held at in a value in the program
    /// (`lang.md` 2.4).
    classes: Vec<Class>,
    /// What the type of each field mentions, in order, directly or through
    /// one it mentions.
    mentions: Vec<Vec<Slot>>,
}

impl Record {
    fn depth(&self) -> Lvl {
        self.inner.depth()
    }

    /// The address of the cell of field `number` of this record at `at`:
    /// a field of the record, or a field of the constructor a variant
    /// holds (`lang.md` 2.10).
    fn field_at(&self, at: &Value, number: usize) -> Value {
        match self.arm {
            Some(ctor) => Value::new(ValueKind::ArmAt(at.clone(), ctor, count(number))),
            None => Value::new(ValueKind::FieldAt(at.clone(), count(number))),
        }
    }

    fn slot(&self, slot: Slot) -> Option<&(Value, Value)> {
        match slot {
            Slot::Out(number) => self.outs.get(number),
            Slot::Field(number) => self.vars.get(number),
        }
    }
}

/// The level of a variable with nothing waiting on it.
fn level_of(var: &Value) -> Option<Lvl> {
    match var.kind() {
        ValueKind::Var(lvl, spine) if spine.is_empty() => Some(*lvl),
        _ => None,
    }
}

/// The fields of a type in weak head normal form that has fields: a tuple
/// type, or a `type` with one constructor, whose fields stand under the
/// parameters of the type, whatever index it refines (`lang.md` 2.10).
fn telescope_of<S: Terms>(kernel: &Kernel<'_, S>, ty: &Value) -> Option<Telescope> {
    match ty.kind() {
        ValueKind::TupleTy(telescope, _) => Some(telescope.clone()),
        // The fields are read at the instance of the type (`lang.md` 1.4).
        ValueKind::TypeCon(id, args, instance) => {
            let (fields, params) = one_constructor(kernel, *id, args.len())?;
            Some(Telescope::of_term(
                crate::eval::former_env(kernel, *id, instance).extend(args.get(..params)?),
                fields,
            ))
        }
        _ => None,
    }
}

/// Refuses the record type `ty` where the global being checked does not see
/// its constructor: its cell is not cut, mended or reached by a path there
/// (`lang.md` 2.9, 2.10, 4.1). A tuple type is always opened.
fn visible_here<S: Terms>(kernel: &Kernel<'_, S>, ty: &Value, at: Origin) -> Result<(), Refusal> {
    let ValueKind::TypeCon(id, ..) = ty.kind() else {
        return Ok(());
    };
    let seen = kernel
        .signature
        .type_con(*id)
        .is_none_or(|decl| decl.ctors.iter().all(|ctor| sees(kernel, *ctor)));
    if seen {
        Ok(())
    } else {
        Err(kernel.refuse(at, Why::Hidden))
    }
}

/// True when the global being checked sees the constructor `ctor`
/// (`lang.md` 2.9).
fn sees<S: Terms>(kernel: &Kernel<'_, S>, ctor: CtorId) -> bool {
    let signature = kernel.signature;
    let here = signature.module(kernel.global);
    signature
        .ctor(ctor)
        .is_none_or(|data| data.visible.from(here))
}

/// True when the `type` `id` is given `given` arguments, its parameters
/// only, and none of its constructors refines an index: its cell is one
/// `match` on an address takes apart (`lang.md` 2.6, 2.10).
fn refines_no_index<S: Terms>(kernel: &Kernel<'_, S>, id: TypeConId, given: usize) -> bool {
    let signature = kernel.signature;
    let Some(decl) = signature.type_con(id) else {
        return false;
    };
    let params = kernel.store.telescope_len(decl.own_params) as usize;
    given == params
        && decl.ctors.iter().all(|ctor| {
            signature
                .ctor(*ctor)
                .is_some_and(|data| data.own_result_indices.is_empty())
        })
}

/// True when the `type` `id` given `given` arguments is a variant: it has
/// two constructors or more, and none refines an index (`lang.md` 2.10).
fn is_variant<S: Terms>(kernel: &Kernel<'_, S>, id: TypeConId, given: usize) -> bool {
    let several = kernel
        .signature
        .type_con(id)
        .is_some_and(|decl| decl.ctors.len() >= 2);
    several && refines_no_index(kernel, id, given)
}

/// The constructor of a cell of `ty` that the `kept` of a shell writes:
/// `.Some(n)` is the constructor numbered `n` in its declaration, from 0
/// (`lang.md` 2.10). `None` for `.None`, and for any other value.
fn kept_arm<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    kept: &Value,
) -> Result<Option<CtorId>, Refusal> {
    let some = kernel.signature.builtins().ctor(Known::PreludeOptionSome);
    let kept = whnf(kernel, kept)?;
    let ValueKind::Ctor(id, args, ..) = kept.kind() else {
        return Ok(None);
    };
    let [_, number] = args.as_slice() else {
        return Ok(None);
    };
    if Some(*id) != some {
        return Ok(None);
    }
    let number = whnf(kernel, number)?;
    let ValueKind::Nat(number) = number.kind() else {
        return Ok(None);
    };
    let ty = whnf(kernel, ty)?;
    let ValueKind::TypeCon(type_con, ..) = ty.kind() else {
        return Ok(None);
    };
    let Ok(at) = usize::try_from(number) else {
        return Ok(None);
    };
    Ok(kernel
        .signature
        .type_con(*type_con)
        .and_then(|decl| decl.ctors.get(at).copied()))
}

/// The `kept` of a shell that keeps `ctor` beside its content, of a cell of
/// the `type` `type_con`: `.Some(n)`, `n` the number of `ctor` in its
/// declaration, and `.None` where `ctor` is `None` (`lang.md` 2.10).
fn kept_value<S: Terms>(
    kernel: &Kernel<'_, S>,
    type_con: Option<TypeConId>,
    ctor: Option<CtorId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let builtins = kernel.signature.builtins();
    let natural = named(kernel, builtins.type_con(Known::PreludeNatural), at)?;
    let natural = Value::new(ValueKind::type_con(natural, Few::new()));
    let (Some(ctor), Some(type_con)) = (ctor, type_con) else {
        let none = named(kernel, builtins.ctor(Known::PreludeOptionNone), at)?;
        return Ok(Value::new(ValueKind::ctor(none, few![natural])));
    };
    let some = named(kernel, builtins.ctor(Known::PreludeOptionSome), at)?;
    let Some(number) = kernel
        .signature
        .type_con(type_con)
        .and_then(|decl| decl.ctors.iter().position(|found| *found == ctor))
    else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let number = Value::new(ValueKind::Nat(BigUint::from(number)));
    Ok(Value::new(ValueKind::ctor(some, few![natural, number])))
}

/// The fields of the constructor `ctor` of a variant in weak head normal
/// form, at its parameters: the record a cell of it is where an access
/// states `ctor` (`lang.md` 2.10). `None` when `ty` is no variant, or
/// `ctor` is not one of its constructors.
fn arm_telescope<S: Terms>(kernel: &Kernel<'_, S>, ty: &Value, ctor: CtorId) -> Option<Telescope> {
    let ValueKind::TypeCon(id, args, instance) = ty.kind() else {
        return None;
    };
    let decl = kernel.signature.type_con(*id)?;
    if !is_variant(kernel, *id, args.len()) || !decl.ctors.contains(&ctor) {
        return None;
    }
    let fields = kernel.signature.ctor(ctor)?.own_fields;
    let base = crate::eval::former_env(kernel, *id, instance);
    Some(Telescope::of_term(base.extend(args), fields))
}

/// Which record a cell of type `ty` holding `content` is cut into
/// (`lang.md` 2.10): `Some(None)` where `ty` is no variant, the record of
/// its type; `Some(Some(ctor))` where it is a variant and `content` is
/// `.Initialized` of `ctor` applied, or `.Uninitialized` beside a shell that
/// keeps `ctor` (`kept`); `None` where it is a variant and `content` states
/// no constructor, or there is no content, as for a `Device`.
fn arm_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    content: Option<&Value>,
    kept: Option<CtorId>,
) -> Result<Option<Option<CtorId>>, Refusal> {
    let normal = whnf(kernel, ty)?;
    let ValueKind::TypeCon(id, args, ..) = normal.kind() else {
        return Ok(Some(None));
    };
    if !is_variant(kernel, *id, args.len()) {
        return Ok(Some(None));
    }
    let Some(content) = content else {
        return Ok(None);
    };
    let value = match held(kernel, content)? {
        Some(Held::Full(value)) => value,
        Some(Held::Empty) => return Ok(kept.map(Some)),
        None => return Ok(None),
    };
    let value = whnf(kernel, &value)?;
    Ok(match value.kind() {
        ValueKind::Ctor(ctor, ..) => Some(Some(*ctor)),
        _ => None,
    })
}

/// True when `value` computes to the constructor `ctor` applied.
fn is_ctor<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    ctor: CtorId,
) -> Result<bool, Refusal> {
    let normal = whnf(kernel, value)?;
    Ok(matches!(normal.kind(), ValueKind::Ctor(id, ..) if *id == ctor))
}

/// The fields of the one constructor of a `type` given `given` arguments,
/// its parameters and its indices, when it has exactly one, and how many
/// parameters the fields stand under. The constructor may refine an index:
/// the type of a field never names one (`lang.md` 2.10).
fn one_constructor<S: Terms>(
    kernel: &Kernel<'_, S>,
    id: TypeConId,
    given: usize,
) -> Option<(lus_term::ids::TelescopeId, usize)> {
    let decl = kernel.signature.type_con(id)?;
    let [only] = decl.ctors.as_slice() else {
        return None;
    };
    let ctor = kernel.signature.ctor(*only)?;
    let params = kernel.store.telescope_len(decl.own_params) as usize;
    let indices = kernel.store.telescope_len(decl.own_indices) as usize;
    (given == params.saturating_add(indices)).then_some((ctor.own_fields, params))
}

/// The value and the parameters left out of a some-type, given its fields: a
/// tuple type whose last field is named `self` and whose other fields are
/// erased (`lang.md` 2.3, 2.13). No field of the source has that name, so a
/// tuple written with erased fields and then one more is no some-type.
///
/// A some-type that typing computed says that it is one: no name of its
/// binders is one a source wrote.
fn some_type<'b, S: Terms>(
    kernel: &Kernel<'_, S>,
    telescope: &Telescope,
    fields: &'b [Binder],
) -> Option<(&'b Binder, &'b [Binder])> {
    let (last, left_out) = fields.split_last()?;
    let erased = left_out
        .iter()
        .all(|binder| binder.written == Written::Ghost);
    let named = match &telescope.made {
        Some(made) => made.some,
        None => {
            lus_term::read_set::note(|| {
                lus_term::read_set::Read::Table(lus_term::read_set::Table::SomeValue)
            });
            (kernel.some_value)(last.name)
        }
    };
    (named && erased).then_some((last, left_out))
}

/// Reads the type of a cell as a record, or `None` when it has no fields.
/// `arm` is the constructor of a variant whose fields are read: a cell of
/// a variant is the record of the constructor an access states, and only
/// that constructor need be seen (`lang.md` 2.9, 2.10). `None` reads a
/// record of one constructor or a tuple type.
fn record_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    arm: Option<CtorId>,
    at: Origin,
) -> Result<Option<Record>, Refusal> {
    let normal = whnf(kernel, ty)?;
    let mut inner = cx.clone();
    let mut outs = Vec::new();
    let found = match arm {
        Some(ctor) => {
            if !sees(kernel, ctor) {
                return Err(kernel.refuse(at, Why::Hidden));
            }
            arm_telescope(kernel, &normal, ctor)
        }
        None => {
            visible_here(kernel, &normal, at)?;
            telescope_of(kernel, &normal)
        }
    };
    let mut telescope = match found {
        Some(telescope) => telescope,
        None => return Ok(None),
    };
    // The cut of a cell of a some-type goes through to the fields of its
    // value. Any other tuple type is a record, cut field by field.
    if let ValueKind::TupleTy(some, _) = normal.kind() {
        let list = binders(kernel, some, Origin::CHECKER)?;
        if let Some((last, left_out)) = some_type(kernel, some, &list) {
            let mut opened = cx.clone();
            let mut vars = Vec::with_capacity(left_out.len());
            let mut types = Vec::with_capacity(left_out.len());
            for binder in left_out {
                let ty = binder_type(kernel, some, binder, &vars)?;
                vars.push(Value::var(opened.depth()));
                types.push(ty.clone());
                opened = opened.push(Local {
                    ty,
                    definition: None,
                });
            }
            let value_ty = binder_type(kernel, some, last, &vars)?;
            let value_ty = whnf(kernel, &value_ty)?;
            visible_here(kernel, &value_ty, at)?;
            // A value with no fields is no record: its cell is one cell.
            let Some(through) = telescope_of(kernel, &value_ty) else {
                return Ok(None);
            };
            telescope = through;
            inner = opened;
            outs = vars.into_iter().zip(types).collect();
        }
    }
    let fields = binders(kernel, &telescope, Origin::CHECKER)?;
    let mut vars: Vec<(Value, Value)> = Vec::with_capacity(fields.len());
    let mut classes = Vec::with_capacity(fields.len());
    for binder in &fields {
        let earlier: Vec<Value> = vars.iter().map(|(var, _)| var.clone()).collect();
        let ty = binder_type(kernel, &telescope, binder, &earlier)?;
        classes.push(class::field_held(
            kernel,
            &inner,
            Class::One,
            binder.written,
            &ty,
        )?);
        vars.push((Value::var(inner.depth()), ty.clone()));
        inner = inner.push(Local {
            ty,
            definition: None,
        });
    }
    let mut record = Record {
        arm,
        inner,
        outs,
        fields,
        vars,
        classes,
        mentions: Vec::new(),
    };
    record.mentions = mentions(kernel, cx, &record)?;
    Ok(Some(record))
}

/// What the type of each field mentions: a field or a parameter left out
/// that occurs in it after evaluation with definitions kept folded, directly
/// or through one it mentions (`lang.md` 2.10).
fn mentions<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    record: &Record,
) -> Result<Vec<Vec<Slot>>, Refusal> {
    let from = cx.depth();
    let upto = record.depth();
    let slot_at = |lvl: Lvl| {
        let number = lvl.0.checked_sub(from.0)? as usize;
        Some(if number < record.outs.len() {
            Slot::Out(number)
        } else {
            Slot::Field(number - record.outs.len())
        })
    };
    let direct = |kernel: &mut Kernel<'_, S>, ty: &Value| -> Result<BTreeSet<Slot>, Refusal> {
        let mut found = BTreeSet::new();
        occurring(kernel, ty, (from, upto), upto, &mut found)?;
        Ok(found.into_iter().filter_map(slot_at).collect())
    };
    // A parameter left out, and a field, mention only what stands before
    // them, so one pass in order closes the relation.
    let mut closed: BTreeMap<Slot, BTreeSet<Slot>> = BTreeMap::new();
    let slots = (0..record.outs.len())
        .map(Slot::Out)
        .chain((0..record.vars.len()).map(Slot::Field));
    for slot in slots {
        let Some((_, ty)) = record.slot(slot) else {
            continue;
        };
        let ty = ty.clone();
        let mut all = direct(kernel, &ty)?;
        for mentioned in all.clone() {
            if let Some(through) = closed.get(&mentioned) {
                all.extend(through.iter().copied());
            }
        }
        closed.insert(slot, all);
    }
    Ok((0..record.vars.len())
        .map(|number| {
            closed
                .get(&Slot::Field(number))
                .map(|all| all.iter().copied().collect())
                .unwrap_or_default()
        })
        .collect())
}

/// Adds to `found` every variable from `range.0` up to `range.1` that
/// occurs in `value`. A function type, a function and a tuple type are
/// opened under variables from `depth` on, so a variable their environment
/// holds and their terms never read is not counted. What a stuck `match` or
/// a local function holds is read by its environment, and a decided proof
/// by its goal at the arguments it is applied to.
///
/// # Cost
///
/// Walks `value` as a tree, once for each place it occurs in: a value that is
/// shared inside another is read again at each use, since nothing is memoised
/// between calls of it. A function type, a function and a tuple type are opened
/// under fresh variables, one [`crate::eval::open`] for each, and a variable that
/// a stuck `match` holds is read by [`free_indices`] on the term of that `match`,
/// with a memo table that is new at each stuck `match` met, so a value with many
/// stuck `match`es of one term reads that term once for each. A decided proof
/// costs one evaluation of its goal and one opening of it for each list of
/// arguments, as `crate::conv::decided_goal` reads it.
///
/// # Called by
///
/// [`crate::forms::mentions`], `crate::matching::read_in`.
pub(crate) fn occurring<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    range: (Lvl, Lvl),
    depth: Lvl,
    found: &mut BTreeSet<Lvl>,
) -> Result<(), Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let done = occurring_in(kernel, value, range, depth, found);
    leave(kernel);
    done
}

fn occurring_in<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    range: (Lvl, Lvl),
    depth: Lvl,
    found: &mut BTreeSet<Lvl>,
) -> Result<(), Refusal> {
    let mut spine_of: &[Elim] = &[];
    match value.kind() {
        ValueKind::Var(lvl, spine) => {
            if range.0 <= *lvl && *lvl < range.1 {
                found.insert(*lvl);
            }
            spine_of = spine;
        }
        ValueKind::Global(_, spine, ..) => spine_of = spine,
        // A decided proof is read by its goal: two proofs of one goal are
        // one value, so a local only its hypotheses read is not in it
        // (`lang.md` 2.6, 3.1). A spine its goal does not fit is read whole.
        ValueKind::Decided(id, spine) => match crate::conv::decided_goal(kernel, *id, spine)? {
            Some((goal, rest)) => {
                occurring(kernel, &goal, range, depth, found)?;
                spine_of = rest;
            }
            None => spine_of = spine,
        },
        ValueKind::Sort(..)
        | ValueKind::Nat(_)
        | ValueKind::Integer(..)
        | ValueKind::Str(_)
        | ValueKind::Bytes(_)
        | ValueKind::FrozenStr(_)
        | ValueKind::ConstantAt(_)
        | ValueKind::FrozenConstant(_) => {}
        ValueKind::Pi(telescope, closure, _) | ValueKind::Lam(telescope, closure) => {
            let vars = occurring_telescope(kernel, telescope, range, depth, found)?;
            let under = Lvl(depth.0.saturating_add(count(vars.len())));
            let body = eval::open(kernel, closure, &vars, Origin::CHECKER)?;
            occurring(kernel, &body, range, under, found)?;
        }
        ValueKind::TupleTy(telescope, _) => {
            occurring_telescope(kernel, telescope, range, depth, found)?;
        }
        ValueKind::Tuple(parts)
        | ValueKind::TypeCon(_, parts, ..)
        | ValueKind::Ctor(_, parts, ..) => {
            for part in parts {
                occurring(kernel, part, range, depth, found)?;
            }
        }
        ValueKind::Array(..)
        | ValueKind::Frame(_)
        | ValueKind::FieldAt(..)
        | ValueKind::ArmAt(..)
        | ValueKind::ValueAt(..)
        | ValueKind::FrozenValue(..) => {
            for part in value.memory_parts() {
                occurring(kernel, &part, range, depth, found)?;
            }
        }
        ValueKind::Fix(_, env, spine) => {
            for held in env.values() {
                occurring(kernel, &held, range, depth, found)?;
            }
            spine_of = spine;
        }
        ValueKind::Cast(cast) => {
            for part in value.memory_parts() {
                occurring(kernel, &part, range, depth, found)?;
            }
            spine_of = &cast.spine;
        }
        ValueKind::Proof(proof) => {
            for held in proof.env.values() {
                occurring(kernel, &held, range, depth, found)?;
            }
            spine_of = &proof.spine;
        }
    }
    for elim in spine_of {
        match elim {
            Elim::App(args) => {
                for arg in args {
                    occurring(kernel, arg, range, depth, found)?;
                }
            }
            Elim::Proj(_) => {}
            // A `match` that does not reduce holds the whole scope it was
            // made in, and reads only the locals its motive and branches
            // name: those are what it mentions (`lang.md` 2.6).
            Elim::Match(id, env) => {
                let term = Term::Match(*id);
                let mut memo = BTreeMap::new();
                for ix in free_indices(kernel, term, &mut memo)?.iter() {
                    if let Some(held) = env.get(Ix(*ix)) {
                        occurring(kernel, held, range, depth, found)?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// The de Bruijn indices that the node `term` names past its own binders,
/// each counted from the scope the node stands in. `memo` holds what is
/// known of the terms met.
///
/// # Cost
///
/// Walks the term once for each distinct subterm that `memo` does not hold yet,
/// and clones the set of indices of each child into its parent, so it is linear in
/// the number of distinct subterms times the number of free indices they carry.
/// Each call with a fresh `memo` reads the whole term again.
///
/// # Called by
///
/// [`crate::forms::occurring_in`].
pub(crate) fn free_indices<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    term: Term,
    memo: &mut BTreeMap<TermId, BTreeSet<u32>>,
) -> Result<BTreeSet<u32>, Refusal> {
    let store = kernel.store;
    if let Term::Var(ix) = term {
        return Ok(BTreeSet::from([ix.0]));
    }
    let Ok(children) = lus_term::children::children(store, kernel.signature, term) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let mut out = BTreeSet::new();
    for child in children {
        let inner = match memo.get(&child.term) {
            Some(known) => known.clone(),
            None => {
                let Some(node) = store.term(child.term) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                enter(kernel, Origin::CHECKER)?;
                let read = free_indices(kernel, node, memo);
                leave(kernel);
                let read = read?;
                memo.insert(child.term, read.clone());
                read
            }
        };
        out.extend(inner.iter().filter_map(|ix| ix.checked_sub(child.binders)));
    }
    Ok(out)
}

/// The types of the binders of a telescope, each under variables for the
/// ones before it, read by [`occurring`]. It gives the variables.
fn occurring_telescope<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    telescope: &Telescope,
    range: (Lvl, Lvl),
    depth: Lvl,
    found: &mut BTreeSet<Lvl>,
) -> Result<Vec<Value>, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let vars = fresh(depth, list.len());
    for (number, binder) in list.iter().enumerate() {
        let earlier = vars.get(..number).unwrap_or(&[]);
        let ty = binder_type(kernel, telescope, binder, earlier)?;
        let under = Lvl(depth.0.saturating_add(count(number)));
        occurring(kernel, &ty, range, under, found)?;
    }
    Ok(vars)
}

/// A length as a count of binders. No telescope is `u32::MAX` long.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

/// True when `candidate` is the type of the cell of field `number` of the
/// record (`lang.md` 2.10): the type of the field when it mentions nothing,
/// and otherwise a some-type, the tuple type of what it mentions, each
/// erased, in order, and of the field as its value.
fn is_cell_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    record: &Record,
    number: usize,
    candidate: &Value,
) -> Result<bool, Refusal> {
    let (Some((_, field_ty)), Some(field), Some(mentioned)) = (
        record.vars.get(number),
        record.fields.get(number),
        record.mentions.get(number),
    ) else {
        return Ok(false);
    };
    let depth = record.depth();
    if mentioned.is_empty() {
        return conv(kernel, depth, candidate, field_ty);
    }
    let candidate = whnf(kernel, candidate)?;
    let ValueKind::TupleTy(telescope, None) = candidate.kind() else {
        return Ok(false);
    };
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let Some((last, left_out)) = some_type(kernel, telescope, &list) else {
        return Ok(false);
    };
    if left_out.len() != mentioned.len() {
        return Ok(false);
    }
    let vars = fresh(depth, list.len());
    // Each thing mentioned is read as the binder that stands for it.
    let mut renamed: BTreeMap<Lvl, Value> = BTreeMap::new();
    for (place, (binder, slot)) in left_out.iter().zip(mentioned).enumerate() {
        let Some((var, ty)) = record.slot(*slot) else {
            return Ok(false);
        };
        let wanted = eval::substitute(kernel, ty, &renamed)?;
        let earlier = vars.get(..place).unwrap_or(&[]);
        let given = binder_type(kernel, telescope, binder, earlier)?;
        let under = Lvl(depth.0.saturating_add(count(place)));
        if !conv(kernel, under, &given, &wanted)? {
            return Ok(false);
        }
        if let (Some(lvl), Some(stands)) = (level_of(var), vars.get(place)) {
            renamed.insert(lvl, stands.clone());
        }
    }
    if last.written != field.written {
        return Ok(false);
    }
    let wanted = eval::substitute(kernel, field_ty, &renamed)?;
    let earlier = vars.get(..left_out.len()).unwrap_or(&[]);
    let given = binder_type(kernel, telescope, last, earlier)?;
    let under = Lvl(depth.0.saturating_add(count(left_out.len())));
    conv(kernel, under, &given, &wanted)
}

/// A binder of a tuple type that typing computed: its type is kept beside
/// it, so the term it names is one the store does not hold.
fn made_binder(name: lus_term::ids::Name, written: Written) -> Binder {
    Binder::new(name, TermId::new(u32::MAX), written, false)
}

/// The tuple type of fields of those types, in order, each under the
/// variables `first`, `first + 1`, and so on for the fields before it, with
/// what is written at the head of each.
fn made_tuple(binders: Vec<Binder>, first: Lvl, types: Vec<Value>, some: bool) -> Value {
    let telescope = Telescope::of_made(Made {
        binders,
        first,
        types,
        some,
    });
    Value::new(ValueKind::TupleTy(telescope, None))
}

/// The type of the cell of field `number` of the record (`lang.md` 2.10):
/// the type of the field when it mentions nothing, and otherwise a
/// some-type, the tuple type of what it mentions, each erased, in order,
/// and of the field as its value. It is the type [`is_cell_type`] accepts.
fn cell_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    record: &Record,
    number: usize,
    at: Origin,
) -> Result<Value, Refusal> {
    let (Some((_, field_ty)), Some(field), Some(mentioned)) = (
        record.vars.get(number),
        record.fields.get(number),
        record.mentions.get(number),
    ) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if mentioned.is_empty() {
        return Ok(field_ty.clone());
    }
    let first = eval::placeholders(kernel, count(mentioned.len() + 1), at)?;
    let mut renamed: BTreeMap<Lvl, Value> = BTreeMap::new();
    let mut made = Vec::with_capacity(mentioned.len() + 1);
    let mut types = Vec::with_capacity(mentioned.len() + 1);
    for (place, slot) in mentioned.iter().enumerate() {
        let Some((var, ty)) = record.slot(*slot) else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        types.push(eval::substitute(kernel, ty, &renamed)?);
        made.push(made_binder(field.name, Written::Ghost));
        if let Some(lvl) = level_of(var) {
            let stands = Value::var(Lvl(first.0.saturating_add(count(place))));
            renamed.insert(lvl, stands);
        }
    }
    types.push(eval::substitute(kernel, field_ty, &renamed)?);
    made.push(made_binder(field.name, field.written));
    Ok(made_tuple(made, first, types, true))
}

/// The value of a record that a full content holds: the parameters left
/// out, when its type is a some-type, and each field.
struct Instance {
    /// What each variable of the record stands for.
    values: BTreeMap<Lvl, Value>,
}

impl Instance {
    /// Reads `value`, a value of the type the record was read from.
    fn of<S: Terms>(
        kernel: &mut Kernel<'_, S>,
        record: &Record,
        value: &Value,
    ) -> Result<Instance, Refusal> {
        let at = Origin::CHECKER;
        let mut values = BTreeMap::new();
        let mut whole = value.clone();
        if !record.outs.is_empty() {
            for (number, (var, _)) in record.outs.iter().enumerate() {
                let given = eval::project(kernel, value, count(number), at)?;
                if let Some(lvl) = level_of(var) {
                    values.insert(lvl, given);
                }
            }
            whole = eval::project(kernel, value, count(record.outs.len()), at)?;
        }
        let whole = whnf(kernel, &whole)?;
        for (number, (var, _)) in record.vars.iter().enumerate() {
            let given = eval::project(kernel, &whole, count(number), at)?;
            if let Some(lvl) = level_of(var) {
                values.insert(lvl, given);
            }
        }
        Ok(Instance { values })
    }

    fn slot(&self, record: &Record, slot: Slot) -> Option<Value> {
        let (var, _) = record.slot(slot)?;
        self.values.get(&level_of(var)?).cloned()
    }
}

/// What a cut gives for one field that is not erased.
enum Piece {
    /// The token of the cut's former at the cell of a field in the program,
    /// by its number.
    Cell(usize),
    /// A `tracked` field of the content, by its number and the type it
    /// comes out at.
    Token(usize, Value),
}

/// What a cut takes apart (`lang.md` 2.10, 4.6).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Taken {
    /// An access to a record, with its content.
    Access,
    /// The `Device` of a record, the `type` `Device` of `device.lus`. It has no
    /// content, so its cut has no shell and gives no token.
    Device(TypeConId),
}

/// A token at a record taken apart: what a cut of it gives, and what a
/// mend to it takes.
struct Cutting {
    taken: Taken,
    record: Record,
    /// The value the content holds, or `None` for `.Uninitialized` and for a
    /// `Device`.
    instance: Option<Instance>,
    /// The value of the content that states the erased entries of the
    /// record: the content of the access for a cut, the content of the shell
    /// for a mend. `None` where it is `.Uninitialized`.
    stated: Option<Instance>,
    /// The address of the record.
    at: Value,
    /// The part of the token.
    part: Value,
    /// What stands for each field that is not erased, in order.
    pieces: Vec<Piece>,
}

/// Takes apart `Access(ty, at, content, part)`, or `Device(ty, at, part)`
/// when `content` is `None` (`lang.md` 2.10, 4.6). One token of the same
/// former stands for each field in the program, at the address of the
/// field and at the same part. The content of an access is `.Uninitialized` or
/// `.Initialized(v)` (`unreadable` otherwise). A `tracked` field of a full content
/// comes out as itself when the part is 1; below 1 only a token that has a
/// part does, at its part scaled by the part of the cell, and a content
/// that holds any other token is `Why::NoPart`. A `Device` has no content,
/// so nothing stands for a field that is a token; a record with no field in
/// the program is not cut (`unreadable`): its mend would make a `Device`
/// from nothing. `stated` is the content that states the erased entries,
/// the content of the shell for a mend; `None` takes `content`. `kept` is
/// the constructor the shell keeps, or the start names, where `stated` is
/// `.Uninitialized`.
///
/// A variant is cut into the fields of the constructor `stated` holds, or
/// `kept` names, and one that states none is not cut (`unreadable`). The content is then
/// `.Uninitialized` or of that same constructor: the shell keeps the tag, and
/// another constructor is written whole into the empty cell (`lang.md`
/// 2.10). A `Device` states no constructor, so the `Device` of a variant
/// is not cut.
fn cutting<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    (ty, at, content, part): (&Value, &Value, Option<&Value>, &Value),
    (stated, kept): (Option<&Value>, Option<CtorId>),
    unreadable: Why,
    origin: Origin,
) -> Result<Cutting, Refusal> {
    let taken = match content {
        Some(_) => Taken::Access,
        None => Taken::Device(named(
            kernel,
            kernel.signature.builtins().type_con(Known::DeviceDevice),
            origin,
        )?),
    };
    let Some(arm) = arm_of(kernel, ty, stated.or(content), kept)? else {
        return Err(kernel.refuse(origin, unreadable));
    };
    let Some(record) = record_of(kernel, cx, ty, arm, origin)? else {
        return Err(kernel.refuse(origin, unreadable));
    };
    let instance = match content {
        None => None,
        Some(content) => match held(kernel, content)? {
            Some(Held::Empty) => None,
            Some(Held::Full(value)) => {
                // A variant is of the constructor its shell keeps.
                if let Some(ctor) = arm
                    && !is_ctor(kernel, &value, ctor)?
                {
                    return Err(kernel.refuse(origin, unreadable));
                }
                Some(Instance::of(kernel, &record, &value)?)
            }
            None => return Err(kernel.refuse(origin, unreadable)),
        },
    };
    let stated = match stated.or(content) {
        Some(stated) => match held(kernel, stated)? {
            Some(Held::Full(value)) => Some(Instance::of(kernel, &record, &value)?),
            _ => None,
        },
        None => None,
    };
    let entire = match taken {
        Taken::Access => is_whole(kernel, cx.depth(), part)?,
        Taken::Device(_) => true,
    };
    let mut pieces = Vec::new();
    for (number, class) in record.classes.iter().enumerate() {
        match class {
            Class::Zero => {}
            Class::One | Class::Many => pieces.push(Piece::Cell(number)),
            // An empty cell holds no token, and a `Device` holds none.
            Class::Tracked => {
                let (Some(instance), Some((_, field_ty))) = (&instance, record.vars.get(number))
                else {
                    continue;
                };
                let token = eval::substitute(kernel, field_ty, &instance.values)?;
                let token = if entire {
                    token
                } else {
                    match scaled(kernel, cx, &token, part, origin)? {
                        Some(scaled) => scaled,
                        None => return Err(kernel.refuse(origin, Why::NoPart)),
                    }
                };
                pieces.push(Piece::Token(number, token));
            }
        }
    }
    if matches!(taken, Taken::Device(_)) && pieces.is_empty() {
        return Err(kernel.refuse(origin, unreadable));
    }
    Ok(Cutting {
        taken,
        record,
        instance,
        stated,
        at: at.clone(),
        part: part.clone(),
        pieces,
    })
}

/// The type, the address, the content and the part of a token a cut takes.
type TakenArgs = (Value, Value, Option<Value>, Value);

/// The arguments of the type `ty` of a token a cut takes, with the content
/// `None` for a `Device`; `None` when it is neither an `Access` nor a
/// `Device`.
fn taken_args<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<TakenArgs>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    if let Some(args) = arguments(kernel, ty, builtins.type_con(Known::DeviceDevice), 3)? {
        let [ty, at, part] = args.as_slice() else {
            return Ok(None);
        };
        return Ok(Some((ty.clone(), at.clone(), None, part.clone())));
    }
    let Some(args) = arguments(kernel, ty, builtins.global(Known::MemoryAccess), 4)? else {
        return Ok(None);
    };
    let [ty, at, content, part] = args.as_slice() else {
        return Ok(None);
    };
    Ok(Some((
        ty.clone(),
        at.clone(),
        Some(content.clone()),
        part.clone(),
    )))
}

/// The type of what the cut gives for `piece`: the token itself, or the
/// token of the cut's former at the cell of the field, at its address and
/// at the part of the record's.
fn piece_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cut: &Cutting,
    piece: &Piece,
    at: Origin,
) -> Result<Value, Refusal> {
    let number = match piece {
        Piece::Token(_, token) => return Ok(token.clone()),
        Piece::Cell(number) => *number,
    };
    let cell_ty = match at_stated(kernel, cut, number)? {
        Some(stated) => stated,
        None => cell_type(kernel, &cut.record, number, at)?,
    };
    let field_at = cut.record.field_at(&cut.at, number);
    match cut.taken {
        Taken::Device(device) => Ok(applied_to(
            device,
            vec![cell_ty, field_at, cut.part.clone()],
        )),
        Taken::Access => {
            let content = cell_content(kernel, cut, number, &cell_ty, at)?;
            access_to(kernel, [cell_ty, field_at, content, cut.part.clone()], at)
        }
    }
}

/// The type a token of type `token` comes out at from a content whose
/// access has the part `outer`, below 1: one of the five tokens that have a
/// part, an `Access`, an `Allocation`, a `Device`, a `Stake` or a `Seen`, or the
/// token of an allocator, at `part_product(outer, inner)`, and `None` for a token
/// with no part (`lang.md` 2.10, 4.7). Each takes its part last.
fn scaled<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    token: &Value,
    outer: &Value,
    at: Origin,
) -> Result<Option<Value>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let part_of = named(kernel, builtins.global(Known::MemoryPartProduct), at)?;
    let parted = [
        (builtins.global(Known::MemoryAccess).map(Former::Global), 4),
        (
            builtins.global(Known::MemoryAllocation).map(Former::Global),
            4,
        ),
        (builtins.type_con(Known::DeviceDevice).map(Former::Type), 3),
        (
            builtins.global(Known::InvariantStake).map(Former::Global),
            2,
        ),
        (builtins.global(Known::AtomicSeen).map(Former::Global), 3),
    ];
    for (former, arity) in parted {
        let (Some(id), Some(mut args)) = (former, arguments(kernel, token, former, arity)?) else {
            continue;
        };
        let Some(inner) = args.pop() else {
            continue;
        };
        args.push(applied_to(part_of, vec![outer.clone(), inner]));
        return Ok(Some(applied_to(id, args)));
    }
    if let Some((level, field, mut args)) = allocator_token(kernel, cx, token)? {
        let Some(inner) = args.pop() else {
            return Ok(None);
        };
        args.push(applied_to(part_of, vec![outer.clone(), inner]));
        let spine = few![Elim::Proj(field), Elim::App(args.into_iter().collect())];
        return Ok(Some(Value::new(ValueKind::Var(level, spine))));
    }
    Ok(None)
}

/// The place of the field `Owned` in the one constructor of `Allocator` of
/// `memory.lus`, after `Instance` and `State` (`lang.md` 4.7).
const OWNED: u32 = 2;

/// A token of an allocator, `A.Owned(instance, T, at, part)` with `A` a
/// variable of `cx` whose type is `Allocator` of `memory.lus`: the level of
/// `A`, the number of the field, and the four arguments. Such a token has a part,
/// its last argument, as an `Allocation` has: the record's `split` and `join`
/// are its moves (`lang.md` 4.7, 3.7).
///
/// # Cost
///
/// One [`whnf`] of `token`, and where it is a variable projected and
/// applied, one [`whnf`] of the type of that variable.
///
/// # Mirrors
///
/// `lus_core::check::tokens::allocator_token`, the token of an allocator
/// (`lang.md` 4.7).
///
/// # Called by
///
/// [`scaled`], and `crate::formation::Walk::open` for the judgment of parts.
pub(crate) fn allocator_token<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    token: &Value,
) -> Result<Option<(Lvl, u32, Vec<Value>)>, Refusal> {
    let Some(allocator) = kernel.signature.builtins().type_con(Known::MemoryAllocator) else {
        return Ok(None);
    };
    let normal = whnf(kernel, token)?;
    let ValueKind::Var(level, spine) = normal.kind() else {
        return Ok(None);
    };
    let [Elim::Proj(field), Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    if *field != OWNED || args.len() != 4 {
        return Ok(None);
    }
    let Some(record) = cx.at_level(*level).map(|local| local.ty.clone()) else {
        return Ok(None);
    };
    let record = whnf(kernel, &record)?;
    Ok(match record.kind() {
        ValueKind::TypeCon(id, ..) if *id == allocator => {
            Some((*level, *field, args.iter().cloned().collect()))
        }
        _ => None,
    })
}

/// True when a token of type `given`, read under `depth` variables, is
/// what the cut gives for `piece`.
fn fits<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    cut: &Cutting,
    piece: &Piece,
    given: &Value,
    at: Origin,
) -> Result<bool, Refusal> {
    let number = match piece {
        Piece::Token(_, token) => return conv(kernel, depth, given, token),
        Piece::Cell(number) => *number,
    };
    let (former, arity) = match cut.taken {
        Taken::Access => (
            kernel
                .signature
                .builtins()
                .global(Known::MemoryAccess)
                .map(Former::Global),
            4,
        ),
        Taken::Device(device) => (Some(Former::Type(device)), 3),
    };
    let Some(args) = arguments(kernel, given, former, arity)? else {
        return Ok(false);
    };
    let (cell_ty, cell_at, content, part) = match args.as_slice() {
        [cell_ty, cell_at, content, part] => (cell_ty, cell_at, Some(content), part),
        [cell_ty, cell_at, part] => (cell_ty, cell_at, None, part),
        _ => return Ok(false),
    };
    let is_cell = match at_stated(kernel, cut, number)? {
        Some(stated) => conv(kernel, depth, cell_ty, &stated)?,
        None => is_cell_type(kernel, &cut.record, number, cell_ty)?,
    };
    if !is_cell {
        return Ok(false);
    }
    let field_at = cut.record.field_at(&cut.at, number);
    if !conv(kernel, depth, cell_at, &field_at)? || !conv(kernel, depth, part, &cut.part)? {
        return Ok(false);
    }
    let Some(content) = content else {
        return Ok(true);
    };
    let wanted = cell_content(kernel, cut, number, cell_ty, at)?;
    conv(kernel, depth, content, &wanted)
}

/// The type of the cell of field `number` where its type mentions erased
/// entries only and a content states them (`lang.md` 2.10): the type of
/// the field at the values that content has there. `None` otherwise, and
/// the cell is of the type [`cell_type`] gives.
fn at_stated<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cut: &Cutting,
    number: usize,
) -> Result<Option<Value>, Refusal> {
    let (Some(stated), Some(mentioned), Some((_, field_ty))) = (
        &cut.stated,
        cut.record.mentions.get(number),
        cut.record.vars.get(number),
    ) else {
        return Ok(None);
    };
    let erased = |slot: &Slot| match slot {
        Slot::Out(_) => true,
        Slot::Field(field) => cut.record.classes.get(*field) == Some(&Class::Zero),
    };
    if mentioned.is_empty() || !mentioned.iter().all(erased) {
        return Ok(None);
    }
    eval::substitute(kernel, field_ty, &stated.values).map(Some)
}

/// The content of the cell of field `number`, of type `cell_ty`: `.Uninitialized`
/// in an empty record, and otherwise `.Initialized` of the field, with what its
/// type mentions before it when the cell has the type of a some-type.
fn cell_content<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cut: &Cutting,
    number: usize,
    cell_ty: &Value,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(instance) = &cut.instance else {
        return uninit(kernel, cell_ty, at);
    };
    let malformed = kernel.refuse(at, Why::Malformed);
    let field = instance
        .slot(&cut.record, Slot::Field(number))
        .ok_or(malformed)?;
    let mentioned = cut.record.mentions.get(number).ok_or(malformed)?;
    if mentioned.is_empty() || at_stated(kernel, cut, number)?.is_some() {
        return init(kernel, cell_ty, field, at);
    }
    let mut parts = Vec::with_capacity(mentioned.len() + 1);
    for slot in mentioned {
        parts.push(instance.slot(&cut.record, *slot).ok_or(malformed)?);
    }
    parts.push(field);
    init(
        kernel,
        cell_ty,
        Value::new(ValueKind::Tuple(parts.into())),
        at,
    )
}

// ---- typing ---------------------------------------------------------------------

/// A form that makes or takes a token stands in code only (rule 6 of
/// `lang.md` 1.3): never in an erased position.
fn in_code<S: Terms>(kernel: &Kernel<'_, S>, cx: &Context, at: Origin) -> Result<(), Refusal> {
    if cx.position() == Position::Erased {
        return Err(kernel.refuse(at, Why::Action));
    }
    Ok(())
}

/// A cell of a local lives in the frame, so it is made and ended where code
/// is: in a position that runs, outside a tracked function (`lang.md` 2.5,
/// 2.10).
fn in_frame<S: Terms>(kernel: &Kernel<'_, S>, cx: &Context, at: Origin) -> Result<(), Refusal> {
    if cx.position() != Position::Runtime || cx.in_tracked_function() {
        return Err(kernel.refuse(at, Why::Action));
    }
    Ok(())
}

/// The form a term is, when it is one.
///
/// # Cost
///
/// Constant time: two lookups in the store.
///
/// # Called by
///
/// [`crate::action::is_action_call`], `crate::action::binds_cell_in`,
/// `crate::running::in_code`, `crate::typing::let_body`,
/// [`crate::forms::checked`].
pub(crate) fn form_of<S: Terms>(kernel: &Kernel<'_, S>, term: TermId) -> Option<Form> {
    match kernel.store.term(term)? {
        Term::Form(id) => kernel.store.form(id),
        _ => None,
    }
}

/// The type of a form, read off its parts: a `Part` literal, the type of a
/// frame mark, the end of a cell, a cut, a mend, the address of a field, and
/// the two erased readings of a string literal. The cell of a local stands
/// as the value of a binding only (`Why::FrameMark` here).
///
/// # Cost
///
/// One step on the form, then the cost of what the form is made of: each part is
/// typed once, by [`crate::typing::type_of`] or [`crate::typing::check`]. The
/// address of a field, a cut and a mend read the type of the cell as a record by
/// `record_of`, which opens every field of the record, once for each form met,
/// and finds what each field's type mentions with one [`occurring`] per field:
/// so one `.field` costs at least the square of the number of fields of its
/// record, and a function that names `k` fields of a record of `f` fields reads
/// it `k` times. A path of fields is typed link by link, each link reading the
/// record again.
///
/// # Mirrors
///
/// `lus_core::check::tokens::form_type`, the type of a built-in form of memory
/// of `lang.md` 2.10 and 2.11.
///
/// # Called by
///
/// `crate::typing::type_of_term`.
pub(crate) fn type_of_form<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(form) = form_of(kernel, term) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    match form {
        Form::Frame(cell) => {
            let ty = type_of(kernel, &cx.erased(), cell)?;
            if arguments(kernel, &ty, builtins.global(Known::MemoryPointer), 1)?.is_none() {
                return Err(kernel.refuse_at(cell, Why::Mismatch));
            }
            let level = kernel.levels.fresh();
            Ok(Value::new(ValueKind::Sort(level, SortClass::Tracked)))
        }
        Form::End(frame, access) => end_type(kernel, cx, frame, access, at),
        Form::Field(record, field, _) => field_type(kernel, cx, record, (None, field), None, at),
        Form::Arm(cell, ctor, field) => field_type(kernel, cx, cell, (Some(ctor), field), None, at),
        Form::View(place, access) => view_type(kernel, cx, place, access, at),
        Form::Outer(place, field, proof) => outer_type(kernel, cx, (place, field, proof), at),
        Form::Mend(content, parts) => mend_type(kernel, cx, content, parts, at),
        Form::Empty(access, parts) => empty_type(kernel, cx, access, parts, at),
        Form::Sized(list, proof) => sized_type(kernel, cx, list, proof, at),
        // The literal is its bytes in an erased position only: in code it
        // is the address of them (`lang.md` 2.11).
        Form::Bytes(_) => {
            if cx.position() != Position::Erased {
                return Err(kernel.refuse(at, Why::ErasedUse));
            }
            let text = named(kernel, builtins.global(Known::EffectsText), at)?;
            Ok(Value::new(ValueKind::Global(text, Few::new(), None)))
        }
        // The literal is the address of its bytes, and nobody writes or
        // frees them (`lang.md` 2.11).
        Form::Frozen(id) => {
            let text = named(kernel, builtins.global(Known::EffectsText), at)?;
            let frozen = named(kernel, builtins.global(Known::MemoryFrozen), at)?;
            let text = Value::new(ValueKind::Global(text, Few::new(), None));
            let bytes = Value::new(ValueKind::Bytes(id));
            let content = init(kernel, &text, bytes, at)?;
            let literal = Value::new(ValueKind::Str(id));
            Ok(applied_to(frozen, vec![text, literal, content]))
        }
        // `.pointer` of a constant is the address of its value in read-only
        // static data (`lang.md` 2.15).
        Form::ConstantRef(global) => {
            let ty = constant_type(kernel, cx, global, at)?;
            let ref_type = named(kernel, builtins.global(Known::MemoryPointer), at)?;
            Ok(applied_to(ref_type, vec![ty]))
        }
        // The address of a constant comes with its `Frozen`, wherever it is
        // made: the cell holds the value of the constant, and nobody writes
        // or frees it (`lang.md` 2.15, 4.6). The content is `.Initialized` of the
        // name, as a type names the constant: the name is kept, and unfolds
        // to its value form, named at its type, where a step needs the
        // cells (2.10).
        Form::ConstantFrozen(global) => {
            let ty = constant_type(kernel, cx, global, at)?;
            let frozen = named(kernel, builtins.global(Known::MemoryFrozen), at)?;
            let held = Value::new(ValueKind::Global(global, Few::new(), None));
            let content = init(kernel, &ty, held, at)?;
            let address = Value::new(ValueKind::ConstantAt(global));
            Ok(applied_to(frozen, vec![ty, address, content]))
        }
        // `.pointer` of a key or of a local constant is the address of its
        // value in read-only static data, with the same `Frozen` as the
        // address of a top-level constant (`lang.md` 2.15, 4.6). Both are
        // typed by the type the address carries, which the value is checked
        // against: the own type of a list literal is a `List`, not the
        // array it is the value of.
        Form::ValueRef(ty, value) => {
            let ty = closed_value_type(kernel, cx, ty, value, at)?;
            let ref_type = named(kernel, builtins.global(Known::MemoryPointer), at)?;
            Ok(applied_to(ref_type, vec![ty]))
        }
        Form::ValueFrozen(ty, value) => {
            let ty = closed_value_type(kernel, cx, ty, value, at)?;
            let frozen = named(kernel, builtins.global(Known::MemoryFrozen), at)?;
            let held_value = eval(kernel, cx.env(), value)?;
            // A literal is the list of its full cells, and a key is a name
            // of an array, a list of contents already (`lang.md` 2.10).
            let held = crate::cells::named(kernel, cx, &held_value, &ty)?;
            let content = init(kernel, &ty, held, at)?;
            let address = Value::new(ValueKind::ValueAt(ty.clone(), held_value));
            Ok(applied_to(frozen, vec![ty, address, content]))
        }
        Form::Cut(access) => cut_type(kernel, cx, access, None, at),
        Form::Begin(place, access, ctor) => cut_type(kernel, cx, access, Some((place, ctor)), at),
        // The cell of a local is the cell of a binding: its frame mark is
        // taken by the end of that cell, in the body of the binding, and by
        // nothing else (`lang.md` 2.10). Anywhere else the mark has no end.
        Form::Cell(_) => Err(kernel.refuse(at, Why::FrameMark)),
    }
}

/// The type of the constant `global` (`lang.md` 2.15): a top-level definition
/// that is a value in the program. So it has a value, it is no function, and
/// its type is of class `linear` or `free`: what is erased is not in static data.
/// The name of a cell of static memory, and a declared value of type
/// `Pointer(T)`, is a constant whose value is the address it names: it is
/// declared with no body, and its type is a `Pointer`.
fn constant_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    global: GlobalId,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(decl) = kernel.signature.global(global) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let defined = decl.kind == GlobalKind::Def && decl.has_body();
    let named = decl.kind == GlobalKind::Extern
        && decl.lacks_body()
        && crate::statics::points_to(kernel, global)?.is_some();
    if !defined && !named {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    crate::ending::mention_in(kernel, cx, global, at)?;
    let ty = typing::global_type(kernel, global, lus_term::term::Range::empty(), at)?;
    let normal = whnf(kernel, &ty)?;
    if matches!(normal.kind(), ValueKind::Pi(..)) {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    match class::class_of(kernel, cx, &ty)? {
        Class4::One | Class4::Many => Ok(ty),
        _ => Err(kernel.refuse(at, Why::Class)),
    }
}

/// The type `ty` that `.pointer` of a key or of a local constant carries, as a
/// value, once checked (`lang.md` 2.15). It is a type of class `linear` or `free`
/// and no function, as the type of a top-level constant is: what is erased
/// is not in static data. The value is a value form in each copy of the
/// body, a key or a value form over keys, so each copy has the value to put
/// in static data, and it is checked against `ty`: a list literal is a value
/// of `Array(T, n)` when its length is `n` (2.10). In an erased position the
/// value is only typed.
fn closed_value_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: TermId,
    value: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    // In a type or a proof `constant` is not looked at (`lang.md` 2.15): the
    // value is a value form where the address is in code that runs, where
    // static data holds it.
    if cx.position() != Position::Erased
        && !typing::is_value_form(kernel, cx, value, typing::Forms::Key)?
    {
        return Err(kernel.refuse(at, Why::Const));
    }
    typing::is_type(kernel, &cx.erased(), ty)?;
    let ty = eval(kernel, cx.env(), ty)?;
    let normal = whnf(kernel, &ty)?;
    if matches!(normal.kind(), ValueKind::Pi(..)) {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    match class::class_of(kernel, cx, &ty)? {
        Class4::One | Class4::Many => {}
        _ => return Err(kernel.refuse(at, Why::Class)),
    }
    check(kernel, cx, value, &ty)?;
    Ok(ty)
}

/// The type of the cut by field of an access to a record (`lang.md` 2.10):
/// the tuple of what [`cutting`] gives for each field that is not erased, in
/// order, and of the shell of the record last. A field that is a token writes
/// no mark: an `Access` and a `Shell` are of class `tracked` by their type.
/// The cut of a `Device` has no shell (4.6).
fn cut_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    access: TermId,
    begin: Option<(TermId, CtorId)>,
    at: Origin,
) -> Result<Value, Refusal> {
    let (cut, (ty, record_at, content, part), kept) = cut_of(kernel, cx, access, begin, at)?;
    let length = cut.pieces.len() + usize::from(content.is_some());
    let first = eval::placeholders(kernel, count(length), at)?;
    let mut types = Vec::with_capacity(length);
    for piece in &cut.pieces {
        types.push(piece_type(kernel, &cut, piece, at)?);
    }
    // No piece of a cut speaks of another. The shell names the tokens
    // before it, by the variables of their binders.
    if let Some(content) = content {
        let vars = fresh(first, cut.pieces.len());
        types.push(shell_type(
            kernel,
            &cut,
            ([ty, record_at, content, part], kept),
            &vars,
            at,
        )?);
    }
    let name = lus_term::ids::Name(0);
    let made = types
        .iter()
        .map(|_| made_binder(name, Written::None))
        .collect();
    Ok(made_tuple(made, first, types, false))
}

/// Checks a form against the type `expected` that its place states, piece
/// by piece, and says whether `term` was one: the cell of a local, which
/// stands only as the value of a binding (`binding`), a cut, and the address
/// of a field.
///
/// # Cost
///
/// Nothing for a term that is none of the three forms. For the cell of a local,
/// a cut or the address of a field it checks the pieces one by one against the
/// type the place states: the cell reads its type once with
/// [`crate::typing::is_type`] and [`crate::eval::eval`], and a cut or a field
/// reads its record once with `record_of`, as [`type_of_form`] does.
///
/// # Called by
///
/// `crate::typing::check_in`.
pub(crate) fn checked<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
    binding: bool,
) -> Result<bool, Refusal> {
    let at = kernel.store.origin(term).unwrap_or(Origin::CHECKER);
    match form_of(kernel, term) {
        Some(Form::Cell(ty)) => {
            if !binding {
                return Err(kernel.refuse(at, Why::FrameMark));
            }
            check_cell(kernel, cx, ty, expected, at)?;
        }
        Some(Form::Cut(access)) => check_cut(kernel, cx, (access, None), expected, at)?,
        Some(Form::Begin(place, access, ctor)) => {
            check_cut(kernel, cx, (access, Some((place, ctor))), expected, at)?;
        }
        Some(Form::Field(record, field, _)) => {
            field_type(kernel, cx, record, (None, field), Some(expected), at)?;
        }
        Some(Form::Arm(cell, ctor, field)) => {
            field_type(kernel, cx, cell, (Some(ctor), field), Some(expected), at)?;
        }
        _ => return Ok(false),
    }
    Ok(true)
}

/// The binders of the tuple type a form is checked against, with nothing
/// written at the head of any, and their variables.
fn given_tuple<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    expected: &Value,
    at: Origin,
) -> Result<(Telescope, Vec<Binder>, Vec<Value>), Refusal> {
    let normal = whnf(kernel, expected)?;
    let ValueKind::TupleTy(telescope, None) = normal.kind() else {
        return Err(kernel.refuse(at, Why::Mismatch));
    };
    let list = binders(kernel, telescope, at)?;
    if list.iter().any(|binder| binder.written != Written::None) {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    let vars = fresh(cx.depth(), list.len());
    Ok((telescope.clone(), list, vars))
}

/// The cell of a local of type `ty` (`lang.md` 2.10): a type in the program.
/// It gives an address, the whole access to the cell, empty, and the frame
/// mark of the cell.
fn check_cell<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: TermId,
    expected: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    in_frame(kernel, cx, at)?;
    typing::is_type(kernel, &cx.erased(), ty)?;
    let ty = eval(kernel, cx.env(), ty)?;
    let in_program = matches!(
        class::class_of(kernel, cx, &ty)?.counted(),
        Class::One | Class::Many
    );
    if !in_program {
        return Err(kernel.refuse(at, Why::Cell));
    }
    let (telescope, list, vars) = given_tuple(kernel, cx, expected, at)?;
    let ([address, access, frame], Some(cell)) = (list.as_slice(), vars.first()) else {
        return Err(kernel.refuse(at, Why::Mismatch));
    };
    let depth = cx.depth();
    let wanted = [
        ref_to(kernel, ty.clone(), at)?,
        access_to(
            kernel,
            [
                ty.clone(),
                cell.clone(),
                uninit(kernel, &ty, at)?,
                whole(kernel, at)?,
            ],
            at,
        )?,
        Value::new(ValueKind::Frame(cell.clone())),
    ];
    for (number, (binder, wanted)) in [address, access, frame]
        .into_iter()
        .zip(&wanted)
        .enumerate()
    {
        let earlier = vars.get(..number).unwrap_or(&[]);
        let given = binder_type(kernel, &telescope, binder, earlier)?;
        let under = Lvl(depth.0.saturating_add(count(number)));
        if !conv(kernel, under, &given, wanted)? {
            return Err(kernel.refuse(at, Why::Mismatch));
        }
    }
    Ok(())
}

/// The end of the cell of a local (`lang.md` 2.10): the frame mark of the
/// cell, read off the binding of the cell itself, and the access to that
/// cell at part 1, with a content that may die: `.Uninitialized`, or of class `free`.
fn end_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    frame: TermId,
    access: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    in_frame(kernel, cx, at)?;
    if !is_frame_mark(kernel, cx, frame) {
        return Err(kernel.refuse_at(frame, Why::FrameMark));
    }
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let frame_ty = type_of(kernel, cx, frame)?;
    let frame_ty = whnf(kernel, &frame_ty)?;
    let ValueKind::Frame(cell) = frame_ty.kind() else {
        return Err(kernel.refuse_at(frame, Why::Mismatch));
    };
    let access_ty = type_of(kernel, cx, access)?;
    let Some(args) = arguments(kernel, &access_ty, builtins.global(Known::MemoryAccess), 4)? else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let [ty, access_at, content, part] = args.as_slice() else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let depth = cx.depth();
    if !conv(kernel, depth, access_at, cell)? {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    }
    if !is_whole(kernel, depth, part)? {
        return Err(kernel.refuse_at(access, Why::Whole));
    }
    let empty = matches!(held(kernel, content)?, Some(Held::Empty));
    if !empty && class::class_of(kernel, cx, ty)? != Class4::Many {
        return Err(kernel.refuse_at(access, Why::Dies));
    }
    match builtins.type_con(Known::PreludeUnit) {
        Some(unit) => Ok(Value::new(ValueKind::type_con(unit, Few::new()))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// True when `term` is the frame mark of a cell bound in scope: the field
/// [`CELL_FRAME`] of a variable that a binding of the cell of a local binds.
/// Such a variable stands for a value the form made, and typing knows the
/// binding by its value. A walk that reads the term again, in a context
/// that keeps the value and not the binding, is answered by the value.
fn is_frame_mark<S: Terms>(kernel: &Kernel<'_, S>, cx: &Context, term: TermId) -> bool {
    let store = kernel.store;
    let Some(Term::Proj(base, CELL_FRAME, _)) = store.term(term) else {
        return false;
    };
    let Some(Term::Var(ix)) = store.term(base) else {
        return false;
    };
    let Some(lvl) = Lvl::of_index(cx.depth(), ix) else {
        return false;
    };
    let made = cx
        .at_level(lvl)
        .and_then(|local| local.definition.as_ref())
        .and_then(level_of)
        .is_some_and(|made| made.0 >= FIRST_PLACEHOLDER);
    match cx.closedness(lvl) {
        Closedness::As(value, _) => made && matches!(form_of(kernel, value), Some(Form::Cell(_))),
        _ => made,
    }
}

/// Checks that the body of the binding of a cell of a local uses the binder
/// through its fields only, and the frame mark only as what an end takes
/// (`Why::FrameMark`): the mark is the right to end the cell, used by the
/// end of that cell and nowhere else (`lang.md` 2.10). That it is used once
/// is the count of uses.
///
/// # Cost
///
/// Walks the body of the binding once for each distinct pair of a term and the
/// index the binder has there, so linear in the size of the body, and `n`
/// binders under which a term is read multiply that: a term shared under `n`
/// binders is read `n` times. One [`crate::ending::parts_into`] for each node.
/// Typing calls it once for each binding whose value is the cell of a local, with
/// the whole rest of the block as the body.
///
/// # Mirrors
///
/// `lus_core::check::usage::Walk::cell_use`, the frame mark of a cell used by
/// its end only (`lang.md` 2.10).
///
/// # Called by
///
/// `crate::typing::let_body`.
pub(crate) fn frame_mark_ends<S: Terms>(
    kernel: &Kernel<'_, S>,
    body: TermId,
) -> Result<(), Refusal> {
    let store = kernel.store;
    // Each entry is a term and the index the binder has there.
    let mut todo: Vec<(TermId, u32)> = vec![(body, 0)];
    let mut seen: BTreeSet<(TermId, u32)> = BTreeSet::new();
    let mut parts = Vec::new();
    while let Some((term, binder)) = todo.pop() {
        if !seen.insert((term, binder)) {
            continue;
        }
        let Some(node) = store.term(term) else {
            return Err(kernel.refuse_at(term, Why::Malformed));
        };
        let is_binder = |part: TermId| store.term(part) == Some(Term::Var(Ix(binder)));
        match node {
            Term::Var(ix) if ix.0 == binder => {
                return Err(kernel.refuse_at(term, Why::FrameMark));
            }
            Term::Proj(base, field, _) if is_binder(base) => {
                if field == CELL_FRAME {
                    return Err(kernel.refuse_at(term, Why::FrameMark));
                }
                continue;
            }
            Term::Form(id) => {
                if let Some(Form::End(frame, access)) = store.form(id)
                    && let Some(Term::Proj(base, CELL_FRAME, _)) = store.term(frame)
                    && is_binder(base)
                {
                    todo.push((access, binder));
                    continue;
                }
            }
            // A decided hole is closed over the locals its goal and its
            // hypotheses mention and applied to them (`lang.md` section 3).
            // It uses none of them.
            Term::App(head, args) if matches!(store.term(head), Some(Term::Decided(_))) => {
                for &arg in store.terms(args) {
                    if !ending::in_scope_of_hole(store, head, arg) {
                        todo.push((arg, binder));
                    }
                }
                continue;
            }
            _ => {}
        }
        if ending::parts_into(store, kernel.signature, node, &mut parts).is_none() {
            return Err(kernel.refuse_at(term, Why::Malformed));
        }
        for part in &parts {
            if part.edge != ending::Edge::Closed {
                todo.push((part.term, binder.saturating_add(part.under)));
            }
        }
    }
    Ok(())
}

/// The address of a field (`lang.md` 2.10): from the `Pointer` of a record to
/// the `Pointer` of the cell of one of its fields in the program (`Why::Cell`
/// else). The type of the cell is checked against `expected` when the place
/// states one, and read off the field otherwise ([`cell_type`]).
///
/// The field is `(arm, number)`: with `arm` a constructor, the address is
/// of that field of that constructor in a cell of a variant, typed as the
/// field of a record of the fields of that constructor. It names the field
/// whatever the cell holds: only an access cut at that constructor is at it
/// (`lang.md` 2.10).
fn field_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    record: TermId,
    (arm, field): (Option<CtorId>, u32),
    expected: Option<&Value>,
    at: Origin,
) -> Result<Value, Refusal> {
    let reference = kernel.signature.builtins().global(Known::MemoryPointer);
    let record_ty = type_of(kernel, cx, record)?;
    let Some(args) = arguments(kernel, &record_ty, reference, 1)? else {
        return Err(kernel.refuse_at(record, Why::Mismatch));
    };
    let [pointee] = args.as_slice() else {
        return Err(kernel.refuse_at(record, Why::Mismatch));
    };
    let Some(read) = record_of(kernel, cx, pointee, arm, at)? else {
        return Err(kernel.refuse(at, Why::Cell));
    };
    let number = field as usize;
    let in_program = matches!(read.classes.get(number), Some(Class::One | Class::Many));
    if !in_program {
        return Err(kernel.refuse(at, Why::Cell));
    }
    match expected {
        Some(expected) => {
            let Some(args) = arguments(kernel, expected, reference, 1)? else {
                return Err(kernel.refuse(at, Why::Mismatch));
            };
            let [cell_ty] = args.as_slice() else {
                return Err(kernel.refuse(at, Why::Mismatch));
            };
            if !is_cell_type(kernel, &read, number, cell_ty)?
                && !at_some_values(kernel, &read, number, cell_ty)?
                && !full_cell(kernel, &read, number, cell_ty)?
            {
                return Err(kernel.refuse(at, Why::Mismatch));
            }
            Ok(expected.clone())
        }
        None => {
            let cell = cell_type(kernel, &read, number, at)?;
            ref_to(kernel, cell, at)
        }
    }
}

/// True when field `number` mentions erased entries only and `cell_ty` is
/// its type at some values of them (`lang.md` 2.10): the address of the
/// field is at the values an access to the record states, and a type that
/// writes the address names them in `cell_ty`. The values are read off
/// `cell_ty` first-order by [`bind_erased`], then the field's type at them
/// is compared by conversion.
fn at_some_values<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    read: &Record,
    number: usize,
    cell_ty: &Value,
) -> Result<bool, Refusal> {
    let (Some(mentioned), Some((_, field_ty))) = (read.mentions.get(number), read.vars.get(number))
    else {
        return Ok(false);
    };
    let mut erased = BTreeSet::new();
    for slot in mentioned {
        let zero = match slot {
            Slot::Out(_) => true,
            Slot::Field(field) => read.classes.get(*field) == Some(&Class::Zero),
        };
        let lvl = read.slot(*slot).and_then(|(var, _)| level_of(var));
        match (zero, lvl) {
            (true, Some(lvl)) => {
                erased.insert(lvl);
            }
            _ => return Ok(false),
        }
    }
    if erased.is_empty() {
        return Ok(false);
    }
    let depth = read.depth();
    let mut values = BTreeMap::new();
    if !bind_erased(kernel, depth, field_ty, cell_ty, &erased, &mut values)? {
        return Ok(false);
    }
    let at_values = eval::substitute(kernel, field_ty, &values)?;
    conv(kernel, depth, &at_values, cell_ty)
}

/// True when the cell of field `number` is of a some-type and `cell_ty` is
/// its full type at some values of what it leaves out (`lang.md` 2.10): the
/// address of the field at the full type an empty cell of it was taken to,
/// or a view states. Read as [`full_address`] reads it.
fn full_cell<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    read: &Record,
    number: usize,
    cell_ty: &Value,
) -> Result<bool, Refusal> {
    let (Some((_, field_ty)), Some(mentioned)) = (read.vars.get(number), read.mentions.get(number))
    else {
        return Ok(false);
    };
    if !mentioned.is_empty() {
        return Ok(false);
    }
    let pointed = whnf(kernel, field_ty)?;
    let ValueKind::TupleTy(telescope, None) = pointed.kind() else {
        return Ok(false);
    };
    let telescope = telescope.clone();
    let list = binders(kernel, &telescope, Origin::CHECKER)?;
    let Some((last, left)) = some_type(kernel, &telescope, &list) else {
        return Ok(false);
    };
    let (last, count_left) = (*last, left.len());
    let depth = read.depth();
    let vars = fresh(depth, count_left);
    let value_ty = binder_type(kernel, &telescope, &last, &vars)?;
    let erased: BTreeSet<Lvl> = vars.iter().filter_map(level_of).collect();
    let under = Lvl(depth.0.saturating_add(count(count_left)));
    let mut values = BTreeMap::new();
    if !bind_erased(kernel, under, &value_ty, cell_ty, &erased, &mut values)? {
        return Ok(false);
    }
    let at_values = eval::substitute(kernel, &value_ty, &values)?;
    conv(kernel, under, &at_values, cell_ty)
}

/// Binds the variables of `vars` in `pattern` so that it is `target`, read
/// first-order: a variable of `vars` takes what stands at its place, the
/// same head on both sides is read argument by argument, and anything else
/// is compared by conversion once what is bound is put in.
fn bind_erased<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    pattern: &Value,
    target: &Value,
    vars: &BTreeSet<Lvl>,
    out: &mut BTreeMap<Lvl, Value>,
) -> Result<bool, Refusal> {
    if let Some(lvl) = level_of(pattern).filter(|lvl| vars.contains(lvl)) {
        return match out.get(&lvl).cloned() {
            Some(bound) => conv(kernel, depth, &bound, target),
            None => {
                out.insert(lvl, target.clone());
                Ok(true)
            }
        };
    }
    let pairs: Option<Vec<(Value, Value)>> = match (pattern.kind(), target.kind()) {
        (ValueKind::Global(a, left, ..), ValueKind::Global(b, right, ..)) if a == b => {
            spine_pairs(left, right)
        }
        (ValueKind::Var(a, left), ValueKind::Var(b, right)) if a == b => spine_pairs(left, right),
        (ValueKind::TypeCon(a, left, ..), ValueKind::TypeCon(b, right, ..)) if a == b => {
            Some(left.iter().cloned().zip(right.iter().cloned()).collect())
        }
        (ValueKind::Ctor(a, left, ..), ValueKind::Ctor(b, right, ..)) if a == b => {
            Some(left.iter().cloned().zip(right.iter().cloned()).collect())
        }
        // A tuple is read entry by entry: the arguments of a task are one
        // (`lang.md` 2.10, 4.11).
        (ValueKind::Tuple(left), ValueKind::Tuple(right)) if left.len() == right.len() => {
            Some(left.iter().cloned().zip(right.iter().cloned()).collect())
        }
        // An array is read by its element and its length: the length of a
        // buffer is the erased field its address names (`lang.md` 2.10).
        (ValueKind::Array(elem, len), ValueKind::Array(other, count)) => Some(vec![
            (elem.clone(), other.clone()),
            (len.clone(), count.clone()),
        ]),
        _ => None,
    };
    if let Some(pairs) = pairs {
        for (left, right) in &pairs {
            if !bind_erased(kernel, depth, left, right, vars, out)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    let put = eval::substitute(kernel, pattern, out)?;
    if conv(kernel, depth, &put, target)? {
        return Ok(true);
    }
    // The two may meet only once a definition is unfolded on one side.
    let (opened, reached) = (whnf(kernel, pattern)?, whnf(kernel, target)?);
    let moved = !std::ptr::eq(opened.kind(), pattern.kind())
        || !std::ptr::eq(reached.kind(), target.kind());
    if moved && same_head(&opened, &reached) {
        return bind_erased(kernel, depth, &opened, &reached, vars, out);
    }
    Ok(false)
}

/// Whether two values have one head that [`bind_erased`] reads argument by
/// argument.
fn same_head(one: &Value, other: &Value) -> bool {
    match (one.kind(), other.kind()) {
        (ValueKind::Global(a, ..), ValueKind::Global(b, ..)) => a == b,
        (ValueKind::Var(a, _), ValueKind::Var(b, _)) => a == b,
        (ValueKind::TypeCon(a, ..), ValueKind::TypeCon(b, ..)) => a == b,
        (ValueKind::Ctor(a, ..), ValueKind::Ctor(b, ..)) => a == b,
        _ => false,
    }
}

/// The arguments of two spines side by side, where both are calls of the
/// same lengths and projections of the same fields; `None` otherwise.
fn spine_pairs(left: &[Elim], right: &[Elim]) -> Option<Vec<(Value, Value)>> {
    if left.len() != right.len() {
        return None;
    }
    let mut pairs = Vec::new();
    for (one, other) in left.iter().zip(right) {
        match (one, other) {
            (Elim::App(xs), Elim::App(ys)) if xs.len() == ys.len() => {
                pairs.extend(xs.iter().cloned().zip(ys.iter().cloned()));
            }
            (Elim::Proj(x), Elim::Proj(y)) if x == y => {}
            _ => return None,
        }
    }
    Some(pairs)
}

/// True where `expected` is `Pointer(F(p))`, the type of `term` is `Pointer(S)` of
/// a some-type `S`, and `F(p)` is the value of `S` at some values of the
/// parameters it leaves out (`lang.md` 2.10). It is the address of a cell of
/// `S` in the type of a token at the full type, which `Empty` or a view made:
/// the token says which values, and the address is one number at each. The
/// values are read off `F(p)` by [`bind_erased`], and the type at them is
/// compared by conversion.
///
/// # Cost
///
/// One typing of `term`, a few `whnf`, one first-order walk of the type of
/// the value against `F(p)`, and one conversion.
///
/// # Called by
///
/// `crate::typing::app_type`, for an argument that stands erased.
pub(crate) fn full_address<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<bool, Refusal> {
    let reference = kernel.signature.builtins().global(Known::MemoryPointer);
    let Some(wanted) = arguments(kernel, expected, reference, 1)? else {
        return Ok(false);
    };
    let [wanted] = wanted.as_slice() else {
        return Ok(false);
    };
    let found = type_of(kernel, cx, term)?;
    let Some(pointed) = arguments(kernel, &found, reference, 1)? else {
        return Ok(false);
    };
    let [pointed] = pointed.as_slice() else {
        return Ok(false);
    };
    let pointed = whnf(kernel, pointed)?;
    let ValueKind::TupleTy(telescope, None) = pointed.kind() else {
        return Ok(false);
    };
    let telescope = telescope.clone();
    let list = binders(kernel, &telescope, Origin::CHECKER)?;
    let Some((last, left)) = some_type(kernel, &telescope, &list) else {
        return Ok(false);
    };
    let (last, count_left) = (*last, left.len());
    let depth = cx.depth();
    let vars = fresh(depth, count_left);
    let value_ty = binder_type(kernel, &telescope, &last, &vars)?;
    let erased: BTreeSet<Lvl> = vars.iter().filter_map(level_of).collect();
    let under = Lvl(depth.0.saturating_add(count(count_left)));
    let mut values = BTreeMap::new();
    if !bind_erased(kernel, under, &value_ty, wanted, &erased, &mut values)? {
        return Ok(false);
    }
    let at_values = eval::substitute(kernel, &value_ty, &values)?;
    conv(kernel, under, &at_values, wanted)
}

/// The type of a view (`lang.md` 2.10, 3.4): an address of a cell of a
/// some-type, the tuple of the parameters left out and the value, read at the
/// parameters a value packs, where an access to that same address, or the
/// shell of its cut, states that the cell holds `.Initialized(value)`; or at the
/// full type an access at that address has, which `Empty` gave. Its type is a `Pointer` of the type of the
/// value's last field with each parameter left out the field of `value` at
/// its place. The access is read erased: the view mentions it and takes
/// nothing.
/// `Outer(at, field, proof)`, C's `container_of` (`lang.md` 2.10): `at`
/// runs; `field` is the address of a field of a record, written as the
/// form `Field` or `Arm`, of the type of `at`; `proof` says that `at` is
/// it. The two stand erased. It is a `Pointer` of the record, and computes
/// to the record's address ([`crate::eval::eval`]).
fn outer_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    (place, field, proof): (TermId, TermId, TermId),
    at: Origin,
) -> Result<Value, Refusal> {
    let place_ty = type_of(kernel, cx, place)?;
    let erased = cx.erased();
    let field_ty = type_of(kernel, &erased, field)?;
    if !conv(kernel, cx.depth(), &place_ty, &field_ty)? {
        return Err(kernel.refuse_at(field, Why::Mismatch));
    }
    let record = match form_of(kernel, field) {
        Some(Form::Field(record, ..) | Form::Arm(record, ..)) => record,
        _ => return Err(kernel.refuse_at(field, Why::Malformed)),
    };
    let record_ty = type_of(kernel, &erased, record)?;
    let equal = named(
        kernel,
        kernel.signature.builtins().type_con(Known::PreludeEqual),
        at,
    )?;
    let sides = vec![
        place_ty,
        eval(kernel, cx.env(), place)?,
        eval(kernel, cx.env(), field)?,
    ];
    check(kernel, &erased, proof, &applied_to(equal, sides))?;
    Ok(record_ty)
}

fn view_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    place: TermId,
    access: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let reference = kernel.signature.builtins().global(Known::MemoryPointer);
    let place_ty = type_of(kernel, cx, place)?;
    let Some(args) = arguments(kernel, &place_ty, reference, 1)? else {
        return Err(kernel.refuse_at(place, Why::Mismatch));
    };
    let [pointee] = args.as_slice() else {
        return Err(kernel.refuse_at(place, Why::Mismatch));
    };
    let pointee = whnf(kernel, pointee)?;
    let ValueKind::TupleTy(some, _) = pointee.kind() else {
        return Err(kernel.refuse_at(place, Why::Mismatch));
    };
    let some = some.clone();
    let list = binders(kernel, &some, Origin::CHECKER)?;
    let Some((last, left)) = some_type(kernel, &some, &list) else {
        return Err(kernel.refuse_at(place, Why::Mismatch));
    };
    let (last, count) = (*last, left.len());
    // The access to the cell, or the shell of its cut: either states the
    // content, and the shell keeps the erased fields at it (`lang.md` 2.10).
    let access_ty = type_of(kernel, &cx.erased(), access)?;
    let shell = kernel.signature.builtins().global(Known::MemoryShell);
    let stated = match taken_args(kernel, &access_ty)? {
        Some((ty, record_at, Some(content), _)) => Some((ty, record_at, content)),
        _ => match arguments(kernel, &access_ty, shell, 6)?.as_deref() {
            Some([ty, record_at, content, ..]) => {
                Some((ty.clone(), record_at.clone(), content.clone()))
            }
            _ => None,
        },
    };
    let Some((token_ty, record_at, content)) = stated else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let address = eval(kernel, cx.env(), place)?;
    if !conv(kernel, cx.depth(), &record_at, &address)? {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    }
    // An access at the full type, which an empty cell was taken to, says
    // which type the cell has: the address is at that one.
    if !conv(kernel, cx.depth(), &token_ty, &pointee)? {
        return ref_to(kernel, token_ty, at);
    }
    let init = kernel
        .signature
        .builtins()
        .ctor(Known::PreludeContentInitialized);
    let content = whnf(kernel, &content)?;
    let value = match content.kind() {
        ValueKind::Ctor(id, fields, ..) if Some(*id) == init => match fields.as_slice() {
            [_, value] => value.clone(),
            _ => return Err(kernel.refuse_at(access, Why::Mismatch)),
        },
        _ => return Err(kernel.refuse_at(access, Why::Mismatch)),
    };
    let mut packed = Vec::with_capacity(count);
    for field in 0..count {
        let field = u32::try_from(field).unwrap_or(u32::MAX);
        packed.push(eval::project(kernel, &value, field, at)?);
    }
    let inner = binder_type(kernel, &some, &last, &packed)?;
    ref_to(kernel, inner, at)
}

/// The cut by field of an access to a record (`lang.md` 2.10), checked
/// against the tuple type its place states: what [`cutting`] gives for each
/// field that is not erased, in order, then the shell of the record, which
/// names the tokens before it. The cut of a `Device` has no shell (4.6).
fn check_cut<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    (access, begin): (TermId, Option<(TermId, CtorId)>),
    expected: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    let (cut, (ty, record_at, content, part), kept) = cut_of(kernel, cx, access, begin, at)?;
    let (telescope, list, vars) = given_tuple(kernel, cx, expected, at)?;
    let (fields, shell) = match content {
        Some(_) => match list.split_last() {
            Some((shell, fields)) => (fields, Some(shell)),
            None => return Err(kernel.refuse(at, Why::Mismatch)),
        },
        None => (list.as_slice(), None),
    };
    if fields.len() != cut.pieces.len() {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    // Each piece is read under the variables of the pieces before it. No
    // piece of a cut speaks of another, so a type that names one of them
    // converts with none.
    let under = Lvl(cx.depth().0.saturating_add(count(list.len())));
    for (number, (binder, piece)) in fields.iter().zip(&cut.pieces).enumerate() {
        let earlier = vars.get(..number).unwrap_or(&[]);
        let given = binder_type(kernel, &telescope, binder, earlier)?;
        let mut named = BTreeSet::new();
        occurring(kernel, &given, (cx.depth(), under), under, &mut named)?;
        if !named.is_empty() || !fits(kernel, under, &cut, piece, &given, at)? {
            return Err(kernel.refuse(at, Why::Mismatch));
        }
    }
    // The shell names the tokens of the cut by the variables of their
    // binders: no other cut gave them (`lang.md` 2.10).
    if let (Some(shell), Some(content)) = (shell, content) {
        let earlier = vars.get(..fields.len()).unwrap_or(&[]);
        let wanted = shell_type(
            kernel,
            &cut,
            ([ty, record_at, content, part], kept),
            earlier,
            at,
        )?;
        let given = binder_type(kernel, &telescope, shell, earlier)?;
        if !conv(kernel, under, &given, &wanted)? {
            return Err(kernel.refuse(at, Why::Mismatch));
        }
    }
    Ok(())
}

/// What the cut of `access` takes and cuts, and the `kept` of its shell: a
/// `Cut` where `begin` is `None`, and the start of the constructor of
/// `begin` at its address otherwise (`lang.md` 2.10). A start takes the
/// whole access to an empty cell at that address, and cuts it at a
/// constructor of the type of the cell, seen here, which the shell of a
/// variant keeps.
fn cut_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    access: TermId,
    begin: Option<(TermId, CtorId)>,
    at: Origin,
) -> Result<(Cutting, TakenArgs, Value), Refusal> {
    in_code(kernel, cx, at)?;
    let access_ty = type_of(kernel, cx, access)?;
    let Some((ty, record_at, content, part)) = taken_args(kernel, &access_ty)? else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let Some((place, ctor)) = begin else {
        let taken = (&ty, &record_at, content.as_ref(), &part);
        let cut = cutting(kernel, cx, taken, (None, None), Why::Cut, at)?;
        let kept = kept_value(kernel, None, None, at)?;
        return Ok((cut, (ty, record_at, content, part), kept));
    };
    let Some(content_value) = content.as_ref() else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let depth = cx.depth();
    if !matches!(held(kernel, content_value)?, Some(Held::Empty))
        || !is_whole(kernel, depth, &part)?
    {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    }
    let pointer = ref_to(kernel, ty.clone(), at)?;
    check(kernel, cx, place, &pointer)?;
    let address = eval(kernel, cx.env(), place)?;
    if !conv(kernel, depth, &address, &record_at)? {
        return Err(kernel.refuse_at(place, Why::Mismatch));
    }
    let normal = whnf(kernel, &ty)?;
    let ValueKind::TypeCon(type_con, args, ..) = normal.kind() else {
        return Err(kernel.refuse(at, Why::Cut));
    };
    let (type_con, given) = (*type_con, args.len());
    let owns = kernel
        .signature
        .type_con(type_con)
        .is_some_and(|decl| decl.ctors.contains(&ctor));
    if !owns {
        return Err(kernel.refuse(at, Why::Cut));
    }
    if !sees(kernel, ctor) {
        return Err(kernel.refuse(at, Why::Hidden));
    }
    // A record keeps no constructor: its one is the type's.
    let kept = is_variant(kernel, type_con, given).then_some(ctor);
    let taken = (&ty, &record_at, content.as_ref(), &part);
    let cut = cutting(kernel, cx, taken, (None, kept), Why::Cut, at)?;
    let kept = kept_value(kernel, Some(type_con), kept, at)?;
    Ok((cut, (ty, record_at, content, part), kept))
}

/// `Shell(ty, at, content, part, taken, kept)`, the shell the cut `cut`
/// gives beside its pieces, whose variables are `vars` (`lang.md` 2.10).
/// `kept` is the constructor it keeps beside an empty content. `taken`
/// is the `List` of `Piece` of `memory.lus` that holds `.Piece(T, x)` for
/// each token that comes out and is not fixed by its type
/// ([`fixed_by_type`]), in the order of the fields, `T` its type and `x` the
/// variable of its piece.
fn shell_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cut: &Cutting,
    ([ty, record_at, content, part], kept): ([Value; 4], Value),
    vars: &[Value],
    at: Origin,
) -> Result<Value, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let (Some(shell), Some(named), Some(one), Some(nil), Some(cons)) = (
        builtins.global(Known::MemoryShell),
        builtins.type_con(Known::MemoryPiece),
        builtins.ctor(Known::MemoryPiecePiece),
        builtins.ctor(Known::PreludeListNil),
        builtins.ctor(Known::PreludeListPrepend),
    ) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let elem = Value::new(ValueKind::type_con(named, Few::new()));
    let mut taken = Value::new(ValueKind::ctor(nil, few![elem.clone()]));
    for (piece, var) in cut.pieces.iter().zip(vars).rev() {
        let Piece::Token(_, token) = piece else {
            continue;
        };
        if fixed_by_type(kernel, token)? {
            continue;
        }
        let head = Value::new(ValueKind::ctor(one, few![token.clone(), var.clone()]));
        taken = Value::new(ValueKind::ctor(cons, few![elem.clone(), head, taken]));
    }
    Ok(applied_to(
        shell,
        vec![ty, record_at, content, part, taken, kept],
    ))
}

/// The mend of an access to a record (`lang.md` 2.10): the content it has
/// then, the shell, and what the cut of that content gives for each field
/// that is not erased, in order (`Why::Mend` else). The content is a value
/// of `Content` of the type of the record, its erased fields included.
/// Either it is the content of the shell, and the mend gives it back at the
/// part of the shell, or the part is 1 (`Why::Whole` else). A variant is
/// mended to the constructor the content of its shell states, or to
/// `.Uninitialized`, and to no other ([`cutting`]). Each token given back holds
/// what the content says of its field ([`tokens_held`]).
fn mend_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    content: TermId,
    parts: Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    in_code(kernel, cx, at)?;
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let parts = kernel.store.terms(parts);
    let Some((&shell, fields)) = parts.split_first() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let shell_ty = type_of(kernel, cx, shell)?;
    // The mend of a `Device` has no shell: every part is the `Device` of a
    // field, and what stands first is the address of the record.
    if let Some(first) = arguments(kernel, &shell_ty, builtins.type_con(Known::DeviceDevice), 3)? {
        return mend_device_type(kernel, cx, content, parts, &first, at);
    }
    let Some(args) = arguments(kernel, &shell_ty, builtins.global(Known::MemoryShell), 6)? else {
        return Err(kernel.refuse_at(shell, Why::Mismatch));
    };
    let [ty, record_at, cut_content, part, taken_list, kept] = args.as_slice() else {
        return Err(kernel.refuse_at(shell, Why::Mismatch));
    };
    let Some(content_former) = builtins.type_con(Known::PreludeContent) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let content_ty = Value::new(ValueKind::type_con(content_former, few![ty.clone()]));
    check(kernel, &cx.erased(), content, &content_ty)?;
    let content = eval(kernel, cx.env(), content)?;
    let depth = cx.depth();
    if !is_whole(kernel, depth, part)? && !conv(kernel, depth, &content, cut_content)? {
        return Err(kernel.refuse(at, Why::Whole));
    }
    let kept = kept_arm(kernel, ty, kept)?;
    let taken = (ty, record_at, Some(&content), part);
    let cut = cutting(kernel, cx, taken, (Some(cut_content), kept), Why::Mend, at)?;
    mended(kernel, cx, &cut, fields, at)?;
    tokens_held(kernel, cx, &cut, fields, taken_list)?;
    access_to(
        kernel,
        [ty.clone(), record_at.clone(), content, part.clone()],
        at,
    )
}

/// `Empty(access, some, params)` (`lang.md` 2.10): an empty cell of a
/// some-type is an empty cell of its full type at any values of the
/// parameters it leaves out, and back; a full cell is one at the values its
/// content packs. `access` is at the some-type or at the full type at
/// `params`, each value checked against the type of its parameter; the
/// access at the other type has the same address and part. An empty cell
/// says `.Uninitialized` of that type. A full cell of the some-type, whose content
/// packs `params` and then a value, says `.Initialized` of that value at the full
/// type; a full cell of the full type says `.Initialized` of `params` and its value
/// at the some-type.
fn empty_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    access: TermId,
    parts: Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    in_code(kernel, cx, at)?;
    let parts = kernel.store.terms(parts).to_vec();
    let Some((&some, params)) = parts.split_first() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let access_ty = type_of(kernel, cx, access)?;
    let Some((ty, record_at, Some(content), part)) = taken_args(kernel, &access_ty)? else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let Some(content) = held(kernel, &content)? else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let erased = cx.erased();
    let some_ty = eval(kernel, cx.env(), some)?;
    let normal = whnf(kernel, &some_ty)?;
    let ValueKind::TupleTy(telescope, None) = normal.kind() else {
        return Err(kernel.refuse_at(some, Why::Mismatch));
    };
    let telescope = telescope.clone();
    let list = binders(kernel, &telescope, at)?;
    let Some((last, left)) = some_type(kernel, &telescope, &list) else {
        return Err(kernel.refuse_at(some, Why::Mismatch));
    };
    let (last, left) = (*last, left.to_vec());
    if left.len() != params.len() {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let mut values = Vec::with_capacity(params.len());
    for (binder, &param) in left.iter().zip(params) {
        let ty = binder_type(kernel, &telescope, binder, &values)?;
        check(kernel, &erased, param, &ty)?;
        values.push(eval(kernel, cx.env(), param)?);
    }
    let full = binder_type(kernel, &telescope, &last, &values)?;
    let depth = cx.depth();
    let to_full = if conv(kernel, depth, &ty, &some_ty)? {
        true
    } else if conv(kernel, depth, &ty, &full)? {
        false
    } else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let other = match to_full {
        true => full,
        false => some_ty,
    };
    let content = match content {
        Held::Empty => uninit(kernel, &other, at)?,
        // A full cell is taken only at the parameters its content packs,
        // and its value is of the full type there (`lang.md` 2.10).
        Held::Full(packed) if to_full => {
            for (field, value) in values.iter().enumerate() {
                let field = u32::try_from(field).map_err(|_| kernel.refuse(at, Why::Limit))?;
                let packs = eval::project(kernel, &packed, field, at)?;
                if !conv(kernel, depth, &packs, value)? {
                    return Err(kernel.refuse_at(access, Why::Mismatch));
                }
            }
            let field = u32::try_from(values.len()).map_err(|_| kernel.refuse(at, Why::Limit))?;
            let value = eval::project(kernel, &packed, field, at)?;
            init(kernel, &other, value, at)?
        }
        Held::Full(value) => {
            let mut packed: Vec<Value> = values;
            packed.push(value);
            let packed = Value::new(ValueKind::Tuple(packed.into()));
            init(kernel, &other, packed, at)?
        }
    };
    access_to(kernel, [other, record_at, content, part], at)
}

/// The mend of the `Device` of a record (`lang.md` 4.6): the address of
/// the record, and the `Device` of each field in the program, in order,
/// all at one part (`Why::Mend` else). It gives the `Device` of the record
/// at that part. `first` are the arguments of the type of the first part.
fn mend_device_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    record: TermId,
    parts: &[TermId],
    first: &[Value],
    at: Origin,
) -> Result<Value, Refusal> {
    let reference = kernel.signature.builtins().global(Known::MemoryPointer);
    let record_ty = type_of(kernel, &cx.erased(), record)?;
    let Some(pointed) = arguments(kernel, &record_ty, reference, 1)? else {
        return Err(kernel.refuse_at(record, Why::Mismatch));
    };
    let ([ty], [_, _, part]) = (pointed.as_slice(), first) else {
        return Err(kernel.refuse_at(record, Why::Mismatch));
    };
    let record_at = eval(kernel, cx.env(), record)?;
    let cut = cutting(
        kernel,
        cx,
        (ty, &record_at, None, part),
        (None, None),
        Why::Mend,
        at,
    )?;
    mended(kernel, cx, &cut, parts, at)?;
    let Taken::Device(device) = cut.taken else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    Ok(applied_to(
        device,
        vec![ty.clone(), record_at, part.clone()],
    ))
}

/// Checks the parts given to a mend against what the cut gives, one for
/// each, in order (`lang.md` 2.10, 4.6; `Why::Mend` else).
fn mended<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    cut: &Cutting,
    parts: &[TermId],
    at: Origin,
) -> Result<(), Refusal> {
    if parts.len() != cut.pieces.len() {
        return Err(kernel.refuse(at, Why::Mend));
    }
    let depth = cx.depth();
    for (&given, piece) in parts.iter().zip(&cut.pieces) {
        let given_ty = type_of(kernel, cx, given)?;
        if !fits(kernel, depth, cut, piece, &given_ty, at)? {
            return Err(kernel.refuse_at(given, Why::Mend));
        }
    }
    Ok(())
}

/// Checks that each token given back to a mend holds what the content of
/// the mend has at its field (`lang.md` 2.10; `Why::Mend` else). A token
/// whose type is all there is of it ([`fixed_by_type`]) is the one the shell
/// names, whatever token it is, and `taken` has no place for it. Any other
/// is the one the shell names when it converts with the variable at its
/// place in `taken`. Such a token holds what the content of the shell has at
/// its field; any token holds itself. So a token of the same type that the
/// cut did not give out, or that another cut gave out, does not stand for
/// the shell's.
fn tokens_held<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    cut: &Cutting,
    parts: &[TermId],
    taken: &Value,
) -> Result<(), Refusal> {
    let Some(content) = &cut.instance else {
        return Ok(());
    };
    let mut tokens = Vec::new();
    for (&given, piece) in parts.iter().zip(&cut.pieces) {
        if let Piece::Token(number, token_ty) = piece {
            tokens.push((given, *number, fixed_by_type(kernel, token_ty)?));
        }
    }
    let named = tokens.iter().filter(|(_, _, fixed)| !fixed).count();
    let names = shell_names(kernel, taken, named)?;
    let mut names = names.into_iter();
    let depth = cx.depth();
    for (given, number, fixed) in tokens {
        let name = match fixed {
            true => None,
            false => names.next(),
        };
        let value = crate::action::value_of(kernel, cx, given)?;
        let field = Slot::Field(number);
        let malformed = kernel.refuse_at(given, Why::Malformed);
        let says = content.slot(&cut.record, field).ok_or(malformed)?;
        let is_named = match &name {
            Some(name) => conv(kernel, depth, &value, name)?,
            None => fixed,
        };
        let of_shell = cut
            .stated
            .as_ref()
            .and_then(|stated| stated.slot(&cut.record, field));
        let holds = match of_shell {
            Some(of_shell) if is_named => conv(kernel, depth, &says, &of_shell)?,
            _ => false,
        };
        if !holds && !conv(kernel, depth, &says, &value)? {
            return Err(kernel.refuse_at(given, Why::Mend));
        }
    }
    Ok(())
}

/// The tokens a shell names, `x` of each `.Piece(T, x)` of the list `taken`
/// in order, read as far as the first `count` of them. The list names no
/// more where it is anything else, `.Nil` at its end.
fn shell_names<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    taken: &Value,
    count: usize,
) -> Result<Vec<Value>, Refusal> {
    let builtins = kernel.signature.builtins();
    let (Some(one), Some(cons)) = (
        builtins.ctor(Known::MemoryPiecePiece),
        builtins.ctor(Known::PreludeListPrepend),
    ) else {
        return Ok(Vec::new());
    };
    let mut names = Vec::with_capacity(count);
    let mut rest = taken.clone();
    while names.len() < count {
        let normal = whnf(kernel, &rest)?;
        let ValueKind::Ctor(id, args, ..) = normal.kind() else {
            break;
        };
        let (true, [_, head, tail]) = (*id == cons, args.as_slice()) else {
            break;
        };
        let head = whnf(kernel, head)?;
        let ValueKind::Ctor(piece, fields, ..) = head.kind() else {
            break;
        };
        let (true, [_, token]) = (*piece == one, fields.as_slice()) else {
            break;
        };
        names.push(token.clone());
        rest = tail.clone();
    }
    Ok(names)
}

/// True when a token of type `ty` is all its type says (`lang.md` 2.10):
/// `ty` is an `external` former applied, no parameter of which is a `tracked
/// Type`, a `type` of one constructor with no field, or a tuple of such
/// types. An `external` former has no constructor to tell two tokens apart, so
/// two tokens of one such type hold the same: an `Access`, an `Allocation`, a
/// `Shell` or a `Stake`. A former that takes a `tracked Type` holds a token
/// of it. A `type` of one constructor with no field has that one value, and
/// a tuple of such types has one value at each field. Any other type, and
/// one a variable stands for, such as `A.Owned` of an allocator `A`, may
/// hold two tokens that differ.
fn fixed_by_type<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<bool, Refusal> {
    let normal = whnf(kernel, ty)?;
    let (id, spine) = match normal.kind() {
        ValueKind::Global(id, spine, ..) => (*id, spine),
        ValueKind::TypeCon(id, ..) => {
            let signature = kernel.signature;
            let fieldless = |ctor| {
                signature
                    .ctor(ctor)
                    .is_some_and(|ctor| kernel.store.telescope_len(ctor.own_fields) == 0)
            };
            return Ok(match signature.type_con(*id) {
                Some(decl) => matches!(decl.ctors.as_slice(), [only] if fieldless(*only)),
                None => false,
            });
        }
        ValueKind::TupleTy(telescope, _) => {
            let telescope = telescope.clone();
            eval::enter(kernel, Origin::CHECKER)?;
            let fixed = fields_fixed(kernel, &telescope);
            eval::leave(kernel);
            return fixed;
        }
        _ => return Ok(false),
    };
    let declared = kernel
        .signature
        .global(id)
        .is_some_and(|decl| decl.kind == GlobalKind::Extern && decl.lacks_body());
    if !declared || !spine.iter().all(|elim| matches!(elim, Elim::App(_))) {
        return Ok(false);
    }
    let mut former = eval::declared_type(kernel, id, Origin::CHECKER)?;
    let mut depth = Lvl(0);
    loop {
        let opened = whnf(kernel, &former)?;
        let ValueKind::Pi(telescope, closure, _) = opened.kind() else {
            return Ok(true);
        };
        let list = binders(kernel, telescope, Origin::CHECKER)?;
        let vars = fresh(depth, list.len());
        for (number, binder) in list.iter().enumerate() {
            let earlier = vars.get(..number).unwrap_or(&[]);
            let param = binder_type(kernel, telescope, binder, earlier)?;
            let param = whnf(kernel, &param)?;
            if matches!(param.kind(), ValueKind::Sort(_, SortClass::Tracked)) {
                return Ok(false);
            }
        }
        former = eval::open(kernel, closure, &vars, Origin::CHECKER)?;
        depth = Lvl(depth.0.saturating_add(count(list.len())));
    }
}

/// True when the type of every field of the tuple type `telescope` is all
/// there is of a token of it ([`fixed_by_type`]). A field may mention the
/// ones before it, so each is read under new variables for them.
fn fields_fixed<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    telescope: &Telescope,
) -> Result<bool, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let first = eval::placeholders(kernel, count(list.len()), Origin::CHECKER)?;
    let vars = fresh(first, list.len());
    for (number, binder) in list.iter().enumerate() {
        let earlier = vars.get(..number).unwrap_or(&[]);
        let field = binder_type(kernel, telescope, binder, earlier)?;
        if !fixed_by_type(kernel, &field)? {
            return Ok(false);
        }
    }
    Ok(true)
}

// ---- a `match` on an address ------------------------------------------------------

/// Checks the cell a `match` on an address reads its tag from (`lang.md`
/// 2.6, `Why::Mismatch` else). The type of the scrutinee, `S`, is a `type`
/// with constructors, indexed or not. `place.at`
/// is an address in the program of type `Pointer(S)`, and `place.access` is a
/// token, at any part, of type `Access(S, at, .Initialized(scrutinee), part)`, or
/// `Shell(S, at, .Initialized(scrutinee), part, taken)` where [`shell_keeps_tag`] holds
/// of `S` (`lang.md` 2.10). The token stands erased: it is mentioned and not
/// taken, and says which value the cell holds.
///
/// # Cost
///
/// One typing of the address and one of the access, one evaluation of the
/// address and one of the scrutinee, and four conversions.
///
/// # Mirrors
///
/// `lus_core::check::tokens::place_fits`, the cell of a match on an
/// address (`lang.md` 2.6).
///
/// # Called by
///
/// `crate::typing::match_type`.
pub(crate) fn check_place<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    place: InPlace,
    (scrutinee, scrutinee_ty): (TermId, &Value),
    at: Origin,
) -> Result<(), Refusal> {
    let normal = whnf(kernel, scrutinee_ty)?;
    let taken_apart = match normal.kind() {
        ValueKind::TypeCon(id, ..) => kernel
            .signature
            .type_con(*id)
            .is_some_and(|decl| !decl.ctors.is_empty()),
        _ => false,
    };
    if !taken_apart {
        return Err(kernel.refuse_at(place.at, Why::Mismatch));
    }
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let depth = cx.depth();
    let address_ty = type_of(kernel, cx, place.at)?;
    let pointed = arguments(
        kernel,
        &address_ty,
        builtins.global(Known::MemoryPointer),
        1,
    )?;
    let fits_address = match pointed.as_deref() {
        Some([pointee]) => conv(kernel, depth, pointee, scrutinee_ty)?,
        _ => false,
    };
    if !fits_address {
        return Err(kernel.refuse_at(place.at, Why::Mismatch));
    }
    let access_ty = type_of(kernel, &cx.erased(), place.access)?;
    let args = match arguments(kernel, &access_ty, builtins.global(Known::MemoryAccess), 4)? {
        Some(args) => Some(args),
        None => match arguments(kernel, &access_ty, builtins.global(Known::MemoryShell), 6)? {
            Some(args) if shell_keeps_tag(kernel, cx, scrutinee_ty)? => Some(args),
            _ => None,
        },
    };
    let Some([ty, cell, content, ..]) = args.as_deref() else {
        return Err(kernel.refuse_at(place.access, Why::Mismatch));
    };
    let address = eval(kernel, cx.env(), place.at)?;
    let value = eval(kernel, cx.env(), scrutinee)?;
    let wanted = init(kernel, scrutinee_ty, value, at)?;
    let holds = conv(kernel, depth, ty, scrutinee_ty)?
        && conv(kernel, depth, cell, &address)?
        && conv(kernel, depth, content, &wanted)?;
    if !holds {
        return Err(kernel.refuse_at(place.access, Why::Mismatch));
    }
    Ok(())
}

/// True when the shell of a cut of a cell of `ty` holds the bytes a `match`
/// on its address reads (`lang.md` 2.10): the layout of `ty` under the
/// locals of `cx` is known, and is the tag shape, whose tag is bytes of its
/// own at offset 0 that no field covers, or keeps no tag, so the `match`
/// reads nothing: a record, the one constructor that is built or a type
/// that needs no tag. A type of the niche shape keeps its tag in a field of
/// `held`, which the cut gave out, so its shell holds no byte of it; a
/// layout not known may be that one. A type whose definition says
/// `#[tagged(W)]` has the tag shape (section 5), so its shell keeps the tag.
///
/// # Cost
///
/// One [`crate::size::laid`] of `ty`.
///
/// # Mirrors
///
/// `lus_core::check::tokens::shell_keeps_tag`, what the shell of a variant
/// keeps (`lang.md` 2.10).
///
/// # Called by
///
/// [`check_place`].
fn shell_keeps_tag<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<bool, Refusal> {
    use crate::size::Laid;
    Ok(matches!(
        crate::size::laid(kernel, cx, ty)?,
        Some(Laid::Tagged { .. } | Laid::Record(..) | Laid::Untagged(..))
    ))
}

// ---- `Splits` ---------------------------------------------------------------------

/// `T` when `fact` is `Splits(T)`.
///
/// # Cost
///
/// One [`crate::eval::whnf`] of `fact`.
///
/// # Called by
///
/// `crate::formation::Walk::open`, `crate::arith::prove_goal`.
pub(crate) fn splits_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    fact: &Value,
) -> Result<Option<Value>, Refusal> {
    let splits = kernel.signature.builtins().global(Known::PreludeSplits);
    Ok(arguments(kernel, fact, splits, 1)?.and_then(|args| args.into_iter().next()))
}

/// True when the type `ty`, under the locals of `cx`, splits by the
/// judgment of `lang.md` 3.7: every token a content of it holds, at any
/// depth, has a part. `known` are the facts in scope, each the type of one:
/// a `Splits(T)` among them says it of `T`.
///
/// # Cost
///
/// One [`Walk::read`] of `ty` with the judgment `Splits` and the facts in `known`,
/// which stops at the first part that does not split. A part that the rules do
/// not decide asks each fact, and each fact that is a function type is opened and
/// matched against the part.
///
/// # Mirrors
///
/// `lus_core::check::nosize::splits`, the judgment of `lang.md` 3.7.
///
/// # Called by
///
/// `crate::arith::prove_goal`.
pub fn splits<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    known: &[Value],
) -> Result<bool, Refusal> {
    Walk::new(Judgment::Splits(known)).read(kernel, cx, ty)
}

#[cfg(test)]
mod shells {
    use super::*;

    use lus_core::testing::Builder;
    use lus_term::check::CheckInfo;
    use lus_term::library::Found;
    use lus_term::signature::TypeConDecl;
    use lus_term::term::Unfold;

    /// The builder with `u64` and `external Pointer: function (T: Type) -> free Type`,
    /// and `Pointer(u64)`.
    fn machine() -> (Builder, TermId) {
        let mut b = Builder::new();
        let u64 = b.integers();
        let sort = b.sort();
        let t = b.erased("T", sort);
        let many = b.sort_of(SortClass::Many);
        let ty = b.pi(&[t], many);
        let reference =
            b.declare_global("Pointer", ty, None, Unfold::Transparent, GlobalKind::Extern);
        b.signature
            .builtins_mut()
            .set(Known::MemoryPointer, Found::Global(reference));
        let word = b.global(u64);
        let head = b.global(reference);
        let at = b.app(head, &[word]);
        (b, at)
    }

    /// `Slot = type { Empty, Full(at: Pointer(u64)) }`, with the tag width its
    /// definition fixes, if any.
    fn slot(b: &mut Builder, at: TermId, tagged: Option<u32>) -> TermId {
        let name = b.name("Slot");
        let empty = b.telescope(&[]);
        let level = b.level();
        let slot = b.signature.add_type_con(TypeConDecl {
            tags: Vec::new(),
            name,
            own_params: empty,
            own_indices: empty,
            own_level: level,
            class: Some(Class::Many),
            claim: false,
            ctors: Vec::new(),
            tagged,
        });
        let _ = b.declare_ctor(slot, "Empty", &[], &[]);
        let field = b.written(Written::None, "at", at);
        let _ = b.declare_ctor(slot, "Full", &[field], &[]);
        b.type_con(slot)
    }

    /// Whether the shell of a cut of a cell of the closed type `ty` keeps
    /// the tag a `match` on its address reads.
    fn keeps(b: &Builder, ty: TermId) -> bool {
        let info = CheckInfo::default();
        let mut kernel = Kernel::new(&b.store, &b.signature, &info);
        let answer = eval(&mut kernel, &crate::value::Env::new(), ty)
            .and_then(|ty| shell_keeps_tag(&mut kernel, &Context::new(), &ty));
        answer.unwrap_or_else(|refusal| panic!("refused with {refusal:?}"))
    }

    #[test]
    fn the_shell_keeps_the_tag_of_the_tag_shape_and_not_of_the_niche_shape() {
        // `lang.md` 2.10: `Slot` is of the niche shape, its tag the address
        // of `.Full`, a field the cut gave out; under `#[tagged(W)]` it is of
        // the tag shape, whose tag no field covers.
        let (mut b, at) = machine();
        let niche = slot(&mut b, at, None);
        assert!(!keeps(&b, niche));
        for width in [1, 2, 4, 8] {
            let tagged = slot(&mut b, at, Some(width));
            assert!(keeps(&b, tagged), "{width}");
        }
        // A record keeps no tag, and the `match` reads nothing.
        let record = b.declare_type_of("Holder", &[], &[], Some(Class::Many));
        let field = b.written(Written::None, "at", at);
        let _ = b.declare_ctor(record, "Holder", &[field], &[]);
        let record = b.type_con(record);
        assert!(keeps(&b, record));
        // A layout not known may be the niche shape.
        let many = b.sort_of(SortClass::Many);
        let opaque = b.declare_global(
            "Opaque",
            many,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );
        let opaque = b.global(opaque);
        let unknown = b.declare_type_of("Unknown", &[], &[], Some(Class::Many));
        let _ = b.declare_ctor(unknown, "Empty", &[], &[]);
        let field = b.written(Written::None, "inner", opaque);
        let _ = b.declare_ctor(unknown, "Full", &[field], &[]);
        let unknown = b.type_con(unknown);
        assert!(!keeps(&b, unknown));
    }
}
