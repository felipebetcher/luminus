//! Whether a type has a size (`lang.md` 3.3): a field occupies a cell when
//! it is in the program and its type has a size (2.10). A token, a value of
//! a type of class `tracked`, has none.
//!
//! And how many bytes a closed type takes, at which alignment, by the
//! layouts of section 5: what `size(T)` and `align(T)` are to the
//! arithmetic of 3.1.

use std::collections::BTreeMap;

use num_bigint::BigUint;

use lus_core::ids::{Class, CtorId, GlobalId, Lvl, Origin, TypeConId};
use lus_core::signature::{GlobalKind, Signature};
use lus_core::term::{Binder, SortClass};

use crate::eval::{self, binders, enter, eval, fresh, leave, open, whnf};
use crate::matching::{self, Unified};
use crate::typing::{Context, Local};
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why, class};

/// True when the type `ty`, under the locals of `cx`, has no size by the
/// judgment of `lang.md` 3.3. `known` are the facts in scope that say a type
/// has none: each is the type of such a fact, `NoSize(T)`, or a function type
/// whose result is `NoSize(S)`, which covers every type its parameters make
/// from `S`.
pub fn no_size(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    known: &[Value],
) -> Result<bool, Refusal> {
    let mut assumed = Vec::new();
    judge(kernel, cx, ty, known, &mut assumed)
}

/// True when a field or a binder of type `ty`, with `written` at the head of
/// its type, is not in the program that runs: it is held at `0` or
/// `tracked` (`lang.md` 1.1).
pub fn is_erased(
    kernel: &mut Kernel,
    cx: &Context,
    binder: &Binder,
    ty: &Value,
) -> Result<bool, Refusal> {
    Ok(matches!(
        class::counting(kernel, cx, binder.written, ty)?,
        Class::Zero | Class::Tracked
    ))
}

/// A type former being looked at, with the parameters that make `Self`: the
/// ones of type `Type` or of a family type. The others are `None`, since a
/// size cannot depend on an erased value (`lang.md` 3.3).
struct Assumed {
    type_con: TypeConId,
    params: Vec<Option<Value>>,
}

fn judge(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<bool, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = judge_type(kernel, cx, ty, known, assumed);
    leave(kernel);
    found
}

fn judge_type(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<bool, Refusal> {
    let depth = cx.depth();
    let normal = whnf(kernel, ty)?;
    // A token has no size: a type of class `tracked`, and a type variable
    // whose sort is `tracked Type`, which holds only types that are not in
    // the program (`lang.md` 3.3).
    if matches!(normal.kind(), ValueKind::Var(..) | ValueKind::TypeCon(..))
        && matches!(
            class::class_of(kernel, cx, &normal)?,
            class::Class4::Tracked | class::Class4::Absent
        )
    {
        return Ok(true);
    }
    let by_rules = match normal.kind() {
        // A declared type has a size when it is in the backend's table, and
        // none otherwise: the global itself, or applied to arguments
        // (`lang.md` 2.2, 3.3). A value stuck on a `match` or a projection of it
        // is not a type so declared, and a definition that stays stuck says
        // nothing.
        // `Unaligned(T)` is the layout of `T` at alignment 1 (`lang.md`
        // section 5): it has no size when `T` has none.
        ValueKind::Global(id, spine) if Some(*id) == kernel.signature.builtins().unaligned => {
            match spine.as_slice() {
                [Elim::App(args)] => match args.as_slice() {
                    [of] => Some(judge(kernel, cx, of, known, assumed)?),
                    _ => None,
                },
                _ => None,
            }
        }
        ValueKind::Global(id, spine) if spine.iter().all(|elim| matches!(elim, Elim::App(_))) => {
            match kernel.signature.global(*id).map(|decl| decl.kind) {
                Some(GlobalKind::Extern) => Some(!in_table(kernel, *id)),
                Some(GlobalKind::Def) | None => None,
            }
        }
        // A type is erased, so a type of types occupies nothing.
        ValueKind::Sort(..) => Some(true),
        ValueKind::Pi(..) => Some(false),
        ValueKind::TupleTy(telescope, _) => {
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            let fields = fresh(depth, list.len());
            let mut inner = cx.clone();
            let mut none = true;
            for (at, binder) in list.iter().enumerate() {
                let before = fields.get(..at).unwrap_or(&[]);
                let field = eval::binder_type(kernel, telescope, binder, before)?;
                let erased = is_erased(kernel, &inner, binder, &field)?;
                inner = inner.push(Local {
                    ty: field.clone(),
                    definition: None,
                });
                if erased {
                    continue;
                }
                if !judge(kernel, &inner, &field, known, assumed)? {
                    none = false;
                    break;
                }
            }
            Some(none)
        }
        ValueKind::TypeCon(id, args) => type_con(kernel, cx, *id, args, known, assumed)?,
        // `n` values of `T` side by side have no size when `T` has none
        // (`lang.md` 2.10, 3.3).
        ValueKind::Array(elem, _) => Some(judge(kernel, cx, elem, known, assumed)?),
        // A frame mark is a token (`lang.md` 2.10).
        ValueKind::Frame(_) => Some(true),
        _ => None,
    };
    if by_rules == Some(true) {
        return Ok(true);
    }
    // A fact in scope counts: of the type as written, or as it computes.
    if covered(kernel, depth, ty, known)? || covered(kernel, depth, &normal, known)? {
        return Ok(true);
    }
    Ok(false)
}

/// The rule of a `type` (`lang.md` 3.3): every runtime field of every
/// constructor has no size, with the type itself and the types of a cycle
/// being looked at counting as having none, and no two constructors have
/// result types that unify. `None` when the former is short of arguments.
fn type_con(
    kernel: &mut Kernel,
    cx: &Context,
    id: TypeConId,
    args: &[Value],
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<Option<bool>, Refusal> {
    let store = kernel.store;
    let depth = cx.depth();
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (param_telescope, ctors) = (decl.params, decl.ctors.clone());
    let Some(param_binders) = store.telescope(param_telescope).map(<[Binder]>::to_vec) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let arity = param_binders.len() + store.telescope_len(decl.indices) as usize;
    if args.len() != arity {
        return Ok(None);
    }
    let params = args.get(..param_binders.len()).unwrap_or(&[]).to_vec();
    let mut key = Vec::with_capacity(params.len());
    for (at, binder) in param_binders.iter().enumerate() {
        let before = params.get(..at).unwrap_or(&[]);
        let ty = eval(kernel, &Env::new().extend(before), binder.ty)?;
        let keeps = of_types(kernel, depth, &ty)?;
        key.push(keeps.then(|| params.get(at).cloned()).flatten());
    }
    for entry in assumed.iter() {
        if entry.type_con == id && same_key(kernel, depth, &entry.params, &key)? {
            return Ok(Some(true));
        }
    }
    assumed.push(Assumed {
        type_con: id,
        params: key,
    });
    let answer = type_con_rule(kernel, cx, &params, &ctors, known, assumed);
    assumed.pop();
    answer.map(Some)
}

fn type_con_rule(
    kernel: &mut Kernel,
    cx: &Context,
    params: &[Value],
    ctors: &[CtorId],
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<bool, Refusal> {
    let depth = cx.depth();
    let env = Env::new().extend(params);
    for &ctor in ctors {
        let list = ctor_fields(kernel, ctor)?;
        let fields = fresh(depth, list.len());
        let mut inner = cx.clone();
        for (at, binder) in list.iter().enumerate() {
            let before = fields.get(..at).unwrap_or(&[]);
            let field = eval(kernel, &env.extend(before), binder.ty)?;
            let erased = is_erased(kernel, &inner, binder, &field)?;
            inner = inner.push(Local {
                ty: field.clone(),
                definition: None,
            });
            if erased {
                continue;
            }
            if !judge(kernel, &inner, &field, known, assumed)? {
                return Ok(false);
            }
        }
    }
    for (at, &first) in ctors.iter().enumerate() {
        for &second in ctors.iter().skip(at + 1) {
            if may_unify(kernel, depth, params, first, second)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// True when `ty` is a `type` of several constructors that needs no tag
/// (`lang.md` 3.3): no two of their result types unify, so its bytes tell
/// no constructor (section 5).
pub(crate) fn untagged(kernel: &mut Kernel, depth: Lvl, ty: &Value) -> Result<bool, Refusal> {
    let ty = whnf(kernel, ty)?;
    let ValueKind::TypeCon(id, args) = ty.kind() else {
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
pub(crate) fn may_unify(
    kernel: &mut Kernel,
    depth: Lvl,
    params: &[Value],
    first: CtorId,
    second: CtorId,
) -> Result<bool, Refusal> {
    let one = ctor_fields(kernel, first)?.len();
    let two = ctor_fields(kernel, second)?.len();
    let total = u32::try_from(one + two).unwrap_or(u32::MAX);
    let start = kernel.cache.placeholders(total);
    let vars = fresh(start, one + two);
    let (first_fields, second_fields) = vars.split_at(one);
    let left = matching::result_indices(kernel, first, params, first_fields)?;
    let right = matching::result_indices(kernel, second, params, second_fields)?;
    if left.len() != right.len() {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    }
    let end = start.0.saturating_add(total);
    let solvable = |lvl: Lvl| lvl.0 >= start.0 && lvl.0 < end;
    let equations = left.into_iter().zip(right).collect();
    match matching::unify(kernel, depth, equations, &solvable)? {
        Unified::Solved(_) => Ok(true),
        Unified::Clash => Ok(false),
    }
}

/// True when a parameter of type `ty` is a type or a family of types: `Type`,
/// or a function type whose result is `Type`.
pub(crate) fn of_types(kernel: &mut Kernel, depth: Lvl, ty: &Value) -> Result<bool, Refusal> {
    let ty = whnf(kernel, ty)?;
    match ty.kind() {
        ValueKind::Sort(..) => Ok(true),
        ValueKind::Pi(telescope, closure, _) => {
            let count = binders(kernel, telescope, Origin::CHECKER)?.len();
            let result = open(kernel, closure, &fresh(depth, count), Origin::CHECKER)?;
            let result = whnf(kernel, &result)?;
            Ok(matches!(result.kind(), ValueKind::Sort(..)))
        }
        _ => Ok(false),
    }
}

/// True when two sets of `Self` parameters are the same: the same ones kept,
/// each convertible with the other.
pub(crate) fn same_key(
    kernel: &mut Kernel,
    depth: Lvl,
    one: &[Option<Value>],
    other: &[Option<Value>],
) -> Result<bool, Refusal> {
    if one.len() != other.len() {
        return Ok(false);
    }
    for (a, b) in one.iter().zip(other) {
        match (a, b) {
            (None, None) => {}
            (Some(a), Some(b)) => {
                if !crate::conv::conv(kernel, depth, a, b)? {
                    return Ok(false);
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// The fields of a constructor.
pub(crate) fn ctor_fields(kernel: &Kernel, ctor: CtorId) -> Result<Vec<Binder>, Refusal> {
    let store = kernel.store;
    let found = kernel
        .signature
        .ctor(ctor)
        .and_then(|decl| store.telescope(decl.fields));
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
    /// The address of a cell, a `Ref`.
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
    /// A tag word at offset 0, then each constructor as a record that starts
    /// at the offset given.
    Tagged(Vec<Laid>, BigUint, Layout),
    /// Each constructor as a record at offset 0.
    Untagged(Vec<Laid>, Layout),
    /// One word: the address that the record `held` of the constructor
    /// `full` holds, and zero for the constructor `empty`.
    OneWord {
        empty: usize,
        full: usize,
        held: Box<Laid>,
    },
}

impl Laid {
    /// Its size and its alignment.
    pub fn numbers(&self) -> Layout {
        match self {
            Laid::Scalar(_, numbers)
            | Laid::Record(_, numbers)
            | Laid::Tagged(_, _, numbers)
            | Laid::Untagged(_, numbers) => numbers.clone(),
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
            Laid::OneWord { .. } => Layout::of(WORD, WORD),
        }
    }

    /// A type with no bytes: a record of no field.
    fn nothing() -> Laid {
        Laid::Record(Vec::new(), Layout::of(0, 1))
    }
}

/// How many bytes a word is: an address is a number below `pow2(64)`
/// (`lang.md` 2.10).
const WORD: u32 = 8;

/// How deep a layout is read through the fields of records and the elements
/// of arrays, and how many types one reading visits. A record that holds
/// itself has no layout (`lang.md` section 5), and the reading of one stops
/// here.
const LAYOUT_DEPTH: u32 = 64;
const LAYOUT_TYPES: u32 = 4096;

/// The declared types whose layout section 5 states (`lang.md` 2.2). Every
/// other declared type has no bytes: a declaration of one of class `*` or
/// `1` is refused (LUS6009, [`check_table`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Declared {
    Integer,
    Byte,
    Ref,
    Array,
    Unaligned,
    Thread,
    /// The bytes of a string, which have no size of their own and are held
    /// behind a `Ref`.
    Str,
}

fn declared(signature: &Signature, id: GlobalId) -> Option<Declared> {
    let builtins = signature.builtins();
    [
        (builtins.integer, Declared::Integer),
        (builtins.byte, Declared::Byte),
        (builtins.ref_type, Declared::Ref),
        (builtins.array, Declared::Array),
        (builtins.unaligned, Declared::Unaligned),
        (builtins.thread, Declared::Thread),
        (builtins.str_type, Declared::Str),
    ]
    .into_iter()
    .find(|(known, _)| *known == Some(id))
    .map(|(_, declared)| declared)
}

/// True when a declared type has a size of its own: an integer, a `Byte`, a
/// `Ref` or a `Thread`. `Array` and `Unaligned` have the size of what they
/// hold, and every other declared type has none (`lang.md` 3.3).
pub fn in_table(kernel: &Kernel, id: GlobalId) -> bool {
    matches!(
        declared(kernel.signature, id),
        Some(Declared::Integer | Declared::Byte | Declared::Ref | Declared::Thread)
    )
}

/// True when section 5 states the layout of the declared type `id`: a
/// declaration of class `*` or `1` is one of these or is refused.
pub fn laid_out(signature: &Signature, id: GlobalId) -> bool {
    declared(signature, id).is_some()
}

/// How many binders deep the type of a declared former is read.
const DECLARED_DEPTH: usize = 256;

/// Refuses the global `id` when it is a declared type or former of class
/// `*` or `1` whose layout section 5 does not state (LUS6009, `lang.md` 2.2):
/// a value of it would be in the program with bytes nobody knows. The class
/// is the sort its type gives, under every binder of a former.
pub fn check_table(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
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
                let count = binders(kernel, telescope, Origin::CHECKER)?.len();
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
/// layout of what they hold as a call of `layout`, whatever it is; a `Ref`, a
/// `Thread`, a byte, an integer of a closed sign and width and a function
/// that runs are one scalar whatever their arguments. A record is laid out
/// where the layout of each of its fields is known, and a `type` of several
/// constructors where its parameters name no variable too. Conversion knows
/// no context, so the fields are read under no local, and a field whose
/// layout reads a variable is stuck.
///
/// A declared type that is asked inside its own layout holds itself, and
/// has none.
pub(crate) fn layout_value(kernel: &mut Kernel, ty: &Value) -> Result<Option<Value>, Refusal> {
    let Some(writer) = Writer::new(kernel) else {
        return Ok(None);
    };
    let ty = whnf(kernel, ty)?;
    let call = |of: &Value| writer.call(of);
    match ty.kind() {
        ValueKind::Array(elem, len) => return Ok(Some(writer.array(call(elem), len.clone()))),
        ValueKind::Global(id, spine) => {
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
/// given. A scalar gives `.Unit`. A record gives the chain of `rep` of each
/// of its fields in the program, read by projection, so it computes on a
/// value that is not written. A type of several constructors computes on a
/// constructor alone: which one it is, and its record.
pub(crate) fn rep_value(
    kernel: &mut Kernel,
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
    if let ValueKind::Global(id, spine) = ty.kind()
        && let [Elim::App(args)] = spine.as_slice()
    {
        let pack = kernel.signature.builtins().pack;
        match (declared(kernel.signature, *id), args.as_slice()) {
            (Some(Declared::Array), [elem, _]) => return Ok(Some(cells(elem))),
            (Some(Declared::Unaligned), [of]) => {
                let packed = eval::whnf_to(kernel, value, &[pack])?;
                return Ok(match packed.kind() {
                    ValueKind::Global(id, spine) if Some(*id) == pack => match spine.as_slice() {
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
    if let Laid::Scalar(..) = laid {
        return Ok(Some(rep.ctor(rep.unit, Vec::new())));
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
        Laid::Tagged(records, ..) | Laid::Untagged(records, ..) => {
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
        Laid::OneWord { full, held, .. } => {
            let of = rep.of(&writer.write(held));
            if at != *full {
                return Ok(Some(rep.ctor(rep.options[0], vec![of])));
            }
            Ok(record(Some(held)).map(|record| rep.ctor(rep.options[1], vec![of, record])))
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
fn fields_of(
    kernel: &mut Kernel,
    ty: &Value,
    value: &Value,
    several: bool,
) -> Result<Option<Fields>, Refusal> {
    let (env, list, telescope, at, values) = match ty.kind() {
        ValueKind::TupleTy(telescope, _) if !several => {
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            (Env::new(), list, Some(telescope.clone()), 0, None)
        }
        ValueKind::TypeCon(id, args) => {
            let Some((params, ctors)) = constructors(kernel, *id, args)? else {
                return Ok(None);
            };
            let (at, values) = match several {
                true => {
                    let written = whnf(kernel, value)?;
                    let ValueKind::Ctor(ctor, values) = written.kind() else {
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

/// What writes a value seen through a layout: the names of the prelude it is
/// written with.
struct Reps {
    rep: GlobalId,
    rep_type: GlobalId,
    cells: GlobalId,
    unit: CtorId,
    options: [CtorId; 2],
    results: [CtorId; 2],
}

impl Reps {
    fn new(kernel: &Kernel) -> Option<Reps> {
        let builtins = kernel.signature.builtins();
        let ([none, some], [ok, error]) = (builtins.options, builtins.results);
        Some(Reps {
            rep: builtins.rep?,
            rep_type: builtins.rep_type?,
            cells: builtins.rep_cells?,
            unit: builtins.unit_value?,
            options: [none?, some?],
            results: [ok?, error?],
        })
    }

    fn call(id: GlobalId, args: Vec<Value>) -> Value {
        Value::new(ValueKind::Global(id, vec![Elim::App(args)]))
    }

    fn ctor(&self, ctor: CtorId, args: Vec<Value>) -> Value {
        Value::new(ValueKind::Ctor(ctor, args))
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
                chain = Value::new(ValueKind::Tuple(vec![here, chain]));
            }
        }
        chain
    }
}

/// The layout of the type `ty`, as `layout` computes it whole: `None` where
/// the call is stuck, or at a type that has no layout. Its fields are read
/// under no local. What the backend compares its own layouts with
/// (`lang.md` section 5).
pub fn closed_laid(kernel: &mut Kernel, ty: &Value) -> Result<Option<Laid>, Refusal> {
    let ty = whnf(kernel, ty)?;
    let former = match ty.kind() {
        ValueKind::TypeCon(id, _) => Some(*id),
        _ => None,
    };
    if let Some(id) = former {
        if kernel.sizing.contains(&id) {
            return Ok(None);
        }
        kernel.sizing.push(id);
    }
    let mut left = LAYOUT_TYPES;
    kernel.laying = kernel.laying.saturating_add(1);
    let found = lay(kernel, &Context::new(), &ty, LAYOUT_DEPTH, &mut left);
    kernel.laying = kernel.laying.saturating_sub(1);
    if former.is_some() {
        kernel.sizing.pop();
    }
    found
}

/// The first level of the variables that stand for the fields of a tuple
/// type while `names_a_variable` reads it. No local is that deep.
const FIELDS: u32 = 1 << 30;

/// Whether a type names a variable as it is written (`lang.md` 2.10): in an
/// argument, a parameter of a `type` but not an index, in an element or a
/// length, or in the type of a field of a tuple type. The fields of a tuple
/// type are read one by one, the fields before each standing as variables
/// from `above` on, which are no local. A part that is read no further
/// names a variable when it holds one.
fn names_a_variable(
    kernel: &mut Kernel,
    above: Lvl,
    ty: &Value,
    depth: u32,
) -> Result<bool, Refusal> {
    if ty.reach().mentions_none() {
        return Ok(false);
    }
    let Some(depth) = depth.checked_sub(1) else {
        return Ok(true);
    };
    let ty = whnf(kernel, ty)?;
    let parts: Vec<Value> = match ty.kind() {
        ValueKind::Var(lvl, spine) => {
            return Ok(!(spine.is_empty() && (FIELDS..above.0).contains(&lvl.0)));
        }
        ValueKind::TupleTy(telescope, _) => {
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            let fields = fresh(above, list.len());
            let count = u32::try_from(list.len()).unwrap_or(u32::MAX);
            let past = Lvl(above.0.saturating_add(count));
            for (at, binder) in list.iter().enumerate() {
                let before = fields.get(..at).unwrap_or(&[]);
                let field = eval::binder_type(kernel, telescope, binder, before)?;
                if names_a_variable(kernel, past, &field, depth)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        ValueKind::Array(elem, len) => vec![elem.clone(), len.clone()],
        // An index is erased, and no layout reads it (`lang.md` section 5).
        ValueKind::TypeCon(id, args) => {
            let params = kernel
                .signature
                .type_con(*id)
                .map_or(0, |decl| kernel.store.telescope_len(decl.params) as usize);
            args.get(..params).unwrap_or(args).to_vec()
        }
        ValueKind::Global(_, spine) => match spine.as_slice() {
            [] => return Ok(false),
            [Elim::App(args)] => args.to_vec(),
            _ => return Ok(true),
        },
        _ => return Ok(true),
    };
    for part in &parts {
        if names_a_variable(kernel, above, part, depth)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The layout of the type `ty` under the locals of `cx`, by the rules of
/// `lang.md` section 5, with every number of it known: `None` where it has
/// none, or where a number of it is not known.
pub fn laid(kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<Option<Laid>, Refusal> {
    let mut left = LAYOUT_TYPES;
    lay(kernel, cx, ty, LAYOUT_DEPTH, &mut left)
}

/// The size and the alignment of the type `ty` under the locals of `cx`, as
/// `layout` reads it, with no look at the locals it mentions: a type written
/// under locals holds them even where no field of it reads one, and a part
/// that does read one has no layout by the rules themselves. It is what
/// `Valid` reads a type with (`lang.md` 3.5).
pub(crate) fn layout_as_written(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
) -> Result<Option<Layout>, Refusal> {
    let mut left = LAYOUT_TYPES;
    Ok(lay(kernel, cx, ty, LAYOUT_DEPTH, &mut left)?.map(|laid| laid.numbers()))
}

/// The layout of the type `ty` under the locals of `cx`, by the rules of
/// `lang.md` section 5. `None` where it has none, or where a number of it is
/// not known.
fn lay(
    kernel: &mut Kernel,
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
    let builtins = *kernel.signature.builtins();
    let ty = whnf(kernel, ty)?;
    match ty.kind() {
        ValueKind::Array(elem, len) => array_layout(kernel, cx, elem, len, depth, left),
        ValueKind::Global(id, spine) => {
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
                        ValueKind::Ctor(ctor, _) if Some(*ctor) == builtins.signed => true,
                        ValueKind::Ctor(ctor, _) if Some(*ctor) == builtins.unsigned => false,
                        _ => return Ok(None),
                    };
                    let ValueKind::Ctor(ctor, _) = width.kind() else {
                        return Ok(None);
                    };
                    let at = builtins
                        .widths
                        .iter()
                        .position(|known| *known == Some(*ctor));
                    Ok(at.and_then(|at| u32::try_from(at).ok()).map(|at| {
                        Laid::Scalar(Scalar::Number(signed), Layout::of(1 << at, 1 << at))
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
                // Every other declared type of class `0` or `tracked` has no
                // bytes; one of class `*` or `1` has no layout, and its
                // declaration is refused. A definition that is stuck says
                // nothing.
                (None, _) => match kernel.signature.global(*id).map(|decl| decl.kind) {
                    Some(GlobalKind::Extern) => Ok(match in_program(kernel, cx, &ty)? {
                        Some(false) => Some(Laid::nothing()),
                        _ => None,
                    }),
                    _ => Ok(None),
                },
                _ => Ok(None),
            }
        }
        // A type and a frame mark have no bytes.
        ValueKind::Sort(..) | ValueKind::Frame(_) => Ok(Some(Laid::nothing())),
        // A function that runs is a code address, and an erased one is
        // nothing.
        ValueKind::Pi(..) => Ok(match in_program(kernel, cx, &ty)? {
            Some(true) => Some(Laid::Scalar(Scalar::Code, Layout::of(WORD, WORD))),
            Some(false) => Some(Laid::nothing()),
            None => None,
        }),
        ValueKind::TupleTy(telescope, _) => {
            match in_program(kernel, cx, &ty)? {
                Some(true) => {}
                Some(false) => return Ok(Some(Laid::nothing())),
                None => return Ok(None),
            }
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            let fields = fresh(cx.depth(), list.len());
            let mut types = Vec::with_capacity(list.len());
            for (at, binder) in list.iter().enumerate() {
                let before = fields.get(..at).unwrap_or(&[]);
                types.push(eval::binder_type(kernel, telescope, binder, before)?);
            }
            record_layout(kernel, cx, &list, &types, depth, left)
        }
        ValueKind::TypeCon(id, args) => {
            let Some((params, ctors)) = constructors(kernel, *id, args)? else {
                return Ok(None);
            };
            // A type of no constructor has no value, and no byte.
            if ctors.is_empty() {
                return Ok(Some(Laid::nothing()));
            }
            match in_program(kernel, cx, &ty)? {
                Some(true) => {}
                Some(false) => return Ok(Some(Laid::nothing())),
                None => return Ok(None),
            }
            match ctors.as_slice() {
                [ctor] => {
                    let (list, types) = ctor_types(kernel, cx, &params, *ctor)?;
                    record_layout(kernel, cx, &list, &types, depth, left)
                }
                _ => several(kernel, cx, &params, &ctors, depth, left),
            }
        }
        _ => Ok(None),
    }
}

/// Whether a type is in the program: of class `*` or `1`, where it has
/// bytes, or of class `0` or `tracked`, where it has none (`lang.md` 3.3,
/// section 5). `None` where its class is not known.
fn in_program(kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<Option<bool>, Refusal> {
    Ok(match class::class_of(kernel, cx, ty)? {
        class::Class4::Many | class::Class4::One => Some(true),
        class::Class4::Zero | class::Class4::Tracked | class::Class4::Absent => Some(false),
        class::Class4::Unknown | class::Class4::Once => None,
    })
}

/// The parameters a type is applied to, and its constructors in the order
/// they are declared.
pub(crate) type Constructors = (Vec<Value>, Vec<CtorId>);

/// The parameters and the constructors of the type `id` applied to `args`.
/// `None` when the former is short of arguments.
pub(crate) fn constructors(
    kernel: &Kernel,
    id: TypeConId,
    args: &[Value],
) -> Result<Option<Constructors>, Refusal> {
    let store = kernel.store;
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let params = store.telescope_len(decl.params) as usize;
    let arity = params + store.telescope_len(decl.indices) as usize;
    if args.len() != arity {
        return Ok(None);
    }
    let params = args.get(..params).unwrap_or(&[]).to_vec();
    Ok(Some((params, decl.ctors.clone())))
}

/// The fields of the constructor `ctor` of a type at the parameters
/// `params`, and the type of each, read under the fields before it.
pub(crate) fn ctor_types(
    kernel: &mut Kernel,
    cx: &Context,
    params: &[Value],
    ctor: CtorId,
) -> Result<(Vec<Binder>, Vec<Value>), Refusal> {
    let env = Env::new().extend(params);
    let list = ctor_fields(kernel, ctor)?;
    let fields = fresh(cx.depth(), list.len());
    let mut types = Vec::with_capacity(list.len());
    for (at, binder) in list.iter().enumerate() {
        let before = fields.get(..at).unwrap_or(&[]);
        types.push(eval(kernel, &env.extend(before), binder.ty)?);
    }
    Ok((list, types))
}

/// How a `type` of several constructors that has a tag is laid out
/// (`lang.md` section 5), as `Valid` reads its bytes.
pub(crate) struct Several {
    pub layout: Layout,
    /// The place in the declaration of the constructor that holds the
    /// address, when the type is one word: the address, and zero for the
    /// other constructor. `None` when the type has a tag.
    pub word: Option<usize>,
    /// The offset where the fields of every constructor start, in a type
    /// with a tag.
    pub fields_at: BigUint,
}

/// The layout of a type of several constructors at the parameters `params`,
/// where it has a tag or is one word. `None` where it has another layout:
/// one that needs no tag has none.
pub(crate) fn tagged(
    kernel: &mut Kernel,
    cx: &Context,
    params: &[Value],
    ctors: &[CtorId],
    depth: u32,
    left: &mut u32,
) -> Result<Option<Several>, Refusal> {
    Ok(match several(kernel, cx, params, ctors, depth, left)? {
        Some(Laid::OneWord { full, .. }) => Some(Several {
            layout: Layout::of(WORD, WORD),
            word: Some(full),
            fields_at: BigUint::ZERO,
        }),
        Some(Laid::Tagged(_, start, layout)) => Some(Several {
            layout,
            word: None,
            fields_at: start,
        }),
        _ => None,
    })
}

/// What a constructor holds in the program, as far as the one-word shape
/// asks (`lang.md` section 5).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Held {
    /// No field in the program that has a size.
    Nothing,
    /// One leaf, a `Ref`.
    Address,
    /// Anything else.
    More,
}

/// The layout of a type of several constructors at the parameters `params`
/// (`lang.md` 3.3, section 5). One whose constructors' result types do not
/// unify needs no tag: each constructor is a record at offset 0. Of the
/// others, a type of two constructors, one with no leaf in the program and
/// one whose one leaf is an address, of a `Ref` or of a `Thread`, is one
/// word. Every other
/// one has a tag: one word at offset 0, then the fields of each constructor
/// as a record of its own, every one starting at the first offset after the
/// tag that the largest alignment among them divides.
fn several(
    kernel: &mut Kernel,
    cx: &Context,
    params: &[Value],
    ctors: &[CtorId],
    depth: u32,
    left: &mut u32,
) -> Result<Option<Laid>, Refusal> {
    // Conversion lays out a type of several constructors only where its
    // parameters name no variable: whether it needs a tag is read by
    // unification, and may change once a variable has a value.
    if kernel.laying > 0 {
        for param in params {
            if names_a_variable(kernel, Lvl(FIELDS), param, LAYOUT_DEPTH)? {
                return Ok(None);
            }
        }
    }
    let mut needs_tag = false;
    'pairs: for (at, &first) in ctors.iter().enumerate() {
        for &second in ctors.iter().skip(at + 1) {
            if may_unify(kernel, cx.depth(), params, first, second)? {
                needs_tag = true;
                break 'pairs;
            }
        }
    }
    let mut records = Vec::with_capacity(ctors.len());
    for &ctor in ctors {
        let (list, types) = ctor_types(kernel, cx, params, ctor)?;
        let Some(record) = record_layout(kernel, cx, &list, &types, depth, left)? else {
            return Ok(None);
        };
        records.push(record);
    }
    if needs_tag {
        let held: Vec<Held> = records.iter().map(Laid::held).collect();
        let word = match held.as_slice() {
            [Held::Nothing, Held::Address] => Some((0, 1)),
            [Held::Address, Held::Nothing] => Some((1, 0)),
            _ => None,
        };
        if let Some((empty, full)) = word {
            let Some(held) = records.get(full).cloned() else {
                return Ok(None);
            };
            return Ok(Some(Laid::OneWord {
                empty,
                full,
                held: Box::new(held),
            }));
        }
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
    let word_size = BigUint::from(WORD);
    let start = rounded_up(&word_size, &among);
    let align = among.max(word_size);
    let size = rounded_up(&(&start + largest), &align);
    Ok(Some(Laid::Tagged(records, start, Layout { size, align })))
}

impl Laid {
    /// What it holds in the program, as far as the one-word shape asks: its
    /// leaves are the scalars it is made of, and a layout of no byte has
    /// none.
    fn held(&self) -> Held {
        if self.numbers().size == BigUint::ZERO {
            return Held::Nothing;
        }
        match self {
            Laid::Scalar(Scalar::Address | Scalar::Handle, _) => Held::Address,
            Laid::Array(element, count) if *count == BigUint::from(1u32) => element.held(),
            Laid::Unaligned(inner) => inner.held(),
            Laid::Record(fields, _) => {
                let mut found = Held::Nothing;
                for (_, laid) in fields.iter().flatten() {
                    found = match (found, laid.held()) {
                        (found, Held::Nothing) => found,
                        (Held::Nothing, here) => here,
                        _ => return Held::More,
                    };
                }
                found
            }
            _ => Held::More,
        }
    }
}

/// `n` times the layout of `T`, with the alignment of `T`.
fn array_layout(
    kernel: &mut Kernel,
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
/// to the largest alignment (`lang.md` section 5). A field held at `0` or
/// tracked has no bytes, and a record of none takes no byte, at alignment
/// one. A field of no size (3.3) takes no byte at alignment one, so it moves
/// no other field.
fn record_layout(
    kernel: &mut Kernel,
    cx: &Context,
    list: &[Binder],
    types: &[Value],
    depth: u32,
    left: &mut u32,
) -> Result<Option<Laid>, Refusal> {
    let mut inner = cx.clone();
    let mut end = BigUint::ZERO;
    let mut largest = BigUint::from(1u32);
    let mut fields = Vec::with_capacity(list.len());
    for (binder, field) in list.iter().zip(types) {
        let erased = is_erased(kernel, &inner, binder, field)?;
        inner = inner.push(Local {
            ty: field.clone(),
            definition: None,
        });
        if erased {
            fields.push(None);
            continue;
        }
        let Some(held) = lay(kernel, &inner, field, depth, left)? else {
            return Ok(None);
        };
        let numbers = held.numbers();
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

/// The least multiple of `by` that is at least `offset`. An alignment is
/// never zero.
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
    fn new(kernel: &Kernel) -> Option<Writer> {
        let builtins = kernel.signature.builtins();
        let all = |list: &[Option<CtorId>]| list.iter().copied().collect::<Option<Vec<_>>>();
        Some(Writer {
            layout: builtins.layout?,
            layouts: all(&builtins.layouts)?.try_into().ok()?,
            scalars: all(&builtins.scalars)?.try_into().ok()?,
            yes: builtins.yes?,
            no: builtins.no?,
        })
    }

    fn ctor(&self, ctor: CtorId, args: Vec<Value>) -> Value {
        Value::new(ValueKind::Ctor(ctor, args))
    }

    fn number(&self, n: &BigUint) -> Value {
        Value::new(ValueKind::Nat(n.clone()))
    }

    /// The call `layout(of)`, which computes when it is asked.
    fn call(&self, of: &Value) -> Value {
        Value::new(ValueKind::Global(
            self.layout,
            vec![Elim::App(vec![of.clone()])],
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
            Laid::Tagged(ctors, start, numbers) => {
                let (size, align) = (self.number(&numbers.size), self.number(&numbers.align));
                self.ctor(
                    self.layouts[7],
                    vec![self.choices(ctors), self.number(start), size, align],
                )
            }
            Laid::Untagged(ctors, numbers) => {
                let (size, align) = (self.number(&numbers.size), self.number(&numbers.align));
                self.ctor(self.layouts[8], vec![self.choices(ctors), size, align])
            }
            Laid::OneWord { empty, full, held } => {
                let place = |n: usize| self.number(&BigUint::from(n));
                self.ctor(
                    self.layouts[11],
                    vec![place(*empty), place(*full), self.write(held)],
                )
            }
        }
    }
}

// ---- the facts in scope ---------------------------------------------------------

/// True when one of `known` says `ty` has no size: a fact `NoSize(T)` with `T`
/// convertible with it, or a fact `function (x: A, ..) -> NoSize(S)` whose `S`
/// matches it, first order, with the parameters of the fact as the only
/// unknowns and every one of them bound (`lang.md` 3.3).
fn covered(kernel: &mut Kernel, depth: Lvl, ty: &Value, known: &[Value]) -> Result<bool, Refusal> {
    for fact in known {
        if let Some(of) = no_size_of(kernel, fact)? {
            if crate::conv::conv(kernel, depth, &of, ty)? {
                return Ok(true);
            }
            continue;
        }
        let fact = whnf(kernel, fact)?;
        let ValueKind::Pi(telescope, closure, _) = fact.kind() else {
            continue;
        };
        let count = binders(kernel, telescope, Origin::CHECKER)?.len();
        let start = kernel
            .cache
            .placeholders(u32::try_from(count).unwrap_or(u32::MAX));
        let vars = fresh(start, count);
        let result = open(kernel, closure, &vars, Origin::CHECKER)?;
        let Some(pattern) = no_size_of(kernel, &result)? else {
            continue;
        };
        let mut unknowns: BTreeMap<Lvl, Option<Value>> = vars
            .iter()
            .filter_map(|var| match var.kind() {
                ValueKind::Var(lvl, _) => Some((*lvl, None)),
                _ => None,
            })
            .collect();
        if matches(kernel, depth, &pattern, ty, &mut unknowns)?
            && unknowns.values().all(Option::is_some)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// True when `ty` is the type of a hypothesis about sizes that `no_size` takes
/// in its `known` list (`lang.md` 3.3): `NoSize(T)`, or a function type,
/// through any number of parameter lists, whose result is `NoSize(S)`.
pub fn is_hypothesis(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
    let mut at = ty.clone();
    // A type function may give a function type again at every step, so the
    // lists opened are counted as the depth of a term is.
    for _ in 0..HYPOTHESIS_LISTS {
        if no_size_of(kernel, &at)?.is_some() {
            return Ok(true);
        }
        let normal = whnf(kernel, &at)?;
        let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
            return Ok(false);
        };
        let count = binders(kernel, telescope, Origin::CHECKER)?.len();
        let start = kernel
            .cache
            .placeholders(u32::try_from(count).unwrap_or(u32::MAX));
        let vars = fresh(start, count);
        at = open(kernel, closure, &vars, Origin::CHECKER)?;
    }
    Err(kernel.refuse(Origin::CHECKER, Why::Limit))
}

/// How many parameter lists a hypothesis about sizes is opened through before
/// the kernel refuses with `Why::Limit`: the depth the core itself allows.
const HYPOTHESIS_LISTS: u32 = 10_000;

/// `T` when `fact` is `NoSize(T)`.
pub(crate) fn no_size_of(kernel: &mut Kernel, fact: &Value) -> Result<Option<Value>, Refusal> {
    let Some(no_size) = kernel.signature.builtins().no_size else {
        return Ok(None);
    };
    let read = |value: &Value| match value.kind() {
        ValueKind::Global(id, spine) if *id == no_size => match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [of] => Some(of.clone()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    };
    if let Some(of) = read(fact) {
        return Ok(Some(of));
    }
    let fact = whnf(kernel, fact)?;
    Ok(read(&fact))
}

/// First-order matching of `pattern` against `target`: the variables of
/// `unknowns` are bound, and nothing else is solved.
fn matches(
    kernel: &mut Kernel,
    depth: Lvl,
    pattern: &Value,
    target: &Value,
    unknowns: &mut BTreeMap<Lvl, Option<Value>>,
) -> Result<bool, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = matches_value(kernel, depth, pattern, target, unknowns, true);
    leave(kernel);
    found
}

fn matches_value(
    kernel: &mut Kernel,
    depth: Lvl,
    pattern: &Value,
    target: &Value,
    unknowns: &mut BTreeMap<Lvl, Option<Value>>,
    may_unfold: bool,
) -> Result<bool, Refusal> {
    use ValueKind as V;
    if let V::Var(lvl, spine) = pattern.kind()
        && spine.is_empty()
        && let Some(slot) = unknowns.get(lvl).cloned()
    {
        return match slot {
            Some(bound) => crate::conv::conv(kernel, depth, &bound, target),
            None => {
                unknowns.insert(*lvl, Some(target.clone()));
                Ok(true)
            }
        };
    }
    if !unknowns.keys().any(|lvl| matching::mentions(pattern, *lvl)) {
        return crate::conv::conv(kernel, depth, pattern, target);
    }
    let answer = match (pattern.kind(), target.kind()) {
        (V::Var(one, s), V::Var(other, t)) if one == other => {
            Some(spines(kernel, depth, s, t, unknowns)?)
        }
        (V::Global(one, s), V::Global(other, t)) if one == other => {
            Some(spines(kernel, depth, s, t, unknowns)?)
        }
        (V::TypeCon(one, a), V::TypeCon(other, b)) if one == other => {
            Some(all(kernel, depth, a, b, unknowns)?)
        }
        (V::Ctor(one, a), V::Ctor(other, b)) if one == other => {
            Some(all(kernel, depth, a, b, unknowns)?)
        }
        (V::Tuple(a), V::Tuple(b)) => Some(all(kernel, depth, a, b, unknowns)?),
        _ => None,
    };
    match answer {
        Some(true) => Ok(true),
        _ if may_unfold => {
            let pattern = whnf(kernel, pattern)?;
            let target = whnf(kernel, target)?;
            matches_value(kernel, depth, &pattern, &target, unknowns, false)
        }
        _ => Ok(false),
    }
}

fn all(
    kernel: &mut Kernel,
    depth: Lvl,
    patterns: &[Value],
    targets: &[Value],
    unknowns: &mut BTreeMap<Lvl, Option<Value>>,
) -> Result<bool, Refusal> {
    if patterns.len() != targets.len() {
        return Ok(false);
    }
    for (pattern, target) in patterns.iter().zip(targets) {
        if !matches(kernel, depth, pattern, target, unknowns)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn spines(
    kernel: &mut Kernel,
    depth: Lvl,
    patterns: &[Elim],
    targets: &[Elim],
    unknowns: &mut BTreeMap<Lvl, Option<Value>>,
) -> Result<bool, Refusal> {
    if patterns.len() != targets.len() {
        return Ok(false);
    }
    for (pattern, target) in patterns.iter().zip(targets) {
        let same = match (pattern, target) {
            (Elim::App(a), Elim::App(b)) => all(kernel, depth, a, b, unknowns)?,
            (Elim::Proj(a), Elim::Proj(b)) => a == b,
            _ => false,
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(true)
}
