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
use lus_core::signature::GlobalKind;
use lus_core::term::Binder;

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

/// True when a declared type has a size: it is one of the types whose layout
/// the backend gives, `Ref`, one word whatever it points to (`lang.md` 2.2,
/// 2.10, 3.3), `Integer` and `Byte`, and `Thread`, the
/// address of the block of a thread (section 5). Every other declared type
/// is a token or an opaque type, with no bytes the program handles.
pub fn in_table(kernel: &Kernel, id: GlobalId) -> bool {
    let builtins = kernel.signature.builtins();
    let id = Some(id);
    builtins.ref_type == id
        || builtins.integer == id
        || builtins.byte == id
        || builtins.thread == id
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

// ---- the layout of a closed type -------------------------------------------------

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

/// How many bytes a word is: an address is a number below `pow2(64)`
/// (`lang.md` 2.10).
const WORD: u32 = 8;

/// How deep a layout is read through the fields of records and the elements
/// of arrays, and how many types one reading visits. A record that holds
/// itself has no layout (`lang.md` section 5), and the reading of one stops
/// here.
const LAYOUT_DEPTH: u32 = 64;
const LAYOUT_TYPES: u32 = 4096;

/// The layout of the type `ty` under the locals of `cx`, when `ty` is closed
/// and section 5 of `lang.md` states its layout. `None` otherwise, and
/// `size(ty)` and `align(ty)` are then atoms of 3.1.
///
/// | The type | Its size | Its alignment |
/// |---|---|---|
/// | `Integer(sign, width)` | the bytes of its width | its size |
/// | `Byte` | 1 | 1 |
/// | `Ref(T)` | one word | one word |
/// | `Array(T, n)`, `n` a closed number | `n` times that of `T` | that of `T` |
/// | `Unaligned(T)` | that of `T` | 1 |
/// | a tuple type, a `type` of one constructor | its fields in the program that have a size, each at the next offset its alignment divides, rounded up to the largest alignment | the largest of its fields |
/// | a `type` of the one-word shape | one word | one word |
/// | any other `type` of several constructors | the tag, one word, then the largest constructor at the offset where all start, rounded up to the alignment | the largest of the word and of the constructors |
///
/// A type that mentions a local is not closed. Section 5 states no layout
/// of a `type` of no constructor, of a function type, of `Str`, of
/// `Thread`, or of a record none of whose fields has a size: each is `None`.
pub fn layout(kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<Option<Layout>, Refusal> {
    let ty = whnf(kernel, ty)?;
    if names_a_local(kernel, cx.depth(), cx.depth(), &ty, LAYOUT_DEPTH)? {
        return Ok(None);
    }
    let mut left = LAYOUT_TYPES;
    lay(kernel, cx, &ty, LAYOUT_DEPTH, &mut left)
}

/// Whether a type names one of the locals below `locals`, as it is written
/// (`lang.md` 3.1): in an argument, in an element or a length, or in the
/// type of a field of a tuple type. A tuple type written under locals holds
/// them all, so its fields are read one by one, the fields before each
/// standing as variables from `above` on. A part that is read no further
/// names a local when it holds one.
fn names_a_local(
    kernel: &mut Kernel,
    locals: Lvl,
    above: Lvl,
    ty: &Value,
    depth: u32,
) -> Result<bool, Refusal> {
    let holds = |value: &Value| (0..locals.0).any(|lvl| matching::mentions(value, Lvl(lvl)));
    if !holds(ty) {
        return Ok(false);
    }
    let Some(depth) = depth.checked_sub(1) else {
        return Ok(true);
    };
    let ty = whnf(kernel, ty)?;
    let parts: Vec<Value> = match ty.kind() {
        ValueKind::TupleTy(telescope, _) => {
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            let fields = fresh(above, list.len());
            let count = u32::try_from(list.len()).unwrap_or(u32::MAX);
            let past = Lvl(above.0.saturating_add(count));
            for (at, binder) in list.iter().enumerate() {
                let before = fields.get(..at).unwrap_or(&[]);
                let field = eval::binder_type(kernel, telescope, binder, before)?;
                if names_a_local(kernel, locals, past, &field, depth)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        ValueKind::Array(elem, len) => vec![elem.clone(), len.clone()],
        ValueKind::TypeCon(_, args) => args.to_vec(),
        ValueKind::Global(_, spine) => match spine.as_slice() {
            [Elim::App(args)] => args.to_vec(),
            _ => return Ok(true),
        },
        _ => return Ok(true),
    };
    for part in &parts {
        if names_a_local(kernel, locals, above, part, depth)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The first level of the variables that stand for the fields of a tuple
/// type while `names_a_variable` reads it. No local is that deep.
const FIELDS: u32 = 1 << 30;

/// The layout of the type `ty` where conversion computes `size(ty)` and
/// `align(ty)` (`lang.md` 2.10): `ty` is closed and section 5 states its
/// layout. Conversion knows no context, so a type is closed here when it
/// names no variable at all, and its fields are read under no local.
///
/// A declared type that is asked inside its own layout holds itself, and
/// has none.
pub(crate) fn closed_layout(kernel: &mut Kernel, ty: &Value) -> Result<Option<Layout>, Refusal> {
    let ty = whnf(kernel, ty)?;
    if names_a_variable(kernel, Lvl(FIELDS), &ty, LAYOUT_DEPTH)? {
        return Ok(None);
    }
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
    let found = lay(kernel, &Context::new(), &ty, LAYOUT_DEPTH, &mut left);
    if former.is_some() {
        kernel.sizing.pop();
    }
    found
}

/// Whether a type names a variable as it is written (`lang.md` 3.1): in an
/// argument, in an element or a length, or in the type of a field of a
/// tuple type. The fields of a tuple type are read one by one, the fields
/// before each standing as variables from `above` on, which are no local.
/// A part that is read no further names a variable when it holds one.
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
    // A closed loop or call computes to what names nothing, though the
    // scope it was written in is held beside it (`lang.md` 1.3, 2.14).
    if ty.reach().mentions_none() {
        return Ok(false);
    }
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
        ValueKind::TypeCon(_, args) => args.to_vec(),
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

/// The layout of the type `ty` as `layout` reads it, with no look at the
/// locals it mentions: a type written under locals holds them even where no
/// field of it reads one, and a part that does read one has no layout by
/// the rules themselves. It is what `Valid` reads a type with (`lang.md`
/// 3.5).
pub(crate) fn layout_as_written(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
) -> Result<Option<Layout>, Refusal> {
    let mut left = LAYOUT_TYPES;
    lay(kernel, cx, ty, LAYOUT_DEPTH, &mut left)
}

fn lay(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    depth: u32,
    left: &mut u32,
) -> Result<Option<Layout>, Refusal> {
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
            let id = Some(*id);
            let args: &[Value] = match spine.as_slice() {
                [] => &[],
                [Elim::App(args)] => args,
                _ => return Ok(None),
            };
            match args {
                [] if id == builtins.byte => Ok(Some(Layout::of(1, 1))),
                [_, width] if id == builtins.integer => {
                    let width = whnf(kernel, width)?;
                    let ValueKind::Ctor(ctor, fields) = width.kind() else {
                        return Ok(None);
                    };
                    if !fields.is_empty() {
                        return Ok(None);
                    }
                    let at = builtins
                        .widths
                        .iter()
                        .position(|known| *known == Some(*ctor));
                    Ok(at
                        .and_then(|at| u32::try_from(at).ok())
                        .map(|at| Layout::of(1 << at, 1 << at)))
                }
                [_] if id == builtins.ref_type => Ok(Some(Layout::of(WORD, WORD))),
                [elem, len] if id == builtins.array => {
                    array_layout(kernel, cx, elem, len, depth, left)
                }
                [of] if id == builtins.unaligned => {
                    Ok(lay(kernel, cx, of, depth, left)?.map(|inner| Layout {
                        size: inner.size,
                        align: BigUint::from(1u32),
                    }))
                }
                _ => Ok(None),
            }
        }
        ValueKind::TupleTy(telescope, _) => {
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
            match ctors.as_slice() {
                [] => Ok(None),
                [ctor] => {
                    let (list, types) = ctor_types(kernel, cx, &params, *ctor)?;
                    record_layout(kernel, cx, &list, &types, depth, left)
                }
                _ => Ok(several(kernel, cx, &params, &ctors, depth, left)?.map(|laid| laid.layout)),
            }
        }
        _ => Ok(None),
    }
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

/// How a `type` of several constructors is laid out (`lang.md` section 5).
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

/// What a constructor holds in the program, as far as the one-word shape
/// asks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Held {
    /// No field in the program that has a size.
    Nothing,
    /// One leaf, a `Ref`.
    Address,
    /// Anything else.
    More,
}

/// The layout of a type of several constructors at the parameters `params`.
/// A type of two constructors, one with no field in the program and one
/// whose one leaf in the program is a `Ref`, is one word. Every other one
/// has a tag: one word at offset 0, then the fields of each constructor as
/// a struct of its own, every one starting at the first offset after the
/// tag that the largest alignment among them divides.
pub(crate) fn several(
    kernel: &mut Kernel,
    cx: &Context,
    params: &[Value],
    ctors: &[CtorId],
    depth: u32,
    left: &mut u32,
) -> Result<Option<Several>, Refusal> {
    let mut records = Vec::with_capacity(ctors.len());
    let mut held = Vec::with_capacity(ctors.len());
    for &ctor in ctors {
        let (list, types) = ctor_types(kernel, cx, params, ctor)?;
        held.push(leaves_held(kernel, cx, &list, &types, depth)?);
        records.push((list, types));
    }
    let word = match held.as_slice() {
        [Held::Nothing, Held::Address] => Some(1),
        [Held::Address, Held::Nothing] => Some(0),
        _ => None,
    };
    if word.is_some() {
        return Ok(Some(Several {
            layout: Layout::of(WORD, WORD),
            word,
            fields_at: BigUint::ZERO,
        }));
    }
    let word_size = BigUint::from(WORD);
    let mut among = BigUint::from(1u32);
    let mut largest = BigUint::ZERO;
    for (list, types) in &records {
        let Some((laid, _)) = struct_layout(kernel, cx, list, types, depth, left)? else {
            return Ok(None);
        };
        among = among.max(laid.align);
        largest = largest.max(laid.size);
    }
    let fields_at = rounded_up(&word_size, &among);
    let align = among.max(word_size);
    Ok(Some(Several {
        layout: Layout {
            size: rounded_up(&(&fields_at + largest), &align),
            align,
        },
        word: None,
        fields_at,
    }))
}

/// What the fields `list`, of the types `types`, hold in the program: the
/// leaves are read through tuple types and types of one constructor.
fn leaves_held(
    kernel: &mut Kernel,
    cx: &Context,
    list: &[Binder],
    types: &[Value],
    depth: u32,
) -> Result<Held, Refusal> {
    if depth == 0 {
        return Ok(Held::More);
    }
    let depth = depth - 1;
    let ref_type = kernel.signature.builtins().ref_type;
    let mut inner = cx.clone();
    let mut found = Held::Nothing;
    for (binder, field) in list.iter().zip(types) {
        let erased = is_erased(kernel, &inner, binder, field)?;
        inner = inner.push(Local {
            ty: field.clone(),
            definition: None,
        });
        if erased || no_size(kernel, &inner, field, &[])? {
            continue;
        }
        let normal = whnf(kernel, field)?;
        let here = match normal.kind() {
            ValueKind::Global(id, spine)
                if Some(*id) == ref_type
                    && matches!(spine.as_slice(), [Elim::App(args)] if args.len() == 1) =>
            {
                Held::Address
            }
            ValueKind::TupleTy(telescope, _) => {
                let list = binders(kernel, telescope, Origin::CHECKER)?;
                let fields = fresh(inner.depth(), list.len());
                let mut types = Vec::with_capacity(list.len());
                for (at, binder) in list.iter().enumerate() {
                    let before = fields.get(..at).unwrap_or(&[]);
                    types.push(eval::binder_type(kernel, telescope, binder, before)?);
                }
                leaves_held(kernel, &inner, &list, &types, depth)?
            }
            ValueKind::TypeCon(id, args) => match constructors(kernel, *id, args)? {
                Some((params, ctors)) if ctors.len() == 1 => {
                    let Some(&ctor) = ctors.first() else {
                        return Ok(Held::More);
                    };
                    let (list, types) = ctor_types(kernel, &inner, &params, ctor)?;
                    leaves_held(kernel, &inner, &list, &types, depth)?
                }
                _ => Held::More,
            },
            _ => Held::More,
        };
        found = match (found, here) {
            (found, Held::Nothing) => found,
            (Held::Nothing, here) => here,
            _ => return Ok(Held::More),
        };
    }
    Ok(found)
}

/// `n` times the layout of `T`, with the alignment of `T`.
fn array_layout(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    len: &Value,
    depth: u32,
    left: &mut u32,
) -> Result<Option<Layout>, Refusal> {
    let Some(count) = eval::closed_number(kernel, len)? else {
        return Ok(None);
    };
    Ok(lay(kernel, cx, elem, depth, left)?.map(|inner| Layout {
        size: inner.size * count,
        align: inner.align,
    }))
}

/// The layout of a record whose fields are `list`, of the types `types`,
/// each read under the fields before it: a C struct of the fields that are
/// in the program and have a size (`lang.md` section 5). `None` when no
/// field is one: section 5 states no layout of such a record.
fn record_layout(
    kernel: &mut Kernel,
    cx: &Context,
    list: &[Binder],
    types: &[Value],
    depth: u32,
    left: &mut u32,
) -> Result<Option<Layout>, Refusal> {
    Ok(struct_layout(kernel, cx, list, types, depth, left)?
        .and_then(|(laid, any)| any.then_some(laid)))
}

/// The C struct of the fields that are in the program and have a size, and
/// whether there is one. With none it takes no byte, at alignment 1.
fn struct_layout(
    kernel: &mut Kernel,
    cx: &Context,
    list: &[Binder],
    types: &[Value],
    depth: u32,
    left: &mut u32,
) -> Result<Option<(Layout, bool)>, Refusal> {
    let mut inner = cx.clone();
    let mut end = BigUint::ZERO;
    let mut largest: Option<BigUint> = None;
    for (binder, field) in list.iter().zip(types) {
        let erased = is_erased(kernel, &inner, binder, field)?;
        inner = inner.push(Local {
            ty: field.clone(),
            definition: None,
        });
        if erased || no_size(kernel, &inner, field, &[])? {
            continue;
        }
        let Some(held) = lay(kernel, &inner, field, depth, left)? else {
            return Ok(None);
        };
        end = rounded_up(&end, &held.align) + held.size;
        largest = Some(match largest {
            Some(known) => known.max(held.align),
            None => held.align,
        });
    }
    let any = largest.is_some();
    let align = largest.unwrap_or_else(|| BigUint::from(1u32));
    Ok(Some((
        Layout {
            size: rounded_up(&end, &align),
            align,
        },
        any,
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
