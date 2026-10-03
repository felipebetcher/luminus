//! Whether a value has no empty cell in it (`lang.md` 3.1, "`Full`"):
//! `Filled(T, value)` is decided by looking at `T`, then at the value.
//!
//! A type that holds no array has no cell, so every value of it is filled.
//! An array is the list of the contents of its cells, and it is filled when
//! each is `.Init` of a value that is: the list is read as it is written.
//! A tuple and a constructor written out are read field by field. What is
//! not written is filled only where a fact among the hypotheses says so:
//! `Filled` of that value, or of every value of its type. A type whose
//! layout is not known may hold an array.

use lus_core::ids::{GlobalId, Origin, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::Binder;

use crate::conv::conv;
use crate::eval::{self, binders, closed_number, enter, eval, fresh, leave, open, whnf, whnf_to};
use crate::size::{self, constructors, ctor_fields, ctor_types};
use crate::typing::{Context, Local};
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why, integers};

/// How deep a type or a value is read.
const DEPTH: u32 = 64;

/// How many cells of one list are read.
const MAX_CELLS: usize = 1 << 16;

/// `(T, value)` when `fact` is `Filled(T, value)`.
pub(crate) fn filled_of(
    kernel: &mut Kernel,
    fact: &Value,
) -> Result<Option<(Value, Value)>, Refusal> {
    let Some(filled) = kernel.signature.builtins().filled else {
        return Ok(None);
    };
    let normal = whnf(kernel, fact)?;
    let ValueKind::Global(id, spine) = normal.kind() else {
        return Ok(None);
    };
    match spine.as_slice() {
        [Elim::App(args)] if *id == filled => match args.as_slice() {
            [ty, value] => Ok(Some((ty.clone(), value.clone()))),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// True when every cell of every array in `value`, of the type `ty`, is
/// full, under the locals of `cx` and the hypotheses `facts`. False when a
/// cell is empty and when nothing is decided.
pub fn filled(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    value: &Value,
    facts: &[Value],
) -> Result<bool, Refusal> {
    let mut known = Vec::new();
    for fact in facts {
        if let Some(pair) = filled_of(kernel, fact)? {
            known.push(Known::Value(pair.0, pair.1));
            continue;
        }
        // `function (value: T) -> Filled(T, value)`: every value of `T`.
        let normal = whnf(kernel, fact)?;
        let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
            continue;
        };
        if binders(kernel, telescope, Origin::CHECKER)?.len() != 1 {
            continue;
        }
        let vars = fresh(cx.depth(), 1);
        let result = open(kernel, closure, &vars, Origin::CHECKER)?;
        let Some((of, held)) = filled_of(kernel, &result)? else {
            continue;
        };
        let held = whnf(kernel, &held)?;
        let is_binder = matches!(
            held.kind(),
            ValueKind::Var(lvl, spine) if *lvl == cx.depth() && spine.is_empty()
        );
        // The type is the one of the binder, and does not name it.
        let binder_ty = match binders(kernel, telescope, Origin::CHECKER)?.first() {
            Some(binder) => eval::binder_type(kernel, telescope, binder, &[])?,
            None => continue,
        };
        if is_binder && conv(kernel, cx.depth(), &of, &binder_ty)? {
            known.push(Known::Every(binder_ty));
        }
    }
    value_at(kernel, cx, ty, value, &known, DEPTH)
}

/// A hypothesis that answers for a value that is not written.
enum Known {
    /// `Filled(T, value)`.
    Value(Value, Value),
    /// Every value of this type is filled.
    Every(Value),
}

fn assumed(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    value: &Value,
    known: &[Known],
) -> Result<bool, Refusal> {
    for fact in known {
        let said = match fact {
            Known::Value(of, held) => {
                conv(kernel, cx.depth(), of, ty)? && conv(kernel, cx.depth(), held, value)?
            }
            Known::Every(of) => conv(kernel, cx.depth(), of, ty)?,
        };
        if said {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether a type holds an array in a field in the program, at any depth.
/// `None` where its layout is not known.
pub(crate) fn holds_array(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
) -> Result<Option<bool>, Refusal> {
    let mut formers = Vec::new();
    holds(kernel, cx, ty, &mut formers, DEPTH)
}

/// A former whose fields are being read, with its arguments.
type Former = (TypeConId, Vec<Value>);

fn holds(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    formers: &mut Vec<Former>,
    depth: u32,
) -> Result<Option<bool>, Refusal> {
    if depth == 0 {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    }
    let depth = depth - 1;
    enter(kernel, Origin::CHECKER)?;
    let found = holds_in(kernel, cx, ty, formers, depth);
    leave(kernel);
    found
}

fn holds_in(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    formers: &mut Vec<Former>,
    depth: u32,
) -> Result<Option<bool>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let ty = whnf(kernel, ty)?;
    match ty.kind() {
        ValueKind::Array(..) => Ok(Some(true)),
        // A code address.
        ValueKind::Pi(..) => Ok(Some(false)),
        ValueKind::Global(global, spine) => {
            let id = Some(*global);
            let args: &[Value] = match spine.as_slice() {
                [] => &[],
                [Elim::App(args)] => args,
                _ => return Ok(None),
            };
            match args {
                [_, _] if id == builtins.array => Ok(Some(true)),
                [of] if id == builtins.unaligned => holds(kernel, cx, of, formers, depth),
                // An integer type whose keys are not closed has no layout.
                [sign, width] if id == builtins.integer => {
                    let closed = integers::sign_of(kernel, sign)?.is_some()
                        && integers::width_of(kernel, width)?.is_some();
                    Ok(closed.then_some(false))
                }
                // A declared type: a word, a byte, an address, or a type
                // with no bytes. A definition that stays a name has no
                // layout that is known (`lang.md` 3.1).
                _ => match kernel.signature.global(*global).map(|decl| decl.kind) {
                    Some(GlobalKind::Extern) => Ok(Some(false)),
                    _ => Ok(None),
                },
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
            record_holds(kernel, cx, &list, &types, formers, depth)
        }
        ValueKind::TypeCon(id, args) => {
            // The former met again at the same arguments adds nothing to
            // what its fields hold. At other arguments it is another type,
            // read no further here: nothing is decided of it.
            let mut again = None;
            for (former, before) in formers.iter() {
                if former != id {
                    continue;
                }
                let same = before.len() == args.len()
                    && before
                        .iter()
                        .zip(args)
                        .try_fold(true, |same, (one, other)| {
                            Ok::<_, Refusal>(same && conv(kernel, cx.depth(), one, other)?)
                        })?;
                again = Some(same);
                if same {
                    break;
                }
            }
            match again {
                Some(true) => return Ok(Some(false)),
                Some(false) => return Ok(None),
                None => {}
            }
            let Some((params, ctors)) = constructors(kernel, *id, args)? else {
                return Ok(None);
            };
            formers.push((*id, args.clone()));
            let mut found = Some(false);
            for ctor in ctors {
                let (list, types) = ctor_types(kernel, cx, &params, ctor)?;
                match record_holds(kernel, cx, &list, &types, formers, depth)? {
                    Some(false) => {}
                    Some(true) => {
                        found = Some(true);
                        break;
                    }
                    None => found = None,
                }
            }
            formers.pop();
            Ok(found)
        }
        _ => Ok(None),
    }
}

fn record_holds(
    kernel: &mut Kernel,
    cx: &Context,
    list: &[Binder],
    types: &[Value],
    formers: &mut Vec<Former>,
    depth: u32,
) -> Result<Option<bool>, Refusal> {
    let mut inner = cx.clone();
    let mut found = Some(false);
    for (binder, field) in list.iter().zip(types) {
        let erased = size::is_erased(kernel, &inner, binder, field)?;
        inner = inner.push(Local {
            ty: field.clone(),
            definition: None,
        });
        if erased {
            continue;
        }
        match holds(kernel, &inner, field, formers, depth)? {
            Some(false) => {}
            Some(true) => return Ok(Some(true)),
            None => found = None,
        }
    }
    Ok(found)
}

fn value_at(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    value: &Value,
    known: &[Known],
    depth: u32,
) -> Result<bool, Refusal> {
    if depth == 0 {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    }
    let depth = depth - 1;
    enter(kernel, Origin::CHECKER)?;
    let found = value_in(kernel, cx, ty, value, known, depth);
    leave(kernel);
    found
}

fn value_in(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    value: &Value,
    known: &[Known],
    depth: u32,
) -> Result<bool, Refusal> {
    if holds_array(kernel, cx, ty)? == Some(false) {
        return Ok(true);
    }
    // A value in hand has no empty cell (`lang.md` 2.10).
    if assumed(kernel, cx, ty, value, known)? || crate::cells::in_hand(kernel, cx, value)? {
        return Ok(true);
    }
    let builtins = *kernel.signature.builtins();
    let normal = whnf(kernel, ty)?;
    match normal.kind() {
        ValueKind::Array(elem, _) => cells(kernel, cx, elem, value, known, depth),
        ValueKind::Global(id, spine) => {
            let id = Some(*id);
            let [Elim::App(args)] = spine.as_slice() else {
                return Ok(false);
            };
            match args.as_slice() {
                [elem, _] if id == builtins.array => cells(kernel, cx, elem, value, known, depth),
                [of] if id == builtins.unaligned => {
                    let packed = whnf_to(kernel, value, &[builtins.pack])?;
                    match call_of(&packed, &[builtins.pack]) {
                        Some((_, [_, item])) => value_at(kernel, cx, of, item, known, depth),
                        _ => Ok(false),
                    }
                }
                _ => Ok(false),
            }
        }
        ValueKind::TupleTy(telescope, _) => {
            let written = whnf(kernel, value)?;
            let ValueKind::Tuple(values) = written.kind() else {
                return Ok(false);
            };
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            if list.len() != values.len() {
                return Ok(false);
            }
            let mut types = Vec::with_capacity(list.len());
            for (at, binder) in list.iter().enumerate() {
                let before = values.get(..at).unwrap_or(&[]);
                types.push(eval::binder_type(kernel, telescope, binder, before)?);
            }
            fields(kernel, cx, &list, &types, values, known, depth)
        }
        ValueKind::TypeCon(id, args) => {
            let Some((params, _)) = constructors(kernel, *id, args)? else {
                return Ok(false);
            };
            let written = whnf(kernel, value)?;
            let ValueKind::Ctor(ctor, values) = written.kind() else {
                return Ok(false);
            };
            let list = ctor_fields(kernel, *ctor)?;
            if values.len() != params.len() + list.len() {
                return Ok(false);
            }
            let values = values.get(params.len()..).unwrap_or(&[]);
            let env = Env::new().extend(&params);
            let mut types = Vec::with_capacity(list.len());
            for (at, binder) in list.iter().enumerate() {
                let before = values.get(..at).unwrap_or(&[]);
                types.push(eval(kernel, &env.extend(before), binder.ty)?);
            }
            fields(kernel, cx, &list, &types, values, known, depth)
        }
        _ => Ok(false),
    }
}

/// The fields of a value written out: each field in the program is filled
/// at its type.
fn fields(
    kernel: &mut Kernel,
    cx: &Context,
    list: &[Binder],
    types: &[Value],
    values: &[Value],
    known: &[Known],
    depth: u32,
) -> Result<bool, Refusal> {
    for ((binder, field), value) in list.iter().zip(types).zip(values) {
        if size::is_erased(kernel, cx, binder, field)? {
            continue;
        }
        if !value_at(kernel, cx, field, value, known, depth)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The cells of an array, a list of contents of `elem`: each is `.Init` of
/// a value that is filled.
fn cells(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    list: &Value,
    known: &[Known],
    depth: u32,
) -> Result<bool, Refusal> {
    if depth == 0 {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    }
    let depth = depth - 1;
    let builtins = *kernel.signature.builtins();
    let heads = [
        builtins.contents,
        builtins.append,
        builtins.replicate,
        builtins.take,
        builtins.drop,
        builtins.update,
    ];
    let mut list = list.clone();
    for _ in 0..MAX_CELLS {
        eval::step(kernel, Origin::CHECKER)?;
        let normal = match call_of(&list, &heads) {
            Some(_) => list.clone(),
            None => whnf_to(kernel, &list, &heads)?,
        };
        if let Some((id, args)) = call_of(&normal, &heads) {
            let id = Some(id);
            match args {
                [_, items] if id == builtins.contents => {
                    return values(kernel, cx, elem, items, known, depth);
                }
                [_, left, right] if id == builtins.append => {
                    if !cells(kernel, cx, elem, left, known, depth)? {
                        return Ok(false);
                    }
                    list = right.clone();
                    continue;
                }
                [_, count, item] if id == builtins.replicate => {
                    if closed_number(kernel, count)?.is_some_and(|count| count == 0u8.into()) {
                        return Ok(true);
                    }
                    return content(kernel, cx, elem, item, known, depth);
                }
                [_, _, from] if id == builtins.take || id == builtins.drop => {
                    list = from.clone();
                    continue;
                }
                [_, from, _, cell] if id == builtins.update => {
                    if !content(kernel, cx, elem, cell, known, depth)? {
                        return Ok(false);
                    }
                    list = from.clone();
                    continue;
                }
                _ => return Ok(false),
            }
        }
        // A hypothesis says it of the array that is these cells, stated
        // at an array of `elem`: at another type it says nothing of them.
        for fact in known {
            if let Known::Value(of, held) = fact
                && conv(kernel, cx.depth(), held, &normal)?
                && let Some(of) = element(kernel, of)?
                && conv(kernel, cx.depth(), &of, elem)?
            {
                return Ok(true);
            }
        }
        match normal.kind() {
            ValueKind::Ctor(id, args) if Some(*id) == builtins.nil && args.len() <= 1 => {
                return Ok(true);
            }
            ValueKind::Ctor(id, args) if Some(*id) == builtins.cons => {
                let [.., head, tail] = args.as_slice() else {
                    return Ok(false);
                };
                if !content(kernel, cx, elem, head, known, depth)? {
                    return Ok(false);
                }
                list = tail.clone();
            }
            _ => return Ok(false),
        }
    }
    Err(kernel.refuse(Origin::CHECKER, Why::Limit))
}

/// The element type of an array type.
fn element(kernel: &mut Kernel, ty: &Value) -> Result<Option<Value>, Refusal> {
    let array = kernel.signature.builtins().array;
    let normal = whnf(kernel, ty)?;
    Ok(match normal.kind() {
        ValueKind::Array(elem, _) => Some(elem.clone()),
        ValueKind::Global(id, spine) if Some(*id) == array => match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [elem, _] => Some(elem.clone()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    })
}

/// One cell: `.Init(x)` with `x` filled.
fn content(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    cell: &Value,
    known: &[Known],
    depth: u32,
) -> Result<bool, Refusal> {
    let init = kernel.signature.builtins().init;
    let normal = whnf(kernel, cell)?;
    match normal.kind() {
        ValueKind::Ctor(id, args) if Some(*id) == init => match args.as_slice() {
            [.., held] => value_at(kernel, cx, elem, held, known, depth),
            [] => Ok(false),
        },
        _ => Ok(false),
    }
}

/// A list of values of `elem`: each is filled. Every value is where `elem`
/// holds no array, or where a fact says it of every value of `elem`.
fn values(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    items: &Value,
    known: &[Known],
    depth: u32,
) -> Result<bool, Refusal> {
    if holds_array(kernel, cx, elem)? == Some(false) {
        return Ok(true);
    }
    // A fact says it of every value of the type, written out or not.
    for fact in known {
        if let Known::Every(of) = fact
            && conv(kernel, cx.depth(), of, elem)?
        {
            return Ok(true);
        }
    }
    let builtins = *kernel.signature.builtins();
    let mut items = items.clone();
    for _ in 0..MAX_CELLS {
        eval::step(kernel, Origin::CHECKER)?;
        let normal = whnf(kernel, &items)?;
        match normal.kind() {
            ValueKind::Ctor(id, args) if Some(*id) == builtins.nil && args.len() <= 1 => {
                return Ok(true);
            }
            ValueKind::Ctor(id, args) if Some(*id) == builtins.cons => {
                let [.., head, tail] = args.as_slice() else {
                    return Ok(false);
                };
                if !value_at(kernel, cx, elem, head, known, depth)? {
                    return Ok(false);
                }
                items = tail.clone();
            }
            _ => return Ok(false),
        }
    }
    Err(kernel.refuse(Origin::CHECKER, Why::Limit))
}

/// The global and the arguments of `value` when it is a call of one of
/// `heads`.
fn call_of<'a>(value: &'a Value, heads: &[Option<GlobalId>]) -> Option<(GlobalId, &'a [Value])> {
    match value.kind() {
        ValueKind::Global(id, spine) if heads.contains(&Some(*id)) => match spine.as_slice() {
            [Elim::App(args)] => Some((*id, args.as_slice())),
            _ => None,
        },
        _ => None,
    }
}
