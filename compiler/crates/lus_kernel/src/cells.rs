//! Arrays and the lists that are their contents (`lang.md` 2.10, 2.11): the
//! type of an array, of a list literal and of a repeat; a literal checked
//! against an array; and, in an erased position, a list of contents that
//! stands for an array once its length is decided.

use lus_core::ids::{GlobalId, Lvl, Origin, TermId};
use lus_core::term::{SortClass, Term};

use crate::class::{self, Class4};
use crate::conv::conv;
use crate::eval::whnf;
use crate::eval::{binder_type, binders, enter, eval, leave};
use crate::typing::{Context, Position, check, is_type, type_of};
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why, arith};

/// `Nat`, as a value.
fn nat_type(kernel: &Kernel, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().nat {
        Some(nat) => Ok(Value::new(ValueKind::TypeCon(nat, Vec::new()))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

// ---- the terms ---------------------------------------------------------------------

/// The type of `Array(elem, len)`: `elem` is a type of class `1` or `*`, and
/// `len` is a `Nat` (`lang.md` 2.10).
pub(crate) fn array_type(
    kernel: &mut Kernel,
    cx: &Context,
    elem: TermId,
    len: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let level = is_type(kernel, &cx.erased(), elem)?;
    let elem_ty = eval(kernel, cx.env(), elem)?;
    if class::class_of(kernel, cx, &elem_ty)? == Class4::Zero {
        return Err(kernel.refuse(at, Why::Class));
    }
    let nat = nat_type(kernel, at)?;
    check(kernel, &cx.erased(), len, &nat)?;
    Ok(Value::new(ValueKind::Sort(level, SortClass::One)))
}

/// The type of `[a, b]`: a `List` of `elem`.
pub(crate) fn list_type(
    kernel: &mut Kernel,
    cx: &Context,
    elem: TermId,
    items: &[TermId],
    at: Origin,
) -> Result<Value, Refusal> {
    is_type(kernel, &cx.erased(), elem)?;
    let elem_ty = eval(kernel, cx.env(), elem)?;
    for &item in items {
        check(kernel, cx, item, &elem_ty)?;
    }
    list_of(kernel, elem_ty, at)
}

/// The type of `[item; count]`: a `List` of `elem`, with `count` a `Nat`.
pub(crate) fn repeat_type(
    kernel: &mut Kernel,
    cx: &Context,
    elem: TermId,
    item: TermId,
    count: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    is_type(kernel, &cx.erased(), elem)?;
    let elem_ty = eval(kernel, cx.env(), elem)?;
    check(kernel, cx, item, &elem_ty)?;
    let nat = nat_type(kernel, at)?;
    check(kernel, &cx.erased(), count, &nat)?;
    list_of(kernel, elem_ty, at)
}

/// Checks `[a, b]` or `[item; count]` against `Array(T, n)`, and says
/// whether `term` was one of them against an array. The literal is a value
/// of the array when its element type converts with `T` and the number of
/// its items, or its count, converts with `n` (`lang.md` 2.10); otherwise it
/// is a `List`, typed as one.
pub(crate) fn array_value(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    let literal = match store.term(term) {
        Some(Term::List(elem, items)) => (elem, Shape::Items(store.terms(items).to_vec())),
        Some(Term::Repeat(elem, item, count)) => (elem, Shape::Repeat(item, count)),
        _ => return Ok(false),
    };
    let expected = whnf(kernel, expected)?;
    let ValueKind::Array(elem_ty, len) = expected.kind() else {
        return Ok(false);
    };
    let at = store.origin(term).unwrap_or(Origin::CHECKER);
    let (elem, shape) = literal;
    is_type(kernel, &cx.erased(), elem)?;
    let written = eval(kernel, cx.env(), elem)?;
    if !conv(kernel, cx.depth(), &written, elem_ty)? {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    let length = match shape {
        Shape::Repeat(item, count) => {
            check(kernel, cx, item, elem_ty)?;
            let nat = nat_type(kernel, at)?;
            check(kernel, &cx.erased(), count, &nat)?;
            eval(kernel, cx.env(), count)?
        }
        Shape::Items(items) => {
            for &item in &items {
                check(kernel, cx, item, elem_ty)?;
            }
            Value::new(ValueKind::Nat(items.len().into()))
        }
    };
    if !conv(kernel, cx.depth(), &length, len)? {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    Ok(true)
}

/// The value of `term` where a type names it, when `term` is a list literal
/// or a repeat that was checked as a value of the array type `expected`. An
/// `Array(T, n)` in an erased position is the list of the contents of its
/// cells (`lang.md` 2.10), and the cells of a literal are full: `[a, b]` is
/// `contents([a, b])`, and `[e; n]` is `[.Init(e); n]`. `None` for any other
/// term, which is what it evaluates to: a list of contents given for an array
/// is that list already.
pub(crate) fn array_literal(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<Option<Value>, Refusal> {
    let store = kernel.store;
    let (elem, repeat) = match store.term(term) {
        Some(Term::List(elem, _)) => (elem, None),
        Some(Term::Repeat(elem, item, count)) => (elem, Some((item, count))),
        _ => return Ok(None),
    };
    let expected = whnf(kernel, expected)?;
    let ValueKind::Array(elem_ty, _) = expected.kind() else {
        return Ok(None);
    };
    let written = eval(kernel, cx.env(), elem)?;
    if !conv(kernel, cx.depth(), &written, elem_ty)? {
        return Ok(None);
    }
    let builtins = *kernel.signature.builtins();
    let call = |function: GlobalId, args: Vec<Value>| {
        Value::new(ValueKind::Global(function, vec![Elim::App(args)]))
    };
    match repeat {
        None => {
            let Some(contents) = builtins.contents else {
                return Ok(None);
            };
            let items = eval(kernel, cx.env(), term)?;
            Ok(Some(call(contents, vec![written, items])))
        }
        Some((item, count)) => {
            let (Some(replicate), Some(content), Some(init)) =
                (builtins.replicate, builtins.content, builtins.init)
            else {
                return Ok(None);
            };
            let item = eval(kernel, cx.env(), item)?;
            let count = eval(kernel, cx.env(), count)?;
            let cell = Value::new(ValueKind::TypeCon(content, vec![written.clone()]));
            let full = Value::new(ValueKind::Ctor(init, vec![written, item]));
            Ok(Some(call(replicate, vec![cell, count, full])))
        }
    }
}

/// Whether a term stands for an array where a list of contents is asked, or
/// the other way (`lang.md` 2.10).
pub(crate) enum Stands {
    /// It does, and is checked.
    Checked,
    /// It does not, and was not typed.
    No,
    /// It does not. Its type was found on the way, and is given so that the
    /// term is not typed again.
    Typed(Value),
}

/// Checks a list of contents against `Array(T, n)` in an erased position,
/// and says whether `term` was one. There an array is the list of the
/// contents of its cells, a `List(Content(T))` of length `n` (`lang.md`
/// 2.10): a term of that type stands for the array when its length is
/// decided equal to `n`. The length is read by [`list_length`], and the
/// equality goes to conversion and then to the arithmetic of 3.1 with the
/// facts in scope. A list whose length is not decided is `Why::Mismatch`.
///
/// Any other term does not stand for the array: one of another type, one in
/// a position that runs or is tracked, where a list of class `0` is no
/// array.
pub(crate) fn array_content(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<Stands, Refusal> {
    if cx.position() != Position::Erased {
        return Ok(Stands::No);
    }
    let expected = whnf(kernel, expected)?;
    let ValueKind::Array(elem_ty, len) = expected.kind() else {
        return Ok(Stands::No);
    };
    let builtins = *kernel.signature.builtins();
    let (Some(content), Some(list)) = (builtins.content, builtins.list) else {
        return Ok(Stands::No);
    };
    // What cannot be typed is refused where the term is typed against the
    // array itself.
    let Ok(typed) = type_of(kernel, cx, term) else {
        return Ok(Stands::No);
    };
    let found = whnf(kernel, &typed)?;
    let ValueKind::TypeCon(outer, args) = found.kind() else {
        return Ok(Stands::Typed(typed));
    };
    let [cell] = args.as_slice() else {
        return Ok(Stands::Typed(typed));
    };
    if *outer != list {
        return Ok(Stands::Typed(typed));
    }
    let cell = whnf(kernel, cell)?;
    let held = match cell.kind() {
        ValueKind::TypeCon(inner, args) if *inner == content => args.first().cloned(),
        _ => None,
    };
    let Some(held) = held else {
        return Ok(Stands::Typed(typed));
    };
    if !conv(kernel, cx.depth(), &held, elem_ty)? {
        return Ok(Stands::Typed(typed));
    }
    let at = kernel.store.origin(term).unwrap_or(Origin::CHECKER);
    let decided = match term_length(kernel, cx, &cell, term)? {
        Some(length) => {
            length_decided(kernel, cx, &length, len)? || {
                let same = nat_type(kernel, at).ok().zip(builtins.eq).map(|(nat, eq)| {
                    Value::new(ValueKind::TypeCon(eq, vec![nat, length, len.clone()]))
                });
                match same {
                    Some(same) => arith::decides(kernel, cx, &same)?,
                    None => false,
                }
            }
        }
        None => false,
    };
    if !decided {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    Ok(Stands::Checked)
}

/// Checks a term of an array type against `List(Content(T))` in an erased
/// position, and says whether `term` was one. There an `Array(T, n)` is the
/// list of the contents of its cells (`lang.md` 2.10), so a term of that
/// type stands where that list is asked, whatever `n` is.
///
/// Any other term does not stand for the list, and none does in a position
/// that runs or is tracked.
pub(crate) fn content_list(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<Stands, Refusal> {
    if cx.position() != Position::Erased {
        return Ok(Stands::No);
    }
    let builtins = *kernel.signature.builtins();
    let (Some(content), Some(list)) = (builtins.content, builtins.list) else {
        return Ok(Stands::No);
    };
    let expected = whnf(kernel, expected)?;
    let ValueKind::TypeCon(outer, args) = expected.kind() else {
        return Ok(Stands::No);
    };
    let [cell] = args.as_slice() else {
        return Ok(Stands::No);
    };
    if *outer != list {
        return Ok(Stands::No);
    }
    let cell = whnf(kernel, cell)?;
    let held = match cell.kind() {
        ValueKind::TypeCon(inner, args) if *inner == content => args.first().cloned(),
        _ => None,
    };
    let Some(held) = held else {
        return Ok(Stands::No);
    };
    // What cannot be typed is refused where the term is typed against the
    // list itself.
    let Ok(typed) = type_of(kernel, cx, term) else {
        return Ok(Stands::No);
    };
    let found = whnf(kernel, &typed)?;
    let ValueKind::Array(elem_ty, _) = found.kind() else {
        return Ok(Stands::Typed(typed));
    };
    Ok(match conv(kernel, cx.depth(), elem_ty, &held)? {
        true => Stands::Checked,
        false => Stands::Typed(typed),
    })
}

/// The length of the list `value`, whose items are of type `elem`, as a
/// number the arithmetic of 3.1 reads (`lang.md` 2.10). `None` where the
/// library declares no `length`.
///
/// A list written out is read by the computation of `length`: `.Nil` is 0
/// and `.Cons` one more than its tail. A variable whose type is
/// `Array(T, m)` is `m` long, which `array_len` of `memory.lus` states. A
/// call of a list function of the prelude is read by the equation the
/// prelude proves of its length, where the library declares that equation
/// ([`Law`]):
///
/// | The list | Its length | The equation |
/// |---|---|---|
/// | `replicate(k, e)` | `k` | `length_replicate` |
/// | `append(a, b)` | `add` of the two lengths | `length_append` |
/// | `take(k, a)`, where `k` is decided at most the length of `a` | `k` | `length_take` |
/// | any other `take(k, a)` | `sub(n, sub(n, k))`, with `n` the length of `a` | `length_take_any` |
/// | `drop(k, a)` | `sub(length(a), k)`: it truncates | `length_drop` |
/// | `update(a, i, c)` | the length of `a` | `length_update` |
/// | `set_nth(a, i, v)` | the length of `a` | `length_set_nth` |
/// | `contents(a)` | the length of `a` | `length_contents` |
///
/// Any other list is `length(value)` as it stands, an atom of 3.1: only a
/// fact in scope says what it is.
fn list_length(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = read_length(kernel, cx, elem, value);
    leave(kernel);
    found
}

fn read_length(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let Some(length) = builtins.length else {
        return Ok(None);
    };
    // A call of a list function is read as it stands: at arguments that are
    // no constructors its body is a `match` that waits, which names no
    // function.
    if let ValueKind::Global(id, spine) = value.kind()
        && let [Elim::App(args)] = spine.as_slice()
    {
        let mut inner = |kernel: &mut Kernel, at: usize, elem: &Value| match args.get(at) {
            Some(items) => list_length(kernel, cx, elem, items),
            None => Ok(None),
        };
        if let Some(read) = call_length(kernel, cx, *id, args, &mut inner)? {
            return Ok(read);
        }
    }
    // A variable of an array type is the list of the contents of that
    // array.
    if let ValueKind::Var(lvl, spine) = value.kind()
        && spine.is_empty()
        && let Some(local) = cx.at_level(*lvl)
    {
        let ty = local.ty.clone();
        if let ValueKind::Array(_, len) = whnf(kernel, &ty)?.kind() {
            return Ok(Some(len.clone()));
        }
    }
    let unread = call(length, vec![elem.clone(), value.clone()]);
    let mut items = 0u64;
    let mut rest = whnf(kernel, value)?;
    loop {
        let tail = match rest.kind() {
            ValueKind::Ctor(ctor, args) if Some(*ctor) == builtins.nil && args.len() == 1 => {
                return Ok(Some(Value::new(ValueKind::Nat(items.into()))));
            }
            ValueKind::Ctor(ctor, args) if Some(*ctor) == builtins.cons => match args.as_slice() {
                [_, _, tail] => tail.clone(),
                _ => break,
            },
            _ => break,
        };
        items = items.saturating_add(1);
        rest = tail;
        // The tail of a list that is written out may be a call again, read
        // as it stands.
        if matches!(rest.kind(), ValueKind::Global(..) | ValueKind::Var(..)) {
            break;
        }
        rest = whnf(kernel, &rest)?;
    }
    if items == 0 {
        return Ok(Some(unread));
    }
    let (Some(add), Some(tail)) = (builtins.add, list_length(kernel, cx, elem, &rest)?) else {
        return Ok(None);
    };
    let front = Value::new(ValueKind::Nat(items.into()));
    Ok(Some(call(add, vec![front, tail])))
}

/// The length of the list the term `term` is, whose items are of type
/// `elem`: [`list_length`] of its value, where a term whose type is
/// `Array(T, m)` is `m` long, whatever its shape, itself or as an argument
/// of a list function (`lang.md` 2.10).
fn term_length(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    term: TermId,
) -> Result<Option<Value>, Refusal> {
    let at = kernel.store.origin(term).unwrap_or(Origin::CHECKER);
    enter(kernel, at)?;
    let found = read_term_length(kernel, cx, elem, term);
    leave(kernel);
    found
}

fn read_term_length(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    term: TermId,
) -> Result<Option<Value>, Refusal> {
    let store = kernel.store;
    if let Some(Term::App(fun, args)) = store.term(term)
        && let Some(Term::Global(id)) = store.term(fun)
    {
        let terms = store.terms(args).to_vec();
        let mut values = Vec::with_capacity(terms.len());
        for &arg in &terms {
            values.push(eval(kernel, cx.env(), arg)?);
        }
        let mut inner = |kernel: &mut Kernel, at: usize, elem: &Value| match terms.get(at) {
            Some(&items) => term_length(kernel, cx, elem, items),
            None => Ok(None),
        };
        if let Some(read) = call_length(kernel, cx, id, &values, &mut inner)? {
            return Ok(read);
        }
    }
    // A literal is as long as it is written: `[a, b]` has its items, and
    // `[e; k]` has `k` of them (`lang.md` 2.11).
    match store.term(term) {
        Some(Term::Repeat(_, _, count)) => return eval(kernel, cx.env(), count).map(Some),
        Some(Term::List(_, items)) => {
            let items = store.terms(items).len();
            return Ok(Some(Value::new(ValueKind::Nat(items.into()))));
        }
        _ => {}
    }
    // What cannot be typed is refused where the whole list is typed.
    if let Ok(ty) = type_of(kernel, cx, term)
        && let ValueKind::Array(_, len) = whnf(kernel, &ty)?.kind()
    {
        return Ok(Some(len.clone()));
    }
    let value = eval(kernel, cx.env(), term)?;
    list_length(kernel, cx, elem, &value)
}

/// Reads the length of a list given to a call: the argument of that number,
/// whose items are of that type.
type Inner<'a> = dyn FnMut(&mut Kernel, usize, &Value) -> Result<Option<Value>, Refusal> + 'a;

/// The length of the call of `id` with `args`, when `id` is a list function
/// of the prelude whose equation the library states: `Some` of what
/// [`list_length`] gives for it. `None` for any other call, which is read
/// as any list is.
fn call_length(
    kernel: &mut Kernel,
    cx: &Context,
    id: GlobalId,
    args: &[Value],
    inner: &mut Inner<'_>,
) -> Result<Option<Option<Value>>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let Some(content) = builtins.content else {
        return Ok(None);
    };
    let id = Some(id);
    let read = match args {
        [_, count, _] if id == builtins.replicate => {
            if !law_stated(kernel, cx, Law::Replicate)? {
                return Ok(None);
            }
            Some(count.clone())
        }
        [of, _, _] if id == builtins.append => {
            let Some(add) = builtins.add else {
                return Ok(None);
            };
            if !law_stated(kernel, cx, Law::Append)? {
                return Ok(None);
            }
            match (inner(kernel, 1, of)?, inner(kernel, 2, of)?) {
                (Some(left), Some(right)) => Some(call(add, vec![left, right])),
                _ => None,
            }
        }
        [of, count, _] if id == builtins.take => {
            let Some(whole) = inner(kernel, 2, of)? else {
                return Ok(None);
            };
            // The prelude proves that a `take` that fits is as long as its
            // count, so the count has to be decided at most the length
            // taken from.
            if let Some(le) = builtins.le
                && law_stated(kernel, cx, Law::Take)?
            {
                let fits = Value::new(ValueKind::TypeCon(le, vec![count.clone(), whole.clone()]));
                if arith::decides(kernel, cx, &fits)? {
                    return Ok(Some(Some(count.clone())));
                }
            }
            // And of any `take`, that it is as long as its list less what
            // the count leaves of it: the smaller of the two, in the
            // truncated `sub` that 3.1 reads.
            let Some(sub) = builtins.sub else {
                return Ok(None);
            };
            if !law_stated(kernel, cx, Law::TakeAny)? {
                return Ok(None);
            }
            let left = call(sub, vec![whole.clone(), count.clone()]);
            Some(call(sub, vec![whole, left]))
        }
        [of, count, _] if id == builtins.drop => {
            let Some(sub) = builtins.sub else {
                return Ok(None);
            };
            if !law_stated(kernel, cx, Law::Drop)? {
                return Ok(None);
            }
            inner(kernel, 2, of)?.map(|whole| call(sub, vec![whole, count.clone()]))
        }
        [of, _, _, _] if id == builtins.update => {
            if !law_stated(kernel, cx, Law::Update)? {
                return Ok(None);
            }
            let cell = Value::new(ValueKind::TypeCon(content, vec![of.clone()]));
            inner(kernel, 1, &cell)?
        }
        [of, _, _, _] if id == builtins.set_nth => {
            if !law_stated(kernel, cx, Law::SetNth)? {
                return Ok(None);
            }
            inner(kernel, 1, of)?
        }
        [of, _] if id == builtins.contents => {
            if !law_stated(kernel, cx, Law::Contents)? {
                return Ok(None);
            }
            inner(kernel, 1, of)?
        }
        _ => return Ok(None),
    };
    Ok(Some(read))
}

/// A call of the global `id` with those arguments, not unfolded.
fn call(id: GlobalId, args: Vec<Value>) -> Value {
    Value::new(ValueKind::Global(id, vec![Elim::App(args)]))
}

/// An equation of the prelude about the length of a list, which the reading
/// of a length uses (`lang.md` 2.10).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Law {
    /// `length(replicate(count, item))` is `count`.
    Replicate,
    /// `length(append(left, right))` is `add(length(left), length(right))`.
    Append,
    /// `length(take(count, items))` is `count`, given
    /// `Le(count, length(items))`.
    Take,
    /// `length(take(count, items))` is
    /// `sub(length(items), sub(length(items), count))`.
    TakeAny,
    /// `length(drop(count, items))` is `sub(length(items), count)`.
    Drop,
    /// `length(update(c, i, value))` is `length(c)`.
    Update,
    /// `length(set_nth(items, i, value))` is `length(items)`.
    SetNth,
    /// `length(contents(items))` is `length(items)`.
    Contents,
}

/// What the binder of a law is, by its type.
#[derive(Clone, Copy)]
enum Of {
    /// `T: Type`, a type of any class.
    Type,
    /// A `Nat`.
    Nat,
    /// A `T`.
    Item,
    /// A `Content(T)`.
    Cell,
    /// A `List(T)`.
    Items,
    /// A `List(Content(T))`.
    Cells,
    /// The proof `Le(count, length(items))` that `length_take` asks, with
    /// `items` and `count` its second and third binders.
    Fits,
}

/// True when the library states `law`: the declaration it names for that
/// equation has exactly the binders of the equation and gives exactly it.
/// The kernel reads a length by an equation only where a declaration of the
/// library says it: a lemma, which the kernel checks as it checks every
/// definition, or an `extern`, which is the trust boundary of the language.
/// The answer is the same for the whole run.
fn law_stated(kernel: &mut Kernel, cx: &Context, law: Law) -> Result<bool, Refusal> {
    if let Some(&stated) = kernel.laws.get(&law) {
        return Ok(stated);
    }
    let stated = read_law(kernel, cx.depth(), law)?;
    kernel.laws.insert(law, stated);
    Ok(stated)
}

fn read_law(kernel: &mut Kernel, depth: Lvl, law: Law) -> Result<bool, Refusal> {
    let builtins = *kernel.signature.builtins();
    let (Some(length), Some(nat), Some(list), Some(content), Some(eq)) = (
        builtins.length,
        builtins.nat,
        builtins.list,
        builtins.content,
        builtins.eq,
    ) else {
        return Ok(false);
    };
    let (lemma, function, binders_of): (_, _, &[Of]) = match law {
        Law::Replicate => (
            builtins.length_replicate,
            builtins.replicate,
            &[Of::Type, Of::Nat, Of::Item],
        ),
        Law::Append => (
            builtins.length_append,
            builtins.append,
            &[Of::Type, Of::Items, Of::Items],
        ),
        Law::Take => (
            builtins.length_take,
            builtins.take,
            &[Of::Type, Of::Items, Of::Nat, Of::Fits],
        ),
        Law::TakeAny => (
            builtins.length_take_any,
            builtins.take,
            &[Of::Type, Of::Items, Of::Nat],
        ),
        Law::Drop => (
            builtins.length_drop,
            builtins.drop,
            &[Of::Type, Of::Items, Of::Nat],
        ),
        Law::Update => (
            builtins.length_update,
            builtins.update,
            &[Of::Type, Of::Cells, Of::Nat, Of::Cell],
        ),
        Law::SetNth => (
            builtins.length_set_nth,
            builtins.set_nth,
            &[Of::Type, Of::Items, Of::Nat, Of::Item],
        ),
        Law::Contents => (
            builtins.length_contents,
            builtins.contents,
            &[Of::Type, Of::Items],
        ),
    };
    let (Some(lemma), Some(function)) = (lemma, function) else {
        return Ok(false);
    };
    let Some(decl) = kernel.signature.global(lemma) else {
        return Ok(false);
    };
    let at = kernel.store.origin(decl.ty).unwrap_or(Origin::CHECKER);
    let ty = eval(kernel, &Env::new(), decl.ty)?;
    let ty = whnf(kernel, &ty)?;
    let ValueKind::Pi(telescope, closure, _) = ty.kind() else {
        return Ok(false);
    };
    let list_binders = binders(kernel, telescope, at)?;
    if list_binders.len() != binders_of.len() {
        return Ok(false);
    }
    let vars = crate::eval::fresh(depth, list_binders.len());
    let under = Lvl(depth
        .0
        .saturating_add(u32::try_from(vars.len()).unwrap_or(u32::MAX)));
    // Every law has a type and a list or a count after it, and every one
    // but that of `contents` a third binder.
    let [of, first, ..] = vars.as_slice() else {
        return Ok(false);
    };
    let second = vars.get(2).unwrap_or(first);
    let nat_ty = Value::new(ValueKind::TypeCon(nat, Vec::new()));
    let cell_ty = Value::new(ValueKind::TypeCon(content, vec![of.clone()]));
    let items_ty = Value::new(ValueKind::TypeCon(list, vec![of.clone()]));
    let cells_ty = Value::new(ValueKind::TypeCon(list, vec![cell_ty.clone()]));
    let length_of = |elem: &Value, items: &Value| call(length, vec![elem.clone(), items.clone()]);
    // Each binder has the type the equation gives it.
    for (number, (binder, kind)) in list_binders.iter().zip(binders_of).enumerate() {
        let found = binder_type(kernel, telescope, binder, &vars[..number])?;
        let wanted = match kind {
            Of::Type => {
                let found = whnf(kernel, &found)?;
                if !matches!(found.kind(), ValueKind::Sort(_, SortClass::Any)) {
                    return Ok(false);
                }
                continue;
            }
            Of::Nat => nat_ty.clone(),
            Of::Item => of.clone(),
            Of::Cell => cell_ty.clone(),
            Of::Items => items_ty.clone(),
            Of::Cells => cells_ty.clone(),
            Of::Fits => {
                let Some(le) = builtins.le else {
                    return Ok(false);
                };
                Value::new(ValueKind::TypeCon(
                    le,
                    vec![second.clone(), length_of(of, first)],
                ))
            }
        };
        if !conv(kernel, under, &found, &wanted)? {
            return Ok(false);
        }
    }
    let third = vars.get(3);
    // The two sides of the equation, over the binders.
    let (elem, list_value, long) = match law {
        Law::Replicate => (
            of.clone(),
            call(function, vec![of.clone(), first.clone(), second.clone()]),
            first.clone(),
        ),
        Law::Append => {
            let Some(add) = builtins.add else {
                return Ok(false);
            };
            (
                of.clone(),
                call(function, vec![of.clone(), first.clone(), second.clone()]),
                call(add, vec![length_of(of, first), length_of(of, second)]),
            )
        }
        Law::Take => (
            of.clone(),
            call(function, vec![of.clone(), second.clone(), first.clone()]),
            second.clone(),
        ),
        Law::TakeAny => {
            let Some(sub) = builtins.sub else {
                return Ok(false);
            };
            let whole = length_of(of, first);
            let left = call(sub, vec![whole.clone(), second.clone()]);
            (
                of.clone(),
                call(function, vec![of.clone(), second.clone(), first.clone()]),
                call(sub, vec![whole, left]),
            )
        }
        Law::Drop => {
            let Some(sub) = builtins.sub else {
                return Ok(false);
            };
            (
                of.clone(),
                call(function, vec![of.clone(), second.clone(), first.clone()]),
                call(sub, vec![length_of(of, first), second.clone()]),
            )
        }
        Law::Update | Law::SetNth => {
            let Some(third) = third else {
                return Ok(false);
            };
            let elem = if law == Law::Update {
                cell_ty.clone()
            } else {
                of.clone()
            };
            let changed = vec![of.clone(), first.clone(), second.clone(), third.clone()];
            (
                elem.clone(),
                call(function, changed),
                length_of(&elem, first),
            )
        }
        Law::Contents => (
            cell_ty.clone(),
            call(function, vec![of.clone(), first.clone()]),
            length_of(of, first),
        ),
    };
    let result = crate::eval::open(kernel, closure, &vars, at)?;
    let result = whnf(kernel, &result)?;
    let ValueKind::TypeCon(id, args) = result.kind() else {
        return Ok(false);
    };
    let [over, left, right] = args.as_slice() else {
        return Ok(false);
    };
    Ok(*id == eq
        && conv(kernel, under, over, &nat_ty)?
        && conv(kernel, under, left, &length_of(&elem, &list_value))?
        && conv(kernel, under, right, &long)?)
}

/// What a literal of an array is made of: its items, or one item and a count.
enum Shape {
    Items(Vec<TermId>),
    Repeat(TermId, TermId),
}

fn list_of(kernel: &Kernel, elem: Value, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().list {
        Some(list) => Ok(Value::new(ValueKind::TypeCon(list, vec![elem]))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// True when a local in scope has a type convertible with `fact`: a proof of
/// it that is in scope.
fn has_proof(kernel: &mut Kernel, cx: &Context, fact: &Value) -> Result<bool, Refusal> {
    let types: Vec<Value> = cx.locals().map(|local| local.ty.clone()).collect();
    for ty in types {
        if conv(kernel, cx.depth(), &ty, fact)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// True when two array lengths are decided equal: they convert, or a proof of
/// `Eq(Nat, n, m)` is in scope (`lang.md` 3.1).
fn length_decided(
    kernel: &mut Kernel,
    cx: &Context,
    n: &Value,
    m: &Value,
) -> Result<bool, Refusal> {
    let Some(nat) = kernel.signature.builtins().nat else {
        return Ok(false);
    };
    let nat = Value::new(ValueKind::TypeCon(nat, Vec::new()));
    decided_equal(kernel, cx, &nat, n, m)
}

/// True when two values of the type `ty` are decided equal: they convert, or
/// a proof of `Eq(ty, n, m)` either way round is in scope (`lang.md` 3.1).
fn decided_equal(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    n: &Value,
    m: &Value,
) -> Result<bool, Refusal> {
    if conv(kernel, cx.depth(), n, m)? {
        return Ok(true);
    }
    let Some(eq) = kernel.signature.builtins().eq else {
        return Ok(false);
    };
    for (left, right) in [(n, m), (m, n)] {
        let same = Value::new(ValueKind::TypeCon(
            eq,
            vec![ty.clone(), left.clone(), right.clone()],
        ));
        if has_proof(kernel, cx, &same)? {
            return Ok(true);
        }
    }
    Ok(false)
}

// ---- a value in hand -----------------------------------------------------------------

/// True when `value` is one the program has in hand (`lang.md` 2.10): a
/// variable held in the program, the value a call that is no term gave, or
/// a field in the program of one.
pub(crate) fn in_hand(kernel: &mut Kernel, cx: &Context, value: &Value) -> Result<bool, Refusal> {
    let normal = whnf(kernel, value)?;
    let ValueKind::Var(lvl, spine) = normal.kind() else {
        return Ok(false);
    };
    let ty = match cx.at_level(*lvl) {
        Some(local) => {
            let ty = local.ty.clone();
            if !cx.held_in_program(kernel, *lvl)? {
                return Ok(false);
            }
            Some(ty)
        }
        None => match kernel.given.get(lvl) {
            Some(ty) => ty.clone(),
            None => return Ok(false),
        },
    };
    if spine.is_empty() {
        return Ok(true);
    }
    // A field is read through the type of what holds it.
    let Some(mut ty) = ty else {
        return Ok(false);
    };
    let mut base = Value::var(*lvl);
    for elim in spine {
        let Elim::Proj(field) = elim else {
            return Ok(false);
        };
        let normal = whnf(kernel, &ty)?;
        let (list, types) = match normal.kind() {
            ValueKind::TupleTy(telescope, _) => {
                let list = binders(kernel, telescope, Origin::CHECKER)?;
                let mut types = Vec::with_capacity(list.len());
                let mut earlier = Vec::new();
                for (at, binder) in list.iter().enumerate() {
                    types.push(binder_type(kernel, telescope, binder, &earlier)?);
                    let number = u32::try_from(at).unwrap_or(u32::MAX);
                    earlier.push(crate::eval::project(
                        kernel,
                        &base,
                        number,
                        Origin::CHECKER,
                    )?);
                }
                (list, types)
            }
            ValueKind::TypeCon(id, args) => {
                let Some((params, ctors)) = crate::size::constructors(kernel, *id, args)? else {
                    return Ok(false);
                };
                let [ctor] = ctors.as_slice() else {
                    return Ok(false);
                };
                crate::size::ctor_types(kernel, cx, &params, *ctor)?
            }
            _ => return Ok(false),
        };
        let at = *field as usize;
        let (Some(binder), Some(field_ty)) = (list.get(at), types.get(at)) else {
            return Ok(false);
        };
        if crate::size::is_erased(kernel, cx, binder, field_ty)? {
            return Ok(false);
        }
        base = crate::eval::project(kernel, &base, *field, Origin::CHECKER)?;
        ty = field_ty.clone();
    }
    Ok(true)
}
