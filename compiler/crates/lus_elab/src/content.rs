//! The names of the prelude that the checker builds terms with: the
//! content of a cell and the list of the contents of an array (`lang.md`
//! 2.10).
//!
//! A `T` where a `Content(T)` is asked is its `.Init`, and a `List(T)` where
//! a `List(Content(T))` is asked is `contents` of it: [`coercion`] says
//! which, and the two terms are built here.

use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, Name, Origin, TermId};
use lus_core::term::Term;
use lus_core::value::{Args, Head, UnfoldHead, Value};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// The name of a binder the checker made, which the printer writes `_`.
pub const HIDDEN: Name = Name(0);

/// A builtin the checker needs, or LUS9003 when the prelude sets none.
fn builtin<X>(found: Option<X>) -> Elab<X> {
    found.ok_or(ElabError::Core(CoreError::BadId))
}

/// A global applied to values, evaluated.
fn apply(ctx: &mut Ctx, global: GlobalId, args: &[Value]) -> Elab<Value> {
    let head = ctx.add(Term::Global(global), Origin::CHECKER);
    let mut terms = Vec::with_capacity(args.len());
    for arg in args {
        terms.push(ctx.quote(arg)?);
    }
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    let app = ctx.add(Term::App(head, range), Origin::CHECKER);
    ctx.eval(app)
}

/// `Nat` of the prelude.
pub fn nat_type(ctx: &Ctx) -> Elab<Value> {
    let nat = builtin(ctx.cx().signature().builtins().nat)?;
    Ok(Value::TypeCon(nat, Args::from(Vec::new())))
}

/// `List(T)`.
pub fn list_type(ctx: &Ctx, elem: Value) -> Elab<Value> {
    let list = builtin(ctx.cx().signature().builtins().list)?;
    Ok(Value::TypeCon(list, Args::from(vec![elem])))
}

/// `contents(T, items)`: a list of values as a list of full contents.
pub fn contents(ctx: &mut Ctx, elem: Value, items: Value) -> Elab<Value> {
    let id = builtin(ctx.cx().signature().builtins().contents)?;
    apply(ctx, id, &[elem, items])
}

/// The value given to a binder as the types after it name it (`lang.md`
/// 2.10). An `Array(T, n)` in a type is the list of the contents of its
/// cells. An array written out where the program runs, `[a, b]` or `[e;
/// n]`, is a list of values: in a type it is `contents` of it, every cell
/// full. Any other value is that list already, and stands as it is: a name
/// of an array the program has in hand is the list of the contents of its
/// cells, every one full. `running` says that the argument stands in a
/// position that runs.
pub fn as_named(ctx: &mut Ctx, ty: &Value, value: Value, running: bool) -> Elab<Value> {
    if !running {
        return Ok(value);
    }
    let Value::Array(parts) = ctx.force(ty)? else {
        return Ok(value);
    };
    let builtins = *ctx.cx().signature().builtins();
    let written = match ctx.force(&value)? {
        Value::Ctor(id, _) => builtins.cons == Some(id) || builtins.nil == Some(id),
        Value::Rigid(Head::Global(id), _) | Value::Unfold(UnfoldHead::Global(id), _, _) => {
            builtins.replicate == Some(id)
        }
        _ => false,
    };
    if !written {
        return Ok(value);
    }
    contents(ctx, parts.0.clone(), value)
}

/// `T` when a type is `Content(T)`.
pub fn content_elem(ctx: &mut Ctx, ty: &Value) -> Elab<Option<Value>> {
    let content = ctx.cx().signature().builtins().content;
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, args) if Some(id) == content => args.first().cloned(),
        _ => None,
    })
}

/// `T` when a type is `List(T)`.
pub fn list_elem(ctx: &mut Ctx, ty: &Value) -> Elab<Option<Value>> {
    let list = ctx.cx().signature().builtins().list;
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, args) if Some(id) == list => args.first().cloned(),
        _ => None,
    })
}

/// How a value stands where another type is asked (`lang.md` 2.10): as
/// itself, as `.Init(v)` where a `Content(T)` is asked, or as
/// `contents(items)` where a `List(Content(T))` is asked.
#[derive(Clone, Debug)]
pub enum Coercion {
    /// The value as it is.
    Itself,
    /// A `T` where a `Content(T)` is asked: its `.Init`, with `T`.
    Init(Value),
    /// A `List(T)` where a `List(Content(T))` is asked: `contents` of it,
    /// with `T`.
    Contents(Value),
}

/// True when a type is still an unknown, or is a `Content` already: no
/// coercion is made from it.
fn content_or_unknown(ctx: &mut Ctx, ty: &Value) -> Elab<bool> {
    let forced = ctx.force(ty)?;
    Ok(matches!(forced, Value::Flex(..)) || content_elem(ctx, &forced)?.is_some())
}

/// The coercion from a value of type `found` to the type `expected`. An
/// unknown on the side of the value is left to unification, so that a
/// `Content` value is never wrapped twice.
pub fn coercion(ctx: &mut Ctx, found: &Value, expected: &Value) -> Elab<Coercion> {
    if let Some(elem) = content_elem(ctx, expected)? {
        if content_or_unknown(ctx, found)? {
            return Ok(Coercion::Itself);
        }
        return Ok(Coercion::Init(elem));
    }
    if let Some(item) = list_elem(ctx, expected)?
        && let Some(elem) = content_elem(ctx, &item)?
        && let Some(found_item) = list_elem(ctx, found)?
        && !content_or_unknown(ctx, &found_item)?
    {
        return Ok(Coercion::Contents(elem));
    }
    Ok(Coercion::Itself)
}

/// The term `.Init(value)` of `Content(elem)`.
pub fn init_term(ctx: &mut Ctx, elem: &Value, value: TermId, origin: Origin) -> Elab<TermId> {
    let id = builtin(ctx.cx().signature().builtins().init)?;
    let head = ctx.add(Term::Ctor(id), origin);
    let elem = ctx.quote(elem)?;
    let range = ctx.cx_mut().store_mut().add_terms(&[elem, value]);
    Ok(ctx.add(Term::App(head, range), origin))
}

/// The term `contents(elem, items)` of `List(Content(elem))`.
pub fn contents_term(ctx: &mut Ctx, elem: &Value, items: TermId, origin: Origin) -> Elab<TermId> {
    let id = builtin(ctx.cx().signature().builtins().contents)?;
    let head = ctx.add(Term::Global(id), origin);
    let elem = ctx.quote(elem)?;
    let range = ctx.cx_mut().store_mut().add_terms(&[elem, items]);
    Ok(ctx.add(Term::App(head, range), origin))
}
