//! The indices a statement builds, named (`lang.md` 4.2).
//!
//! A statement that gives a token builds the erased index of its type over
//! the one before: the trace of a `Host` is `.Prepend(e, done)`, the items of a
//! `ArrayList` after a push are `with_last(items, item)`. Written out in the type of
//! every statement after it, such an index is as long as the statements
//! before it, and the body as long as their square. So where a statement
//! ends, each such part of the type of a token it made is bound to an erased
//! name, `index = with_last(items, item)`.
//!
//! The name is the identity of the value, which the statements after it
//! share: every value keeps its whole structure, so whatever reads an index
//! reads it as it is, and only a term written after the name writes the
//! name in its place (`Cx::named`). Each statement then adds one step to
//! the name before it.

use lus_core::value::{Elim, Env, Head, UnfoldHead, Value};
use lus_term::ids::{CtorId, GlobalId, Lvl, Origin, TermId};
use lus_term::term::Written;

use crate::ctx::Ctx;
use crate::error::Elab;
use crate::memory::Rest;

/// How deep the walk goes into the type of one token.
const MAX_WALK: u32 = 64;

/// The parts of the types of the tokens made since the last look that are
/// indices built over another, each named, around what `body` makes. `None`
/// where there is no such part.
///
/// # Cost
///
/// One read of each local made since the last look, then a walk of the
/// type of each token found, which stops at a part and at a name: constant
/// per statement in a body whose statements each add one step.
///
/// # Invariants
///
/// Called outside the moves of the statement, so that what a move puts in
/// front of it stands in the scope of the names.
///
/// # Called by
///
/// `crate::block::statements`.
pub(crate) fn name_the_indices<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    body: Rest<'_, 'r>,
) -> Elab<'r, Option<TermId>> {
    // A tracked function and an erased position emit nothing: what is
    // written there is the checker's alone.
    if !ctx.in_running_body() {
        return Ok(None);
    }
    // Only a local made since the last look may hold an index that is no
    // name yet.
    let from = ctx.trace_seen();
    ctx.set_trace_seen(ctx.locals_len());
    let mut parts = Vec::new();
    for token in crate::tokens::unused_from(ctx, from)? {
        collect(ctx, &token.ty, &mut parts, 0)?;
    }
    if parts.is_empty() {
        return Ok(None);
    }
    Ok(Some(name_parts(ctx, &parts, origin, body)?))
}

/// One part of a type that is named: its value and its type.
struct Part<'r> {
    value: Value<'r>,
    ty: Value<'r>,
}

/// The parts of a type that are indices built over another, the outermost
/// first. A part inside a part is not looked at: the name of the outer one
/// covers it, and the step it is from the name before is short.
fn collect<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value: &Value<'r>,
    parts: &mut Vec<Part<'r>>,
    rec: u32,
) -> Elab<'r, ()> {
    if rec >= MAX_WALK {
        return Ok(());
    }
    let value = written(ctx, value)?;
    if ctx.cx().named(&value).is_some() {
        return Ok(());
    }
    if let Some(part) = built(ctx, &value)? {
        parts.push(part);
        return Ok(());
    }
    let args: Vec<Value> = match &value {
        Value::TypeCon(_, args, ..) | Value::Ctor(_, args, ..) => args.to_vec(),
        Value::Tuple(_, fields) => fields.to_vec(),
        Value::Rigid(Head::Global(..), spine) => match spine.as_slice() {
            [Elim::App(args)] => args.to_vec(),
            _ => return Ok(()),
        },
        _ => return Ok(()),
    };
    for arg in &args {
        collect(ctx, arg, parts, rec + 1)?;
    }
    Ok(())
}

/// The part a value is, where it is an index built over another: a call of
/// a global with a body, or a constructor with a field of its own type. A
/// variable, an unknown and a constructor of no such field are none.
fn built<'r>(ctx: &mut Ctx<'_, 'r>, value: &Value<'r>) -> Elab<'r, Option<Part<'r>>> {
    let ty = match value {
        Value::Unfold(UnfoldHead::Global(id, levels), spine, _) => match spine.as_slice() {
            [Elim::App(args)] => call_type(ctx, (*id, *levels), args)?,
            _ => None,
        },
        Value::Ctor(id, args, levels) if recursive_ctor(ctx, *id)? => {
            ctor_type(ctx, (*id, *levels), args)
        }
        _ => None,
    };
    let Some(ty) = ty else {
        return Ok(None);
    };
    if !crate::equal_types::is_known(ctx, value)? {
        return Ok(None);
    }
    Ok(Some(Part { value: *value, ty }))
}

/// The type of a call of a global with a body: its declared result at
/// those arguments, read at the levels the call stands at (`lang.md` 1.4).
/// `None` for a global with no body, whose call is no index built here.
fn call_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (id, levels): (GlobalId, lus_core::value::Levels<'r>),
    args: &[Value<'r>],
) -> Elab<'r, Option<Value<'r>>> {
    let Some(decl) = ctx.cx().signature().global(id).copied() else {
        return Ok(None);
    };
    if decl.lacks_body() {
        return Ok(None);
    }
    let env = lus_core::eval::levels_env(ctx.cx(), id, levels);
    let declared = ctx.eval_in(&env, decl.ty)?;
    let Value::Pi(closure, _) = ctx.force(&declared)? else {
        return Ok(None);
    };
    if ctx.cx().store().telescope_len(closure.telescope) as usize != args.len() {
        return Ok(None);
    }
    // An index grows: the call gives a value of a type with a constructor
    // built over a smaller one, a `List` or a `Natural`. A call that gives a
    // type, or a value of any other type, is no index.
    let result = ctx.close(&closure, args)?;
    let Value::TypeCon(own, ..) = ctx.force(&result)? else {
        return Ok(None);
    };
    let ctors = ctx
        .cx()
        .signature()
        .type_con(own)
        .map(|ty| ty.ctors.clone())
        .unwrap_or_default();
    for ctor in ctors {
        if recursive_ctor(ctx, ctor)? {
            return Ok(Some(result));
        }
    }
    Ok(None)
}

/// The type of a constructor applied to the parameters of its type and its
/// fields: that type at those parameters, at the levels the constructor
/// stands at (`lang.md` 1.4).
fn ctor_type<'r>(
    ctx: &Ctx<'_, 'r>,
    (id, levels): (CtorId, lus_core::value::Levels<'r>),
    args: &[Value<'r>],
) -> Option<Value<'r>> {
    let cx = ctx.cx();
    let own = cx.signature().ctor(id)?.type_con;
    let params = cx.signature().type_con(own)?.own_params;
    let count = cx.store().telescope_len(params) as usize;
    Some(Value::TypeCon(
        own,
        ctx.cx().region().run_of(args.get(..count)?),
        levels,
    ))
}

/// A value as it is written: a solved unknown is seen through, and
/// nothing else is unfolded.
fn written<'r>(ctx: &Ctx<'_, 'r>, value: &Value<'r>) -> Elab<'r, Value<'r>> {
    let mut now = *value;
    for _ in 0..MAX_WALK {
        let Value::Flex(meta, spine) = &now else {
            return Ok(now);
        };
        let Some(solved) = lus_core::eval::solved(ctx.cx(), *meta, spine, 0)? else {
            return Ok(now);
        };
        now = solved;
    }
    Ok(now)
}

/// Whether a constructor has a field of the type it belongs to: `.Prepend` of
/// a `List`, `.Successor` of a `Natural`. A value of it is built over a smaller one.
fn recursive_ctor<'r>(ctx: &Ctx<'_, 'r>, id: CtorId) -> Elab<'r, bool> {
    let cx = ctx.cx();
    let Some(decl) = cx.signature().ctor(id) else {
        return Ok(false);
    };
    let own = decl.type_con;
    let Some(params) = cx.signature().type_con(own).map(|ty| ty.own_params) else {
        return Ok(false);
    };
    let Some(fields) = cx.store().telescope(decl.own_fields) else {
        return Ok(false);
    };
    let fields = fields.to_vec();
    // The fields stand under the parameters of the type, each a new variable.
    let mut env = Env::empty();
    for at in 0..cx.store().telescope_len(params) {
        env = env.push(ctx.cx().region(), Value::var(Lvl(at)));
    }
    for field in &fields {
        // A field typed by what the parameters alone do not fix, an index
        // the constructor's type names, is no field of the type itself.
        let Ok(ty) = ctx.eval_in(&env, field.ty) else {
            continue;
        };
        if matches!(ctx.force(&ty), Ok(Value::TypeCon(found, ..)) if found == own) {
            return Ok(true);
        }
        env = env.push(ctx.cx().region(), Value::var(Lvl(env.len())));
    }
    Ok(false)
}

/// Binds each part to its name in turn, then makes the body. A part's term
/// is written before its own name is in force, so it names the parts
/// before it and never itself.
fn name_parts<'r>(
    ctx: &mut Ctx<'_, 'r>,
    parts: &[Part<'r>],
    origin: Origin,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let here = ctx.locals_len();
    let mut bound = Vec::with_capacity(parts.len());
    for part in parts {
        // A part that an earlier one of this statement is already names it.
        if ctx.cx().named(&part.value).is_some() {
            continue;
        }
        let value = ctx.quote(&part.value)?;
        let ty = ctx.quote(&part.ty)?;
        let name = ctx.made_name("index");
        ctx.push_named(name, part.ty, part.value);
        bound.push((name, ty, value));
    }
    let made = body(ctx);
    ctx.truncate_locals(here);
    let mut term = made?;
    for (name, ty, value) in bound.into_iter().rev() {
        term = crate::memory::binding(ctx, name, ty, Written::Ghost, value, term, origin);
    }
    Ok(term)
}
