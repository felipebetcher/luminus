//! The type of some value of a type former (`lang.md` 2.3 and 2.13).
//!
//! A `type` written with fewer positional entries than it has positional
//! binders leaves the ones after them out: `ArrayList(u64)` is a `ArrayList`
//! of `u64`, whatever its `items`. A bare former where a type is expected is
//! the same. Only an erased value parameter is left out: a parameter that is
//! a type is written, one with a default takes it, and an implicit one is
//! found as in any call.
//!
//! It is a tuple type: the parameters left out, each written `ghost`, in the
//! order of the declaration, and then the value, in a field named by a word
//! of the language, which no field of the source has.
//! The core has no other form for it, and knows it by that name: the last
//! field is `self`, and every other field is written `ghost`. So does this
//! module, and the type of the cell of a field whose type names other
//! fields is one too (`lang.md` 2.10): `(capacity: ghost u64, self:
//! Pointer(Array(T, natural(cap))))`.
//!
//! A value of the full type where it is expected is packed: the parameters
//! left out are read off its type. A constructor, a path and a pattern go
//! through to the value, and a parameter left out is reached by its name.

use lus_core::class::Class4;
use lus_core::eval::{Unfolding, force_at_with};
use lus_core::value::{Closure, Elim, Env, Head, Value};
use lus_syntax::ast::{Arg, ExprId, Ident, Range};
use lus_term::error::CoreError;
use lus_term::ids::{Mark, Name, Origin, TelescopeId, TermId, TypeConId};
use lus_term::term::{Binder, Role, SOME_VALUE, SortClass, Term, Written};

use crate::call::{Binders, Call, match_leaving_out};
use crate::ctx::{Ctx, ErasedAs};
use crate::error::{Elab, ElabError};
use crate::roles::{self, Callee, Entry};

/// The value of a some-type: the field that ends it.
#[derive(Clone)]
pub struct Inner<'r> {
    /// Its number in the tuple, which is how many parameters are left out.
    pub number: u32,
    /// Its name.
    pub name: Name,
    /// Its type, under the parameters left out as the base has them.
    pub ty: Value<'r>,
}

/// The fields of a tuple type that is a some-type: its last field is the
/// value, named by the word of the language, and every other field is
/// written `ghost`. A tuple type written by hand has no field of that name, so
/// it is a record whatever its marks (`lang.md` 2.13).
fn shape<'r>(ctx: &Ctx<'_, 'r>, forced: &Value<'r>) -> Option<(Closure<'r>, Vec<Binder>)> {
    let Value::TupleTy(closure, None) = forced else {
        return None;
    };
    let binders = ctx.cx().store().telescope(closure.telescope)?.to_vec();
    let (last, left) = binders.split_last()?;
    let fits = ctx.text_of(last.name) == SOME_VALUE
        && last.written != Written::Ghost
        && left.iter().all(|binder| binder.written == Written::Ghost);
    fits.then_some((*closure, binders))
}

/// Whether a type is a some-type: the one a former written with parameters
/// left out makes, or the type of the cell of a field that names others.
pub fn is_of_a_former<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let forced = ctx.force(ty)?;
    Ok(shape(ctx, &forced).is_some())
}

/// The value of a some-type, with its type as `base`, a value of the
/// some-type, has it: each parameter left out is its projection of `base`.
/// `None` for any other type.
pub fn inner<'r>(
    ctx: &Ctx<'_, 'r>,
    ty: &Value<'r>,
    base: &Value<'r>,
) -> Elab<'r, Option<Inner<'r>>> {
    let forced = ctx.force(ty)?;
    let Some((closure, binders)) = shape(ctx, &forced) else {
        return Ok(None);
    };
    let Some((last, left)) = binders.split_last() else {
        return Ok(None);
    };
    let mut env = closure.env;
    for (at, binder) in left.iter().enumerate() {
        let value = lus_core::eval::project(ctx.cx(), *base, count(at), binder.name)?;
        env = env.push(ctx.cx().region(), value);
    }
    Ok(Some(Inner {
        number: count(left.len()),
        name: last.name,
        ty: ctx.eval_in(&env, last.ty)?,
    }))
}

/// The names of the parameters a some-type leaves out, in order. Nothing
/// for any other type.
pub fn left_out<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Vec<Name>> {
    let forced = ctx.force(ty)?;
    Ok(match shape(ctx, &forced) {
        Some((_, binders)) => binders
            .iter()
            .take(binders.len().saturating_sub(1))
            .map(|binder| binder.name)
            .collect(),
        None => Vec::new(),
    })
}

/// The type of the value of a some-type, with a stand-in for each
/// parameter left out: what its former is read off.
fn value_type<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Value<'r>>> {
    let stand_in = Value::var(lus_term::ids::Lvl(u32::MAX));
    match inner(ctx, ty, &stand_in)? {
        Some(found) => Ok(Some(ctx.force(&found.ty)?)),
        None => Ok(None),
    }
}

/// The `type` a some-type is some value of.
fn former_of<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<TypeConId>> {
    Ok(match value_type(ctx, ty)? {
        Some(Value::TypeCon(id, _, ..)) => Some(id),
        _ => None,
    })
}

// ---- writing one -------------------------------------------------------------------

/// Whether a binder is one a former leaves out: it is positional, and it is
/// no type and no family of types, which are always written.
fn is_left_out<'r>(ctx: &Ctx<'_, 'r>, binder: &Binder) -> bool {
    binder.role == Role::Positional && !roles::ends_in_sort(ctx, binder.ty)
}

/// Whether a term stands for a `type` with nothing applied: the former
/// itself, or the function over its parameters that a `type` with
/// parameters is the value of.
fn is_a_type<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId) -> Elab<'r, bool> {
    let head = ctx.eval(term)?;
    Ok(match ctx.force(&head)? {
        Value::TypeCon(_, args, ..) => args.is_empty(),
        Value::Lam(closure) => {
            let store = ctx.cx().store();
            match store.term(closure.body) {
                Some(Term::App(head, _)) => matches!(store.term(head), Some(Term::TypeCon(_, ..))),
                _ => false,
            }
        }
        _ => false,
    })
}

/// Whether a call of a former leaves parameters out: it is a `type`, the
/// positional entries fill its first positional binders in order, and of
/// the positional binders after them that `written` does not give by name
/// there is one at least, and each is an erased value parameter. A
/// parameter that is a type is written, in its place or by name:
/// `ArrayList(u64)` and `Guarded(P = Q)` leave the rest out (`lang.md` 2.3).
pub fn leaves_out<'r>(
    ctx: &mut Ctx<'_, 'r>,
    fun: TermId,
    telescope: TelescopeId,
    written: &[Arg],
) -> Elab<'r, bool> {
    if !is_a_type(ctx, fun)? {
        return Ok(false);
    }
    let binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let named: Vec<Name> = written
        .iter()
        .filter_map(|arg| arg.name.map(|name| ctx.name(name.sym)))
        .collect();
    let by_position = written.iter().filter(|arg| arg.name.is_none()).count();
    let mut left = binders
        .iter()
        .filter(|binder| binder.role == Role::Positional)
        .skip(by_position)
        .filter(|binder| !named.contains(&binder.name))
        .peekable();
    Ok(left.peek().is_some() && left.all(|binder| is_left_out(ctx, binder)))
}

/// A former that leaves parameters out: the entries are matched as those of
/// any call are, the positional ones in the first positional places, with
/// each positional binder no entry gives a variable in scope from its place
/// on, and the variables are closed into the tuple type of some value of the
/// former. `closure` is the function type of `fun`.
pub fn former<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    (fun, closure): (TermId, &Closure<'r>),
    written: &[Arg],
    name: Option<String>,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let binders = Binders::of(closure);
    let call = Call {
        callee: Some(Callee::Erased),
        name,
        ..Call::default()
    };
    let here = ctx.locals_len();
    // Everything inside a type is erased.
    let was = ctx.set_erased(ErasedAs::Type);
    let made: Elab<TermId> = (|ctx: &mut Ctx<'_, 'r>| {
        let matched = match_leaving_out(ctx, &binders, written, origin, &call)?;
        let range = ctx.cx_mut().store_mut().add_terms(&matched.terms);
        let applied = ctx.add(Term::App(fun, range), origin);
        close(ctx, origin, applied, here)
    })(ctx);
    ctx.set_position(was);
    ctx.truncate_locals(here);
    let term = made?;
    // Some value of a former is a tuple type: at the greatest of the levels
    // of the parameters it leaves out and of the value (`lang.md` 1.4, 2.3).
    let types = ctx.types_in_scope();
    let outer = |ix: u32| {
        let at = types.len().checked_sub((ix as usize).checked_add(1)?)?;
        types.get(at).copied()
    };
    let read = {
        let (cx, levels) = ctx.core_mut();
        lus_core::check::written::level_of_type(cx, levels, term, origin, &outer)?
    };
    let level = match read {
        Some(level) => level,
        None => ctx.fresh_level(),
    };
    let sort = Value::Sort(level, SortClass::Any);
    match expected {
        Some(expected) => {
            let term = crate::expr::check_against(ctx, term, &sort, expected, origin)?;
            Ok((term, *expected))
        }
        None => Ok((term, sort)),
    }
}

/// The tuple type of the variables that came into scope since `here`, each
/// written `ghost`, and of a value of the type `applied`, which stands under
/// all of them. With no variable it is `applied` itself. The variables are
/// taken out of scope on the way.
fn close<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    applied: TermId,
    here: usize,
) -> Elab<'r, TermId> {
    let left: Vec<(Name, Value)> = (here..ctx.locals_len())
        .filter_map(|at| ctx.local(at))
        .map(|local| (local.name, local.ty))
        .collect();
    if left.is_empty() {
        return Ok(applied);
    }
    let value = ctx.eval(applied)?;
    let class = roles::class_here(ctx, &value)?;
    // The type of each variable stands under the ones before it only.
    let mut binders = Vec::with_capacity(left.len().saturating_add(1));
    for (at, (name, ty)) in left.iter().enumerate().rev() {
        ctx.truncate_locals(here.saturating_add(at));
        let Ok(ty) = ctx.quote(ty) else {
            let text = ctx.text_of(*name);
            return Err(ElabError::cannot_infer(
                ctx.loc(origin),
                &format!(
                    "the type of `{text}`, which is left out, is not known without what comes after it"
                ),
            ));
        };
        binders.push(Binder::new(*name, ty, Written::Ghost, false));
    }
    binders.reverse();
    let value_name = ctx.made_name(SOME_VALUE);
    binders.push(Binder::new(value_name, applied, Written::None, false));
    // A variable left out is a binder `= _`: the value finds it, and the
    // pattern binds it by name (`lang.md` 2.3).
    let loc = ctx.loc(origin);
    let mut entries: Vec<Entry> = left
        .into_iter()
        .map(|(_, ty)| Entry {
            class: Class4::Zero,
            default_at: Some(loc),
            ty,
        })
        .collect();
    entries.push(Entry {
        class,
        default_at: None,
        ty: value,
    });
    // A tuple type is a callee, of the class its fields give
    // (`lang.md` 2.13).
    roles::assign(ctx, Callee::of_class(class), &mut binders, &entries)?;
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    Ok(ctx.add(Term::TupleTy(telescope, None), origin))
}

/// A bare former where a type is expected (`lang.md` 2.3): `Stack` is a
/// `Stack` of any `items`, and a former whose parameters all have a default
/// is the type itself. `None` when `term` is no `type` with parameters, or
/// when a type is not what its place asks for, or when a parameter that a
/// call has to write is no erased value parameter.
pub fn bare_former<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    term: TermId,
    ty: &Value<'r>,
    expected: &Value<'r>,
    name: Option<String>,
) -> Elab<'r, Option<TermId>> {
    if !matches!(ctx.force(expected)?, Value::Sort(..)) {
        return Ok(None);
    }
    let Value::Pi(closure, _) = ctx.force(ty)? else {
        return Ok(None);
    };
    if !is_a_type(ctx, term)? {
        return Ok(None);
    }
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let writable = binders
        .iter()
        .all(|binder| binder.role != Role::Positional || is_left_out(ctx, binder));
    if !writable {
        return Ok(None);
    }
    let (term, _) = former(ctx, origin, (term, &closure), &[], name, Some(expected))?;
    Ok(Some(term))
}

/// The some-type of a type: the `type` it is, with its erased value
/// parameters left out and every other one as the type has it. It is the
/// type of the cell of a local of that type (`lang.md` 2.10). A parameter
/// the layout of the type reads is written, so the cell has a size where it
/// is made. `None` when the type is no `type`, or leaves nothing out.
///
/// # Cost
///
/// One [`lus_core::layout::laid`] of the type, and one more for each
/// parameter it could leave out, each with a local pushed and taken off.
/// Then one evaluation and one quotation of the type with its parameters
/// left out, and [`close`].
///
/// # Invariants
///
/// The locals are as they were on return, an error included.
///
/// # Mirrors
///
/// None: the kernel checks the cell's type as the term written here.
///
/// # Called by
///
/// `crate::memory::cells`.
pub fn of_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Value<'r>>> {
    let Value::TypeCon(id, args, at) = ctx.force(ty)? else {
        return Ok(None);
    };
    let Some(decl) = ctx.cx().signature().type_con(id).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let mut binders: Vec<Binder> = Vec::new();
    for telescope in [decl.own_params, decl.own_indices] {
        let found = ctx
            .cx()
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?;
        binders.extend_from_slice(found);
    }
    if binders.len() != args.len() || !binders.iter().any(|binder| is_left_out(ctx, binder)) {
        return Ok(None);
    }
    let left_out = left_out_of_cell(ctx, (id, at), &binders, &args)?;
    if !left_out.iter().any(|left| *left) {
        return Ok(None);
    }
    let here = ctx.locals_len();
    let made: Elab<TermId> = (|ctx: &mut Ctx<'_, 'r>| {
        let mut env = lus_core::eval::former_env(ctx.cx(), id, at);
        let mut given = Vec::with_capacity(binders.len());
        for ((binder, arg), left) in binders.iter().zip(args.iter()).zip(&left_out) {
            let value = match *left {
                true => {
                    let ty = ctx.eval_in(&env, binder.ty)?;
                    Value::var(ctx.push_bound(None, binder.name, ty, Some(Mark::Erased)))
                }
                false => *arg,
            };
            env = env.push(ctx.cx().region(), value);
            given.push(value);
        }
        let applied = ctx.quote(&lus_core::make::type_con_value(
            ctx.cx(),
            id,
            ctx.cx().region().run(given),
        ))?;
        close(ctx, origin, applied, here)
    })(ctx);
    ctx.truncate_locals(here);
    let term = made?;
    Ok(Some(ctx.eval(term)?))
}

/// Which parameters of a `type` the cell of a value of it leaves out: each
/// erased value parameter but one its layout reads (`lang.md` 2.10). Such a
/// parameter stands as a variable here, and the layout does not compute:
/// the cell would have no size where it is made. A type whose layout does
/// not compute at its own arguments leaves out every one it may.
///
/// # Cost
///
/// One [`lus_core::layout::laid`] of the type at its arguments, and one more
/// for each parameter it may leave out, with that one a local.
///
/// # Invariants
///
/// The locals are as they were on return, an error included.
///
/// # Mirrors
///
/// None: the kernel checks the cell's type as the term written here.
///
/// # Called by
///
/// [`of_type`].
fn left_out_of_cell<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (id, levels): (TypeConId, lus_core::value::Levels<'r>),
    binders: &[Binder],
    args: &[Value<'r>],
) -> Elab<'r, Vec<bool>> {
    let may: Vec<bool> = binders
        .iter()
        .map(|binder| is_left_out(ctx, binder))
        .collect();
    let laid = |ctx: &Ctx<'_, 'r>, given: Vec<Value<'r>>| -> Elab<'r, bool> {
        let types = ctx.types_in_scope();
        let ty = Value::TypeCon(id, ctx.cx().region().run(given), levels);
        let locals = lus_core::class::Locals::Types(&types);
        Ok(lus_core::layout::laid(ctx.cx(), locals, &ty)?.is_some())
    };
    if !laid(ctx, args.to_vec())? {
        return Ok(may);
    }
    let mut left_out = may.clone();
    for (at, binder) in binders.iter().enumerate() {
        if !may[at] {
            continue;
        }
        let here = ctx.locals_len();
        let read: Elab<bool> = (|ctx: &mut Ctx<'_, 'r>| {
            let env = lus_core::eval::former_env(ctx.cx(), id, levels)
                .extend(ctx.cx().region(), args[..at].iter().cloned());
            let ty = ctx.eval_in(&env, binder.ty)?;
            let var = Value::var(ctx.push_bound(None, binder.name, ty, Some(Mark::Erased)));
            let mut given = args.to_vec();
            given[at] = var;
            Ok(!laid(ctx, given)?)
        })(ctx);
        ctx.truncate_locals(here);
        if read? {
            left_out[at] = false;
        }
    }
    Ok(left_out)
}

// ---- in ------------------------------------------------------------------------------

/// Packs a value where a some-type is expected (`lang.md` 2.3): each
/// parameter left out is an unknown, `body` makes the value against its
/// type under them, which is what finds them, and the tuple of both is the
/// value of the some-type. `None` when `expected` is no some-type.
pub fn pack<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expected: &Value<'r>,
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>, &Value<'r>) -> Elab<'r, TermId>,
) -> Elab<'r, Option<TermId>> {
    let forced = ctx.force(expected)?;
    let Some((closure, binders)) = shape(ctx, &forced) else {
        return Ok(None);
    };
    let Some((last, left)) = binders.split_last() else {
        return Ok(None);
    };
    // A parameter left out is erased. One that nothing fixes is "cannot
    // infer" by its name, and the repair is to write the full type
    // (`lang.md` 2.3 and section 8).
    let former = former_text(ctx, &closure, left.len(), last)?;
    let was = ctx.set_erased(ErasedAs::Argument);
    let made: Elab<(Vec<TermId>, Env)> = (|ctx: &mut Ctx<'_, 'r>| {
        let mut env = closure.env;
        let mut terms = Vec::with_capacity(binders.len());
        for binder in left {
            let ty = ctx.eval_in(&env, binder.ty)?;
            let (term, value) = ctx.fresh_meta(&ty, origin)?;
            if let Value::Flex(meta, _) = ctx.force(&value)? {
                let name = ctx.text_of(binder.name);
                let write = format!("{former}(...)");
                ctx.note_left_out(meta, crate::ctx::LeftOut { name, write });
            }
            env = env.push(ctx.cx().region(), value);
            terms.push(term);
        }
        Ok((terms, env))
    })(ctx);
    ctx.set_position(was);
    let (mut terms, env) = made?;
    let ty = ctx.eval_in(&env, last.ty)?;
    terms.push(body(ctx, &ty)?);
    let ty = ctx.quote(expected)?;
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    Ok(Some(ctx.add(Term::Tuple(ty, range), origin)))
}

/// The name of the former whose value a some-type holds, as a message
/// writes it.
fn former_text<'r>(
    ctx: &mut Ctx<'_, 'r>,
    closure: &Closure<'r>,
    left: usize,
    last: &Binder,
) -> Elab<'r, String> {
    let depth = ctx.depth().0;
    let mut env = closure.env;
    for at in 0..left {
        let at = u32::try_from(at).unwrap_or(u32::MAX);
        env = env.push(
            ctx.cx().region(),
            Value::var(lus_term::ids::Lvl(depth.saturating_add(at))),
        );
    }
    let value = ctx.eval_in(&env, last.ty)?;
    Ok(match ctx.force(&value)? {
        Value::TypeCon(id, _, ..) => ctx
            .cx()
            .signature()
            .type_con(id)
            .map(|decl| ctx.text_of(decl.name))
            .unwrap_or_default(),
        Value::Rigid(Head::Global(id, ..), _) => ctx
            .cx()
            .signature()
            .global(id)
            .map(|decl| ctx.text_of(decl.name))
            .unwrap_or_default(),
        _ => String::new(),
    })
}

/// A value of the full type where the some-type of its former is expected,
/// packed (`lang.md` 2.3). `None` when `expected` is no some-type, or
/// `found` no type of the former of its value.
pub fn pack_found<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    found: &Value<'r>,
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let Some(value) = value_type(ctx, expected)? else {
        return Ok(None);
    };
    let same = match (ctx.force(found)?, value) {
        (Value::TypeCon(one, _, ..), Value::TypeCon(other, _, ..)) => one == other,
        (Value::Rigid(Head::Global(one, ..), _), Value::Rigid(Head::Global(other, ..), _)) => {
            one == other
        }
        _ => false,
    };
    if !same {
        return Ok(None);
    }
    pack(ctx, expected, origin, &mut |ctx, ty| {
        read_off(ctx, found, ty, origin)?;
        crate::expr::check_against(ctx, term, found, ty, origin)
    })
}

/// Reads the parameters left out off the type of the value as written
/// (`lang.md` 2.3): where that type and the one the some-type asks are calls
/// of one global, or of one field of it, each argument of the first is made equal to the one in
/// its place, before either call computes. `F.Output(args)` computes to a
/// type that names no argument, and is still read so: the value of a field
/// of type `one.Output((x = f#0))` packs at the `f#0` it is written at.
/// Arguments that are not equal leave the unknowns as they were, for the
/// check of the value to decide.
fn read_off<'r>(
    ctx: &mut Ctx<'_, 'r>,
    found: &Value<'r>,
    asked: &Value<'r>,
    origin: Origin,
) -> Elab<'r, ()> {
    let left = force_at_with(ctx.cx(), *found, 0, Unfolding::No)?;
    let right = force_at_with(ctx.cx(), *asked, 0, Unfolding::No)?;
    let (Some((left_head, left_spine)), Some((right_head, right_spine))) =
        (left.global_spine(), right.global_spine())
    else {
        return Ok(());
    };
    if left_head != right_head || left_spine.len() != right_spine.len() {
        return Ok(());
    }
    let mut pairs = Vec::new();
    for (left, right) in left_spine.iter().zip(right_spine.iter()) {
        match (left, right) {
            (Elim::App(left), Elim::App(right)) if left.len() == right.len() => {
                pairs.extend(left.iter().copied().zip(right.iter().copied()));
            }
            (Elim::Proj(left, _), Elim::Proj(right, _)) if left == right => {}
            _ => return Ok(()),
        }
    }
    let _ = ctx.attempt(|ctx| {
        for (left, right) in &pairs {
            ctx.unify(origin, left, right)?;
        }
        Ok(())
    });
    Ok(())
}

/// `.name` or `.name(arguments)` where a some-type is expected (`lang.md` 2.3):
/// the constructor builds the value, which is packed. `called` says that
/// parentheses were written. `None` when `expected` is no some-type, or its
/// former has no constructor of that name that is visible here.
pub fn constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    name: Ident,
    args: Range<Arg>,
    expected: &Value<'r>,
    called: bool,
) -> Elab<'r, Option<TermId>> {
    let Some(former) = former_of(ctx, expected)? else {
        return Ok(None);
    };
    let Some(ctor) = ctx
        .ctor_of(former, name.sym)
        .filter(|ctor| ctx.ctor_is_visible(former, *ctor))
    else {
        return Ok(None);
    };
    if called {
        crate::call::bare_constructor(ctx, ctor, name, args)?;
    }
    let origin = ctx.origin_of_expr(expr);
    pack(ctx, expected, origin, &mut |ctx, ty| {
        crate::inductive::check_constructor(ctx, expr, ctor, args, ty)
    })
}

/// A place in a list as the core counts it.
fn count(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}
