//! Rebinding by path and the opened record (`lang.md` 2.10).
//!
//! `v.field = e;` rebinds that one path. The value goes into a local with no
//! surface name and the context remembers, for the local at the head of the
//! path, where each of its fields stands now: still in the record it was
//! declared in, in a local a rebind put it in, or, for a deeper path, in a
//! record of its own that a rebind opened.
//!
//! **A rebind never writes over what an outer scope opened.** It pushes a new
//! record that copies the innermost one and changes one field, so leaving a
//! branch or a body puts the outer state back by itself: the records are
//! scoped like the locals and `Ctx::truncate_locals` drops them.
//!
//! **A record is its fields** (`lang.md` 2.10), so `v` as a whole is no
//! variable once something in it was rebound: it is the constructor of its
//! type applied to the fields as they are now, or, for a tuple, the tuple of
//! them. That is what [`read_whole`] builds, and a type it makes fit may be
//! the type at other parameters: `Vec(T, n)` comes back as `Vec(T, m)` when
//! the length was replaced.

use lus_core::error::CoreError;
use lus_core::eval::project;
use lus_core::ids::{Lvl, Name, Origin, TelescopeId, TermId, TypeConId};
use lus_core::term::{Binder, LetData, Term, Written};
use lus_core::value::{Args, Env, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Ident, Pat, PatId, Range, Step, StmtId};

use crate::closest::closest;
use crate::ctx::{Ctx, Opened, OpenedField, Position};
use crate::error::{Elab, ElabError};
use crate::path::{self, Field, MAX_PATH, Selector};

/// What a tuple value answers when its place asks for no tuple type. It is
/// the reason `expr.rs` gives for any tuple (`lang.md` 2.13).
const A_TUPLE_TAKES_ITS_TYPE: &str = "a tuple takes its type from where it is used";

/// `v.f = e;`: the value is bound to a local with no surface name and the
/// field becomes `Rebound`. `body` is the rest of the block, which runs with
/// the record opened, and the term is the binding around what it made.
pub fn rebind(
    ctx: &mut Ctx,
    stmt: StmtId,
    pat: PatId,
    value: TermId,
    value_ty: &Value,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let origin = ctx.origin_of_stmt(stmt);
    let place = place_of(ctx, pat, origin)?;
    rebind_at(ctx, origin, &place, value, value_ty, body)
}

/// `mut v.f = e;`: the same rebind, with the path written as a target. The
/// steps are the fields of `v` from the outside in.
pub fn rebind_target(
    ctx: &mut Ctx,
    stmt: StmtId,
    target: (Ident, &[Selector]),
    value: (TermId, &Value),
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let origin = ctx.origin_of_stmt(stmt);
    let place = place_along(ctx, target.0, target.1, origin)?;
    rebind_at(ctx, origin, &place, value.0, value.1, body)
}

/// The binding of a rebind, around the rest of the block.
fn rebind_at(
    ctx: &mut Ctx,
    origin: Origin,
    place: &Place,
    value: TermId,
    value_ty: &Value,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let ty = ctx.quote(value_ty)?;
    let made = ctx.eval(value)?;
    let name = ctx.no_name();
    // The value of a rebind is a binding of the block, as `x = e;` is: it has
    // no name of the source, and only the opened record reaches it.
    let level = ctx.push_defined(None, name, value_ty.clone(), made);
    open_with(ctx, place, level);
    let body = body(ctx)?;
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name,
        ty,
        written: Written::None,
        twin_of: None,
        value,
        body,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// A path inside a pattern, `(found, same, v.f) = call;`: the caller bound the
/// field to a variable of its own, and this makes that variable the field of
/// the record (`lang.md` 2.10). It is in force until the scope ends, so a
/// rebind of a `match` branch is gone after the branch.
pub fn bind_path(ctx: &mut Ctx, pat: PatId, local: Lvl) -> Elab<()> {
    let origin = ctx.origin_of_pat(pat);
    let place = place_of(ctx, pat, origin)?;
    open_with(ctx, &place, local);
    Ok(())
}

/// Where a rebind put one field, when it put it in a local of its own.
/// `None` for anything else, and then the reader makes the projection it
/// would have made. It is what the base of a longer path needs: a record
/// under a path is not put together again (`lang.md` 2.10).
pub fn read_place(
    ctx: &mut Ctx,
    origin: Origin,
    base: TermId,
    field: &Field,
) -> Elab<Option<(TermId, Value)>> {
    match opened_field(ctx, base, field.number) {
        Some(OpenedField::Rebound(level)) => Ok(Some(local_value(ctx, origin, level)?)),
        _ => Ok(None),
    }
}

/// Where a field of a path stands now: the local a rebind put it in, or a
/// record with a rebind inside it put together again. `None` when nothing of
/// the field moved, and then `path.rs` makes the projection it would have
/// made. `at` is the field and the type its place asks for.
pub fn read_field(
    ctx: &mut Ctx,
    origin: Origin,
    base: TermId,
    base_value: &Value,
    at: (&Field, Option<&Value>),
) -> Elab<Option<(TermId, Value)>> {
    let (field, expected) = at;
    let Some(found) = opened_field(ctx, base, field.number) else {
        return Ok(None);
    };
    match found {
        OpenedField::Original => Ok(None),
        OpenedField::Rebound(level) => Ok(Some(rebound_value(ctx, origin, level, expected)?)),
        OpenedField::Nested(inner) => {
            let (term, value) = step(ctx, origin, base, base_value, field)?;
            let made = whole(ctx, origin, term, &inner, (&value, &field.ty, expected))?;
            Ok(Some(made))
        }
    }
}

/// The value of a whole local whose fields were rebound, put together again
/// (`lang.md` 2.10). `None` when nothing of it was rebound, and then the name
/// is the variable it always was.
pub fn read_whole(
    ctx: &mut Ctx,
    origin: Origin,
    local: Lvl,
    expected: Option<&Value>,
) -> Elab<Option<(TermId, Value)>> {
    let Some(opened) = ctx.opened_record(local).cloned() else {
        return Ok(None);
    };
    // A record is opened on a local that binds, so `None` here would say
    // "nothing was rebound" of a local that has a record.
    let Some(ty) = level_type(ctx, local) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(ix) = local.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let base = ctx.add(Term::Var(ix), origin);
    let base_value = ctx.eval(base)?;
    let made = whole(ctx, origin, base, &opened, (&base_value, &ty, expected))?;
    Ok(Some(made))
}

// ---- where a path stands ----------------------------------------------------

/// What a field of a path holds now, when a rebind opened the record it lives
/// in. The base is a path, so the chain of fields from the local at its root
/// says which record to look in.
fn opened_field(ctx: &Ctx, base: TermId, field: u32) -> Option<OpenedField> {
    let (root, chain) = chain_of(ctx, base, 0)?;
    let mut opened = ctx.opened_record(root)?;
    for step in &chain {
        let at = usize::try_from(*step).ok()?;
        match opened.fields.get(at)? {
            OpenedField::Nested(inner) => opened = inner,
            _ => return None,
        }
    }
    let at = usize::try_from(field).ok()?;
    opened.fields.get(at).cloned()
}

/// The local a path starts at and the fields it goes through, the one nearest
/// the root first. Anything that is no variable and no projection of one
/// starts no path.
fn chain_of(ctx: &Ctx, term: TermId, depth: u32) -> Option<(Lvl, Vec<u32>)> {
    if depth >= MAX_PATH {
        return None;
    }
    match ctx.cx().store().term(term) {
        Some(Term::Var(ix)) => Some((Lvl::of_index(ctx.depth(), ix)?, Vec::new())),
        Some(Term::Proj(base, number, _)) => {
            let (root, mut chain) = chain_of(ctx, base, depth.saturating_add(1))?;
            chain.push(number);
            Some((root, chain))
        }
        _ => None,
    }
}

/// One step down a path: the projection of a field and its value. A field
/// that moved is read where it stands now, so this is only for a field that
/// holds a record and did not move itself.
fn step(
    ctx: &mut Ctx,
    origin: Origin,
    base: TermId,
    base_value: &Value,
    field: &Field,
) -> Elab<(TermId, Value)> {
    let term = ctx.add(Term::Proj(base, field.number, field.name), origin);
    let value = project(ctx.cx(), base_value.clone(), field.number, field.name)?;
    Ok((term, value))
}

/// The variable of a local and its type, which is what a rebound field reads
/// as.
fn local_value(ctx: &mut Ctx, origin: Origin, level: Lvl) -> Elab<(TermId, Value)> {
    let Some(ty) = level_type(ctx, level) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(ix) = level.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    Ok((ctx.add(Term::Var(ix), origin), ty))
}

/// What a field a rebind put in a local reads as: the variable of that local,
/// or, when a later rebind moved something inside it, the record it holds put
/// together again (`lang.md` 2.10). A rebind of `v.inner.f` after `v.inner`
/// was replaced whole opens a record on the local that holds `v.inner`, and
/// every read of `v.inner` has to see it.
pub(crate) fn rebound_value(
    ctx: &mut Ctx,
    origin: Origin,
    level: Lvl,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    let (term, ty) = local_value(ctx, origin, level)?;
    let Some(opened) = ctx.opened_record(level).cloned() else {
        return Ok((term, ty));
    };
    let value = ctx.eval(term)?;
    whole(ctx, origin, term, &opened, (&value, &ty, expected))
}

/// The type of the binder at a level.
fn level_type(ctx: &Ctx, level: Lvl) -> Option<Value> {
    ctx.locals()
        .iter()
        .rev()
        .find(|local| local.kind.binds() && local.level == level)
        .map(|local| local.ty.clone())
}

/// The name of the binder at a level, for the text of a path.
fn level_name(ctx: &Ctx, level: Lvl) -> Option<Name> {
    ctx.locals()
        .iter()
        .rev()
        .find(|local| local.kind.binds() && local.level == level)
        .map(|local| local.name)
}

/// How the source names a path, so that an error about one of its fields can
/// say which one.
fn path_text(ctx: &Ctx, term: TermId, depth: u32) -> String {
    if depth >= MAX_PATH {
        return "_".to_string();
    }
    match ctx.cx().store().term(term) {
        Some(Term::Proj(base, _, name)) => {
            let base = path_text(ctx, base, depth.saturating_add(1));
            format!("{base}.{}", ctx.text_of(name))
        }
        Some(Term::Var(ix)) => Lvl::of_index(ctx.depth(), ix)
            .and_then(|level| level_name(ctx, level))
            .map_or_else(|| "_".to_string(), |name| ctx.text_of(name)),
        _ => "_".to_string(),
    }
}

// ---- the record a rebind opens ----------------------------------------------

/// The names of the steps of a path pattern, or `None` when a step is an
/// index, which writes a cell of an array and not a field (`lang.md` 2.10).
pub fn step_names(ctx: &Ctx, steps: Range<Step>) -> Option<Vec<Ident>> {
    let ast = ctx.ast()?;
    ast.steps(steps)
        .iter()
        .map(|step| match step {
            Step::Field(name) => Some(*name),
            Step::Index(_) => None,
        })
        .collect()
}

/// Which field of which record a rebind changes.
struct Place {
    /// The local at the head of the path.
    root: Lvl,
    /// From the root down to the field being rebound: the number of the field
    /// and how many fields the record it lives in has.
    steps: Vec<(u32, usize)>,
}

/// The path of a rebinding pattern, followed field by field from the local at
/// its head. A path whose head is no local is LUS1004 and a field that is no
/// field is LUS2011, as a read of the same path reports it.
fn place_of(ctx: &mut Ctx, pat: PatId, origin: Origin) -> Elab<Place> {
    let Pat::Path { base, steps } = ctx.pat(pat) else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some(written) = step_names(ctx, steps) else {
        let loc = ctx.loc(origin);
        return Err(ElabError::not_implemented(loc, "a write through an index"));
    };
    let written: Vec<Selector> = written.into_iter().map(Selector::Field).collect();
    place_along(ctx, base, &written, origin)
}

/// The path of a rebind written as a head and its steps.
fn place_along(ctx: &mut Ctx, base: Ident, written: &[Selector], origin: Origin) -> Elab<Place> {
    let (mut term, mut value, mut ty) = head_of(ctx, base, origin)?;
    let mut place = Place {
        root: root_of(ctx, term)?,
        steps: Vec::new(),
    };
    let Some((last, before)) = written.split_last() else {
        // The parser reads one field or more, so this cannot come from a file.
        return Err(ElabError::Core(CoreError::Malformed));
    };
    for name in before {
        let field = path::select(ctx, &ty, &value, *name)?;
        place
            .steps
            .push((field.number, width_of(ctx, &ty, &value)?));
        // A field a rebind already moved carries its own record, so the path
        // goes on from the local that holds it (`lang.md` 2.10).
        match opened_field(ctx, term, field.number) {
            Some(OpenedField::Rebound(level)) => {
                let (found, found_ty) = local_value(ctx, origin, level)?;
                term = found;
                value = ctx.eval(found)?;
                ty = found_ty;
                place = Place {
                    root: level,
                    steps: Vec::new(),
                };
            }
            _ => {
                let (found, found_value) = step(ctx, origin, term, &value, &field)?;
                term = found;
                value = found_value;
                ty = field.ty;
            }
        }
    }
    let field = path::select(ctx, &ty, &value, *last)?;
    place
        .steps
        .push((field.number, width_of(ctx, &ty, &value)?));
    Ok(place)
}

/// The local at the head of a path, with its term, its value and its type. A
/// path rebinds a field of a variable in scope, so a name that is no such
/// variable is LUS1004 (`lang.md` 2.10).
fn head_of(ctx: &mut Ctx, base: Ident, origin: Origin) -> Elab<(TermId, Value, Value)> {
    let found = ctx.lookup_local(base.sym).and_then(|at| {
        let local = ctx.local(at)?;
        local.kind.binds().then(|| (at, local.ty.clone()))
    });
    let Some((at, ty)) = found else {
        return Err(no_such_variable(ctx, base));
    };
    let (term, value) = ctx.local_use(at, origin)?;
    Ok((term, value, ty))
}

/// The local a path term starts at.
fn root_of(ctx: &Ctx, term: TermId) -> Elab<Lvl> {
    let Some((root, _)) = chain_of(ctx, term, 0) else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    Ok(root)
}

/// How many fields a record has, so that a record nothing opened yet starts
/// out as that many original fields.
fn width_of(ctx: &mut Ctx, ty: &Value, value: &Value) -> Elab<usize> {
    let forced = ctx.force(ty)?;
    let found = path::fields_of(ctx, &forced, value)?;
    Ok(found.map_or(0, |fields| fields.len()))
}

/// Opens the record of a rebind: a new record that copies the innermost one
/// of the same local and holds the new local at the field the path names.
fn open_with(ctx: &mut Ctx, place: &Place, bound: Lvl) {
    let innermost = ctx.opened_record(place.root).cloned();
    let made = with_rebound(innermost, &place.steps, place.root, bound);
    ctx.open_record(made);
}

/// The same record with one field replaced. A field on the way that holds no
/// record yet gets one, and an intermediate record carries the level of the
/// local at the root, which nothing reads.
fn with_rebound(current: Option<Opened>, steps: &[(u32, usize)], root: Lvl, bound: Lvl) -> Opened {
    let Some(((number, width), rest)) = steps.split_first() else {
        return current.unwrap_or(Opened {
            local: root,
            fields: Vec::new(),
        });
    };
    let mut fields = match current {
        Some(opened) if opened.fields.len() == *width => opened.fields,
        _ => vec![OpenedField::Original; *width],
    };
    let at = usize::try_from(*number).unwrap_or(usize::MAX);
    if let Some(slot) = fields.get_mut(at) {
        *slot = if rest.is_empty() {
            OpenedField::Rebound(bound)
        } else {
            let inner = match slot {
                OpenedField::Nested(opened) => Some(opened.clone()),
                _ => None,
            };
            OpenedField::Nested(with_rebound(inner, rest, root, bound))
        };
    }
    Opened {
        local: root,
        fields,
    }
}

// ---- a record put together again --------------------------------------------

/// A record that is read whole: where its fields were, where they are now,
/// and the type each one keeps if it never moved.
struct Record<'a> {
    /// The term the original fields are projected out of.
    base: TermId,
    /// Its value, which the type of an original field stands on.
    value: &'a Value,
    /// What each field holds now.
    opened: &'a Opened,
    /// The fields as the type declares them, with their original types.
    originals: Vec<Field>,
}

/// One record whose fields moved, read as a value again: the constructor of
/// its type applied to the fields as they are now, or the tuple of them
/// (`lang.md` 2.10). `at` is the value the original fields are read from, the
/// type of the record, and the type its place asks for when there is one.
pub(crate) fn whole(
    ctx: &mut Ctx,
    origin: Origin,
    base: TermId,
    opened: &Opened,
    at: (&Value, &Value, Option<&Value>),
) -> Elab<(TermId, Value)> {
    let (base_value, ty, expected) = at;
    let forced = ctx.force(ty)?;
    let originals = path::fields_of(ctx, &forced, base_value)?.unwrap_or_default();
    let record = Record {
        base,
        value: base_value,
        opened,
        originals,
    };
    match &forced {
        Value::TypeCon(type_con, args) => {
            let (type_con, args) = (*type_con, args.clone());
            record_whole(ctx, origin, &record, type_con, &args)
        }
        Value::TupleTy(..) => tuple_whole(ctx, origin, &record, ty, expected),
        // A record is only opened once a path was read on it, and a path
        // needs one of those types.
        _ => Err(ElabError::Core(CoreError::Malformed)),
    }
}

/// A record of a declared type: the one constructor of that type applied to
/// the fields as they are now. The parameters are unknowns, so the type may
/// come back at other parameters, and a field that does not fit under them is
/// LUS2001 at this use (`lang.md` 2.10).
fn record_whole(
    ctx: &mut Ctx,
    origin: Origin,
    record: &Record<'_>,
    type_con: TypeConId,
    args: &Args,
) -> Elab<(TermId, Value)> {
    let Some(only) = path::the_one_constructor(ctx, type_con) else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some(decl) = ctx.cx().signature().ctor(only).copied() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(owner) = ctx.cx().signature().type_con(type_con).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    // A constructor that refines an index takes no path, so the arguments of
    // the type are its parameters and nothing else.
    if !decl.result_indices.is_empty() || args.len() != telescope_len(ctx, owner.params) {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let param_binders = telescope(ctx, owner.params)?;
    let field_binders = telescope(ctx, decl.fields)?;

    // A rebind may change the type, so the parameters are worked out again
    // from the fields. They stand in the parameters of a constructor, which is
    // an erased position.
    let mut params: Vec<(TermId, Value)> = Vec::with_capacity(param_binders.len());
    let was = ctx.set_position(Position::Erased);
    let made: Elab<()> = (|ctx: &mut Ctx| {
        let mut env = Env::empty();
        for binder in &param_binders {
            let ty = ctx.eval_in(&env, binder.ty)?;
            let (term, value) = ctx.fresh_meta(&ty, origin)?;
            env = env.push(value.clone());
            params.push((term, value));
        }
        Ok(())
    })(ctx);
    ctx.set_position(was);
    made?;

    let mut env = Env::empty().extend(params.iter().map(|(_, value)| value.clone()));
    let mut terms: Vec<TermId> = params.iter().map(|(term, _)| *term).collect();
    for (at, binder) in field_binders.iter().enumerate() {
        let wanted = ctx.eval_in(&env, binder.ty)?;
        let (term, found) = one_field(ctx, origin, record, at, &wanted)?;
        fits(ctx, origin, record, at, (&found, &wanted))?;
        env = env.push(ctx.eval(term)?);
        terms.push(term);
    }

    let head = ctx.add(Term::Ctor(only), origin);
    let values: Args = params.iter().map(|(_, value)| value.clone()).collect();
    let ty = Value::TypeCon(type_con, values);
    if terms.is_empty() {
        return Ok((head, ty));
    }
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    Ok((ctx.add(Term::App(head, range), origin), ty))
}

/// A tuple whose fields moved: the tuple of the fields as they are now,
/// against the type its place asks for. A tuple has no type of its own, so
/// with no tuple type to go by this is LUS2002 (`lang.md` 2.13).
fn tuple_whole(
    ctx: &mut Ctx,
    origin: Origin,
    record: &Record<'_>,
    ty: &Value,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    let loc = ctx.loc(origin);
    let Some(expected) = expected else {
        return Err(ElabError::cannot_infer(loc, A_TUPLE_TAKES_ITS_TYPE));
    };
    let Value::TupleTy(closure, _) = ctx.force(expected)? else {
        return Err(ctx.takes_its_type(loc, A_TUPLE_TAKES_ITS_TYPE, "a tuple", expected));
    };
    let binders = telescope(ctx, closure.telescope)?;
    if binders.len() != record.opened.fields.len() {
        // A tuple of another width is no value of this type, and the two types
        // say that better than a count does.
        ctx.unify(origin, ty, expected)?;
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let mut env = closure.env.clone();
    let mut terms: Vec<TermId> = Vec::with_capacity(binders.len());
    for (at, binder) in binders.iter().enumerate() {
        let wanted = ctx.eval_in(&env, binder.ty)?;
        let (term, found) = one_field(ctx, origin, record, at, &wanted)?;
        fits(ctx, origin, record, at, (&found, &wanted))?;
        env = env.push(ctx.eval(term)?);
        terms.push(term);
    }
    // Every core term has a type that can be read off it, so the tuple keeps
    // the type it was checked against, as it was written.
    let ty_term = ctx.quote(expected)?;
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    Ok((
        ctx.add(Term::Tuple(ty_term, range), origin),
        expected.clone(),
    ))
}

/// One field of a record that is read whole: the local a rebind put it in, a
/// record of its own put together again, or the projection it always was,
/// which keeps the type it had before anything around it moved.
fn one_field(
    ctx: &mut Ctx,
    origin: Origin,
    record: &Record<'_>,
    at: usize,
    wanted: &Value,
) -> Elab<(TermId, Value)> {
    match record.opened.fields.get(at) {
        Some(OpenedField::Rebound(level)) => rebound_value(ctx, origin, *level, Some(wanted)),
        Some(OpenedField::Nested(inner)) => {
            let inner = inner.clone();
            let field = original_field(record, at)?;
            let (term, value) = step(ctx, origin, record.base, record.value, &field)?;
            whole(ctx, origin, term, &inner, (&value, &field.ty, Some(wanted)))
        }
        _ => {
            let field = original_field(record, at)?;
            let (term, _) = step(ctx, origin, record.base, record.value, &field)?;
            Ok((term, field.ty))
        }
    }
}

/// The type the constructor asks of a field against the type the field has: a
/// field that does not fit is LUS2001 at this use, with its path
/// (`lang.md` 2.10).
fn fits(
    ctx: &mut Ctx,
    origin: Origin,
    record: &Record<'_>,
    at: usize,
    types: (&Value, &Value),
) -> Elab<()> {
    let (found, wanted) = types;
    let Err(error) = ctx.unify(origin, found, wanted) else {
        return Ok(());
    };
    let ElabError::Mismatch(_) = &error else {
        return Err(error);
    };
    let base = path_text(ctx, record.base, 0);
    let text = match record.originals.get(at) {
        Some(field) => format!("{base}.{}", ctx.text_of(field.name)),
        None => base,
    };
    let loc = ctx.loc(origin);
    let Some(diagnostic) = ctx.diagnostic(&error, loc) else {
        return Err(error);
    };
    Err(ElabError::of(diagnostic.with_data("path", Data::str(text))))
}

/// The field at a place, which the record and its type agree on.
fn original_field(record: &Record<'_>, at: usize) -> Elab<Field> {
    match record.originals.get(at) {
        Some(field) => Ok(field.clone()),
        None => Err(ElabError::Core(CoreError::Malformed)),
    }
}

/// The binders of a telescope of the store.
fn telescope(ctx: &Ctx, id: TelescopeId) -> Elab<Vec<Binder>> {
    match ctx.cx().store().telescope(id) {
        Some(found) => Ok(found.to_vec()),
        None => Err(ElabError::Core(CoreError::BadId)),
    }
}

/// How many binders a telescope has.
fn telescope_len(ctx: &Ctx, id: TelescopeId) -> usize {
    ctx.cx().store().telescope_len(id) as usize
}

/// LUS1004: the head of a rebinding path names no variable in scope
/// (`lang.md` 2.10).
fn no_such_variable(ctx: &mut Ctx, base: Ident) -> ElabError {
    let text = ctx.text(base.sym).to_string();
    let loc = ctx.loc_of_span(base.span);
    let names: Vec<String> = ctx
        .locals()
        .iter()
        .filter(|local| local.kind.binds() && local.sym.is_some())
        .map(|local| ctx.text_of(local.name))
        .collect();
    let borrowed: Vec<&str> = names.iter().map(String::as_str).collect();
    let near = closest(&text, &borrowed);
    let mut diagnostic = Diagnostic::new(
        codes::UNKNOWN_NAME,
        loc,
        format!("a path rebinds a field of a variable in scope, and `{text}` is not one"),
    )
    .with_data("name", Data::str(text))
    .with_data("where", Data::str("the variables in scope"));
    if !near.is_empty() {
        diagnostic = diagnostic.with_data(
            "closest",
            Data::List(near.into_iter().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic)
}
