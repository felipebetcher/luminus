//! Field paths.
//!
//! A path whose base is a module is a name and no field, and `expr.rs`
//! settles that before this is called.
//!
//! What is left is `base.field` on a value: a field of a tuple, a field of a
//! value whose type has exactly one constructor that refines no index
//! (`lang.md` 2.10), or the self name of a tuple type, whose fields are
//! variables of the context and no projection at all.
//!
//! A field a rebind moved stands somewhere else, so `opened.rs` is asked
//! first and this makes the projection only for a field that never moved.

use lus_core::error::CoreError;
use lus_core::eval::{OpenBinder, open_telescope, project};
use lus_core::ids::{CtorId, Ix, Lvl, Name, Origin, TermId, TypeConId};
use lus_core::term::{LetData, Term};
use lus_core::value::{Args, Closure, Env, Head, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Expr, ExprId, Ident};

use crate::closest::closest;
use crate::ctx::{Ctx, LocalKind};
use crate::error::{Elab, ElabError};
use crate::expr::infer;
use crate::names::{self, PathHead};
use crate::opened;

/// How deep a chain of projections may go while it is read back. The parser
/// stops far below this, so nothing real reaches it.
pub(crate) const MAX_PATH: u32 = 512;

/// The field a path reaches: its number, its name and its type.
#[derive(Clone)]
pub struct Field {
    /// Its place in the record, which is what a `Proj` carries.
    pub number: u32,
    /// Its name.
    pub name: Name,
    /// Its type, under the projections of the fields before it.
    pub ty: Value,
}

/// Whether a path is the value that is wanted, or only the base of a longer
/// path. `v.f` is a use of that one field and of no other (`lang.md` 2.10),
/// so a field that holds a record with a rebind inside it is put together
/// again only when it is the value.
#[derive(Clone, Copy)]
enum Read<'a> {
    /// The path is the expression, with the type its place asks for when
    /// there is one: a tuple among the fields needs it (`lang.md` 2.13).
    Value(Option<&'a Value>),
    /// The path is the base of a longer one.
    Base,
}

/// `base.field`, where `base` is a value: the field of a tuple, or of a type
/// with one constructor.
pub fn infer_path(
    ctx: &mut Ctx,
    expr: ExprId,
    base: ExprId,
    field: Ident,
) -> Elab<(TermId, Value)> {
    read_path(ctx, expr, base, field, Read::Value(None))
}

/// The same against the type its place asks for. The type is not made equal to
/// what comes back here: the caller does that, as it does for any form with no
/// `check` rule of its own.
pub fn check_path(
    ctx: &mut Ctx,
    expr: ExprId,
    base: ExprId,
    field: Ident,
    expected: &Value,
) -> Elab<(TermId, Value)> {
    read_path(ctx, expr, base, field, Read::Value(Some(expected)))
}

/// One step of a path, at the depth its caller reads it.
fn read_path(
    ctx: &mut Ctx,
    expr: ExprId,
    base: ExprId,
    field: Ident,
    how: Read<'_>,
) -> Elab<(TermId, Value)> {
    // The self name of a tuple type is no value, so its fields are reached
    // before anything is inferred.
    if let Some(found) = tuple_self_field(ctx, expr, base, field)? {
        return Ok(found);
    }
    let (base_term, base_ty) = path_base(ctx, base)?;
    let base_value = ctx.eval(base_term)?;
    let origin = ctx.origin_of_expr(expr);
    let found = field_by_name(ctx, &base_ty, &base_value, field)?;
    // A field a rebind moved is read where it stands now (`lang.md` 2.10).
    let made = match how {
        Read::Value(expected) => {
            opened::read_field(ctx, origin, base_term, &base_value, (&found, expected))?
        }
        Read::Base => opened::read_place(ctx, origin, base_term, &found)?,
    };
    if let Some(made) = made {
        return Ok(made);
    }
    let term = projection(ctx, origin, base_term, &base_ty, &found)?;
    Ok((term, found.ty))
}

/// The base of a path, read as a path. A record whose fields moved stays the
/// variable it is here: putting it together again to read one field out of it
/// would be a use of every field (`lang.md` 2.10).
fn path_base(ctx: &mut Ctx, base: ExprId) -> Elab<(TermId, Value)> {
    let origin = ctx.origin_of_expr(base);
    if let Expr::Name(name) = ctx.expr(base)
        && let Some(at) = ctx.lookup_local(name.sym)
        && let Some(local) = ctx.local(at)
        && local.kind.binds()
    {
        let ty = local.ty.clone();
        let (term, _) = ctx.local_use(at, origin)?;
        return Ok((term, ty));
    }
    if let Expr::Path {
        base: inner,
        field: name,
    } = ctx.expr(base)
        && !names_a_module(ctx, inner)?
    {
        return read_path(ctx, base, inner, name, Read::Base);
    }
    infer(ctx, base)
}

/// Whether an expression is the name of a module. A path on one is a name and
/// no field, which `expr.rs` settles.
fn names_a_module(ctx: &mut Ctx, base: ExprId) -> Elab<bool> {
    let Expr::Name(name) = ctx.expr(base) else {
        return Ok(false);
    };
    Ok(matches!(
        names::resolve_head(ctx, name)?,
        PathHead::Module(_)
    ))
}

/// The field of that name, or LUS2011 with the fields the type does have.
pub(crate) fn field_by_name(
    ctx: &mut Ctx,
    base_ty: &Value,
    base: &Value,
    field: Ident,
) -> Elab<Field> {
    let forced = ctx.force(base_ty)?;
    let wanted = ctx.name(field.sym);
    let found = fields_of(ctx, &forced, base)?;
    if let Some(fields) = &found
        && let Some(one) = fields.iter().find(|it| it.name == wanted)
    {
        return Ok(one.clone());
    }
    // A pointer and a permission hold no field the source may read, and
    // taking a record in memory apart needs "no size" (`lang.md` 2.10, 3.3),
    // which the checker does not decide yet. So the path says so instead of
    // naming fields that the type does not have.
    if let Some(what) = a_memory_path(ctx, &forced) {
        return Err(ElabError::not_built_yet(ctx.loc_of_span(field.span), what));
    }
    let names = field_names(ctx, &forced);
    Err(no_such_field(ctx, field, base_ty, &names))
}

/// What a path on a value of one of the two memory types is, when the base is
/// one of them.
fn a_memory_path(ctx: &Ctx, forced: &Value) -> Option<&'static str> {
    let Value::Rigid(Head::Global(id), _) = forced else {
        return None;
    };
    let builtins = ctx.cx().signature().builtins();
    if builtins.ptr == Some(*id) {
        return Some("a path on a pointer");
    }
    if builtins.cell_perm == Some(*id) {
        return Some("a path on a permission");
    }
    None
}

/// Every field a value of this type has, with the type each one stands at on
/// the projections of that value. `None` when the type takes no path at all.
pub(crate) fn fields_of(ctx: &mut Ctx, forced: &Value, base: &Value) -> Elab<Option<Vec<Field>>> {
    match forced {
        Value::TupleTy(closure, _) => tuple_fields(ctx, closure, base).map(Some),
        Value::TypeCon(type_con, args) => record_fields(ctx, *type_con, args, base),
        _ => Ok(None),
    }
}

/// `out.got` where `out` is the self name of the tuple type being elaborated:
/// the field is a variable of the context and the path is no projection
/// (`lang.md` 2.10).
fn tuple_self_field(
    ctx: &mut Ctx,
    expr: ExprId,
    base: ExprId,
    field: Ident,
) -> Elab<Option<(TermId, Value)>> {
    let Expr::Name(name) = ctx.expr(base) else {
        return Ok(None);
    };
    let Some(at) = ctx.lookup_local(name.sym) else {
        return Ok(None);
    };
    let Some(local) = ctx.local(at) else {
        return Ok(None);
    };
    let LocalKind::TupleSelf(fields) = &local.kind else {
        return Ok(None);
    };
    let fields = fields.clone();
    let ty = local.ty.clone();
    // A field of a tuple type binds no name of the source, so it is found by
    // the level the self name carries and by the name it prints as.
    let wanted = ctx.name(field.sym);
    let found = ctx
        .locals()
        .iter()
        .enumerate()
        .rev()
        .find(|(_, local)| {
            local.kind.binds() && local.name == wanted && fields.contains(&local.level)
        })
        .map(|(at, local)| (at, local.ty.clone()));
    let Some((at, field_ty)) = found else {
        let names = field_names_of_levels(ctx, &fields);
        return Err(no_such_field(ctx, field, &ty, &names));
    };
    let origin = ctx.origin_of_expr(expr);
    let (term, _) = ctx.local_use(at, origin)?;
    Ok(Some((term, field_ty)))
}

/// The fields of a tuple type. The type of each one stands under the
/// projections of the fields before it (`lang.md` 2.10).
fn tuple_fields(ctx: &mut Ctx, closure: &Closure, base: &Value) -> Elab<Vec<Field>> {
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let values = projections(ctx, base, binders.iter().map(|binder| binder.name))?;
    let open = open_telescope(ctx.cx(), closure, &values, 0)?;
    Ok(fields_from(&open))
}

/// The fields of a value whose type has exactly one constructor, visible here,
/// whose result is the type applied to its own parameters (`lang.md` 2.10).
/// `None` when the type is not one of those.
fn record_fields(
    ctx: &mut Ctx,
    type_con: TypeConId,
    args: &Args,
    base: &Value,
) -> Elab<Option<Vec<Field>>> {
    let Some(closure) = record_closure(ctx, type_con, args)? else {
        return Ok(None);
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let values = projections(ctx, base, binders.iter().map(|binder| binder.name))?;
    let open = open_telescope(ctx.cx(), &closure, &values, 0)?;
    Ok(Some(fields_from(&open)))
}

/// The fields of the one constructor of a record type, as a closure over the
/// parameters the expected type carries. `None` when the type takes no path.
pub(crate) fn record_closure(
    ctx: &mut Ctx,
    type_con: TypeConId,
    args: &Args,
) -> Elab<Option<Closure>> {
    let Some(only) = the_one_constructor(ctx, type_con) else {
        return Ok(None);
    };
    let Some(decl) = ctx.cx().signature().ctor(only) else {
        return Ok(None);
    };
    // A constructor that refines an index says more about the value than a
    // projection can give back, so such a value is taken apart with a binding.
    if !decl.result_indices.is_empty() {
        return Ok(None);
    }
    let fields = decl.fields;
    let Some(owner) = ctx.cx().signature().type_con(type_con) else {
        return Ok(None);
    };
    let params = ctx.cx().store().telescope_len(owner.params) as usize;
    if args.len() < params {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    // The fields of a constructor stand under the parameters of its type, and
    // the expected type carries those.
    let env = Env::empty().extend(args.iter().take(params).cloned());
    let body = ctx.add(Term::Ctor(only), Origin::CHECKER);
    Ok(Some(Closure {
        env,
        telescope: fields,
        body,
    }))
}

/// A telescope that stands on the projections of a value, read as the fields
/// of that value.
fn fields_from(open: &[OpenBinder]) -> Vec<Field> {
    open.iter()
        .enumerate()
        .map(|(at, binder)| Field {
            number: count(at),
            name: binder.name,
            ty: binder.ty.clone(),
        })
        .collect()
}

/// One projection of the base for each field, which is what the type of a
/// later field stands on.
fn projections(
    ctx: &Ctx,
    base: &Value,
    names: impl ExactSizeIterator<Item = Name>,
) -> Elab<Vec<Value>> {
    let mut values = Vec::with_capacity(names.len());
    for (at, name) in names.enumerate() {
        values.push(project(ctx.cx(), base.clone(), count(at), name)?);
    }
    Ok(values)
}

/// The constructor of a type that has exactly one and that is visible in the
/// module being elaborated (`lang.md` 2.9 and 2.10).
pub(crate) fn the_one_constructor(ctx: &Ctx, type_con: TypeConId) -> Option<CtorId> {
    let decl = ctx.cx().signature().type_con(type_con)?;
    let [only] = decl.ctors[..] else {
        return None;
    };
    ctx.ctor_is_visible(type_con, only).then_some(only)
}

/// The term of a path. The base of a `Proj` is always a path, so a base that
/// is anything else is bound by a `Let` with no surface name first, as a
/// a scrutinee is.
fn projection(
    ctx: &mut Ctx,
    origin: Origin,
    base: TermId,
    base_ty: &Value,
    field: &Field,
) -> Elab<TermId> {
    if is_path(ctx, base, 0) {
        return Ok(ctx.add(Term::Proj(base, field.number, field.name), origin));
    }
    let ty = ctx.quote(base_ty)?;
    let name = ctx.no_name();
    // Inside the binding the value is the innermost variable.
    let bound = ctx.add(Term::Var(Ix(0)), origin);
    let body = ctx.add(Term::Proj(bound, field.number, field.name), origin);
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name,
        ty,
        value: base,
        body,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// Whether a term is a variable, a top-level name, or a path on one. It is
/// what resource checking counts a use at, so nothing that computes may stand
/// under a `Proj`.
fn is_path(ctx: &Ctx, term: TermId, depth: u32) -> bool {
    if depth >= MAX_PATH {
        return false;
    }
    match ctx.cx().store().term(term) {
        Some(Term::Var(_) | Term::Global(_)) => true,
        Some(Term::Proj(base, ..)) => is_path(ctx, base, depth.saturating_add(1)),
        _ => false,
    }
}

/// The names of the fields a value of this type has, when a path is allowed on
/// it at all. A type with two constructors, or one whose constructor refines
/// an index, has none to offer.
fn field_names(ctx: &mut Ctx, forced: &Value) -> Vec<String> {
    let telescope = match forced {
        Value::TupleTy(closure, _) => Some(closure.telescope),
        Value::TypeCon(type_con, _) => the_one_constructor(ctx, *type_con)
            .and_then(|ctor| ctx.cx().signature().ctor(ctor))
            .filter(|decl| decl.result_indices.is_empty())
            .map(|decl| decl.fields),
        _ => None,
    };
    let Some(telescope) = telescope else {
        return Vec::new();
    };
    let names: Vec<Name> = ctx
        .cx()
        .store()
        .telescope(telescope)
        .unwrap_or(&[])
        .iter()
        .map(|binder| binder.name)
        .collect();
    names.into_iter().map(|name| ctx.text_of(name)).collect()
}

/// The names of the fields of a tuple type that is being elaborated, by the
/// levels its self name carries.
fn field_names_of_levels(ctx: &Ctx, levels: &[Lvl]) -> Vec<String> {
    levels
        .iter()
        .filter_map(|level| {
            ctx.locals()
                .iter()
                .rev()
                .find(|local| local.kind.binds() && local.level == *level)
        })
        .map(|local| ctx.text_of(local.name))
        .collect()
}

/// LUS2011: the type, and its fields when it has any, the closest first
/// (`lang.md` section 10).
fn no_such_field(ctx: &mut Ctx, field: Ident, ty: &Value, fields: &[String]) -> ElabError {
    let text = ctx.text(field.sym).to_string();
    let loc = ctx.loc_of_span(field.span);
    let names = ctx.names();
    let shown = ctx.show(ty, &names);
    let mut diagnostic = Diagnostic::new(
        codes::NO_SUCH_FIELD,
        loc,
        format!("this value has no field `{text}`: its type is `{shown}`"),
    )
    .with_data("name", Data::str(text.clone()))
    .with_data("type", Data::str(shown));
    if !fields.is_empty() {
        let ordered = nearest_first(&text, fields);
        diagnostic = diagnostic.with_data(
            "fields",
            Data::List(ordered.into_iter().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic)
}

/// Every field of the type, with the ones nearest to the name that was written
/// in front and the rest in declaration order.
fn nearest_first(written: &str, fields: &[String]) -> Vec<String> {
    let borrowed: Vec<&str> = fields.iter().map(String::as_str).collect();
    let mut ordered = closest(written, &borrowed);
    for field in fields {
        if !ordered.contains(field) {
            ordered.push(field.clone());
        }
    }
    ordered
}

/// A place in a list as the core counts it. A run never makes more fields than
/// a `u32` holds.
fn count(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}
