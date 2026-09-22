//! Field paths.
//!
//! A path whose base is a module is a name and no field, and `expr.rs`
//! settles that before this is called.
//!
//! What is left is `base.field` on a value: a field of a tuple, a field of a
//! value whose type has exactly one constructor that refines no index
//! (`lang.md` 2.10), or the self name of a tuple type, whose fields are
//! variables of the context and no projection at all.

use lus_core::error::CoreError;
use lus_core::eval::{open_telescope, project};
use lus_core::ids::{CtorId, Ix, Lvl, Name, Origin, TermId, TypeConId};
use lus_core::term::{LetData, Term};
use lus_core::value::{Args, Closure, Env, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Expr, ExprId, Ident};

use crate::closest::closest;
use crate::ctx::{Ctx, LocalKind};
use crate::error::{Elab, ElabError};
use crate::expr::infer;
use crate::opened;

/// How deep a chain of projections may go while it is read back. The parser
/// stops far below this, so nothing real reaches it.
const MAX_PATH: u32 = 512;

/// The field a path reaches: its number, its name and its type.
struct Field {
    number: u32,
    name: Name,
    ty: Value,
}

/// `base.field`, where `base` is a value: the field of a tuple, or of a type
/// with one constructor.
pub fn infer_path(
    ctx: &mut Ctx,
    expr: ExprId,
    base: ExprId,
    field: Ident,
) -> Elab<(TermId, Value)> {
    // The self name of a tuple type is no value, so its fields are reached
    // before anything is inferred.
    if let Some(found) = tuple_self_field(ctx, expr, base, field)? {
        return Ok(found);
    }
    let (base_term, base_ty) = infer(ctx, base)?;
    let base_value = ctx.eval(base_term)?;
    let origin = ctx.origin_of_expr(expr);
    let wanted = ctx.name(field.sym);
    let forced = ctx.force(&base_ty)?;
    let found = match &forced {
        Value::TupleTy(closure, _) => tuple_field(ctx, closure, &base_value, wanted)?,
        Value::TypeCon(type_con, args) => record_field(ctx, *type_con, args, &base_value, wanted)?,
        _ => None,
    };
    let Some(found) = found else {
        let fields = field_names(ctx, &forced);
        return Err(no_such_field(ctx, field, &base_ty, &fields));
    };
    let term = projection(ctx, origin, base_term, &base_ty, &found)?;
    Ok((term, found.ty))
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

/// The field of a tuple type, by name. Its type stands under the projections
/// of the fields before it (`lang.md` 2.10).
fn tuple_field(
    ctx: &mut Ctx,
    closure: &Closure,
    base: &Value,
    wanted: Name,
) -> Elab<Option<Field>> {
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let Some(number) = binders.iter().position(|binder| binder.name == wanted) else {
        return Ok(None);
    };
    let values = projections(ctx, base, binders.iter().map(|binder| binder.name))?;
    let open = open_telescope(ctx.cx(), closure, &values, 0)?;
    let Some(binder) = open.get(number) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    Ok(Some(Field {
        number: count(number),
        name: wanted,
        ty: binder.ty.clone(),
    }))
}

/// The field of a value whose type has exactly one constructor, visible here,
/// whose result is the type applied to its own parameters (`lang.md` 2.10).
fn record_field(
    ctx: &mut Ctx,
    type_con: TypeConId,
    args: &Args,
    base: &Value,
    wanted: Name,
) -> Elab<Option<Field>> {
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
    let binders = ctx
        .cx()
        .store()
        .telescope(fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let Some(number) = binders.iter().position(|binder| binder.name == wanted) else {
        return Ok(None);
    };
    if args.len() < params {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    // The fields of a constructor stand under the parameters of its type, and
    // the expected type carries those.
    let env = Env::empty().extend(args.iter().take(params).cloned());
    let body = ctx.add(Term::Ctor(only), Origin::CHECKER);
    let closure = Closure {
        env,
        telescope: fields,
        body,
    };
    let values = projections(ctx, base, binders.iter().map(|binder| binder.name))?;
    let open = open_telescope(ctx.cx(), &closure, &values, 0)?;
    let Some(binder) = open.get(number) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    Ok(Some(Field {
        number: count(number),
        name: wanted,
        ty: binder.ty.clone(),
    }))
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
fn the_one_constructor(ctx: &Ctx, type_con: TypeConId) -> Option<CtorId> {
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
    // A field a rebind moved is read from the local that holds it now, and
    // not from the record it came out of (`lang.md` 2.10). Nothing is rebound
    // until path rebinding is implemented, so this is a projection as before.
    if let Some(local) = base_local(ctx, base)
        && let Some((level, _)) = opened::read_field(ctx, local, field.name)
        && let Some(ix) = level.to_index(ctx.depth())
    {
        return Ok(ctx.add(Term::Var(ix), origin));
    }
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

/// The local a path starts at, when the base is a bare variable. A record is
/// opened by its local, so a deeper path follows the same local.
fn base_local(ctx: &Ctx, base: TermId) -> Option<Lvl> {
    let Some(Term::Var(ix)) = ctx.cx().store().term(base) else {
        return None;
    };
    Lvl::of_index(ctx.depth(), ix)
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
