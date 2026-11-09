//! Field paths.
//!
//! A path whose base is a module is a name and no field, and `expr.rs`
//! settles that before this is called.
//!
//! What is left is `base.field` on a value: a field of a tuple, a field of a
//! value whose type has exactly one constructor, which may refine an index
//! (`lang.md` 2.10), or the self name of a tuple type, whose fields are
//! variables of the context and no projection at all.
//!
//! A field a rebind moved stands somewhere else, so `opened.rs` is asked
//! first and this makes the projection only for a field that never moved.

use lus_core::eval::{OpenBinder, open_telescope, project};
use lus_core::value::{Args, Closure, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Span;
use lus_syntax::ast::{Expr, ExprId, Ident};
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, Ix, Name, Origin, TermId, TypeConId};
use lus_term::term::{LetData, Term, Written};

use crate::closest::closest;
use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::expr::infer;
use crate::names;
use crate::opened;

/// How deep a chain of projections may go while it is read back. The parser
/// stops far below this, so nothing real reaches it.
pub(crate) const MAX_PATH: u32 = 512;

/// The records a walk down the fields of a value went through, by their
/// types: at the type of a record above it a record says again what that one
/// said, and the walk does not go into it (`lang.md` 3.1 and 4.6).
///
/// The types are filed by a hash of their shape, the formers and numbers
/// a few arguments deep with no levels, and a type is compared by
/// conversion only with the types above it of the same shape. A type that
/// holds itself at indices that grow has a new shape at each record, so
/// the walk is linear in the records it reads, and it ends at the depth of
/// the checker or at the work of the definition, each record charged to
/// that work.
#[derive(Default)]
pub(crate) struct Seen<'r> {
    /// The types of the records on the path, by their shape.
    types: lus_term::ids::IdMap<u64, Vec<Value<'r>>>,
    /// The records on the path, of a `type` or not.
    depth: usize,
    /// The types of the facts the walk found, by their shape: a fact of a
    /// type found before says nothing new.
    facts: lus_term::ids::IdMap<u64, Vec<Value<'r>>>,
}

/// What [`Seen::enter`] answers of one record.
pub(crate) enum Entered {
    /// The walk goes into it, with the shape it was filed under.
    New(Option<u64>),
    /// A record above is of its very type: nothing new is under it.
    Again,
    /// The depth of the checker or the work of the definition is spent: the
    /// walk stops there, and what is under it was not read.
    Spent,
}

impl<'r> Seen<'r> {
    /// Enters a record of the type `forced`: a declared `type` is compared
    /// with the types above it of its shape, and every record is charged one
    /// step of the work of the definition.
    ///
    /// # Cost
    ///
    /// A hash of the type a few arguments deep, and one conversion with each
    /// type above it of the same shape; constant otherwise.
    pub(crate) fn enter(&mut self, ctx: &mut Ctx<'_, 'r>, forced: &Value<'r>) -> Elab<'r, Entered> {
        if self.depth >= lus_term::error::MAX_DEPTH as usize
            || ctx.cx().charge(lus_core::eval::SEARCH_STEP).is_err()
        {
            return Ok(Entered::Spent);
        }
        let key = match forced {
            Value::TypeCon(..) => {
                let mut hasher = std::collections::hash_map::DefaultHasher::new();
                shape(ctx, forced, SHAPE_DEPTH, &mut hasher);
                Some(std::hash::Hasher::finish(&hasher))
            }
            _ => None,
        };
        if let Some(key) = key {
            let above: Vec<Value<'r>> = self.types.get(&key).cloned().unwrap_or_default();
            for one in &above {
                if crate::call::converts_as_is(ctx, one, forced)? {
                    return Ok(Entered::Again);
                }
            }
            self.types.entry(key).or_default().push(*forced);
        }
        self.depth += 1;
        Ok(Entered::New(key))
    }

    /// Whether a fact of the type `ty` is new to the walk, which files it
    /// when it is: one whose type converts with one found before adds
    /// nothing, wherever it stands.
    ///
    /// # Cost
    ///
    /// One forcing of the type, a hash of it a few arguments deep, and one
    /// conversion that unfolds nothing with each type found before of the
    /// same shape.
    pub(crate) fn new_fact(&mut self, ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
        // A fact is read at the form its type computes to: `Says(k, n)` at
        // every depth is one `k == 3`.
        let forced = ctx.force(ty)?;
        let ty = &forced;
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        shape(ctx, ty, SHAPE_DEPTH, &mut hasher);
        let key = std::hash::Hasher::finish(&hasher);
        let found: Vec<Value<'r>> = self.facts.get(&key).cloned().unwrap_or_default();
        // Compared as they stand, with nothing unfolded: a fact missed here
        // is only read again.
        let at = lus_core::conv::ConvAt {
            depth: ctx.depth(),
            mode: lus_core::conv::ConvMode::Rigid,
            origin: lus_term::ids::Origin::CHECKER,
        };
        for one in &found {
            let (cx, levels) = ctx.core_mut();
            let same =
                lus_core::conv::convert(cx, levels, at, one, ty, &mut lus_core::conv::NoSolving)?;
            if same.is_equal() {
                return Ok(false);
            }
        }
        self.facts.entry(key).or_default().push(*ty);
        Ok(true)
    }

    /// How many records the path went through.
    pub(crate) fn depth(&self) -> usize {
        self.depth
    }

    /// Leaves the record [`Seen::enter`] went into.
    pub(crate) fn leave(&mut self, key: Option<u64>) {
        if let Some(key) = key
            && let Some(list) = self.types.get_mut(&key)
        {
            list.pop();
            if list.is_empty() {
                self.types.remove(&key);
            }
        }
        self.depth = self.depth.saturating_sub(1);
    }
}

/// How many arguments deep [`shape`] reads a type.
const SHAPE_DEPTH: u32 = 4;

/// Feeds the shape of a value to `hasher`: its head and, `depth` levels
/// down, its arguments, with no levels of a mention, as they stand. Two
/// values written alike have one shape; one that computes may have
/// another, which only costs a conversion missed and a walk that goes on.
fn shape<'r>(
    ctx: &Ctx<'_, 'r>,
    value: &Value<'r>,
    depth: u32,
    hasher: &mut std::collections::hash_map::DefaultHasher,
) {
    use std::hash::Hash;
    // The value is read as it stands, with nothing forced: forcing each
    // argument costs unfoldings on every record of every walk, and a type
    // written otherwise than one above it only costs a conversion missed.
    match *value {
        Value::TypeCon(id, args, _) => {
            1u8.hash(hasher);
            id.hash(hasher);
            shape_args(ctx, args.as_ref(), depth, hasher);
        }
        Value::Ctor(id, args, _) => {
            2u8.hash(hasher);
            id.hash(hasher);
            shape_args(ctx, args.as_ref(), depth, hasher);
        }
        Value::Nat(number) => {
            3u8.hash(hasher);
            number.hash(hasher);
        }
        Value::Integer(ty, bits) => {
            4u8.hash(hasher);
            ty.hash(hasher);
            bits.hash(hasher);
        }
        Value::Rigid(lus_core::value::Head::Var(level), spine) => {
            5u8.hash(hasher);
            level.hash(hasher);
            spine.len().hash(hasher);
        }
        Value::Rigid(lus_core::value::Head::Global(id, _), spine) => {
            6u8.hash(hasher);
            id.hash(hasher);
            spine.len().hash(hasher);
        }
        other => std::mem::discriminant(&other).hash(hasher),
    }
}

/// The shape of each argument, one level down.
fn shape_args<'r>(
    ctx: &Ctx<'_, 'r>,
    args: &[Value<'r>],
    depth: u32,
    hasher: &mut std::collections::hash_map::DefaultHasher,
) {
    std::hash::Hash::hash(&args.len(), hasher);
    let Some(below) = depth.checked_sub(1) else {
        return;
    };
    for arg in args {
        shape(ctx, arg, below, hasher);
    }
}

/// The field a path reaches: its number, its name and its type.
#[derive(Clone)]
pub struct Field<'r> {
    /// Its place in the record, which is what a `Proj` carries.
    pub number: u32,
    /// Its name.
    pub name: Name,
    /// Its type, under the projections of the fields before it.
    pub ty: Value<'r>,
    /// The mark written at the head of its type, when one was.
    pub written: Written,
}

/// Whether a path is the value that is wanted, or only the base of a longer
/// path. `v.f` is a use of that one field and of no other (`lang.md` 2.10),
/// so a field that holds a record with a rebind inside it is put together
/// again only when it is the value.
#[derive(Clone, Copy)]
enum Read<'a, 'r> {
    /// The path is the expression, with the type its place asks for when
    /// there is one: a tuple among the fields needs it (`lang.md` 2.13).
    Value(Option<&'a Value<'r>>),
    /// The path is the base of a longer one.
    Base,
}

/// `base.field`, where `base` is a value: the field of a tuple, or of a type
/// with one constructor.
pub fn infer_path<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    base: ExprId,
    field: Ident,
) -> Elab<'r, (TermId, Value<'r>)> {
    // `Type.name` is a constructor and no field (`lang.md` 2.3).
    let none = lus_syntax::ast::Range::EMPTY;
    if let Some(made) = names::type_constructor(ctx, expr, expr, none, None)? {
        return Ok(made);
    }
    read_path(ctx, expr, base, field, Read::Value(None))
}

/// The same against the type its place asks for. The type is not made equal to
/// what comes back here: the caller does that, as it does for any form with no
/// `check` rule of its own.
pub fn check_path<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    base: ExprId,
    field: Ident,
    expected: &Value<'r>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let none = lus_syntax::ast::Range::EMPTY;
    if let Some(made) = names::type_constructor(ctx, expr, expr, none, Some(expected))? {
        return Ok(made);
    }
    read_path(ctx, expr, base, field, Read::Value(Some(expected)))
}

/// One step of a written path: a field, or `.dereference`.
#[derive(Clone, Copy)]
pub enum Selector {
    /// `.name`.
    Field(Ident),
    /// `.dereference`, with the place of its text.
    Deref(Span),
}

/// The width of the word `dereference`, which the span of a step is cut to.
const DEREF_WIDTH: u32 = "dereference".len() as u32;

/// The place of the word `dereference` at the end of the expression `base.dereference`.
pub fn deref_span(whole: Span) -> Span {
    Span::new(
        whole.end.saturating_sub(DEREF_WIDTH).max(whole.start),
        whole.end,
    )
}

/// `base.dereference`. Memory has no rule in the checker yet, so no type has a
/// cell to point to and the step is read as a field of that name, which no
/// type has (`lang.md` 2.10).
pub fn infer_deref<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    base: ExprId,
) -> Elab<'r, (TermId, Value<'r>)> {
    let (base_term, base_ty) = path_base(ctx, base)?;
    let base_value = ctx.eval(base_term)?;
    let span = deref_span(ctx.ast().map_or(Span::empty(0), |ast| ast.expr_span(expr)));
    select(ctx, &base_ty, &base_value, Selector::Deref(span)).map(|found| (base_term, found.ty))
}

/// The field a step names, or LUS2011 when the type has none of that name.
pub(crate) fn select<'r>(
    ctx: &mut Ctx<'_, 'r>,
    base_ty: &Value<'r>,
    base: &Value<'r>,
    step: Selector,
) -> Elab<'r, Field<'r>> {
    match step {
        Selector::Field(field) => field_by_name(ctx, base_ty, base, field),
        Selector::Deref(span) => {
            let forced = ctx.force(base_ty)?;
            let names = field_names(ctx, &forced);
            Err(no_such_field_named(
                ctx,
                "dereference",
                span,
                base_ty,
                &names,
            ))
        }
    }
}

/// One step of a path, at the depth its caller reads it.
fn read_path<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    base: ExprId,
    field: Ident,
    how: Read<'_, 'r>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let (base_term, base_ty) = path_base(ctx, base)?;
    let base_value = ctx.eval(base_term)?;
    let origin = ctx.origin_of_expr(expr);
    let (base_term, base_ty, base_value) =
        through_some(ctx, origin, (base_term, base_ty, base_value), field)?;
    let found = field_by_name(ctx, &base_ty, &base_value, field)?;
    // Which proof shows a claim is no data: a field of a proof is read only
    // where its type is a claim (rule 4 of `lang.md` 1.3).
    if ctx.is_claim(&base_ty) && !ctx.is_claim(&found.ty) {
        return Err(data_from_a_proof(ctx, expr, &base_ty));
    }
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

/// On a some-type a path goes through to the value, and reaches a parameter
/// left out by its name (`lang.md` 2.3): the base of a step that names no
/// parameter left out is the value, and its type the type of the value. Any
/// other base is given back as it is. A name that is neither a parameter
/// left out nor a field of the value is LUS2011, with both lists.
fn through_some<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    (term, ty, value): (TermId, Value<'r>, Value<'r>),
    field: Ident,
) -> Elab<'r, (TermId, Value<'r>, Value<'r>)> {
    let Some(inner) = crate::some::inner(ctx, &ty, &value)? else {
        return Ok((term, ty, value));
    };
    let wanted = ctx.name(field.sym);
    let left_out = crate::some::left_out(ctx, &ty)?;
    if left_out.contains(&wanted) || inner.name == wanted {
        return Ok((term, ty, value));
    }
    let forced = ctx.force(&inner.ty)?;
    let stand_in = project(ctx.cx(), value, inner.number, inner.name)?;
    let has_it = fields_of(ctx, &forced, &stand_in)?
        .is_some_and(|fields| fields.iter().any(|one| one.name == wanted));
    if !has_it {
        let mut names: Vec<String> = left_out.iter().map(|name| ctx.text_of(*name)).collect();
        names.extend(field_names(ctx, &forced));
        return Err(no_such_field(ctx, field, &ty, &names));
    }
    let step = Field {
        number: inner.number,
        name: inner.name,
        ty: inner.ty,
        written: Written::None,
    };
    let term = projection(ctx, origin, term, &ty, &step)?;
    Ok((term, inner.ty, stand_in))
}

/// The scrutinee a constructor pattern takes apart: on a some-type it is
/// the value, which the pattern goes through to (`lang.md` 2.3). A tuple
/// pattern, a name and `_` take the scrutinee as it is.
pub(crate) fn value_of_some<'r>(
    ctx: &mut Ctx<'_, 'r>,
    subject: crate::matching::Subject<'r>,
    cases: &[crate::matching::Case],
) -> Elab<'r, crate::matching::Subject<'r>> {
    let by_constructor = cases.iter().any(|case| {
        let (pat, _) = crate::matching::without_as(ctx, case.pat);
        matches!(ctx.pat(pat), lus_syntax::ast::Pat::Ctor { .. })
    });
    if !by_constructor {
        return Ok(subject);
    }
    let value = ctx.eval(subject.term)?;
    let Some(inner) = crate::some::inner(ctx, &subject.ty, &value)? else {
        return Ok(subject);
    };
    let step = Field {
        number: inner.number,
        name: inner.name,
        ty: inner.ty,
        written: Written::None,
    };
    let term = projection(ctx, subject.origin, subject.term, &subject.ty, &step)?;
    Ok(crate::matching::Subject {
        term,
        ty: inner.ty,
        ..subject
    })
}

/// The base of a path, read as a path. A record whose fields moved stays the
/// variable it is here: putting it together again to read one field out of it
/// would be a use of every field (`lang.md` 2.10).
fn path_base<'r>(ctx: &mut Ctx<'_, 'r>, base: ExprId) -> Elab<'r, (TermId, Value<'r>)> {
    let origin = ctx.origin_of_expr(base);
    if let Expr::Name(name) = ctx.expr(base)
        && let Some(at) = ctx.lookup_local(name.sym)
        && let Some(local) = ctx.local(at)
        && local.kind.binds()
    {
        let ty = local.ty;
        // A local with an address is the content of its cell where it is
        // only mentioned (`lang.md` 2.10).
        if let Some(found) = crate::memory::name_read(ctx, origin, local.level)? {
            return Ok(found);
        }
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
    // The base of a path is not used whole: the path is a use of the one
    // field it reaches (`lang.md` 2.10).
    let used = ctx.token_uses_len();
    let made = infer(ctx, base)?;
    crate::tokens::not_used_whole(ctx, used, made.0);
    Ok(made)
}

/// Whether an expression names a module: a name bound to one, a path from a
/// root such as `std.array_list`, or a field of a module that is itself a module
/// (`lang.md` 2.9). A path on one is a name and no field, which `expr.rs`
/// settles.
fn names_a_module<'r>(ctx: &mut Ctx<'_, 'r>, base: ExprId) -> Elab<'r, bool> {
    Ok(names::module_of(ctx, base)?.is_some())
}

/// The field of that name, or LUS2011 with the fields the type does have.
pub(crate) fn field_by_name<'r>(
    ctx: &mut Ctx<'_, 'r>,
    base_ty: &Value<'r>,
    base: &Value<'r>,
    field: Ident,
) -> Elab<'r, Field<'r>> {
    // A proof of `Equal` at a tuple type, or between two claims, has the
    // fields of what it computes to (`lang.md` 1.5).
    let forced = match ctx.unfold_equality(base_ty)? {
        Some(computed) => ctx.force(&computed)?,
        None => ctx.force(base_ty)?,
    };
    let wanted = ctx.name(field.sym);
    let found = fields_of(ctx, &forced, base)?;
    if let Some(fields) = &found
        && let Some(one) = fields.iter().find(|it| it.name == wanted)
    {
        return Ok(one.clone());
    }
    let names = field_names(ctx, &forced);
    Err(no_such_field(ctx, field, base_ty, &names))
}

/// Every field a value of this type has, with the type each one stands at on
/// the projections of that value. `None` when the type takes no path at all.
pub(crate) fn fields_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    forced: &Value<'r>,
    base: &Value<'r>,
) -> Elab<'r, Option<Vec<Field<'r>>>> {
    match forced {
        Value::TupleTy(closure, _) => tuple_fields(ctx, closure, base).map(Some),
        Value::TypeCon(type_con, args, levels) => {
            record_fields(ctx, (*type_con, *levels), args, base)
        }
        _ => Ok(None),
    }
}

/// The fields of a tuple type. The type of each one stands under the
/// projections of the fields before it (`lang.md` 2.10).
fn tuple_fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    closure: &Closure<'r>,
    base: &Value<'r>,
) -> Elab<'r, Vec<Field<'r>>> {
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

/// The fields of a value whose type has exactly one constructor, visible here
/// (`lang.md` 2.10). `None` when the type is not one of those.
fn record_fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    type_con: (TypeConId, lus_core::value::Levels<'r>),
    args: &Args<'r>,
    base: &Value<'r>,
) -> Elab<'r, Option<Vec<Field<'r>>>> {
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
pub(crate) fn record_closure<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (type_con, levels): (TypeConId, lus_core::value::Levels<'r>),
    args: &Args<'r>,
) -> Elab<'r, Option<Closure<'r>>> {
    let Some(only) = the_one_constructor(ctx, type_con) else {
        return Ok(None);
    };
    // The value of a class is read by a `match` alone, whose result is one
    // for two related values (`lang.md` 2.6).
    if lus_core::quotient::is_quotient(ctx.cx().signature(), type_con) {
        return Ok(None);
    }
    let Some(decl) = ctx.cx().signature().ctor(only) else {
        return Ok(None);
    };
    // A constructor that refines an index takes a path too: its fields name
    // the parameters and never the indices, so the path reads the field and
    // not the equation of the index (`lang.md` 2.10).
    let fields = decl.own_fields;
    let Some(owner) = ctx.cx().signature().type_con(type_con) else {
        return Ok(None);
    };
    let params = ctx.cx().store().telescope_len(owner.own_params) as usize;
    if args.len() < params {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    // The fields of a constructor stand under the parameters of its type, and
    // the expected type carries those first, before its indices.
    // The fields, and the constructor, at the levels of the type (`lang.md`
    // 1.4).
    let env = lus_core::eval::former_env(ctx.cx(), type_con, levels)
        .extend(ctx.cx().region(), args.iter().take(params).cloned());
    let instance = lus_core::make::instance_at(ctx.cx_mut(), levels);
    let body = ctx.add(Term::Ctor(only, instance), Origin::CHECKER);
    Ok(Some(Closure {
        env,
        telescope: fields,
        body,
    }))
}

/// A telescope that stands on the projections of a value, read as the fields
/// of that value.
fn fields_from<'r>(open: &[OpenBinder<'r>]) -> Vec<Field<'r>> {
    open.iter()
        .enumerate()
        .map(|(at, binder)| Field {
            number: count(at),
            name: binder.name,
            ty: binder.ty,
            written: binder.written,
        })
        .collect()
}

/// One projection of the base for each field, which is what the type of a
/// later field stands on.
fn projections<'r>(
    ctx: &Ctx<'_, 'r>,
    base: &Value<'r>,
    names: impl ExactSizeIterator<Item = Name>,
) -> Elab<'r, Vec<Value<'r>>> {
    let mut values = Vec::with_capacity(names.len());
    for (at, name) in names.enumerate() {
        values.push(project(ctx.cx(), *base, count(at), name)?);
    }
    Ok(values)
}

/// The constructor of a type that has exactly one and that is visible in the
/// module being elaborated (`lang.md` 2.9 and 2.10).
pub(crate) fn the_one_constructor<'r>(ctx: &Ctx<'_, 'r>, type_con: TypeConId) -> Option<CtorId> {
    let decl = ctx.cx().signature().type_con(type_con)?;
    let [only] = decl.ctors[..] else {
        return None;
    };
    ctx.ctor_is_visible(type_con, only).then_some(only)
}

/// LUS2045 on a field of a proof whose type is no claim (rule 4 of
/// `lang.md` 1.3).
fn data_from_a_proof<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId, claim: &Value<'r>) -> ElabError<'r> {
    let names = ctx.names();
    let text = ctx.show(claim, &names);
    let loc = ctx.expr_loc(expr);
    ElabError::of(
        Diagnostic::new(
            codes::DATA_FROM_A_PROOF,
            loc,
            format!(
                "this reads data out of a proof of `{text}`: which proof shows a proposition is no data, so only a field that is a proposition is read; give the data a `ghost type` of its own"
            ),
        )
        .with_data("claim", Data::str(text)),
    )
}

/// The term of a path. The base of a `Proj` is always a path, so a base that
/// is anything else is bound by a `Let` with no surface name first, as a
/// a scrutinee is.
pub(crate) fn projection<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    base: TermId,
    base_ty: &Value<'r>,
    field: &Field<'r>,
) -> Elab<'r, TermId> {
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
        written: Written::None,
        value: base,
        body,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// Whether a term is a variable, a top-level name, or a path on one. It is
/// what resource checking counts a use at, so nothing that computes may stand
/// under a `Proj`.
fn is_path<'r>(ctx: &Ctx<'_, 'r>, term: TermId, depth: u32) -> bool {
    if depth >= MAX_PATH {
        return false;
    }
    match ctx.cx().store().term(term) {
        Some(Term::Var(_) | Term::Global(..)) => true,
        Some(Term::Proj(base, ..)) => is_path(ctx, base, depth.saturating_add(1)),
        _ => false,
    }
}

/// The names of the fields a value of this type has, when a path is allowed on
/// it at all. A type with two constructors has none to offer.
fn field_names<'r>(ctx: &mut Ctx<'_, 'r>, forced: &Value<'r>) -> Vec<String> {
    let telescope = match forced {
        Value::TupleTy(closure, _) => Some(closure.telescope),
        Value::TypeCon(type_con, ..) => the_one_constructor(ctx, *type_con)
            .and_then(|ctor| ctx.cx().signature().ctor(ctor))
            .map(|decl| decl.own_fields),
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

/// LUS2011: the type, and its fields when it has any, the closest first
/// (`lang.md` section 8).
pub(crate) fn no_such_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    field: Ident,
    ty: &Value<'r>,
    fields: &[String],
) -> ElabError<'r> {
    let text = ctx.text(field.sym).to_string();
    no_such_field_named(ctx, &text, field.span, ty, fields)
}

/// The same for a field given by its text and the place it is written at.
fn no_such_field_named<'r>(
    ctx: &mut Ctx<'_, 'r>,
    text: &str,
    span: Span,
    ty: &Value<'r>,
    fields: &[String],
) -> ElabError<'r> {
    let text = text.to_string();
    let loc = ctx.loc_of_span(span);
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
pub(crate) fn nearest_first(written: &str, fields: &[String]) -> Vec<String> {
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

/// The text of the path an expression is, for a message.
pub(crate) fn text_of<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> String {
    let mut parts = Vec::new();
    let mut at = expr;
    for _ in 0..MAX_PATH {
        match ctx.expr(at) {
            Expr::Name(name) => {
                parts.push(ctx.text(name.sym).to_string());
                break;
            }
            Expr::Path { base, field } => {
                parts.push(format!(".{}", ctx.text(field.sym)));
                at = base;
            }
            Expr::Deref(base) => {
                parts.push(".dereference".to_string());
                at = base;
            }
            Expr::Index { base, .. } => {
                parts.push("[..]".to_string());
                at = base;
            }
            _ => {
                parts.push("this".to_string());
                break;
            }
        }
    }
    parts.reverse();
    parts.concat()
}
