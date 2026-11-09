//! `type` definitions and constructors.
//!
//! A `type` expression makes three things: a `TypeConDecl` with the
//! parameters, the indices and the level; one `CtorDecl` for each constructor;
//! and the value of the expression, a `Lam` over the parameters that gives the
//! type former applied to them.
//!
//! The self name is a local that stands for a global with no body while the
//! constructors are read: a use of it has to be a term, and a global is the
//! only term that binds nothing. The global gets its body at the end, which is
//! the value of the expression, so a name of the type former is one name
//! wherever it stands.
//!
//! Which of the declared parameters are parameters and which are indices is
//! read off the text of the results, before any constructor is elaborated. It
//! has to be: the core keeps the fields of a constructor under the parameters
//! of its type and not under its indices, so a constructor cannot be read
//! before the two are told apart.

use std::cell::Cell;
use std::collections::BTreeSet;

use lus_core::class::Class4;
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::{Env, Head, Value};
use lus_core::zonk::{has_unsolved_meta, zonk};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{Arg, Ast, Binder as AstBinder, CtorDecl as AstCtor, Expr, ExprId, Ident};
use lus_syntax::ast::{NodeId, Range, Stmt, TypeDefData, TypeDefId};
use lus_syntax::intern::Symbol;
use lus_term::error::CoreError;
use lus_term::ids::{Class, CtorId, GlobalId, LevelId, Lvl, Mark, MetaId, Name, Origin};
use lus_term::ids::{TelescopeId, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::signature::{CtorDecl, GlobalDecl, GlobalKind, TypeConDecl, Visible};
use lus_term::term::{Binder, PiClass, Role, SortClass, Term, Unfold, Written};

use crate::call::{Binders, match_constructor};
use crate::ctx::{CtorInfo, Ctx, Position, SelfFunction, TypeInfo};
use crate::error::{Elab, ElabError};
use crate::expr::infer;
use crate::function::{elab_binder, elab_binder_waiting, plain_prefix_error};
use crate::items::ItemRef;
use crate::roles::{self, Callee, Entry};
use crate::top::{self, Builtin};

/// One parameter of a `type`, kept so that the walk can bring it back into
/// scope behind the self name.
struct Param<'r> {
    /// Its name as the source wrote it.
    sym: Option<Symbol>,
    /// Its name, for printing.
    name: Name,
    /// Its type, under the parameters before it.
    ty: Value<'r>,
    /// Its mark.
    mark: Mark,
    /// Its de Bruijn level, which is the same every time it is pushed.
    level: Lvl,
}

/// One constructor, elaborated but not yet in the signature.
struct Made<'r> {
    /// Its name as the source wrote it.
    sym: Symbol,
    /// Its name, for printing.
    name: Name,
    /// True when the source wrote `public` in front of it.
    is_pub: bool,
    /// Its fields, under the parameters of the type.
    fields: TelescopeId,
    /// How many fields it has.
    field_count: u32,
    /// The arguments of its result, one for each declared parameter, under the
    /// parameters of the type and the fields of the constructor.
    args: Vec<TermId>,
    /// Where the default of each field is written, when it has one.
    defaults: Vec<Option<Loc>>,
    /// The first error a default of a field gave, which waits for the roles
    /// (`lang.md` 2.3).
    pending: Option<ElabError<'r>>,
}

/// `type Self(params) { constructors }`: the type former, its constructors, and the
/// `Lam` over the parameters that the expression stands for.
pub fn infer_type_def<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    id: TypeDefId,
) -> Elab<'r, (TermId, Value<'r>)> {
    infer_type_def_of_class(ctx, expr, id, None)
}

/// The class written before `type`: `ghost`, `linear`, `tracked` or `free`, or `proposition`,
/// which is `ghost` and makes the type a claim (`lang.md` 1.1, 2.4).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stated {
    /// The class the type declares.
    pub class: Class,
    /// True for `proposition type`.
    pub claim: bool,
}

/// The same, with the class written before `type`, which the type declares
/// (`lang.md` 2.4). `expr` is the whole expression, the mark included, which
/// is what a top-level definition's value is.
pub fn infer_type_def_of_class<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    id: TypeDefId,
    class: Option<Stated>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let Some(data) = ctx.ast().and_then(|ast| ast.type_def(id)).copied() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let outer = ctx.locals_len();
    // Everything a `type` holds is a type, so all of it stands in an erased
    // position (`lang.md` 2.3).
    let was = ctx.set_position(Position::Erased);
    let made = with_what_holes_read(ctx, (expr, id), &data, outer, class);
    ctx.set_position(was);
    ctx.truncate_locals(outer);
    made
}

/// What one reading of a `type` made: the former, or the locals of the scope
/// that the solutions of its holes read and that are no parameter of it yet.
enum Former<'r> {
    Done(TermId, Value<'r>),
    Reads(Vec<Lvl>),
}

/// How a reading of a `type` takes the names of the scope it mentions.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Taken {
    /// As parameters of the former: the reading that makes it.
    Closed,
    /// Each parameter defined as the name it stands for. Its holes are then
    /// decided with the hypotheses of the scope about those names, and their
    /// solutions say which other locals the former has to take.
    Open,
}

/// A `type` read with what its holes read among its parameters.
///
/// A hole of a `type` in a block is decided at the end of the `type`, and
/// each local of the scope that its solution reads is a parameter too
/// (`lang.md` 2.4). A parameter stands for a name of the scope, and a fact
/// of the scope speaks of the name: so where the first reading leaves a hole
/// that fails or reads the scope, the `type` is read with each parameter
/// defined as its name, and its holes say there what they read. The former
/// is then made again with those as parameters, from where it began.
fn with_what_holes_read<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (expr, id): (ExprId, TypeDefId),
    data: &TypeDefData,
    outer: usize,
    class: Option<Stated>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let mut extra: Vec<Lvl> = Vec::new();
    let mut opened = false;
    loop {
        let checkpoint = ctx.checkpoint();
        let made = type_def(ctx, (expr, id), data, outer, class, (&extra, Taken::Closed));
        let reads = match made {
            Ok(Former::Done(term, value)) => return Ok((term, value)),
            Ok(Former::Reads(more)) => more,
            Err(ElabError::Hole(_)) if !opened && outer > 0 => Vec::new(),
            Err(error) => return Err(error),
        };
        ctx.rewind(checkpoint);
        let mut more = reads;
        if !opened {
            opened = true;
            let read = ctx
                .probe(|ctx| type_def(ctx, (expr, id), data, outer, class, (&extra, Taken::Open)));
            if let Ok(Former::Reads(found)) = read {
                more.extend(found);
            }
        }
        let before = extra.len();
        for level in more {
            if !extra.contains(&level) {
                extra.push(level);
            }
        }
        if extra.len() == before {
            // Nothing new to take: the reading as it is gives its own error.
            let made = type_def(ctx, (expr, id), data, outer, class, (&extra, Taken::Closed))?;
            return match made {
                Former::Done(term, value) => Ok((term, value)),
                Former::Reads(_) => Err(escaped()),
            };
        }
    }
}

/// The walk for a type definition, with the locals of the caller already noted.
fn type_def<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (expr, id): (ExprId, TypeDefId),
    data: &TypeDefData,
    outer: usize,
    class: Option<Stated>,
    (extra, taken): (&[Lvl], Taken),
) -> Elab<'r, Former<'r>> {
    let origin = ctx.origin_of_expr(expr);
    let level = ctx.fresh_level();
    let base = ctx.depth();
    let first_site = ctx.hole_sites().len();
    // The names of the scope the `type` mentions are parameters of its
    // former, before the declared ones (`lang.md` 2.4).
    let captured = captured(ctx, expr, outer, extra)?;
    let (binders, params) = parameters(ctx, data, &captured, taken)?;
    // Every value parameter of a type former is erased there, whatever the
    // class of its type (`lang.md` 2.3): one of a type known to be used once
    // is held at `ghost` in the type of the former, so the former takes nothing
    // that is counted and is no action (rule 6 of 1.3).
    let mut held = binders.clone();
    for (binder, param) in held.iter_mut().zip(&params) {
        let once = match binder.written {
            Written::Ghost => false,
            Written::Once | Written::Tracked => true,
            Written::None => roles::known_once(ctx, &param.ty)?,
        };
        if once {
            binder.written = Written::Ghost;
        }
    }
    let all = ctx.cx_mut().store_mut().add_telescope(&held);

    // The type of the self name is closed, so the parameters go away while it
    // is read, and come back behind the self name: a parameter of that name
    // hides it, as it does in a function.
    ctx.truncate_locals(outer);
    let sort = ctx.add(Term::Sort(level, SortClass::Any), origin);
    let self_ty = if binders.is_empty() {
        sort
    } else {
        ctx.add(Term::Pi(all, sort, PiClass::Computed), origin)
    };
    let self_value = ctx.eval(self_ty)?;

    let item = definition_item(ctx, expr);
    let name = type_name(ctx, data, item, id);
    let made = type_body(
        ctx,
        (expr, origin, item, name),
        data,
        (&binders, &params, &held, all),
        (sort, self_ty, &self_value, level),
        (outer, base, &captured),
        (class, first_site, taken),
    );
    // A `type` declares its type with its parameters, so one that failed
    // after them keeps that type, with no body and no constructor, and what
    // mentions it is still checked (`lang.md` section 8).
    if made.is_err()
        && let Some(item) = item
        && ctx.global_of_item(item).is_none()
    {
        let global = ctx.declare_item(item, name, self_ty, GlobalKind::Def)?;
        ctx.set_definition_global(global);
    }
    made
}

/// The rest of a `type` once its parameters are read: its constructors, the
/// former with them, and the value of the expression.
#[allow(clippy::too_many_arguments)]
fn type_body<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (expr, origin, item, name): (ExprId, Origin, Option<ItemRef>, Name),
    data: &TypeDefData,
    (binders, params, held, all): (&[Binder], &[Param<'r>], &[Binder], TelescopeId),
    (sort, self_ty, self_value, level): (TermId, TermId, &Value<'r>, LevelId),
    (outer, base, captured): (usize, Lvl, &[Captured<'r>]),
    (class, first_site, taken): (Option<Stated>, usize, Taken),
) -> Elab<'r, Former<'r>> {
    let count = u32::try_from(captured.len()).unwrap_or(u32::MAX);
    // A `type` that names itself, by `Self` or by its label, has a self name
    // (`lang.md` 2.1).
    let names_itself =
        data.label.is_some() || ctx.ast().is_some_and(|ast| mentions_self_type(ast, data));
    let global = if names_itself {
        let global = self_global(ctx, item, name, self_ty)?;
        let text = match data.label {
            Some(label) => ctx.name(label.sym),
            None => ctx.no_name(),
        };
        // With names of the scope among its parameters, the self name is the
        // former applied to them, and its type takes the declared ones
        // (`lang.md` 2.4).
        let ty = match count {
            0 => *self_value,
            _ => {
                let scope: Vec<Value> = (0..count)
                    .map(|at| Value::var(Lvl(base.0.saturating_add(at))))
                    .collect();
                declared_type(ctx, held, sort, &scope, origin)?
            }
        };
        ctx.push_self_function(
            data.label.map(|label| label.sym),
            text,
            ty,
            SelfFunction::Type(global, base, count),
        );
        Some(global)
    } else {
        // A definition declared ahead, `T: linear Type;`, names itself by that
        // global: a field that mentions `T` is the recursive occurrence, and
        // the global gets its body here, before the class is read through it.
        item.and_then(|_| ctx.definition().and_then(|definition| definition.global))
    };
    // Which of the declared parameters stay parameters, and which are indices
    // Only the parameters are in scope in a constructor, because
    // that is the context the core keeps its fields under, so the answer comes
    // before any constructor is read.
    let kept = parameter_count(ctx, data, params, binders);
    for (at, param) in params.iter().take(kept).enumerate() {
        match captured.get(at) {
            Some(one) if taken == Taken::Open => {
                ctx.push_defined(param.sym, param.name, param.ty, Value::var(one.level));
            }
            _ => {
                ctx.push_bound(param.sym, param.name, param.ty, Some(param.mark));
            }
        }
    }
    let type_con = declare(ctx, binders, kept, level, name, class);
    let kept_params = params.get(..kept).unwrap_or(params);

    let written = match ctx.ast() {
        Some(ast) => ast.ctors(data.ctors).to_vec(),
        None => Vec::new(),
    };
    // A parameter left out is reached by its name, as a field is, so the two
    // never share one (`lang.md` 2.4).
    for ctor in &written {
        for field in ctx.binders(ctor.fields) {
            let field_name = ctx.name(field.name.sym);
            let mut declared = binders.iter().skip(captured.len());
            if declared.any(|param| param.name == field_name) {
                return Err(shares_a_name(ctx, name, ctor, field.name));
            }
        }
    }
    // Read over its parameters, the `type` names no local they stand for.
    let stood_for = match taken {
        Taken::Closed => captured.iter().map(|one| one.level).collect(),
        Taken::Open => Vec::new(),
    };
    let was = ctx.stand_for(stood_for);
    let claim = class.is_some_and(|stated| stated.claim);
    let read = constructors_and_holes(
        ctx,
        &written,
        (kept_params, binders, global, level),
        (base, first_site, claim),
    );
    ctx.stand_for(was);
    let mut made = read?;
    if base.0 > 0 {
        // An unknown is a function of every name in scope, those around the
        // `type` among them, and only its solution says which it reads. So
        // what the checker solved goes in before the constructors are kept
        // under the parameters alone (`lang.md` 2.4).
        let depth = ctx.depth();
        for ctor in &mut made {
            let fields = ctx.add(Term::Pi(ctor.fields, sort, PiClass::Computed), origin);
            let fields = zonk(ctx.cx_mut(), depth, fields)?;
            if let Some(Term::Pi(telescope, _, _)) = ctx.cx().store().term(fields) {
                ctor.fields = telescope;
            }
            let inner = Lvl(depth.0.saturating_add(ctor.field_count));
            for arg in &mut ctor.args {
                *arg = zonk(ctx.cx_mut(), inner, *arg)?;
            }
        }
        let reads = read_outside(ctx, (self_ty, sort), &made, (base, captured))?;
        if !reads.is_empty() || taken == Taken::Open {
            return Ok(Former::Reads(reads));
        }
        escaping(ctx, self_ty, sort, &made, kept)?;
    }

    let is_pub = item.is_some_and(|item| item_is_pub(ctx, item));
    let ctors = add_constructors(ctx, type_con, &made, (kept, is_pub))?;
    // Which constructors may meet is decided once, here, by the unification
    // of their results, and kept with the type (`lang.md` 3.3).
    // The question is the declaration's own, so the level edges a comparison
    // of sorts records go to a graph of their own: what is checked is the
    // trace, and the kernel checks it.
    let base = ctx.depth();
    let mut levels = lus_core::level::LevelGraph::new();
    let tags = lus_core::index_unify::pair_traces(ctx.cx_mut(), &mut levels, base, type_con)?;
    ctx.cx_mut()
        .signature_mut()
        .set_type_con_tags(type_con, tags)?;
    tagged(ctx, item, type_con, kept)?;
    let body = value_of(ctx, type_con, all, binders, origin)?;
    // The self name is a global, and the class of a field that names it is
    // read through its body, so the body is set before the roles of the
    // constructors are. `top.rs` keeps it for a top-level definition.
    if let Some(global) = global {
        // The body stands where the `type` does, at `base`, as its type does:
        // the parameters in scope here are not its own. An unknown in the
        // type of a parameter reads the levels of the scope it was made in
        // (`lang.md` 2.3), so a zonk at another depth writes its solution
        // with variables that point past the binders of the body.
        let written = zonk(ctx.cx_mut(), base, body)?;
        ctx.cx_mut()
            .signature_mut()
            .set_global_body(global, written)?;
    }
    ctx.truncate_locals(outer);
    declared_class(ctx, expr, type_con, class)?;
    let defaults: Vec<Vec<Option<Loc>>> = made.iter().map(|one| one.defaults.clone()).collect();
    roles::constructor_roles(ctx, type_con, &defaults)?;
    // A default that failed is reported once no field's role is the error
    // first.
    if let Some(error) = made.into_iter().find_map(|one| one.pending) {
        return Err(error);
    }
    let module = ctx.module();
    builtins(ctx, type_con, &ctors)?;
    ctx.declare_type(
        type_con,
        item,
        TypeInfo {
            module,
            is_pub,
            ctors,
        },
    );
    if captured.is_empty() {
        return Ok(Former::Done(body, *self_value));
    }
    let (term, value) = applied_to_scope(ctx, type_con, held, sort, captured, origin)?;
    Ok(Former::Done(term, value))
}

/// Gives the former the width of its tag that `#[tagged(W)]` before its
/// definition fixes (`lang.md` 2.2, 5), once its constructors are in. The
/// names phase read the rest of the attribute; whether two constructors
/// have result types that unify needs them elaborated, so it is read here,
/// with the parameters as variables: an equation left open counts as "may
/// unify" (`lang.md` 3.3). A `type` that needs no tag is LUS1015.
fn tagged<'r>(
    ctx: &mut Ctx<'_, 'r>,
    item: Option<ItemRef>,
    type_con: TypeConId,
    kept: usize,
) -> Elab<'r, ()> {
    let Some(item) = item else {
        return Ok(());
    };
    let session = ctx.session();
    let (Some(entry), Some(module), Some(ast)) = (
        session.items(item.module).get(item.index as usize),
        session.module(item.module),
        ctx.ast(),
    ) else {
        return Ok(());
    };
    // The frame of an async function keeps its tag apart, at the smallest
    // width that holds its stops: the step reads the tag through the shell
    // of the frame where a stop's mail is lent (`lang.md` 2.5, 2.10).
    let frame = lus_syntax::ast::MachinePart::Frame.suffix();
    if session.interner.get(entry.name.sym).ends_with(&frame) && ctx.lowered().is_some() {
        let count = ctx
            .cx()
            .signature()
            .type_con(type_con)
            .map_or(0, |decl| decl.ctors.len());
        let depth = Lvl(u32::try_from(kept).unwrap_or(u32::MAX));
        let params: Vec<Value> = (0..depth.0).map(|at| Value::var(Lvl(at))).collect();
        let lookup = |_: Lvl| None;
        let seen = lus_core::class::Locals::Lookup(depth, &lookup);
        if lus_core::class::needs_tag(ctx.cx(), seen, type_con, &params)? {
            ctx.cx_mut()
                .signature_mut()
                .set_type_con_tagged(type_con, lus_core::layout::smallest_tag(count))?;
        }
        return Ok(());
    }
    let (asked, misfits) =
        crate::items::read_attributes(session, ast, module.file, entry.definition);
    let Some((width, span)) = asked.tagged.filter(|_| misfits.is_empty()) else {
        return Ok(());
    };
    let depth = Lvl(u32::try_from(kept).unwrap_or(u32::MAX));
    let params: Vec<Value> = (0..depth.0).map(|at| Value::var(Lvl(at))).collect();
    let lookup = |_: Lvl| None;
    let seen = lus_core::class::Locals::Lookup(depth, &lookup);
    if !lus_core::class::needs_tag(ctx.cx(), seen, type_con, &params)? {
        let place = "a `type` no two of whose constructors have result types that unify";
        return Err(ElabError::Plain(Box::new(
            Diagnostic::new(
                codes::ATTRIBUTE_DOES_NOT_FIT,
                ctx.loc_of_span(span),
                format!(
                    "`tagged` stands only before the definition of a `type` that needs a tag, and this is {place}, which needs none"
                ),
            )
            .with_data("attribute", Data::str("tagged"))
            .with_data("why", Data::str(format!("it stands before {place}"))),
        )));
    }
    ctx.cx_mut()
        .signature_mut()
        .set_type_con_tagged(type_con, width)?;
    Ok(())
}

/// LUS2037: a field of a constructor has the name of a parameter of its
/// `type` (`lang.md` 2.4).
fn shares_a_name<'r>(
    ctx: &mut Ctx<'_, 'r>,
    owner: Name,
    ctor: &AstCtor,
    field: Ident,
) -> ElabError<'r> {
    let text = ctx.text(field.sym).to_string();
    let owner = ctx.text_of(owner);
    let ctor = ctx.text(ctor.name.sym).to_string();
    let loc = ctx.loc_of_span(field.span);
    ElabError::of(
        Diagnostic::new(
            codes::PARAMETER_AND_FIELD_SHARE_A_NAME,
            loc,
            format!(
                "`{text}` is a parameter of `{owner}` and a field of `.{ctor}`: a parameter left out is reached by its name, as a field is, so rename one of them"
            ),
        )
        .with_data("type", Data::str(owner))
        .with_data("parameter", Data::str(text.clone()))
        .with_data("field", Data::str(format!(".{ctor}.{text}"))),
    )
}

/// The parameters of a `type`, each a type at a level of its own. The level
/// of the type is at least the level of every field of its constructors and
/// does not count its parameters (`lang.md` 1.4), so nothing here makes an
/// edge. A `type` is an erased callee, so a parameter that a later one
/// mentions where unification finds it is implicit, and any may have a
/// default (`lang.md` 2.3 and 2.4).
fn parameters<'r>(
    ctx: &mut Ctx<'_, 'r>,
    data: &TypeDefData,
    captured: &[Captured<'r>],
    taken: Taken,
) -> Elab<'r, (Vec<Binder>, Vec<Param<'r>>)> {
    let written = ctx.binders(data.params);
    let size = written.len().saturating_add(captured.len());
    let mut binders = Vec::with_capacity(size);
    let mut entries: Vec<Entry> = Vec::with_capacity(size);
    let mut params = Vec::with_capacity(size);
    // A name of the scope is an erased parameter, of its type written over
    // the parameters before it in place of the names they stand for.
    let base = ctx.depth();
    for (at, one) in captured.iter().enumerate() {
        let ty = over_parameters(ctx, &one.ty, captured.get(..at).unwrap_or(&[]), base)?;
        let term = ctx.quote(&ty)?;
        let level = match taken {
            Taken::Closed => ctx.push_bound(one.sym, one.name, ty, Some(Mark::Erased)),
            Taken::Open => ctx.push_defined(one.sym, one.name, ty, Value::var(one.level)),
        };
        params.push(Param {
            sym: one.sym,
            name: one.name,
            ty,
            mark: Mark::Erased,
            level,
        });
        binders.push(Binder::new(one.name, term, Written::Ghost, false));
        entries.push(Entry {
            class: Class4::Zero,
            default_at: None,
            ty,
        });
    }
    for binder in &written {
        let made = elab_binder(ctx, binder, None)?;
        let mark = made.mark();
        let name = made.binder.name;
        let level = ctx.push_bound(Some(binder.name.sym), name, made.value, Some(mark));
        params.push(Param {
            sym: Some(binder.name.sym),
            name,
            ty: made.value,
            mark,
            level,
        });
        binders.push(made.binder);
        entries.push(made.entry);
    }
    roles::assign(ctx, Callee::Erased, &mut binders, &entries)?;
    // No call writes a name of the scope: a constructor takes it from the
    // type its place asks for (`lang.md` 2.4).
    for binder in binders.iter_mut().take(captured.len()) {
        binder.role = Role::Implicit;
    }
    Ok((binders, params))
}

/// One constructor: its fields with the parameters in scope, and the arguments
/// of its result.
fn constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ctor: &AstCtor,
    params: &[Param<'r>],
    declared: &[Binder],
    (global, level, claim): (Option<GlobalId>, LevelId, bool),
) -> Elab<'r, Made<'r>> {
    let written = ctx.binders(ctor.fields);
    let mut field_types: Vec<Value<'r>> = Vec::with_capacity(written.len());
    let outer = ctx.locals_len();
    let mut fields = Vec::with_capacity(written.len());
    let mut defaults = Vec::with_capacity(written.len());
    let mut pending = None;
    for binder in &written {
        // The level of a type is at least the level of every field
        // (`lang.md` 1.4).
        let mut made = elab_binder_waiting(ctx, binder, Some(level))?;
        pending = pending.or(made.pending.take());
        let mark = made.mark();
        let ty = made.value;
        // A field holds no mask and no open invariant (`lang.md` 4.8).
        let types: Vec<Value> = ctx
            .locals()
            .iter()
            .filter(|local| local.kind.binds())
            .map(|local| local.ty)
            .collect();
        let names = ctx.names().to_vec();
        let loc = ctx.expr_loc(binder.ty);
        top::never_stored(ctx, (&types, &names), &ty, loc, "a field of a `type`")?;
        ctx.push_bound(
            Some(binder.name.sym),
            made.binder.name,
            made.value,
            Some(mark),
        );
        field_types.push(made.value);
        // The roles wait for the class of the type, which its constructors
        // make (`lang.md` 2.4).
        defaults.push(made.entry.default_at);
        fields.push(made.binder);
    }
    let field_count = u32::try_from(fields.len()).unwrap_or(u32::MAX);
    let telescope = ctx.cx_mut().store_mut().add_telescope(&fields);
    let args = result(ctx, ctor, params, declared, global)?;
    if claim {
        let made = proposition_fields(ctx, (ctor, global), (&written, &field_types), &args);
        if let Err(error) = made {
            ctx.truncate_locals(outer);
            return Err(error);
        }
    }
    ctx.truncate_locals(outer);
    let name = ctx.name(ctor.name.sym);
    Ok(Made {
        sym: ctor.name.sym,
        name,
        is_pub: ctor.is_pub,
        fields: telescope,
        field_count,
        args,
        defaults,
        pending,
    })
}

/// LUS2047 for a field of a constructor of a `proposition type` that is none
/// of what such a field may be (`lang.md` 2.4, 3.8): a proposition; a value
/// the result's indices fix, written there as the field itself or under
/// constructors alone; or of a type that is objective, judged with the
/// parameters open and the facts `Objective` among them. So every proof of
/// a proposition is objective by its sort: what one thread holds of it, any
/// other holds as it is. The fields stand in scope, the last innermost, and
/// `args` stand under them.
///
/// # Cost
///
/// For each field, one [`Ctx::is_claim`], then a walk of the result's
/// arguments through their constructors, then one
/// [`lus_core::objective::objective`] with the facts in scope read once.
fn proposition_fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (ctor, global): (&AstCtor, Option<GlobalId>),
    (written, types): (&[AstBinder], &[Value<'r>]),
    args: &[TermId],
) -> Elab<'r, ()> {
    let count = u32::try_from(types.len()).unwrap_or(u32::MAX);
    let mut known: Option<Vec<Value<'r>>> = None;
    for (at, (binder, ty)) in (0u32..).zip(written.iter().zip(types)) {
        // `Self(..)` is the proposition being declared: it has no body yet,
        // so nothing reads it as a claim, and it is one by its declaration
        // (`lang.md` 2.4).
        if ctx.is_claim(ty) || is_self(ctx, ty, global)? {
            continue;
        }
        let ix = count.saturating_sub(at).saturating_sub(1);
        if args.iter().any(|arg| fixed_by_indices(ctx, *arg, ix, 0)) {
            continue;
        }
        let scope = ctx.types_in_scope();
        let builtins = *ctx.cx().signature().builtins();
        let objective = builtins.global(Known::PreludeObjective);
        let facts = match &known {
            Some(facts) => facts.clone(),
            None => {
                let mut facts = Vec::new();
                for one in scope.iter() {
                    if lus_core::check::nosize::is_fact_of(ctx.cx(), objective, one, 0)? {
                        facts.push(*one);
                    }
                }
                known.insert(facts).clone()
            }
        };
        let judged = {
            let (cx, levels) = ctx.core_mut();
            let locals = lus_core::class::Locals::Types(&scope);
            lus_core::objective::objective(cx, levels, locals, ty, &facts)?
        };
        let part = match judged {
            lus_core::objective::Objective::Yes => continue,
            lus_core::objective::Objective::No(part)
            | lus_core::objective::Objective::Open(part) => part,
        };
        let names = ctx.names();
        let shown = ctx.show(ty, &names);
        let part = ctx.show_under(&part.ty, &names, &part.under);
        let field = ctx.text(binder.name.sym).to_string();
        let made = ctx.text(ctor.name.sym).to_string();
        let loc = ctx.expr_loc(binder.ty);
        let fix = "declare the type `ghost type`; for a field of a type parameter `T`, write the parameter `objective: Objective(T) = _`; or state the fact about the view value and carry the `In(v)` beside it";
        return Err(ElabError::of(
            Diagnostic::new(
                codes::FIELD_OF_A_PROPOSITION_NOT_OBJECTIVE,
                loc,
                format!(
                    "the field `{field}` of `.{made}` is a `{shown}`, which is no proposition, is not fixed by the result, and is not objective at `{part}`: {fix}"
                ),
            )
            .with_data("constructor", Data::str(made))
            .with_data("field", Data::str(field))
            .with_data("type", Data::str(shown))
            .with_data("part", Data::str(part))
            .with_data("fix", Data::str(fix)),
        ));
    }
    Ok(())
}

/// Whether a type is the `type` being declared, applied: its `Self`, which
/// stands for the global that has no body yet.
fn is_self<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>, global: Option<GlobalId>) -> Elab<'r, bool> {
    let head = match ctx.force(ty)? {
        Value::Rigid(lus_core::value::Head::Global(head, ..), _)
        | Value::Unfold(lus_core::value::UnfoldHead::Global(head, ..), _, _) => Some(head),
        _ => None,
    };
    Ok(head.is_some() && head == global)
}

/// Whether an argument of a constructor's result fixes the field at index
/// `ix`: it is that field, or a constructor applied to arguments one of
/// which fixes it.
fn fixed_by_indices<'r>(ctx: &Ctx<'_, 'r>, arg: TermId, ix: u32, rec: u32) -> bool {
    if rec >= lus_term::error::MAX_DEPTH {
        return false;
    }
    let store = ctx.cx().store();
    match store.term(arg) {
        Some(Term::Var(found)) => found.0 == ix,
        Some(Term::App(head, given)) if matches!(store.term(head), Some(Term::Ctor(..))) => store
            .terms(given)
            .iter()
            .any(|one| fixed_by_indices(ctx, *one, ix, rec.saturating_add(1))),
        _ => false,
    }
}

/// The arguments of the result of a constructor. A result that is written is
/// checked to be the self name applied to as many arguments as the type has
/// parameters; the call itself reports a wrong count (LUS2008). A result that
/// is not written is the self name applied to the parameters.
fn result<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ctor: &AstCtor,
    params: &[Param<'r>],
    declared: &[Binder],
    global: Option<GlobalId>,
) -> Elab<'r, Vec<TermId>> {
    let Some(written) = ctor.ty else {
        if declared.len() != params.len() {
            // Some place of the type is an index, and only a written result
            // says what this constructor puts there.
            let loc = ctx.loc_of_span(ctor.span);
            return Err(ElabError::cannot_infer(
                loc,
                "a constructor of a type that has indices writes its result type",
            ));
        }
        let origin = ctx.origin_of_span(ctor.span);
        let depth = ctx.depth();
        let mut args = Vec::with_capacity(params.len());
        for param in params {
            let Some(ix) = param.level.to_index(depth) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            args.push(ctx.add(Term::Var(ix), origin));
        }
        return Ok(args);
    };
    let (term, _) = infer(ctx, written)?;
    let store = ctx.cx().store();
    let (head, args) = match store.term(term) {
        Some(Term::App(fun, range)) => (store.term(fun), store.terms(range).to_vec()),
        other => (other, Vec::new()),
    };
    // The self name of a `type` over names of its scope is its former
    // applied to them already (`lang.md` 2.4).
    let (head, args) = match head {
        Some(Term::App(fun, range)) => {
            let mut all = store.terms(range).to_vec();
            all.extend(args);
            (store.term(fun), all)
        }
        other => (other, args),
    };
    let ours =
        matches!((head, global), (Some(Term::Global(head, ..)), Some(global)) if head == global);
    if !ours {
        return Err(not_the_type(ctx, written, term));
    }
    if args.len() != declared.len() {
        // A call of the self name was matched against its parameters already;
        // what is left is the self name written bare where it takes some.
        return Err(wrong_count(ctx, written, declared, args.len()));
    }
    // A parameter is the same variable in every result (`lang.md` 2.4): one
    // the result leaves out is that variable, and one the checker would
    // infer as something else is an index the result writes.
    for (param, arg) in params.iter().zip(&args) {
        let value = ctx.eval(*arg)?;
        // Another variable, a field of the constructor or a local, or a
        // constructor, is another value: the place is an index. A hole the
        // checker decides later is left to its decision.
        let other = match ctx.force(&value)? {
            Value::Rigid(Head::Var(level), _) => level != param.level,
            Value::Ctor(..) | Value::Nat(_) | Value::Integer(..) => true,
            _ => false,
        };
        if other {
            let found = ctx.force(&value)?;
            let found = ctx.quote(&found)?;
            return Err(not_the_parameter(ctx, written, param, found));
        }
    }
    Ok(args)
}

/// A result that gives a parameter of the type another value: it is an
/// index, which the result writes (`lang.md` 2.4).
fn not_the_parameter<'r>(
    ctx: &mut Ctx<'_, 'r>,
    written: ExprId,
    param: &Param<'r>,
    arg: TermId,
) -> ElabError<'r> {
    let names = ctx.names();
    let found = ctx.print(arg, &names);
    let name = ctx.text_of(param.name);
    let loc = ctx.expr_loc(written);
    ElabError::of(
        Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            format!(
                "`{name}` is a parameter, the same variable in every result, and this \
                 result gives `{found}`: write `{name} = {found}` to make it an index"
            ),
        )
        .with_data("expected", Data::str(name))
        .with_data("found", Data::str(found)),
    )
}

/// How many of the declared parameters stay parameters: parameter `i` stays
/// one when `i` is zero or parameter `i - 1` stayed one, and every constructor
/// gives back the variable of parameter `i` at that place.
///
/// The test is on the text of the results, as the test for implicit
/// binders is. It has to be: the fields of a constructor are kept under the
/// parameters of the type and not under its indices, so which is which is
/// known before a single field is read.
///
/// The result is a call of the type, so its arguments follow the roles of the
/// parameters (`lang.md` 2.3): an implicit parameter left out is found, and
/// found from the others it is that parameter; one written is written by
/// name.
fn parameter_count<'r>(
    ctx: &Ctx<'_, 'r>,
    data: &TypeDefData,
    params: &[Param<'r>],
    binders: &[Binder],
) -> usize {
    let Some(ast) = ctx.ast() else {
        return 0;
    };
    let name = data.label.map(|name| name.sym);
    let mut kept = params.len();
    for ctor in ast.ctors(data.ctors) {
        if kept == 0 {
            break;
        }
        let Some(result) = ctor.ty else {
            // No result written: it is the type applied to its parameters, so
            // this constructor gives every one of them back.
            continue;
        };
        let (head, args) = match *ast.expr(result) {
            Expr::Call { head, args } => (*ast.expr(head), ast.args(args)),
            other => (other, &[] as &[Arg]),
        };
        let names_the_type = match head {
            Expr::Name(found) => Some(found.sym) == name,
            Expr::SelfType => true,
            _ => false,
        };
        if !names_the_type {
            // The result names something else. The walk reports it when it
            // reads that constructor; here it says nothing about the
            // parameters, so that the error the writer sees is that one.
            continue;
        }
        let fields = ast.binders(ctor.fields);
        let mut positional = args.iter().filter(|arg| arg.name.is_none());
        for (at, param) in params.iter().enumerate().take(kept) {
            let role = binders
                .get(at)
                .map_or(Role::Positional, |binder| binder.role);
            let by_name = args
                .iter()
                .find(|arg| arg.name.is_some_and(|name| Some(name.sym) == param.sym));
            let given = match (role, by_name) {
                (_, Some(arg)) => gives_back(ast, Some(arg), fields, param),
                (Role::Implicit, None) => true,
                (Role::Defaulted, None) => false,
                _ => gives_back(ast, positional.next(), fields, param),
            };
            if !given {
                kept = at;
                break;
            }
        }
    }
    kept
}

/// Whether one argument of a written result is the name of that parameter,
/// with no binder of the constructor hiding it.
fn gives_back<'r>(ast: &Ast, arg: Option<&Arg>, fields: &[AstBinder], param: &Param<'r>) -> bool {
    let Some(sym) = param.sym else {
        return false;
    };
    let Some(arg) = arg else {
        return false;
    };
    if !matches!(*ast.expr(arg.value), Expr::Name(found) if found.sym == sym) {
        return false;
    }
    // A field of that name is bound after the parameters, so the result reads
    // the field and not the parameter.
    !fields.iter().any(|field| field.name.sym == sym)
}

/// Adds the type former, with the parameters it keeps and the indices that are
/// left. The type of binder `i` is under binders `0..i`, so the indices are
/// under the parameters without anything to move.
fn declare<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &[Binder],
    kept: usize,
    level: LevelId,
    name: Name,
    class: Option<Stated>,
) -> TypeConId {
    let (params, indices) = binders.split_at(kept.min(binders.len()));
    let params = ctx.cx_mut().store_mut().add_telescope(params);
    let indices = ctx.cx_mut().store_mut().add_telescope(indices);
    ctx.cx_mut().signature_mut().add_type_con(TypeConDecl {
        tags: Vec::new(),
        name,
        own_params: params,
        own_indices: indices,
        own_level: level,
        class: class.map(|stated| stated.class),
        claim: class.is_some_and(|stated| stated.claim),
        ctors: Vec::new(),
        tagged: None,
    })
}

/// Adds every constructor to the type former, in declaration order, and gives
/// what the side tables keep about them.
fn add_constructors<'r>(
    ctx: &mut Ctx<'_, 'r>,
    type_con: TypeConId,
    made: &[Made<'r>],
    (kept, type_pub): (usize, bool),
) -> Elab<'r, Vec<CtorInfo>> {
    let mut ctors = Vec::with_capacity(made.len());
    let module = ctx.module().index();
    for ctor in made {
        // A constructor is visible outside its module when the type and the
        // constructor are both `public` (`lang.md` 2.9).
        let visible = match type_pub && ctor.is_pub {
            true => Visible::Everywhere,
            false => Visible::Module(module),
        };
        let indices = ctor.args.get(kept..).unwrap_or(&[]).to_vec();
        let result_indices = ctx.cx_mut().store_mut().add_terms(&indices);
        let id = ctx.cx_mut().signature_mut().add_ctor(CtorDecl {
            name: ctor.name,
            type_con,
            own_fields: ctor.fields,
            own_result_indices: result_indices,
            // `add_ctor` gives it its place in the type.
            number: 0,
            visible,
        })?;
        ctors.push(CtorInfo {
            sym: ctor.sym,
            ctor: id,
            is_pub: ctor.is_pub,
        });
    }
    Ok(ctors)
}

/// The class written before `type` against the structural one: `ghost` and `linear`
/// are always accepted, and `free` is LUS2018 when a field of class `linear`, or of a
/// class not known, makes the type `linear` (`lang.md` 2.4).
///
/// # Mirrors
///
/// `lus_kernel::class::check_declared` checks this again: the class written
/// before a type former against the structural class (`lang.md` 2.4).
fn declared_class<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    type_con: TypeConId,
    class: Option<Stated>,
) -> Elab<'r, ()> {
    if class.map(|stated| stated.class) != Some(Class::Many) {
        return Ok(());
    }
    let structural = roles::structural_class(ctx, type_con)?;
    if matches!(structural, Class4::Zero | Class4::Many) {
        return Ok(());
    }
    let why = format!(
        "`free type` needs every runtime field of class `free`, and a field makes this type of class `{}`",
        roles::class_text(structural)
    );
    Err(plain_prefix_error(ctx, expr, &why))
}

/// What the `type` expression stands for: the type former applied to the
/// parameters, under a `Lam` over them, or the bare type former when there are
/// none.
fn value_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    type_con: TypeConId,
    all: TelescopeId,
    binders: &[Binder],
    origin: Origin,
) -> Elab<'r, TermId> {
    let head = ctx.add_mention(lus_core::make::Head::Former(type_con), origin);
    if binders.is_empty() {
        return Ok(head);
    }
    let depth = Lvl(u32::try_from(binders.len()).unwrap_or(u32::MAX));
    let mut args = Vec::with_capacity(binders.len());
    for at in 0..binders.len() {
        // The binders of the `Lam` are every declared parameter, whatever is in
        // scope here: the body stands under them alone.
        let level = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
        let Some(ix) = level.to_index(depth) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        args.push(ctx.add(Term::Var(ix), origin));
    }
    let range = ctx.cx_mut().store_mut().add_terms(&args);
    let applied = ctx.add(Term::App(head, range), origin);
    Ok(ctx.add(Term::Lam(all, applied), origin))
}

/// The name of the type former: the name of the top-level definition when the
/// `type` expression is its value, else the self name.
fn type_name<'r>(
    ctx: &mut Ctx<'_, 'r>,
    data: &TypeDefData,
    item: Option<ItemRef>,
    id: TypeDefId,
) -> Name {
    if item.is_some()
        && let Some(definition) = ctx.definition()
    {
        return definition.name;
    }
    // The value of a binding of a block is named after it (`lang.md` 2.4).
    if let Some(sym) = ctx.type_def_name(id) {
        return ctx.name(sym);
    }
    match data.label {
        Some(label) => ctx.name(label.sym),
        None => ctx.no_name(),
    }
}

/// Notes the name of a binding whose value is a `type`, marked or not, for
/// its former to take (`lang.md` 2.4).
pub fn note_binding_name<'r>(ctx: &mut Ctx<'_, 'r>, value: ExprId, name: Symbol) {
    let inner = match ctx.expr(value) {
        Expr::Marked { inner, .. } => inner,
        _ => value,
    };
    if let Expr::TypeDef(id) = ctx.expr(inner) {
        ctx.name_type_def(id, name);
    }
}

/// Whether the constructors of a `type` write `Self` for it, in the type of
/// a field or in the result: a `type` nested in them has a `Self` of its own
/// (`lang.md` 2.1).
fn mentions_self_type(ast: &Ast, data: &TypeDefData) -> bool {
    let mut todo = Vec::new();
    for ctor in ast.ctors(data.ctors) {
        let fields = ast.binders(ctor.fields).iter();
        todo.extend(fields.map(|field| NodeId::Expr(field.ty)));
        todo.extend(ctor.ty.map(NodeId::Expr));
    }
    while let Some(node) = todo.pop() {
        if let NodeId::Expr(expr) = node {
            match ast.expr(expr) {
                Expr::SelfType => return true,
                Expr::TypeDef(_) => continue,
                _ => {}
            }
        }
        ast.children_into(node, &mut todo);
    }
    false
}

/// The global the self name stands for. A `type` that is the value of a
/// top-level definition takes that definition's global, which `top.rs` gives a
/// body; any other one gets a global of its own.
fn self_global<'r>(
    ctx: &mut Ctx<'_, 'r>,
    item: Option<ItemRef>,
    name: Name,
    ty: TermId,
) -> Result<GlobalId, CoreError> {
    if item.is_some()
        && let Some(global) = ctx.definition().and_then(|definition| definition.global)
    {
        return Ok(global);
    }
    let global = ctx.declare_global(
        item,
        GlobalDecl::new(name, ty, None, Unfold::Transparent, GlobalKind::Def),
    )?;
    if item.is_some() {
        ctx.set_definition_global(global);
    }
    Ok(global)
}

/// The item of the top-level definition whose value this very expression is,
/// and `None` for a `type` anywhere else.
fn definition_item<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<ItemRef> {
    let item = ctx.definition()?.item;
    if item.module != ctx.module() {
        return None;
    }
    // A part of an async function is elaborated from a tree of the checker,
    // where the statement of the item does not stand (`lang.md` 2.5).
    if let Some(value) = ctx.lowered_value() {
        return (value == expr).then_some(item);
    }
    let found = ctx.session().items(item.module).get(item.index as usize)?;
    match ctx.stmt(found.definition) {
        Stmt::Def {
            value: Some(value), ..
        } => (value == expr).then_some(item),
        _ => None,
    }
}

/// True when the item of the type is `public`, which is what lets another module
/// see its constructors (`lang.md` 2.9).
fn item_is_pub<'r>(ctx: &Ctx<'_, 'r>, item: ItemRef) -> bool {
    ctx.session()
        .items(item.module)
        .get(item.index as usize)
        .is_some_and(|found| found.is_pub)
}

/// Says to the signature which type of the table of the library the type is,
/// when it is one, and which of its constructors are (`lang.md` 2.11).
///
/// `top::note_builtin` reads the name of the definition, which is the name of
/// the type; a constructor has no definition of its own, so the constructors
/// of the type are found here by their names.
pub(crate) fn builtins<'r>(
    ctx: &mut Ctx<'_, 'r>,
    type_con: TypeConId,
    ctors: &[CtorInfo],
) -> Elab<'r, ()> {
    let Some(known) = top::note_builtin(ctx, Builtin::Type(type_con)) else {
        return Ok(());
    };
    for ctor in ctors {
        let text = ctx.text(ctor.sym);
        if let Some(of) = known.ctors_of().find(|of| of.name() == text) {
            top::note_known(ctx, of, Found::Ctor(ctor.ctor));
        }
    }
    // The declared values before `device.lus` get their `Device` where it
    // is defined (`lang.md` 4.2).
    if known == Known::DeviceDevice {
        crate::devices::declare_all(ctx)?;
    }
    Ok(())
}

// ---- a `type` that is not at the top level ---------------------------------

/// One name of the scope a `type` mentions, which is a parameter of its
/// former (`lang.md` 2.4).
struct Captured<'r> {
    /// Its de Bruijn level in the scope around the `type`.
    level: Lvl,
    /// Its name as the source wrote it, when it has one.
    sym: Option<Symbol>,
    /// Its name, for printing.
    name: Name,
    /// Its type, in the scope around the `type`.
    ty: Value<'r>,
}

/// The names of the scope around a `type` that it mentions, and those that
/// their types mention, in the order of the scope (`lang.md` 2.4).
///
/// A name is read off the text: a name the `type` writes that reaches a
/// binder of the scope, whatever binds it inside, is taken. Taking one that a
/// parameter or a field hides adds a parameter nothing reads, which changes
/// no type. The types of what is taken are read on the core, since they hold
/// what the checker found too.
fn captured<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    outer: usize,
    extra: &[Lvl],
) -> Elab<'r, Vec<Captured<'r>>> {
    if outer == 0 {
        return Ok(Vec::new());
    }
    let mut syms = BTreeSet::new();
    if let Some(ast) = ctx.ast() {
        let mut todo = vec![NodeId::Expr(expr)];
        while let Some(node) = todo.pop() {
            if let NodeId::Expr(found) = node
                && let Expr::Name(name) = *ast.expr(found)
            {
                syms.insert(name.sym);
            }
            ast.children_into(node, &mut todo);
        }
    }
    let mut levels = BTreeSet::new();
    for sym in syms {
        if let Some(at) = ctx.lookup_local(sym)
            && at < outer
            && let Some(local) = ctx.local(at)
            && local.kind.binds()
        {
            levels.insert(local.level);
        }
    }
    let written = with_their_types(ctx, levels, outer)?;
    // What the solutions of its holes read comes after what the text names,
    // in the order of the scope too (`lang.md` 2.4).
    let read = with_their_types(ctx, extra.iter().copied().collect(), outer)?;
    Ok(written
        .iter()
        .chain(read.difference(&written))
        .filter_map(|level| binder_at(ctx, *level, outer))
        .collect())
}

/// The levels, and those that their types mention, at any depth.
fn with_their_types<'r>(
    ctx: &mut Ctx<'_, 'r>,
    mut levels: BTreeSet<Lvl>,
    outer: usize,
) -> Elab<'r, BTreeSet<Lvl>> {
    let mut todo: Vec<Lvl> = levels.iter().copied().collect();
    while let Some(level) = todo.pop() {
        let Some(local) = binder_at(ctx, level, outer) else {
            continue;
        };
        let ty = quote(ctx.cx_mut(), level, &local.ty, QuoteMode::Folded)?;
        for found in free_levels(ctx, ty, level) {
            if levels.insert(found) {
                todo.push(found);
            }
        }
    }
    Ok(levels)
}

/// The binder of the scope at a level, among the first `outer` locals.
fn binder_at<'r>(ctx: &Ctx<'_, 'r>, level: Lvl, outer: usize) -> Option<Captured<'r>> {
    (0..outer)
        .filter_map(|at| ctx.local(at))
        .find(|local| local.kind.binds() && local.level == level)
        .map(|local| Captured {
            level,
            sym: local.sym,
            name: local.name,
            ty: local.ty,
        })
}

/// The levels below `depth` that a term standing at `depth` mentions.
fn free_levels<'r>(ctx: &Ctx<'_, 'r>, term: TermId, depth: Lvl) -> BTreeSet<Lvl> {
    let store = ctx.cx().store();
    let mut found = BTreeSet::new();
    let mut todo = vec![(term, 0u32)];
    while let Some((at, under)) = todo.pop() {
        let Some(node) = store.term(at) else {
            continue;
        };
        if let Term::Var(ix) = node {
            let here = Lvl(depth.0.saturating_add(under));
            if let Some(level) = Lvl::of_index(here, ix)
                && level.0 < depth.0
            {
                found.insert(level);
            }
            continue;
        }
        let Ok(children) = lus_term::children::children(store, ctx.cx().signature(), node) else {
            continue;
        };
        todo.extend(
            children
                .iter()
                .map(|child| (child.term, under.saturating_add(child.binders))),
        );
    }
    found
}

/// A type of the scope around a `type`, written where the parameters of the
/// names before it stand: each name taken is that parameter. The parameters
/// start at `base`, in the order of `before`.
fn over_parameters<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    before: &[Captured<'r>],
    base: Lvl,
) -> Elab<'r, Value<'r>> {
    let term = ctx.quote(ty)?;
    let depth = ctx.depth();
    let env = Env::empty().extend(
        ctx.cx().region(),
        (0..depth.0).map(
            |level| match before.iter().position(|one| one.level.0 == level) {
                Some(at) => {
                    let at = u32::try_from(at).unwrap_or(u32::MAX);
                    Value::var(Lvl(base.0.saturating_add(at)))
                }
                None => Value::var(Lvl(level)),
            },
        ),
    );
    ctx.eval_in(&env, term)
}

/// The type of the former with the names of the scope given: a function of
/// the declared parameters, or the sort when there are none. `held` is every
/// parameter, the names of the scope first, and `scope` the values of those.
fn declared_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    held: &[Binder],
    sort: TermId,
    scope: &[Value<'r>],
    origin: Origin,
) -> Elab<'r, Value<'r>> {
    let declared = held.get(scope.len()..).unwrap_or(&[]);
    let term = if declared.is_empty() {
        sort
    } else {
        let telescope = ctx.cx_mut().store_mut().add_telescope(declared);
        ctx.add(Term::Pi(telescope, sort, PiClass::Computed), origin)
    };
    let env = Env::empty().extend(ctx.cx().region(), scope.iter().cloned());
    ctx.eval_in(&env, term)
}

/// What a `type` over names of its scope stands for, and its type: the former
/// applied to those names as they are in scope, and to the declared
/// parameters under a `Lam` over them when it has some (`lang.md` 2.4).
fn applied_to_scope<'r>(
    ctx: &mut Ctx<'_, 'r>,
    type_con: TypeConId,
    held: &[Binder],
    sort: TermId,
    captured: &[Captured<'r>],
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let scope: Vec<Value> = captured.iter().map(|one| Value::var(one.level)).collect();
    let ty = declared_type(ctx, held, sort, &scope, origin)?;
    let declared = held.len().saturating_sub(captured.len());
    // The declared parameters as they stand in scope here, for the `Lam`.
    let telescope = if declared == 0 {
        None
    } else {
        let written = ctx.quote(&ty)?;
        match ctx.cx().store().term(written) {
            Some(Term::Pi(telescope, _, _)) => Some(telescope),
            _ => return Err(ElabError::Core(CoreError::Malformed)),
        }
    };
    let count = u32::try_from(declared).unwrap_or(u32::MAX);
    let inside = Lvl(ctx.depth().0.saturating_add(count));
    let mut args = Vec::with_capacity(held.len());
    for one in captured {
        let Some(ix) = one.level.to_index(inside) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        args.push(ctx.add(Term::Var(ix), origin));
    }
    for at in 0..count {
        let Some(ix) = Lvl(ctx.depth().0.saturating_add(at)).to_index(inside) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        args.push(ctx.add(Term::Var(ix), origin));
    }
    let head = ctx.add_mention(lus_core::make::Head::Former(type_con), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&args);
    let applied = ctx.add(Term::App(head, range), origin);
    let body = match telescope {
        Some(telescope) => ctx.add(Term::Lam(telescope, applied), origin),
        None => applied,
    };
    Ok((body, ty))
}

/// The constructors of a `type`, and then, for one in a block, its holes,
/// decided at its end with the hypotheses in scope: the former is closed, so
/// what they read has to be known before it is made (`lang.md` 2.4 and 3.1,
/// "When").
fn constructors_and_holes<'r>(
    ctx: &mut Ctx<'_, 'r>,
    written: &[AstCtor],
    (params, binders, global, level): (&[Param<'r>], &[Binder], Option<GlobalId>, LevelId),
    (base, first_site, claim): (Lvl, usize, bool),
) -> Elab<'r, Vec<Made<'r>>> {
    let mut made = Vec::with_capacity(written.len());
    for ctor in written {
        made.push(constructor(
            ctx,
            ctor,
            params,
            binders,
            (global, level, claim),
        )?);
    }
    if base.0 > 0 {
        let holes: Vec<MetaId> = ctx
            .hole_sites()
            .since(first_site)
            .filter_map(|(_, site)| site.meta)
            .collect();
        for hole in holes {
            ctx.decide_hole_here(hole)?;
        }
    }
    Ok(made)
}

/// Refuses a `type` written under binders whose parameters, fields or result
/// indices still mention one of them once the names it writes are its
/// parameters: one a hole stands for, which no name of the text shows. A
/// `TypeConDecl` is a top-level thing and its telescopes stand under its own
/// parameters alone, so such a term has nowhere to be kept. Nothing of a
/// `type` at the top level is walked, since there is no binder for it to
/// reach.
fn escaping<'r>(
    ctx: &mut Ctx<'_, 'r>,
    self_ty: TermId,
    sort: TermId,
    made: &[Made<'r>],
    params: usize,
) -> Elab<'r, ()> {
    let params = u32::try_from(params).unwrap_or(u32::MAX);
    let mut out_of_scope = escapes(ctx, self_ty, 0);
    for ctor in made {
        // The fields stand under the parameters, and the arguments of the
        // result under the parameters and the fields.
        let fields = ctx.add(
            Term::Pi(ctor.fields, sort, PiClass::Computed),
            Origin::CHECKER,
        );
        out_of_scope = out_of_scope || escapes(ctx, fields, params);
        let depth = params.saturating_add(ctor.field_count);
        for arg in &ctor.args {
            out_of_scope = out_of_scope || escapes(ctx, *arg, depth);
        }
    }
    if !out_of_scope {
        return Ok(());
    }
    Err(escaped())
}

/// The locals of the scope around a `type`, below `base`, that its
/// parameters, its fields or the indices of its results mention once its
/// holes are decided. An unknown left open is the error of an unknown
/// (`lang.md` 3.1): nothing says what it reads.
fn read_outside<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (self_ty, sort): (TermId, TermId),
    made: &[Made<'r>],
    (base, captured): (Lvl, &[Captured<'r>]),
) -> Elab<'r, Vec<Lvl>> {
    let depth = ctx.depth();
    let mut terms = vec![(zonk(ctx.cx_mut(), base, self_ty)?, base)];
    for ctor in made {
        let fields = ctx.add(
            Term::Pi(ctor.fields, sort, PiClass::Computed),
            Origin::CHECKER,
        );
        terms.push((fields, depth));
        let inner = Lvl(depth.0.saturating_add(ctor.field_count));
        terms.extend(ctor.args.iter().map(|arg| (*arg, inner)));
    }
    let mut found = BTreeSet::new();
    for (term, at) in terms {
        if let Some(unknown) = has_unsolved_meta(ctx.cx(), term) {
            return Err(ElabError::Unsolved(unknown));
        }
        found.extend(
            free_levels(ctx, term, at)
                .into_iter()
                .filter(|level| level.0 < base.0 && captured.iter().all(|one| one.level != *level)),
        );
    }
    Ok(found.into_iter().collect())
}

/// A `type` whose terms still mention the scope once every local they read
/// is a parameter. Each name the text mentions is a parameter, each local
/// a solution reads is made one, and while the `type` is read over them no
/// hole reads a fact of a local a parameter stands for (`lang.md` 2.4). So
/// a term that still mentions the scope is the compiler's own fault.
fn escaped<'r>() -> ElabError<'r> {
    ElabError::Core(CoreError::Malformed)
}

/// True when a term has a free variable that reaches past `depth`. The term is
/// read under that many fresh variables and written out again, which walks all
/// of it: a variable with nowhere to stand is `BadId` on the way in or on the
/// way out.
fn escapes<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId, depth: u32) -> bool {
    let env = Env::empty().extend(
        ctx.cx().region(),
        (0..depth).map(|level| Value::var(Lvl(level))),
    );
    let Ok(value) = ctx.eval_in(&env, term) else {
        return true;
    };
    quote(ctx.cx_mut(), Lvl(depth), &value, QuoteMode::Folded).is_err()
}

// ---- a constructor in an expression -----------------------------------------

/// A constructor in an expression, `c` or `c(arguments)`, whose parameters come
/// from the expected type.
pub fn check_constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    ctor: CtorId,
    args: Range<Arg>,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    let written = ctx.args(args);
    let made = !written.is_empty() && ctx.is_made(expr);
    apply_constructor(ctx, origin, ctor, &written, expected, made)
}

/// A constructor applied to these entries, against the type its place asks
/// for. With no entry and `made` it is the constructor the search builds,
/// each field found (`lang.md` 4.6).
pub fn apply_constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    ctor: CtorId,
    written: &[Arg],
    expected: &Value<'r>,
    made: bool,
) -> Elab<'r, TermId> {
    let Some(decl) = ctx.cx().signature().ctor(ctor).copied() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(owner) = ctx.cx().signature().type_con(decl.type_con) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let count = ctx.cx().store().telescope_len(owner.own_params) as usize;
    let arity = count.saturating_add(ctx.cx().store().telescope_len(owner.own_indices) as usize);
    // The expected type selected this constructor, so the type is that
    // constructor's own and is applied whole.
    let Value::TypeCon(type_con, values, at) = ctx.force(expected)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    if type_con != decl.type_con || values.len() != arity {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let params: Vec<Value> = values.iter().take(count).cloned().collect();
    let indices: Vec<Value> = values.iter().skip(count).cloned().collect();
    // A parameter given a local names that local's cell (`lang.md` 4.6).
    let mut forced = Vec::with_capacity(params.len());
    for param in &params {
        // Only an unknown is looked through: forcing a call would take a
        // step of it for good.
        let seen = match param {
            Value::Flex(..) => ctx.force(param)?,
            other => *other,
        };
        forced.push(match seen {
            var @ Value::Rigid(lus_core::value::Head::Var(_), _) => var,
            _ => *param,
        });
    }
    // The fields are read at the levels of the expected type (`lang.md` 1.4).
    let base = lus_core::eval::former_env(ctx.cx(), type_con, at);
    let env = base.extend(ctx.cx().region(), forced);
    let result_indices = ctx.cx().store().terms(decl.own_result_indices).to_vec();
    let binders = Binders {
        results: result_indices.clone(),
        env,
        telescope: decl.own_fields,
    };
    // Between choosing the constructor and checking its fields: the indices of the constructor's
    // result meet the indices of the expected type. `refl` against
    // `Equal(T, a, b)` makes `a` and `b` equal here.
    // Whether an index of the result differs from the one the expected type
    // asks for, which makes the two types one former at arguments that differ
    // and so a cast of `lang.md` 3.4 around the whole call.
    let differs = Cell::new(false);
    let mut between = |ctx: &mut Ctx<'_, 'r>, fields: &[Value<'r>]| -> Elab<'r, ()> {
        let inner = env.extend(ctx.cx().region(), fields.iter().cloned());
        for (term, expected) in result_indices.iter().zip(indices.iter()) {
            let found = ctx.eval_in(&inner, *term)?;
            match ctx.unify(origin, &found, expected) {
                Err(ElabError::Mismatch(_)) => differs.set(true),
                other => other?,
            }
        }
        Ok(())
    };
    let matched = match_constructor(
        ctx,
        decl.type_con,
        &binders,
        written,
        origin,
        Some(&mut between),
        made,
    )?;
    // The constructor stands at the instance of its type.
    let sorts: Vec<TermId> = at
        .as_slice()
        .iter()
        .map(|&level| ctx.add(Term::Sort(level, lus_term::term::SortClass::Any), origin))
        .collect();
    let instance = ctx.cx_mut().store_mut().add_terms(&sorts);
    let head = ctx.add(Term::Ctor(ctor, instance), origin);
    let mut terms = Vec::with_capacity(count.saturating_add(matched.terms.len()));
    for param in &params {
        terms.push(ctx.quote(param)?);
    }
    terms.extend(matched.terms.iter().copied());
    // A constructor with no parameters and no fields is a term of its own
    // and needs no additional arguments.
    let term = if terms.is_empty() {
        head
    } else {
        let range = ctx.cx_mut().store_mut().add_terms(&terms);
        ctx.add(Term::App(head, range), origin)
    };
    if !differs.get() {
        return Ok(term);
    }
    // The type the constructor gives back: its own indices under the fields as
    // they were checked. A cast of `lang.md` 3.4 goes from it to the one the
    // place asks for.
    let inner = env.extend(ctx.cx().region(), matched.values.iter().cloned());
    let mut args: Vec<Value> = params;
    for index in &result_indices {
        args.push(ctx.eval_in(&inner, *index)?);
    }
    let found = Value::TypeCon(type_con, ctx.cx().region().run(args), at);
    crate::expr::check_against(ctx, term, &found, expected, origin)
}

/// LUS2008: the written result names the type with the wrong number of
/// arguments. A result that is a call reports this from the call itself; what
/// reaches here is the self name written bare where the type takes parameters.
fn wrong_count<'r>(
    ctx: &mut Ctx<'_, 'r>,
    written: ExprId,
    declared: &[Binder],
    found: usize,
) -> ElabError<'r> {
    let names: Vec<Data> = declared
        .iter()
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect();
    let wanted = crate::error::counted(names.len(), "argument");
    let loc = ctx.expr_loc(written);
    ElabError::of(
        Diagnostic::new(
            codes::WRONG_NUMBER_OF_ARGUMENTS,
            loc,
            format!("this type takes {wanted} and got {found}"),
        )
        .with_data("parameters", Data::List(names))
        .with_data("found", Data::str(found.to_string())),
    )
}

/// LUS2001: the written result of a constructor is not the type being defined.
fn not_the_type<'r>(ctx: &mut Ctx<'_, 'r>, written: ExprId, term: TermId) -> ElabError<'r> {
    let names = ctx.names();
    let found = ctx.print(term, &names);
    let loc = ctx.expr_loc(written);
    ElabError::of(
        Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            format!("the result of a constructor is the type it belongs to, and this is `{found}`"),
        )
        .with_data("found", Data::str(found)),
    )
}
