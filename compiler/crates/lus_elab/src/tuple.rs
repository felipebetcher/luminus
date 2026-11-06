//! Tuple types and tuple values.
//!
//! A tuple type is a telescope. A later field mentions an earlier one by its
//! bare name, as a parameter mentions an earlier parameter, and the core holds
//! that mention as a variable of the telescope (`lang.md` 2.13).
//!
//! A tuple value has no type of its own: its marks and its field types come
//! from the type its place asks for, so only `check` exists.

use std::rc::Rc;

use lus_core::class::Class4;
use lus_core::ids::Mark;
use lus_core::ids::{Class, LevelId, TermId};
use lus_core::term::{Binder, Role, SortClass, Term};
use lus_core::value::{Head, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Arg, Binder as AstBinder, Expr, ExprId, Ident, Range};

use crate::call::{Binders, match_tuple};
use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::expr::check_against;
use crate::function::{elab_binder, elab_binder_naming};
use crate::roles::{self, Callee, Entry};

/// `(fields)`: a telescope.
pub fn infer_tuple_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    binders: Range<AstBinder>,
) -> Elab<'r, (TermId, Value<'r>)> {
    infer_tuple_type_of_class(ctx, expr, binders, None)
}

/// The same, with the class written in front of it: `ghost (a: T, ...)` is
/// erased whatever its fields are (`lang.md` 2.13).
pub fn infer_tuple_type_of_class<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    binders: Range<AstBinder>,
    class: Option<Class>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let origin = ctx.origin_of_expr(expr);
    let written = ctx.binders(binders);
    let outer = ctx.locals_len();
    let level = ctx.fresh_level();
    // Everything inside a type is erased.
    let was = ctx.set_position(Position::Erased);
    let made = fields(ctx, &written, level);
    ctx.set_position(was);
    ctx.truncate_locals(outer);
    let (mut binders, entries, hidden) = made?;
    // A tuple type is a callee for a tuple value and a tuple pattern: its
    // class is the one written, or the largest of its fields (`lang.md` 2.3).
    let callee = match class {
        Some(written) => Callee::of_class(written.into()),
        None => Callee::of_class(
            entries
                .iter()
                .fold(Class4::Zero, |found, entry| found.join(entry.class)),
        ),
    };
    roles::assign(ctx, callee, &mut binders, &entries)?;
    // A field with no name is never written: the value or the pattern
    // finds it.
    for at in hidden {
        if let Some(binder) = binders.get_mut(at) {
            binder.role = Role::Implicit;
            binder.implicit = true;
        }
    }
    // A tuple of one field is written by name whatever its class, so that
    // `(x = e)` is never the grouping `(e)` (`lang.md` 2.13).
    if let [only] = binders.as_mut_slice()
        && only.role == Role::Positional
    {
        only.role = Role::Named;
    }

    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    let term = ctx.add(Term::TupleTy(telescope, class), origin);
    Ok((term, Value::Sort(level, SortClass::Any)))
}

/// The fields of a tuple type, left to right. Every field's level is at most
/// the level of the whole (`lang.md` 1.4).
fn fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    written: &[AstBinder],
    level: LevelId,
) -> Elab<'r, (Vec<Binder>, Vec<Entry<'r>>, Vec<usize>)> {
    let mut binders: Vec<Binder> = Vec::with_capacity(written.len());
    let mut entries = Vec::with_capacity(written.len());
    let mut hidden = Vec::new();
    // In the tuple type of a result, `_` in a field's type is a field with
    // no name in front of it, which the value finds by unification
    // (`lang.md` 2.3).
    let of_result = ctx.parameters().is_some();
    for field in written {
        let made = match of_result {
            true => {
                let mut made =
                    elab_binder_naming(ctx, field, Some(level), &mut |_, nameless, ty| {
                        hidden.push(binders.len());
                        binders.push(nameless);
                        entries.push(Entry {
                            class: Class4::Zero,
                            default_at: None,
                            ty,
                        });
                    })?;
                match made.pending.take() {
                    Some(error) => return Err(error),
                    None => made,
                }
            }
            false => elab_binder(ctx, field, Some(level))?,
        };
        let mark = made.mark();
        // A later field names this one bare, and a field hides an outer name
        // of the same text from here to the end of the tuple (`lang.md` 2.13).
        ctx.push_bound(
            Some(field.name.sym),
            made.binder.name,
            made.value,
            Some(mark),
        );
        binders.push(made.binder);
        entries.push(made.entry);
    }
    Ok((binders, entries, hidden))
}

/// `(a, b)` against a tuple type: the fields are matched to the telescope as
/// the arguments of a call are.
pub fn check_tuple<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    elems: Range<Arg>,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    let forced = ctx.force(expected)?;
    let mut written = ctx.args(elems);
    // `(name)` is the tuple whose field `name` is the variable `name`, where
    // a tuple with a field of that name is expected. Anywhere else it would
    // be a grouping, and a block groups (`lang.md` 2.1 and 2.13).
    let bare = one_bare_name(ctx, &written);
    if let Some(name) = bare {
        let field = match &forced {
            Value::TupleTy(closure, _) => {
                let wanted = ctx.name(name.sym);
                ctx.cx()
                    .store()
                    .telescope(closure.telescope)
                    .is_some_and(|fields| fields.iter().any(|field| field.name == wanted))
            }
            _ => false,
        };
        if !field {
            return Err(grouping(ctx, expr, name));
        }
        if let Some(only) = written.first_mut() {
            only.name = Some(name);
        }
    }
    // A tuple value where a type is asked: a tuple type names its fields
    // (`lang.md` 2.13).
    if matches!(forced, Value::Sort(..)) {
        let loc = ctx.expr_loc(expr);
        let why = "a tuple type names its fields: `(a: u64, b: u64)`";
        return Err(ElabError::of(
            Diagnostic::new(codes::TUPLE_VALUE_WHERE_A_TYPE_IS_EXPECTED, loc, why)
                .with_data("reason", Data::str(why)),
        ));
    }
    // With no type to take, the tuple makes its own from its fields
    // (`lang.md` 2.13).
    if let Value::Flex(meta, _) = forced {
        let Some(inside) = crate::loops::makes_a_loop_type(ctx, meta) else {
            let (term, ty) = synthesize(ctx, expr, &written, origin)?;
            ctx.unify(origin, &ty, expected)?;
            return Ok(term);
        };
        // An exit of a loop whose exits make its type. One whose type names
        // a value bound inside the loop, or whose fields make no type, is
        // left out, and checked against the type another exit makes when the
        // loop is read again (`lang.md` 2.13).
        let made = ctx.attempt(|ctx| {
            let (term, ty) = synthesize(ctx, expr, &written, origin)?;
            ctx.unify(origin, &ty, expected)?;
            // A type that names a local bound inside the loop cannot solve
            // the unknown, which stands where the loop does: the equation is
            // put off, and the unknown stays.
            match ctx.force(expected)? {
                Value::Flex(..) => Err(names_the_loop(ctx, expr, &written, inside, &ty)),
                _ => Ok(term),
            }
        });
        let why = match made {
            Ok(term) => return Ok(term),
            Err(why) => why,
        };
        crate::loops::skip_exit(ctx, meta, why);
        // The fields are read all the same, so that what they take is taken.
        return match ctx.attempt(|ctx| synthesize(ctx, expr, &written, origin)) {
            Ok((term, _)) => Ok(term),
            Err(_) => Ok(ctx.fresh_meta(expected, origin)?.0),
        };
    }
    let Value::TupleTy(closure, class) = forced else {
        // A tuple takes its marks and its field types from the type its place
        // asks for, so anything else leaves it without one (`lang.md` 2.13).
        let loc = ctx.expr_loc(expr);
        return Err(ctx.takes_its_type(
            loc,
            "a tuple takes its type from where it is used",
            "a tuple",
            expected,
        ));
    };
    let binders = Binders::of(&closure);
    // A tuple the checker writes, as between the parts of an async function,
    // stands at text that is not its own (`lang.md` 2.5).
    let whole = ctx.expr_loc(expr);
    let source = ctx.session().sources.text(whole.file);
    let made = !crate::edits::written_in_order(ctx, &written)
        || !source
            .get(whole.span.range())
            .is_some_and(|text| text.starts_with('('));
    let matched = match_tuple(
        ctx,
        class,
        &binders,
        &written,
        origin,
        (bare.is_some(), made),
    )?;
    // Every core term has a type that can be read off it, so the tuple keeps
    // the type it was checked against, as it was written.
    let ty = ctx.quote(expected)?;
    let range = ctx.cx_mut().store_mut().add_terms(&matched.terms);
    Ok(ctx.add(Term::Tuple(ty, range), origin))
}

/// One field of a tuple that makes its own type: its name, the term and the
/// type of its value, the level of the local when the value is a bare one,
/// and whether that local is held erased.
struct Synthesized<'r> {
    name: Ident,
    term: TermId,
    /// The value as a later type would name it.
    shown: TermId,
    ty: Value<'r>,
    bare: Option<lus_core::ids::Lvl>,
    erased: bool,
}

/// A tuple with no type to take makes its own from its fields, each named
/// (`lang.md` 2.13). A field's type that mentions a local which exactly one
/// field before it holds as that bare local mentions that field instead, so
/// the type depends on it, as a type written out would: the pattern
/// fragment of unification, with nothing guessed. The same local held bare
/// by two fields and mentioned after them, or a field held as an expression
/// that a later type mentions, is LUS2002 with the type written out.
///
/// # Cost
///
/// One elaboration of each field, a quote of each field's type and of each
/// value that is no bare local, and, for each pair of a field and a later
/// one, a print of each part of the later type when the earlier value is no
/// bare local.
pub fn synthesize<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    written: &[Arg],
    origin: lus_core::ids::Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let loc = ctx.expr_loc(expr);
    let fields = synthesized_fields(ctx, expr, written)?;
    synthesized_type(ctx, loc, &fields, origin)
}

/// Each field of a tuple with no type to take, elaborated, with what a
/// later type would name of it.
fn synthesized_fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    written: &[Arg],
) -> Elab<'r, Vec<Synthesized<'r>>> {
    let loc = ctx.expr_loc(expr);
    let mut fields: Vec<Synthesized> = Vec::with_capacity(written.len());
    for arg in written {
        let bare_name = match ctx.expr(arg.value) {
            Expr::Name(name) => Some(name),
            _ => None,
        };
        // A bare name gives the field its name only where it is a local
        // (`lang.md` 2.13): a global held bare names nothing of the tuple.
        let bare_local = bare_name.filter(|bare| ctx.lookup_local(bare.sym).is_some());
        let Some(name) = arg.name.or(bare_local) else {
            return Err(ElabError::cannot_infer(
                loc,
                "a tuple takes its type from where it is used, or makes it from its fields when each is named: write `name = value`",
            ));
        };
        // A local bound to a value is that value in a type, so only one
        // with no value is a variable a later type names.
        let local = bare_name
            .and_then(|bare| ctx.lookup_local(bare.sym))
            .and_then(|at| ctx.local(at))
            .cloned()
            .map(|local| {
                // A name bound to another local is held as that local is.
                let held = match &local.kind {
                    crate::ctx::LocalKind::Defined(Value::Rigid(Head::Var(other), spine))
                        if spine.is_empty() =>
                    {
                        ctx.locals()
                            .iter()
                            .rev()
                            .find(|held| held.level == *other && held.kind.binds())
                            .cloned()
                    }
                    _ => None,
                }
                .unwrap_or_else(|| local.clone());
                let variable = !matches!(local.kind, crate::ctx::LocalKind::Defined(_));
                // A state of a loop around has no holding of its own while the
                // body is read: it is held at what its type says, or `ghost`
                // where it is written so (`lang.md` 1.2, 2.14).
                let erased = match is_loop_state(ctx, held.level) {
                    true => {
                        held.mark == Some(Mark::Erased)
                            || roles::class_here(ctx, &held.ty)
                                .is_ok_and(|class| class == Class4::Zero)
                    }
                    false => !held.in_program && !held.tracked,
                };
                (local.level, erased, variable)
            });
        let erased = local.is_some_and(|(_, erased, _)| erased);
        let was = erased.then(|| ctx.set_position(Position::Erased));
        let made = crate::expr::infer(ctx, arg.value);
        if let Some(was) = was {
            ctx.set_position(was);
        }
        let (term, ty) = made?;
        // What a later type would name of the value: the value as it stands.
        let value = ctx.eval(term)?;
        let shown = ctx.quote(&value)?;
        fields.push(Synthesized {
            name,
            term,
            shown,
            ty,
            bare: local
                .filter(|(_, _, variable)| *variable)
                .map(|(level, _, _)| level),
            erased,
        });
    }
    Ok(fields)
}

/// The tuple type the fields make, and the tuple of their values.
fn synthesized_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    loc: lus_diag::span::Loc,
    fields: &[Synthesized<'r>],
    origin: lus_core::ids::Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let depth = ctx.depth().0;
    let mut binders: Vec<Binder> = Vec::with_capacity(fields.len());
    let mut entries = Vec::with_capacity(fields.len());
    for (place, field) in fields.iter().enumerate() {
        let ty = ctx.quote(&field.ty)?;
        let before = &fields[..place];
        // A later type that mentions a value one field before it holds as an
        // expression may mean either, so it is written out.
        for other in before.iter().filter(|other| other.bare.is_none()) {
            if mentions_value(ctx, ty, other.shown) {
                return Err(written_out(ctx, loc, fields, other.name, None));
            }
        }
        let inner = u32::try_from(place).unwrap_or(u32::MAX);
        let mut twice = None;
        let mut map = |lus_core::ids::Ix(ix): lus_core::ids::Ix| {
            let level = depth.saturating_sub(1).saturating_sub(ix);
            let holders: Vec<usize> = before
                .iter()
                .enumerate()
                .filter(|(_, other)| other.bare.is_some_and(|bare| bare.0 == level))
                .map(|(at, _)| at)
                .collect();
            match holders.as_slice() {
                [one] => Ok(lus_core::ids::Ix(
                    inner - 1 - u32::try_from(*one).unwrap_or(u32::MAX),
                )),
                [] => ix
                    .checked_add(inner)
                    .map(lus_core::ids::Ix)
                    .ok_or(lus_core::error::CoreError::TooDeep),
                [first, second, ..] => {
                    twice.get_or_insert((*first, *second));
                    ix.checked_add(inner)
                        .map(lus_core::ids::Ix)
                        .ok_or(lus_core::error::CoreError::TooDeep)
                }
            }
        };
        let renamed =
            lus_core::weaken::rename(ctx.cx_mut(), ty, lus_core::ids::Lvl(depth), &mut map)?;
        if let Some((first, second)) = twice {
            let shared = fields
                .get(first)
                .zip(fields.get(second))
                .map(|(one, other)| (one.name, other.name));
            return Err(written_out(ctx, loc, fields, field.name, shared));
        }
        let class = match field.erased {
            true => Class4::Zero,
            false => roles::class_here(ctx, &field.ty)?,
        };
        let mark = field_mark(ctx, field)?;
        let name = ctx.name(field.name.sym);
        binders.push(Binder::new(name, renamed, mark, false));
        entries.push(Entry {
            class,
            default_at: None,
            ty: field.ty,
        });
    }
    let callee = Callee::of_class(
        entries
            .iter()
            .fold(Class4::Zero, |found, entry| found.join(entry.class)),
    );
    roles::assign(ctx, callee, &mut binders, &entries)?;
    if let [only] = binders.as_mut_slice()
        && only.role == Role::Positional
    {
        only.role = Role::Named;
    }
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    let ty_term = ctx.add(Term::TupleTy(telescope, None), origin);
    let ty = ctx.eval(ty_term)?;
    let terms: Vec<TermId> = fields.iter().map(|field| field.term).collect();
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    Ok((ctx.add(Term::Tuple(ty_term, range), origin), ty))
}

/// The mark of a field a tuple makes its own type with: `ghost` where the field
/// is erased and its type is not of class `ghost` already, where the mark says
/// nothing (`lang.md` 1.2, 2.13).
fn field_mark<'r>(
    ctx: &mut Ctx<'_, 'r>,
    field: &Synthesized<'r>,
) -> Elab<'r, lus_core::term::Written> {
    Ok(
        match field.erased && roles::class_here(ctx, &field.ty)? != Class4::Zero {
            true => lus_core::term::Written::Ghost,
            false => lus_core::term::Written::None,
        },
    )
}

/// The tuple type the fields make, written out to declare: a later field's
/// type names an earlier field where it names the value that field holds,
/// so that the type checks where it is written in front of the tuple
/// (`lang.md` 2.13).
fn annotation<'r>(
    ctx: &mut Ctx<'_, 'r>,
    fields: &[Synthesized<'r>],
    at: Option<lus_core::ids::Lvl>,
) -> Elab<'r, String> {
    let outer = ctx.locals_len();
    let base = *ctx.env();
    let mut binders: Vec<Binder> = Vec::with_capacity(fields.len());
    let made = (|| -> Elab<'r, ()> {
        for (place, field) in fields.iter().enumerate() {
            let mut ty = ctx.quote(&field.ty)?;
            for (at, other) in fields.iter().enumerate().take(place) {
                let value = ctx.eval_in(&base, other.shown)?;
                let stands_for = u32::try_from(place - 1 - at).unwrap_or(u32::MAX);
                ty = crate::matching::named_as_field(ctx, ty, &value, stands_for)?;
            }
            let name = ctx.name(field.name.sym);
            let mark = field_mark(ctx, field)?;
            binders.push(Binder::new(name, ty, mark, false));
            ctx.push_bound(Some(field.name.sym), name, field.ty, None);
        }
        Ok(())
    })();
    ctx.truncate_locals(outer);
    made?;
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    let ty = ctx.add(
        Term::TupleTy(telescope, None),
        lus_core::ids::Origin::CHECKER,
    );
    // Written with the names in scope where it is to be written, so that a
    // field of the name of a local inside the loop is not renamed.
    // A local of the name of a field is not one the type refers to, so it
    // does not take the field's name from it.
    let fields_named: Vec<lus_core::ids::Name> = binders.iter().map(|binder| binder.name).collect();
    let no_name = ctx.no_name();
    let names = ctx.names();
    let names: Rc<[lus_core::ids::Name]> = names
        .iter()
        .take(at.map_or(usize::MAX, |at| at.0 as usize))
        .map(|name| match fields_named.contains(name) {
            true => no_name,
            false => *name,
        })
        .collect();
    Ok(ctx.print(ty, &names))
}

/// Whether the local at `level` is a state of a `loop` around: one of the
/// variables its name starts a turn from.
fn is_loop_state<'r>(ctx: &Ctx<'_, 'r>, level: lus_core::ids::Lvl) -> bool {
    ctx.locals().iter().any(|local| match &local.kind {
        crate::ctx::LocalKind::SelfLoop(data) => data
            .entry
            .iter()
            .any(|value| matches!(value, Value::Rigid(Head::Var(at), _) if *at == level)),
        _ => false,
    })
}

/// Whether the type `ty` holds, as one of its parts, what the term `value`
/// is: the two are compared as an error writes them.
fn mentions_value<'r>(ctx: &mut Ctx<'_, 'r>, ty: TermId, value: TermId) -> bool {
    let names = ctx.names();
    let wanted = ctx.print(value, &names);
    let mut todo = vec![ty];
    while let Some(term) = todo.pop() {
        if ctx.print(term, &names) == wanted {
            return true;
        }
        let Some(node) = ctx.cx().store().term(term) else {
            continue;
        };
        if let Ok(children) =
            lus_core::children::children(ctx.cx().store(), ctx.cx().signature(), node)
        {
            // A part under a binder of its own is printed in another scope.
            todo.extend(
                children
                    .into_iter()
                    .filter(|child| child.binders == 0)
                    .map(|child| child.term),
            );
        }
    }
    false
}

/// LUS2002 for a loop whose exits all have a type that names a value bound
/// inside it. Where that value is a local no field holds, the fix adds a
/// field that holds it, first, and writes out the type the tuple then
/// makes, which names that field: the type checks where it is written in
/// front of the loop (`lang.md` 2.13).
fn names_the_loop<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    written: &[Arg],
    inside: lus_core::ids::Lvl,
    ty: &Value<'r>,
) -> ElabError<'r> {
    let reason = "the loop's type is the type of an exit that names nothing bound inside the loop, and each exit's type names a value bound there".to_string();
    let fields = ctx
        .attempt(|ctx| synthesized_fields(ctx, expr, written))
        .ok();
    let held: Vec<u32> = fields
        .iter()
        .flatten()
        .filter_map(|field| field.bare.map(|level| level.0))
        .collect();
    // The locals bound inside the loop that a field's type names and no
    // field holds, by name.
    let mut added: Vec<Synthesized> = Vec::new();
    for field in fields.iter().flatten() {
        let Ok(term) = ctx.quote(&field.ty) else {
            continue;
        };
        let depth = ctx.depth().0;
        let mut named: Vec<u32> = Vec::new();
        let mut map = |lus_core::ids::Ix(ix): lus_core::ids::Ix| {
            named.push(depth.saturating_sub(1).saturating_sub(ix));
            Ok(lus_core::ids::Ix(ix))
        };
        let walked =
            lus_core::weaken::rename(ctx.cx_mut(), term, lus_core::ids::Lvl(depth), &mut map);
        if walked.is_err() {
            continue;
        }
        for level in named {
            if level < inside.0
                || held.contains(&level)
                || added
                    .iter()
                    .any(|one| one.bare.is_some_and(|at| at.0 == level))
            {
                continue;
            }
            let Some(local) = ctx
                .locals()
                .iter()
                .find(|local| local.kind.binds() && local.level.0 == level)
                .cloned()
            else {
                continue;
            };
            let Some(sym) = local.sym else {
                continue;
            };
            let at = lus_core::ids::Lvl(level);
            let Some(ix) = at.to_index(ctx.depth()) else {
                continue;
            };
            let var = ctx.add(Term::Var(ix), lus_core::ids::Origin::CHECKER);
            added.push(Synthesized {
                name: Ident {
                    sym,
                    span: ctx.expr_loc(expr).span,
                },
                term: var,
                shown: var,
                ty: local.ty,
                bare: Some(at),
                erased: !local.in_program && !local.tracked,
            });
        }
    }
    let fix = match fields {
        Some(fields) if !added.is_empty() => {
            let names: Vec<String> = added
                .iter()
                .map(|one| ctx.text(one.name.sym).to_string())
                .collect();
            added.extend(fields);
            match annotation(ctx, &added, Some(inside)) {
                Ok(written) => format!(
                    "add {} to the tuple, first, as a field of its own name: `({}, ...)`; the loop's type is then `name: {written} = loop ...`",
                    names
                        .iter()
                        .map(|name| format!("`{name}`"))
                        .collect::<Vec<_>>()
                        .join(", "),
                    names.join(", "),
                ),
                Err(_) => format!(
                    "add {} to the tuple, first, as a field of its own name",
                    names.join(", ")
                ),
            }
        }
        _ => {
            let names = ctx.names();
            let shown = ctx.show(ty, &names);
            format!(
                "write the loop's type where it is bound, `name: {shown} = loop ...`, with a field's name where a later field's type depends on it"
            )
        }
    };
    ElabError::of(
        Diagnostic::new(codes::CANNOT_INFER, ctx.expr_loc(expr), reason.clone())
            .with_data("reason", Data::str(reason))
            .with_data("fix", Data::str(fix)),
    )
}

/// LUS2002 for a tuple whose type is not one the fields give: the tuple type
/// they would make, each field at the type of its value, to write in front.
fn written_out<'r>(
    ctx: &mut Ctx<'_, 'r>,
    loc: lus_diag::span::Loc,
    fields: &[Synthesized<'r>],
    field: Ident,
    shared: Option<(Ident, Ident)>,
) -> ElabError<'r> {
    let annotation = match annotation(ctx, fields, None) {
        Ok(written) => written,
        Err(error) => return error,
    };
    let what = ctx.text(field.sym);
    let reason = match shared {
        Some((one, other)) => format!(
            "the tuple's fields give no type: `{}` and `{}` hold the same value, which the type of `{what}` names",
            ctx.text(one.sym),
            ctx.text(other.sym),
        ),
        None => format!(
            "the tuple's fields give no type: `{what}` holds an expression that a later field's type names"
        ),
    };
    let fix = format!(
        "write the type where the tuple is bound, `{annotation}`, with a field's name in a later field's type where that type depends on it"
    );
    ElabError::of(
        Diagnostic::new(codes::CANNOT_INFER, loc, reason.clone())
            .with_data("reason", Data::str(reason))
            .with_data("fix", Data::str(fix)),
    )
}

/// The name of a tuple value written `(name)`: one entry, bare, that is a
/// name.
pub fn one_bare_name<'r>(ctx: &Ctx<'_, 'r>, written: &[Arg]) -> Option<Ident> {
    let [only] = written else {
        return None;
    };
    if only.name.is_some() {
        return None;
    }
    match ctx.expr(only.value) {
        Expr::Name(name) => Some(name),
        _ => None,
    }
}

/// LUS0001: `(name)` where no tuple with a field of that name is expected.
/// Parentheses never group (`lang.md` 2.1).
pub fn grouping<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId, name: Ident) -> ElabError<'r> {
    let text = ctx.text(name.sym);
    ElabError::of(
        Diagnostic::new(
            codes::SYNTAX_ERROR,
            ctx.expr_loc(expr),
            format!(
                "a list of one entry is not a value: write `{{ {text} }}`; `({text})` is a tuple only where one with a field `{text}` is expected"
            ),
        )
        .with_data("found", Data::str(format!("({text})")))
        .with_edit(ctx.expr_loc(expr), format!("{{ {text} }}")),
    )
}

/// `(name: T, ...)` against the type its place asks for. A list of binders is
/// a tuple type whatever the place wants, so where a value is asked for it is
/// LUS2023: the fields of a tuple value are written `name = value`
/// (`lang.md` 2.13).
pub fn check_tuple_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    binders: Range<AstBinder>,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    if !matches!(ctx.force(expected)?, Value::Sort(..) | Value::Flex(..)) {
        let loc = ctx.expr_loc(expr);
        let why = "a tuple value writes a field as `name = value`";
        return Err(ElabError::of(
            Diagnostic::new(codes::TUPLE_TYPE_WHERE_A_VALUE_IS_EXPECTED, loc, why)
                .with_data("reason", Data::str(why)),
        ));
    }
    let (term, found) = infer_tuple_type(ctx, expr, binders)?;
    let origin = ctx.origin_of_expr(expr);
    check_against(ctx, term, &found, expected, origin)
}
