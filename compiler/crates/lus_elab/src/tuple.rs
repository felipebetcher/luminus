//! Tuple types and tuple values.
//!
//! A tuple type is a telescope. A later field mentions an earlier one by its
//! bare name, as a parameter mentions an earlier parameter, and the core holds
//! that mention as a variable of the telescope (`lang.md` 2.13).
//!
//! A tuple value has no type of its own: its marks and its field types come
//! from the type its place asks for, so only `check` exists.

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
pub fn infer_tuple_type(
    ctx: &mut Ctx,
    expr: ExprId,
    binders: Range<AstBinder>,
) -> Elab<(TermId, Value)> {
    infer_tuple_type_of_class(ctx, expr, binders, None)
}

/// The same, with the class written in front of it: `0 (a: T, ...)` is
/// erased whatever its fields are (`lang.md` 2.13).
pub fn infer_tuple_type_of_class(
    ctx: &mut Ctx,
    expr: ExprId,
    binders: Range<AstBinder>,
    class: Option<Class>,
) -> Elab<(TermId, Value)> {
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
    let found = roles::findable(ctx, &binders, &[]);
    roles::assign(ctx, callee, &mut binders, &entries, &found)?;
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
fn fields(
    ctx: &mut Ctx,
    written: &[AstBinder],
    level: LevelId,
) -> Elab<(Vec<Binder>, Vec<Entry>, Vec<usize>)> {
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
            made.value.clone(),
            Some(mark),
        );
        binders.push(made.binder);
        entries.push(made.entry);
    }
    Ok((binders, entries, hidden))
}

/// `(a, b)` against a tuple type: the fields are matched to the telescope as
/// the arguments of a call are.
pub fn check_tuple(
    ctx: &mut Ctx,
    expr: ExprId,
    elems: Range<Arg>,
    expected: &Value,
) -> Elab<TermId> {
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
        if !crate::loops::makes_a_loop_type(ctx, meta) {
            let (term, ty) = synthesize(ctx, expr, &written, origin)?;
            ctx.unify(origin, &ty, expected)?;
            return Ok(term);
        }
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
                Value::Flex(..) => Err(names_the_loop(ctx, expr, &ty)),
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
    let matched = match_tuple(ctx, class, &binders, &written, origin, bare.is_some())?;
    // Every core term has a type that can be read off it, so the tuple keeps
    // the type it was checked against, as it was written.
    let ty = ctx.quote(expected)?;
    let range = ctx.cx_mut().store_mut().add_terms(&matched.terms);
    Ok(ctx.add(Term::Tuple(ty, range), origin))
}

/// One field of a tuple that makes its own type: its name, the term and the
/// type of its value, the level of the local when the value is a bare one,
/// and whether that local is held erased.
struct Synthesized {
    name: Ident,
    term: TermId,
    /// The value as a later type would name it.
    shown: TermId,
    ty: Value,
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
pub fn synthesize(
    ctx: &mut Ctx,
    expr: ExprId,
    written: &[Arg],
    origin: lus_core::ids::Origin,
) -> Elab<(TermId, Value)> {
    let loc = ctx.expr_loc(expr);
    let mut fields: Vec<Synthesized> = Vec::with_capacity(written.len());
    for arg in written {
        let bare_name = match ctx.expr(arg.value) {
            Expr::Name(name) => Some(name),
            _ => None,
        };
        let Some(name) = arg.name.or(bare_name) else {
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
                // body is read: it is held at what its type says, or `0`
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
                return Err(written_out(ctx, loc, &fields, other.name, None));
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
            return Err(written_out(ctx, loc, &fields, field.name, shared));
        }
        let mark = if field.erased {
            lus_core::term::Written::Ghost
        } else {
            lus_core::term::Written::None
        };
        let class = match field.erased {
            true => Class4::Zero,
            false => roles::class_here(ctx, &field.ty)?,
        };
        let name = ctx.name(field.name.sym);
        binders.push(Binder::new(name, renamed, mark, false));
        entries.push(Entry {
            class,
            default_at: None,
            ty: field.ty.clone(),
        });
    }
    let callee = Callee::of_class(
        entries
            .iter()
            .fold(Class4::Zero, |found, entry| found.join(entry.class)),
    );
    let found = roles::findable(ctx, &binders, &[]);
    roles::assign(ctx, callee, &mut binders, &entries, &found)?;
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

/// Whether the local at `level` is a state of a `loop` around: one of the
/// variables its name starts a turn from.
fn is_loop_state(ctx: &Ctx, level: lus_core::ids::Lvl) -> bool {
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
fn mentions_value(ctx: &mut Ctx, ty: TermId, value: TermId) -> bool {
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
/// inside it: the type this exit makes, to declare where the loop is bound.
fn names_the_loop(ctx: &mut Ctx, expr: ExprId, ty: &Value) -> ElabError {
    let names = ctx.names();
    let annotation = ctx.show(ty, &names);
    let reason = "the loop's type is the type of an exit that names nothing bound inside the loop, and each exit's type names a value bound there".to_string();
    let fix = format!(
        "write the loop's type where it is bound, `name: {annotation} = loop ...`, with a field's name where a later field's type depends on it"
    );
    ElabError::of(
        Diagnostic::new(codes::CANNOT_INFER, ctx.expr_loc(expr), reason.clone())
            .with_data("reason", Data::str(reason))
            .with_data("fix", Data::str(fix)),
    )
}

/// LUS2002 for a tuple whose type is not one the fields give: the tuple type
/// they would make, each field at the type of its value, to write in front.
fn written_out(
    ctx: &mut Ctx,
    loc: lus_diag::span::Loc,
    fields: &[Synthesized],
    field: Ident,
    shared: Option<(Ident, Ident)>,
) -> ElabError {
    let names = ctx.names();
    let mut parts = Vec::with_capacity(fields.len());
    for other in fields {
        let ty = ctx.show(&other.ty, &names);
        let mark = if other.erased { "0 " } else { "" };
        parts.push(format!("{}: {mark}{ty}", ctx.text(other.name.sym)));
    }
    let annotation = format!("({})", parts.join(", "));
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
pub fn one_bare_name(ctx: &Ctx, written: &[Arg]) -> Option<Ident> {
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
pub fn grouping(ctx: &Ctx, expr: ExprId, name: Ident) -> ElabError {
    let text = ctx.text(name.sym);
    ElabError::of(
        Diagnostic::new(
            codes::SYNTAX_ERROR,
            ctx.expr_loc(expr),
            format!(
                "a list of one entry is not a value: write `{{ {text} }}`; `({text})` is a tuple only where one with a field `{text}` is expected"
            ),
        )
        .with_data("found", Data::str(format!("({text})"))),
    )
}

/// `(name: T, ...)` against the type its place asks for. A list of binders is
/// a tuple type whatever the place wants, so where a value is asked for it is
/// LUS2023: the fields of a tuple value are written `name = value`
/// (`lang.md` 2.13).
pub fn check_tuple_type(
    ctx: &mut Ctx,
    expr: ExprId,
    binders: Range<AstBinder>,
    expected: &Value,
) -> Elab<TermId> {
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
