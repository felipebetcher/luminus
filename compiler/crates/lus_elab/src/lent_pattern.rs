//! A pattern on a lend (`lang.md` 2.10, "A pattern on a lend").
//!
//! A pattern goes through a lend as a field step does, since a lend has no
//! constructors: it takes apart the record in the cell the lend names, field
//! by field. On a reader, a `*` field is read, a `1` field is a reader of its
//! own cell, and a `0` field is the field of the content; nothing moves. On a
//! writer, each runtime field the pattern names is read out of its cell,
//! which a `1` field leaves `.Uninit`, the fields it leaves out stay in the
//! cell, and a `0` field is the field of the content. `match ref` and `match
//! mut` lend the scrutinee and do the same (`lang.md` 2.6).
//!
//! The record is one of a type with one constructor that refines no index,
//! as a path asks (`lang.md` 2.10): that is the value a field step reaches.

use std::rc::Rc;

use lus_core::class::Class4;
use lus_core::ids::{Name, Origin, TermId};
use lus_core::term::{LendKind, LetData, Place, Term, Written};
use lus_core::value::{Env, Value};
use lus_syntax::ast::{Pat, PatId};
use lus_syntax::intern::Symbol;

use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::matching::{Case, Rest, Shown};
use crate::places::{CellPath, Step};

/// What is not built of a pattern on a lend.
const NOT_A_RECORD: &str = "a pattern on a lend of a value that is not a record of one constructor";

/// One binding the pattern makes, in order: an erased `Let` or a runtime
/// one, and the twin of a pointer field it moved out with it.
struct Made {
    name: Name,
    ty: TermId,
    written: Written,
    twin_of: Option<Place>,
    value: TermId,
}

/// Takes the record in the cell `cell` apart with the one case, through a
/// lend of kind `kind`, and runs the case's body, or `rest` for a binding.
/// `lend` is the lend itself, which an `as` on a reader names.
pub(crate) fn on_lend(
    ctx: &mut Ctx,
    (cell, kind, lend): (CellPath, LendKind, Option<TermId>),
    cases: &[Case],
    at: Origin,
    expected: Option<&Value>,
    rest: Rest<'_, '_>,
) -> Elab<(TermId, Value)> {
    let [case] = cases else {
        return Err(ElabError::not_built_yet(
            ctx.loc(at),
            "a pattern on a lend with more than one branch",
        ));
    };
    let (pat, as_name) = crate::matching::without_as(ctx, case.pat);
    let origin = ctx.origin_of_pat(pat);
    let Value::TypeCon(type_con, args) = ctx.force(&cell.ty)? else {
        return Err(ElabError::not_built_yet(ctx.loc(origin), NOT_A_RECORD));
    };
    let (Some(ctor), Some(closure)) = (
        crate::path::the_one_constructor(ctx, type_con),
        crate::path::record_closure(ctx, type_con, &args)?,
    ) else {
        return Err(ElabError::not_built_yet(ctx.loc(origin), NOT_A_RECORD));
    };
    let Pat::Ctor { name, .. } = ctx.pat(pat) else {
        return Err(ElabError::not_built_yet(ctx.loc(origin), NOT_A_RECORD));
    };
    if crate::matching::visible_ctor(ctx, type_con, name) != Some(ctor) {
        return Err(ElabError::not_built_yet(ctx.loc(origin), NOT_A_RECORD));
    }
    if as_name.is_some() && kind == LendKind::Mut {
        return Err(ElabError::not_built_yet(
            ctx.loc(origin),
            "`as` on a writer taken apart",
        ));
    }
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(ElabError::Core(lus_core::error::CoreError::BadId))?
        .to_vec();
    let written = crate::matching::fields_of(ctx, pat);
    let slots = crate::matching::match_fields(ctx, &binders, &written, pat, Shown::Ctor(ctor))?;

    // The type of what the case gives is made outside its bindings, so that
    // nothing of them escapes in it (`lang.md` 2.6).
    let asked = match expected {
        Some(expected) => expected.clone(),
        None => ctx.fresh_type_meta(at)?.1,
    };
    let expected = Some(&asked);
    let locals = ctx.locals_len();
    let mark = ctx.changes_mark().0;
    let made = (|| -> Elab<(TermId, Value)> {
        let mut env: Env = closure.env.clone();
        let mut bound: Vec<Made> = Vec::new();
        let mut nested: Vec<(PatId, lus_core::ids::Lvl, Value)> = Vec::new();
        let mut moved_pointer: Option<lus_core::ids::Lvl> = None;
        let mut equal: Vec<(lus_core::ids::Lvl, Value, Value)> = Vec::new();
        for (at, binder) in binders.iter().enumerate() {
            let number = u32::try_from(at).unwrap_or(u32::MAX);
            let ty = ctx.eval_in(&env, binder.ty)?;
            // The field of the content of the record cell, as an erased
            // position reads it, written where this binding stands.
            let was = ctx.set_position(Position::Erased);
            let content = crate::places::erased_read(ctx, &cell.path, origin);
            ctx.set_position(was);
            let erased_term = ctx.add(Term::Proj(content?, number, binder.name), origin);
            let erased = ctx.eval(erased_term)?;
            let slot = slots.get(at).copied().flatten();
            // A twin field is the content of the pointer field before it:
            // when that pointer was moved out, the local it went to has this
            // twin (`lang.md` 2.10).
            if let Some(place) = binder.twin_of {
                let pointer = moved_pointer.take();
                let place = lus_core::eval::place_value(ctx.cx(), &env, place, 0)?;
                match pointer.and_then(|_| path_of(&place)) {
                    Some(path) => {
                        let ty_term = ctx.quote(&ty)?;
                        let value = erased_term;
                        let id = path.place(ctx)?;
                        let place = ctx
                            .cx()
                            .store()
                            .place(id)
                            .ok_or(ElabError::Core(lus_core::error::CoreError::BadId))?;
                        // The twin is opaque: the record it was read from
                        // loses the field, and a fact about the pointer's
                        // content names this binder.
                        let level = ctx.push_twin(crate::twins::HIDDEN, ty.clone(), None, place)?;
                        bound.push(Made {
                            name: crate::twins::HIDDEN,
                            ty: ty_term,
                            written: Written::Ghost,
                            twin_of: Some(place),
                            value,
                        });
                        let key = crate::twins::place_value(&path);
                        env = env.push_twin(Value::var(level), key);
                    }
                    None => env = env.push(erased),
                }
                continue;
            }
            moved_pointer = None;
            let class = match binder.written {
                Written::Ghost => Class4::Zero,
                _ => crate::roles::class_here(ctx, &ty)?,
            };
            let (sym, name, inner) = match slot.map(|pat| ctx.pat(pat)) {
                Some(Pat::Name(written)) => (Some(written.sym), ctx.name(written.sym), None),
                Some(Pat::Wildcard) => (None, ctx.no_name(), None),
                Some(_) => (None, ctx.no_name(), slot),
                None => (None, ctx.no_name(), None),
            };
            // A field the pattern leaves out stays in the cell; a type after
            // it reads the field of the content.
            if slot.is_none() && class != Class4::Zero {
                env = env.push(erased);
                continue;
            }
            let field = CellPath {
                path: cell.path.with(Step::Proj(number, binder.name)),
                ty: ty.clone(),
                origin,
                reader: cell.reader.clone(),
            };
            let (value, value_ty, written_as) = match (class, kind) {
                (Class4::Zero, _) => (erased_term, ty.clone(), Written::Ghost),
                (Class4::One, LendKind::Ref) => {
                    let place = field.path.place(ctx)?;
                    let term = ctx.add(Term::Lend(LendKind::Ref, place), origin);
                    let place = lus_core::eval::eval_place(ctx.cx(), ctx.env(), place, 0)?;
                    let lent = Value::Lent(LendKind::Ref, Rc::new((ty.clone(), place)));
                    (term, lent, Written::None)
                }
                _ => {
                    let (term, _) = crate::places::runtime_read(ctx, &field)?;
                    (term, ty.clone(), Written::None)
                }
            };
            let ty_term = ctx.quote(&value_ty)?;
            // The local is a variable of its own: what it was read from
            // changes after it, and a type that names it reads it alone. A
            // runtime field read out of the cell is equal to the field of
            // the content where it was read, a fact the checker writes
            // after the fields (`lang.md` 2.10).
            let mark = match written_as {
                Written::Ghost => Some(lus_core::ids::Mark::Erased),
                _ => None,
            };
            let level = ctx.push_bound(sym, name, value_ty.clone(), mark);
            let held = Value::var(level);
            if written_as != Written::Ghost && class == Class4::Many {
                equal.push((level, value_ty.clone(), erased.clone()));
            }
            // A field matched with `_` is still a fact a hole reads.
            if sym.is_none() && written_as == Written::Ghost {
                let loc = ctx.loc(origin);
                ctx.set_anonymous(crate::hypotheses::Anonymous::Pattern {
                    field: binder.name,
                    at: loc,
                    left_out: false,
                });
            }
            bound.push(Made {
                name,
                ty: ty_term,
                written: written_as,
                twin_of: None,
                value,
            });
            if class == Class4::One && kind == LendKind::Mut {
                moved_pointer = Some(level);
            }
            // The type after the field reads it as the local it is now.
            env = env.push_cell_of(held, level);
            if let Some(inner) = inner {
                nested.push((inner, level, value_ty));
            }
        }
        // Each copyable field read out is the field of the content as it
        // was read, by `.Refl`.
        for (level, ty, field_value) in equal {
            let eq = ctx
                .cx()
                .signature()
                .builtins()
                .eq
                .ok_or(ElabError::Core(lus_core::error::CoreError::BadId))?;
            let local = Value::var(level);
            let fact = Value::TypeCon(
                eq,
                lus_core::value::Args::from(vec![ty.clone(), local.clone(), field_value]),
            );
            let proof = crate::writers::refl(ctx, &ty, &local)?;
            let fact_term = ctx.quote(&fact)?;
            let proof_term = ctx.quote(&proof)?;
            ctx.push_defined(None, crate::twins::HIDDEN, fact, proof);
            let loc = ctx.loc(origin);
            ctx.set_anonymous(crate::hypotheses::Anonymous::Left(loc));
            bound.push(Made {
                name: crate::twins::HIDDEN,
                ty: fact_term,
                written: Written::Ghost,
                twin_of: None,
                value: proof_term,
            });
        }
        // What the reads left in the cell is bound right after them.
        let rebinds = ctx.take_rebinds(mark);
        let mut tail = |ctx: &mut Ctx| -> Elab<TermId> {
            let mut finish = |ctx: &mut Ctx| -> Elab<TermId> {
                with_as(ctx, as_name, lend, (&cell, kind), origin, &mut |ctx| {
                    body_of(ctx, case, expected, rest)
                })
            };
            nested_patterns(ctx, &nested, expected, origin, &mut finish)
        };
        // What the reads left in the cell is a change of the statement that
        // holds the pattern too, as any rebind is (`lang.md` 2.10).
        let passed: Vec<crate::twins::Rebind> = rebinds
            .iter()
            .filter(|rebind| rebind.place.is_some())
            .cloned()
            .collect();
        let pending = ctx.changes_mark().0;
        let term = crate::twins::bind_rebinds(ctx, rebinds, origin, &mut tail);
        let later = ctx.take_rebinds(pending);
        for rebind in passed.into_iter().chain(later) {
            ctx.note_rebind(rebind);
        }
        let term = term?;
        // The bindings, innermost last.
        let mut term = term;
        for one in bound.into_iter().rev() {
            let id = ctx.cx_mut().store_mut().add_let(LetData {
                name: one.name,
                ty: one.ty,
                written: one.written,
                twin_of: one.twin_of,
                value: one.value,
                body: term,
            });
            term = ctx.add(Term::Let(id), origin);
        }
        Ok((term, asked.clone()))
    })();
    ctx.truncate_locals(locals);
    made
}

/// The path of a place a twin field names, when it is one the locals of
/// the pattern reach: a variable, then `.deref` and field steps.
fn path_of(place: &lus_core::value::PlaceValue) -> Option<crate::places::PlacePath> {
    use lus_core::value::PlaceValue;
    Some(match place {
        PlaceValue::Cell(level) => crate::places::PlacePath::of(*level),
        PlaceValue::Val(inner) => path_of(inner)?.with(Step::Val),
        PlaceValue::Proj(inner, field, name) => path_of(inner)?.with(Step::Proj(*field, *name)),
        _ => return None,
    })
}

/// Each field written with a pattern of its own, taken apart in turn.
fn nested_patterns(
    ctx: &mut Ctx,
    nested: &[(PatId, lus_core::ids::Lvl, Value)],
    expected: Option<&Value>,
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let Some(((pat, level, ty), rest)) = nested.split_first() else {
        return body(ctx);
    };
    let ix = level
        .to_index(ctx.depth())
        .ok_or(ElabError::Core(lus_core::error::CoreError::BadId))?;
    let term = ctx.add(Term::Var(ix), origin);
    let expected = match expected {
        Some(expected) => expected.clone(),
        None => ctx.fresh_type_meta(origin)?.1,
    };
    crate::pattern::bind_field(ctx, term, ty, *pat, &expected, &mut |ctx| {
        nested_patterns(ctx, rest, Some(&expected), origin, body)
    })
}

/// `as` on a lent scrutinee names the lend (`lang.md` 2.6).
fn with_as(
    ctx: &mut Ctx,
    name: Option<lus_syntax::ast::Ident>,
    lend: Option<TermId>,
    (cell, kind): (&CellPath, LendKind),
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let Some(name) = name else {
        return body(ctx);
    };
    let sym: Symbol = name.sym;
    let shown = ctx.name(sym);
    let place = cell.path.place(ctx)?;
    let term = match lend {
        Some(term) => term,
        None => ctx.add(Term::Lend(kind, place), origin),
    };
    let place = lus_core::eval::eval_place(ctx.cx(), ctx.env(), place, 0)?;
    let ty = Value::Lent(kind, Rc::new((cell.ty.clone(), place)));
    let ty_term = ctx.quote(&ty)?;
    let value = ctx.eval(term)?;
    let locals = ctx.locals_len();
    ctx.push_defined(Some(sym), shown, ty, value);
    let made = body(ctx);
    ctx.truncate_locals(locals);
    let body = made?;
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: shown,
        ty: ty_term,
        written: Written::None,
        twin_of: None,
        value: term,
        body,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// The body of the case: its expression against the type asked for, or the
/// rest of the block for a binding.
fn body_of(
    ctx: &mut Ctx,
    case: &Case,
    expected: Option<&Value>,
    rest: Rest<'_, '_>,
) -> Elab<TermId> {
    match (case.body, expected) {
        // The one branch of a `match` that hands out what it changed gives
        // the tuple of its value and of those (`lang.md` 2.7).
        (Some(body), Some(expected)) => match crate::block::enter_branch(ctx, case.body, expected)?
        {
            Some(value) => {
                let made = crate::expr::check(ctx, body, &value);
                crate::block::leave_branch(ctx);
                made
            }
            None => crate::expr::check(ctx, body, expected),
        },
        (Some(body), None) => Ok(crate::expr::infer(ctx, body)?.0),
        (None, _) => match rest.as_mut() {
            Some(rest) => rest(ctx),
            None => Err(ElabError::Core(lus_core::error::CoreError::BadId)),
        },
    }
}
