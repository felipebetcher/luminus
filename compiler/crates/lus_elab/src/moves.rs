//! The moves of the checker (`lang.md` 4.6): what it does to the tokens in
//! scope so that a request is answered.
//!
//! The search of `tokens.rs` never changes a token. Where a request needs
//! one cut, mended, split or joined, it stops with a [`Move`], which says
//! what to do to which token. The move is written in front of the statement
//! the request stands in, as a call of a `tracked function` of `memory.lus`
//! or as a built-in form, and the statement is elaborated again under it:
//! [`retried`] is the one place that does so. So the core and the kernel
//! check a move as they check any call, and nothing here is trusted.
//!
//! A move names its tokens by their paths, and what it asks by values that
//! mention no unknown: the elaboration that found it is undone before the
//! move is written.

use lus_core::arith::rational::Rational;
use lus_core::check::tokens::{CutPiece, Refused};
use lus_core::class::Class4;
use lus_core::error::CoreError;
use lus_core::ids::{CtorId, Lvl, Name, Origin, TermId};
use lus_core::term::{Form, Term, Written};
use lus_core::value::{Closure, FormValue, Head, Lazy, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};

use crate::call::{Binders, Entry, apply_binders};
use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::memory::{
    Rest, Rest4, applied, arguments_of, binding, form_type_owing, held_value, is_uninit, is_whole,
    same_by_proof, with_tuple,
};
use crate::tokens::Unused;

/// How many moves one statement takes. A request that asks more is the
/// error it would be with no move.
const MAX_MOVES: u32 = 64;

/// What a message calls the cut of a record by field, where it says what
/// took a token.
pub const CUT: &str = "the cut by field";

/// What a message calls the mend of a record from its fields.
pub const MEND: &str = "the mend by field";

/// `split_part` of `memory.lus`, as a message names what took a token.
pub const SPLIT: &str = "split_part";

/// `join_part` of `memory.lus`.
pub const JOIN: &str = "join_part";

/// A token in scope, by its path.
#[derive(Clone)]
pub struct Token {
    /// The local the path starts at.
    pub root: Lvl,
    /// The fields of the path, from the local inwards.
    pub steps: Vec<(u32, Name)>,
}

impl Token {
    /// The path of a token that nothing used.
    pub fn of(unused: &Unused) -> Token {
        Token {
            root: unused.root,
            steps: unused.steps.clone(),
        }
    }
}

/// One thing the checker does to the tokens in scope in front of a
/// statement, so that a request of that statement is answered.
#[derive(Clone)]
pub struct Move {
    /// What is done.
    pub kind: Kind,
    /// The request that asks.
    pub at: Origin,
    /// The binder that asks.
    pub binder: String,
    /// The error of the request where no statement stands around it.
    pub otherwise: Diagnostic,
}

/// What a move does.
#[derive(Clone)]
pub enum Kind {
    /// The access to a record is cut into its shell and one access for each
    /// field in the program (`lang.md` 2.10). `to` is the address that is
    /// asked, where the token is only proved to be at it.
    Cut {
        /// The access to the record.
        token: Token,
        /// The address of the record as the request writes it.
        to: Option<Value>,
    },
    /// The access to a record is mended from its shell and its fields.
    Mend {
        /// The shell.
        shell: Token,
        /// The content that is asked, where the request fixes it.
        asked: Option<Value>,
    },
    /// An access is split into two halves of what it is (`lang.md` 4.6):
    /// two requests of any part of it, in one call, take a half each.
    Halve {
        /// The access.
        token: Token,
    },
    /// An access is split into the part that is asked and the rest.
    Split {
        /// The access.
        token: Token,
        /// The part that is asked.
        part: Value,
        /// What is left.
        rest: Value,
    },
    /// Two parts of one address are joined into one.
    Join {
        /// One part.
        left: Token,
        /// The other.
        right: Token,
    },
    /// An array that is `.Uninit` is its cells, each `.Uninit`
    /// (`lang.md` 2.10).
    Spread {
        /// The access to the array.
        token: Token,
    },
    /// An array whose cells are each `.Uninit` is `.Uninit`.
    Gather {
        /// The access to the array.
        token: Token,
    },
    /// Each full cell of an array of a type of class `*` is forgotten.
    ForgetCells {
        /// The access to the array.
        token: Token,
    },
}

impl Move {
    /// The tokens the move names.
    fn tokens(&self) -> Vec<&Token> {
        match &self.kind {
            Kind::Cut { token, .. }
            | Kind::Halve { token }
            | Kind::Split { token, .. }
            | Kind::Spread { token }
            | Kind::Gather { token }
            | Kind::ForgetCells { token } => {
                vec![token]
            }
            Kind::Mend { shell, .. } => vec![shell],
            Kind::Join { left, right } => vec![left, right],
        }
    }

    /// The error of the request, as it is with no move.
    fn error(&self) -> ElabError {
        ElabError::of(self.otherwise.clone())
    }
}

/// What `body` makes, with every move its requests ask written in front of
/// it (`lang.md` 4.6). A request that needs a token in scope taken apart, a
/// content forgotten, or a token cut, mended, split or joined stops the
/// elaboration of `body`, which is undone, and `body` is elaborated again
/// under the move. `expected` is the type of what `body` makes.
pub fn retried(ctx: &mut Ctx, expected: &Value, body: Rest<'_>) -> Elab<TermId> {
    retried_at(ctx, expected, body, 0)
}

fn retried_at(ctx: &mut Ctx, expected: &Value, body: Rest<'_>, moves: u32) -> Elab<TermId> {
    if !crate::tokens::holds_any(ctx) && !crate::memory::addresses_are_values(ctx) {
        return body(ctx);
    }
    let checkpoint = ctx.checkpoint();
    let changes = ctx.changes_mark();
    // A request that waits from the statement before is answered inside
    // `body`: its node is written again each time `body` is.
    let waiting: Vec<(TermId, Option<Term>, Origin)> = ctx
        .waiting_requests()
        .iter()
        .map(|request| {
            (
                request.node,
                ctx.cx().store().term(request.node),
                request.origin,
            )
        })
        .collect();
    let failed = match body(ctx) {
        Err(failed @ (ElabError::Open(_) | ElabError::Forget(_) | ElabError::Move(_))) => failed,
        other => return other,
    };
    if moves >= MAX_MOVES {
        return Err(match failed {
            ElabError::Open(opening) => ElabError::of(opening.otherwise),
            ElabError::Forget(forgetting) => ElabError::of(forgetting.otherwise),
            ElabError::Move(made) => made.error(),
            other => other,
        });
    }
    // The request stands in what is undone, and its place with it: the
    // move is written at the same place of the source.
    let at = match &failed {
        ElabError::Open(opening) => Some(ctx.loc(opening.at)),
        ElabError::Forget(forgetting) => Some(ctx.loc(forgetting.at)),
        ElabError::Move(made) => Some(ctx.loc(made.at)),
        _ => None,
    };
    ctx.rewind(checkpoint);
    ctx.changes_back(changes);
    let failed = match (failed, at) {
        (ElabError::Open(mut opening), Some(at)) => {
            opening.at = ctx.origin_of_span(at.span);
            ElabError::Open(opening)
        }
        (ElabError::Forget(mut forgetting), Some(at)) => {
            forgetting.at = ctx.origin_of_span(at.span);
            ElabError::Forget(forgetting)
        }
        (ElabError::Move(mut made), Some(at)) => {
            made.at = ctx.origin_of_span(at.span);
            ElabError::Move(made)
        }
        (other, _) => other,
    };
    for (node, term, origin) in waiting {
        if let Some(term) = term {
            ctx.cx_mut().store_mut().overwrite(node, term, origin);
        }
    }
    // What the move brings into scope is a candidate for a request that
    // waits, too.
    ctx.requests_see_from(ctx.locals_len());
    let next = moves.saturating_add(1);
    let mut again = |ctx: &mut Ctx| retried_at(ctx, expected, &mut *body, next);
    match failed {
        ElabError::Open(opening) => crate::tokens::open(ctx, &opening, expected, &mut again),
        ElabError::Forget(forgetting) => crate::memory::forget(ctx, &forgetting, &mut again),
        ElabError::Move(made) => {
            // A token that came into scope inside what was undone is gone:
            // the move stands further in, or nowhere.
            let depth = ctx.depth();
            if made.tokens().iter().any(|token| token.root >= depth) {
                return Err(ElabError::Move(made));
            }
            make(ctx, &made, expected, &mut again)
        }
        other => Err(other),
    }
}

/// Writes one move around what `body` makes.
fn make(ctx: &mut Ctx, made: &Move, expected: &Value, body: Rest<'_>) -> Elab<TermId> {
    match &made.kind {
        Kind::Cut { token, to } => cut(ctx, made, token, to.as_ref(), expected, body),
        Kind::Mend { shell, asked } => mend(ctx, made, shell, asked.as_ref(), expected, body),
        Kind::Halve { token } => split(ctx, made, token, None, expected, body),
        Kind::Split { token, part, rest } => {
            split(ctx, made, token, Some((part, rest)), expected, body)
        }
        Kind::Join { left, right } => join(ctx, made, left, right, expected, body),
        Kind::Spread { token } => {
            let spread = ctx.cx().signature().builtins().spread;
            one_token(ctx, made, token, (spread, "spread"), &[], expected, body)
        }
        Kind::Gather { token } => {
            let gather = ctx.cx().signature().builtins().gather;
            one_token(ctx, made, token, (gather, "gather"), &[], expected, body)
        }
        Kind::ForgetCells { token } => forget_cells(ctx, made, token, expected, body),
    }
}

/// The local variable an address is, or the text of the address.
fn address_text(ctx: &mut Ctx, at: &Value) -> String {
    let names = ctx.names();
    ctx.show(at, &names)
}

// ---- a record in a cell ----------------------------------------------------------

/// The one constructor of the record a cell of this type holds, and whether
/// it is visible here. A tuple is always open, and a value with parameters
/// of its type left out is the record its value is (`lang.md` 2.3 and
/// 2.10). `None` for a cell that holds no record.
fn record_ctor(ctx: &mut Ctx, cell: &Value) -> Elab<Option<Option<(CtorId, bool)>>> {
    let mut current = cell.clone();
    for _ in 0..crate::path::MAX_PATH {
        match ctx.force(&current)? {
            Value::TupleTy(closure, _) => {
                let binders = ctx
                    .cx()
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                if !lus_core::check::tokens::leaves_out(&binders) {
                    return Ok(Some(None));
                }
                // Which record the value is does not depend on what is left
                // out: a variable no scope holds stands for each.
                let mut env = closure.env.clone();
                let Some((last, left)) = binders.split_last() else {
                    return Ok(None);
                };
                for _ in left {
                    env = env.push(Value::var(Lvl(u32::MAX)));
                }
                current = ctx.eval_in(&env, last.ty)?;
            }
            Value::TypeCon(type_con, _) => {
                let Some(decl) = ctx.cx().signature().type_con(type_con) else {
                    return Ok(None);
                };
                let [only] = decl.ctors[..] else {
                    return Ok(None);
                };
                let visible = ctx.ctor_is_visible(type_con, only);
                return Ok(Some(Some((only, visible))));
            }
            _ => return Ok(None),
        }
    }
    Ok(None)
}

/// LUS4022: the access to a record is cut and mended only where the
/// constructor of the record is visible (`lang.md` 2.10 and 2.9).
fn not_visible(ctx: &mut Ctx, made: &Move, cell: &Value, at: &Value, what: &str) -> ElabError {
    let names = ctx.names();
    let shown = ctx.show(cell, &names);
    let place = address_text(ctx, at);
    let file = match ctx.force(cell) {
        Ok(Value::TypeCon(type_con, _)) => crate::tokens::module_file(ctx, type_con),
        _ => String::new(),
    };
    let binder = &made.binder;
    ElabError::of(
        Diagnostic::new(
            codes::OPENED_OUTSIDE_ITS_MODULE,
            ctx.loc(made.at),
            format!(
                "`{binder}` asks the access to `{place}` {what}, and it holds a `{shown}`, which only `{file}` opens"
            ),
        )
        .with_data("binder", Data::str(binder))
        .with_data("content", Data::str(place))
        .with_data("module", Data::str(file)),
    )
}

/// LUS4022 for a path to a field of a record in a cell whose constructor is
/// not visible here: its access is not cut, so the cell of the field is not
/// reached (`lang.md` 2.10 and 2.9). `otherwise` is the error of a path to
/// a field the record does not have.
pub fn field_outside(
    ctx: &mut Ctx,
    cell: &Value,
    (place, field): (&str, lus_syntax::ast::Ident),
    otherwise: ElabError,
) -> ElabError {
    let Ok(Some(Some((_, false)))) = record_ctor(ctx, cell) else {
        return otherwise;
    };
    let names = ctx.names();
    let shown = ctx.show(cell, &names);
    let file = match ctx.force(cell) {
        Ok(Value::TypeCon(type_con, _)) => crate::tokens::module_file(ctx, type_con),
        _ => String::new(),
    };
    let name = ctx.text(field.sym).to_string();
    ElabError::of(
        Diagnostic::new(
            codes::OPENED_OUTSIDE_ITS_MODULE,
            ctx.loc_of_span(field.span),
            format!(
                "the cell of `{name}` is inside `{place}`, a `{shown}`, which only `{file}` opens"
            ),
        )
        .with_data("binder", Data::str(name))
        .with_data("content", Data::str(place))
        .with_data("module", Data::str(file)),
    )
}

/// The variable a content is, when it is `.Init(v)` with `v` a variable of
/// a record type that nothing took apart yet: its level, its type and the
/// one constructor of that type.
fn content_variable(ctx: &mut Ctx, content: &Value) -> Elab<Option<(Lvl, Value, CtorId)>> {
    let Some(value) = held_value(ctx, content)? else {
        return Ok(None);
    };
    let Value::Rigid(Head::Var(level), spine) = ctx.force(&value)? else {
        return Ok(None);
    };
    if !spine.is_empty() || ctx.cx().def(level).is_some() {
        return Ok(None);
    }
    let Some(ty) = ctx.local_at(level).map(|local| local.ty.clone()) else {
        return Ok(None);
    };
    let Value::TypeCon(type_con, _) = ctx.force(&ty)? else {
        return Ok(None);
    };
    let Some(ctor) = crate::path::the_one_constructor(ctx, type_con) else {
        return Ok(None);
    };
    let refines = ctx
        .cx()
        .signature()
        .ctor(ctor)
        .is_none_or(|decl| !decl.result_indices.is_empty());
    Ok((!refines).then_some((level, ty, ctor)))
}

/// The cut of the access to a record by field (`Form::Cut`), around what
/// `body` makes: the shell, one access for each field in the program and
/// each `tracked` field of the content come into scope with no name
/// (`lang.md` 2.10). A content that is a variable is taken apart first, in a
/// pattern binding the checker writes: from there on its fields are what
/// the cells hold.
fn cut(
    ctx: &mut Ctx,
    made: &Move,
    token: &Token,
    to: Option<&Value>,
    expected: &Value,
    body: Rest<'_>,
) -> Elab<TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(access) = builtins.access else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (path, _, mut ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let Some(args) = arguments_of(ctx, &ty, access, 4)? else {
        return Err(made.error());
    };
    let [cell, at, content, _] = args.as_slice() else {
        return Err(made.error());
    };
    match record_ctor(ctx, cell)? {
        None => return Err(made.error()),
        Some(Some((_, false))) => {
            let asked = to.unwrap_or(at);
            return Err(not_visible(ctx, made, cell, asked, "by field"));
        }
        Some(_) => {}
    }
    if let Some((level, var_ty, ctor)) = content_variable(ctx, content)? {
        let term = crate::memory::var(ctx, level, origin)?;
        let text = ctx
            .local_at(level)
            .map(|local| ctx.text_of(local.name))
            .unwrap_or_default();
        return crate::matching::open_token(
            ctx,
            (term, &var_ty, &text),
            ctor,
            origin,
            expected,
            &mut |ctx| cut(ctx, made, token, to, expected, &mut *body),
        );
    }
    let mut term = path;
    if let Some(to) = to {
        let at_ty = crate::memory::ref_of(ctx, cell.clone())?;
        let crate::memory::Same::Proved(proof) =
            crate::memory::same_address(ctx, to, at, &at_ty, origin)?
        else {
            return Err(made.error());
        };
        let Some((cast, cast_ty)) =
            crate::equal_types::cast_along(ctx, origin, term, &ty, (1, to), proof)?
        else {
            return Err(made.error());
        };
        term = cast;
        ty = cast_ty;
    }
    let place = match arguments_of(ctx, &ty, access, 4)?
        .as_deref()
        .and_then(|args| args.get(1))
    {
        Some(at) => address_text(ctx, at),
        None => String::new(),
    };
    let form = Form::Cut(term);
    let cut_ty = match form_type_owing(ctx, form)? {
        Ok(found) => found,
        Err((Refused::HoldsNoPart(field), _)) => {
            return Err(holds_no_part(ctx, made, cell, content, field, &place));
        }
        Err(_) => return Err(made.error()),
    };
    crate::tokens::used_by(ctx, path, loc, CUT);
    let form = ctx.cx_mut().store_mut().add_form(form);
    let value = ctx.add(Term::Form(form), origin);
    let labels = piece_labels(ctx, &cut_ty, &place)?;
    let name = ctx.made_name(&format!("{place}.cut"));
    with_tuple(
        ctx,
        (value, cut_ty),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, _| body(ctx),
    )
}

/// How a message names each thing a cut gives: the shell of the record,
/// and each field as the path to it.
fn piece_labels(ctx: &mut Ctx, cut_ty: &Value, place: &str) -> Elab<Vec<String>> {
    let Value::TupleTy(closure, _) = ctx.force(cut_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    Ok(binders
        .iter()
        .enumerate()
        .map(|(at, binder)| match at {
            0 => format!("the shell of {place}"),
            _ => format!("{place}.{}", ctx.text_of(binder.name)),
        })
        .collect())
}

/// LUS4019: a content that holds a token with no part is not cut below
/// part 1 (`lang.md` 2.10).
fn holds_no_part(
    ctx: &mut Ctx,
    made: &Move,
    cell: &Value,
    content: &Value,
    field: u32,
    place: &str,
) -> ElabError {
    // The token the content holds, by the type of its field.
    let held = held_value(ctx, content).ok().flatten();
    let token = held.and_then(|value| {
        let forced = ctx.force(cell).ok()?;
        let fields = crate::path::fields_of(ctx, &forced, &value).ok()??;
        let found = fields.into_iter().find(|one| one.number == field)?;
        Some(crate::tokens::type_text(ctx, &found.ty))
    });
    let token = token.unwrap_or_else(|| "token".to_string());
    let former = token.split('(').next().unwrap_or(&token).to_string();
    let binder = &made.binder;
    ElabError::of(
        Diagnostic::new(
            codes::ACCESS_NOT_WHOLE,
            ctx.loc(made.at),
            format!(
                "`{binder}` asks a field of `{place}`, whose access is below part 1: the content holds a `{former}`, which has no part"
            ),
        )
        .with_data("binder", Data::str(binder))
        .with_data("token", Data::str(token)),
    )
}

/// What the cut of an access to the record at `at`, holding `content`,
/// gives for each field, or why it is not cut.
fn pieces_of(
    ctx: &mut Ctx,
    (cell, at, part): (&Value, &Value, &Value),
    content: &Value,
) -> Elab<Result<Vec<CutPiece>, Refused>> {
    let access = ctx
        .cx()
        .signature()
        .builtins()
        .access
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let whole = applied(
        ctx,
        access,
        vec![cell.clone(), at.clone(), content.clone(), part.clone()],
    )?;
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    Ok(lus_core::check::tokens::cut_pieces(
        cx,
        levels,
        &mut locals,
        &whole,
        0,
    )?)
}

/// What stands for one piece of a mend, or why nothing does.
enum Part {
    /// The token, as the mend takes it.
    Found(TermId, TermId),
    /// The cell of that field is itself a record that was cut: it is mended
    /// first.
    Inner(Token),
    /// The cell of that field holds a content of class `*` where it is
    /// asked empty: it is forgotten first.
    Forget(Unused),
    /// No token in scope is the piece.
    Gone(String),
    /// The cell of that field holds another content than the record has
    /// there: what it holds and what is asked.
    Differs(String, String, String),
}

/// The unused token of a declared former whose address is `at`, by
/// conversion.
fn token_at(
    ctx: &mut Ctx,
    former: lus_core::ids::GlobalId,
    at: &Value,
) -> Elab<Option<(Unused, Vec<Value>)>> {
    for token in crate::tokens::unused(ctx)? {
        let Some(args) = arguments_of(ctx, &token.ty, former, 4)? else {
            continue;
        };
        let Some(address) = args.get(1) else {
            continue;
        };
        if crate::call::converts_as_is(ctx, address, at)? {
            return Ok(Some((token, args)));
        }
    }
    Ok(None)
}

/// The token in scope that is one piece of a mend to some content: the
/// access to the cell of a field, whose content is the one the record has
/// there, by conversion and then by a proof the token is cast along; or the
/// token a `tracked` field is, found as a request is (`lang.md` 2.10).
/// `empty` is true where the record is asked `.Uninit`.
fn piece(ctx: &mut Ctx, made: &Move, piece: &CutPiece, place: &str, empty: bool) -> Elab<Part> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(shell)) = (builtins.access, builtins.shell) else {
        return Err(made.error());
    };
    let origin = made.at;
    let field = ctx.text_of(piece.name);
    let text = format!("{place}.{field}");
    if !piece.cell {
        return Ok(
            match crate::tokens::meet(ctx, &text, &piece.ty, &[], origin)? {
                crate::tokens::Met::Found(term) => Part::Found(term, term),
                crate::tokens::Met::Gone(went) => Part::Gone(match went.is_empty() {
                    true => format!("no `{}` is in scope for its field `{field}`", {
                        crate::tokens::type_text(ctx, &piece.ty)
                    }),
                    false => went.join(", "),
                }),
            },
        );
    }
    let Some(wanted) = arguments_of(ctx, &piece.ty, access, 4)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let [cell, at, content, _] = wanted.as_slice() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some((token, args)) = token_at(ctx, access, at)? else {
        if let Some((inner, _)) = token_at(ctx, shell, at)? {
            return Ok(Part::Inner(Token::of(&inner)));
        }
        let went = crate::tokens::went_at(ctx, access, at)?;
        return Ok(Part::Gone(match went.is_empty() {
            true => format!("no access to `{text}` is in scope"),
            false => went.join(", "),
        }));
    };
    let Some(has) = args.get(2) else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let (path, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let held = crate::ctx::Ctx::force(ctx, has)?;
    if empty
        && held_value(ctx, &held)?.is_some()
        && crate::roles::class_here(ctx, cell)? == Class4::Many
    {
        return Ok(Part::Forget(token));
    }
    let content_ty = crate::equal_types::argument_type(ctx, &piece.ty, 2)?
        .ok_or(ElabError::Core(CoreError::Malformed))?;
    Ok(
        match same_by_proof(ctx, content, &held, &content_ty, origin)? {
            Rest4::Yes => Part::Found(path, path),
            Rest4::Cast(proof) => {
                match crate::equal_types::cast_along(ctx, origin, path, &ty, (2, content), proof)? {
                    Some((cast, _)) => Part::Found(cast, path),
                    None => return Err(made.error()),
                }
            }
            Rest4::Waits | Rest4::Differs => {
                let names = ctx.names();
                Part::Differs(field, ctx.show(&held, &names), ctx.show(content, &names))
            }
        },
    )
}

/// Whether every piece of a mend to this content is in scope as it stands:
/// each field holds what the content has there (`lang.md` 2.10). Nothing is
/// taken.
fn holds_every_piece(ctx: &mut Ctx, made: &Move, pieces: &[CutPiece], place: &str) -> Elab<bool> {
    let checkpoint = ctx.checkpoint();
    let uses = ctx.token_uses().len();
    let mut all = true;
    for one in pieces {
        let found = match one.cell {
            true => matches!(piece(ctx, made, one, place, false), Ok(Part::Found(..))),
            false => crate::tokens::holds(ctx, &one.ty)?,
        };
        if !found {
            all = false;
            break;
        }
    }
    ctx.rewind(checkpoint);
    let since = ctx.take_token_uses(uses);
    drop(since);
    Ok(all)
}

/// The mend of the access to a record from its shell and its fields
/// (`Form::Mend`), around what `body` makes (`lang.md` 2.10).
///
/// Which content the record is mended to: the one that is asked, where the
/// request fixes it; otherwise the content of the shell, where each field
/// holds what that content has; otherwise the constructor applied to the
/// fields as they are, with its erased fields found or decided. A mend to
/// another content than the shell has asks part 1.
fn mend(
    ctx: &mut Ctx,
    made: &Move,
    shell: &Token,
    asked: Option<&Value>,
    expected: &Value,
    body: Rest<'_>,
) -> Elab<TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(shell_former) = builtins.shell else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (shell_term, _, shell_ty) = crate::tokens::at_path(ctx, shell.root, &shell.steps, origin)?;
    let Some(args) = arguments_of(ctx, &shell_ty, shell_former, 4)? else {
        return Err(made.error());
    };
    let [cell, at, held, part] = args.as_slice() else {
        return Err(made.error());
    };
    let place = address_text(ctx, at);
    let ctor = match record_ctor(ctx, cell)? {
        None => return Err(made.error()),
        Some(Some((_, false))) => return Err(not_visible(ctx, made, cell, at, "whole")),
        Some(found) => found.map(|(ctor, _)| ctor),
    };
    let record = (cell, at, part);
    // The content the record is mended to, and the tokens that building it
    // took, by the number of their field.
    let mut built: Vec<(u32, TermId)> = Vec::new();
    let target = match asked {
        Some(asked) => asked.clone(),
        None => {
            let as_cut = match pieces_of(ctx, record, held)? {
                Ok(pieces) => holds_every_piece(ctx, made, &pieces, &place)?,
                Err(_) => false,
            };
            match as_cut {
                true => held.clone(),
                false => {
                    let empty = builtins
                        .uninit
                        .map(|uninit| Value::Ctor(uninit, std::rc::Rc::from(vec![cell.clone()])))
                        .ok_or(ElabError::Core(CoreError::BadId))?;
                    let cells = match pieces_of(ctx, record, &empty)? {
                        Ok(cells) => cells,
                        Err(_) => return Err(made.error()),
                    };
                    match as_they_are(ctx, made, (cell, ctor), &cells, &place)? {
                        Built::Empty => empty,
                        Built::Full(content, tokens) => {
                            built = tokens;
                            content
                        }
                        Built::Before(first) => {
                            return before(ctx, made, first, shell, asked, expected, body);
                        }
                    }
                }
            }
        }
    };
    let same = crate::call::converts_as_is(ctx, &target, held)?;
    if !same && !is_whole(ctx, part)? {
        let names = ctx.names();
        let shown = ctx.show(part, &names);
        let binder = &made.binder;
        return Err(ElabError::of(
            Diagnostic::new(
                codes::ACCESS_NOT_WHOLE,
                loc,
                format!(
                    "`{binder}` asks `{place}` whole with another content than it was cut with, which needs part 1: {shown} is here"
                ),
            )
            .with_data("binder", Data::str(binder))
            .with_data("part", Data::str(shown)),
        ));
    }
    let pieces = match pieces_of(ctx, record, &target)? {
        Ok(pieces) => pieces,
        Err(_) => return Err(made.error()),
    };
    let empty = is_uninit(ctx, &target)?;
    let mut parts = vec![shell_term];
    let mut taken = vec![shell_term];
    for one in &pieces {
        if let Some((_, term)) = built.iter().find(|(field, _)| *field == one.field) {
            parts.push(*term);
            continue;
        }
        match piece(ctx, made, one, &place, empty)? {
            Part::Found(term, path) => {
                parts.push(term);
                taken.push(path);
            }
            Part::Inner(inner) => {
                let first = First::Mend(inner);
                return before(ctx, made, first, shell, asked, expected, body);
            }
            Part::Forget(token) => {
                let first = First::Forget(token);
                return before(ctx, made, first, shell, asked, expected, body);
            }
            Part::Gone(why) => {
                let binder = &made.binder;
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::NO_ACCESS_HERE,
                        loc,
                        format!(
                            "`{binder}` asks `{place}` whole, and a field of it is not here: {why}"
                        ),
                    )
                    .with_data("binder", Data::str(binder)),
                ));
            }
            Part::Differs(field, has, wanted) => {
                let binder = &made.binder;
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::EQUALITY_HOLE_FAILS,
                        loc,
                        format!(
                            "`{binder}` asks the field `{field}` of `{place}` to hold `{wanted}`, and its cell holds `{has}`"
                        ),
                    )
                    .with_data("left", Data::str(has))
                    .with_data("right", Data::str(wanted))
                    .with_data("field", Data::str(field)),
                ));
            }
        }
    }
    let content = ctx.quote(&target)?;
    let range = ctx.cx_mut().store_mut().add_terms(&parts);
    let form = Form::Mend(content, range);
    let mended = match form_type_owing(ctx, form)? {
        Ok(found) => found,
        Err(_) => return Err(made.error()),
    };
    for path in taken {
        crate::tokens::used_by(ctx, path, loc, MEND);
    }
    let form = ctx.cx_mut().store_mut().add_form(form);
    let value = ctx.add(Term::Form(form), origin);
    let here = ctx.locals_len();
    let name = ctx.made_name(&format!("{place}.access"));
    let ty = ctx.quote(&mended)?;
    ctx.push_bound(None, name, mended, None);
    let rest = body(ctx);
    ctx.truncate_locals(here);
    Ok(binding(ctx, name, ty, Written::None, value, rest?, origin))
}

/// What comes before a mend.
enum First {
    /// The record in the cell of a field is mended.
    Mend(Token),
    /// The content of the cell of a field is forgotten.
    Forget(Unused),
}

/// A mend after another move: the record a field holds is mended, or the
/// content of a field is forgotten, and the mend is tried again under it.
fn before(
    ctx: &mut Ctx,
    made: &Move,
    first: First,
    shell: &Token,
    asked: Option<&Value>,
    expected: &Value,
    body: Rest<'_>,
) -> Elab<TermId> {
    let mut again = |ctx: &mut Ctx| mend(ctx, made, shell, asked, expected, &mut *body);
    match first {
        First::Mend(inner) => mend(ctx, made, &inner, None, expected, &mut again),
        First::Forget(token) => {
            let forgetting = crate::memory::Forgetting {
                root: token.root,
                steps: token.steps,
                at: made.at,
                otherwise: made.otherwise.clone(),
            };
            crate::memory::forget(ctx, &forgetting, &mut again)
        }
    }
}

/// What the fields of a record hold, as a content of the record.
enum Built {
    /// Every cell is `.Uninit`: so is the record.
    Empty,
    /// The constructor applied to the fields as they are: the content, and
    /// the token each `tracked` field took, by the number of its field.
    Full(Value, Vec<(u32, TermId)>),
    /// Another move comes first.
    Before(First),
}

/// The content a record has when it is mended from its fields as they are
/// (`lang.md` 2.10): the constructor applied to what the cells hold, with
/// each `tracked` field found and each erased field found or decided. A
/// record whose cells are all `.Uninit` is `.Uninit`. One with a cell
/// `.Uninit` beside a full one is no record: the error names the field.
fn as_they_are(
    ctx: &mut Ctx,
    made: &Move,
    (cell, ctor): (&Value, Option<CtorId>),
    cells: &[CutPiece],
    place: &str,
) -> Elab<Built> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(shell)) = (builtins.access, builtins.shell) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    // What each cell holds: `None` for `.Uninit`.
    let mut holds: Vec<(&CutPiece, Option<Value>)> = Vec::with_capacity(cells.len());
    for one in cells {
        let Some(wanted) = arguments_of(ctx, &one.ty, access, 4)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let Some(at) = wanted.get(1) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let Some((_, args)) = token_at(ctx, access, at)? else {
            if let Some((inner, _)) = token_at(ctx, shell, at)? {
                return Ok(Built::Before(First::Mend(Token::of(&inner))));
            }
            let field = ctx.text_of(one.name);
            let went = crate::tokens::went_at(ctx, access, at)?;
            let why = match went.is_empty() {
                true => format!("no access to `{place}.{field}` is in scope"),
                false => went.join(", "),
            };
            let binder = &made.binder;
            return Err(ElabError::of(
                Diagnostic::new(
                    codes::NO_ACCESS_HERE,
                    loc,
                    format!(
                        "`{binder}` asks `{place}` whole, and a field of it is not here: {why}"
                    ),
                )
                .with_data("binder", Data::str(binder)),
            ));
        };
        let Some(content) = args.get(2) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let value = held_value(ctx, content)?;
        if value.is_none() && !is_uninit(ctx, content)? {
            return Err(made.error());
        }
        holds.push((one, value));
    }
    if holds.iter().all(|(_, value)| value.is_none()) && !holds.is_empty() {
        return Ok(Built::Empty);
    }
    if let Some((one, _)) = holds.iter().find(|(_, value)| value.is_none()) {
        let field = ctx.text_of(one.name);
        let binder = &made.binder;
        return Err(ElabError::of(
            Diagnostic::new(
                codes::CELL_NOT_FULL,
                loc,
                format!(
                    "`{binder}` asks `{place}` whole, and `{place}.{field}` is uninit: a record is whole when each of its fields holds a value"
                ),
            )
            .with_data("path", Data::str(format!("{place}.{field}"))),
        ));
    }
    // The fields in the program are given, each as its cell holds it. A
    // cell whose type leaves other fields out holds them before the field.
    let mut terms: Vec<(String, TermId, Value)> = Vec::with_capacity(holds.len());
    for (one, value) in &holds {
        let Some(value) = value else {
            continue;
        };
        let value = match one.left_out {
            0 => value.clone(),
            left => lus_core::eval::project(ctx.cx(), value.clone(), left, one.name)?,
        };
        let term = ctx.quote(&value)?;
        let ty = crate::memory::type_of_value(ctx, &value)
            .ok_or(ElabError::Core(CoreError::Malformed))?;
        terms.push((ctx.text_of(one.name), term, ty));
    }
    let entries: Vec<(&str, Entry)> = terms
        .iter()
        .map(|(name, term, ty)| (name.as_str(), Entry::Term(*term, ty.clone())))
        .collect();
    let (value, tokens) = constructed(ctx, (cell, ctor), &entries, origin, place)?;
    let init = builtins.init.ok_or(ElabError::Core(CoreError::BadId))?;
    let content = Value::Ctor(init, std::rc::Rc::from(vec![cell.clone(), value]));
    Ok(Built::Full(content, tokens))
}

/// The value of a record of the type of a cell, with these fields given
/// and every other found: a constructor applied, a tuple, or a value with
/// the parameters of its type left out, which are found too (`lang.md` 2.3
/// and 4.6). It gives the value, and the token each `tracked` field took.
fn constructed(
    ctx: &mut Ctx,
    (cell, ctor): (&Value, Option<CtorId>),
    entries: &[(&str, Entry)],
    origin: Origin,
    place: &str,
) -> Elab<(Value, Vec<(u32, TermId)>)> {
    let what = format!("the mend of `{place}`");
    let tokens_of = |ctx: &Ctx, given: &crate::call::Given| -> Vec<(u32, TermId)> {
        given
            .binders
            .iter()
            .zip(&given.terms)
            .enumerate()
            .filter(|(_, (binder, _))| {
                entries
                    .iter()
                    .all(|(name, _)| *name != ctx.text_of(binder.name))
                    && binder.written != Written::Ghost
            })
            .map(|(at, (_, term))| (u32::try_from(at).unwrap_or(u32::MAX), *term))
            .collect()
    };
    match ctx.force(cell)? {
        Value::TypeCon(type_con, args) => {
            let Some(ctor) = ctor else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let decl = ctx
                .cx()
                .signature()
                .ctor(ctor)
                .copied()
                .ok_or(ElabError::Core(CoreError::BadId))?;
            let binders = Binders {
                env: lus_core::value::Env::empty().extend(args.iter().cloned()),
                telescope: decl.fields,
            };
            debug_assert_eq!(decl.type_con, type_con);
            let given = apply_binders(ctx, &binders, entries, origin, &what)?;
            decided_now(ctx, &given, origin, place)?;
            let mut whole: Vec<Value> = args.to_vec();
            whole.extend(given.values.iter().cloned());
            let tokens = tokens_of(ctx, &given);
            Ok((Value::Ctor(ctor, whole.into()), tokens))
        }
        Value::TupleTy(closure, _) => {
            let list = ctx
                .cx()
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            if !lus_core::check::tokens::leaves_out(&list) {
                let binders = Binders::of(&closure);
                let given = apply_binders(ctx, &binders, entries, origin, &what)?;
                decided_now(ctx, &given, origin, place)?;
                let tokens = tokens_of(ctx, &given);
                let ty = Lazy::ready(cell.clone());
                return Ok((Value::Tuple(ty, given.values.into()), tokens));
            }
            // The parameters left out are found from the fields.
            let Some((last, left)) = list.split_last() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let mut env = closure.env.clone();
            let mut values = Vec::with_capacity(list.len());
            for binder in left {
                let ty = ctx.eval_in(&env, binder.ty)?;
                let was = ctx.set_erased(crate::ctx::ErasedAs::Argument);
                let fresh = ctx.fresh_meta(&ty, origin);
                ctx.set_position(was);
                let (_, value) = fresh?;
                env = env.push(value.clone());
                values.push(value);
            }
            let inner = ctx.eval_in(&env, last.ty)?;
            let (value, tokens) = constructed(ctx, (&inner, ctor), entries, origin, place)?;
            values.push(value);
            let ty = Lazy::ready(cell.clone());
            let _: &Closure = &closure;
            Ok((Value::Tuple(ty, values.into()), tokens))
        }
        _ => Err(ElabError::Core(CoreError::Malformed)),
    }
}

/// Decides each proof a mend leaves to the checker where the mend stands
/// (`lang.md` 2.10): the record is checked in one go, where the whole is
/// asked, and a field that does not hold is the error there, by its name.
/// A goal that still mentions an unknown is decided with the holes of the
/// definition.
fn decided_now(ctx: &mut Ctx, given: &crate::call::Given, origin: Origin, place: &str) -> Elab<()> {
    for ((binder, value), ty) in given.binders.iter().zip(&given.values).zip(&given.types) {
        if !matches!(ctx.force(value)?, Value::Flex(..)) {
            continue;
        }
        let ty = ctx.force(ty)?;
        if crate::holes::decides_a_hole(ctx.cx(), &ty, 0).is_none() {
            continue;
        }
        match ctx.ask(&ty, origin)? {
            crate::holes::Asked::Proved(proof) => {
                let proof = ctx.eval(proof)?;
                ctx.unify(origin, &proof, value)?;
            }
            crate::holes::Asked::Waits(_) => {}
            crate::holes::Asked::Refuted(error) => {
                let field = ctx.text_of(binder.name);
                let loc = ctx.loc(origin);
                let mut found = crate::holes::diagnostic(loc, &error);
                found.message = format!(
                    "the field `{field}` of `{place}` does not hold where the record is asked whole: {}",
                    error.message
                );
                return Err(ElabError::of(found.with_data("field", Data::str(field))));
            }
        }
    }
    Ok(())
}

// ---- parts -----------------------------------------------------------------------

/// What is left of the part `held` when the part `wanted` is taken of it,
/// when `held` is more: the difference of two literals, or the other part
/// of a sum that `wanted` is one part of (`lang.md` 4.6). `None` when
/// `held` is not known to be more.
pub fn rest_of(ctx: &mut Ctx, wanted: &Value, held: &Value) -> Elab<Option<Value>> {
    let literal = |ctx: &mut Ctx, value: &Value| -> Elab<Option<Rational>> {
        Ok(match ctx.force(value)? {
            Value::Rigid(Head::Form(form), spine) if spine.is_empty() => match &*form {
                FormValue::Part(part) => Some(part.clone()),
                _ => None,
            },
            _ => None,
        })
    };
    if let (Some(asked), Some(here)) = (literal(ctx, wanted)?, literal(ctx, held)?) {
        let rest = here.add(&asked.negate());
        return Ok(rest
            .is_positive()
            .then(|| lus_core::eval::form_value(FormValue::Part(rest))));
    }
    let part_sum = ctx.cx().signature().builtins().part_sum;
    if let Value::Rigid(Head::Global(id), spine) = ctx.force(held)?
        && Some(id) == part_sum
        && let [lus_core::value::Elim::App(args)] = spine.as_slice()
        && let [one, other] = args.as_ref()
    {
        if crate::call::converts_as_is(ctx, wanted, one)? {
            return Ok(Some(other.clone()));
        }
        if crate::call::converts_as_is(ctx, wanted, other)? {
            return Ok(Some(one.clone()));
        }
    }
    Ok(None)
}

/// The split of an access by part (`split_part` of `memory.lus`), around
/// what `body` makes: two accesses at the same address, with the same
/// content, whose parts sum to its part (`lang.md` 4.6). `parts` are the
/// two parts, and with none the access is split in two halves. The split
/// asks `Splits(T)` (`lang.md` 3.7), decided here: a content that holds a
/// token with no part is not shared (LUS4019).
fn split(
    ctx: &mut Ctx,
    made: &Move,
    token: &Token,
    parts: Option<(&Value, &Value)>,
    expected: &Value,
    body: Rest<'_>,
) -> Elab<TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(split_part), Some(part), Some(part_half)) = (
        builtins.access,
        builtins.split_part,
        builtins.part,
        builtins.part_half,
    ) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (path, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let Some(args) = arguments_of(ctx, &ty, access, 4)? else {
        return Err(made.error());
    };
    let [cell, at, _, held] = args.as_slice() else {
        return Err(made.error());
    };
    let place = address_text(ctx, at);
    let (first, second) = match parts {
        Some((first, second)) => (first.clone(), second.clone()),
        None => {
            let half = applied(ctx, part_half, vec![held.clone()])?;
            let half = ctx.force(&half)?;
            (half.clone(), half)
        }
    };
    let part_ty = ctx.add(Term::Global(part), origin);
    let part_ty = ctx.eval(part_ty)?;
    let mut entries = vec![
        ("p", Entry::Term(ctx.quote(&first)?, part_ty.clone())),
        ("q", Entry::Term(ctx.quote(&second)?, part_ty)),
        ("access", Entry::Term(path, ty.clone())),
    ];
    if let Some(splits) = builtins.splits {
        let goal = applied(ctx, splits, vec![cell.clone()])?;
        match ctx.ask(&goal, origin)? {
            crate::holes::Asked::Proved(proof) => {
                entries.push(("splits", Entry::Term(proof, goal)));
            }
            crate::holes::Asked::Waits(_) => {}
            crate::holes::Asked::Refuted(error) => {
                let binder = &made.binder;
                let mut found = crate::holes::diagnostic(loc, &error);
                found.code = codes::ACCESS_NOT_WHOLE;
                found.message = format!(
                    "`{binder}` asks a part of the access to `{place}`, which is not shared: {}",
                    error.message
                );
                return Err(ElabError::of(found.with_data("binder", Data::str(binder))));
            }
        }
    }
    let floor = ctx.request_floor();
    let called = crate::call::apply_named(ctx, split_part, &entries, origin, SPLIT)?;
    crate::tokens::settle_statement(ctx, floor)?;
    crate::tokens::used_by(ctx, path, loc, SPLIT);
    let labels = vec![place.clone(), place.clone()];
    let name = ctx.made_name(&format!("{place}.parts"));
    with_tuple(
        ctx,
        (called.term, called.result),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, _| body(ctx),
    )
}

/// The join of two parts of one address (`join_part` of `memory.lus`),
/// around what `body` makes: one access whose part is their sum
/// (`lang.md` 4.6).
fn join(
    ctx: &mut Ctx,
    made: &Move,
    left: &Token,
    right: &Token,
    expected: &Value,
    body: Rest<'_>,
) -> Elab<TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(join_part)) = (builtins.access, builtins.join_part) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (left_path, _, left_ty) = crate::tokens::at_path(ctx, left.root, &left.steps, origin)?;
    let (right_path, _, right_ty) = crate::tokens::at_path(ctx, right.root, &right.steps, origin)?;
    let place = match arguments_of(ctx, &left_ty, access, 4)?
        .as_deref()
        .and_then(|args| args.get(1))
    {
        Some(at) => address_text(ctx, at),
        None => return Err(made.error()),
    };
    let entries = [
        ("left", Entry::Term(left_path, left_ty)),
        ("right", Entry::Term(right_path, right_ty)),
    ];
    let floor = ctx.request_floor();
    let called = crate::call::apply_named(ctx, join_part, &entries, origin, JOIN)?;
    crate::tokens::settle_statement(ctx, floor)?;
    // The sum of two literals is a literal.
    let result = ctx.force(&called.result)?;
    crate::tokens::used_by(ctx, left_path, loc, JOIN);
    crate::tokens::used_by(ctx, right_path, loc, JOIN);
    let labels = vec![place.clone()];
    let name = ctx.made_name(&format!("{place}.parts"));
    with_tuple(
        ctx,
        (called.term, result),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, _| body(ctx),
    )
}

// ---- arrays ----------------------------------------------------------------------

/// A move that takes one access and gives one back: a call of a `tracked
/// function` of `memory.lus` with the token as its `access`, and these
/// other entries, around what `body` makes. What it gives is in scope with
/// no name, at the address it was at.
fn one_token(
    ctx: &mut Ctx,
    made: &Move,
    token: &Token,
    (global, name): (Option<lus_core::ids::GlobalId>, &str),
    entries: &[(&str, TermId, Value)],
    expected: &Value,
    body: Rest<'_>,
) -> Elab<TermId> {
    let (Some(global), Some(access)) = (global, ctx.cx().signature().builtins().access) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (path, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let place = match arguments_of(ctx, &ty, access, 4)?
        .as_deref()
        .and_then(|args| args.get(1))
    {
        Some(at) => address_text(ctx, at),
        None => return Err(made.error()),
    };
    let mut given: Vec<(&str, Entry)> = entries
        .iter()
        .map(|(name, term, ty)| (*name, Entry::Term(*term, ty.clone())))
        .collect();
    given.push(("access", Entry::Term(path, ty)));
    let floor = ctx.request_floor();
    let called = match crate::call::apply_named(ctx, global, &given, origin, name) {
        Ok(called) => called,
        // The token is not what the move takes: the request has its error.
        Err(ElabError::Mismatch(_)) => return Err(made.error()),
        Err(other) => return Err(other),
    };
    crate::tokens::settle_statement(ctx, floor)?;
    crate::tokens::used_by(ctx, path, loc, name);
    let labels = vec![place.clone()];
    let bound = ctx.made_name(&format!("{place}.{name}"));
    with_tuple(
        ctx,
        (called.term, called.result),
        bound,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, _| body(ctx),
    )
}

/// Forgets each full cell of an array of a type of class `*`, around what
/// `body` makes: one call of `forget_at` of `memory.lus` for each
/// (`lang.md` 2.10). The cells are known one by one: the array has a closed
/// number of them, and the content at each index computes.
fn forget_cells(
    ctx: &mut Ctx,
    made: &Move,
    token: &Token,
    expected: &Value,
    body: Rest<'_>,
) -> Elab<TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(content_at), Some(nat)) =
        (builtins.access, builtins.content_at, builtins.nat)
    else {
        return Err(made.error());
    };
    let origin = made.at;
    let (_, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let Some(args) = arguments_of(ctx, &ty, access, 4)? else {
        return Err(made.error());
    };
    let [cell, _, content, _] = args.as_slice() else {
        return Err(made.error());
    };
    let Value::Array(parts) = ctx.force(cell)? else {
        return Err(made.error());
    };
    let Some(cells) = held_value(ctx, content)? else {
        return Err(made.error());
    };
    let Value::Nat(count) = ctx.force(&parts.1)? else {
        return Err(made.error());
    };
    let Ok(count) = u32::try_from(count) else {
        return Err(made.error());
    };
    // The first full cell is forgotten, and the rest after it, in the
    // content the call left.
    for at in 0..count {
        let index = Value::Nat(at.into());
        let held = applied(
            ctx,
            content_at,
            vec![parts.0.clone(), cells.clone(), index.clone()],
        )?;
        let held = ctx.force(&held)?;
        if is_uninit(ctx, &held)? {
            continue;
        }
        if held_value(ctx, &held)?.is_none() {
            return Err(made.error());
        }
        let index = ctx.quote(&index)?;
        let nat_ty = Value::TypeCon(nat, std::rc::Rc::from(Vec::new()));
        let forget_at = builtins.forget_at;
        return one_token(
            ctx,
            made,
            token,
            (forget_at, "forget_at"),
            &[("i", index, nat_ty)],
            expected,
            body,
        );
    }
    body(ctx)
}
