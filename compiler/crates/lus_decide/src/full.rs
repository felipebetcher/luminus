//! `Full(content)`, the goal form a read asks (`lang.md` 3.1): a content is
//! full when it is `.Init(v)` of some `v`.
//!
//! The goal holds when the steps of the contents, and then the closure over
//! the `Eq` hypotheses in scope, bring the content to a constructor `.Init`
//! ([`contents::full_content`]). The proof is then the one constructor of `Full`,
//! `.Full(v): Full(.Init(v))`, carried along the equation the steps proved by
//! `cast` of the prelude. So what comes out is a term the core types like any
//! other, and nothing here is trusted.

use lus_core::error::CoreError;
use lus_core::eval::{Cx, force_at};
use lus_core::ids::{Ix, Lvl, Name, Origin, TermId};
use lus_core::library::Known;
use lus_core::quote::{QuoteMode, quote_at};
use lus_core::term::{Binder, Term, Written};
use lus_core::value::Value;

use crate::contents::{self, Scope};

/// The type `T` and the content `c` of a goal `Full(T, c)`, or `None` when
/// the type is no such goal.
pub fn full_goal(cx: &Cx, goal: &Value) -> Result<Option<(Value, Value)>, CoreError> {
    let Some(full) = cx.signature().builtins().type_con(Known::PreludeFull) else {
        return Ok(None);
    };
    Ok(match force_at(cx, goal.clone(), 0)? {
        Value::TypeCon(id, args) if id == full => match args.as_ref() {
            [ty, content] => Some((ty.clone(), content.clone())),
            _ => None,
        },
        _ => None,
    })
}

/// A proof of the goal `Full(T, content)` under the binders of the scope,
/// or `None` when the type is no such goal or the content is not known to be
/// full: it is `.Uninit`, or stuck on something no step reaches.
///
/// A content is full when it is `.Init(v)` and every cell of every array in
/// `v` is full (`lang.md` 3.1). This finds `v` and the proof that the
/// content is `.Init(v)`; who asks proves `Filled(T, v)` and gives it to
/// [`proof`].
pub fn decide(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    goal: &Value,
) -> Result<Option<Found>, CoreError> {
    let Some((ty, content)) = full_goal(cx, goal)? else {
        return Ok(None);
    };
    let Some((value, same)) = contents::full_content(cx, scope, &content)? else {
        return Ok(None);
    };
    Ok(Some(Found {
        ty,
        content,
        value,
        same,
        depth: scope.depth(),
    }))
}

/// What the steps found of a content: the value it holds, and the proof
/// that it is `.Init` of that value, under `depth` binders.
pub struct Found {
    /// The type of the cell.
    pub ty: Value,
    /// The content.
    pub content: Value,
    /// The value it holds.
    pub value: Value,
    /// The proof of `Eq(content, .Init(value))`.
    pub same: TermId,
    /// How many binders the terms stand under.
    pub depth: Lvl,
}

/// The proof of `Full(T, content)` from what the steps found and a proof
/// `filled` of `Filled(T, value)`, the second field of `.Full`. It is
/// `None` over a `Full` that is declared with the value alone.
pub fn proof(
    cx: &mut Cx,
    found: &Found,
    filled: Option<TermId>,
) -> Result<Option<TermId>, CoreError> {
    let (ty, content, value, same) = (&found.ty, &found.content, &found.value, found.same);
    let builtins = *cx.signature().builtins();
    let (Some(full), Some(full_of), Some(init), Some(held), Some(sym), Some(cast)) = (
        builtins.type_con(Known::PreludeFull),
        builtins.ctor(Known::PreludeFullCtorFull),
        builtins.ctor(Known::PreludeContentCtorInit),
        builtins.type_con(Known::PreludeContent),
        builtins.global(Known::PreludeSym),
        builtins.global(Known::PreludeCast),
    ) else {
        return Ok(None);
    };
    let depth = found.depth;
    let quote =
        |cx: &mut Cx, depth: Lvl, value: &Value| quote_at(cx, depth, value, QuoteMode::Folded, 0);
    let (cell, read, written) = (
        quote(cx, depth, ty)?,
        quote(cx, depth, value)?,
        quote(cx, depth, content)?,
    );
    // `Content(T)`, `.Init(v)` and `.Full(v)`, which is a `Full(.Init(v))`.
    let of = app(cx, Term::TypeCon(held), &[cell]);
    let from = app(cx, Term::Ctor(init), &[cell, read]);
    let proved = match filled {
        Some(filled) => app(cx, Term::Ctor(full_of), &[cell, read, filled]),
        None => app(cx, Term::Ctor(full_of), &[cell, read]),
    };
    // function (x: Content(T)) { Full(T, x) }
    let under = Lvl(depth.0.checked_add(1).ok_or(CoreError::TooDeep)?);
    let cell_under = quote(cx, under, ty)?;
    let hole = cx.store_mut().add(Term::Var(Ix(0)), Origin::CHECKER);
    let family = app(cx, Term::TypeCon(full), &[cell_under, hole]);
    let binder = Binder::new(Name(0), of, Written::None, false);
    let telescope = cx.store_mut().add_telescope(&[binder]);
    let family = cx
        .store_mut()
        .add(Term::Lam(telescope, family), Origin::CHECKER);
    // The steps proved `Eq(content, .Init(v))`, and the cast goes from
    // `.Init(v)` to the content.
    let back = app(cx, Term::Global(sym), &[of, written, from, same]);
    let args = [of, from, written, family, proved, back];
    Ok(Some(app(cx, Term::Global(cast), &args)))
}

/// The value each side of a split of the goal `Full(T, content)` holds, in
/// the order [`by_sides`] reads them, with `T`: what every side gives where
/// the steps reach `.Init` on each side, though not of one value (`lang.md`
/// 3.1). `None` where a side gives no `.Init`.
pub fn side_values(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    goal: &Value,
) -> Result<Option<(Value, Vec<Value>)>, CoreError> {
    let Some((ty, content)) = full_goal(cx, goal)? else {
        return Ok(None);
    };
    let names = *scope.names;
    let tree = match contents::reach(cx, scope, &content, names.init)? {
        contents::Reach::Holds { tree, .. } => tree,
        _ => return Ok(None),
    };
    let mut values = Vec::new();
    let found = contents::by_sides(cx, scope, &tree, goal, &mut |cx, _, normal, same| {
        let Some(value) = contents::init_value(cx, &names, &normal.term)? else {
            return Ok(None);
        };
        values.push(value);
        // What is built here is thrown away: it only says that every side
        // gave a value.
        Ok(Some(same))
    })?;
    Ok(found.map(|_| (ty, values)))
}

/// A proof of the goal `Full(T, content)` where a split gives each side
/// `.Init` of a value of its own (`lang.md` 3.1): the `match` of the split,
/// with `.Full` of the side's value in each branch, cast along the steps of
/// that side. `filled` holds the proof of `Filled(T, v)` of the value `v` of
/// each side, in the order [`side_values`] gave them, as a value of the
/// scope of the question.
pub fn by_sides(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    goal: &Value,
    filled: &[Value],
) -> Result<Option<TermId>, CoreError> {
    let Some((ty, content)) = full_goal(cx, goal)? else {
        return Ok(None);
    };
    let names = *scope.names;
    let tree = match contents::reach(cx, scope, &content, names.init)? {
        contents::Reach::Holds { tree, .. } => tree,
        _ => return Ok(None),
    };
    let mut proofs = filled.iter();
    contents::by_sides(cx, scope, &tree, goal, &mut |cx, scope, normal, same| {
        let (Some(value), Some(proof)) = (
            contents::init_value(cx, &names, &normal.term)?,
            proofs.next(),
        ) else {
            return Ok(None);
        };
        let depth = scope.depth();
        let filled = quote_at(cx, depth, proof, QuoteMode::Folded, 0)?;
        let found = Found {
            ty: ty.clone(),
            content: content.clone(),
            value,
            same,
            depth,
        };
        self::proof(cx, &found, Some(filled))
    })
}

/// A head applied to every argument.
fn app(cx: &mut Cx, head: Term, args: &[TermId]) -> TermId {
    let head = cx.store_mut().add(head, Origin::CHECKER);
    let range = cx.store_mut().add_terms(args);
    cx.store_mut().add(Term::App(head, range), Origin::CHECKER)
}
