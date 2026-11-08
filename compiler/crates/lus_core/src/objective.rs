//! `Objective` (`lang.md` 3.8): whether a type depends on what a thread
//! has seen. It is decided by looking at the type, and no class is
//! objective by itself: `Decision(In(v))` is of class `free` and holds a fact of
//! one thread.
//!
//! - an `At(Q, v)` is objective, whatever `Q` is;
//! - a declared type of the library is what the library says of it by name.
//!   Any other declared type is objective when its class is `ghost` or `free`, a
//!   fact of no thread or bytes, and is not when it is `linear` or `tracked`;
//! - a `type` and a tuple type of any class are objective when the type of
//!   every field of every constructor is, the erased fields included, `Self`
//!   counting as one that is: the former at all the same parameters;
//! - a function type and a sort are objective;
//! - an `Array(T, n)` is objective when `T` is;
//! - a `match` that does not reduce is objective when each of its branches
//!   is;
//! - a type variable of any sort, an application of a variable or of a
//!   projection, and a call that does not reduce are not decided: a fact
//!   `Objective` of that part in scope answers.
//!
//! A type of sort `proposition` is objective by its sort, before any of
//! this is read.
//!
//! Held at `ghost`, as what a lambda captures is, a declared type of class
//! `tracked` counts as objective, and a fact `Capturable` of a part answers
//! as well (`lang.md` 2.5).

use crate::class::{Class4, Locals};
use crate::eval::Cx;
use crate::level::LevelGraph;
use crate::value::Value;
use crate::walk::{Rules, SelfAt, Walk, argument_of};
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, Name};
use lus_term::library::Known;

/// What `Objective` says of a type.
#[derive(Clone, Debug)]
pub enum Objective<'r> {
    /// The type is objective.
    Yes,
    /// It is not: it is, or it holds, this type, which says what its thread
    /// has seen or is of one thread.
    No(Part<'r>),
    /// It is not decided: this part of it is a type variable or an
    /// application of a variable, and the fact `Objective` of that part
    /// decides it.
    Open(Part<'r>),
}

impl<'r> Objective<'r> {
    /// Whether the type is objective.
    pub fn is_yes(&self) -> bool {
        matches!(self, Objective::Yes)
    }
}

/// A part of a type that was asked about.
///
/// # Invariants
///
/// `ty` stands under the variables `under` names, past those of the type that
/// was asked about, and `path` is the name of each field the walk entered to
/// reach it. Both are outermost first.
///
/// # Called by
///
/// [`objective`], [`objective_captured`].
#[derive(Clone, Debug)]
pub struct Part<'r> {
    /// The part.
    pub ty: Value<'r>,
    /// The names of the variables it stands under, past the ones of the
    /// type that was asked about, the outermost first.
    pub under: Vec<Name>,
    /// Where it stands in the type that was asked about: the name of each
    /// field the walk went into, the outermost first.
    pub path: Vec<Name>,
}

/// Whether the type `ty`, which stands under `locals`, is objective.
///
/// `known` holds the type of each fact of the form `Objective(P)` in scope,
/// or of a function type that ends in one: a part that the rules do not
/// decide is objective when one of them says so at an instance (`lang.md`
/// section 3). `levels` takes the edges that comparing two types records.
///
/// # Cost
///
/// Runs [`crate::walk::Walk::judge`] once over `ty`: one walk over the formation
/// of the type, which forces it and reads each field of each constructor it
/// reaches, up to the limits of that walk. It stops at the first part that is
/// not objective. Where a fact may settle a part, it makes one conversion for
/// each of the facts in `known`, so the facts in scope multiply the cost of
/// every part. `ty` is cloned once, and sharing keeps that cheap.
///
/// # Mirrors
///
/// `lus_kernel::objective::objective` checks this again: a content any thread
/// opens does not depend on what a thread has seen (`lang.md` 3.8).
///
/// # Called by
///
/// `lus_elab::holes::Decide::objective_hole`.
pub fn objective<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
    known: &[Value<'r>],
) -> Result<Objective<'r>, CoreError> {
    let mut walk = Walk::new(
        cx,
        levels,
        locals,
        Judge {
            known,
            held_at_zero: false,
        },
    );
    walk.judge(*ty, 0)
}

/// Whether a value of the type `ty`, captured by a lambda, is objective
/// there (`lang.md` 2.5): as [`objective`], but the value is held at `ghost`,
/// and a token held at `ghost` is no resource and gives no fact, so a declared
/// type of class `tracked` counts as objective.
///
/// # Cost
///
/// The same as [`objective`]: one [`crate::walk::Walk::judge`] over `ty`, with
/// `known` compared at every part a fact may settle.
///
/// # Mirrors
///
/// `lus_kernel::objective::captured` checks this again: what a lambda captures
/// is objective, held as a ghost (`lang.md` 2.5).
///
/// # Called by
///
/// `crate::check::usage::Walk::facts_mentioned`, for each lambda that captures a value;
/// `lus_elab::holes::Decide::objective_hole`, for a goal of Capturable.
pub fn objective_captured<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
    known: &[Value<'r>],
) -> Result<Objective<'r>, CoreError> {
    let mut walk = Walk::new(
        cx,
        levels,
        locals,
        Judge {
            known,
            held_at_zero: true,
        },
    );
    walk.judge(*ty, 0)
}

/// The `P` of a type that is `Objective(P)`, which is what a fact in scope
/// says is objective.
///
/// # Cost
///
/// One [`crate::walk::argument_of`]: a force of `ty` that does not unfold the
/// former, and at most one more force to the head. It reads the one argument and
/// walks nothing else.
///
/// # Mirrors
///
/// `lus_kernel::objective::objective_of` checks this again: the P of a fact
/// Objective(P) (`lang.md` 3.8).
///
/// # Called by
///
/// `lus_elab::holes::shape_of`.
pub fn objective_of<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    argument_of(
        cx,
        cx.signature().builtins().global(Known::PreludeObjective),
        ty,
        rec,
    )
}

/// The `P` of a type that is `Capturable(P)` or `Objective(P)`: what a fact
/// in scope says is objective held at `ghost`.
///
/// # Cost
///
/// At most two [`crate::walk::argument_of`], each a force of `ty` that does
/// not unfold the former.
///
/// # Mirrors
///
/// `lus_kernel::objective::captured_of` checks this again: the P of a fact
/// a capture at 0 reads (`lang.md` 2.5, 3.8).
///
/// # Called by
///
/// `lus_elab::holes::shape_of`.
pub fn capturable_of<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let former = cx.signature().builtins().global(Known::PreludeCapturable);
    match argument_of(cx, former, ty, rec)? {
        Some(of) => Ok(Some(of)),
        None => objective_of(cx, ty, rec),
    }
}

/// The rules of `Objective`: the type of each fact of its form in scope.
struct Judge<'k, 'r> {
    known: &'k [Value<'r>],
    /// Whether the value is held at `ghost`, as what a lambda captures is.
    held_at_zero: bool,
}

/// A part of the type where the walk stands.
fn part<'r>(walk: &Walk<'_, 'r, Judge<'_, 'r>>, ty: Value<'r>) -> Part<'r> {
    Part {
        ty,
        under: walk.under(),
        path: walk.path(),
    }
}

impl<'r> Rules<'r> for Judge<'_, 'r> {
    type Answer = Objective<'r>;

    const SELF_AT: SelfAt = SelfAt::All;

    fn neutral() -> Objective<'r> {
        Objective::Yes
    }

    fn goes_on(_: &Walk<'_, 'r, Self>, answer: &Objective<'r>) -> bool {
        answer.is_yes()
    }

    /// A type of sort `proposition` is objective whatever it is made of, with
    /// no look inside and no fact (`lang.md` 3.8): no fact of one thread is a
    /// proposition, and a field of a `proposition type` is a proposition, a
    /// value its indices fix, or of a type that is objective (`lang.md`
    /// 2.4). That covers a variable `P: proposition Type`, a relation of an
    /// instance, `order.Less(a, b)`, and a call that does not reduce whose
    /// definition declares `-> proposition Type`.
    fn by_sort(
        walk: &mut Walk<'_, 'r, Self>,
        ty: &Value<'r>,
        _: u32,
    ) -> Result<Option<Objective<'r>>, CoreError> {
        Ok(walk.is_proposition(ty)?.then_some(Objective::Yes))
    }

    /// A fact in scope says it of the whole type, whatever it is made of.
    /// Held at `ghost`, a fact `Capturable` says it too.
    fn fact(walk: &mut Walk<'_, 'r, Self>, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
        let builtins = *walk.cx.signature().builtins();
        let known = walk.rules.known;
        if walk.said(builtins.global(Known::PreludeObjective), known, ty, rec)? {
            return Ok(true);
        }
        if !walk.rules.held_at_zero {
            return Ok(false);
        }
        walk.said(builtins.global(Known::PreludeCapturable), known, ty, rec)
    }

    fn declared(
        walk: &mut Walk<'_, 'r, Self>,
        id: GlobalId,
        _: &[Value<'r>],
        whole: Value<'r>,
        _: u32,
    ) -> Result<Objective<'r>, CoreError> {
        // A token held at `ghost` is no resource and gives no fact.
        if walk.rules.held_at_zero && walk.class(&whole)? == Class4::Tracked {
            return Ok(Objective::Yes);
        }
        // What the library says by name comes before the class: an `Access`
        // is not objective, and neither is what holds one.
        let signature = walk.cx.signature();
        let by_name = match signature.builtins().global(Known::AtomicAt) == Some(id) {
            true => Some(true),
            false => signature.objective_by_name(id),
        };
        match by_name {
            Some(true) => return Ok(Objective::Yes),
            Some(false) => return Ok(Objective::No(part(walk, whole))),
            None => {}
        }
        if signature.global(id).ok_or(CoreError::BadId)?.has_body() {
            return Ok(Objective::Open(part(walk, whole)));
        }
        // Any other declared type: bytes and a fact are of no thread, and a
        // token or a value used once is taken to be of one.
        Ok(match walk.class(&whole)? {
            Class4::Zero | Class4::Many => Objective::Yes,
            Class4::Tracked | Class4::One => Objective::No(part(walk, whole)),
            Class4::Unknown => Objective::Open(part(walk, whole)),
        })
    }

    /// A function type holds no token: a lambda captures nothing that is not
    /// objective (`lang.md` 2.5).
    fn function(
        _: &mut Walk<'_, 'r, Self>,
        _: &Value<'r>,
        _: u32,
    ) -> Result<Option<Objective<'r>>, CoreError> {
        Ok(Some(Objective::Yes))
    }

    fn leaf(
        walk: &mut Walk<'_, 'r, Self>,
        whole: Value<'r>,
        _: u32,
    ) -> Result<Objective<'r>, CoreError> {
        Ok(Objective::Open(part(walk, whole)))
    }
}
