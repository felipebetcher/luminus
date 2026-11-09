//! What is chosen at compile time belongs to a definition (`lang.md` 2.15).
//!
//! A key, a `Type` binder and a binder of a family of types of a function
//! that runs are chosen where the function is compiled: a definition is
//! compiled once per choice, and a call jumps to its copy. A definition at
//! the top level or a declared function is what is compiled, so only the
//! first binders it opens carry a choice. [`chosen`] says which binders do;
//! the kernel checks where such a binder stands (`docs/compiler.md` 3.5).
//!
//! A `ghost function` and a tracked function are never compiled, so nothing of
//! theirs is chosen. Neither is anything in what the checker runs: there a
//! binder written `constant T` is a binder of that function, and no key.

use crate::eval::{Cx, close_body, force_at};
use crate::value::Value;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::Lvl;
use lus_term::term::Binder;

/// What a binder chosen at compile time is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Chosen {
    /// A key, `n: constant T`.
    Key,
    /// A `Type` binder, `T: Type`.
    Type,
    /// A binder of a family of types, `F: function (n: u64) -> Type`.
    Family,
}

/// Whether a binder of a function that runs is chosen at compile time
/// (`lang.md` 2.15): a key, or a binder whose type is a sort or a function
/// type that ends in one. `ty` is the type of the binder where it stands,
/// past `depth` variables.
///
/// # Cost
///
/// A key answers at once. Otherwise it forces `ty` once with [`force_at`], then
/// goes one `Pi` at a time down a function type: for each it allocates a vector
/// of fresh variables as wide as the telescope, evaluates the result with
/// [`close_body`] and forces it. The loop stops at the first type that is not a
/// `Pi`, and past [`MAX_DEPTH`] `Pi`s it is `TooDeep`. It is linear in the
/// number of binders on the curried path plus what those evaluations cost, and
/// it does not read inside the binders' own types.
///
/// # Invariants
///
/// Never writes to the store. `depth` must be the number of variables `ty`
/// stands under, since the fresh variables it opens start there.
///
/// # Called by
///
/// `crate::check::expansion`, [`is_chosen`].
pub(crate) fn chosen<'r>(
    cx: &Cx<'r>,
    binder: &Binder,
    ty: &Value<'r>,
    depth: Lvl,
    rec: u32,
) -> Result<Option<Chosen>, CoreError> {
    if binder.key {
        return Ok(Some(Chosen::Key));
    }
    let mut at = force_at(cx, *ty, rec)?;
    let mut level = depth.0;
    let mut family = false;
    for _ in 0..MAX_DEPTH {
        at = match at {
            Value::Sort(..) if family => return Ok(Some(Chosen::Family)),
            Value::Sort(..) => return Ok(Some(Chosen::Type)),
            // A family of types: a function type that ends in a sort.
            Value::Pi(closure, _) => {
                let width = cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (level..level.saturating_add(width))
                    .map(|at| Value::var(Lvl(at)))
                    .collect();
                level = level.saturating_add(width);
                family = true;
                force_at(cx, close_body(cx, &closure, &fresh, rec)?, rec)?
            }
            _ => return Ok(None),
        };
    }
    Err(CoreError::TooDeep)
}

/// Whether a binder of a function that runs is chosen at compile time, as
/// [`chosen`] says.
///
/// # Cost
///
/// One [`chosen`].
///
/// # Called by
///
/// `lus_elab::function::key_types_name_keys`.
pub fn is_chosen<'r>(
    cx: &Cx<'r>,
    binder: &Binder,
    ty: &Value<'r>,
    depth: Lvl,
) -> Result<bool, CoreError> {
    Ok(chosen(cx, binder, ty, depth, 0)?.is_some())
}
