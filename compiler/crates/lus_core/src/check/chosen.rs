//! What is chosen at compile time belongs to a definition (`lang.md` 2.15).
//!
//! A key, a `Type` binder and a binder of a family of types of a function
//! that runs are chosen where the function is compiled: a definition is
//! compiled once per choice, and a call jumps to its copy. A definition at
//! the top level or a declared function is what is compiled, so only the
//! first binders it opens carry a choice. [`chosen`] is the one place that
//! says which binders do.
//!
//! The usage walk asks it twice. A lambda or a local function that runs is
//! no definition, so a binder of it that is chosen is LUS2018 at that binder:
//! [`on_no_definition`]. A function type with one may be written, but no
//! value of it is in the program, since a call through a function value has
//! no definition to copy: a binder or a result in the program whose type
//! holds one, itself or in a field at any depth, is LUS2018 at its type:
//! [`holds_chosen`] and [`in_the_program`]. A value of it is held at `ghost`, or
//! is a key or a field of a key, where every call through it is direct.
//!
//! A `ghost function` and a tracked function are never compiled, so nothing of
//! theirs is chosen. Neither is anything in what the checker runs: there a
//! binder written `constant T` is a binder of that function, and no key.

use crate::class::{Class4, Locals};
use crate::eval::{Cx, close_body, eval_at, force_at};
use crate::level::LevelGraph;
use crate::value::{Closure, Value};
use crate::walk::{Rules, SelfAt, Walk};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{GlobalId, Lvl, Name, Origin, TermId};
use lus_term::term::{Binder, PiClass, Written};

use super::{CheckCode, CheckError, Datum};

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

impl Chosen {
    /// What LUS2018 says of a lambda or a local function with one.
    fn on_no_definition(self) -> &'static str {
        match self {
            Chosen::Key => {
                "a key stands on a definition at the top level or a declared function, \
                 which is compiled once per value: write this function at the top level"
            }
            Chosen::Type => {
                "a `Type` binder of a function that runs stands on a definition at the top \
                 level or a declared function, which is compiled once per type: write this \
                 function at the top level"
            }
            Chosen::Family => {
                "a binder of a family of types of a function that runs stands on a \
                 definition at the top level or a declared function, which is compiled once \
                 per family: write this function at the top level"
            }
        }
    }

    /// What LUS2018 says of a binder or a result in the program whose type
    /// holds a function type with one.
    fn in_the_program(self) -> &'static str {
        match self {
            Chosen::Key => {
                "a function type with a key has no value in the program, since a call \
                 through a function value has no definition to copy: hold it at `ghost`, or \
                 take it as a key"
            }
            Chosen::Type => {
                "a function type with a `Type` binder has no value in the program, since a \
                 call through a function value has no definition to copy: hold it at `ghost`, \
                 or take it as a key"
            }
            Chosen::Family => {
                "a function type with a binder of a family of types has no value in the \
                 program, since a call through a function value has no definition to copy: \
                 hold it at `ghost`, or take it as a key"
            }
        }
    }

    /// What the place of that binder, in the function type, is called.
    fn where_it_stands(self) -> &'static str {
        match self {
            Chosen::Key => "the key of the function type",
            Chosen::Type => "the `Type` binder of the function type",
            Chosen::Family => "the binder of a family of types of the function type",
        }
    }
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
/// `crate::check::usage::Walk::no_choice`, [`chosen_in`], [`is_chosen`].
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

/// The first binder of a function type that is chosen at compile time, with
/// what it is. A `ghost function` and a tracked function have none: they are
/// never compiled.
///
/// # Mirrors
///
/// `lus_kernel::formation::chooses` checks this again: whether a binder of a
/// function that runs is chosen at compile time (`lang.md` 2.15).
/// `lus_kernel::formation::chosen` checks this again: which binders of a
/// function that runs are chosen at compile time (`lang.md` 2.15).
fn chosen_in<'r>(
    cx: &Cx<'r>,
    closure: &Closure<'r>,
    class: PiClass,
    depth: Lvl,
    rec: u32,
) -> Result<Option<(Binder, Chosen)>, CoreError> {
    if class != PiClass::Computed {
        return Ok(None);
    }
    let binders = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut env = closure.env;
    let mut level = depth;
    for binder in &binders {
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        if let Some(what) = chosen(cx, binder, &ty, level, rec)? {
            return Ok(Some((*binder, what)));
        }
        env = env.push(cx.region(), Value::var(level));
        level = Lvl(level.0.saturating_add(1));
    }
    Ok(None)
}

/// A function type with a binder chosen at compile time, found inside a type.
///
/// # Invariants
///
/// `path` names the fields the function type stands in, outermost first, and is
/// empty when the type held is the function type itself. `binder` is a binder
/// of that function type as its telescope declares it, so its `ty` is a term
/// under the binders before it, not under the place the type was found.
#[derive(Clone, Debug)]
pub(crate) struct Held {
    /// That binder, as the function type declares it.
    binder: Binder,
    /// What it is.
    what: Chosen,
    /// The fields the function type stands in, the outermost first. Empty
    /// when the type is the function type itself.
    path: Vec<Name>,
}

impl Held {
    /// The type of that binder, as the function type declares it.
    ///
    pub(crate) fn binder_type(&self) -> TermId {
        self.binder.ty
    }
}

/// The first function type with a binder chosen at compile time that a type
/// holds, itself or in a field at any depth, read on the walk of the
/// formation of a type (`crate::walk`).
///
/// A field written `ghost` holds nothing in the program. A function type is not
/// read inside: a value of it is a code address, and what it takes and gives
/// is judged where its own definition binds it. A declared type and a type
/// variable hold nothing the type says. A type that the walk cannot read to
/// its end is not refused: nothing found there is no error.
///
/// # Cost
///
/// Reads the formation of `ty` once with [`Walk::judge`], and stops at the
/// first function type that holds a choice. At each type it meets but a
/// tuple type or an array it calls [`Walk::class_of_whole`], a class walk of
/// that type, and reads no further inside one of class `ghost` or `tracked`; a
/// function type of class `ghost` is not read inside either. At each function type it then calls
/// [`chosen_in`], which evaluates the type of each binder with [`eval_at`] and
/// calls [`chosen`] on it until one is chosen. A type nested past
/// [`MAX_DEPTH`] is not an error: the answer is `None`.
///
/// `crate::check::usage::Walk::holds_no_choice` calls it once per binder,
/// once per result and once per field a pattern binds, in the program, so each
/// type written in a signature or a pattern is read once for each place it
/// stands.
///
/// # Invariants
///
/// Never changes a term. `locals` gives the types of the variables `ty` stands
/// under; `levels` grows only as [`Walk`] grows it when it reads the types.
///
/// # Mirrors
///
/// `lus_kernel::formation::holds_choice` checks this again: a value of the type
/// holds a function type with a binder chosen at compile time (`lang.md` 2.15).
///
/// # Called by
///
/// `crate::check::usage::Walk::holds_no_choice`.
pub(crate) fn holds_chosen<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<Option<Held>, CoreError> {
    let mut walk = Walk::new(cx, levels, locals, Holds);
    match walk.judge(*ty, rec) {
        Err(CoreError::TooDeep) => Ok(None),
        answer => answer,
    }
}

/// The rules of [`holds_chosen`].
struct Holds;

impl<'r> Rules<'r> for Holds {
    type Answer = Option<Held>;

    const SELF_AT: SelfAt = SelfAt::All;

    fn neutral() -> Option<Held> {
        None
    }

    fn goes_on(_: &Walk<'_, 'r, Self>, answer: &Option<Held>) -> bool {
        answer.is_none()
    }

    fn declared(
        _: &mut Walk<'_, 'r, Self>,
        _: GlobalId,
        _: &[Value<'r>],
        _: Value<'r>,
        _: u32,
    ) -> Result<Option<Held>, CoreError> {
        Ok(None)
    }

    /// A function type of class `ghost` is erased, and so is a value of it.
    fn function(
        walk: &mut Walk<'_, 'r, Self>,
        whole: &Value<'r>,
        rec: u32,
    ) -> Result<Option<Option<Held>>, CoreError> {
        let Value::Pi(closure, class) = whole else {
            return Ok(Some(None));
        };
        if walk.class(whole)? == Class4::Zero {
            return Ok(Some(None));
        }
        let found = chosen_in(walk.cx, closure, *class, walk.level(), rec)?;
        Ok(Some(found.map(|(binder, what)| Held {
            binder,
            what,
            path: walk.path(),
        })))
    }

    fn leaf(_: &mut Walk<'_, 'r, Self>, _: Value<'r>, _: u32) -> Result<Option<Held>, CoreError> {
        Ok(None)
    }

    /// No value of a type of class `ghost` or `tracked` is in the program, so it
    /// holds no function value there (`lang.md` 2.15): a fact such as
    /// `Filled(items)` is not read through.
    fn fact(walk: &mut Walk<'_, 'r, Self>, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
        Ok(matches!(
            walk.class_of_whole(ty, rec)?,
            Some(Class4::Zero | Class4::Tracked)
        ))
    }

    fn counts(_: &Walk<'_, 'r, Self>, binder: &Binder, _: &Value<'r>) -> Result<bool, CoreError> {
        Ok(binder.written != Written::Ghost)
    }
}

/// LUS2018 at a binder of a lambda or a local function that runs, which is
/// chosen at compile time. `at` is where its type stands.
///
/// # Cost
///
/// Constant: it builds one [`CheckError`] with two entries of data.
///
/// # Called by
///
/// `crate::check::usage::Walk::no_choice`.
pub(crate) fn on_no_definition(at: Origin, binder: &Binder, what: Chosen) -> CheckError {
    CheckError::new(at, CheckCode::ChosenOnNoDefinition)
        .with("type", Datum::Term(binder.ty))
        .with("reason", Datum::Text(what.on_no_definition()))
}

/// LUS2018 at a binder or a result in the program whose type holds a
/// function type with a binder chosen at compile time. `at` is where that
/// type stands, `ty` the type as the source writes it when it does, and
/// `inner` where the type of the binder of the function type stands.
///
/// # Cost
///
/// Linear in the length of the path of `held`, which it copies into the field
/// entry of the error; nothing is evaluated.
///
/// # Called by
///
/// `crate::check::usage::Walk::holds_no_choice`.
pub(crate) fn in_the_program(
    at: Origin,
    ty: Option<TermId>,
    held: &Held,
    inner: Origin,
) -> CheckError {
    let mut error = CheckError::new(at, CheckCode::ChosenOnNoDefinition);
    if let Some(ty) = ty {
        error = error.with("type", Datum::Term(ty));
    }
    error = error.with("binder", Datum::Name(held.binder.name));
    if let Some((first, rest)) = held.path.split_first() {
        error = error.with("field", Datum::Path(*first, rest.to_vec()));
    }
    error = error.with("reason", Datum::Text(held.what.in_the_program()));
    match inner.is_checker() {
        true => error,
        false => error.at(inner, held.what.where_it_stands()),
    }
}
