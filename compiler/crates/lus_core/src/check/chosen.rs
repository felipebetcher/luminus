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
//! [`holds_chosen`] and [`in_the_program`]. A value of it is held at `0`, or
//! is a key or a field of a key, where every call through it is direct.
//!
//! A `0 function` and a tracked function are never compiled, so nothing of
//! theirs is chosen. Neither is anything in what the checker runs: there a
//! binder written `const T` is a binder of that function, and no key.

use crate::class::{Class4, Locals};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, close_body, eval_at, force_at};
use crate::ids::{GlobalId, Lvl, Name, Origin, TermId};
use crate::level::LevelGraph;
use crate::term::{Binder, PiClass, Written};
use crate::value::{Closure, Value};
use crate::walk::{Rules, SelfAt, Walk};

use super::{CheckCode, CheckError, Datum};

/// What a binder chosen at compile time is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Chosen {
    /// A key, `n: const T`.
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
                 through a function value has no definition to copy: hold it at `0`, or \
                 take it as a key"
            }
            Chosen::Type => {
                "a function type with a `Type` binder has no value in the program, since a \
                 call through a function value has no definition to copy: hold it at `0`, \
                 or take it as a key"
            }
            Chosen::Family => {
                "a function type with a binder of a family of types has no value in the \
                 program, since a call through a function value has no definition to copy: \
                 hold it at `0`, or take it as a key"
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
pub(crate) fn chosen(
    cx: &Cx,
    binder: &Binder,
    ty: &Value,
    depth: Lvl,
    rec: u32,
) -> Result<Option<Chosen>, CoreError> {
    if binder.key {
        return Ok(Some(Chosen::Key));
    }
    let mut at = force_at(cx, ty.clone(), rec)?;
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

/// The first binder of a function type that is chosen at compile time, with
/// what it is. A `0 function` and a tracked function have none: they are
/// never compiled.
fn chosen_in(
    cx: &Cx,
    closure: &Closure,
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
    let mut env = closure.env.clone();
    let mut level = depth;
    for binder in &binders {
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        if let Some(what) = chosen(cx, binder, &ty, level, rec)? {
            return Ok(Some((*binder, what)));
        }
        env = env.push(Value::var(level));
        level = Lvl(level.0.saturating_add(1));
    }
    Ok(None)
}

/// A function type with a binder chosen at compile time, found inside a type.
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
    pub(crate) fn binder_type(&self) -> TermId {
        self.binder.ty
    }
}

/// The first function type with a binder chosen at compile time that a type
/// holds, itself or in a field at any depth, read on the walk of the
/// formation of a type (`crate::walk`).
///
/// A field written `0` holds nothing in the program. A function type is not
/// read inside: a value of it is a code address, and what it takes and gives
/// is judged where its own definition binds it. A declared type and a type
/// variable hold nothing the type says. A type that the walk cannot read to
/// its end is not refused: nothing found there is no error.
pub(crate) fn holds_chosen(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: Locals<'_>,
    ty: &Value,
    rec: u32,
) -> Result<Option<Held>, CoreError> {
    let mut walk = Walk::new(cx, levels, locals, Holds);
    match walk.judge(ty.clone(), rec) {
        Err(CoreError::TooDeep) => Ok(None),
        answer => answer,
    }
}

/// The rules of [`holds_chosen`].
struct Holds;

impl Rules for Holds {
    type Answer = Option<Held>;

    const SELF_AT: SelfAt = SelfAt::All;

    fn neutral() -> Option<Held> {
        None
    }

    fn goes_on(_: &Walk<'_, Self>, answer: &Option<Held>) -> bool {
        answer.is_none()
    }

    fn declared(
        _: &mut Walk<'_, Self>,
        _: GlobalId,
        _: &[Value],
        _: Value,
        _: u32,
    ) -> Result<Option<Held>, CoreError> {
        Ok(None)
    }

    /// A function type of class `0` is erased, and so is a value of it.
    fn function(
        walk: &mut Walk<'_, Self>,
        whole: &Value,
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

    fn leaf(_: &mut Walk<'_, Self>, _: Value, _: u32) -> Result<Option<Held>, CoreError> {
        Ok(None)
    }

    fn counts(_: &Walk<'_, Self>, binder: &Binder, _: &Value) -> Result<bool, CoreError> {
        Ok(binder.written != Written::Ghost)
    }
}

/// LUS2018 at a binder of a lambda or a local function that runs, which is
/// chosen at compile time. `at` is where its type stands.
pub(crate) fn on_no_definition(at: Origin, binder: &Binder, what: Chosen) -> CheckError {
    CheckError::new(at, CheckCode::ChosenOnNoDefinition)
        .with("type", Datum::Term(binder.ty))
        .with("reason", Datum::Text(what.on_no_definition()))
}

/// LUS2018 at a binder or a result in the program whose type holds a
/// function type with a binder chosen at compile time. `at` is where that
/// type stands, `ty` the type as the source writes it when it does, and
/// `inner` where the type of the binder of the function type stands.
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
