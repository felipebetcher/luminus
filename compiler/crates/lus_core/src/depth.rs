//! `depth` (`lang.md` 3.6): the bounds of the `Mask`s a type reaches. The
//! depth of a type is the largest of them, and `0` when it reaches none.
//! It is computed by looking at the type:
//!
//! - `Mask(thread, bound)` reaches `bound`;
//! - a `type` and a tuple type reach what the types of their fields reach,
//!   and an applied declared former what its parameters that are types
//!   reach. A field that is the `type` again at the same parameters reaches
//!   nothing more, and at other parameters what the `type` reaches there;
//! - a `match` that does not reduce reaches what each of its branches
//!   reaches;
//! - a function type of class `0`, erased or tracked, reaches what the
//!   types of its binders and its result reach;
//! - a `Trade(Give, Get, bound)` reaches what `Give` and `Get` reach, and
//!   `bound`;
//! - an `Invariant` reaches nothing;
//! - a type variable, an application of a variable and a call that does not
//!   reduce reach `depth` of themselves, which nothing computes;
//! - any other type reaches nothing.
//!
//! The same walk says whether a type mentions a `Mask`, a `RootMask`, an
//! `Above` or an `Opened`, which are never stored (`lang.md` 4.8). There it
//! reads no function type, whose binders and result are where those four
//! stand, and no `Trade`, which is one; and a part that nothing computes
//! mentions nothing that is known.

use std::rc::Rc;

use crate::class::{Class4, Locals};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, close_body, force_at};
use crate::ids::{GlobalId, Name};
use crate::level::LevelGraph;
use crate::value::{Args, Elim, Head, Value};
use crate::walk::{Rules, SelfAt, Walk, argument_of};

/// One thing a type reaches.
#[derive(Clone, Debug)]
pub struct Reach {
    /// The bound, a `Nat`: that of a `Mask` or of a `Trade`, or `depth(X)`
    /// for a part `X` that nothing computes.
    pub bound: Value,
    /// The part of the type that reaches it: the `Mask`, the `Trade`, or
    /// the part that is not computed.
    pub ty: Value,
    /// Whether the bound was read off the type. It is `depth` of the part
    /// otherwise, an atom of `lang.md` 3.1.
    pub computed: bool,
    /// The names of the variables the part stands under, past the ones of
    /// the type that was asked about, the outermost first.
    pub under: Vec<Name>,
    /// Where it stands in the type that was asked about: the name of each
    /// field the walk went into, the outermost first.
    pub path: Vec<Name>,
}

/// Everything the type `ty`, which stands under `locals`, reaches, in the
/// order the walk meets it: the fields in order, the constructors in order,
/// and a `type` met again at other parameters read where it stands.
///
/// `levels` takes the edges that comparing the parameters of a `type` with
/// those it was met at records. A reach that does not end is `TooDeep`.
pub fn reaches(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: Locals<'_>,
    ty: &Value,
) -> Result<Vec<Reach>, CoreError> {
    let mut walk = Walk::new(cx, levels, locals, Depth::default());
    walk.judge(ty.clone(), 0)?;
    Ok(walk.rules.found)
}

/// The first `Mask`, `RootMask`, `Above` or `Opened` that the type `ty`
/// mentions (`lang.md` 4.8), with the fields it stands under: `ty` of the
/// answer is the mention. A family of types is read under its binders.
pub fn stored(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: Locals<'_>,
    ty: &Value,
) -> Result<Option<Reach>, CoreError> {
    let rules = Depth {
        stored: true,
        found: Vec::new(),
    };
    let mut walk = Walk::new(cx, levels, locals, rules);
    let mut ty = ty.clone();
    for rec in 0..MAX_DEPTH {
        let Value::Lam(closure) = force_at(walk.cx, ty.clone(), rec)? else {
            break;
        };
        let binders = walk.cx.store().telescope(closure.telescope);
        let names: Vec<Name> = binders
            .ok_or(CoreError::BadId)?
            .iter()
            .map(|binder| binder.name)
            .collect();
        let fresh: Vec<Value> = names
            .into_iter()
            .map(|name| walk.open(Some(name), None))
            .collect();
        ty = close_body(walk.cx, &closure, &fresh, rec)?;
    }
    walk.judge(ty, 0)?;
    Ok(walk.rules.found.into_iter().next())
}

/// The `P` of a value that is `depth(P)`.
pub fn depth_of(cx: &Cx, value: &Value, rec: u32) -> Result<Option<Value>, CoreError> {
    argument_of(cx, cx.signature().builtins().depth, value, rec)
}

/// The rules of `depth`, and of what a type mentions.
#[derive(Default)]
struct Depth {
    /// True for the walk that looks for what is never stored
    /// (`lang.md` 4.8), and not for bounds.
    stored: bool,
    /// What was reached so far.
    found: Vec<Reach>,
}

/// Records one thing the type reaches, where the walk stands.
fn reach(walk: &mut Walk<'_, Depth>, bound: Value, ty: Value, computed: bool) {
    let (under, path) = (walk.under(), walk.path());
    walk.rules.found.push(Reach {
        bound,
        ty,
        computed,
        under,
        path,
    });
}

/// A part that nothing computes reaches `depth` of itself. It mentions
/// nothing that is known.
fn atom(walk: &mut Walk<'_, Depth>, ty: Value) -> Result<(), CoreError> {
    if walk.rules.stored {
        return Ok(());
    }
    let depth = walk.cx.signature().builtins().depth;
    let depth = depth.ok_or(CoreError::Malformed)?;
    let args: Args = Rc::from(vec![ty.clone()]);
    let bound = Value::Rigid(Head::Global(depth), vec![Elim::App(args)]);
    reach(walk, bound, ty, false);
    Ok(())
}

impl Rules for Depth {
    type Answer = ();

    const SELF_AT: SelfAt = SelfAt::All;

    fn neutral() {}

    /// Every bound is collected; the first mention is enough.
    fn goes_on(walk: &Walk<'_, Depth>, _: &()) -> bool {
        !walk.rules.stored || walk.rules.found.is_empty()
    }

    fn declared(
        walk: &mut Walk<'_, Depth>,
        id: GlobalId,
        args: &[Value],
        whole: Value,
        rec: u32,
    ) -> Result<(), CoreError> {
        let builtins = *walk.cx.signature().builtins();
        // A call of a definition that does not reduce is an atom.
        if walk
            .cx
            .signature()
            .global(id)
            .ok_or(CoreError::BadId)?
            .body
            .is_some()
        {
            return atom(walk, whole);
        }
        // An `Invariant` is a fact, and what its content reaches is behind
        // its level.
        if builtins.invariant == Some(id) {
            return Ok(());
        }
        if walk.rules.stored {
            let never = [
                builtins.mask,
                builtins.root_mask,
                builtins.above,
                builtins.opened,
            ];
            if never.contains(&Some(id)) {
                reach(walk, whole.clone(), whole, true);
                return Ok(());
            }
            // A `Trade` is used as a function is called: `Give` is what its
            // use takes and `Get` what it gives.
            if builtins.trade == Some(id) {
                return Ok(());
            }
        }
        if builtins.mask == Some(id) {
            if let [_, bound] = args {
                reach(walk, bound.clone(), whole, true);
            }
            return Ok(());
        }
        walk.parameters(id, args, rec)?;
        if builtins.trade == Some(id)
            && let [_, _, bound] = args
        {
            reach(walk, bound.clone(), whole, true);
        }
        Ok(())
    }

    /// A function type of class `0`, erased or tracked, is read. One that
    /// runs holds a code address and no token. What a type mentions reads
    /// none: its binders and its result are where a mask stands
    /// (`lang.md` 4.8).
    fn function(
        walk: &mut Walk<'_, Depth>,
        whole: &Value,
        _: u32,
    ) -> Result<Option<()>, CoreError> {
        if walk.rules.stored || walk.class(whole)? != Class4::Zero {
            return Ok(Some(()));
        }
        Ok(None)
    }

    /// A type variable, an application of a variable, and a field of a
    /// declared value are atoms. Any other type reaches nothing.
    fn leaf(walk: &mut Walk<'_, Depth>, whole: Value, _: u32) -> Result<(), CoreError> {
        match whole {
            Value::Rigid(Head::Var(_) | Head::Global(_), _) => atom(walk, whole),
            _ => Ok(()),
        }
    }
}
