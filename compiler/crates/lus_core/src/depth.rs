//! `depth` (`lang.md` 3.6): the bounds of the `Mask`s a type reaches. The
//! depth of a type is the largest of them, and `ghost` when it reaches none.
//! It is computed by looking at the type:
//!
//! - `Mask(thread, .At(b))` reaches `b`. A `Mask` at `.Top`, above every
//!   level, or at a bound that does not reduce to `.At(b)` reaches `depth`
//!   of itself, which nothing computes;
//! - a `type` and a tuple type reach what the types of their fields reach,
//!   and an applied declared former what its parameters that are types
//!   reach. A field that is the `type` again at the same parameters reaches
//!   nothing more, and at other parameters what the `type` reaches there;
//! - a `match` that does not reduce reaches what each of its branches
//!   reaches;
//! - a function type of class `ghost`, erased or tracked, reaches what the
//!   types of its binders and its result reach;
//! - a `Trade(Give, Get, bound)` reaches what `Give` and `Get` reach, and
//!   `bound`;
//! - an `Invariant` reaches nothing;
//! - a type variable, an application of a variable and a call that does not
//!   reduce reach what `Q` reaches, where a fact in scope, `NaturalLessOrEqual(depth(P),
//!   depth(Q))` or `NaturalLess(depth(P), .Successor(depth(Q)))` or a function type that
//!   ends in one, has `P` that part at an instance. With no such fact they
//!   reach `depth` of themselves, which nothing computes;
//! - any other type reaches nothing.
//!
//! The same walk says whether a type mentions a `Mask` or an `Opened`, which
//! are never stored (`lang.md` 4.8), and so decides `NoMask`. There it reads
//! no function type, whose binders and result are where those two stand, and neither the `Give` nor the `Get`
//! of a `Trade`, which are the binder and the result of its step. A part that
//! nothing computes is not decided: a fact `NoMask` of it in scope answers.

use crate::class::{Class4, Locals};
use crate::eval::{Cx, close_body, force_at};
use crate::level::LevelGraph;
use crate::objective::Part;
use crate::value::{Args, Elim, Head, Spine, Value};
use crate::walk::{Rules, SelfAt, Walk, argument_of};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{GlobalId, Name};
use lus_term::library::Known;

/// One thing a type reaches.
#[derive(Clone, Debug)]
pub struct Reach<'r> {
    /// The bound, a `Natural`: that of a `Mask` or of a `Trade`, or `depth(X)`
    /// for a part `X` that nothing computes.
    pub bound: Value<'r>,
    /// The part of the type that reaches it: the `Mask`, the `Trade`, or
    /// the part that is not computed.
    pub ty: Value<'r>,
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
/// and a `type` met again at other parameters read where it stands. `known`
/// are the types of the facts on a depth in scope, `NaturalLessOrEqual(depth(P), e)` or a
/// function type that ends in one, read where a part nothing computes
/// stands; the second answer is the places in `known` of those that bounded
/// a part.
///
/// `levels` takes the edges that comparing the parameters of a `type` with
/// those it was met at records. A reach that does not end is `TooDeep`.
///
/// # Cost
///
/// One [`Walk::judge`] of `ty` with the rules of `depth`: it reads the whole
/// formation of the type once, as [`Walk::judge`] says, and collects one
/// [`Reach`] per `Mask`, `Trade` or atom it meets. A [`Reach`] clones the
/// names of the variables and fields the part stands under. Clones `ty` once.
///
/// # Mirrors
///
/// `lus_kernel::depth::reaches` checks this again: the bounds of a Mask that a
/// type reaches, in the order the type gives them (`lang.md` 3.6).
///
/// # Called by
///
/// `lus_elab::holes::Decide::depth_hole`,
/// `crate::arith::translate::Translation::depth_bounds`.
pub fn reaches<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
    known: &[Value<'r>],
) -> Result<(Vec<Reach<'r>>, Vec<usize>), CoreError> {
    let depth = Depth {
        found: Vec::new(),
        known: known.to_vec(),
        used: Vec::new(),
    };
    let mut walk = Walk::new(cx, levels, locals, depth);
    walk.judge(*ty, 0)?;
    Ok((walk.rules.found, walk.rules.used))
}

/// The first `Mask` or `Opened` that the type `ty`
/// mentions (`lang.md` 4.8), with the fields it stands under: `ty` of the
/// answer is the mention. A family of types is read under its binders. A
/// part that nothing computes is not a mention: it is asked of where the
/// type is given.
///
/// # Cost
///
/// Forces `ty` once per lambda it is under, at most [`MAX_DEPTH`] of
/// them, closing each body with fresh variables ([`close_body`], one per
/// family). Then one [`Walk::judge`] with the rules of what a type mentions,
/// which stops at the first `Mask` or `Opened`. At each type it reads it
/// calls [`Walk::class_of_whole`], a class walk of that type, and goes no
/// further into one of class `ghost`. A reach that does not end (`TooDeep`) is no mention and
/// gives `None`.
///
/// # Mirrors
///
/// `lus_kernel::formation::check_former_stored` checks this again: no field of
/// a type stores a Mask or an Opened (`lang.md` 4.8).
///
/// # Called by
///
/// `lus_elab::top::never_stored`.
pub fn stored<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
) -> Result<Option<Reach<'r>>, CoreError> {
    let rules = Mentions {
        known: &[],
        open: false,
    };
    let mut walk = Walk::new(cx, levels, locals, rules);
    let mut ty = *ty;
    for rec in 0..MAX_DEPTH {
        let Value::Lam(closure) = force_at(walk.cx, ty, rec)? else {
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
    // A reach that does not end, a family that calls itself on other terms
    // for ever, is no mention the walk found: it is the limit of 3.6, and
    // what is stored at an instance is asked again there.
    let answer = match walk.judge(ty, 0) {
        Err(CoreError::TooDeep) => return Ok(None),
        answer => answer?,
    };
    Ok(match answer {
        NoMask::No(part) => Some(Reach {
            bound: part.ty,
            ty: part.ty,
            computed: true,
            under: part.under,
            path: part.path,
        }),
        NoMask::Yes | NoMask::Open(_) => None,
    })
}

/// What `NoMask` says of a type (`lang.md` 4.8).
#[derive(Clone, Debug)]
pub enum NoMask<'r> {
    /// The type mentions no `Mask` or `Opened`.
    Yes,
    /// It mentions this one.
    No(Part<'r>),
    /// It is not decided: this part of it is a type variable, an
    /// application of a variable or a call that does not reduce, and the
    /// fact `NoMask` of that part decides it.
    Open(Part<'r>),
}

impl<'r> NoMask<'r> {
    /// Whether the type mentions none.
    pub fn is_yes(&self) -> bool {
        matches!(self, NoMask::Yes)
    }
}

/// Whether the type `ty`, which stands under `locals`, mentions no `Mask`
/// or `Opened` (`lang.md` 4.8).
///
/// `known` holds the type of each fact of the form `NoMask(S)` in scope, or
/// of a function type that ends in one: a part that the rules do not decide
/// mentions none when one of them says so at an instance (`lang.md`
/// section 3).
/// `levels` takes the edges that comparing two types records.
///
/// # Cost
///
/// One [`Walk::judge`] of `ty`, which stops at the first part that is not
/// decided. For each type it meets, it calls [`Walk::class_of_whole`] and goes
/// no further into one of class `ghost`, and asks every fact in `known` through
/// [`Walk::said`]: a [`crate::check::nosize::covers_with`] per fact, so a type
/// read costs the number of facts in scope times a conversion. Clones `ty`
/// once. A `match` whose reach does not end mentions none and the walk goes
/// on; any other reach that does not end is `TooDeep`.
///
/// # Mirrors
///
/// `lus_kernel::formation::no_mask` checks this again: a type mentions no Mask
/// or Opened (`lang.md` 4.8).
///
/// # Called by
///
/// `lus_elab::holes::Decide::no_mask_hole`.
pub fn no_mask<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
    known: &[Value<'r>],
) -> Result<NoMask<'r>, CoreError> {
    let rules = Mentions { known, open: true };
    let mut walk = Walk::new(cx, levels, locals, rules);
    walk.judge(*ty, 0)
}

/// The `S` of a type that is `NoMask(S)`.
///
/// # Cost
///
/// One [`argument_of`]: a forcing of `ty` and a look at its spine.
///
/// # Mirrors
///
/// `lus_kernel::formation::no_mask_of` checks this again: the S of a fact
/// NoMask(S) (`lang.md` 4.8).
///
/// # Called by
///
/// `lus_elab::holes::shape_of`.
pub fn no_mask_of<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    argument_of(
        cx,
        cx.signature().builtins().global(Known::PreludeNoMask),
        ty,
        rec,
    )
}

/// The `P` of a value that is `depth(P)`.
///
/// # Cost
///
/// One [`argument_of`]: a forcing of `value` and a look at its spine.
///
/// # Called by
///
/// `lus_elab::holes::shape_of`,
/// `crate::arith::translate::Translation::depth_bounds`.
pub fn depth_of<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    argument_of(
        cx,
        cx.signature().builtins().global(Known::PreludeDepth),
        value,
        rec,
    )
}

/// The rules of `depth`.
struct Depth<'r> {
    /// What was reached so far.
    found: Vec<Reach<'r>>,
    /// The type of each fact on a depth in scope, `NaturalLessOrEqual(depth(P), e)` or a
    /// function type that ends in one.
    known: Vec<Value<'r>>,
    /// The places in `known` of the facts that bounded a part, in the order
    /// first used.
    used: Vec<usize>,
}

/// Records one thing the type reaches, where the walk stands.
fn reach<'r>(walk: &mut Walk<'_, 'r, Depth<'r>>, bound: Value<'r>, ty: Value<'r>, computed: bool) {
    let (under, path) = (walk.under(), walk.path());
    walk.rules.found.push(Reach {
        bound,
        ty,
        computed,
        under,
        path,
    });
}

/// A part that nothing computes reaches what a fact on its depth in scope
/// bounds it by, `depth(Q)`, read where it stands: the walk of `Q` there
/// (`lang.md` 3.6). With no such fact it reaches `depth` of itself. A fact
/// whose bound is no `depth(Q)` is no bound of a part: it is a fact of 3.1.
fn bounded<'r>(
    walk: &mut Walk<'_, 'r, Depth<'r>>,
    ty: Value<'r>,
    rec: u32,
) -> Result<(), CoreError> {
    let depth = walk.level();
    let known = walk.rules.known.clone();
    for (number, fact) in known.iter().enumerate() {
        let Some(bound) =
            crate::check::nosize::depth_bound_by(walk.cx, walk.levels, depth, (fact, &ty), rec)?
        else {
            continue;
        };
        let Some(of) = depth_of(walk.cx, &bound, rec)? else {
            continue;
        };
        if !walk.rules.used.contains(&number) {
            walk.rules.used.push(number);
        }
        return walk.judge(of, rec);
    }
    atom(walk, ty)
}

/// A part that nothing computes reaches `depth` of itself.
fn atom<'r>(walk: &mut Walk<'_, 'r, Depth<'r>>, ty: Value<'r>) -> Result<(), CoreError> {
    let depth = walk.cx.signature().builtins().global(Known::PreludeDepth);
    let depth = depth.ok_or(CoreError::Malformed)?;
    let args: Args = walk.cx.region().run(vec![ty]);
    let bound = Value::Rigid(
        Head::Global(
            depth,
            crate::make::levels(walk.cx, crate::make::Owner::Global(depth)),
        ),
        Spine::one(Elim::App(args)),
    );
    reach(walk, bound, ty, false);
    Ok(())
}

impl<'r> Rules<'r> for Depth<'r> {
    type Answer = ();

    const SELF_AT: SelfAt = SelfAt::All;

    fn neutral() {}

    /// Every bound is collected.
    fn goes_on(_: &Walk<'_, 'r, Depth<'r>>, _: &()) -> bool {
        true
    }

    /// A `proposition` reaches nothing, whatever it is made of: a proof of it
    /// is erased and gives no `Mask` (`lang.md` 3.6, rule 4 of 1.3). So a
    /// claim that calls itself on a literal, `n < 18446744073709551616`, is
    /// not read through its recursion.
    fn by_sort(
        walk: &mut Walk<'_, 'r, Depth<'r>>,
        ty: &Value<'r>,
        _: u32,
    ) -> Result<Option<()>, CoreError> {
        Ok(walk.is_proposition(ty)?.then_some(()))
    }

    fn declared(
        walk: &mut Walk<'_, 'r, Depth<'r>>,
        id: GlobalId,
        args: &[Value<'r>],
        whole: Value<'r>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let builtins = *walk.cx.signature().builtins();
        // A call of a definition that does not reduce is an atom.
        if walk
            .cx
            .signature()
            .global(id)
            .ok_or(CoreError::BadId)?
            .body()
            .is_some()
        {
            return bounded(walk, whole, rec);
        }
        // An `Invariant` is a fact, and what its content reaches is behind
        // its level.
        if builtins.global(Known::InvariantInvariant) == Some(id) {
            return Ok(());
        }
        // `.At(b)` reaches `b`. `.Top` is above every level and no `Natural`
        // is, so it is an atom, and so is a bound that is not computed:
        // it may be `.Top` (`lang.md` 3.6).
        if builtins.global(Known::InvariantMask) == Some(id) {
            if let [_, bound] = args {
                match force_at(walk.cx, *bound, rec)? {
                    Value::Ctor(ctor, fields, ..)
                        if Some(ctor) == builtins.ctor(Known::InvariantBoundAt) =>
                    {
                        if let [level] = &fields[..] {
                            reach(walk, *level, whole, true);
                        }
                    }
                    _ => atom(walk, whole)?,
                }
            }
            return Ok(());
        }
        walk.parameters(id, args, rec)?;
        if builtins.global(Known::TradeTrade) == Some(id)
            && let [_, _, bound] = args
        {
            reach(walk, *bound, whole, true);
        }
        Ok(())
    }

    /// A function type of class `ghost`, erased or tracked, is read. One that
    /// runs holds a code address and no token.
    fn function(
        walk: &mut Walk<'_, 'r, Depth<'r>>,
        whole: &Value<'r>,
        _: u32,
    ) -> Result<Option<()>, CoreError> {
        if walk.class(whole)? != Class4::Zero {
            return Ok(Some(()));
        }
        Ok(None)
    }

    /// A type variable, an application of a variable, and a field of a
    /// declared value are atoms. Any other type reaches nothing.
    fn leaf(
        walk: &mut Walk<'_, 'r, Depth<'r>>,
        whole: Value<'r>,
        rec: u32,
    ) -> Result<(), CoreError> {
        match whole {
            Value::Rigid(Head::Var(_) | Head::Global(..), _) => bounded(walk, whole, rec),
            _ => Ok(()),
        }
    }
}

/// The rules of what a type mentions (`lang.md` 4.8).
struct Mentions<'k, 'r> {
    /// The type of each fact of the form `NoMask(S)` in scope.
    known: &'k [Value<'r>],
    /// Whether a part that nothing computes is not decided. When it is not,
    /// it mentions nothing that is known.
    open: bool,
}

/// A part of the type where the walk stands.
fn part<'r>(walk: &Walk<'_, 'r, Mentions<'_, 'r>>, ty: Value<'r>) -> Part<'r> {
    Part {
        ty,
        under: walk.under(),
        path: walk.path(),
    }
}

/// A part that nothing computes.
fn unread<'r>(walk: &Walk<'_, 'r, Mentions<'_, 'r>>, ty: Value<'r>) -> NoMask<'r> {
    match walk.rules.open {
        true => NoMask::Open(part(walk, ty)),
        false => NoMask::Yes,
    }
}

impl<'r> Rules<'r> for Mentions<'_, 'r> {
    type Answer = NoMask<'r>;

    const SELF_AT: SelfAt = SelfAt::All;

    const ENDLESS_MATCH_ADDS_NOTHING: bool = true;

    fn neutral() -> NoMask<'r> {
        NoMask::Yes
    }

    fn goes_on(_: &Walk<'_, 'r, Self>, answer: &NoMask<'r>) -> bool {
        answer.is_yes()
    }

    /// A type of class `ghost` has no value in the program and stores nothing,
    /// so it mentions none (`lang.md` 4.8): a fact such as `Filled(state)`
    /// is not read through. Otherwise a fact in scope says it of the whole
    /// type, whatever it is made of.
    fn fact(walk: &mut Walk<'_, 'r, Self>, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
        if walk.class_of_whole(ty, rec)? == Some(Class4::Zero) {
            return Ok(true);
        }
        let former = walk.cx.signature().builtins().global(Known::PreludeNoMask);
        let known = walk.rules.known;
        walk.said(former, known, ty, rec)
    }

    fn declared(
        walk: &mut Walk<'_, 'r, Self>,
        id: GlobalId,
        args: &[Value<'r>],
        whole: Value<'r>,
        rec: u32,
    ) -> Result<NoMask<'r>, CoreError> {
        let builtins = *walk.cx.signature().builtins();
        if walk
            .cx
            .signature()
            .global(id)
            .ok_or(CoreError::BadId)?
            .body()
            .is_some()
        {
            return Ok(unread(walk, whole));
        }
        // A `Blocking` is of the thread that holds it, as its `Mask` is: it is
        // never stored either (`lang.md` 4.2, 4.8).
        let never = [
            builtins.global(Known::InvariantMask),
            builtins.global(Known::InvariantOpened),
            builtins.global(Known::EffectsBlocking),
        ];
        if never.contains(&Some(id)) {
            return Ok(NoMask::No(part(walk, whole)));
        }
        // A `Trade` is used as a function is called: `Give` is what its use
        // takes and `Get` what it gives. An `Invariant` is a fact, and its
        // content is behind its level.
        if builtins.global(Known::TradeTrade) == Some(id)
            || builtins.global(Known::InvariantInvariant) == Some(id)
        {
            return Ok(NoMask::Yes);
        }
        Ok(walk.parameters(id, args, rec)?.unwrap_or(NoMask::Yes))
    }

    /// The binders and the result of a function type are where the two
    /// stand.
    fn function(
        _: &mut Walk<'_, 'r, Self>,
        _: &Value<'r>,
        _: u32,
    ) -> Result<Option<NoMask<'r>>, CoreError> {
        Ok(Some(NoMask::Yes))
    }

    /// A type variable, an application of a variable, and a field of a
    /// declared value are not read. Any other type mentions nothing.
    fn leaf(
        walk: &mut Walk<'_, 'r, Self>,
        whole: Value<'r>,
        _: u32,
    ) -> Result<NoMask<'r>, CoreError> {
        Ok(match whole {
            Value::Rigid(Head::Var(_) | Head::Global(..), _) => unread(walk, whole),
            _ => NoMask::Yes,
        })
    }
}
