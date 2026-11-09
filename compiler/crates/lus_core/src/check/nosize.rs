//! Whether a type has no size (`lang.md` 3.3): whether a value of it occupies
//! nothing at runtime.
//!
//! The rules are read in the order 3.3 writes them, on the forced type, by
//! the walk of [`crate::walk`]. A declared type has a size when it is in the
//! backend's table, `FixedInteger` and `Pointer`, and none otherwise; a tuple type has
//! no size when every runtime field has none; a `type` has no size when every
//! runtime field of every constructor has none and no two constructors have
//! result types that unify; a function type has a size; an array `[T; n]`
//! has none when `T` has none; a sort has none; anything else is unknown,
//! which counts as having a size.
//!
//! The judgment is asked of an applied type, as `NoSize(Chain(head, items))`
//! is, so the fields of a `type` are read under the parameters the application
//! gives. A constructor whose result type cannot unify with the arguments is
//! never built there and counts for nothing: at an index `zero`, one whose
//! result ends in `successor(k)` is left out, while at an unknown index it
//! counts.
//!
//! **What counts as having no size while the answer is being found**: `Self`,
//! the type at the same parameters of type `Type` or of a family type, and
//! every type former of `assume` at any arguments. A cycle of forward
//! declarations is passed in `assume` and the answer stands when every one of
//! them passes (`lang.md` 3.3).
//!
//! A hypothesis in scope also counts (`lang.md` 3.3). The caller gathers
//! them and gives the whole type of each as `known`. `NoSize(X)` covers a type
//! equal to `X`; `function (x: A, ..) -> NoSize(S)` covers every type its
//! parameters make from `S`, whatever the five rules would say of it.
//!
//! **Which instance a family covers** is found by first-order matching of `S`
//! against the type, with the parameters of the hypothesis as the only
//! unknowns (`lang.md` 3.3 and section 7). Unification would solve a name of
//! the program, and "does this hypothesis cover this type" must not. The
//! matcher only proposes: the instance it proposes is built with the
//! solutions and compared with the type by conversion, and that comparison is
//! the answer.
//!
//! **A runtime field** is one written `linear`, or one with nothing written whose
//! type is not of class `ghost` at the instance being judged (`lang.md` 1.3, rule
//! 2): the class is read after the parameters are replaced by the arguments.
//!
//! **Whether a type splits** (`lang.md` 3.7) is the other judgment on a type
//! that lives here: [`splits`] reads the type with the same walk, and says
//! whether every token a content of it holds has a part.

use crate::class::{Class4, Locals};
use crate::conv::{Conv, ConvAt, ConvMode, NoSolving, convert_at};
use crate::count;
use crate::eval::{Cx, Unfolding, close_body, eval_at, force_at, force_at_with};
use crate::index_unify::{
    Equation, Indices, Occurs, as_constructor, index_types, occurs, unify_indices_at,
};
use crate::integer::closed_width_at;
use crate::level::LevelGraph;
use crate::nat::BigUint;
use crate::quote::{QuoteMode, quote, quote_at};
use crate::value::{Elim, Env, FormValue, Head, Spine, UnfoldHead, Value};
use crate::walk::{Field, Rules, SelfAt, Walk, argument_of};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, Lvl, Name, Origin, TelescopeId, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, Written};

/// Whether a type occupies nothing at runtime.
#[derive(Clone, Debug)]
pub enum NoSize {
    /// It occupies nothing.
    Yes,
    /// It occupies something, and this is why.
    No(SizeReason),
}

impl NoSize {
    /// True for `Yes` only.
    pub fn is_yes(&self) -> bool {
        matches!(self, NoSize::Yes)
    }

    /// Why the type has a size, or `None` when it has none.
    ///
    /// # Cost
    ///
    /// Constant: one match, no clone.
    pub fn reason(&self) -> Option<&SizeReason> {
        match self {
            NoSize::Yes => None,
            NoSize::No(reason) => Some(reason),
        }
    }
}

/// One way a type has a size. It is what LUS3003 and LUS6001 show, so it
/// carries the field or the two constructors that the rows of `lang.md`
/// section 8 name.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SizeReason {
    /// A declared type in the backend's table, which gives it a layout.
    Extern(GlobalId),
    /// A function type.
    FunctionType,
    /// A runtime field whose type has a size.
    Field(Box<SizedField>),
    /// Two constructors whose result types unify or may unify, so a tag tells
    /// them apart.
    TwoCtors(Box<UnifyingCtors>),
    /// Nothing the rules of `lang.md` 3.3 read: a variable, a stuck term, a
    /// metavariable. A type that is not known to have no size has one.
    Unknown,
}

/// The runtime field that has a size, and why its own type has one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SizedField {
    /// The constructor it belongs to, or `None` for a field of a tuple type.
    pub ctor: Option<CtorId>,
    /// Its place among the fields, from zero.
    pub field: u32,
    /// Its name.
    pub name: Name,
    /// Why the type of the field has a size.
    pub why: SizeReason,
}

/// The two constructors that a value of the type would need a tag to tell
/// apart.
#[derive(Clone, Debug)]
pub struct UnifyingCtors {
    /// The one declared first.
    pub first: CtorId,
    /// The one declared after it.
    pub second: CtorId,
    /// The equation that was left open, when the answer was "may unify"
    /// (`lang.md` 3.3), its two sides as terms over the fields of both
    /// constructors, quoted where the question was asked: an error outlives
    /// the values of its definition. `None` when the two results unify
    /// outright.
    pub equation: Option<(TermId, TermId)>,
}

/// Two answers are the same when they name the same two constructors and
/// both left an equation open or neither did. A value has no equality of its
/// own: conversion is what compares two of them, and it needs a context.
impl PartialEq for UnifyingCtors {
    fn eq(&self, other: &UnifyingCtors) -> bool {
        self.first == other.first
            && self.second == other.second
            && self.equation.is_some() == other.equation.is_some()
    }
}

impl Eq for UnifyingCtors {}

/// Whether `ty` has no size, where `depth` says how many variables are in
/// scope around it, `assume` holds the type formers that count as having none
/// and `known` the type of each hypothesis in scope: `NoSize(X)`, or a
/// function type whose result is one.
///
/// `levels` takes the edges that comparing two sorts records, as index
/// unification asks for them (`lang.md` 2.6).
///
/// # Cost
///
/// One [`no_size_at`] from depth 0: clones the type once and judges it with
/// one walk, `crate::walk::Walk::judge`, which reads each field of a `type`
/// under its parameters and stops at the first answer that has a size.
/// A hypothesis in `known` is tried against each type the walk reaches, with
/// one [`covers_with`] each. For each `type` it reads, every pair of its
/// constructors is unified once, [`results_unify`], so a `type` of `c`
/// constructors costs `c` times `c - 1` over two index unifications.
///
/// # Called by
///
/// `lus_elab::passes::one_group`, [`no_size_at`].
pub fn no_size<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    ty: &Value<'r>,
    assume: &[TypeConId],
    known: &[Value<'r>],
) -> Result<NoSize, CoreError> {
    no_size_at(cx, levels, depth, ty, assume, known, 0)
}

/// The same, counting from a depth a caller already reached. A type nested
/// deeper than `MAX_DEPTH` is an error and never a crash.
///
/// # Cost
///
/// The same as [`no_size`]: one `crate::walk::Walk::judge` of the type, with
/// a clone of it.
///
/// # Called by
///
/// [`no_size`].
pub fn no_size_at<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    ty: &Value<'r>,
    assume: &[TypeConId],
    known: &[Value<'r>],
    rec: u32,
) -> Result<NoSize, CoreError> {
    // The variables in scope have no type this judgment sees, so one of
    // them has a class that is not known.
    let outer = Locals::Lookup(depth, &no_local);
    let mut walk = Walk::new(cx, levels, outer, Size { assume, known });
    walk.judge(*ty, rec)
}

/// The type of no variable.
fn no_local<'r>(_: Lvl) -> Option<Value<'r>> {
    None
}

/// The rules of `NoSize`: the type formers of a cycle that count as having
/// none, and the hypotheses in scope.
struct Size<'k, 'r> {
    assume: &'k [TypeConId],
    known: &'k [Value<'r>],
}

impl<'r> Rules<'r> for Size<'_, 'r> {
    type Answer = NoSize;

    // Only a parameter that is a type, or a family of types, can change the
    // size: a value parameter is erased, and a size cannot depend on an
    // erased value (`lang.md` 3.3). So `Chain(next, tail)` inside
    // `chain_node` is `Self` whatever `next` is, and `Box(u64)` inside
    // `Box(Box(u64))` is not.
    const SELF_AT: SelfAt = SelfAt::Types;

    // A `match` that does not reduce is a type stuck on an erased value,
    // which the rules cannot read: its branches may have two layouts.
    const BRANCHES: bool = false;

    fn neutral() -> NoSize {
        NoSize::Yes
    }

    fn goes_on(_: &Walk<'_, 'r, Self>, answer: &NoSize) -> bool {
        answer.is_yes()
    }

    /// The last rule of `lang.md` 3.3: a hypothesis in scope settles the
    /// type it speaks of, and the rules are not read at all.
    fn fact(walk: &mut Walk<'_, 'r, Self>, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
        let depth = walk.level();
        for hypothesis in walk.rules.known {
            if covers(walk.cx, walk.levels, depth, hypothesis, ty, rec)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A declared type has the size the backend's table gives it, and none
    /// when it is not in the table.
    fn declared(
        walk: &mut Walk<'_, 'r, Self>,
        id: GlobalId,
        args: &[Value<'r>],
        whole: Value<'r>,
        rec: u32,
    ) -> Result<NoSize, CoreError> {
        let builtins = *walk.cx.signature().builtins();
        if builtins.global(Known::FixedIntegersFixedInteger) == Some(id) {
            return integer(walk.cx, &whole, id, rec);
        }
        // `Unaligned(T)` is the layout of `T` at alignment 1 (`lang.md`
        // section 5): it has no size when `T` has none.
        if builtins.global(Known::BytesUnaligned) == Some(id)
            && let [of] = args
        {
            return walk.judge(*of, rec);
        }
        declared(walk.cx, id)
    }

    /// An array of no cell has no byte, whatever its cells would hold
    /// (`lang.md` 3.3).
    fn array(
        walk: &mut Walk<'_, 'r, Self>,
        length: &Value<'r>,
        rec: u32,
    ) -> Result<Option<NoSize>, CoreError> {
        let count = crate::eval::number_of(walk.cx, *length, rec)?;
        Ok(count
            .is_some_and(|count| count == BigUint::ZERO)
            .then_some(NoSize::Yes))
    }

    /// A function type is a code address.
    fn function(
        _: &mut Walk<'_, 'r, Self>,
        _: &Value<'r>,
        _: u32,
    ) -> Result<Option<NoSize>, CoreError> {
        Ok(Some(NoSize::No(SizeReason::FunctionType)))
    }

    /// The frame mark of a cell is a token, and a token occupies nothing
    /// (`lang.md` 2.10). Anything else is a type the rules cannot read: a
    /// variable, a stuck term, a metavariable. A hypothesis `NoSize(T)` is
    /// what answers those.
    fn leaf(_: &mut Walk<'_, 'r, Self>, whole: Value<'r>, _: u32) -> Result<NoSize, CoreError> {
        Ok(match whole {
            Value::Rigid(Head::Form(form), spine)
                if spine.is_empty() && matches!(*form, FormValue::Frame(_)) =>
            {
                NoSize::Yes
            }
            _ => NoSize::No(SizeReason::Unknown),
        })
    }

    /// Only a field in the program occupies anything.
    fn counts(
        walk: &Walk<'_, 'r, Self>,
        binder: &Binder,
        ty: &Value<'r>,
    ) -> Result<bool, CoreError> {
        is_runtime(walk, binder.written, ty)
    }

    fn field(_: &Walk<'_, 'r, Self>, answer: NoSize, field: Field<'_>) -> NoSize {
        match answer {
            NoSize::Yes => NoSize::Yes,
            NoSize::No(why) => {
                NoSize::No(sized_field(field.ctor, field.place, field.binder.name, why))
            }
        }
    }

    fn former(
        walk: &mut Walk<'_, 'r, Self>,
        id: TypeConId,
        args: &[Value<'r>],
        _: u32,
    ) -> Result<Option<NoSize>, CoreError> {
        let decl = walk.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let store = walk.cx.store();
        let arity = store
            .telescope_len(decl.own_params)
            .saturating_add(store.telescope_len(decl.own_indices));
        // A former that does not hold every parameter and every index is not
        // a type yet, so nothing can be said of it.
        if count(args.len()) != arity {
            return Ok(Some(NoSize::No(SizeReason::Unknown)));
        }
        // A type of the cycle being looked at counts as having no size while
        // it is looked at, whatever its arguments (`lang.md` 3.3).
        if walk.rules.assume.contains(&id) {
            return Ok(Some(NoSize::Yes));
        }
        Ok(None)
    }

    /// A `type` with no field that has a size has none when no two of its
    /// constructors need a tag to be told apart, or when every constructor
    /// but one is never built: it is laid out as that one, with no tag
    /// (`lang.md` 3.3, section 5).
    fn formed(
        walk: &mut Walk<'_, 'r, Self>,
        (id, at): (TypeConId, crate::value::Levels<'r>),
        given: &[Value<'r>],
        rec: u32,
    ) -> Result<NoSize, CoreError> {
        let ctors = walk.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let ctors = ctors.ctors.clone();
        let depth = walk.level();
        if crate::layout::built_alone(walk.cx, id, given, depth.0)?.is_some() {
            return Ok(NoSize::Yes);
        }
        for (place, &first) in ctors.iter().enumerate() {
            for &second in ctors.iter().skip(place.saturating_add(1)) {
                let pair = (first, second);
                if let Some(reason) =
                    results_unify(walk.cx, walk.levels, depth, (given, at), pair, rec)?
                {
                    return Ok(NoSize::No(reason));
                }
            }
        }
        Ok(NoSize::Yes)
    }
}

// ---- a hypothesis about a family of types -------------------------------------

/// Whether one hypothesis says that `ty` has no size (`lang.md` 3.3, the last
/// rule). `hypothesis` is its whole type and `ty` stands under `depth`
/// variables.
///
/// `NoSize(X)` covers a type equal to `X`, compared as they stand with
/// nothing solved. `function (x: A, ..) -> NoSize(S)` covers the type that
/// first-order matching of `S` against `ty` finds, with the parameters as the
/// only unknowns, once the instance built from what it found is equal to `ty`
/// by conversion.
///
/// # Cost
///
/// One [`matched`], which see.
pub fn covers<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    hypothesis: &Value<'r>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    let former = cx.signature().builtins().global(Known::PreludeNoSize);
    Ok(matched(
        cx,
        levels,
        depth,
        Subject::Of(former),
        (hypothesis, ty),
        rec,
    )?
    .is_some())
}

/// The same for the judgment `former` of one parameter read off a type:
/// `NoSize`, `Splits`, `Objective` or `NoMask`. A fact of its form is
/// `former(X)`, or a function type that ends in one, read at the instance
/// matching finds (`lang.md` section 3).
///
/// # Cost
///
/// One [`matched`], which see.
///
/// # Called by
///
/// `crate::walk::Walk::said`.
pub fn covers_with<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    former: Option<GlobalId>,
    (hypothesis, ty): (&Value<'r>, &Value<'r>),
    rec: u32,
) -> Result<bool, CoreError> {
    Ok(matched(
        cx,
        levels,
        depth,
        Subject::Of(former),
        (hypothesis, ty),
        rec,
    )?
    .is_some())
}

/// The proof that `ty` has no size which a hypothesis `proof` of type
/// `hypothesis` gives, where it covers `ty`: the hypothesis applied to the
/// arguments matching found, one list at a time.
///
/// # Cost
///
/// One [`matched`], then one `apply` of the proof for each parameter list
/// of the hypothesis. Nothing is kept: the elaborator asks it once per
/// hypothesis in scope when it fills a hole.
///
/// # Called by
///
/// `lus_elab::holes::Decide::no_size_hole`.
pub fn covered_by<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    (hypothesis, proof): (&Value<'r>, &Value<'r>),
    ty: &Value<'r>,
) -> Result<Option<Value<'r>>, CoreError> {
    let former = cx.signature().builtins().global(Known::PreludeNoSize);
    let Some((arities, solutions)) =
        matched(cx, levels, depth, Subject::Of(former), (hypothesis, ty), 0)?
    else {
        return Ok(None);
    };
    let mut proof = *proof;
    let mut rest = solutions.as_slice();
    for arity in arities {
        let (now, later) = rest.split_at(rest.len().min(arity as usize));
        let args = cx.region().run(now.to_vec());
        proof = crate::eval::apply(cx, proof, args)?;
        rest = later;
    }
    Ok(Some(proof))
}

/// The lengths of the parameter lists of a hypothesis, and the arguments
/// that make it cover a type.
type Matched<'r> = (Vec<u32>, Vec<Value<'r>>);

/// The arguments at which a hypothesis of the judgment `former` covers `ty`,
/// with the lengths of its parameter lists, as [`covers`] finds them.
///
/// # Cost
///
/// One [`open_hypothesis`], which walks the parameter lists once. When the
/// hypothesis has unknowns, one [`Matcher::pattern`] of the subject against
/// the type: at each node of the pattern it asks [`Matcher::mentions_an_unknown`],
/// which calls `occurs` over the whole part once per unknown, so the match
/// costs the size of the pattern times the number of unknowns times the size
/// of a part. Then [`Matcher::solved`], one [`quote_at`] of each solution, and
/// one [`instance`]. It ends with one conversion, [`equal`], of the type
/// with what the solutions build. The level graph is rewound after the
/// match, so what the match recorded is lost on purpose.
fn matched<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    former: Subject,
    (hypothesis, ty): (&Value<'r>, &Value<'r>),
    rec: u32,
) -> Result<Option<Matched<'r>>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let rec = rec.saturating_add(1);
    let Some(opened) = open_hypothesis(cx, depth, former, hypothesis, rec)? else {
        return Ok(None);
    };
    let unknowns = opened
        .arities
        .iter()
        .fold(0u32, |sum, arity| sum.saturating_add(*arity));
    if unknowns == 0 {
        let same = equal(cx, levels, depth, ty, &opened.subject, rec)?;
        return Ok(same.then(|| (opened.arities, Vec::new())));
    }
    let mut matcher = Matcher {
        base: opened.base,
        top: Lvl(opened.base.0.saturating_add(unknowns)),
        solutions: vec![None; unknowns as usize],
    };
    // The matcher compares subterms and repeated parameters by conversion,
    // which records level equalities as it goes. It only proposes, and a
    // match that fails at a later place must leave no equality behind, so
    // everything it recorded is taken back. Only the last comparison below
    // writes into the graph.
    let mark = levels.mark();
    let found = matcher.pattern(cx, levels, &opened.subject, ty, rec);
    levels.rewind(mark);
    if !found? {
        return Ok(None);
    }
    // The solutions are not type-checked, and need not be: each one is a
    // subterm of `ty`, which is well typed, taken at the position of its
    // parameter in the subject. Nothing downstream reads them but the
    // conversion below, which compares the instance they build with `ty`.
    let Some(solutions) = matcher.solved(cx, rec)? else {
        return Ok(None);
    };
    // The matcher only proposes. What is believed is that the hypothesis at
    // those arguments gives the type, by conversion.
    let Some(instance) = instance(cx, hypothesis, &opened.arities, &solutions, rec)? else {
        return Ok(None);
    };
    let Some(instance) = subject_of(cx, former, &instance, rec)? else {
        return Ok(None);
    };
    let same = equal(cx, levels, depth, ty, &instance, rec)?;
    Ok(same.then_some((opened.arities, solutions)))
}

/// Whether a type is a hypothesis about sizes: `NoSize(X)`, or a function
/// type whose result is one, through any number of parameter lists.
///
/// # Cost
///
/// One [`is_fact_of`]: opens the parameter lists of the type once, a
/// [`force_at`] and a [`close_body`] for each.
///
/// # Called by
///
/// `crate::check::erased::declared_size`,
/// `lus_elab::holes::Decide::no_size_hole`,
/// `lus_elab::holes::Decide::no_size_facts`.
pub fn is_hypothesis<'r>(cx: &Cx<'r>, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
    is_fact_of(
        cx,
        cx.signature().builtins().global(Known::PreludeNoSize),
        ty,
        rec,
    )
}

/// Whether a type is a fact of the form of the judgment `former`: `former(X)`,
/// or a function type whose result is one, through any number of parameter
/// lists (`lang.md` section 3).
///
/// # Cost
///
/// One [`open_hypothesis`]: a [`force_at`] and a [`close_body`] for each
/// parameter list of the type, bounded by `MAX_DEPTH` lists. Does not match
/// anything.
///
/// # Called by
///
/// [`is_hypothesis`], `crate::check::usage::Walk::objective_facts_of`,
/// `lus_elab::holes::Decide::objective_hole`,
/// `lus_elab::holes::Decide::no_mask_hole`,
/// `lus_elab::holes::Decide::splits_hole`.
pub fn is_fact_of<'r>(
    cx: &Cx<'r>,
    former: Option<GlobalId>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    // A closed type is read inside a branch too: its binders are opened
    // past every local a branch defined (`lang.md` 2.6).
    Ok(open_hypothesis(cx, cx.past_defs(), Subject::Of(former), ty, rec)?.is_some())
}

/// A hypothesis with its parameters opened: the level of the first unknown,
/// how many each parameter list has, and the `S` of the `NoSize(S)` it ends
/// in.
struct OpenHypothesis<'r> {
    base: Lvl,
    arities: Vec<u32>,
    subject: Value<'r>,
}

/// Opens every parameter list of a hypothesis under fresh variables, down to
/// the `NoSize(S)` it gives. `None` when it gives something else.
///
/// The variables stand above everything in scope: above the context the
/// question stands in and above the environment the hypothesis was written
/// in, whichever reaches further, so that no unknown can be taken for a
/// variable of the program.
fn open_hypothesis<'r>(
    cx: &Cx<'r>,
    depth: Lvl,
    former: Subject,
    hypothesis: &Value<'r>,
    rec: u32,
) -> Result<Option<OpenHypothesis<'r>>, CoreError> {
    let mut value = *hypothesis;
    let mut base: Option<Lvl> = None;
    let mut next = depth;
    let mut arities = Vec::new();
    for step in 0..MAX_DEPTH {
        let at = rec.saturating_add(step);
        // A judgment that is a definition, as `NoSize` is, is read where it
        // is written.
        if let Some(subject) = subject_of(cx, former, &value, at)? {
            return Ok(Some(OpenHypothesis {
                base: base.unwrap_or(depth),
                arities,
                subject,
            }));
        }
        match force_at(cx, value, at)? {
            Value::Pi(closure, _) => {
                // The unknowns of every list follow one another, so a list
                // whose environment reaches past the ones before it has no
                // place among them.
                match base {
                    None => {
                        next = Lvl(depth.0.max(closure.env.len()));
                        base = Some(next);
                    }
                    Some(_) if closure.env.len() > next.0 => return Ok(None),
                    Some(_) => {}
                }
                let arity = cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..arity)
                    .map(|place| Value::var(Lvl(next.0.saturating_add(place))))
                    .collect();
                value = close_body(cx, &closure, &fresh, at)?;
                arities.push(arity);
                next = Lvl(next.0.saturating_add(arity));
            }
            other => {
                let subject = subject_of(cx, former, &other, at)?;
                return Ok(subject.map(|subject| OpenHypothesis {
                    base: base.unwrap_or(depth),
                    arities,
                    subject,
                }));
            }
        }
    }
    Err(CoreError::TooDeep)
}

/// The hypothesis at the arguments the matcher found: each parameter list
/// closed with its share of them, down to the fact it ends in.
fn instance<'r>(
    cx: &Cx<'r>,
    hypothesis: &Value<'r>,
    arities: &[u32],
    solutions: &[Value<'r>],
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let mut value = *hypothesis;
    let mut rest = solutions;
    for &arity in arities {
        let Value::Pi(closure, _) = force_at(cx, value, rec)? else {
            return Ok(None);
        };
        if cx.store().telescope_len(closure.telescope) != arity {
            return Ok(None);
        }
        let split = arity as usize;
        let (Some(now), Some(later)) = (rest.get(..split), rest.get(split..)) else {
            return Ok(None);
        };
        value = close_body(cx, &closure, now, rec)?;
        rest = later;
    }
    Ok(Some(value))
}

/// What a fact speaks of: the `X` of a judgment `former(X)`, or the `P` of
/// a bound on a depth, `NaturalLessOrEqual(depth(P), e)` or `NaturalLess(depth(P), .Successor(e))`
/// (`lang.md` 3.6).
#[derive(Clone, Copy)]
enum Subject {
    /// A judgment of one parameter read off a type.
    Of(Option<GlobalId>),
    /// A bound on the depth of a type.
    DepthAtMost,
}

/// The subject of a fact as `subject` reads it, or `None` when the fact is
/// of another form.
fn subject_of<'r>(
    cx: &Cx<'r>,
    subject: Subject,
    value: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    match subject {
        Subject::Of(former) => argument_of(cx, former, value, rec),
        Subject::DepthAtMost => Ok(depth_at_most(cx, value, rec)?.map(|(of, _)| of)),
    }
}

/// `P` and `e` when `value` is `NaturalLessOrEqual(depth(P), e)` or `NaturalLess(depth(P), .Successor(e))`.
fn depth_at_most<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    rec: u32,
) -> Result<Option<(Value<'r>, Value<'r>)>, CoreError> {
    let Some(depth) = cx.signature().builtins().global(Known::PreludeDepth) else {
        return Ok(None);
    };
    // `NaturalLessOrEqual` is a definition by recursion, read where its call
    // stands; `NaturalLess` reaches it in one step (`lang.md` 2.11).
    let Some((left, bound)) = crate::arith::goal::natural_at_most(cx, value)? else {
        return Ok(None);
    };
    let (left, bound) = (&left, &bound);
    let of_depth = |cx: &Cx<'r>, value: &Value<'r>| -> Result<Option<Value<'r>>, CoreError> {
        Ok(match force_at(cx, *value, rec)? {
            Value::Rigid(Head::Global(id, ..), spine) if id == depth => match spine.as_slice() {
                [Elim::App(of)] if of.len() == 1 => of.first().cloned(),
                _ => None,
            },
            _ => None,
        })
    };
    if let Some(of) = of_depth(cx, left)? {
        return Ok(Some((of, *bound)));
    }
    // `NaturalLess(depth(P), .Successor(e))` is `NaturalLessOrEqual(.Successor(depth(P)), .Successor(e))`: the goal
    // form of a depth (`lang.md` 3.6), which says `P` reaches no more than `e`.
    let (Some(left), Some(bound)) = (succ_of(cx, left, rec)?, succ_of(cx, bound, rec)?) else {
        return Ok(None);
    };
    Ok(of_depth(cx, &left)?.map(|of| (of, bound)))
}

/// `n` when `value` is `.Successor(n)`, a constructor or a number above zero.
fn succ_of<'r>(cx: &Cx<'r>, value: &Value<'r>, rec: u32) -> Result<Option<Value<'r>>, CoreError> {
    let forced = force_at(cx, *value, rec)?;
    let Some(found) = as_constructor(cx, &forced) else {
        return Ok(None);
    };
    if Some(found.ctor)
        != cx
            .signature()
            .builtins()
            .ctor(Known::PreludeNaturalSuccessor)
    {
        return Ok(None);
    }
    Ok(found.fields.first().cloned())
}

/// The bound that a fact `NaturalLessOrEqual(depth(P), e)`, or a function type that ends in
/// one, gives the depth of `ty`: `e` at the instance where `P` is `ty`
/// (`lang.md` 3.6). `None` when the fact is of another form or does not
/// cover `ty`.
///
/// # Cost
///
/// One [`matched`], which see, and one more closing of the parameter lists
/// of the fact at the arguments found.
///
/// # Mirrors
///
/// `lus_kernel::formation::bound_by` reads such a fact again where the
/// depth walk meets a part nothing computes.
///
/// # Called by
///
/// `crate::depth::bounded`, for the depth walk.
pub fn depth_bound_by<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    (hypothesis, ty): (&Value<'r>, &Value<'r>),
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Some((arities, solutions)) = matched(
        cx,
        levels,
        depth,
        Subject::DepthAtMost,
        (hypothesis, ty),
        rec,
    )?
    else {
        return Ok(None);
    };
    let Some(instance) = instance(cx, hypothesis, &arities, &solutions, rec)? else {
        return Ok(None);
    };
    Ok(depth_at_most(cx, &instance, rec)?.map(|(_, bound)| bound))
}

/// Whether a type is a fact on a depth: `NaturalLessOrEqual(depth(P), e)`, or a function
/// type whose result is one (`lang.md` 3.6).
///
/// # Cost
///
/// As [`is_fact_of`]: one opening of its parameter lists.
///
/// # Called by
///
/// `lus_elab::holes::Decide::depth_hole`.
pub fn is_depth_fact<'r>(cx: &Cx<'r>, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
    Ok(open_hypothesis(cx, cx.past_defs(), Subject::DepthAtMost, ty, rec)?.is_some())
}

/// The proof of `NoSize(ty)` where the size of `ty` computes to `0`:
/// `.Reflexivity` (`lang.md` 3.3).
///
/// # Cost
///
/// Applies `NoSize` to the type and forces the goal and its size, which
/// is the computation of the size of the type; then one
/// `crate::eval::refl_of`. The cost is the cost of reducing that size to a
/// number.
///
/// # Called by
///
/// `lus_elab::holes::Decide::no_size_hole`.
pub fn by_computation<'r>(cx: &Cx<'r>, ty: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
    let Some(no_size) = cx.signature().builtins().global(Known::PreludeNoSize) else {
        return Ok(None);
    };
    let head = crate::make::global_value(cx, no_size)?;
    let goal = crate::eval::apply(cx, head, cx.region().run([*ty]))?;
    let Value::TypeCon(_, args, ..) = force_at(cx, goal, 0)? else {
        return Ok(None);
    };
    let [_, size, _] = args.as_ref() else {
        return Ok(None);
    };
    let zero = matches!(force_at(cx, *size, 0)?, Value::Nat(n) if *n == BigUint::from(0u8));
    if !zero {
        return Ok(None);
    }
    crate::eval::refl_of(cx, &goal, 0)
}

/// Whether two values are the same by conversion, with nothing solved.
fn equal<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    one: &Value<'r>,
    other: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let answer = convert_at(cx, levels, at, one, other, &mut NoSolving, rec)?;
    Ok(matches!(answer, Conv::Equal))
}

/// First-order matching of the subject of a hypothesis against a type. The
/// unknowns are the levels from `base` up to `top`, one for each parameter
/// of the hypothesis.
struct Matcher<'r> {
    base: Lvl,
    top: Lvl,
    solutions: Vec<Option<Value<'r>>>,
}

impl<'r> Matcher<'r> {
    /// The place of an unknown among the solutions, when the level is one.
    fn unknown(&self, level: Lvl) -> Option<usize> {
        if level.0 >= self.base.0 && level.0 < self.top.0 {
            Some(level.0.saturating_sub(self.base.0) as usize)
        } else {
            None
        }
    }

    /// Whether any unknown stands in a value.
    fn mentions_an_unknown(
        &self,
        cx: &Cx<'r>,
        value: &Value<'r>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        for level in self.base.0..self.top.0 {
            if occurs(cx, Lvl(level), self.top, value, false, rec)? != Occurs::Absent {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Matches a part of the subject against a part of the type. Both are
    /// forced without unfolding: what is matched is what was written.
    fn pattern(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        pattern: &Value<'r>,
        target: &Value<'r>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let rec = rec.saturating_add(1);
        // A part with no unknown in it has nothing to find, and the two are
        // compared as they are.
        if !self.mentions_an_unknown(cx, pattern, rec)? {
            return equal(cx, levels, self.top, pattern, target, rec);
        }
        let pattern = force_at_with(cx, *pattern, rec, Unfolding::No)?;
        let forced = force_at_with(cx, *target, rec, Unfolding::No)?;
        match (&pattern, &forced) {
            (Value::Rigid(Head::Var(level), spine), _) => match self.unknown(*level) {
                // An unknown applied to arguments asks for a function, which
                // no first-order answer gives.
                Some(_) if !spine.is_empty() => Ok(false),
                Some(place) => self.bind(cx, levels, place, target, rec),
                None => match &forced {
                    Value::Rigid(Head::Var(other), second) if other == level => {
                        self.spines(cx, levels, spine, second, rec)
                    }
                    _ => Ok(false),
                },
            },
            (
                Value::Rigid(Head::Global(one, ..), first),
                Value::Rigid(Head::Global(other, ..), second),
            ) => {
                if one != other {
                    return Ok(false);
                }
                self.spines(cx, levels, first, second, rec)
            }
            (
                Value::Unfold(UnfoldHead::Global(one, ..), first, _),
                Value::Unfold(UnfoldHead::Global(other, ..), second, _),
            ) => {
                if one != other {
                    return Ok(false);
                }
                self.spines(cx, levels, first, second, rec)
            }
            (Value::TypeCon(one, first, ..), Value::TypeCon(other, second, ..)) => {
                if one != other {
                    return Ok(false);
                }
                self.all(cx, levels, first, second, rec)
            }
            // An array type, at its element and its length.
            (Value::Array(one), Value::Array(other)) => {
                let first = [one.0, one.1];
                let second = [other.0, other.1];
                self.all(cx, levels, &first, &second, rec)
            }
            // A closed number counts as `zero` or `successor` of the one before it
            // (`lang.md` 2.11), so `successor(p)` peels one off a literal.
            (Value::Ctor(..), Value::Ctor(..) | Value::Nat(_)) => {
                let (Some(one), Some(other)) =
                    (as_constructor(cx, &pattern), as_constructor(cx, &forced))
                else {
                    return Ok(false);
                };
                if one.ctor != other.ctor {
                    return Ok(false);
                }
                self.all(cx, levels, &one.fields, &other.fields, rec)
            }
            // A lambda, a function type, a metavariable, a stuck loop, or two
            // shapes that differ: no first-order match is sure there.
            _ => Ok(false),
        }
    }

    /// An unknown met: bound the first time, and compared by conversion with
    /// what it was bound to every time after.
    fn bind(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        place: usize,
        target: &Value<'r>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let top = self.top;
        match self.solutions.get_mut(place) {
            Some(Some(before)) => {
                let before = *before;
                equal(cx, levels, top, &before, target, rec)
            }
            Some(slot) => {
                *slot = Some(*target);
                Ok(true)
            }
            None => Ok(false),
        }
    }

    /// Two lists of values, place by place.
    fn all(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        patterns: &[Value<'r>],
        targets: &[Value<'r>],
        rec: u32,
    ) -> Result<bool, CoreError> {
        if patterns.len() != targets.len() {
            return Ok(false);
        }
        for (pattern, target) in patterns.iter().zip(targets.iter()) {
            if !self.pattern(cx, levels, pattern, target, rec)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Two spines of the same length: calls with as many arguments, and the
    /// same field. A `match` that waits on a stuck value is no first-order
    /// shape.
    fn spines(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        first: &Spine<'r>,
        second: &Spine<'r>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        if first.len() != second.len() {
            return Ok(false);
        }
        for (one, other) in first.iter().zip(second.iter()) {
            let fits = match (one, other) {
                (Elim::App(left), Elim::App(right)) => self.all(cx, levels, left, right, rec)?,
                (Elim::Proj(left, _), Elim::Proj(right, _)) => left == right,
                _ => false,
            };
            if !fits {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Every solution, once each unknown has one and none of them mentions a
    /// level at or above the base. A solution comes from the type, which
    /// stands below the base; one that reached that high would name an
    /// unknown, or a variable the type does not have.
    fn solved(&self, cx: &mut Cx<'r>, rec: u32) -> Result<Option<Vec<Value<'r>>>, CoreError> {
        let mut out = Vec::with_capacity(self.solutions.len());
        for solution in &self.solutions {
            let Some(solution) = solution else {
                return Ok(None);
            };
            // Writing the value out under the binders below the base is what
            // says that it needs none above: a level there has no index.
            match quote_at(cx, self.base, solution, QuoteMode::Folded, rec) {
                Ok(_) => out.push(*solution),
                Err(CoreError::BadId) => return Ok(None),
                Err(error) => return Err(error),
            }
        }
        Ok(Some(out))
    }
}

/// Rule 1: a declared type has a size when it is in the backend's table,
/// `FixedInteger`, `Float`, `Vector`, `Pointer` and `Thread`, and none otherwise (`lang.md` 2.2, 3.3). `Text` is not
/// in it: it has no size of its own, and its bytes are held behind a `Pointer`.
/// A definition that is stuck never unfolds, so nothing of it can be
/// read.
fn declared<'r>(cx: &Cx<'r>, id: GlobalId) -> Result<NoSize, CoreError> {
    let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
    Ok(match decl.kind {
        GlobalKind::Extern if in_table(cx, id) => NoSize::No(SizeReason::Extern(id)),
        GlobalKind::Extern => NoSize::Yes,
        GlobalKind::Def => NoSize::No(SizeReason::Unknown),
    })
}

/// Rule 1 for an integer type: `FixedInteger(sign, width)` has as many bits as
/// its width, whatever its sign (`lang.md` 3.3 and section 5), so at a closed
/// width the backend's table gives it a layout. A width that is not closed
/// names no row of the table: the type is not known, and counts as having a
/// size.
fn integer<'r>(cx: &Cx<'r>, ty: &Value<'r>, id: GlobalId, rec: u32) -> Result<NoSize, CoreError> {
    Ok(match closed_width_at(cx, ty, rec)? {
        Some(_) => NoSize::No(SizeReason::Extern(id)),
        None => NoSize::No(SizeReason::Unknown),
    })
}

/// Whether a declared type has a size of its own (`lang.md` 2.2, 3.3): an
/// integer, a float, a vector, a `Byte`, a `Pointer` or a `Thread`, of the declared types whose
/// layout section 5 states.
///
/// # Cost
///
/// Constant: one call of [`crate::layout::declared`].
pub fn in_table<'r>(cx: &Cx<'r>, id: GlobalId) -> bool {
    use crate::layout::Declared;
    matches!(
        crate::layout::declared(cx, id),
        Some(
            Declared::Integer
                | Declared::Float
                | Declared::Vector
                | Declared::Byte
                | Declared::Ref
                | Declared::Thread
        )
    )
}

/// Whether a field is there at runtime: written `linear`, or nothing written on
/// it and its type of class `linear` or `free` at this instance (`lang.md` 1.3, rule
/// 2). A field written `tracked` or of class `tracked` is a token, which is
/// not. A class that is not known counts as `linear`, which is there.
///
/// # Mirrors
///
/// `lus_kernel::size::is_erased` checks this again: a field held at `ghost` or
/// tracked is not in the program that runs (`lang.md` 1.3).
fn is_runtime<'r>(
    walk: &Walk<'_, 'r, Size<'_, 'r>>,
    written: Written,
    ty: &Value<'r>,
) -> Result<bool, CoreError> {
    match written {
        Written::Ghost | Written::Tracked => Ok(false),
        // `linear` stands only on a type of class `free` (`lang.md` 1.2).
        Written::Once => Ok(true),
        Written::None => Ok(walk.class(ty)?.counts_as().in_program()),
    }
}

/// Whether the result types of two constructors unify or may unify, asked as
/// in `lang.md` 2.6 with the fields of both constructors as variables. `None`
/// means they cannot, which is what rule 3 wants.
fn results_unify<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    (given, at): (&[Value<'r>], crate::value::Levels<'r>),
    pair: (CtorId, CtorId),
    rec: u32,
) -> Result<Option<SizeReason>, CoreError> {
    let (first, second) = pair;
    let left = cx.signature().ctor(first).ok_or(CoreError::BadId)?;
    // Whether the two may meet is read off the declaration (`lang.md` 3.3);
    // the unification below only finds the equation the reason shows.
    let owner = cx
        .signature()
        .type_con(left.type_con)
        .ok_or(CoreError::BadId)?;
    let place = |ctor| owner.ctors.iter().position(|each| *each == ctor);
    if let (Some(i), Some(j)) = (place(first), place(second))
        && !owner.may_meet(i, j)
    {
        return Ok(None);
    }
    // The constructors at the levels of the mention (`lang.md` 1.4).
    let under_params =
        crate::eval::former_env(cx, left.type_con, at).extend(cx.region(), given.iter().cloned());
    let (owner, left_fields, left_results) =
        (left.type_con, left.own_fields, left.own_result_indices);
    let right = cx.signature().ctor(second).ok_or(CoreError::BadId)?;
    let (right_fields, right_results) = (right.own_fields, right.own_result_indices);
    // The fields of the two constructors are different variables, so the
    // second lot stands above the first.
    let left_arity = cx.store().telescope_len(left_fields);
    let right_arity = cx.store().telescope_len(right_fields);
    let (_, left_env) = open_binders(cx, left_fields, &under_params, depth, rec)?;
    let right_base = Lvl(depth.0.saturating_add(left_arity));
    let (_, right_env) = open_binders(cx, right_fields, &under_params, right_base, rec)?;
    let left_terms = cx.store().terms(left_results).to_vec();
    let right_terms = cx.store().terms(right_results).to_vec();
    let mut lefts = Vec::with_capacity(left_terms.len());
    let mut rights = Vec::with_capacity(left_terms.len());
    // Two constructors of one type give the same indices. Were one to give
    // fewer, the equations left out would only make the answer likelier to be
    // "they unify", which is the side that keeps a tag.
    for (one, other) in left_terms.iter().zip(right_terms.iter()) {
        lefts.push(eval_at(cx, &left_env, *one, rec)?);
        rights.push(eval_at(cx, &right_env, *other, rec)?);
    }
    // Each equation carries its type, so that two values of a type that has
    // one value are not read as a clash (`lang.md` 2.6).
    let left_types = index_types(cx, (owner, at), given, &lefts, rec)?;
    let right_types = index_types(cx, (owner, at), given, &rights, rec)?;
    let equations: Vec<Equation> = lefts
        .into_iter()
        .zip(rights)
        .zip(left_types.into_iter().zip(right_types))
        .map(|((left, right), types)| Equation {
            left,
            right,
            types: Some(types),
        })
        .collect();
    let above = Lvl(depth
        .0
        .saturating_add(left_arity)
        .saturating_add(right_arity));
    let before = cx.def_count();
    // The question is the checker's own and not a use's, so the level edges it
    // records belong to no place in the source: the answer for a type is the
    // same whoever asks.
    let answer = unify_indices_at(cx, levels, above, Origin::CHECKER, &equations, rec)?;
    // A fit leaves the definitions it made in force, and nothing is elaborated
    // under them here.
    cx.truncate_defs(before);
    let equation = match answer {
        Indices::No { .. } => None,
        // An equation left open counts as "may unify", and the reason shows
        // the first (`lang.md` 3.3).
        Indices::Yes { open, .. } => match open.first() {
            Some(first) => Some((
                quote(cx, above, &first.equation.left, QuoteMode::Folded)?,
                quote(cx, above, &first.equation.right, QuoteMode::Folded)?,
            )),
            None => None,
        },
    };
    Ok(Some(SizeReason::TwoCtors(Box::new(UnifyingCtors {
        first,
        second,
        equation,
    }))))
}

/// Every binder of a telescope with its type evaluated, and the environment
/// that gives each one a fresh variable, the first at `base`.
///
/// A constructor's fields are a telescope with no body, so `open_telescope`,
/// which wants a closure, does not fit.
fn open_binders<'r>(
    cx: &Cx<'r>,
    telescope: TelescopeId,
    env: &Env<'r>,
    base: Lvl,
    rec: u32,
) -> Result<(Vec<(Binder, Value<'r>)>, Env<'r>), CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut env = *env;
    let mut open = Vec::with_capacity(binders.len());
    for (place, binder) in binders.into_iter().enumerate() {
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        open.push((binder, ty));
        env = env.push(
            cx.region(),
            Value::var(Lvl(base.0.saturating_add(count(place)))),
        );
    }
    Ok((open, env))
}

/// The reason for a field that has a size.
fn sized_field(ctor: Option<CtorId>, field: u32, name: Name, why: SizeReason) -> SizeReason {
    SizeReason::Field(Box::new(SizedField {
        ctor,
        field,
        name,
        why,
    }))
}

// ---- splits ----------------------------------------------------------------------

/// Whether an access to a cell of a type may be split by part (`lang.md`
/// 3.7): whether every token a content of the type holds has a part.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Splits {
    /// Every token it holds has a part, or it holds none.
    Yes,
    /// It does not split, or nothing says that it does, and this is why.
    No(NoPart),
}

impl Splits {
    /// True for `Yes` only.
    pub fn is_yes(&self) -> bool {
        matches!(self, Splits::Yes)
    }
}

/// Why a type does not split. It is what LUS4019 shows: "the content holds
/// a `Prophecy`".
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NoPart {
    /// It holds a token of this declared type, which has no part.
    Holds(GlobalId),
    /// Nothing the rules of `lang.md` 3.7 read: a type variable whose sort
    /// is not `free Type` or `ghost Type`, a term that does not reduce. A
    /// hypothesis `Splits(T)` is what answers those.
    Unknown,
}

/// Whether `ty` splits, where `locals` holds the types of the variables in
/// scope around it and `known` the type of each hypothesis `Splits(X)` in
/// scope.
///
/// An `Allocation`, a `Stake`, a `Seen` and a `Shell` have a part. An `Access`
/// to a cell of `U` holds what a content of `U` holds, so it splits when `U`
/// does. Any other declared type of class `tracked` is a token with no part.
/// A declared type of another class holds no token, and an array holds what
/// its element does. A `type` and a tuple type split when the type of every
/// field that is not written `ghost` does, `Self` counting as one that does: the
/// former at all the same parameters. A function type and a sort hold no
/// token. A `match` that does not reduce splits when each of its branches
/// does. A type variable splits when its sort is `free Type` or `ghost Type`.
///
/// # Cost
///
/// Clones `known` and the type, then one `crate::walk::Walk::judge` of the
/// type, which reads each field of a `type` under its parameters and stops at
/// the first part that does not split. Each hypothesis in `known` is tried
/// against each type the walk reaches, through `crate::walk::Walk::said`, a
/// conversion each; `known` is cloned again at every such try.
///
/// # Mirrors
///
/// `lus_kernel::forms::splits` checks this again: every token a content of the
/// type holds has a part (`lang.md` 3.7).
///
/// # Called by
///
/// `lus_elab::holes::Decide::splits_hole`.
pub fn splits<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
    known: &[Value<'r>],
) -> Result<Splits, CoreError> {
    let rules = Parts {
        known: known.to_vec(),
    };
    let mut walk = Walk::new(cx, levels, locals, rules);
    walk.judge(*ty, 0)
}

/// The rules of `Splits`: the type of each fact `Splits(X)` in scope, or of
/// a family of them.
struct Parts<'r> {
    known: Vec<Value<'r>>,
}

impl<'r> Rules<'r> for Parts<'r> {
    type Answer = Splits;

    const SELF_AT: SelfAt = SelfAt::All;

    fn neutral() -> Splits {
        Splits::Yes
    }

    fn goes_on(_: &Walk<'_, 'r, Self>, answer: &Splits) -> bool {
        answer.is_yes()
    }

    /// A hypothesis in scope settles the type it speaks of.
    fn fact(walk: &mut Walk<'_, 'r, Self>, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
        let former = walk.cx.signature().builtins().global(Known::PreludeSplits);
        let known = walk.rules.known.clone();
        walk.said(former, &known, ty, rec)
    }

    fn declared(
        walk: &mut Walk<'_, 'r, Self>,
        id: GlobalId,
        args: &[Value<'r>],
        whole: Value<'r>,
        rec: u32,
    ) -> Result<Splits, CoreError> {
        let builtins = *walk.cx.signature().builtins();
        // An access holds what the content of its cell holds.
        if builtins.global(Known::MemoryAccess) == Some(id) {
            return match args.first() {
                Some(held) => walk.judge(*held, rec),
                None => Ok(Splits::No(NoPart::Unknown)),
            };
        }
        let parted = [
            builtins.global(Known::MemoryAllocation),
            builtins.global(Known::InvariantStake),
            builtins.global(Known::AtomicSeen),
            builtins.global(Known::MemoryShell),
        ];
        if parted.contains(&Some(id)) {
            return Ok(Splits::Yes);
        }
        let decl = walk.cx.signature().global(id).ok_or(CoreError::BadId)?;
        if decl.kind != GlobalKind::Extern {
            return Ok(Splits::No(NoPart::Unknown));
        }
        Ok(match walk.class(&whole)? {
            Class4::Tracked => Splits::No(NoPart::Holds(id)),
            Class4::Zero | Class4::One | Class4::Many => Splits::Yes,
            Class4::Unknown => Splits::No(NoPart::Unknown),
        })
    }

    /// A function is code or nothing: it holds no token.
    fn function(
        _: &mut Walk<'_, 'r, Self>,
        _: &Value<'r>,
        _: u32,
    ) -> Result<Option<Splits>, CoreError> {
        Ok(Some(Splits::Yes))
    }

    /// A type variable of `free Type` or of `ghost Type` stands for types that hold
    /// no token. The token of an allocator has a part, as an `Allocation` has
    /// (`lang.md` 3.7, 4.7). Any other waits for a hypothesis.
    fn leaf(
        walk: &mut Walk<'_, 'r, Self>,
        whole: Value<'r>,
        rec: u32,
    ) -> Result<Splits, CoreError> {
        let lookup = |level: Lvl| walk.type_at(level);
        if crate::check::tokens::allocator_token(walk.cx, &lookup, &whole, rec)?.is_some() {
            return Ok(Splits::Yes);
        }
        Ok(match walk.class(&whole)? {
            Class4::Many | Class4::Zero => Splits::Yes,
            _ => Splits::No(NoPart::Unknown),
        })
    }

    /// A field written `ghost` is only mentioned: it holds no token.
    fn counts(_: &Walk<'_, 'r, Self>, binder: &Binder, _: &Value<'r>) -> Result<bool, CoreError> {
        Ok(binder.written != Written::Ghost)
    }
}
