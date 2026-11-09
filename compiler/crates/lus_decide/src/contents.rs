//! The steps of the contents (`lang.md` 3.1, "Contents"): a rewriting layer
//! between decided arithmetic and decided equality.
//!
//! The content of an array is a list of cells, and what a read needs is the
//! cell at an index. [`normalize`] brings every `content_at` and every `length`
//! of a content term to a constructor where it can, one step at a time. Each
//! step is a lemma of the prelude, and each condition a step needs is asked of
//! 3.1 under the hypotheses in scope and answered with a decided term. So what
//! comes out is a chain of lemma applications that the core checks like any
//! other term, and nothing here is trusted.
//!
//! When 3.1 decides neither `Equal(i, j)` nor its negation at a read over a
//! write, [`reach`] checks the goal twice, once under each, and it holds when
//! both sides give the constructor it needs. A read in a goal of another
//! shape is the value both sides give, when they give one. More such than the work of a definition allows
//! splits is a limit of the compiler, not of the language. The proof of a
//! split is an erased `match` on `decide_natural_equal(i, j)` of the prelude, whose two
//! branches are the two sides, each under its hypothesis ([`join`]).
//!
//! [`full`] is what a read asks: the 3.2 closure of `content_at(content, i)`,
//! after the steps, holds a term `.Initialized(v)`, and `v` is what is read. The
//! hypotheses the closure reads are brought to normal form by the steps
//! first.
//!
//! The functions, the constructors and the lemmas of the prelude are known by
//! the ids of [`ContentNames`], which [`ContentNames::from_builtins`] reads.

use std::rc::Rc;

use lus_core::arith::translate::{Kept, Translated, translate, translate_kept};
use lus_core::check::typing::{Locals, type_of_at};
use lus_core::conv::converts_unsolved;
use lus_core::eval::{Cx, Unfolding, eval_at, force_at, force_at_with};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote_at};
use lus_core::value::{Elim, Head, Levels, UnfoldHead, Value};
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Ix, Lvl, Mark, Name, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::Builtins;
use lus_term::store::Evidence;
use lus_term::term::{Binder, BranchData, DecidedData, MatchData, PiClass, Term, Written};

use crate::closure::{Closure, Node, Reason};
use crate::omega::{Decision, decide};
use crate::proof::{Reasons, Terms, computed, curry, proof, refl_at, refl_of};
use crate::{app, apply};

/// How deep a step may ask for another normalization: a condition on a
/// `length` normalizes that `length` first, and its own steps may ask again.
const MAX_NESTING: u32 = 8;

/// How deep one term is walked. A content is a short chain of writes in any
/// real program; a longer one is left as it is, which loses a step and never
/// makes one up.
const MAX_WALK: u32 = 200;

// ---- the names -----------------------------------------------------------------

/// The lemmas of the prelude that the steps are (`lang.md` 3.1).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Lemma {
    /// `content_at(update(c, i, v), i)` is `v` when `i` is in range.
    ContentAtUpdateSame,
    /// `content_at(update(c, i, v), j)` is `content_at(c, j)` when `i` is not `j`.
    ContentAtUpdateOther,
    /// A read on the left of an `append`.
    ContentAtAppendLeft,
    /// A read on the right of an `append`.
    ContentAtAppendRight,
    /// A read in range of a `replicate`.
    ContentAtReplicate,
    /// A read of a full array.
    ContentAtContents,
    /// A read of the left piece of a split.
    ContentAtTake,
    /// A read of the right piece of a split.
    ContentAtDrop,
    /// A write keeps the length.
    LengthUpdate,
    /// The length of an `append` is the sum.
    LengthAppend,
    /// The length of a `take` that fits.
    LengthTake,
    /// The length of a `drop`, truncated.
    LengthDrop,
    /// `contents` keeps the length.
    LengthContents,
    /// The length of a `replicate` is its count.
    LengthReplicate,
    /// `set_nth` keeps the length.
    LengthSetNth,
    /// A write in the full part of an array is a `set_nth` of its items.
    SetNthAppend,
    /// The length of any `take`: the smaller of its count and its list.
    /// It is read where the library states it, and is in no slot of
    /// [`Lemma::ALL`].
    LengthTakeAny,
}

impl Lemma {
    /// Every lemma, in the order [`ContentNames::lemmas`] holds them.
    pub const ALL: [Lemma; 16] = [
        Lemma::ContentAtUpdateSame,
        Lemma::ContentAtUpdateOther,
        Lemma::ContentAtAppendLeft,
        Lemma::ContentAtAppendRight,
        Lemma::ContentAtReplicate,
        Lemma::ContentAtContents,
        Lemma::ContentAtTake,
        Lemma::ContentAtDrop,
        Lemma::LengthUpdate,
        Lemma::LengthAppend,
        Lemma::LengthTake,
        Lemma::LengthDrop,
        Lemma::LengthContents,
        Lemma::LengthReplicate,
        Lemma::LengthSetNth,
        Lemma::SetNthAppend,
    ];

    /// The name the prelude gives the lemma.
    pub fn name(self) -> &'static str {
        match self {
            Lemma::ContentAtUpdateSame => "update_writes_its_index",
            Lemma::ContentAtUpdateOther => "update_keeps_other_indices",
            Lemma::ContentAtAppendLeft => "append_keeps_left_contents",
            Lemma::ContentAtAppendRight => "append_shifts_right_contents",
            Lemma::ContentAtReplicate => "every_content_of_replicate_is_value",
            Lemma::ContentAtContents => "contents_hold_initialized_elements",
            Lemma::ContentAtTake => "take_keeps_contents_below_count",
            Lemma::ContentAtDrop => "drop_shifts_contents_by_count",
            Lemma::LengthUpdate => "update_keeps_length",
            Lemma::LengthAppend => "length_of_append_is_sum_of_lengths",
            Lemma::LengthTake => "length_of_take_is_count",
            Lemma::LengthTakeAny => "length_of_take_is_minimum",
            Lemma::LengthDrop => "length_of_drop_is_difference",
            Lemma::LengthContents => "contents_keep_length",
            Lemma::LengthReplicate => "length_of_replicate_is_count",
            Lemma::LengthSetNth => "setting_element_keeps_length",
            Lemma::SetNthAppend => "update_inside_items_sets_element",
        }
    }
}

/// The ids of what the steps read and write: the functions of the prelude
/// over lists and contents, the constructors of `Content` and `List`, the lemmas,
/// and the decision a split is a `match` on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ContentNames {
    /// `content_at`.
    pub content_at: GlobalId,
    /// `update`.
    pub update: GlobalId,
    /// `append`.
    pub append: GlobalId,
    /// `replicate`.
    pub replicate: GlobalId,
    /// `contents`.
    pub contents: GlobalId,
    /// `take`.
    pub take: GlobalId,
    /// `drop`.
    pub drop: GlobalId,
    /// `length`.
    pub length: GlobalId,
    /// `set_nth`.
    pub set_nth: GlobalId,
    /// `Content`.
    pub content: TypeConId,
    /// `Content.Uninitialized`.
    pub uninit: CtorId,
    /// `Content.Initialized`.
    pub init: CtorId,
    /// `List`.
    pub list: TypeConId,
    /// `List.Nil`.
    pub nil: CtorId,
    /// `List.Prepend`.
    pub cons: CtorId,
    /// `decide_natural_equal`, whose `Decision` the proof of a split takes apart.
    pub eq_nat: GlobalId,
    /// The lemmas, in the order of [`Lemma::ALL`].
    pub lemmas: [GlobalId; 16],
    /// `length_of_take_is_minimum` of the prelude, where the library states it.
    pub length_take_any: Option<GlobalId>,
    /// `array_length` of `memory.lus`, the length of the content of an array,
    /// where the library declares it.
    pub array_len: Option<GlobalId>,
}

impl ContentNames {
    /// The id of a lemma, where the library states it.
    pub fn lemma(&self, lemma: Lemma) -> Option<GlobalId> {
        match lemma {
            Lemma::LengthTakeAny => self.length_take_any,
            // The other variants are numbered from zero, one for each slot.
            _ => self.lemmas.get(lemma as usize).copied(),
        }
    }

    /// Reads the ids from the names the checker knows (`lang.md` 2.11).
    /// `None` when one of them is not set, and then no step fires.
    pub fn from_builtins(builtins: &Builtins) -> Option<ContentNames> {
        let b = builtins;
        Some(ContentNames {
            content_at: b.global(Known::PreludeContentAt)?,
            update: b.global(Known::PreludeUpdate)?,
            append: b.global(Known::PreludeAppend)?,
            replicate: b.global(Known::PreludeReplicate)?,
            contents: b.global(Known::PreludeContents)?,
            take: b.global(Known::PreludeTake)?,
            drop: b.global(Known::PreludeDrop)?,
            length: b.global(Known::PreludeLength)?,
            set_nth: b.global(Known::PreludeSetNth)?,
            content: b.type_con(Known::PreludeContent)?,
            uninit: b.ctor(Known::PreludeContentUninitialized)?,
            init: b.ctor(Known::PreludeContentInitialized)?,
            list: b.type_con(Known::PreludeList)?,
            nil: b.ctor(Known::PreludeListNil)?,
            cons: b.ctor(Known::PreludeListPrepend)?,
            eq_nat: b.global(Known::PreludeDecideNaturalEqual)?,
            lemmas: [
                b.global(Known::PreludeUpdateWritesItsIndex)?,
                b.global(Known::PreludeUpdateKeepsOtherIndices)?,
                b.global(Known::PreludeAppendKeepsLeftContents)?,
                b.global(Known::PreludeAppendShiftsRightContents)?,
                b.global(Known::PreludeEveryContentOfReplicateIsValue)?,
                b.global(Known::PreludeContentsHoldInitializedElements)?,
                b.global(Known::PreludeTakeKeepsContentsBelowCount)?,
                b.global(Known::PreludeDropShiftsContentsByCount)?,
                b.global(Known::PreludeUpdateKeepsLength)?,
                b.global(Known::PreludeLengthOfAppendIsSumOfLengths)?,
                b.global(Known::PreludeLengthOfTakeIsCount)?,
                b.global(Known::PreludeLengthOfDropIsDifference)?,
                b.global(Known::PreludeContentsKeepLength)?,
                b.global(Known::PreludeLengthOfReplicateIsCount)?,
                b.global(Known::PreludeSettingElementKeepsLength)?,
                b.global(Known::PreludeUpdateInsideItemsSetsElement)?,
            ],
            length_take_any: b.global(Known::PreludeLengthOfTakeIsMinimum),
            array_len: b.global(Known::PreludeArrayLength),
        })
    }
}

// ---- the scope -----------------------------------------------------------------

/// What every question of one content is asked under: the names, the binders
/// in scope and the hypotheses (`lang.md` 3.1).
pub struct Scope<'a, 'r> {
    /// The ids of the prelude.
    pub names: &'a ContentNames,
    /// The levels of the run, which conversion and typing record into.
    pub levels: &'a mut LevelGraph,
    /// The binders the content stands under. A decided term is closed over
    /// all of them, and a split pushes its hypothesis here.
    pub locals: &'a mut Locals<'r>,
    /// Each hypothesis as the value of its proof and its type.
    hypotheses: Vec<(Value<'r>, Value<'r>)>,
    /// How many binders the scope had when it was made: a split pushes its
    /// hypothesis past them.
    outer: Lvl,
    /// How many hypotheses it had then.
    outer_facts: usize,
    /// How a condition decided under the binders the scope was made with is
    /// written, when the caller closes its decided terms itself.
    close: Option<Close<'a, 'r>>,
    /// What 3.1 makes of the hypotheses, when the caller reads them so.
    made: Option<Made<'r>>,
    /// The pairs of indices of a read that took more splits than the work allowed
    /// splits, when one did: the caller reports the limit and not a cell
    /// that is not full.
    limit: Option<Vec<(Value<'r>, Value<'r>)>>,
    /// The splits above the side of a read that gave no constructor, when
    /// one did not: each the two indices and whether they are equal there.
    failed: Option<Vec<(Value<'r>, Value<'r>, bool)>>,
    /// The binders the scope was made with, as a `congruence` is closed over them
    /// (`lang.md` 2.5): made once for every `congruence` taken there.
    closing: Option<Rc<crate::closed::Scope<'r>>>,
    /// What the conditions of the steps read of the hypotheses the scope was
    /// made with, once one asked it.
    held: Vec<Held<'r>>,
}

/// What a condition of a step reads of the hypotheses of the scope it was
/// made with, under `depth` binders and its first `facts` hypotheses, at
/// one nesting of the steps: the hypotheses that stand there, the equation
/// the steps prove of each `length` in their types, and what 3.1 reads of
/// the hypotheses. None of it reads the condition, and every condition
/// asked there reads the same (`lang.md` 3.1).
struct Held<'r> {
    depth: Lvl,
    facts: usize,
    nesting: u32,
    stated: Vec<(TermId, Value<'r>)>,
    /// Every `length` the hypotheses of `stated` read.
    reads: Vec<Value<'r>>,
    /// The equations the steps prove of `reads`, once they were asked for.
    lengths: Option<Vec<(TermId, Value<'r>)>>,
    kept: Kept<'r>,
}

/// Writes the decided term of a goal in the scope of the caller: the goal,
/// the terms of the hypotheses it was decided under, and its evidence.
///
/// A decided term holds its goal closed over the binders it stands under
/// (`lang.md` 3.1). Where a `match` branch defined some of them, the types
/// of the others may hold only under those definitions (`lang.md` 2.6), and
/// who knows the definitions closes the goal over the binders it needs.
pub type Close<'a, 'r> = &'a mut dyn FnMut(
    &mut Cx<'r>,
    &mut LevelGraph,
    &Value<'r>,
    &[TermId],
    Evidence,
) -> Result<TermId, CoreError>;

/// The hypotheses 3.1 makes of the ones a goal is read under (`lang.md`
/// 3.1): of the values that differ, of the values that are literals, and of
/// the atoms the closure of 3.2 proves equal. It is given the binders, how
/// many of them the goal stands under, the goal and the hypotheses, and
/// gives each made hypothesis as a term under those binders with the type it
/// proves. The rule lives with who decides a hole of 3.1, so a condition of
/// a step and such a hole read one set of hypotheses.
pub type Made<'r> = fn(
    &mut Cx<'r>,
    &mut LevelGraph,
    &Locals<'r>,
    Lvl,
    &Value<'r>,
    &[(TermId, Value<'r>)],
) -> Result<Vec<(TermId, Value<'r>)>, CoreError>;

impl<'a, 'r> Scope<'a, 'r> {
    /// A scope over `locals`, with the hypotheses given as a proof term of
    /// that scope and its type.
    pub fn new(
        cx: &Cx<'r>,
        names: &'a ContentNames,
        levels: &'a mut LevelGraph,
        locals: &'a mut Locals<'r>,
        hypotheses: &[(TermId, Value<'r>)],
    ) -> Result<Scope<'a, 'r>, CoreError> {
        let mut read = Vec::with_capacity(hypotheses.len());
        for (term, ty) in hypotheses {
            read.push((eval_at(cx, locals.env(), *term, 0)?, *ty));
        }
        let outer = locals.depth();
        let outer_facts = read.len();
        Ok(Scope {
            names,
            levels,
            locals,
            hypotheses: read,
            outer,
            outer_facts,
            close: None,
            made: None,
            limit: None,
            failed: None,
            closing: None,
            held: Vec::new(),
        })
    }

    /// Whether the scope stands as it was made: no split has added a binder
    /// or a hypothesis of its own.
    fn as_made(&self) -> bool {
        self.locals.depth() == self.outer && self.hypotheses.len() == self.outer_facts
    }

    /// The binders in scope, as a `congruence` is closed over them. Those the
    /// scope was made with are made once; a split adds one of its own.
    fn closing(&mut self) -> Rc<crate::closed::Scope<'r>> {
        if self.locals.depth() != self.outer {
            return Rc::new(crate::closed::Scope::of_locals(self.locals, Name(0)));
        }
        let locals = &*self.locals;
        Rc::clone(
            self.closing
                .get_or_insert_with(|| Rc::new(crate::closed::Scope::of_locals(locals, Name(0)))),
        )
    }

    /// The pairs of indices whose equality was not decided, when a read
    /// under this scope stopped where its splits spent the work allowed. Each pair stands
    /// in the scope the scope was made with.
    pub fn limit(&self) -> Option<&[(Value<'r>, Value<'r>)]> {
        self.limit.as_deref()
    }

    /// The splits above the side that failed, when a read under this scope
    /// split and one side gave no constructor (`lang.md` 3.1). Each pair
    /// stands in the scope the scope was made with.
    pub fn failed_side(&self) -> Option<&[(Value<'r>, Value<'r>, bool)]> {
        self.failed.as_deref()
    }

    /// The same scope, whose decided terms the caller writes.
    pub fn closed_by(mut self, close: Close<'a, 'r>) -> Scope<'a, 'r> {
        self.close = Some(close);
        self
    }

    /// The same scope, whose conditions read the hypotheses 3.1 makes of the
    /// ones in scope as well.
    pub fn made_by(mut self, made: Made<'r>) -> Scope<'a, 'r> {
        self.made = Some(made);
        self
    }

    /// How many binders are in scope.
    pub fn depth(&self) -> Lvl {
        self.locals.depth()
    }
}

// ---- the steps -----------------------------------------------------------------

/// What justifies one step.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rule {
    /// A lemma of the prelude.
    Lemma(Lemma),
    /// An `Equal` hypothesis in scope, by its number, which gives the content a
    /// constructor at its head (`lang.md` 3.2).
    Hypothesis(u32),
    /// Computation: the term computes to a constructor, and `Reflexivity` proves it.
    Computation,
    /// `array_length` of `memory.lus`: the content of an `Array(T, n)` is `n`
    /// cells long (`lang.md` 2.10).
    ArrayLength,
}

/// A condition a step needed, decided by 3.1.
#[derive(Clone, Debug)]
pub struct Side<'r> {
    /// What was decided: `NaturalLess`, `NaturalLessOrEqual`, `Equal(Natural, ..)` or `Not(Equal(Natural, ..))`.
    pub goal: Value<'r>,
    /// The decided term, in the scope of the step.
    pub proof: TermId,
}

/// One step: a subterm rewritten by a rule.
#[derive(Clone, Debug)]
pub struct Step<'r> {
    /// What justifies it.
    pub rule: Rule,
    /// The conditions it needed, decided.
    pub sides: Vec<Side<'r>>,
    /// Where the subterm stands: the argument positions from the root of the
    /// term, every argument of a call counted.
    pub path: Vec<u32>,
    /// The subterm before.
    pub redex: Value<'r>,
    /// The subterm after.
    pub contractum: Value<'r>,
    /// The type of both.
    pub ty: Value<'r>,
    /// A term of `Equal(ty, redex, contractum)`: the lemma applied to its
    /// arguments and its decided conditions.
    pub proof: TermId,
}

/// A term brought as far as the steps take it.
#[derive(Clone, Debug)]
pub struct Normal<'r> {
    /// The term as it was given.
    pub from: Value<'r>,
    /// The term after the steps.
    pub term: Value<'r>,
    /// The steps, in the order they were taken.
    pub steps: Vec<Step<'r>>,
    /// The first read over a write whose two indices 3.1 decided neither equal
    /// nor apart: the index written and the index read.
    pub undecided: Option<(Value<'r>, Value<'r>)>,
    /// The first read that no step took and that does not compute.
    pub blocked: Option<Box<Blocked<'r>>>,
}

/// Why a read `content_at(c, j)` took no step (`lang.md` 3.1).
#[derive(Clone, Debug)]
pub enum Blocked<'r> {
    /// The step at the head of `c` asks a condition that 3.1 did not prove:
    /// the lemma and the condition.
    Condition(Lemma, Value<'r>),
    /// `c` has no head a step reads, and no hypothesis gives it one: a
    /// binder, a path, or a value stuck on one.
    List(Value<'r>),
}

/// What [`normalize`] gathers on its way.
#[derive(Default)]
struct Gathered<'r> {
    steps: Vec<Step<'r>>,
    undecided: Option<(Value<'r>, Value<'r>)>,
    blocked: Option<Box<Blocked<'r>>>,
    /// Why the read being stepped took no step, until it is known whether it
    /// computes.
    asked: Option<Blocked<'r>>,
}

/// Where a subterm stands, which says which steps may fire at its head.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// Anywhere else.
    Free,
    /// The list a `content_at` or a `length` reads. A write there is read over
    /// by the step of the reader and is not turned into a `set_nth`, and a
    /// hypothesis may give it a constructor.
    Read,
}

/// Brings every `content_at` and every `length` under `term` to a constructor
/// where the steps of `lang.md` 3.1 can, asking 3.1 for each condition.
pub fn normalize<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    term: &Value<'r>,
) -> Result<Normal<'r>, CoreError> {
    normalize_at(cx, scope, term, 0)
}

fn normalize_at<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    term: &Value<'r>,
    nesting: u32,
) -> Result<Normal<'r>, CoreError> {
    let mut gathered = Gathered::default();
    let mut path = Vec::new();
    let mut run = Run {
        cx,
        scope,
        gathered: &mut gathered,
        nesting,
    };
    let normal = run.walk(term, &mut path, Place::Free, 0)?;
    Ok(Normal {
        from: *term,
        term: normal,
        steps: gathered.steps,
        undecided: gathered.undecided,
        blocked: gathered.blocked,
    })
}

/// The head of a call or of a constructor, with the levels of the instance
/// it stands at.
#[derive(Clone, Copy, Debug)]
enum Callee<'r> {
    Global(GlobalId, Levels<'r>),
    Ctor(CtorId, Levels<'r>),
}

impl<'r> Callee<'r> {
    /// The head as a term, at the instance it stood at (`lang.md` 1.4).
    fn term(self, cx: &mut Cx<'r>) -> Term {
        match self {
            Callee::Global(id, levels) => Term::Global(id, lus_core::make::instance_at(cx, levels)),
            Callee::Ctor(id, levels) => Term::Ctor(id, lus_core::make::instance_at(cx, levels)),
        }
    }
}

/// A value split into its head and its arguments, when it is a call of a
/// global with one list of arguments or a constructor.
fn parts<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    rec: u32,
) -> Result<Option<(Callee<'r>, Vec<Value<'r>>)>, CoreError> {
    let forced = force_at_with(cx, *value, rec, Unfolding::No)?;
    if let (Some((id, args)), Some(levels)) = (forced.call(), forced.global_levels()) {
        return Ok(Some((Callee::Global(id, levels), args.to_vec())));
    }
    Ok(match &forced {
        Value::Ctor(id, args, levels) => Some((Callee::Ctor(*id, *levels), args.to_vec())),
        _ => None,
    })
}

/// The call of a global with these arguments, or `None`.
fn call_of<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    id: GlobalId,
) -> Result<Option<Vec<Value<'r>>>, CoreError> {
    Ok(match parts(cx, value, 0)? {
        Some((Callee::Global(found, _), args)) if found == id => Some(args),
        _ => None,
    })
}

/// The walk over one term, with what it gathers.
struct Run<'q, 's, 'r> {
    cx: &'q mut Cx<'r>,
    scope: &'q mut Scope<'s, 'r>,
    gathered: &'q mut Gathered<'r>,
    nesting: u32,
}

impl<'r> Run<'_, '_, 'r> {
    /// The positions a head's arguments are walked at. Nothing depends on any
    /// of them, so `congruence` rewrites there (`lang.md` 3.2); the type argument
    /// of each function is left alone.
    ///
    /// A list inside a list that is read is read too: a write under a
    /// reader is read over, whatever stands between them.
    fn positions(&self, head: Callee<'r>, place: Place) -> Vec<(usize, Place)> {
        let n = self.scope.names;
        let builtins = *self.cx.signature().builtins();
        match head {
            Callee::Global(id, _) if id == n.content_at => vec![(1, Place::Read), (2, Place::Free)],
            Callee::Global(id, _) if id == n.length => vec![(1, Place::Read)],
            Callee::Global(id, _) if id == n.update => {
                vec![(1, place), (2, Place::Free), (3, Place::Free)]
            }
            Callee::Global(id, _) if id == n.set_nth => {
                vec![(1, Place::Free), (2, Place::Free), (3, Place::Free)]
            }
            Callee::Global(id, _) if id == n.append => vec![(1, place), (2, place)],
            Callee::Global(id, _) if id == n.take || id == n.drop => {
                vec![(1, Place::Free), (2, place)]
            }
            Callee::Global(id, _) if id == n.replicate => vec![(1, Place::Free), (2, Place::Free)],
            Callee::Global(id, _) if id == n.contents => vec![(1, Place::Free)],
            Callee::Global(id, _)
                if Some(id) == builtins.global(Known::PreludeNaturalSum)
                    || Some(id) == builtins.global(Known::PreludeTruncatedDifference) =>
            {
                vec![(0, Place::Free), (1, Place::Free)]
            }
            Callee::Ctor(id, _) if id == n.init => vec![(1, Place::Free)],
            Callee::Ctor(id, _) if id == n.cons => vec![(1, Place::Free), (2, Place::Free)],
            Callee::Ctor(id, _) if Some(id) == builtins.ctor(Known::PreludeNaturalSuccessor) => {
                vec![(0, Place::Free)]
            }
            _ => Vec::new(),
        }
    }

    /// True when a list has a head the steps read: a function of the prelude
    /// over lists or a constructor of `List`.
    fn known_list(&self, value: &Value<'r>) -> Result<bool, CoreError> {
        let n = self.scope.names;
        Ok(match parts(self.cx, value, 0)? {
            Some((Callee::Global(id, _), _)) => [
                n.update,
                n.append,
                n.replicate,
                n.contents,
                n.take,
                n.drop,
                n.set_nth,
            ]
            .contains(&id),
            Some((Callee::Ctor(id, _), _)) => id == n.nil || id == n.cons,
            None => false,
        })
    }

    /// One term: its arguments first, then the step at its head, then the
    /// result again.
    fn walk(
        &mut self,
        value: &Value<'r>,
        path: &mut Vec<u32>,
        place: Place,
        rec: u32,
    ) -> Result<Value<'r>, CoreError> {
        if rec >= MAX_WALK {
            return Ok(*value);
        }
        let next = rec.saturating_add(1);
        if place == Place::Read
            && !self.known_list(value)?
            && let Some(rewritten) = self.by_hypothesis(value, path)?
        {
            return self.walk(&rewritten, path, place, next);
        }
        let Some((head, mut args)) = parts(self.cx, value, rec)? else {
            return Ok(*value);
        };
        let positions = self.positions(head, place);
        if positions.is_empty() {
            return Ok(*value);
        }
        let mut changed = false;
        for (at, inner) in positions {
            let Some(arg) = args.get(at).cloned() else {
                continue;
            };
            let before = self.gathered.steps.len();
            path.push(u32::try_from(at).unwrap_or(u32::MAX));
            let walked = self.walk(&arg, path, inner, next);
            path.pop();
            let walked = walked?;
            if self.gathered.steps.len() != before
                && let Some(slot) = args.get_mut(at)
            {
                *slot = walked;
                changed = true;
            }
        }
        let current = if changed {
            let head = head.term(self.cx);
            self.value(head, &args)?
        } else {
            *value
        };
        match self.step(&current, head, &args, path, place)? {
            Some(contractum) => self.walk(&contractum, path, place, next),
            None => Ok(current),
        }
    }

    /// The step at the head of a term whose arguments are walked, which
    /// records itself and gives the contractum, or `None`.
    fn step(
        &mut self,
        current: &Value<'r>,
        head: Callee<'r>,
        args: &[Value<'r>],
        path: &[u32],
        place: Place,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let n = *self.scope.names;
        match head {
            Callee::Global(id, _) if id == n.content_at => {
                let [t, content, index] = args else {
                    return Ok(None);
                };
                self.gathered.asked = None;
                if let Some(found) = self.read_step(current, t, content, index, path)? {
                    return Ok(Some(found));
                }
                let asked = self.gathered.asked.take();
                let ty = self.content_ty(t)?;
                let computed = self.computation(current, path, ty)?;
                if computed.is_none() && self.gathered.blocked.is_none() {
                    self.gathered.blocked = asked.map(Box::new);
                }
                Ok(computed)
            }
            Callee::Global(id, _) if id == n.length => {
                let [_, list] = args else {
                    return Ok(None);
                };
                if let Some(found) = self.length_step(current, list, path)? {
                    return Ok(Some(found));
                }
                if let Some(found) = self.array_length_step(current, list, path)? {
                    return Ok(Some(found));
                }
                let nat = self.nat_ty()?;
                self.computation(current, path, nat)
            }
            Callee::Global(id, _) if id == n.update && place == Place::Free => {
                self.set_nth_step(current, args, path)
            }
            _ => Ok(None),
        }
    }

    /// A step whose condition 3.1 did not prove takes no step, and the read
    /// says why.
    fn unproved(&mut self, lemma: Lemma, condition: Value<'r>) -> Option<Value<'r>> {
        self.gathered.asked = Some(Blocked::Condition(lemma, condition));
        None
    }

    /// `content_at(content, j)` by the head of `content`.
    fn read_step(
        &mut self,
        current: &Value<'r>,
        t: &Value<'r>,
        content: &Value<'r>,
        index: &Value<'r>,
        path: &[u32],
    ) -> Result<Option<Value<'r>>, CoreError> {
        let n = *self.scope.names;
        let content_ty = self.content_ty(t)?;
        let Some((head, inner)) = parts(self.cx, content, 0)? else {
            self.gathered.asked = Some(Blocked::List(*content));
            return Ok(None);
        };
        let Callee::Global(id, _) = head else {
            return Ok(None);
        };
        if id == n.update {
            let [_, c, k, w] = inner.as_slice() else {
                return Ok(None);
            };
            let apart = self.not_equal(k, index)?;
            if let Some(proof) = self.decide(&apart)? {
                let sides = vec![Side { goal: apart, proof }];
                let instance =
                    self.lemma(Lemma::ContentAtUpdateOther, &[t, c, k, index, w], &[proof])?;
                return self.record(
                    Rule::Lemma(Lemma::ContentAtUpdateOther),
                    sides,
                    path,
                    current,
                    content_ty,
                    instance,
                );
            }
            let equal = self.equal(index, k)?;
            let Some(same_proof) = self.decide(&equal)? else {
                if self.gathered.undecided.is_none() {
                    self.gathered.undecided = Some((*k, *index));
                }
                return Ok(None);
            };
            let length = self.length_of(c, t)?;
            let in_range = self.lt(k, &length)?;
            let Some(range_proof) = self.decide(&in_range)? else {
                return Ok(self.unproved(Lemma::ContentAtUpdateSame, in_range));
            };
            let at_k = self.lemma(Lemma::ContentAtUpdateSame, &[t, c, k, w], &[range_proof])?;
            let mut sides = vec![Side {
                goal: in_range,
                proof: range_proof,
            }];
            let instance = if self.convertible(index, k)? {
                at_k
            } else {
                // `content_at(upd, j)` is `content_at(upd, k)` by `congruence` over the
                // decided `Equal(j, k)`, and that is `w` by the lemma at `k`.
                sides.push(Side {
                    goal: equal,
                    proof: same_proof,
                });
                let nat = self.nat_ty()?;
                let moved = {
                    let made = lus_core::make::global(self.cx, n.content_at);
                    self.value(made, &[*t, *content, *k])
                }?;
                let family = self.family(current, &[2], &nat)?;
                let lifted = self.cong((&nat, &content_ty), family, (index, k), same_proof)?;
                self.trans(&content_ty, (current, &moved, w), lifted, at_k)?
            };
            return self.record(
                Rule::Lemma(Lemma::ContentAtUpdateSame),
                sides,
                path,
                current,
                content_ty,
                instance,
            );
        }
        if id == n.append {
            let [_, l, r] = inner.as_slice() else {
                return Ok(None);
            };
            let length = self.length_of(l, t)?;
            let left = self.lt(index, &length)?;
            if let Some(proof) = self.decide(&left)? {
                let instance =
                    self.lemma(Lemma::ContentAtAppendLeft, &[t, l, r, index], &[proof])?;
                let sides = vec![Side { goal: left, proof }];
                return self.record(
                    Rule::Lemma(Lemma::ContentAtAppendLeft),
                    sides,
                    path,
                    current,
                    content_ty,
                    instance,
                );
            }
            let right = self.le(&length, index)?;
            if let Some(proof) = self.decide(&right)? {
                let instance =
                    self.lemma(Lemma::ContentAtAppendRight, &[t, l, r, index], &[proof])?;
                let sides = vec![Side { goal: right, proof }];
                return self.record(
                    Rule::Lemma(Lemma::ContentAtAppendRight),
                    sides,
                    path,
                    current,
                    content_ty,
                    instance,
                );
            }
            return Ok(self.unproved(Lemma::ContentAtAppendLeft, left));
        }
        if id == n.replicate {
            let [_, count, item] = inner.as_slice() else {
                return Ok(None);
            };
            let in_range = self.lt(index, count)?;
            let Some(proof) = self.decide(&in_range)? else {
                return Ok(self.unproved(Lemma::ContentAtReplicate, in_range));
            };
            let instance = self.lemma(
                Lemma::ContentAtReplicate,
                &[t, count, item, index],
                &[proof],
            )?;
            let sides = vec![Side {
                goal: in_range,
                proof,
            }];
            return self.record(
                Rule::Lemma(Lemma::ContentAtReplicate),
                sides,
                path,
                current,
                content_ty,
                instance,
            );
        }
        if id == n.contents {
            let [_, items] = inner.as_slice() else {
                return Ok(None);
            };
            let length = {
                let made = lus_core::make::global(self.cx, n.length);
                self.value(made, &[*t, *items])
            }?;
            let in_bounds = self.lt(index, &length)?;
            let Some(proof) = self.decide(&in_bounds)? else {
                return Ok(self.unproved(Lemma::ContentAtContents, in_bounds));
            };
            let instance = self.lemma(Lemma::ContentAtContents, &[t, items, index], &[proof])?;
            let sides = vec![Side {
                goal: in_bounds,
                proof,
            }];
            return self.record(
                Rule::Lemma(Lemma::ContentAtContents),
                sides,
                path,
                current,
                content_ty,
                instance,
            );
        }
        if id == n.take {
            let [_, count, c] = inner.as_slice() else {
                return Ok(None);
            };
            let in_range = self.lt(index, count)?;
            let Some(proof) = self.decide(&in_range)? else {
                return Ok(self.unproved(Lemma::ContentAtTake, in_range));
            };
            let instance = self.lemma(Lemma::ContentAtTake, &[t, c, count, index], &[proof])?;
            let sides = vec![Side {
                goal: in_range,
                proof,
            }];
            return self.record(
                Rule::Lemma(Lemma::ContentAtTake),
                sides,
                path,
                current,
                content_ty,
                instance,
            );
        }
        if id == n.drop {
            let [_, count, c] = inner.as_slice() else {
                return Ok(None);
            };
            let instance = self.lemma(Lemma::ContentAtDrop, &[t, c, count, index], &[])?;
            return self.record(
                Rule::Lemma(Lemma::ContentAtDrop),
                Vec::new(),
                path,
                current,
                content_ty,
                instance,
            );
        }
        Ok(None)
    }

    /// `length(list)` by the head of `list`.
    fn length_step(
        &mut self,
        current: &Value<'r>,
        list: &Value<'r>,
        path: &[u32],
    ) -> Result<Option<Value<'r>>, CoreError> {
        let n = *self.scope.names;
        let nat = self.nat_ty()?;
        let Some((Callee::Global(id, _), inner)) = parts(self.cx, list, 0)? else {
            return Ok(None);
        };
        let (lemma, args, sides): (Lemma, Vec<Value>, Vec<Side>) = if id == n.update {
            let [t, c, i, v] = inner.as_slice() else {
                return Ok(None);
            };
            (Lemma::LengthUpdate, vec![*t, *c, *i, *v], Vec::new())
        } else if id == n.append {
            let [t, l, r] = inner.as_slice() else {
                return Ok(None);
            };
            (Lemma::LengthAppend, vec![*t, *l, *r], Vec::new())
        } else if id == n.replicate {
            let [t, count, item] = inner.as_slice() else {
                return Ok(None);
            };
            (Lemma::LengthReplicate, vec![*t, *count, *item], Vec::new())
        } else if id == n.contents {
            let [t, items] = inner.as_slice() else {
                return Ok(None);
            };
            (Lemma::LengthContents, vec![*t, *items], Vec::new())
        } else if id == n.take {
            let [t, count, items] = inner.as_slice() else {
                return Ok(None);
            };
            let length = {
                let made = lus_core::make::global(self.cx, n.length);
                self.value(made, &[*t, *items])
            }?;
            let fits = self.le(count, &length)?;
            match self.decide(&fits)? {
                Some(proof) => {
                    let fits_value = self.eval(proof)?;
                    let sides = vec![Side { goal: fits, proof }];
                    (
                        Lemma::LengthTake,
                        vec![*t, *items, *count, fits_value],
                        sides,
                    )
                }
                // A `take` that is not known to fit is as long as the
                // smaller of its count and its list, where the library
                // states it.
                None if n.length_take_any.is_some() => {
                    (Lemma::LengthTakeAny, vec![*t, *items, *count], Vec::new())
                }
                None => return Ok(None),
            }
        } else if id == n.drop {
            let [t, count, items] = inner.as_slice() else {
                return Ok(None);
            };
            (Lemma::LengthDrop, vec![*t, *items, *count], Vec::new())
        } else if id == n.set_nth {
            let [t, items, i, v] = inner.as_slice() else {
                return Ok(None);
            };
            (Lemma::LengthSetNth, vec![*t, *items, *i, *v], Vec::new())
        } else {
            return Ok(None);
        };
        let refs: Vec<&Value> = args.iter().collect();
        let instance = self.lemma(lemma, &refs, &[])?;
        self.record(Rule::Lemma(lemma), sides, path, current, nat, instance)
    }

    /// `length(cells)` where `cells` is a term of type `Array(T, m)`: it is
    /// `m`, by `array_length` (`lang.md` 2.10).
    fn array_length_step(
        &mut self,
        current: &Value<'r>,
        list: &Value<'r>,
        path: &[u32],
    ) -> Result<Option<Value<'r>>, CoreError> {
        let Some(array_len) = self.scope.names.array_len else {
            return Ok(None);
        };
        // A list that carries the proof of its length is the list.
        let list = force_at_with(self.cx, *list, 0, Unfolding::No)?;
        let term = self.quote(&list)?;
        let Ok(ty) = type_of_at(self.cx, self.scope.levels, self.scope.locals, term, 0) else {
            return Ok(None);
        };
        let Value::Array(parts) = force_at(self.cx, ty, 0)? else {
            return Ok(None);
        };
        let (elem, count) = (self.quote(&parts.0)?, self.quote(&parts.1)?);
        let instance = {
            let made = lus_core::make::global(self.cx, array_len);
            self.app(made, &[elem, count, term])
        };
        let nat = self.nat_ty()?;
        self.record(Rule::ArrayLength, Vec::new(), path, current, nat, instance)
    }

    /// `update(append(contents(items), spare), i, .Initialized(v))` is
    /// `append(contents(set_nth(items, i, v)), spare)` when `i` is below the
    /// length of `items`: the content of a `ArrayList` after a store.
    fn set_nth_step(
        &mut self,
        current: &Value<'r>,
        args: &[Value<'r>],
        path: &[u32],
    ) -> Result<Option<Value<'r>>, CoreError> {
        let n = *self.scope.names;
        let [t, c, i, written] = args else {
            return Ok(None);
        };
        let Some(inner) = call_of(self.cx, c, n.append)? else {
            return Ok(None);
        };
        let [_, full, spare] = inner.as_slice() else {
            return Ok(None);
        };
        let Some(cells_args) = call_of(self.cx, full, n.contents)? else {
            return Ok(None);
        };
        let [_, items] = cells_args.as_slice() else {
            return Ok(None);
        };
        let v = match parts(self.cx, written, 0)? {
            Some((Callee::Ctor(id, _), fields)) if id == n.init => match fields.as_slice() {
                [_, v] => *v,
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let length = {
            let made = lus_core::make::global(self.cx, n.length);
            self.value(made, &[*t, *items])
        }?;
        let in_range = self.lt(i, &length)?;
        let Some(proof) = self.decide(&in_range)? else {
            return Ok(None);
        };
        let instance = self.lemma(Lemma::SetNthAppend, &[t, items, spare, i, &v], &[proof])?;
        let content_ty = self.content_ty(t)?;
        let ty = self.list_ty(&content_ty)?;
        let sides = vec![Side {
            goal: in_range,
            proof,
        }];
        self.record(
            Rule::Lemma(Lemma::SetNthAppend),
            sides,
            path,
            current,
            ty,
            instance,
        )
    }

    /// A call that computes to a constructor, read as that constructor.
    fn computation(
        &mut self,
        current: &Value<'r>,
        path: &[u32],
        ty: Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let read = computed(self.cx, *current, 0)?;
        if !matches!(read, Value::Ctor(..) | Value::Nat(_)) {
            return Ok(None);
        }
        let Some(proof) = self.refl(&ty, &read)? else {
            return Ok(None);
        };
        self.gathered.steps.push(Step {
            rule: Rule::Computation,
            sides: Vec::new(),
            path: path.to_vec(),
            redex: *current,
            contractum: read,
            ty,
            proof,
        });
        Ok(Some(read))
    }

    /// A list with no constructor at its head, rewritten by an `Equal`
    /// hypothesis in scope whose other side has one (`lang.md` 3.2).
    fn by_hypothesis(
        &mut self,
        value: &Value<'r>,
        path: &[u32],
    ) -> Result<Option<Value<'r>>, CoreError> {
        let hypotheses = self.scope.hypotheses.clone();
        for (at, (proof, ty)) in hypotheses.iter().enumerate() {
            let Some((a_ty, left, right)) = self.sides_of_eq(ty)? else {
                continue;
            };
            let number = u32::try_from(at).unwrap_or(u32::MAX);
            let proof = self.quote(proof)?;
            if self.convertible(value, &left)? && self.known_list(&right)? {
                self.push_step(Rule::Hypothesis(number), path, value, &right, a_ty, proof);
                return Ok(Some(right));
            }
            if self.convertible(value, &right)? && self.known_list(&left)? {
                let Some(sym) = self
                    .cx
                    .signature()
                    .builtins()
                    .global(Known::PreludeSymmetry)
                else {
                    continue;
                };
                let ty = self.quote(&a_ty)?;
                let (one, two) = (self.quote(&left)?, self.quote(&right)?);
                let turned = {
                    let made = lus_core::make::global(self.cx, sym);
                    self.app(made, &[ty, one, two, proof])
                };
                self.push_step(Rule::Hypothesis(number), path, value, &left, a_ty, turned);
                return Ok(Some(left));
            }
        }
        Ok(None)
    }

    fn push_step(
        &mut self,
        rule: Rule,
        path: &[u32],
        redex: &Value<'r>,
        contractum: &Value<'r>,
        ty: Value<'r>,
        proof: TermId,
    ) {
        self.gathered.steps.push(Step {
            rule,
            sides: Vec::new(),
            path: path.to_vec(),
            redex: *redex,
            contractum: *contractum,
            ty,
            proof,
        });
    }

    /// Records a step whose contractum is the right side of the type of its
    /// proof, and gives that contractum.
    fn record(
        &mut self,
        rule: Rule,
        sides: Vec<Side<'r>>,
        path: &[u32],
        current: &Value<'r>,
        ty: Value<'r>,
        proof: TermId,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let proved = type_of_at(self.cx, self.scope.levels, self.scope.locals, proof, 0)?;
        let Some((_, _, contractum)) = self.sides_of_eq(&proved)? else {
            return Ok(None);
        };
        self.gathered.steps.push(Step {
            rule,
            sides,
            path: path.to_vec(),
            redex: *current,
            contractum,
            ty,
            proof,
        });
        Ok(Some(contractum))
    }

    // ---- asking 3.1 --------------------------------------------------------------

    /// A decided term of `goal` in scope, or `None` when 3.1 does not decide
    /// it. The `length` of a content in the goal and in the hypotheses is
    /// normalized first, and the equation each normalization proves is one
    /// more hypothesis, since 3.1 reads `length(contents(items))` and
    /// `length(items)` as two atoms.
    ///
    /// Under a split, a goal that holds without the hypotheses of the splits
    /// is decided without them: its term is then the same on every side, so
    /// a value it stands in is one value on every side (`lang.md` 3.1).
    fn decide(&mut self, goal: &Value<'r>) -> Result<Option<TermId>, CoreError> {
        if self.nesting >= MAX_NESTING {
            return Ok(None);
        }
        // A goal that names no binder is decided from its own terms first.
        // Reading the hypotheses normalizes the lengths in each of them, by
        // steps whose conditions are decided the same way, so over many
        // hypotheses a condition of numbers and lists written out costs
        // more than the rest of the definition. A proof that reads no
        // hypothesis is one (`lang.md` 3.1), and where none is found the
        // hypotheses are read as for any goal.
        if within(self.cx, Lvl(0), goal)?.is_some()
            && let Some(found) = self.decide_at(goal, self.scope.depth(), 0)?
        {
            return Ok(Some(found));
        }
        let (outer, outer_facts) = (self.scope.outer, self.scope.outer_facts);
        if self.scope.depth() > outer
            && let Some(found) = self.decide_at(goal, outer, outer_facts)?
        {
            return Ok(Some(found));
        }
        let (depth, facts) = (self.scope.depth(), self.scope.hypotheses.len());
        self.decide_at(goal, depth, facts)
    }

    /// The same over the first `depth` binders of the scope and its first
    /// `facts` hypotheses. `None` when the goal stands under a later binder.
    fn decide_at(
        &mut self,
        goal: &Value<'r>,
        depth: Lvl,
        facts: usize,
    ) -> Result<Option<TermId>, CoreError> {
        if within(self.cx, depth, goal)?.is_none() {
            return Ok(None);
        }
        let mut lengths = Vec::new();
        self.lengths_in(goal, &mut lengths, 0)?;
        let mut of_goal = Vec::new();
        for length in lengths {
            if let Some(equation) = self.length_equation(&length, depth)? {
                of_goal.push(equation);
            }
        }
        // The hypotheses come first, then the equations of the lengths of
        // the goal, then those of the lengths of the hypotheses.
        let as_made = self.scope.as_made();
        let mut held = self.held(depth, facts, as_made)?;
        let mut hypotheses = held.stated.clone();
        let read = hypotheses.len();
        hypotheses.extend(of_goal);
        let first = self.first_decision(goal, depth, &mut held, &mut hypotheses, read);
        if as_made {
            self.scope.held.push(held);
        }
        let Some((mut translated, mut decision)) = first? else {
            return Ok(None);
        };
        // The hypotheses 3.1 makes of the others are read after them
        // (`lang.md` 3.1): `Equal(natural(k), natural(j))` of an `Equal(k, j)` at `u64` is
        // what a write at `j` and a read at `k` are decided the same cell by.
        // They are made only for a condition that does not hold without
        // them, so a decided term holds them only where it needs them.
        if !matches!(decision, Decision::Proved(_))
            && let Some(made) = self.scope.made
        {
            let more = made(
                self.cx,
                self.scope.levels,
                self.scope.locals,
                depth,
                goal,
                &hypotheses,
            )?;
            if !more.is_empty() {
                let read = hypotheses.len();
                hypotheses.extend(more);
                match translate(self.cx, self.scope.levels, depth, goal, &hypotheses)? {
                    Ok(again) => {
                        decision = decide(&again.problem, &again.goal);
                        translated = again;
                    }
                    Err(_) => hypotheses.truncate(read),
                }
            }
        }
        let Decision::Proved(certificate) = decision else {
            return Ok(None);
        };
        // The decided term holds the hypotheses its certificate names and no
        // other (`lang.md` section 3), and the certificate is cut to them.
        let held = u32::try_from(hypotheses.len()).unwrap_or(u32::MAX);
        let (refutation, kept) = translated.refutation(self.cx, &certificate, (held, false))?;
        let terms: Vec<TermId> = kept
            .iter()
            .filter_map(|at| {
                let at = *at as usize;
                match hypotheses.get(at) {
                    Some((term, _)) => Some(*term),
                    None => translated
                        .made
                        .get(at - hypotheses.len())
                        .map(|(term, _)| *term),
                }
            })
            .collect();
        // The caller writes its term in the scope it made, so not under the
        // binders of a split.
        if depth == self.scope.outer
            && self.scope.depth() == self.scope.outer
            && let Some(close) = self.scope.close.as_mut()
        {
            let evidence = Evidence::Refuted(Box::new(refutation));
            return Ok(Some(close(
                self.cx,
                self.scope.levels,
                goal,
                &terms,
                evidence,
            )?));
        }
        Ok(Some(decided(
            self.cx,
            self.scope.locals,
            depth,
            goal,
            &terms,
            Evidence::Refuted(Box::new(refutation)),
        )?))
    }

    /// The problem of a condition under `hypotheses` and its decision, or
    /// `None` when the condition is not read as 3.1. The equations of the
    /// lengths the hypotheses of `held` read are added to `hypotheses` only
    /// where the condition does not hold without them: a proof from fewer
    /// facts is a proof (`lang.md` 3.1), and each of those equations is a
    /// walk of the steps, with conditions of its own. A condition that does
    /// not hold is read with all of them, as before.
    fn first_decision(
        &mut self,
        goal: &Value<'r>,
        depth: Lvl,
        held: &mut Held<'r>,
        hypotheses: &mut Vec<(TermId, Value<'r>)>,
        read: usize,
    ) -> Result<Option<(Translated<'r>, Decision)>, CoreError> {
        let Ok(translated) = translate_kept(
            self.cx,
            self.scope.levels,
            depth,
            goal,
            hypotheses,
            (&mut held.kept, read),
        )?
        else {
            return Ok(None);
        };
        let decision = decide(&translated.problem, &translated.goal);
        if held.reads.is_empty() || matches!(decision, Decision::Proved(_)) {
            return Ok(Some((translated, decision)));
        }
        hypotheses.extend(self.held_lengths(held)?);
        let Ok(translated) = translate_kept(
            self.cx,
            self.scope.levels,
            depth,
            goal,
            hypotheses,
            (&mut held.kept, read),
        )?
        else {
            return Ok(None);
        };
        let decision = decide(&translated.problem, &translated.goal);
        Ok(Some((translated, decision)))
    }

    /// What a condition reads of the hypotheses under `depth` binders and
    /// the first `facts` of them: what was kept of them, where the scope
    /// stands as it was made, or a new reading.
    fn held(&mut self, depth: Lvl, facts: usize, as_made: bool) -> Result<Held<'r>, CoreError> {
        let nesting = self.nesting;
        let kept =
            self.scope.held.iter().position(|held| {
                held.depth == depth && held.facts == facts && held.nesting == nesting
            });
        if as_made && let Some(at) = kept {
            return Ok(self.scope.held.swap_remove(at));
        }
        let mut stated: Vec<(TermId, Value)> = Vec::new();
        let known: Vec<(Value, Value)> =
            self.scope.hypotheses.iter().take(facts).cloned().collect();
        for (proof, ty) in known {
            if let Some(term) = within(self.cx, depth, &proof)? {
                stated.push((term, ty));
            }
        }
        // A hypothesis reads a length too: `length(contents(items))` in a
        // fact is `length(items)` in the goal only once both are normalized.
        let mut reads = Vec::new();
        for (_, ty) in &stated {
            self.lengths_in(ty, &mut reads, 0)?;
        }
        Ok(Held {
            depth,
            facts,
            nesting,
            stated,
            reads,
            lengths: None,
            kept: Kept::default(),
        })
    }

    /// The equations the steps prove of the lengths the hypotheses of
    /// `held` read, made the first time they are asked for.
    fn held_lengths(&mut self, held: &mut Held<'r>) -> Result<Vec<(TermId, Value<'r>)>, CoreError> {
        if let Some(lengths) = &held.lengths {
            return Ok(lengths.clone());
        }
        let mut lengths = Vec::new();
        for length in &held.reads {
            if let Some(equation) = self.length_equation(length, held.depth)? {
                lengths.push(equation);
            }
        }
        held.lengths = Some(lengths.clone());
        Ok(lengths)
    }

    /// The equation the steps prove of a `length`, as a hypothesis under
    /// `depth` binders: `None` where they take no step, or where it stands
    /// under a later binder.
    fn length_equation(
        &mut self,
        length: &Value<'r>,
        depth: Lvl,
    ) -> Result<Option<(TermId, Value<'r>)>, CoreError> {
        let normal = normalize_at(self.cx, self.scope, length, self.nesting.saturating_add(1))?;
        if normal.steps.is_empty() {
            return Ok(None);
        }
        let Some(proof) = chain(self.cx, self.scope, &normal.from, &normal.steps)? else {
            return Ok(None);
        };
        let nat = self.nat_ty()?;
        let ty = self.equation(&nat, &normal.from, &normal.term)?;
        let proof = self.eval(proof)?;
        if within(self.cx, depth, &ty)?.is_none() {
            return Ok(None);
        }
        Ok(within(self.cx, depth, &proof)?.map(|term| (term, ty)))
    }

    /// Every call of `length` in a proposition or a number, outermost first.
    fn lengths_in(
        &mut self,
        value: &Value<'r>,
        into: &mut Vec<Value<'r>>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if rec >= MAX_WALK {
            return Ok(());
        }
        let next = rec.saturating_add(1);
        let forced = force_at_with(self.cx, *value, rec, Unfolding::No)?;
        let args: Vec<Value> = match &forced {
            Value::Rigid(Head::Global(id, ..), spine)
            | Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => {
                if *id == self.scope.names.length {
                    into.push(forced);
                    return Ok(());
                }
                match spine.as_slice() {
                    [Elim::App(args)] => args.to_vec(),
                    _ => Vec::new(),
                }
            }
            Value::Ctor(_, args, ..) | Value::TypeCon(_, args, ..) => args.to_vec(),
            _ => Vec::new(),
        };
        for arg in args {
            self.lengths_in(&arg, into, next)?;
        }
        Ok(())
    }

    // ---- building values and terms -----------------------------------------------

    fn quote(&mut self, value: &Value<'r>) -> Result<TermId, CoreError> {
        quote_at(self.cx, self.scope.depth(), value, QuoteMode::Folded, 0)
    }

    fn eval(&mut self, term: TermId) -> Result<Value<'r>, CoreError> {
        eval_at(self.cx, self.scope.locals.env(), term, 0)
    }

    fn app(&mut self, head: Term, args: &[TermId]) -> TermId {
        app(self.cx, head, args)
    }

    /// `head(arguments)` as a value of the scope.
    fn value(&mut self, head: Term, args: &[Value<'r>]) -> Result<Value<'r>, CoreError> {
        let mut terms = Vec::with_capacity(args.len());
        for arg in args {
            terms.push(self.quote(arg)?);
        }
        let term = if terms.is_empty() {
            self.cx.store_mut().add(head, Origin::CHECKER)
        } else {
            self.app(head, &terms)
        };
        self.eval(term)
    }

    /// A lemma applied to values and then to decided terms.
    fn lemma(
        &mut self,
        lemma: Lemma,
        args: &[&Value<'r>],
        proofs: &[TermId],
    ) -> Result<TermId, CoreError> {
        let mut terms = Vec::with_capacity(args.len() + proofs.len());
        for arg in args {
            terms.push(self.quote(arg)?);
        }
        terms.extend_from_slice(proofs);
        let id = self.scope.names.lemma(lemma).ok_or(CoreError::Malformed)?;
        Ok({
            let made = lus_core::make::global(self.cx, id);
            self.app(made, &terms)
        })
    }

    fn builtin<T>(&self, pick: impl Fn(&Builtins) -> Option<T>) -> Result<T, CoreError> {
        pick(self.cx.signature().builtins()).ok_or(CoreError::BadId)
    }

    fn nat_ty(&mut self) -> Result<Value<'r>, CoreError> {
        let nat = self.builtin(|b| b.type_con(Known::PreludeNatural))?;
        {
            let made = lus_core::make::type_con(self.cx, nat);
            self.value(made, &[])
        }
    }

    fn content_ty(&mut self, t: &Value<'r>) -> Result<Value<'r>, CoreError> {
        let cell = self.scope.names.content;
        {
            let made = lus_core::make::type_con(self.cx, cell);
            self.value(made, std::slice::from_ref(t))
        }
    }

    fn list_ty(&mut self, element: &Value<'r>) -> Result<Value<'r>, CoreError> {
        let list = self.scope.names.list;
        {
            let made = lus_core::make::type_con(self.cx, list);
            self.value(made, std::slice::from_ref(element))
        }
    }

    /// `length(cells)` of a content whose element type is `T`.
    fn length_of(&mut self, cells: &Value<'r>, t: &Value<'r>) -> Result<Value<'r>, CoreError> {
        let content_ty = self.content_ty(t)?;
        let length = self.scope.names.length;
        {
            let made = lus_core::make::global(self.cx, length);
            self.value(made, &[content_ty, *cells])
        }
    }

    fn lt(&mut self, a: &Value<'r>, b: &Value<'r>) -> Result<Value<'r>, CoreError> {
        let lt = self.builtin(|b| b.global(Known::PreludeNaturalLess))?;
        {
            let made = lus_core::make::global(self.cx, lt);
            self.value(made, &[*a, *b])
        }
    }

    fn le(&mut self, a: &Value<'r>, b: &Value<'r>) -> Result<Value<'r>, CoreError> {
        let le = self.builtin(|b| b.global(Known::PreludeNaturalLessOrEqual))?;
        {
            let made = lus_core::make::global(self.cx, le);
            self.value(made, &[*a, *b])
        }
    }

    fn equal(&mut self, a: &Value<'r>, b: &Value<'r>) -> Result<Value<'r>, CoreError> {
        let nat = self.nat_ty()?;
        self.equation(&nat, a, b)
    }

    fn not_equal(&mut self, a: &Value<'r>, b: &Value<'r>) -> Result<Value<'r>, CoreError> {
        let not = self.builtin(|b| b.global(Known::PreludeNot))?;
        let equal = self.equal(a, b)?;
        {
            let made = lus_core::make::global(self.cx, not);
            self.value(made, &[equal])
        }
    }

    fn equation(
        &mut self,
        ty: &Value<'r>,
        a: &Value<'r>,
        b: &Value<'r>,
    ) -> Result<Value<'r>, CoreError> {
        let eq = self.builtin(|b| b.type_con(Known::PreludeEqual))?;
        {
            let made = lus_core::make::type_con(self.cx, eq);
            self.value(made, &[*ty, *a, *b])
        }
    }

    fn sides_of_eq(
        &mut self,
        ty: &Value<'r>,
    ) -> Result<Option<(Value<'r>, Value<'r>, Value<'r>)>, CoreError> {
        sides_of_eq(self.cx, ty)
    }

    fn convertible(&mut self, a: &Value<'r>, b: &Value<'r>) -> Result<bool, CoreError> {
        convertible(self.cx, self.scope, a, b)
    }

    fn refl(&mut self, ty: &Value<'r>, value: &Value<'r>) -> Result<Option<TermId>, CoreError> {
        refl(self.cx, self.scope, ty, value)
    }

    /// `function (x: A) { term with x at path }`.
    fn family(
        &mut self,
        term: &Value<'r>,
        path: &[u32],
        a: &Value<'r>,
    ) -> Result<TermId, CoreError> {
        family(self.cx, self.scope, term, path, a)
    }

    fn cong(
        &mut self,
        types: (&Value<'r>, &Value<'r>),
        family: TermId,
        sides: (&Value<'r>, &Value<'r>),
        eq: TermId,
    ) -> Result<TermId, CoreError> {
        cong(self.cx, self.scope, types, family, sides, eq)
    }

    fn trans(
        &mut self,
        ty: &Value<'r>,
        ends: (&Value<'r>, &Value<'r>, &Value<'r>),
        ab: TermId,
        bc: TermId,
    ) -> Result<TermId, CoreError> {
        trans(self.cx, self.scope, ty, ends, ab, bc)
    }
}

// ---- helpers over the scope ------------------------------------------------------

fn quote<'r>(
    cx: &mut Cx<'r>,
    scope: &Scope<'_, 'r>,
    value: &Value<'r>,
) -> Result<TermId, CoreError> {
    quote_at(cx, scope.depth(), value, QuoteMode::Folded, 0)
}

/// The value as a term under the first `depth` binders, or `None` when it
/// mentions a later one.
fn within<'r>(cx: &mut Cx<'r>, depth: Lvl, value: &Value<'r>) -> Result<Option<TermId>, CoreError> {
    match quote_at(cx, depth, value, QuoteMode::Folded, 0) {
        Ok(term) => Ok(Some(term)),
        Err(CoreError::BadId) => Ok(None),
        Err(error) => Err(error),
    }
}

/// `(A, a, b)` when the type is `Equal(A, a, b)`.
fn sides_of_eq<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
) -> Result<Option<(Value<'r>, Value<'r>, Value<'r>)>, CoreError> {
    let Some(eq) = cx.signature().builtins().type_con(Known::PreludeEqual) else {
        return Ok(None);
    };
    Ok(match force_at(cx, *ty, 0)? {
        Value::TypeCon(id, args, ..) if id == eq => match args.as_ref() {
            [a, left, right] => Some((*a, *left, *right)),
            _ => None,
        },
        _ => None,
    })
}

fn convertible<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    a: &Value<'r>,
    b: &Value<'r>,
) -> Result<bool, CoreError> {
    let depth = scope.depth();
    converts_unsolved(cx, scope.levels, depth, a, b)
}

/// `Reflexivity` at a value: `Equal(T, left, right)` keeps the type and the left side
/// as parameters, and `Reflexivity` has no field, so every argument but the first
/// is that side.
fn refl<'r>(
    cx: &mut Cx<'r>,
    scope: &Scope<'_, 'r>,
    ty: &Value<'r>,
    value: &Value<'r>,
) -> Result<Option<TermId>, CoreError> {
    let eq = cx.signature().builtins().type_con(Known::PreludeEqual);
    let Some(refl) = refl_of(cx, eq) else {
        return Ok(None);
    };
    let ty = quote(cx, scope, ty)?;
    let term = quote(cx, scope, value)?;
    Ok(Some(refl_at(cx, refl, ty, term)))
}

/// `function (x: A) { term with x at path }`, where `path` counts every
/// argument of every call on the way, as [`Step::path`] does.
fn family<'r>(
    cx: &mut Cx<'r>,
    scope: &Scope<'_, 'r>,
    term: &Value<'r>,
    path: &[u32],
    a: &Value<'r>,
) -> Result<TermId, CoreError> {
    let inner = scope.depth().0.checked_add(1).ok_or(CoreError::TooDeep)?;
    let body = with_hole(cx, Lvl(inner), term, path, 0)?;
    let a = quote(cx, scope, a)?;
    let binder = Binder::new(Name(0), a, Written::from_mark(Mark::Many), false);
    let telescope = cx.store_mut().add_telescope(&[binder]);
    Ok(cx
        .store_mut()
        .add(Term::Lam(telescope, body), Origin::CHECKER))
}

/// The term under one more binder, with that binder at `path`.
fn with_hole<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    term: &Value<'r>,
    path: &[u32],
    rec: u32,
) -> Result<TermId, CoreError> {
    let Some((&at, rest)) = path.split_first() else {
        return Ok(cx.store_mut().add(Term::Var(Ix(0)), Origin::CHECKER));
    };
    if rec >= MAX_WALK {
        return Err(CoreError::TooDeep);
    }
    let (head, args) = parts(cx, term, rec)?.ok_or(CoreError::Malformed)?;
    let mut terms = Vec::with_capacity(args.len());
    for (number, arg) in args.iter().enumerate() {
        if u32::try_from(number).ok() == Some(at) {
            terms.push(with_hole(cx, depth, arg, rest, rec.saturating_add(1))?);
        } else {
            terms.push(quote_at(cx, depth, arg, QuoteMode::Folded, 0)?);
        }
    }
    if usize::try_from(at).map_or(true, |at| at >= args.len()) {
        return Err(CoreError::Malformed);
    }
    let head = head.term(cx);
    Ok(app(cx, head, &terms))
}

/// Whether `path` leads to a subterm of `term`: each step is an argument of
/// a call or of a constructor that stands there.
fn reaches<'r>(cx: &Cx<'r>, term: &Value<'r>, path: &[u32]) -> Result<bool, CoreError> {
    let mut current = *term;
    for (rec, &at) in path.iter().enumerate() {
        let rec = u32::try_from(rec).map_err(|_| CoreError::TooDeep)?;
        if rec >= MAX_WALK {
            return Err(CoreError::TooDeep);
        }
        let Some((_, args)) = parts(cx, &current, rec)? else {
            return Ok(false);
        };
        let Some(next) = usize::try_from(at).ok().and_then(|at| args.get(at)) else {
            return Ok(false);
        };
        current = *next;
    }
    Ok(true)
}

/// The term with the subterm at `path` replaced.
fn replace<'r>(
    cx: &mut Cx<'r>,
    scope: &Scope<'_, 'r>,
    term: &Value<'r>,
    path: &[u32],
    new: &Value<'r>,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    let Some((&at, rest)) = path.split_first() else {
        return Ok(*new);
    };
    if rec >= MAX_WALK {
        return Err(CoreError::TooDeep);
    }
    let (head, mut args) = parts(cx, term, rec)?.ok_or(CoreError::Malformed)?;
    let at = usize::try_from(at).map_err(|_| CoreError::Malformed)?;
    let old = args.get(at).cloned().ok_or(CoreError::Malformed)?;
    let replaced = replace(cx, scope, &old, rest, new, rec.saturating_add(1))?;
    if let Some(slot) = args.get_mut(at) {
        *slot = replaced;
    }
    let mut terms = Vec::with_capacity(args.len());
    for arg in &args {
        terms.push(quote(cx, scope, arg)?);
    }
    let head = head.term(cx);
    let term = app(cx, head, &terms);
    eval_at(cx, scope.locals.env(), term, 0)
}

fn cong<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    types: (&Value<'r>, &Value<'r>),
    family: TermId,
    sides: (&Value<'r>, &Value<'r>),
    eq: TermId,
) -> Result<TermId, CoreError> {
    let cong = cx
        .signature()
        .builtins()
        .global(Known::PreludeCongruence)
        .ok_or(CoreError::BadId)?;
    let args = [
        quote(cx, scope, types.0)?,
        quote(cx, scope, types.1)?,
        family,
        quote(cx, scope, sides.0)?,
        quote(cx, scope, sides.1)?,
        eq,
    ];
    // The function is closed over what it would capture of the binders the
    // content stands under (`lang.md` 2.5).
    let closing = scope.closing();
    crate::closed::cong(cx, scope.levels, &closing, cong, args, Origin::CHECKER)
}

fn trans<'r>(
    cx: &mut Cx<'r>,
    scope: &Scope<'_, 'r>,
    ty: &Value<'r>,
    ends: (&Value<'r>, &Value<'r>, &Value<'r>),
    ab: TermId,
    bc: TermId,
) -> Result<TermId, CoreError> {
    let trans = cx
        .signature()
        .builtins()
        .global(Known::PreludeTransitivity)
        .ok_or(CoreError::BadId)?;
    let args = [
        quote(cx, scope, ty)?,
        quote(cx, scope, ends.0)?,
        quote(cx, scope, ends.1)?,
        quote(cx, scope, ends.2)?,
        ab,
        bc,
    ];
    Ok({
        let made = lus_core::make::global(cx, trans);
        app(cx, made, &args)
    })
}

/// A decided term of `goal` in the scope of `locals`: the `Decided` whose
/// goal is the `Pi` over the binders among the first `depth` in scope that
/// the goal, the hypotheses and the types of those binders name, applied to
/// those binders, so that it stands anywhere (`lang.md` 3.1). The goal and
/// the hypotheses stand under the first `depth` binders, and are written
/// again under the ones kept.
///
/// A binder the term does not name is not kept: a later goal that holds the
/// term would read it, and a scope that holds such terms would be read again
/// by each one after it.
fn decided<'r>(
    cx: &mut Cx<'r>,
    locals: &Locals<'r>,
    depth: Lvl,
    goal: &Value<'r>,
    hypotheses: &[TermId],
    evidence: Evidence,
) -> Result<TermId, CoreError> {
    let scope = locals.depth();
    let goal = quote_at(cx, depth, goal, QuoteMode::Folded, 0)?;
    let mut types = Vec::with_capacity(depth.0 as usize);
    for at in 0..depth.0 {
        let ty = *locals.ty(Lvl(at)).ok_or(CoreError::BadId)?;
        types.push(quote_at(cx, Lvl(at), &ty, QuoteMode::Folded, 0)?);
    }
    // A type names only the binders before its own, so one pass from the
    // last binder down reads every binder a kept one needs.
    let mut needed = vec![false; depth.0 as usize];
    named(cx, goal, depth.0, &mut needed)?;
    for hypothesis in hypotheses {
        named(cx, *hypothesis, depth.0, &mut needed)?;
    }
    // The atoms of a certificate are terms under the same binders.
    let mut evidence = evidence;
    evidence.map_bound_terms(&mut |term| named(cx, term, depth.0, &mut needed).map(|()| term))?;
    for at in (0..depth.0).rev() {
        if needed.get(at as usize).copied().unwrap_or(false)
            && let Some(ty) = types.get(at as usize).copied()
        {
            named(cx, ty, at, &mut needed)?;
        }
    }
    let kept: Vec<u32> = (0..depth.0)
        .filter(|at| needed.get(*at as usize).copied().unwrap_or(false))
        .collect();
    let count = u32::try_from(kept.len()).unwrap_or(u32::MAX);
    // Each kept binder is read at its new place, and a binder that is not
    // kept is never named.
    let mut places: Vec<Value> = (0..depth.0).map(|_| Value::var(Lvl(0))).collect();
    for (place, at) in (0u32..).zip(&kept) {
        if let Some(slot) = places.get_mut(*at as usize) {
            *slot = Value::var(Lvl(place));
        }
    }
    let region = cx.region();
    let env_of = |upto: u32| {
        places
            .iter()
            .take(upto as usize)
            .fold(lus_core::value::Env::empty(), |env, value| {
                env.push(region, *value)
            })
    };
    let mut binders = Vec::with_capacity(kept.len());
    for (place, at) in (0u32..).zip(&kept) {
        let ty = types.get(*at as usize).copied().ok_or(CoreError::BadId)?;
        let moved = eval_at(cx, &env_of(*at), ty, 0)?;
        let ty = quote_at(cx, Lvl(place), &moved, QuoteMode::Folded, 0)?;
        binders.push(Binder::new(
            Name(0),
            ty,
            Written::from_mark(Mark::Erased),
            false,
        ));
    }
    let under = env_of(depth.0);
    let moved = eval_at(cx, &under, goal, 0)?;
    let mut closed = quote_at(cx, Lvl(count), &moved, QuoteMode::Folded, 0)?;
    let mut written = Vec::with_capacity(hypotheses.len());
    for hypothesis in hypotheses {
        written.push(moved_proof(cx, &under, Lvl(count), *hypothesis)?);
    }
    // The atoms of a certificate are moved onto the kept binders by
    // renaming their variables, with nothing evaluated: an atom is a term
    // as it was written, and evaluating it would compute it.
    let mut place_of: Vec<Option<u32>> = vec![None; depth.0 as usize];
    for (place, at) in (0u32..).zip(&kept) {
        if let Some(slot) = place_of.get_mut(*at as usize) {
            *slot = Some(place);
        }
    }
    evidence.map_bound_terms(&mut |term| {
        lus_core::weaken::rename(cx, term, depth, &mut |ix| {
            let at = depth.0.checked_sub(ix.0 + 1).ok_or(CoreError::Malformed)?;
            let place = place_of
                .get(at as usize)
                .copied()
                .flatten()
                .ok_or(CoreError::Malformed)?;
            Ok(Ix(count - 1 - place))
        })
    })?;
    // A goal of function type closed over no local is still written under
    // a list of locals, an empty one, so that whoever checks it reads the
    // binders of the function type as its parameters (`lang.md` section 3).
    let function = matches!(force_at(cx, moved, 0)?, Value::Pi(..));
    if count > 0 || function {
        let telescope = cx.store_mut().add_telescope(&binders);
        closed = cx.store_mut().add(
            Term::Pi(telescope, closed, PiClass::Computed),
            Origin::CHECKER,
        );
    }
    let certificate = cx.store_mut().add_evidence(evidence);
    let hypotheses = cx.store_mut().add_terms(&written);
    let id = cx.store_mut().add_decided(DecidedData {
        goal: closed,
        hypotheses,
        certificate: Some(certificate),
    });
    let head = cx.store_mut().add(Term::Decided(id), Origin::CHECKER);
    if count == 0 && !function {
        return Ok(head);
    }
    let mut args = Vec::with_capacity(kept.len());
    for at in &kept {
        let ix = Lvl(*at).to_index(scope).ok_or(CoreError::BadId)?;
        args.push(cx.store_mut().add(Term::Var(ix), Origin::CHECKER));
    }
    Ok(apply(cx, head, &args))
}

/// Marks the binders a term under `under` of them names.
fn named<'r>(cx: &Cx<'r>, term: TermId, under: u32, needed: &mut [bool]) -> Result<(), CoreError> {
    for ix in lus_core::strict::variables_named(cx, term, Lvl(under))? {
        if let Some(at) = under.checked_sub(ix.saturating_add(1))
            && let Some(slot) = needed.get_mut(at as usize)
        {
            *slot = true;
        }
    }
    Ok(())
}

/// A proof written again under the kept binders. One held under its
/// declared type, a binding whose body is the bound value, is moved part by
/// part: the binding is transparent, and moving it whole would unfold it.
fn moved_proof<'r>(
    cx: &mut Cx<'r>,
    under: &lus_core::value::Env<'r>,
    to: Lvl,
    proof: TermId,
) -> Result<TermId, CoreError> {
    if let Some(Term::Let(id)) = cx.store().term(proof)
        && let Some(data) = cx.store().let_data(id)
        && matches!(cx.store().term(data.body), Some(Term::Var(Ix(0))))
    {
        let ty = eval_at(cx, under, data.ty, 0)?;
        let ty = quote_at(cx, to, &ty, QuoteMode::Folded, 0)?;
        let value = eval_at(cx, under, data.value, 0)?;
        let value = quote_at(cx, to, &value, QuoteMode::Folded, 0)?;
        let mut moved = data;
        moved.ty = ty;
        moved.value = value;
        let made = cx.store_mut().add_let(moved);
        return Ok(cx.store_mut().add(Term::Let(made), Origin::CHECKER));
    }
    let value = eval_at(cx, under, proof, 0)?;
    quote_at(cx, to, &value, QuoteMode::Folded, 0)
}

/// The type of a value of the scope.
fn type_of_value<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    value: &Value<'r>,
) -> Result<Value<'r>, CoreError> {
    let term = quote(cx, scope, value)?;
    type_of_at(cx, scope.levels, scope.locals, term, 0)
}

// ---- the proof over the steps -----------------------------------------------------

/// The term of `Equal(A, normal.from, normal.term)`: each step lifted to the whole
/// term by `congruence` over its path, joined with `transitivity`, and `Reflexivity` when there
/// is no step. `None` when a lemma of equality is missing from the prelude.
pub fn proof_of<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    normal: &Normal<'r>,
) -> Result<Option<TermId>, CoreError> {
    chain(cx, scope, &normal.from, &normal.steps)
}

fn chain<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    from: &Value<'r>,
    steps: &[Step<'r>],
) -> Result<Option<TermId>, CoreError> {
    let whole_ty = type_of_value(cx, scope, from)?;
    let mut whole = *from;
    let mut proved: Option<TermId> = None;
    for step in steps {
        // The term after a step is evaluated, and the evaluation may compute
        // a later redex away: a `length` of a closed list under an `natural_sum`
        // whose other side the step made a number is that number now. The
        // term is then that step's contractum already, by conversion, and
        // the step is left out.
        if !reaches(cx, &whole, &step.path)? {
            continue;
        }
        let lifted = if step.path.is_empty() {
            step.proof
        } else {
            let family = family(cx, scope, &whole, &step.path, &step.ty)?;
            cong(
                cx,
                scope,
                (&step.ty, &whole_ty),
                family,
                (&step.redex, &step.contractum),
                step.proof,
            )?
        };
        let next = replace(cx, scope, &whole, &step.path, &step.contractum, 0)?;
        proved = Some(match proved {
            None => lifted,
            Some(before) => trans(cx, scope, &whole_ty, (from, &whole, &next), before, lifted)?,
        });
        whole = next;
    }
    match proved {
        Some(term) => Ok(Some(term)),
        None => refl(cx, scope, &whole_ty, from),
    }
}

// ---- the reads of a goal ----------------------------------------------------------

/// What the steps prove of every `content_at` and every `length` under
/// `values`, the outermost ones (`lang.md` 3.1, "Contents"): the read as it
/// was written, the equation `Equal(A, read, normal)` between it and what the
/// steps bring it to, and the term of that equation, a chain of lemmas of the
/// prelude. A read the steps leave as it is gives nothing, and a read that
/// stands in two values gives one equation.
///
/// It is what a goal that is no read is decided under: the equations are
/// hypotheses like any other, so 3.1 reads `length(append(l, r))` as the sum
/// it is, and 3.2 a `content_at` as the cell the steps reach.
pub fn equations<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    values: &[Value<'r>],
) -> Result<Vec<(Value<'r>, Value<'r>, TermId)>, CoreError> {
    let Some(eq) = cx.signature().builtins().type_con(Known::PreludeEqual) else {
        return Ok(Vec::new());
    };
    let names = *scope.names;
    let mut reads = Vec::new();
    for value in values {
        reads_in(cx, &names, value, &mut reads, 0)?;
    }
    let mut seen: Vec<Value> = Vec::new();
    let mut found = Vec::new();
    for read in reads {
        let mut known = false;
        for other in &seen {
            if convertible(cx, scope, &read, other)? {
                known = true;
                break;
            }
        }
        if known {
            continue;
        }
        seen.push(read);
        let normal = normalize(cx, scope, &read)?;
        // A read over a write at an index 3.1 decides neither equal nor
        // apart is checked on both sides, and when both give one value the
        // read is that value (`lang.md` 3.1).
        let joined = match normal.undecided {
            Some(_) => match reach_joined(cx, scope, &read, None)? {
                Reach::Holds {
                    joined: Some(joined),
                    ..
                } => Some(joined),
                _ => None,
            },
            None => None,
        };
        let (term, proof) = match joined {
            Some(joined) => (joined.term, joined.proof),
            None => {
                if normal.steps.is_empty() {
                    continue;
                }
                let Some(proof) = proof_of(cx, scope, &normal)? else {
                    continue;
                };
                (normal.term, proof)
            }
        };
        let ty = type_of_value(cx, scope, &read)?;
        let equation =
            lus_core::make::type_con_value(cx, eq, cx.region().run(vec![ty, read, term]));
        found.push((read, equation, proof));
    }
    Ok(found)
}

/// Whether no value of `values` holds a `content_at` or a `length` of a
/// content: [`equations`] then proves nothing of them, under any scope.
pub fn reads_none<'r>(
    cx: &Cx<'r>,
    names: &ContentNames,
    values: &[Value<'r>],
) -> Result<bool, CoreError> {
    let mut reads = Vec::new();
    for value in values {
        reads_in(cx, names, value, &mut reads, 0)?;
        if !reads.is_empty() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Every call of `content_at` and of `length` of a content in a value,
/// outermost first.
/// What stands inside one of them is the steps' to walk.
fn reads_in<'r>(
    cx: &Cx<'r>,
    names: &ContentNames,
    value: &Value<'r>,
    into: &mut Vec<Value<'r>>,
    rec: u32,
) -> Result<(), CoreError> {
    if rec >= MAX_WALK {
        return Ok(());
    }
    let next = rec.saturating_add(1);
    let forced = force_at_with(cx, *value, rec, Unfolding::No)?;
    let args: Vec<Value> = match &forced {
        Value::Rigid(Head::Global(id, ..), spine)
        | Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => match spine.as_slice() {
            [Elim::App(_)] if *id == names.content_at => {
                into.push(forced);
                return Ok(());
            }
            [Elim::App(args)] if *id == names.length && of_a_content(cx, names, args)? => {
                into.push(forced);
                return Ok(());
            }
            [Elim::App(args)] => args.to_vec(),
            _ => Vec::new(),
        },
        Value::Ctor(_, args, ..) | Value::TypeCon(_, args, ..) => args.to_vec(),
        _ => Vec::new(),
    };
    for arg in args {
        reads_in(cx, names, &arg, into, next)?;
    }
    Ok(())
}

/// Whether the arguments of a `length` are those of the length of a content:
/// a list of `Content(T)`, or the items of a content after a write, a
/// `set_nth`. The length of any other list is an atom, and what ties it to
/// another is a lemma in scope (`lang.md` 3.2).
fn of_a_content<'r>(
    cx: &Cx<'r>,
    names: &ContentNames,
    args: &[Value<'r>],
) -> Result<bool, CoreError> {
    let [element, list] = args else {
        return Ok(false);
    };
    if matches!(force_at(cx, *element, 0)?, Value::TypeCon(id, ..) if id == names.content) {
        return Ok(true);
    }
    Ok(call_of(cx, list, names.set_nth)?.is_some())
}

// ---- splits ---------------------------------------------------------------------

/// How a goal holds: one normal form, or a split on an equality that 3.1
/// decided neither way, each side under its hypothesis.
#[derive(Clone, Debug)]
pub enum Tree<'r> {
    /// The term brought to the constructor the goal needs.
    Leaf {
        /// The steps that brought it there.
        normal: Normal<'r>,
        /// The term of `Equal(A, normal.from, normal.term)`, in the scope of
        /// the leaf: the scope of the question with one binder more for each
        /// split above it, the hypothesis of that split.
        proof: TermId,
    },
    /// The goal checked twice (`lang.md` 3.1).
    Split {
        /// The index written.
        left: Value<'r>,
        /// The index read.
        right: Value<'r>,
        /// Under a binder of `Equal(Natural, left, right)`.
        same: Box<Tree<'r>>,
        /// Under a binder of `Not(Equal(Natural, left, right))`.
        other: Box<Tree<'r>>,
    },
}

/// The answer of [`reach`].
#[derive(Clone, Debug)]
pub enum Reach<'r> {
    /// Every side gives the constructor.
    Holds {
        /// How each side got there.
        tree: Tree<'r>,
        /// The one proof, when every side gives one normal form.
        joined: Option<Joined<'r>>,
    },
    /// A side does not: the hypotheses of the splits above it, each an
    /// equality of two indices and whether it holds there, and how far the
    /// steps took the term on that side.
    Fails {
        /// The splits above the side that fails.
        cases: Vec<(Value<'r>, Value<'r>, bool)>,
        /// The term on that side.
        normal: Normal<'r>,
    },
    /// More splits than the work allowed: the pairs of indices whose equality
    /// was not decided, which the caller reports as a limit of the compiler.
    Limit {
        /// The indices of each split, the last one being the one refused.
        pairs: Vec<(Value<'r>, Value<'r>)>,
    },
}

/// The normal form every side of a [`Tree`] gives, with one proof for all.
#[derive(Clone, Debug)]
pub struct Joined<'r> {
    /// The normal form, in the scope of the question.
    pub term: Value<'r>,
    /// A term of `Equal(A, from, term)` in the scope of the question: an erased
    /// `match` on `decide_natural_equal` of the indices at each split, whose branches are
    /// the two sides under their hypotheses.
    pub proof: TermId,
}

/// Brings `term` to the constructor `want`, splitting on each undecided
/// equality of a read over a write (`lang.md` 3.1). When every side gives the
/// same normal form, the answer carries it with one proof; a read whose value
/// differs on the sides has no single value.
pub fn reach<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    term: &Value<'r>,
    want: CtorId,
) -> Result<Reach<'r>, CoreError> {
    reach_joined(cx, scope, term, Some(want))
}

/// [`reach`], or with no constructor wanted, the term brought as far as the
/// steps take it on every side, with no equality left undecided.
fn reach_joined<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    term: &Value<'r>,
    want: Option<CtorId>,
) -> Result<Reach<'r>, CoreError> {
    let mut cases = Vec::new();
    let mut splits = 0;
    let found = reach_at(cx, scope, term, want, &mut cases, &mut splits)?;
    let Reach::Holds { tree, .. } = found else {
        return Ok(found);
    };
    let joined = joined(cx, scope, term, &tree)?;
    Ok(Reach::Holds { tree, joined })
}

/// The one normal form of a tree and its proof: the normal form of the first
/// leaf, when it stands in the scope of the question and every leaf converts
/// to it.
fn joined<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    term: &Value<'r>,
    tree: &Tree<'r>,
) -> Result<Option<Joined<'r>>, CoreError> {
    if let Tree::Leaf { normal, proof } = tree {
        return Ok(Some(Joined {
            term: normal.term,
            proof: *proof,
        }));
    }
    let mut first = tree;
    while let Tree::Split { same, .. } = first {
        first = same;
    }
    let Tree::Leaf { normal, .. } = first else {
        return Ok(None);
    };
    let Some(written) = within(cx, scope.depth(), &normal.term)? else {
        return Ok(None);
    };
    let target = eval_at(cx, scope.locals.env(), written, 0)?;
    Ok(join(cx, scope, term, tree, &target)?.map(|proof| Joined {
        term: target,
        proof,
    }))
}

/// A term of `Equal(A, term, target)` in the scope of the question, when every
/// leaf of `tree`, a tree [`reach`] gave for `term`, converts to `target`
/// under the hypotheses of its splits (`lang.md` 3.1). At a split it is an
/// erased `match decide_natural_equal(left, right)` whose `.Yes` branch is the side under
/// `Equal(left, right)` and whose `.No` branch the side under its negation, each
/// binding its hypothesis as the field of the branch.
pub fn join<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    term: &Value<'r>,
    tree: &Tree<'r>,
    target: &Value<'r>,
) -> Result<Option<TermId>, CoreError> {
    let (left, right, same, other) = match tree {
        Tree::Leaf { normal, proof } => {
            return Ok(if convertible(cx, scope, &normal.term, target)? {
                Some(*proof)
            } else {
                None
            });
        }
        Tree::Split {
            left,
            right,
            same,
            other,
        } => (left, right, same, other),
    };
    let (decision, branches) = decision_of(cx, scope, left, right)?;
    let mut bodies = Vec::with_capacity(2);
    for (holds, side) in [(true, same), (false, other)] {
        let body = under_split(cx, scope, (left, right), holds, |cx, scope| {
            join(cx, scope, term, side, target)
        })?;
        let Some(body) = body else {
            return Ok(None);
        };
        bodies.push(body);
    }
    let [yes_body, no_body] = bodies.as_slice() else {
        return Err(CoreError::Malformed);
    };
    let ty = type_of_value(cx, scope, term)?;
    let mut gathered = Gathered::default();
    let mut run = Run {
        cx,
        scope,
        gathered: &mut gathered,
        nesting: 0,
    };
    let goal = run.equation(&ty, term, target)?;
    let scrutinee = run.quote(&decision)?;
    decision_match(
        cx,
        scope,
        scrutinee,
        &goal,
        &branches,
        (*yes_body, *no_body),
    )
    .map(Some)
}

/// What [`by_sides`] gives at one leaf: from the steps of the leaf and the
/// proof of them, a term of the goal there, or nothing.
pub type Leaf<'a, 'r> = dyn FnMut(&mut Cx<'r>, &mut Scope<'_, 'r>, &Normal<'r>, TermId) -> Result<Option<TermId>, CoreError>
    + 'a;

/// A term of `goal`, a type of the scope of the question that names nothing
/// a split binds, built side by side over `tree`: at a split the `match` on
/// `decide_natural_equal(left, right)` that [`join`] writes, and at each leaf what `leaf`
/// gives under the hypotheses of the splits above it, from the steps of the
/// leaf and their proof (`lang.md` 3.1). `None` where a leaf gives nothing.
pub fn by_sides<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    tree: &Tree<'r>,
    goal: &Value<'r>,
    leaf: &mut Leaf<'_, 'r>,
) -> Result<Option<TermId>, CoreError> {
    let (left, right, same, other) = match tree {
        Tree::Leaf { normal, proof } => return leaf(cx, scope, normal, *proof),
        Tree::Split {
            left,
            right,
            same,
            other,
        } => (left, right, same, other),
    };
    let (decision, branches) = decision_of(cx, scope, left, right)?;
    let mut bodies = Vec::with_capacity(2);
    for (holds, side) in [(true, same), (false, other)] {
        let leaf = &mut *leaf;
        let body = under_split(cx, scope, (left, right), holds, |cx, scope| {
            by_sides(cx, scope, side, goal, leaf)
        })?;
        let Some(body) = body else {
            return Ok(None);
        };
        bodies.push(body);
    }
    let [yes_body, no_body] = bodies.as_slice() else {
        return Err(CoreError::Malformed);
    };
    let scrutinee = quote_at(cx, scope.depth(), &decision, QuoteMode::Folded, 0)?;
    decision_match(cx, scope, scrutinee, goal, &branches, (*yes_body, *no_body)).map(Some)
}

/// `decide_natural_equal(left, right)`, the decision a split takes apart, and the two
/// branches of the `match` on it.
fn decision_of<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    left: &Value<'r>,
    right: &Value<'r>,
) -> Result<(Value<'r>, [DecisionBranch<'r>; 2]), CoreError> {
    let decision = {
        let mut gathered = Gathered::default();
        let mut run = Run {
            cx: &mut *cx,
            scope: &mut *scope,
            gathered: &mut gathered,
            nesting: 0,
        };
        let eq_nat = run.scope.names.eq_nat;
        {
            let made = lus_core::make::global(run.cx, eq_nat);
            run.value(made, &[*left, *right])
        }?
    };
    let branches = decision_branches(cx, scope, &decision)?;
    Ok((decision, branches))
}

/// Runs `inside` under the binders of one side of a split, the ones its
/// branch of the `match` on `decide_natural_equal(left, right)` has: the field of the
/// constructor, `Equal(left, right)` or its negation, and then the hypothesis
/// of the branch, `Equal(decide_natural_equal(left, right), .Yes(field))` or `.No`, as every
/// branch has (`lang.md` 2.6). Both are hypotheses of the side.
fn under_split<'r, T>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    (left, right): (&Value<'r>, &Value<'r>),
    holds: bool,
    inside: impl FnOnce(&mut Cx<'r>, &mut Scope<'_, 'r>) -> Result<T, CoreError>,
) -> Result<T, CoreError> {
    let (decision, branches) = decision_of(cx, scope, left, right)?;
    let [yes, no] = &branches;
    let branch = if holds { yes } else { no };
    let hypothesis = split_hypothesis(cx, scope, left, right, holds)?;
    under(cx, scope, hypothesis, |cx, scope| {
        let field = Value::var(Lvl(scope.depth().0.saturating_sub(1)));
        let matched = branch.equation(cx, &decision, field);
        under(cx, scope, matched, inside)
    })
}

/// One branch of the `match` on a decision: its constructor, and what the
/// equation it owes needs to be written.
struct DecisionBranch<'r> {
    ctor: CtorId,
    /// `Equal` of the prelude.
    eq: TypeConId,
    /// The type of the decision, `Decision(P)`.
    decision: Value<'r>,
    /// Its parameter `P`.
    of: Value<'r>,
}

impl<'r> DecisionBranch<'r> {
    /// `Equal(Decision(P), scrutinee, .C(field))`: the hypothesis of the branch.
    fn equation(&self, cx: &Cx<'r>, scrutinee: &Value<'r>, field: Value<'r>) -> Value<'r> {
        let region = cx.region();
        let taken = lus_core::make::ctor_value(cx, self.ctor, region.run(vec![self.of, field]));
        lus_core::make::type_con_value(
            cx,
            self.eq,
            region.run(vec![self.decision, *scrutinee, taken]),
        )
    }
}

/// The two branches of a `match` on `decision`, a `Decision`: `Yes` first and
/// `No` second, the order the prelude declares them in.
fn decision_branches<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    decision: &Value<'r>,
) -> Result<[DecisionBranch<'r>; 2], CoreError> {
    let ty = type_of_value(cx, scope, decision)?;
    let ty = force_at(cx, ty, 0)?;
    let Value::TypeCon(dec, args, ..) = &ty else {
        return Err(CoreError::Malformed);
    };
    let [of] = args.as_ref() else {
        return Err(CoreError::Malformed);
    };
    let eq = cx
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
        .ok_or(CoreError::Malformed)?;
    let decl = cx.signature().type_con(*dec).ok_or(CoreError::BadId)?;
    let [yes, no] = decl.ctors.as_slice() else {
        return Err(CoreError::Malformed);
    };
    let branch = |ctor: CtorId| DecisionBranch {
        ctor,
        eq,
        decision: ty,
        of: *of,
    };
    Ok([branch(*yes), branch(*no)])
}

/// `Equal(Natural, left, right)`, or its negation.
fn split_hypothesis<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    left: &Value<'r>,
    right: &Value<'r>,
    holds: bool,
) -> Result<Value<'r>, CoreError> {
    let mut gathered = Gathered::default();
    let mut run = Run {
        cx,
        scope,
        gathered: &mut gathered,
        nesting: 0,
    };
    if holds {
        run.equal(left, right)
    } else {
        run.not_equal(left, right)
    }
}

/// `match scrutinee { .Yes(proof) { yes } .No(refutation) { no } }` of type
/// `goal`, erased. Each body stands under the field of its constructor and
/// then the hypothesis of its branch, `Equal(scrutinee, .C(field))`.
fn decision_match<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    scrutinee: TermId,
    goal: &Value<'r>,
    branches: &[DecisionBranch<'r>; 2],
    (yes, no): (TermId, TermId),
) -> Result<TermId, CoreError> {
    let decision = eval_at(cx, scope.locals.env(), scrutinee, 0)?;
    let dec = match &branches[0].decision {
        Value::TypeCon(dec, ..) => *dec,
        _ => return Err(CoreError::Malformed),
    };
    let depth = scope.depth();
    // The motive stands under the scrutinee, which the goal does not
    // mention.
    let inner = Lvl(depth.0.checked_add(1).ok_or(CoreError::TooDeep)?);
    let motive = quote_at(cx, inner, goal, QuoteMode::Folded, 0)?;
    let mut made = Vec::with_capacity(2);
    for (branch, body) in branches.iter().zip([yes, no]) {
        // The hypothesis stands under the field.
        let matched = branch.equation(cx, &decision, Value::var(depth));
        let ty = quote_at(cx, inner, &matched, QuoteMode::Folded, 0)?;
        let names = cx.store_mut().add_names(&[]);
        let hypotheses =
            cx.store_mut()
                .add_telescope(&[Binder::new(Name(0), ty, Written::Ghost, false)]);
        made.push(BranchData {
            trace: lus_term::term::Range::empty(),
            ctor: Some(branch.ctor),
            names,
            hypotheses,
            body,
        });
    }
    let branches = cx.store_mut().add_branches(&made);
    let id = cx.store_mut().add_match(MatchData {
        omitted: lus_term::term::Range::empty(),
        scrutinee,
        type_con: Some(dec),
        motive_name: Name(0),
        motive,
        branches,
        default: None,
        place: None,
        of: None,
        respects: None,
    });
    Ok(cx.store_mut().add(Term::Match(id), Origin::CHECKER))
}

fn reach_at<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    term: &Value<'r>,
    want: Option<CtorId>,
    cases: &mut Vec<(Value<'r>, Value<'r>, bool)>,
    splits: &mut u32,
) -> Result<Reach<'r>, CoreError> {
    let normal = normalize(cx, scope, term)?;
    let reached = match want {
        Some(want) => {
            matches!(parts(cx, &normal.term, 0)?, Some((Callee::Ctor(id, _), _)) if id == want)
        }
        None => normal.undecided.is_none(),
    };
    if reached {
        return Ok(match proof_of(cx, scope, &normal)? {
            Some(proof) => Reach::Holds {
                tree: Tree::Leaf { normal, proof },
                joined: None,
            },
            None => Reach::Fails {
                cases: cases.clone(),
                normal,
            },
        });
    }
    let Some((left, right)) = normal.undecided else {
        return Ok(Reach::Fails {
            cases: cases.clone(),
            normal,
        });
    };
    // Each split is charged to the work of the definition: a question that
    // spends it all is answered [`Reach::Limit`] (`lang.md` 4.6).
    if *splits >= lus_term::error::MAX_DEPTH || cx.charge(lus_core::eval::SEARCH_STEP).is_err() {
        let mut pairs: Vec<(Value, Value)> = cases.iter().map(|(a, b, _)| (*a, *b)).collect();
        pairs.push((left, right));
        return Ok(Reach::Limit { pairs });
    }
    *splits = splits.saturating_add(1);
    let mut sides = Vec::with_capacity(2);
    for holds in [true, false] {
        cases.push((left, right, holds));
        let answer = under_split(cx, scope, (&left, &right), holds, |cx, scope| {
            reach_at(cx, scope, term, want, cases, splits)
        });
        cases.pop();
        match answer? {
            Reach::Holds { tree, .. } => sides.push(tree),
            other => return Ok(other),
        }
    }
    let (Some(other), Some(same)) = (sides.pop(), sides.pop()) else {
        return Err(CoreError::Malformed);
    };
    Ok(Reach::Holds {
        tree: Tree::Split {
            left,
            right,
            same: Box::new(same),
            other: Box::new(other),
        },
        joined: None,
    })
}

/// Runs `inside` with one more binder in scope, of type `hypothesis`, which
/// is one more hypothesis.
fn under<'r, T>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    hypothesis: Value<'r>,
    inside: impl FnOnce(&mut Cx<'r>, &mut Scope<'_, 'r>) -> Result<T, CoreError>,
) -> Result<T, CoreError> {
    let binders = scope.locals.len();
    let facts = scope.hypotheses.len();
    let level = scope.locals.push_bound(hypothesis);
    scope.hypotheses.push((Value::var(level), hypothesis));
    let answer = inside(cx, scope);
    scope.locals.truncate(binders);
    scope.hypotheses.truncate(facts);
    answer
}

// ---- a read -----------------------------------------------------------------------

/// A read of cell `i` of `cells` (`lang.md` 3.1): when the 3.2 closure of
/// `content_at(cells, i)`, after the steps, holds `.Initialized(v)`, the value `v` and a
/// term of `Equal(Content(T), content_at(cells, i), .Initialized(v))`.
///
/// A read that needs a split is full when every side gives `.Initialized` of one
/// value, and the proof is then the `match` of [`join`]. A read whose value
/// differs on the sides has no single value and is not full.
pub fn full<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    cells: &Value<'r>,
    i: &Value<'r>,
) -> Result<Option<(Value<'r>, TermId)>, CoreError> {
    let names = *scope.names;
    let list_ty = type_of_value(cx, scope, cells)?;
    let Value::TypeCon(list, args, ..) = force_at(cx, list_ty, 0)? else {
        return Ok(None);
    };
    let [content_ty] = args.as_ref() else {
        return Ok(None);
    };
    if list != names.list {
        return Ok(None);
    }
    let Value::TypeCon(cell, args, ..) = force_at(cx, *content_ty, 0)? else {
        return Ok(None);
    };
    let [t] = args.as_ref() else {
        return Ok(None);
    };
    if cell != names.content {
        return Ok(None);
    }
    let t = quote(cx, scope, t)?;
    let cells = quote(cx, scope, cells)?;
    let index = quote(cx, scope, i)?;
    let read = {
        let made = lus_core::make::global(cx, names.content_at);
        app(cx, made, &[t, cells, index])
    };
    let read = eval_at(cx, scope.locals.env(), read, 0)?;
    full_content(cx, scope, &read)
}

/// The same for one content: the content of a pointee, or a
/// `content_at` already written out.
pub fn full_content<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    content: &Value<'r>,
) -> Result<Option<(Value<'r>, TermId)>, CoreError> {
    let names = *scope.names;
    let normal = normalize(cx, scope, content)?;
    let Some(steps) = proof_of(cx, scope, &normal)? else {
        return Ok(None);
    };
    if let Some(v) = init_value(cx, &names, &normal.term)? {
        return Ok(Some((v, steps)));
    }
    if normal.undecided.is_some() {
        match reach(cx, scope, content, names.init)? {
            Reach::Holds {
                joined: Some(joined),
                ..
            } => {
                if let Some(v) = init_value(cx, &names, &joined.term)? {
                    return Ok(Some((v, joined.proof)));
                }
            }
            Reach::Limit { pairs } => scope.limit = Some(pairs),
            Reach::Fails { cases, .. } if !cases.is_empty() => scope.failed = Some(cases),
            Reach::Holds { joined: None, .. } | Reach::Fails { .. } => {}
        }
    }
    // The closure over the `Equal` hypotheses may give the normal form a
    // constructor the steps did not (`lang.md` 3.2).
    let Some((v, found, closed)) = closure_init(cx, scope, &normal.term)? else {
        return Ok(None);
    };
    let ty = type_of_value(cx, scope, content)?;
    let joined = trans(
        cx,
        scope,
        &ty,
        (content, &normal.term, &found),
        steps,
        closed,
    )?;
    Ok(Some((v, joined)))
}

/// `v` when the value is `.Initialized(v)`.
pub(crate) fn init_value<'r>(
    cx: &Cx<'r>,
    names: &ContentNames,
    value: &Value<'r>,
) -> Result<Option<Value<'r>>, CoreError> {
    Ok(match parts(cx, value, 0)? {
        Some((Callee::Ctor(id, _), args)) if id == names.init => match args.as_slice() {
            [_, v] => Some(*v),
            _ => None,
        },
        _ => None,
    })
}

/// A term `.Initialized(v)` equal to `term` by the `Equal` hypotheses in scope, with
/// `v`, that term, and the proof of the equality.
fn closure_init<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    term: &Value<'r>,
) -> Result<Option<(Value<'r>, Value<'r>, TermId)>, CoreError> {
    let names = *scope.names;
    let depth = scope.depth();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let mut reasons = Reasons::new();
    let target = curry(
        cx,
        scope.levels,
        scope.locals,
        &mut closure,
        &mut terms,
        term,
        depth,
    )?;
    for (proof, ty) in scope.hypotheses.clone() {
        let Some((a_ty, left, right)) = sides_of_eq(cx, &ty)? else {
            continue;
        };
        let proof = quote(cx, scope, &proof)?;
        let Some((left, right, proof)) = normal_hypothesis(cx, scope, &a_ty, (left, right), proof)?
        else {
            continue;
        };
        let one = curry(
            cx,
            scope.levels,
            scope.locals,
            &mut closure,
            &mut terms,
            &left,
            depth,
        )?;
        let two = curry(
            cx,
            scope.levels,
            scope.locals,
            &mut closure,
            &mut terms,
            &right,
            depth,
        )?;
        let at = u32::try_from(reasons.hypotheses.len()).unwrap_or(u32::MAX);
        reasons.hypotheses.push(proof);
        closure.merge(one, two, Reason::Hypothesis(at));
    }
    for number in 0..closure.count() {
        let node = Node(number);
        if node == target || !closure.same(target, node) {
            continue;
        }
        let Some(value) = terms.value(node).cloned() else {
            continue;
        };
        let Some(v) = init_value(cx, &names, &value)? else {
            continue;
        };
        let proved = proof(
            cx,
            scope.levels,
            scope.locals,
            &mut closure,
            &terms,
            &reasons,
            target,
            node,
            depth,
        )?;
        if let Some(proved) = proved {
            return Ok(Some((v, value, proved)));
        }
    }
    Ok(None)
}

/// A hypothesis `Equal(A, left, right)` with both sides brought to normal form
/// by the steps, as 3.2 reads every hypothesis (`lang.md` 3.2): the two normal
/// forms and a proof that they are equal, `symmetry` of the steps on the left, the
/// hypothesis, then the steps on the right. `None` when a lemma of equality
/// is missing from the prelude.
fn normal_hypothesis<'r>(
    cx: &mut Cx<'r>,
    scope: &mut Scope<'_, 'r>,
    ty: &Value<'r>,
    (left, right): (Value<'r>, Value<'r>),
    proof: TermId,
) -> Result<Option<(Value<'r>, Value<'r>, TermId)>, CoreError> {
    let mut proof = proof;
    let on_right = normalize(cx, scope, &right)?;
    let right_normal = on_right.term;
    if !on_right.steps.is_empty() {
        let Some(steps) = proof_of(cx, scope, &on_right)? else {
            return Ok(None);
        };
        proof = trans(cx, scope, ty, (&left, &right, &right_normal), proof, steps)?;
    }
    let on_left = normalize(cx, scope, &left)?;
    let left_normal = on_left.term;
    if !on_left.steps.is_empty() {
        let Some(steps) = proof_of(cx, scope, &on_left)? else {
            return Ok(None);
        };
        let Some(sym) = cx.signature().builtins().global(Known::PreludeSymmetry) else {
            return Ok(None);
        };
        let args = [
            quote(cx, scope, ty)?,
            quote(cx, scope, &left)?,
            quote(cx, scope, &left_normal)?,
            steps,
        ];
        let back = {
            let made = lus_core::make::global(cx, sym);
            app(cx, made, &args)
        };
        proof = trans(
            cx,
            scope,
            ty,
            (&left_normal, &left, &right_normal),
            back,
            proof,
        )?;
    }
    Ok(Some((left_normal, right_normal, proof)))
}
