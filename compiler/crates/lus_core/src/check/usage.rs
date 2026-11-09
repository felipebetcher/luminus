//! Usage (`lang.md` 1.1): every variable is used as many times as the class
//! it is held at says. Nothing is inferred (`lang.md` 1.2): a parameter, a
//! field, a binding and the state of a loop are each held at the class of
//! their type at the instance where they stand (`lang.md` 1.3, rule 2), with
//! `ghost T` held at `ghost`, `linear T` at `linear`, `tracked T` at `tracked`, and a class
//! that is not known at `linear`.
//!
//! [`check_body`] walks the body of one definition once, keeping for each
//! variable in scope a [`Tree`] of what the walk has counted. A position has a
//! scale: `ghost` where it is erased, `tracked` where it is tracked, `linear` where it
//! runs, and `free` where what stands in it is copied. At `ghost` nothing is counted
//! and the term is only read for what may not end (`lang.md` 2.8). A use in
//! a position that runs or is tracked counts 1. A variable that goes out of
//! scope is checked leaf by leaf against the class its path is held at
//! (`lang.md` 2.4 and 2.10), and what does not fit is LUS4001. A path held
//! `tracked` has no bytes, so a use of it where a value has to exist is
//! LUS4001 too (rule 1 of `lang.md` 1.3).
//!
//! A tracked function emits no code (`lang.md` 1.2). Its body is counted in
//! tracked positions, and every binder in it is held as a field of a value
//! held `tracked` is: one declared `free` at `ghost`, one declared `linear` or `tracked`
//! at `tracked`. It admits any `match`, and it ends.
//!
//! A call that is no term stands in code only (rule 6 of `lang.md` 1.3). One
//! in an erased position is LUS4021. A binding whose value is one has no
//! definition, and with no mark written it is a call in code whatever the
//! class of what it gives: the call is counted where a statement is, and
//! only its result is held at the class of the binding. The walk says which
//! variables are in the program as it goes under their binders
//! (`Cx::hold_in_program`), since a function value one of them holds is not
//! known.
//!
//! Three of the errors mean "this only works erased" (`lang.md` 1.2). They
//! carry an [`ErasedKind`], because they are dropped when the whole
//! definition is found to be erased and reported when it is not.
//!
//! A lambda or a local function captures erased variables only (`lang.md`
//! 2.5): a runtime mention in its body of a variable of class `linear` or `free`
//! bound outside it is LUS4004. A `loop` is neither: its body runs where it
//! is written, and a capture there is counted as used many times.
//!
//! The class of each binding and of each state of a loop is also written to
//! [`CheckInfo`], as the mark it stands for, for the code that reads it there.
//!
//! A built-in form of memory is counted through its parts, and judged where
//! it stands (`check::tokens`): what it is refused for is an error of this
//! pass. The cell of a local stands as the value of a binding, whose name is
//! then used by its fields only: the address any number of times, the access
//! once, and the frame mark once, by the end of the cell and nowhere else.
//! So the cell ends in the body of its binding (`lang.md` 2.10).
//!
//! The walk also writes down what the rule of an atomic invariant reads
//! (`lang.md` 4.8): which calls run, which take or give an `Opened`, which
//! `match` branches on a value in the program. `check::atomic` follows the
//! body in the order it runs with that, once the count is done.
//!
//! Nothing here changes a term. Types come from `check::typing`, which adds
//! the nodes it has to write, and one depth count goes through the walk and
//! through every call into `typing` and `ends`, so a term nested past
//! `MAX_DEPTH` is `CoreError::TooDeep` and never a deep stack.

use std::rc::Rc;

use super::action::{binds_a_new_value, call_in_erased_past, may_be_no_term_at};
use super::atomic::{self, Binder, Call, Function, FunctionAt, Runs, Seen, Taken, is_opened};
use super::chosen::{chosen, holds_chosen, in_the_program, on_no_definition};
use super::count::{Count, How, Limit, Tree, Uses, class_times, held_in};
use super::ends::{
    erased_may_not_end_at, erased_walk_stops_at, global_may_not_end, holds_may_not_end,
    runtime_may_not_end_at,
};
use super::erased::is_zero_function;
use super::tokens::{form_type, is_frame};
use super::typing::{Locals, class_at, enter_branch_at, field_type_at, held_at, leave_branch};
use super::typing::{type_of_at, typed_against};
use super::{CheckCode, CheckError, Datum};
use crate::class;
use crate::count;
use crate::eval::{Cx, OpenBinder, close_body, eval_at, force_at, open_telescope, project_at};
use crate::level::LevelGraph;
use crate::objective::{Objective, objective, objective_captured};
use crate::strict::{HolePaths, lambdas_in, mentions_outside};
use crate::value::{Elim, Env, Head, Value};
use lus_term::check::{CheckInfo, Kind};
use lus_term::children::children;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{
    Class, FixId, FormId, GlobalId, IdMap, LetId, Lvl, Mark, MatchId, Name, Origin,
};
use lus_term::ids::{TelescopeId, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::term::{BranchData, FixData, FixKind, Form, MatchData, PiClass};
use lus_term::term::{Range, Term, Written};

/// The three errors of a use that only an erased definition could make
/// (`lang.md` 1.2).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ErasedKind {
    /// A runtime `match` on an erased value outside rule 5 of `lang.md`
    /// 1.3. Reported as LUS4003.
    MatchOnErased,
    /// A runtime mention of an erased definition, or of a `ghost function`
    /// as a value. Reported as LUS4002.
    ErasedDefinition,
    /// A runtime use of a path of class `ghost`. Reported as LUS4001.
    ErasedPath,
}

/// One thing the pass refuses, with whether it is of an erased kind.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct UsageError {
    /// What is refused.
    pub error: CheckError,
    /// Which erased kind it is, or `None` for any other error.
    pub kind: Option<ErasedKind>,
}

impl UsageError {
    /// The name this error is about when it is a mention of an erased
    /// definition, whose cause the error shows (`lang.md` 1.2).
    ///
    /// # Cost
    ///
    /// One scan of the data of the error, linear in the few entries it shows.
    ///
    /// # Called by
    ///
    /// `crate::check::erased::with_cause`.
    pub fn erased_definition(&self) -> Option<GlobalId> {
        if self.kind != Some(ErasedKind::ErasedDefinition) {
            return None;
        }
        self.error.data.iter().find_map(|(key, datum)| match datum {
            Datum::Global(id) if *key == DEFINITION => Some(*id),
            _ => None,
        })
    }
}

/// The key under which a mention of an erased definition shows the name it
/// mentions (`lang.md` section 8, LUS4002).
const DEFINITION: &str = "definition";

/// The datum that names the binder an argument is given to.
const BINDER: &str = "binder";

/// The datum that names the key an action is given to.
const KEY: &str = "key";

/// Why a key holds no action its type does not show (rule 6 of `lang.md`
/// 1.3, 2.15).
const KEY_HOLDS_NO_ACTION: &str = "inside the body a key is a closed value, and a call through it \
     is a term: give it a definition or a lambda that runs no action, or pass the function as a \
     binder that is no key";

/// Where an argument for a binder the type of its callee calls through
/// stands (rule 6 of `lang.md` 1.3).
const CALLED_IN_A_TYPE: &str = "the type of the callee calls through this binder, so what it is \
     given stands in that type: give a definition or a lambda that runs no action, or a binder \
     whose own type calls through it";

/// What LUS4002 says of a `ghost function` used as a value (`lang.md` 2.2).
const NO_ADDRESS: &str = "a `ghost function` produces no code, so it has no address to be a value \
     at runtime";

/// What LUS4003 says of an owned value of a type with no tag (`lang.md` 1.3
/// rule 5).
const NO_TAG: &str = "a value of a type with no size, or of a type whose indices leave one \
     constructor at each instance, has no tag to tell its constructors apart: runtime code \
     may take it apart only where one constructor fits its type";

/// What LUS4001 says of a token standing where a value has to exist (rule 1
/// of `lang.md` 1.3).
const NOT_IN_PROGRAM: &str = "a value held `tracked` is not in the program: it stands where a \
     token is taken, and never where bytes are";

/// What LUS4003 says of a value held `tracked` (rule 5 of `lang.md` 1.3).
const TRACKED_HAS_NO_TAG: &str = "a value held `tracked` has no tag to tell its constructors \
     apart: a function that runs may take it apart only where one constructor fits its type";

/// What LUS4021 says of a call that is no term where no code is (rule 6 of
/// `lang.md` 1.3).
/// Who reads a term that is not in the program.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reads {
    /// Nobody runs it: a type, a proof, an erased argument.
    Erased,
    /// The checker runs it: the term a `constant` computes (`lang.md` 2.15).
    Computed,
}

const CODE_ONLY: &str = "a call that is no term stands in code only: bind it where the program \
     runs, and name what it gives";

/// What a term holds anywhere inside it, as the three walks of an erased
/// position ask ([`Walk::position_at`]): whether each may find something
/// there. A walk is skipped where its answer is no.
#[derive(Clone, Copy, Default)]
struct Inside {
    /// A lambda or a `Fix`, the only nodes [`Walk::facts_in`] reports at.
    lambda: bool,
    /// A node where [`call_in_erased_past`] may find a call that is no term.
    call: bool,
    /// A node where [`erased_may_not_end_at`] may stop.
    endless: bool,
}

impl Inside {
    /// What a term holds when it holds what either holds.
    fn join(self, other: Inside) -> Inside {
        Inside {
            lambda: self.lambda || other.lambda,
            call: self.call || other.call,
            endless: self.endless || other.endless,
        }
    }
}

/// What LUS4021 says of an action that runs called from a tracked function
/// (`lang.md` 1.2).
const NO_CODE_HERE: &str = "a tracked function emits no code, so nothing in it runs an action: \
     it calls tracked functions only";

/// What LUS4004 says (`lang.md` 2.5 and 4.5).
const PASS_AS_STATE: &str = "a function value is a code address and holds nothing: pass it as \
     state, an argument the function takes and gives back";

/// What LUS4001 says of the frame mark of a cell (`lang.md` 2.10).
const ENDS_ITS_CELL: &str = "the frame mark of a cell is used once, by the end of the cell, and \
     stands nowhere else";

/// What LUS4001 says of what the cell of a local gives, used as a whole.
const BY_ITS_FIELDS: &str = "what the cell of a local gives is used by its fields: the address, \
     the access, and the frame mark at the end of the cell";

/// What LUS4004 calls the function that captures.
const CAPTURED_BY: &str = "the function that captures it";

/// How many fields deep a fact `Objective` in scope is read.
const FACT_FIELDS: u32 = 3;

/// Counts the body of one definition, under no binder, at scale `free`.
///
/// It reads `erased` and `may_not_end` as they stand and writes `let_marks`
/// and `loop_marks` from the classes it finds, growing both to the ids it
/// meets. The errors come in the order of the walk; the driver sorts them by
/// span.
///
/// # Cost
///
/// One walk of the body with `crate::check::usage::Walk::count`, then one pass
/// of `crate::check::atomic::check` over it. The walk visits each node once,
/// and each node pays for more than the visit:
///
/// - A call types its callee with [`type_of_at`] and evaluates every argument
///   whole with `eval_at` before it counts that argument, which evaluates its
///   own arguments again; a call nested `d` deep in arguments is evaluated `d`
///   times.
/// - A binding evaluates its type and its value whole, unless the value is a
///   call that gives a new value, and walks the value with
///   `binds_a_new_value`; when the binding is held at `ghost` it walks it again
///   with `runtime_may_not_end_at`.
/// - A term at scale `ghost` is not counted, and is read three times instead: for
///   what may not end, for a lambda that captures a fact, and for a call that
///   is no term.
/// - Each variable that leaves scope is checked leaf by leaf: its slot, tree
///   included, is cloned and every leaf of the tree is walked, with a class
///   walk of each field type.
/// - A lambda, a local function, a loop and each branch of a `match` count
///   their body apart. They take the tree of every variable in scope and merge
///   it back with [`crate::check::count::Tree::times`] and
///   [`crate::check::count::Tree::combine`] once per variable in scope, so such
///   a body costs the number of variables in scope as well as its own size. A
///   `match` of `b` branches in a scope of `w` variables costs `b * w`
///   combines, and each hypothesis of a branch clones the whole [`Locals`].
/// - A lambda also reads its whole body with `mentions_outside` for the facts
///   it captures, so lambdas nested to depth `d` read the innermost body `d`
///   times.
///
/// The cost is therefore not linear in the size of the body: it is the size
/// times the variables in scope at the places that join trees, plus the nesting
/// terms above. A term nested past [`MAX_DEPTH`] is `TooDeep`.
///
/// # Invariants
///
/// Never changes a term; the types it asks of [`type_of_at`] write nodes to the
/// store. Writes `let_marks` and `loop_marks` of `info`, growing them to the
/// ids it meets. No variable is left in scope or in the program when it
/// returns.
pub fn check_body<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    body: TermId,
) -> Result<Vec<UsageError>, CoreError> {
    check_typed(cx, levels, info, body, (None, false))
}

/// Counts the body of a global, as [`check_body`] does, reading its
/// declared type too: the type says whether the function is tracked, and at
/// which class its result is held (`lang.md` 1.2). A global with no body
/// has nothing to count, and only its type is read: [`check_declared`].
///
/// # Cost
///
/// For a global with a body, one [`check_body`] on it, whose cost is above; the
/// declared type is evaluated once with `eval_at`. For a global with no body,
/// it opens the telescope of the declared type once with
/// `crate::check::usage::Walk::open_telescope` and reads the result as an
/// erased position: linear in the binders and the type.
///
/// # Mirrors
///
/// `lus_kernel::marks::check_marks` checks this again: the uses of every binder
/// counted against the class it is held at (`lang.md` 1.1).
///
/// # Called by
///
/// [`crate::check::erased::check_group`].
pub fn check_global<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    id: GlobalId,
) -> Result<Vec<UsageError>, CoreError> {
    let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
    // The body sees the constructors of its own module and the exported
    // ones (`lang.md` 2.9).
    let before = cx.set_here(cx.signature().module(id));
    let defining = cx.set_defining(Some(id));
    // What the checker runs is compiled nowhere, so nothing in it is
    // chosen at compile time (`lang.md` 2.15).
    let checker = cx.signature().runs_in_checker(id);
    let checked = match decl.body() {
        Some(body) => check_typed(cx, levels, info, body, (Some(decl.ty), checker)),
        None => check_declared(cx, levels, info, (decl.ty, checker)),
    };
    cx.set_defining(defining);
    cx.set_here(before);
    checked
}

/// The type of a declared function that its type does not erase. Its
/// binders are held as in a body: one held at `linear` or `free` is a variable of
/// the program, so a call through it is no term in the type of a binder
/// after it or in the result (rule 6 of `lang.md` 1.3). The caller leaves
/// out a function its type erases, whose binders are all held at `ghost`
/// (`lang.md` 1.2).
fn check_declared<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    (ty, checker): (TermId, bool),
) -> Result<Vec<UsageError>, CoreError> {
    let Some(Term::Pi(telescope, result, class)) = cx.store().term(ty) else {
        return Ok(Vec::new());
    };
    let mut walk = Walk::new(cx, levels, info);
    walk.tracked = class == PiClass::Tracked;
    walk.checker = checker;
    let origin = walk.origin_of(ty);
    walk.standing = origin;
    // A binder the type calls through is a function value whose calls are
    // terms (rule 6 of `lang.md` 1.3).
    let called = super::action::called_through(walk.cx, telescope, result)?;
    let read = walk
        .open_telescope_called(telescope, origin, &called, 0)
        .and_then(|_| walk.erased_position(result, 0));
    let errors = walk.errors;
    cx.leave_program(Lvl(0));
    read?;
    Ok(errors)
}

/// LUS4028 in the body of an erased definition. Nothing of it is counted,
/// but a lambda in it is a function value, and a lemma may give one: it
/// captures no fact that is not objective there either (`lang.md` 2.5).
///
/// # Cost
///
/// One walk of the body with `crate::check::usage::Walk::facts_in`, which goes
/// under every binder with its type and reads each lambda and local function
/// once with `mentions_outside`; nothing is counted. Lambdas nested to depth
/// `d` read the innermost body `d` times.
///
/// # Called by
///
/// [`crate::check::erased::check_group`].
pub fn captures_in_erased<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    id: GlobalId,
) -> Result<Vec<UsageError>, CoreError> {
    let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
    let Some(body) = decl.body() else {
        return Ok(Vec::new());
    };
    let before = cx.set_here(cx.signature().module(id));
    let mut walk = Walk::new(cx, levels, info);
    let walked = match walk.cx.store().term(body) {
        // A `type` holds its lambdas in the types of its parameters and of
        // the fields of its constructors, which are no term of the body.
        Some(Term::TypeCon(former, ..)) => walk.facts_of_former(former),
        _ => walk.facts_in(body, 0),
    };
    let errors = walk.errors;
    cx.leave_program(Lvl(0));
    cx.set_here(before);
    walked?;
    Ok(errors)
}

/// The count of a body under its declared type, when one is known, and
/// whether the checker runs it.
fn check_typed<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    body: TermId,
    (declared, checker): (Option<TermId>, bool),
) -> Result<Vec<UsageError>, CoreError> {
    let mut walk = Walk::new(cx, levels, info);
    walk.checker = checker;
    walk.definition = matches!(walk.cx.store().term(body), Some(Term::Lam(..)));
    if let Some(ty) = declared {
        walk.expected = Some(eval_at(walk.cx, &Env::empty(), ty, 0)?);
        if matches!(walk.cx.store().term(body), Some(Term::Lam(..))) {
            walk.declared = Some(ty);
        }
    }
    let counted = walk.count(body, Class::Many, 0);
    let seen = std::mem::take(&mut walk.seen);
    let mut errors = walk.errors;
    // The walk says which variables are in the program as it goes under
    // their binders; none is left in scope when it is done.
    cx.leave_program(Lvl(0));
    counted?;
    for error in atomic::check(cx, levels, &seen, body)? {
        errors.push(UsageError { error, kind: None });
    }
    Ok(errors)
}

// ---- what the walk carries ---------------------------------------------------

/// One variable in scope, with what the walk has counted for it.
#[derive(Clone, Debug)]
struct Slot {
    /// What the walk has counted, by path.
    tree: Tree,
    /// The class it is held at where it is bound: the class its type and
    /// its mark give, or what a tracked function holds that at.
    class: Class,
    /// Its name, for the path an error shows.
    name: Name,
    /// Where it is bound, which is where an error about a count of `Zero`
    /// goes.
    origin: Origin,
    /// Whether it is the name a local function calls itself by: a code
    /// address, which a lambda inside may mention (`lang.md` 2.5).
    code: bool,
    /// Whether it is what the cell of a local gives: it is used by its
    /// fields, and its frame mark by the end of the cell only (`lang.md`
    /// 2.10).
    cell: bool,
    /// Whether it is a key: a closed value in each copy of the body
    /// (`lang.md` 2.15).
    key: bool,
}

/// Whether a term can be reached past. A `match` with no branch never lets
/// control through, so it agrees with any usage (`lang.md` 2.6).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Flow {
    /// The value of the term is a value.
    Normal,
    /// Control never gets past the term. What the path read up to there
    /// counts, and what it left unused is excused (`lang.md` 2.6).
    Neutral,
}

/// What a path stands on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Base {
    /// A variable in scope.
    Var(Lvl),
    /// A top-level name, which is never counted (`lang.md` 2.2).
    Global(GlobalId),
}

/// A variable or a top-level name under zero or more projections
/// (`lang.md` 2.10).
#[derive(Clone, Debug)]
struct Path {
    /// What it stands on.
    base: Base,
    /// Where the base stands.
    base_origin: Origin,
    /// Where the whole path stands.
    origin: Origin,
    /// Each field, by number and by the name the source wrote.
    fields: Vec<(u32, Name)>,
}

/// One leaf of the tree of a variable: a path, the class it is held at, and
/// what the walk counted there.
#[derive(Clone, Debug)]
struct Leaf {
    /// The fields of the path, by name, for the error.
    names: Vec<Name>,
    /// The class the path is held at: the class the variable is held at,
    /// then the table of `lang.md` 2.4 at every field on the way.
    held: Class,
    /// What was counted there.
    uses: Uses,
    /// Whether what stands there is the `Mask` or the `Blocking` of the
    /// first thread or the access to a cell of static memory, which `main`
    /// may leave (`lang.md` 4.2).
    first_root: bool,
    /// The cell of static memory whose access or `Shell` stands there with
    /// a content that may not stay at the `}` of `main`: neither `.Uninitialized`
    /// nor of class `free` (`lang.md` 4.2).
    dies: Option<GlobalId>,
}

/// One walk over the body of one definition.
struct Walk<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    info: &'a mut CheckInfo,
    /// The binders in scope, for the types the walk asks `typing` for.
    locals: Locals<'r>,
    /// What has been counted, one for each level of `locals`.
    slots: Vec<Slot>,
    /// What the scopes around a body the walk counts apart had counted of
    /// their binders, outermost first: with `slots`, every use on the path
    /// to where the walk stands.
    apart: Vec<Vec<Tree>>,
    /// What the walk refuses, in the order it found it.
    errors: Vec<UsageError>,
    /// The nearest place the source wrote around where the walk stands. An
    /// error about a term the checker wrote again points here.
    standing: Origin,
    /// One frame for each loop whose body the walk stands in, innermost
    /// last: where its binders start, and the captures of variables bound
    /// outside it that a function in its body made. Those are counted once,
    /// after the loop's body is multiplied by `free`, and not with it.
    loops: Vec<(usize, Vec<Capture>)>,
    /// Whether the walk stands in a tracked function, which emits no code:
    /// nothing bound there is in the program (`lang.md` 1.2).
    tracked: bool,
    /// The type the context gives the next term counted, when it gives one.
    /// A function reads its kind and the class of its result off it;
    /// [`Walk::count`] takes it, so it speaks of that one term only.
    expected: Option<Value<'r>>,
    /// Whether the term counted next is the value a function ends in, and
    /// how that value stands. A `Let` and a `match` pass it to their tails.
    tail: Tail,
    /// Whether the walk stands at the frame mark an `End` takes: the one
    /// place where the frame mark of a cell is used (`lang.md` 2.10).
    ending: bool,
    /// What the rule of an atomic invariant reads of this body (`lang.md`
    /// 4.8).
    seen: Seen<'r>,
    /// Whether the walk stands in the body of `main`, past the binding of
    /// the `Mask` of the first thread: that token may be left at the
    /// `}` (`lang.md` 4.2). A lambda written there is no part of it.
    in_main: bool,
    /// The paths each decided hole read so far names, so that a hole that
    /// stands inside many lambdas is read once (`lang.md` 2.5).
    holes: HolePaths,
    /// The facts `Objective` each local is or holds, by level, with the
    /// number its binder was pushed with. They are read off its type alone,
    /// so they stay good while that binder is in scope. Facts that read a
    /// definition a branch gave are not kept: the next branch gives others.
    facts: Vec<Option<(u64, Rc<[Value<'r>]>)>>,
    /// The declared type of the global, as written, for the function its
    /// body is: its result stands under the binders of that function.
    /// [`Walk::lam`] takes it, so only the outermost function reads it.
    declared: Option<TermId>,
    /// Whether the result type of the function the walk stands in was read
    /// as an erased position under its binders. The type of the tuple it
    /// ends in is then that type written again, and is not read twice.
    result_read: bool,
    /// Whether the function counted next is the one the definition is,
    /// whose first binders are compiled once per choice (`lang.md` 2.15).
    /// [`Walk::lam`] takes it, so only the outermost function reads it.
    definition: bool,
    /// Whether the walk stands in what the checker runs: a function whose
    /// result is `constant U`, or the term a `constant` computes. Nothing there
    /// is compiled, so nothing is chosen at compile time (`lang.md` 2.15).
    checker: bool,
    /// The `Fix` the function counted last hands its binders to, whole:
    /// the loop the checker makes around a body whose measure it infers
    /// (`lang.md` 2.14). Its binders and result are that function's, passed
    /// on unchanged (LUS6004), and are judged there.
    fuel: Option<FixId>,
    /// Whether the binders the walk opens now are the binders of `fuel`,
    /// which say again what the function's own said.
    restated: bool,
    /// What each term read by [`Walk::inside`] holds anywhere inside it. It
    /// reads terms as they are written and the tables of what may not end,
    /// which the walk does not change, so an answer holds for the whole walk.
    inside: IdMap<TermId, Inside>,
}

impl<'a, 'r> Walk<'a, 'r> {
    /// A walk that has counted nothing yet.
    fn new(
        cx: &'a mut Cx<'r>,
        levels: &'a mut LevelGraph,
        info: &'a mut CheckInfo,
    ) -> Walk<'a, 'r> {
        Walk {
            locals: Locals::new(cx.region()),
            cx,
            levels,
            info,
            slots: Vec::new(),
            apart: Vec::new(),
            errors: Vec::new(),
            standing: Origin::CHECKER,
            loops: Vec::new(),
            tracked: false,
            expected: None,
            tail: Tail::Inside,
            ending: false,
            seen: Seen::default(),
            in_main: false,
            holes: HolePaths::default(),
            facts: Vec::new(),
            declared: None,
            result_read: false,
            definition: false,
            checker: false,
            fuel: None,
            restated: false,
            inside: IdMap::default(),
        }
    }

    /// The class a binder is held at where the walk stands: the class it is
    /// declared of, and in a tracked function what a value held `tracked`
    /// holds a field of that class at (`lang.md` 1.2).
    fn held(&self, written: Written, ty: &Value<'r>) -> Result<Class, CoreError> {
        let declared = class_at(self.cx, &self.locals, written, ty)?;
        Ok(match self.tracked {
            true => held_in(Class::Tracked, declared),
            false => declared,
        })
    }

    // ---- the scope ---------------------------------------------------------

    /// Whether a function of this type takes or gives a value used once
    /// (rule 6 of `lang.md` 1.3), read under the locals in scope.
    fn acts(&self, ty: &Value<'r>) -> Result<bool, CoreError> {
        let locals = &self.locals;
        super::action::acts_by_type(
            self.cx,
            locals.depth(),
            &|level| locals.ty(level).cloned(),
            ty,
        )
    }

    /// Brings a variable into scope at its class. `slots` and `locals` grow
    /// together, so the index of a slot is the level of its binder.
    fn push_binder(&mut self, ty: Value<'r>, (class, name, origin): (Class, Name, Origin)) -> Lvl {
        let level = self.locals.push_bound(ty);
        // A binder held at `linear` or `free` is a variable of the program: a
        // function it holds is not known (`lang.md` 2.15).
        if class.in_program() {
            self.cx.hold_in_program(level);
        }
        self.slots.push(Slot {
            tree: Tree::new(),
            class,
            name,
            origin,
            code: false,
            cell: false,
            key: false,
        });
        level
    }

    /// Brings a transparent binding into scope at its class.
    fn push_binding(
        &mut self,
        (ty, value): (Value<'r>, Value<'r>),
        (class, name, origin): (Class, Name, Origin),
    ) -> Lvl {
        let level = self.locals.push_defined(ty, value);
        self.slots.push(Slot {
            tree: Tree::new(),
            class,
            name,
            origin,
            code: false,
            cell: false,
            key: false,
        });
        level
    }

    /// Leaves a scope, in both lists at once.
    fn shrink(&mut self, len: usize) {
        self.locals.truncate(len);
        self.slots.truncate(len);
        self.cx.leave_program(Lvl(count(len)));
    }

    /// Takes what the first `width` binders hold and leaves them empty, which
    /// is how a body is counted apart from what stands around it.
    fn take_trees(&mut self, width: usize) -> Vec<Tree> {
        self.slots
            .iter_mut()
            .take(width)
            .map(|slot| std::mem::take(&mut slot.tree))
            .collect()
    }

    /// Puts back what [`Walk::take_trees`] took.
    fn put_trees(&mut self, trees: Vec<Tree>) {
        for (slot, tree) in self.slots.iter_mut().zip(trees) {
            slot.tree = tree;
        }
    }

    /// Adds what a body used of the binders around it, times the scale of the
    /// position the body stands in.
    fn merge(&mut self, delta: Vec<Tree>, factor: Class, rec: u32) -> Result<(), CoreError> {
        for (slot, tree) in self.slots.iter_mut().zip(delta) {
            let scaled = tree.times(factor, &[], rec)?;
            slot.tree = slot.tree.combine(&scaled, How::Add, rec)?;
        }
        Ok(())
    }

    // ---- small readers -----------------------------------------------------

    /// Where a node stands.
    fn origin_of(&self, term: TermId) -> Origin {
        self.cx.store().origin(term).unwrap_or_default()
    }

    /// Where a binder stands: at its written type, or at the term that binds
    /// it when the type is one the checker made, as the type of loop state is.
    fn binder_origin(&self, ty: TermId, fallback: Origin) -> Origin {
        let origin = self.origin_of(ty);
        if origin.is_checker() {
            fallback
        } else {
            origin
        }
    }

    /// Keeps an error.
    fn push_error(&mut self, error: UsageError) {
        self.errors.push(error);
    }

    // ---- the walk ----------------------------------------------------------

    /// Counts one term at a scale, the product of the classes of the positions
    /// around it (`lang.md` 1.1).
    fn count(&mut self, term: TermId, scale: Class, rec: u32) -> Result<Flow, CoreError> {
        let expected = self.expected.take();
        // The nearest place the source wrote, which is where an error about
        // something the checker wrote again points.
        let before = self.standing;
        let origin = self.origin_of(term);
        if !origin.is_checker() {
            self.standing = origin;
        }
        let flow = self.counted(term, scale, expected, rec);
        self.standing = before;
        flow
    }

    /// Counts a term whose type the context gives.
    fn count_as(
        &mut self,
        term: TermId,
        scale: Class,
        expected: &Value<'r>,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        // Only a function reads the type, so nothing else pays for the copy.
        if matches!(self.cx.store().term(term), Some(Term::Lam(..))) {
            self.expected = Some(*expected);
        }
        self.count(term, scale, rec)
    }

    /// The walk itself, under the place [`Walk::count`] remembered.
    fn counted(
        &mut self,
        term: TermId,
        scale: Class,
        expected: Option<Value<'r>>,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
        // A cast is its value, so the value stands where the cast does
        // (`lang.md` 1.5).
        let tail = match node {
            Term::Let(_) | Term::Match(_) | Term::Cast(_) => self.tail,
            _ => std::mem::take(&mut self.tail),
        };
        // A path given as a result of class `ghost` is only mentioned.
        let scale = match node {
            Term::Var(_) | Term::Proj(..) if tail == Tail::Erased => Class::Zero,
            _ => scale,
        };
        // A lambda for a tracked function type counts its tokens wherever it
        // stands: its type is of class `ghost`, so it is given in an erased
        // position, and what it mentions from outside is erased there
        // (`lang.md` 1.2 and 2.5).
        let counts_tokens = matches!(node, Term::Lam(..))
            && match &expected {
                Some(ty) => matches!(
                    force_at(self.cx, *ty, next)?,
                    Value::Pi(_, PiClass::Tracked)
                ),
                None => false,
            };
        if scale == Class::Zero && !counts_tokens {
            self.erased_position(term, next)?;
            return Ok(Flow::Normal);
        }
        let origin = self.origin_of(term);
        match node {
            Term::List(elem, items) => {
                self.erased_position(elem, next)?;
                for item in self.cx.store().terms(items).to_vec() {
                    self.count(item, scale, next)?;
                }
                Ok(Flow::Normal)
            }
            // `[e; n]` holds `n` copies of `e`, so `e` is used many times.
            Term::Repeat(elem, item, count) => {
                self.erased_position(elem, next)?;
                self.erased_position(count, next)?;
                self.count(item, class_times(scale, Class::Many), next)?;
                Ok(Flow::Normal)
            }
            // The term written is computed by the checker and erased; its
            // value form is what runs (`lang.md` 2.15).
            Term::Const(written, value) => {
                let at = self.origin_of(written);
                let at = match at.is_checker() {
                    true => self.standing,
                    false => at,
                };
                self.position_at(written, at, Reads::Computed, next)?;
                self.computed(written, next)?;
                self.count(value, scale, next)
            }
            // A float literal and a vector literal use nothing (`lang.md`
            // 2.11, 2.15).
            Term::Proj(..)
                if crate::float::is_literal_term(self.cx, term)
                    || crate::simd::is_literal_term(self.cx, term) =>
            {
                Ok(Flow::Normal)
            }
            Term::Var(_) | Term::Proj(_, _, _) => {
                self.use_path(term, scale, next)?;
                Ok(Flow::Normal)
            }
            Term::Global(id, ..) => {
                self.mention(id, scale, origin);
                self.no_address(id, scale, origin)?;
                Ok(Flow::Normal)
            }
            // A constructor with no field, a type former, a literal, a
            // decided hole (its goal is a type, an erased position): nothing
            // to count.
            Term::TypeCon(..)
            | Term::Ctor(..)
            | Term::Nat(_)
            | Term::Integer(..)
            | Term::Str(_)
            | Term::Decided(_) => Ok(Flow::Normal),
            // No metavariable should reach the core.
            Term::Meta(_) | Term::MetaIn(..) => Err(CoreError::BadId),
            // A type is an erased position wherever it stands (`lang.md` 1.3).
            Term::Sort(..) | Term::Pi(_, _, _) | Term::TupleTy(_, _) | Term::Array(..) => {
                self.erased_position(term, next)?;
                Ok(Flow::Normal)
            }
            // The address of an element at a number inside static memory
            // is a value form, as a literal is (`lang.md` 2.15): `at_cell`
            // is not called, and nothing is counted.
            Term::App(..) if super::closed::is_static_address(self.cx, term) => Ok(Flow::Normal),
            Term::App(fun, args) => self.app(term, (fun, args), scale, next),
            Term::Tuple(ty, fields) => {
                self.tuple(ty, fields, (scale, tail), next)?;
                Ok(Flow::Normal)
            }
            Term::Let(id) => self.binding(id, origin, scale, next),
            Term::Match(id) => self.match_on(id, origin, scale, next),
            // The two types and the proof are erased; the value is what the
            // cast is (`lang.md` 1.5).
            Term::Cast(parts) => {
                let data = self.cx.store().cast(parts).ok_or(CoreError::BadId)?;
                self.erased_position(data.from, next)?;
                self.erased_position(data.to, next)?;
                self.erased_position(data.eq, next)?;
                self.count(data.value, scale, next)
            }
            // A proof: each part is erased (`lang.md` 1.5).
            Term::Ap(parts) => {
                for part in self.cx.store().terms(parts).to_vec() {
                    self.erased_position(part, next)?;
                }
                Ok(Flow::Normal)
            }
            Term::Lam(telescope, body) => {
                self.lam(term, (telescope, body), origin, scale, expected, next)?;
                Ok(Flow::Normal)
            }
            Term::Fix(id) => {
                self.local_function(id, origin, scale, next)?;
                Ok(Flow::Normal)
            }
            Term::Form(id) => {
                self.form(term, id, origin, scale, next)?;
                Ok(Flow::Normal)
            }
        }
    }

    // ---- the built-in forms of memory ----------------------------------------

    /// A built-in form of memory (`lang.md` 2.10): its parts are counted,
    /// a token where a binder held `tracked` would hold it, and the form is
    /// judged where it stands.
    fn form(
        &mut self,
        term: TermId,
        id: FormId,
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<(), CoreError> {
        let form = self.cx.store().form(id).ok_or(CoreError::BadId)?;
        let token = inside(scale, Class::Tracked);
        let before = self.errors.len();
        match form {
            // A literal holds nothing.
            Form::Bytes(_) | Form::Frozen(_) | Form::ConstantRef(_) | Form::ConstantFrozen(_) => {
                return Ok(());
            }
            // The value of a key or of a local constant is chosen in each
            // copy: it is mentioned, and nothing of it runs (`lang.md` 2.15).
            Form::Frame(_) | Form::ValueRef(..) | Form::ValueFrozen(..) | Form::Sized(..) => {
                return self.erased_position(term, rec);
            }
            // The cell of a local is the value of a binding, which
            // [`Walk::binding`] reads; anywhere else what it gives would
            // have no scope to end in.
            Form::Cell(_) => return Err(CoreError::Malformed),
            // An address is a value of the program. A tracked function
            // holds it at `ghost`, and only mentions it.
            Form::Field(at, ..) | Form::Arm(at, ..) => match self.tracked {
                true => self.erased_position(at, rec)?,
                false => {
                    self.count(at, scale, rec)?;
                }
            },
            // The record of a field is computed from the address of the
            // field; the field it names and the proof are only mentioned
            // (`lang.md` 2.10).
            Form::Outer(at, field, proof) => {
                self.erased_position(field, rec)?;
                self.erased_position(proof, rec)?;
                match self.tracked {
                    true => self.erased_position(at, rec)?,
                    false => {
                        self.count(at, scale, rec)?;
                    }
                }
            }
            // A view is the address it views; the access that states what
            // the cell holds is only mentioned (`lang.md` 2.10).
            Form::View(at, access) => {
                self.erased_position(access, rec)?;
                match self.tracked {
                    true => self.erased_position(at, rec)?,
                    false => {
                        self.count(at, scale, rec)?;
                    }
                }
            }
            // An address at the full type is that address; the values of
            // the parameters it leaves out are only mentioned.
            Form::At(at, values) => {
                for value in self.cx.store().terms(values).to_vec() {
                    self.erased_position(value, rec)?;
                }
                match self.tracked {
                    true => self.erased_position(at, rec)?,
                    false => {
                        self.count(at, scale, rec)?;
                    }
                }
            }
            Form::End(frame, access) => {
                self.see_cell(term, origin, Class::One, atomic::FRAME);
                self.no_code_here(origin);
                self.ending = true;
                let counted = self.use_path(frame, token, rec);
                self.ending = false;
                counted?;
                self.count(access, token, rec)?;
            }
            Form::Cut(access) => {
                self.count(access, token, rec)?;
            }
            // The address is where the tag is stored: a value of the
            // program, as the base of a field is.
            Form::Begin(at, access, _) => {
                match self.tracked {
                    true => self.erased_position(at, rec)?,
                    false => {
                        self.count(at, scale, rec)?;
                    }
                }
                self.count(access, token, rec)?;
            }
            // The some-type and the values of its parameters are erased.
            Form::Empty(access, parts) => {
                self.count(access, token, rec)?;
                for part in self.cx.store().terms(parts).to_vec() {
                    self.erased_position(part, rec)?;
                }
            }
            Form::Mend(content, parts) => {
                self.erased_position(content, rec)?;
                for part in self.cx.store().terms(parts).to_vec() {
                    self.count(part, token, rec)?;
                }
            }
        }
        // A part that was refused has no type to judge the form with, and
        // its error is the one to show.
        if self.errors.len() > before {
            return Ok(());
        }
        self.judge(form, origin, rec)
    }

    /// Judges a form where it stands, and keeps what it is refused for.
    fn judge(&mut self, form: Form, origin: Origin, rec: u32) -> Result<(), CoreError> {
        let judged = form_type(self.cx, self.levels, &mut self.locals, form, rec)?;
        if let Err(refused) = judged {
            let at = match origin.is_checker() {
                true => self.standing,
                false => origin,
            };
            self.push_error(UsageError {
                error: refused.error(at),
                kind: None,
            });
        }
        Ok(())
    }

    /// The cell of a local and its end are instructions on the frame. A
    /// tracked function emits no code, so neither stands in one
    /// (`lang.md` 1.2).
    fn no_code_here(&mut self, origin: Origin) {
        if !self.tracked {
            return;
        }
        let at = match origin.is_checker() {
            true => self.standing,
            false => origin,
        };
        self.push_error(UsageError {
            error: CheckError::new(at, CheckCode::ActionNotInCode).note(NO_CODE_HERE),
            kind: None,
        });
    }

    /// The type of the cell a binding makes, when its value is the cell of
    /// a local.
    fn cell_of(&self, value: TermId) -> Result<Option<Form>, CoreError> {
        let Some(Term::Form(id)) = self.cx.store().term(value) else {
            return Ok(None);
        };
        let form = self.cx.store().form(id).ok_or(CoreError::BadId)?;
        Ok(Some(form).filter(|form| matches!(form, Form::Cell(_))))
    }

    /// The value of a binding that is the cell of a local, at the position
    /// the value stands in: its type is an erased position, and the form is
    /// judged there.
    fn cell(
        &mut self,
        value: TermId,
        form: Form,
        position: Class,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        if position == Class::Zero {
            return self.erased_position(value, rec);
        }
        self.see_cell(value, origin, Class::One, atomic::FRAME);
        self.no_code_here(origin);
        if let Form::Cell(ty) = form {
            self.erased_position(ty, rec)?;
        }
        self.judge(form, origin, rec)
    }

    /// A use of what the cell of a local gives: by a field, and of the
    /// frame mark by the end of the cell only (`lang.md` 2.10). Anything
    /// else is LUS4001, reported here, and counted as the use it is.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::forms::frame_mark_ends` checks this again: the frame mark
    /// of a cell is used once, by the end of the cell only (`lang.md` 2.10).
    fn cell_use(&mut self, path: &Path, level: Lvl) {
        let is_cell = self
            .slots
            .get(level.0 as usize)
            .is_some_and(|slot| slot.cell);
        if !is_cell {
            return;
        }
        let fields: Vec<u32> = path.fields.iter().map(|(number, _)| *number).collect();
        let note = match fields.is_empty() {
            true => BY_ITS_FIELDS,
            false if is_frame(&fields) && !self.ending => ENDS_ITS_CELL,
            false => return,
        };
        let names = path.fields.iter().map(|(_, name)| *name).collect();
        let error = CheckError::new(path.origin, CheckCode::Usage)
            .with("path", Datum::Path(self.base_name(path), names))
            .with("mark", Datum::Mark(Mark::Tracked))
            .with("count", Datum::Text(Count::One.text()))
            .note(note);
        self.push_error(UsageError { error, kind: None });
    }

    /// A term at scale `ghost`: nothing is counted, and it is only read for what
    /// may not end, which is LUS5003 (`lang.md` 2.8).
    fn erased_position(&mut self, term: TermId, rec: u32) -> Result<(), CoreError> {
        let at = self.origin_of(term);
        let at = match at.is_checker() {
            true => self.standing,
            false => at,
        };
        self.erased_position_at(term, at, rec)
    }

    /// An erased position that nothing runs.
    fn erased_position_at(
        &mut self,
        term: TermId,
        fallback: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        self.position_at(term, fallback, Reads::Erased, rec)
    }

    /// The same, with the place to point at when the loop inside has none of
    /// its own. The declared type of a binding is written again by the
    /// checker, so nothing in it stands anywhere a reader could look; the
    /// error then points at the binding that holds it.
    ///
    /// Three walks read the term: what may not end, the facts a lambda
    /// captures, and a call that is no term. Each one runs only where
    /// [`Walk::inside`] says the term holds a node it stops at.
    fn position_at(
        &mut self,
        term: TermId,
        fallback: Origin,
        reads: Reads,
        rec: u32,
    ) -> Result<(), CoreError> {
        let inside = self.inside(term, rec)?;
        let found = match inside.endless {
            true => {
                erased_may_not_end_at(self.cx.store(), self.cx.signature(), self.info, term, rec)?
            }
            false => None,
        };
        if let Some(origin) = found {
            let at = match origin.is_checker() {
                true => fallback,
                false => origin,
            };
            self.push_error(UsageError {
                error: CheckError::new(at, CheckCode::MayNotEndInErasedPosition),
                kind: None,
            });
        }
        // An erased lambda captures no fact that is not objective either
        // (`lang.md` 2.5).
        if inside.lambda {
            self.facts_in(term, rec)?;
        }
        // A call that is no term stands in code only (rule 6 of `lang.md`
        // 1.3). What the checker computes is code it runs, so such a call
        // stands there (`lang.md` 2.15).
        if reads == Reads::Computed {
            return Ok(());
        }
        // Every part of the term was read by [`Walk::inside`] above.
        let known = &self.inside;
        let quiet = |part: TermId| known.get(&part).is_some_and(|found| !found.call);
        let found = match inside.call {
            true => call_in_erased_past(self.cx, &self.locals, term, rec, &quiet)?,
            false => None,
        };
        if let Some(found) = found {
            let at = match found.origin.is_checker() {
                true => fallback,
                false => found.origin,
            };
            let mut error = CheckError::new(at, CheckCode::ActionNotInCode);
            if let Some(id) = found.callee {
                error = error.with(DEFINITION, Datum::Global(id));
            }
            self.push_error(UsageError {
                error: error.note(CODE_ONLY),
                kind: None,
            });
        }
        Ok(())
    }

    /// What `term` holds anywhere inside it, reached through its children
    /// and the goal and hypotheses of each decided hole: a superset of what
    /// each walk of [`Walk::position_at`] reads. None of the three reads the
    /// scope to decide whether a node is one it stops at, so the answer is
    /// the same under any binders.
    ///
    /// # Cost
    ///
    /// Reads each node once for the whole walk, and keeps the answer in
    /// `inside`: a type that many erased positions restate, or that stands
    /// in erased positions nested in one another, is read once. At each
    /// node it asks [`may_be_no_term_at`] and [`erased_walk_stops_at`].
    fn inside(&mut self, term: TermId, rec: u32) -> Result<Inside, CoreError> {
        if let Some(found) = self.inside.get(&term) {
            return Ok(*found);
        }
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let store = self.cx.store();
        let node = store.term(term).ok_or(CoreError::BadId)?;
        let mut found = Inside {
            lambda: matches!(node, Term::Lam(..) | Term::Fix(_)),
            call: may_be_no_term_at(self.cx, node, rec)?,
            endless: erased_walk_stops_at(store, self.cx.signature(), self.info, node)?,
        };
        for child in children(store, self.cx.signature(), node)?.iter() {
            found = found.join(self.inside(child.term, next)?);
        }
        if let Term::Decided(id) = node {
            let data = self.cx.store().decided(id).ok_or(CoreError::BadId)?;
            let hypotheses = self.cx.store().terms(data.hypotheses).to_vec();
            for part in std::iter::once(data.goal).chain(hypotheses) {
                found = found.join(self.inside(part, next)?);
            }
        }
        self.inside.insert(term, found);
        Ok(found)
    }

    /// The term a `constant` computes, counted as code: the checker runs it,
    /// and tokens move and are counted there as anywhere (`lang.md` 2.15),
    /// so a token it makes and leaves, a `Heap` of the checker's memory not
    /// given back, is the error of `lang.md` 1.1 at its binding. It is
    /// closed, so what it mentions of the scope is only mentioned. Nothing
    /// of it is compiled, so nothing in it is chosen at compile time.
    fn computed(&mut self, written: TermId, rec: u32) -> Result<(), CoreError> {
        let here = self.slots.len();
        let saved = self.take_trees(here);
        self.apart.push(saved);
        let outside = std::mem::replace(&mut self.checker, true);
        let counted = self.count(written, Class::One, rec);
        self.checker = outside;
        let saved = self.apart.pop().ok_or(CoreError::BadId)?;
        self.put_trees(saved);
        counted.map(|_| ())
    }

    // ---- paths -------------------------------------------------------------

    /// The path a term is, or nothing when it is not one.
    fn read_path(&self, term: TermId, rec: u32) -> Result<Option<Path>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
        let origin = self.origin_of(term);
        match node {
            Term::Var(ix) => {
                let level = Lvl::of_index(self.locals.depth(), ix).ok_or(CoreError::BadId)?;
                Ok(Some(Path {
                    base: Base::Var(level),
                    base_origin: origin,
                    origin,
                    fields: Vec::new(),
                }))
            }
            Term::Global(id, ..) => Ok(Some(Path {
                base: Base::Global(id),
                base_origin: origin,
                origin,
                fields: Vec::new(),
            })),
            Term::Proj(base, field, name) => {
                let Some(mut path) = self.read_path(base, next)? else {
                    return Ok(None);
                };
                path.fields.push((field, name));
                path.origin = origin;
                Ok(Some(path))
            }
            _ => Ok(None),
        }
    }

    /// Counts one use of a path. A `Proj` whose base is not a path only stands
    /// in an erased position, so at runtime it is a term that cannot be.
    fn use_path(&mut self, term: TermId, scale: Class, rec: u32) -> Result<(), CoreError> {
        let Some(path) = self.read_path(term, rec)? else {
            return Err(CoreError::Malformed);
        };
        self.add_use(&path, scale, rec)
    }

    /// Adds one use at `scale` at the node of the tree the path names. A
    /// path held `tracked` that stands where a value runs is refused there:
    /// a token has no bytes (rule 1 of `lang.md` 1.3). The one mistake is
    /// reported once, and the use counts as the one use of the token.
    fn add_use(&mut self, path: &Path, scale: Class, rec: u32) -> Result<(), CoreError> {
        match path.base {
            Base::Global(id) => {
                self.mention(id, scale, path.base_origin);
                Ok(())
            }
            Base::Var(level) => {
                self.cell_use(path, level);
                if scale == Class::One && self.is_token(path, level, rec)? {
                    let names = path.fields.iter().map(|(_, name)| *name).collect();
                    let error = CheckError::new(path.origin, CheckCode::Usage)
                        .with("path", Datum::Path(self.base_name(path), names))
                        .with("mark", Datum::Mark(Mark::Tracked))
                        .with("count", Datum::Text(Count::One.text()))
                        .note(NOT_IN_PROGRAM);
                    self.push_error(UsageError {
                        error,
                        kind: Some(ErasedKind::ErasedPath),
                    });
                }
                // A path the checker wrote, as the token a call found, is
                // used where the nearest place of the source stands.
                let at = match path.origin.is_checker() {
                    true => self.standing,
                    false => path.origin,
                };
                let uses = Uses::once(Count::of(scale), at, &[]);
                let fields: Vec<u32> = path.fields.iter().map(|(number, _)| *number).collect();
                match self.slots.get_mut(level.0 as usize) {
                    Some(slot) => slot.tree.add_at(&fields, &uses, rec),
                    None => Err(CoreError::BadId),
                }
            }
        }
    }

    /// Whether a path on a variable is held `tracked`. Only a path through
    /// a field has to be read against the types on its way.
    fn is_token(&mut self, path: &Path, level: Lvl, rec: u32) -> Result<bool, CoreError> {
        let class = self
            .slots
            .get(level.0 as usize)
            .map(|slot| slot.class)
            .ok_or(CoreError::BadId)?;
        if path.fields.is_empty() || class == Class::Zero {
            return Ok(class == Class::Tracked);
        }
        Ok(self.path_class(path, rec)? == Class::Tracked)
    }

    /// The class a path is held at: the class its base is held at, then the
    /// table of `lang.md` 2.4 at every field on the way, each at the
    /// instance the path reaches it at. A top-level name is unrestricted
    /// (`lang.md` 2.2).
    fn path_class(&mut self, path: &Path, rec: u32) -> Result<Class, CoreError> {
        let (mut class, mut value, mut ty) = match path.base {
            Base::Var(level) => {
                let class = self
                    .slots
                    .get(level.0 as usize)
                    .map(|slot| slot.class)
                    .ok_or(CoreError::BadId)?;
                let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
                (class, Value::var(level), ty)
            }
            Base::Global(id) => {
                let declared = self.cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
                let ty = eval_at(self.cx, &Env::empty(), declared, rec)?;
                let head = crate::make::add_global(self.cx, id, Origin::CHECKER);
                let value = eval_at(self.cx, &Env::empty(), head, rec)?;
                (Class::Many, value, ty)
            }
        };
        for (field, name) in &path.fields {
            let (written, field_ty) = field_type_at(self.cx, &value, &ty, *field, rec)?;
            class = held_at(self.cx, &self.locals, class, written, &field_ty)?;
            value = project_at(self.cx, value, *field, *name, rec)?;
            ty = field_ty;
        }
        Ok(class)
    }

    /// The name of the base of a path, for what an error shows.
    fn base_name(&self, path: &Path) -> Name {
        match path.base {
            Base::Var(level) => self
                .slots
                .get(level.0 as usize)
                .map(|slot| slot.name)
                .unwrap_or(Name(0)),
            Base::Global(id) => self
                .cx
                .signature()
                .global(id)
                .map(|decl| decl.name)
                .unwrap_or(Name(0)),
        }
    }

    /// A mention of a top-level name. Nothing is counted; a definition the
    /// checker has already found to be erased is an `ErasedDefinition`, in a
    /// position that runs and in one that is tracked (`lang.md` 1.2).
    fn mention(&mut self, id: GlobalId, scale: Class, origin: Origin) {
        if scale == Class::Zero || !erased_global(self.info, id) {
            return;
        }
        self.push_error(UsageError {
            error: CheckError::new(origin, CheckCode::ErasedDefinitionAtRuntime)
                .with(DEFINITION, Datum::Global(id)),
            kind: Some(ErasedKind::ErasedDefinition),
        });
    }

    /// A `ghost function` that stands as a value in a runtime position: it has
    /// no address, which is LUS4002 (`lang.md` 2.2). An erased one is already
    /// that error through [`Walk::mention`]. A call of one is no value, and
    /// [`Walk::app`] does not come here for its callee. A definition that may
    /// not end runs whatever its type says (`lang.md` 1.2, 2.8), so it has
    /// code and an address.
    fn no_address(&mut self, id: GlobalId, scale: Class, origin: Origin) -> Result<(), CoreError> {
        if scale == Class::Zero
            || erased_global(self.info, id)
            || global_may_not_end(self.info, id)
            || !is_zero_function(self.cx, id)?
        {
            return Ok(());
        }
        self.push_error(UsageError {
            error: CheckError::new(origin, CheckCode::ErasedDefinitionAtRuntime)
                .with(DEFINITION, Datum::Global(id))
                .note(NO_ADDRESS),
            kind: Some(ErasedKind::ErasedDefinition),
        });
        Ok(())
    }

    // ---- calls, tuples -----------------------------------------------------

    /// A call. The callee stands at the scale of the call, and argument `i` at
    /// that scale times the class of binder `i` of the callee's type, with
    /// the telescope opened on the arguments (`lang.md` 1.3, rule 2). A
    /// `loop` is a `Fix` applied where it is written, so its first values are
    /// the arguments of such a call (`lang.md` 2.14).
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::action::calls_tracked`, a call of a tracked function counts
    /// its tokens (rule 6 of `lang.md` 1.3).
    fn app(
        &mut self,
        term: TermId,
        (fun, args): (TermId, Range<TermId>),
        scale: Class,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        let args = self.cx.store().terms(args).to_vec();
        // A decided hole stands under the variables in scope, and its goal
        // is a type: what it is given is mentioned and never used, whatever
        // the class of the variable (`lang.md` 1.1 and 1.3). So a binder
        // used once that only a hole mentions is not used.
        if matches!(self.cx.store().term(fun), Some(Term::Decided(_))) {
            for arg in args {
                self.count(arg, Class::Zero, rec)?;
            }
            return Ok(Flow::Normal);
        }
        // A top-level callee is a call and no value: a `ghost function` may be
        // called where its sizes allow it (`lang.md` 2.2).
        match self.cx.store().term(fun).ok_or(CoreError::BadId)? {
            Term::Global(id, ..) => {
                let origin = self.origin_of(fun);
                self.mention(id, scale, origin);
                self.runs_in_no_code(id, origin)?;
            }
            // A value of a tracked function type is a move of tokens, and
            // nothing of it is in the program: a call through it, from code
            // that runs or from a tracked function, only mentions it
            // (`lang.md` 2.5).
            _ if self.moves_tokens(fun, rec)? => {
                self.count(fun, Class::Zero, rec)?;
            }
            _ => {
                self.count(fun, scale, rec)?;
            }
        }
        // A call with no argument has no binder to read: a function of no
        // parameter, or the name of a loop of no state, which stands for
        // its result.
        if args.is_empty() {
            let typed = self.typed_without_arguments(fun, rec)?;
            let typed = typed.map(|(kind, result)| (kind, &[][..], result));
            self.see_call(term, fun, typed, rec)?;
            return Ok(Flow::Normal);
        }
        let builds = matches!(self.cx.store().term(fun), Some(Term::Ctor(..)));
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, fun, rec)?;
        let env = *self.locals.env();
        let mut values = Vec::with_capacity(args.len());
        for arg in &args {
            values.push(eval_at(self.cx, &env, *arg, rec)?);
        }
        // The type was found under the binders this walk stands in, so the
        // force inside it counts from here and is not a walk of its own.
        let Value::Pi(closure, kind) = force_at(self.cx, ty, rec)? else {
            return Err(CoreError::Malformed);
        };
        let opened = open_telescope(self.cx, &closure, &values, rec)?;
        if opened.len() != args.len() {
            return Err(CoreError::Arity);
        }
        // A read or a write gives what its access and its proof of `Full`
        // say of the cell, so each is a value of the type its binder asks:
        // an access of another content, or a `Full` of another, is no
        // argument of it (`lang.md` 2.10). The list of the cells is given
        // as the content it is, which no conversion makes an `Array`, so it
        // is not compared.
        if self.reads_or_writes(fun) {
            for (arg, binder) in args.iter().zip(&opened) {
                if !self.access_or_full(&binder.ty, rec)? {
                    continue;
                }
                if !typed_against(
                    self.cx,
                    self.levels,
                    &mut self.locals,
                    *arg,
                    &binder.ty,
                    rec,
                )? {
                    return Err(CoreError::Malformed);
                }
            }
        }
        // An argument for a binder the type of the callee calls through
        // stands in that type: a call through it is a term there, so it
        // holds no action, no function value that is not known, and nothing
        // that may not end (rule 6 of `lang.md` 1.3).
        if !builds && kind == PiClass::Computed {
            let called = super::action::called_through(self.cx, closure.telescope, closure.body)?;
            for ((arg, value), (binder, place)) in
                args.iter().zip(&values).zip(opened.iter().zip(0usize..))
            {
                if !called.get(place).copied().unwrap_or(false) || binder.key {
                    continue;
                }
                let declared = class_at(self.cx, &self.locals, binder.written, &binder.ty)?;
                if !declared.in_program() {
                    continue;
                }
                if crate::eval::code_of(self.cx, value)? == crate::eval::Code::Closed {
                    self.erased_position(*arg, rec)?;
                    continue;
                }
                let at = self.origin_of(*arg);
                let at = match at.is_checker() {
                    true => self.standing,
                    false => at,
                };
                let error = CheckError::new(at, CheckCode::ActionNotInCode)
                    .with(BINDER, Datum::Name(binder.name))
                    .note(CALLED_IN_A_TYPE);
                self.push_error(UsageError { error, kind: None });
            }
        }
        // A key is a closed value inside the body, and a call through it a
        // term: what it is given holds no action its type does not show
        // (rule 6 of `lang.md` 1.3, 2.15).
        if !builds && kind == PiClass::Computed && scale != Class::Zero {
            for ((arg, value), binder) in args.iter().zip(&values).zip(&opened) {
                if !binder.key || !crate::eval::hides_action(self.cx, value, &binder.ty)? {
                    continue;
                }
                let at = self.origin_of(*arg);
                let at = match at.is_checker() {
                    true => self.standing,
                    false => at,
                };
                let error = CheckError::new(at, CheckCode::ActionNotInCode)
                    .with(KEY, Datum::Name(binder.name))
                    .note(KEY_HOLDS_NO_ACTION);
                self.push_error(UsageError { error, kind: None });
            }
        }
        for (arg, binder) in args.iter().zip(&opened) {
            // A key of a call that runs is the instance the callee is built
            // for: a record that holds a definition that may not end is given
            // there, and runs where the callee projects it. A constructor
            // holds what it is given, a parameter of its type included
            // (`lang.md` 2.8).
            if let Some(Term::Global(id, ..)) = self.cx.store().term(*arg) {
                let holds = holds_may_not_end(self.info, id);
                let endless = holds || global_may_not_end(self.info, id);
                if (builds && endless) || (binder.key && scale != Class::Zero && holds) {
                    continue;
                }
            }
            let position = match builds {
                true => self.field_position(scale, binder.written, &binder.ty)?,
                false => {
                    let declared = class_at(self.cx, &self.locals, binder.written, &binder.ty)?;
                    // A tracked function holds its binders as a value held
                    // `tracked` holds its fields, and so does a tracked
                    // function that calls any other (`lang.md` 1.2).
                    let held = match kind == PiClass::Tracked || self.tracked {
                        true => held_in(Class::Tracked, declared),
                        false => declared,
                    };
                    inside(scale, held)
                }
            };
            self.count_as(*arg, position, &binder.ty, rec)?;
        }
        if !builds && self.watches() {
            let result = close_body(self.cx, &closure, &values, rec)?;
            self.see_call(term, fun, Some((kind, &opened, result)), rec)?;
        }
        Ok(Flow::Normal)
    }

    /// The kind and the result of a callee called with no argument, for the
    /// rule of an atomic invariant (`lang.md` 4.8). A value of a function
    /// type of no binder waits for its `()` (`lang.md` 2.3), so the call
    /// runs what its type says, as a call with arguments does. Inside its
    /// own body, the name of a loop of no state or of a local function of
    /// no binder stands for its result and has no function type: it gives
    /// `None`.
    fn typed_without_arguments(
        &mut self,
        fun: TermId,
        rec: u32,
    ) -> Result<Option<(PiClass, Value<'r>)>, CoreError> {
        let head = self.cx.store().term(fun).ok_or(CoreError::BadId)?;
        if !self.watches() || matches!(head, Term::Fix(_) | Term::Ctor(..) | Term::TypeCon(..)) {
            return Ok(None);
        }
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, fun, rec)?;
        let Value::Pi(closure, kind) = force_at(self.cx, ty, rec)? else {
            return Ok(None);
        };
        Ok(Some((kind, close_body(self.cx, &closure, &[], rec)?)))
    }

    /// Whether the rule of an atomic invariant reads anything where the
    /// walk stands (`lang.md` 4.8): the library declares `Opened`, and the
    /// function runs.
    fn watches(&self) -> bool {
        !self.tracked
            && self
                .cx
                .signature()
                .builtins()
                .global(Known::InvariantOpened)
                .is_some()
    }

    /// Writes down a read or a write of a cell, or an instruction on the
    /// frame of a local cell, for the rule of an atomic invariant (`lang.md`
    /// 4.8). A cell of tokens has no bytes, so nothing runs on it.
    fn see_cell(&mut self, term: TermId, origin: Origin, scale: Class, what: &'static str) {
        if !self.watches() || matches!(scale, Class::Zero | Class::Tracked) {
            return;
        }
        let origin = match origin.is_checker() {
            true => self.standing,
            false => origin,
        };
        self.seen.cells.insert(term, (origin, what));
    }

    /// Writes down a call for the rule of an atomic invariant (`lang.md`
    /// 4.8): what it is at runtime, the `Opened` its binders take, and the
    /// `Opened` its result gives. `typed` is the kind of the callee, its
    /// binders and its result, for a call with arguments.
    fn see_call(
        &mut self,
        term: TermId,
        fun: TermId,
        typed: Option<(PiClass, &[OpenBinder<'r>], Value<'r>)>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if !self.watches() {
            return Ok(());
        }
        let kind = typed.as_ref().map(|(kind, _, _)| *kind);
        let Some(runs) = self.runs(fun, kind)? else {
            return Ok(());
        };
        let mut takes = Vec::new();
        let mut gives = Vec::new();
        if let Some((_, binders, result)) = typed {
            let depth = self.locals.depth();
            for binder in binders {
                if is_opened(self.cx, &binder.ty, rec)? {
                    takes.push((binder.ty, depth));
                }
            }
            gives = self.opened_in(&result, rec)?;
        }
        self.seen.any = self.seen.any || !takes.is_empty() || !gives.is_empty();
        let origin = self.origin_of(term);
        let origin = match origin.is_checker() {
            true => self.standing,
            false => origin,
        };
        // An instruction over a sequential cell names its cell by its first
        // argument, `at` (`lang.md` 4.10).
        let builtins = *self.cx.signature().builtins();
        let sequential = match self.cx.store().term(fun) {
            Some(Term::Global(id, ..))
                if builtins
                    .globals(Known::SEQUENTIAL_INSTRUCTIONS)
                    .contains(&Some(id)) =>
            {
                match self.cx.store().term(term) {
                    Some(Term::App(_, args)) => {
                        let first = self.cx.store().terms(args).first().copied();
                        let env = *self.locals.env();
                        match first {
                            Some(at) => {
                                Some((eval_at(self.cx, &env, at, rec)?, self.locals.depth()))
                            }
                            None => None,
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        let call = Call {
            origin,
            runs,
            takes,
            gives,
            sequential,
        };
        self.seen.calls.insert(term, call);
        Ok(())
    }

    /// What a call is at runtime, for the rule of an atomic invariant
    /// (`lang.md` 4.8). Nothing for a loop, which is a `Fix` applied where
    /// it is written and is no call.
    fn runs(&mut self, fun: TermId, kind: Option<PiClass>) -> Result<Option<Runs>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let silent = matches!(kind, Some(PiClass::Tracked | PiClass::Zero));
        Ok(Some(
            match self.cx.store().term(fun).ok_or(CoreError::BadId)? {
                Term::Fix(_) => return Ok(None),
                Term::Ctor(..) | Term::TypeCon(..) => Runs::Nothing,
                Term::Global(id, ..)
                    if builtins.globals(Known::INSTRUCTIONS).contains(&Some(id))
                        || builtins
                            .globals(Known::SEQUENTIAL_INSTRUCTIONS)
                            .contains(&Some(id)) =>
                {
                    Runs::Instruction
                }
                // `resolve` runs and compiles to nothing.
                Term::Global(id, ..) if builtins.global(Known::ProphecyResolve) == Some(id) => {
                    Runs::Nothing
                }
                // A function with no code is no instruction; one that may
                // not end runs whatever its type says (`lang.md` 1.2).
                Term::Global(id, ..) => {
                    let no_code = erased_global(self.info, id)
                        || (!global_may_not_end(self.info, id) && is_zero_function(self.cx, id)?);
                    match no_code {
                        true => Runs::Nothing,
                        false => Runs::Call,
                    }
                }
                _ if silent => Runs::Nothing,
                // With no argument and no function type, the name of a loop
                // or of a local function is a jump to it; any other name
                // stands for a value.
                Term::Var(ix) if kind.is_none() => {
                    let code = (self.slots.len().checked_sub(ix.0 as usize + 1))
                        .and_then(|level| self.slots.get(level))
                        .is_some_and(|slot| slot.code);
                    match code {
                        true => Runs::Call,
                        false => Runs::Nothing,
                    }
                }
                _ => Runs::Call,
            },
        ))
    }

    /// The type of each `Opened` of an `.Atomic` or a `.Sequential`
    /// invariant that a result gives: the result itself, or a field of the
    /// tuple it is (`lang.md` 4.8).
    fn opened_in(&mut self, result: &Value<'r>, rec: u32) -> Result<Vec<Value<'r>>, CoreError> {
        if is_opened(self.cx, result, rec)? {
            return Ok(vec![*result]);
        }
        let Value::TupleTy(closure, _) = force_at(self.cx, *result, rec)? else {
            return Ok(Vec::new());
        };
        // The fields stand for themselves: a later field is read under
        // variables that nothing else names.
        let width = self.cx.store().telescope_len(closure.telescope);
        let depth = self.locals.depth().0;
        let fields: Vec<Value> = (0..width)
            .map(|at| Value::var(Lvl(depth.saturating_add(at))))
            .collect();
        let mut gives = Vec::new();
        for binder in open_telescope(self.cx, &closure, &fields, rec)? {
            if is_opened(self.cx, &binder.ty, rec)? {
                gives.push(binder.ty);
            }
        }
        Ok(gives)
    }

    /// Writes down a function that runs, with the `Opened` that its binders
    /// from `here` on bring in, and whether its result, when the walk knows
    /// it, gives one (`lang.md` 4.8). `origin` is where the function stands.
    fn see_function(
        &mut self,
        at: FunctionAt,
        here: usize,
        (result, origin): (Option<&Value<'r>>, Origin),
        rec: u32,
    ) -> Result<(), CoreError> {
        if !self.watches() {
            return Ok(());
        }
        let mut binders = Vec::new();
        for at in here..self.locals.len() {
            let Some(ty) = self.locals.ty(Lvl(count(at))).cloned() else {
                continue;
            };
            if is_opened(self.cx, &ty, rec)? {
                let origin = self.slots.get(at).map(|slot| slot.origin);
                binders.push(Binder {
                    ty,
                    origin: origin.unwrap_or(self.standing),
                });
            }
        }
        let gives = match result {
            Some(result) if !self.opened_in(result, rec)?.is_empty() => {
                Some(match origin.is_checker() {
                    true => self.standing,
                    false => origin,
                })
            }
            _ => None,
        };
        self.seen.any = self.seen.any || !binders.is_empty() || gives.is_some();
        self.seen.functions.insert(at, Function { binders, gives });
        Ok(())
    }

    /// Whether a type is an `Access` or a `Full`: what a read or a write is
    /// given of the cell.
    fn access_or_full(&self, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
        let builtins = self.cx.signature().builtins();
        Ok(match force_at(self.cx, *ty, rec)? {
            Value::Rigid(Head::Global(id, ..), _) => {
                builtins.global(Known::MemoryAccess) == Some(id)
            }
            Value::TypeCon(id, ..) => builtins.type_con(Known::PreludeFull) == Some(id),
            _ => false,
        })
    }

    /// Whether a callee is one of the functions of a read or a write of
    /// `memory.lus`, or `forget`, which a write over a content of class `free`
    /// is made of with `write` (`lang.md` 2.10).
    fn reads_or_writes(&self, fun: TermId) -> bool {
        let Some(Term::Global(id, ..)) = self.cx.store().term(fun) else {
            return false;
        };
        let builtins = self.cx.signature().builtins();
        [
            builtins.global(Known::MemoryRead),
            builtins.global(Known::MemoryMoveOut),
            builtins.global(Known::MemoryWrite),
            builtins.global(Known::MemoryForget),
            builtins.global(Known::MemoryReadAt),
            builtins.global(Known::MemoryMoveOutAt),
            builtins.global(Known::MemoryWriteAt),
        ]
        .contains(&Some(id))
    }

    /// Whether a value is a call of a tracked function, whose result is held
    /// as a value held `tracked` is (`lang.md` 1.2).
    fn gives_of_a_tracked_call(&mut self, value: TermId, rec: u32) -> Result<bool, CoreError> {
        match self.cx.store().term(value).ok_or(CoreError::BadId)? {
            Term::App(fun, _) => self.moves_tokens(fun, rec),
            _ => Ok(false),
        }
    }

    /// Whether a callee is a value of a tracked function type.
    fn moves_tokens(&mut self, fun: TermId, rec: u32) -> Result<bool, CoreError> {
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, fun, rec)?;
        Ok(matches!(
            force_at(self.cx, ty, rec)?,
            Value::Pi(_, PiClass::Tracked)
        ))
    }

    /// A call, in a tracked function, of an action that runs: nothing would
    /// run it, since a tracked function emits no code (`lang.md` 1.2). A
    /// call of a tracked function is nothing at runtime, and a call that is
    /// a term is only mentioned there.
    fn runs_in_no_code(&mut self, id: GlobalId, origin: Origin) -> Result<(), CoreError> {
        if !self.tracked || !self.cx.signature().is_action(id) {
            return Ok(());
        }
        let ty = self.cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
        let ty = eval_at(self.cx, &Env::empty(), ty, 0)?;
        if matches!(force_at(self.cx, ty, 0)?, Value::Pi(_, PiClass::Tracked)) {
            return Ok(());
        }
        self.push_error(UsageError {
            error: CheckError::new(origin, CheckCode::ActionNotInCode)
                .with(DEFINITION, Datum::Global(id))
                .note(NO_CODE_HERE),
            kind: None,
        });
        Ok(())
    }

    /// The position of an argument of a constructor or of a field of a
    /// tuple value: the class the field is held at where the value is built
    /// (`lang.md` 2.4). A value built in a tracked position is held
    /// `tracked`; anywhere else the field stands at its own class, as many
    /// times as the value is copied.
    fn field_position(
        &mut self,
        scale: Class,
        written: Written,
        ty: &Value<'r>,
    ) -> Result<Class, CoreError> {
        match scale {
            Class::Tracked => held_at(self.cx, &self.locals, Class::Tracked, written, ty),
            _ => {
                let class = class_at(self.cx, &self.locals, written, ty)?;
                Ok(class_times(scale, class))
            }
        }
    }

    /// A tuple value: its type term is a type, and field `i` stands at the
    /// class it is held at where the tuple is built, at the values the
    /// fields before it are given. The tuple a function ends in is its
    /// result, which leaves the function: a field of it in the program
    /// counts once, as the result does, and the caller holds it at its class
    /// (`lang.md` 1.2).
    fn tuple(
        &mut self,
        ty: TermId,
        fields: Range<TermId>,
        (scale, tail): (Class, Tail),
        rec: u32,
    ) -> Result<(), CoreError> {
        // The tuple a function ends in has its result type, which was read
        // where it is declared when `result_read` says so.
        if tail == Tail::Inside || !self.result_read {
            self.erased_position(ty, rec)?;
        }
        let env = *self.locals.env();
        let value = eval_at(self.cx, &env, ty, rec)?;
        let Value::TupleTy(closure, _) = force_at(self.cx, value, rec)? else {
            return Err(CoreError::Malformed);
        };
        let result = tail == Tail::Result;
        let written = self.cx.store().terms(fields).to_vec();
        if self.cx.store().telescope_len(closure.telescope) as usize != written.len() {
            return Err(CoreError::Malformed);
        }
        let mut values = Vec::with_capacity(written.len());
        for field in &written {
            values.push(eval_at(self.cx, &env, *field, rec)?);
        }
        let opened = open_telescope(self.cx, &closure, &values, rec)?;
        for (field, binder) in written.iter().zip(&opened) {
            let position = match self.field_position(scale, binder.written, &binder.ty)? {
                Class::Many if result => scale,
                position => position,
            };
            self.count_as(*field, position, &binder.ty, rec)?;
        }
        Ok(())
    }

    // ---- places ------------------------------------------------------------

    // ---- bindings ----------------------------------------------------------

    /// A `Let`: the binding is held at the class its type and its mark give
    /// (`lang.md` 1.2), and one used once that the body does not use is the
    /// error of `lang.md` 1.1 at the binding.
    ///
    /// Its value runs once where it is written and is counted once, or not at
    /// all when the binding is of class `ghost` (`lang.md` 2.7). The value of a
    /// binding held `tracked` stands in a tracked position: a value built
    /// there holds its fields as the binding does. A path does not
    /// run but flows into the binder, and is counted at its class by the
    /// tables of `lang.md` 1.1, so that `y: u64 = z` with `z: linear u64` is two
    /// uses of `z` when `y` is copied (`lang.md` 2.7). A lambda or a local
    /// function captures nothing at runtime (LUS4004), so it is counted once
    /// like any other value.
    ///
    /// A value that may not end runs whatever the class (`lang.md` 2.8) and
    /// is counted once then too. When the binding is written `ghost` and the
    /// class of its type is `linear` or `tracked`, the value used once that the
    /// value returns is dropped, which is the error of `lang.md` 1.1 at the
    /// binding (`lang.md` 2.7).
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::held::bindings_of_main` checks this again: the tokens main
    /// holds from its first statement (`lang.md` 4.2).
    /// `lus_kernel::typing::binding_scale` checks this again: the scale a
    /// binding's value is counted at (`lang.md` 2.7).
    /// `lus_kernel::typing::binding_scale_in` checks this again: the scale a
    /// binding's value is counted at, in a tracked position (`lang.md` 2.7).
    fn binding(
        &mut self,
        id: LetId,
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        let tail = std::mem::take(&mut self.tail);
        let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
        self.erased_position_at(data.ty, origin, rec)?;
        let env = *self.locals.env();
        let ty = eval_at(self.cx, &env, data.ty, rec)?;
        let class = self.held(data.written, &ty)?;
        // The result of a tracked function is held as a value held `tracked`
        // is: a field of it declared `free` is held at `ghost` (`lang.md` 1.2).
        let tracked_call = self.gives_of_a_tracked_call(data.value, rec)?;
        let class = match tracked_call {
            true => held_in(Class::Tracked, class),
            false => class,
        };
        // A value that is a call that is no term gives a new value: the
        // binding has no definition (rule 6 of `lang.md` 1.3).
        let new = binds_a_new_value(self.cx, &self.locals, data.value, rec)?;
        let value = match new {
            true => None,
            false => Some(eval_at(self.cx, &env, data.value, rec)?),
        };

        // Only what runs counts: a loop in an erased position of the value is
        // LUS5003, found when the value is counted, and no reason to run it.
        let runs_erased = class == Class::Zero
            && runtime_may_not_end_at(
                self.cx.store(),
                self.cx.signature(),
                self.info,
                data.value,
                rec,
            )?
            .is_some();
        let dropped = match runs_erased {
            true => Some(class_at(self.cx, &self.locals, Written::None, &ty)?)
                .filter(|declared| declared.used_once()),
            false => None,
        };
        let flows = self.flows_into_binder(data.value, rec)?;
        let (at, kept) = match (runs_erased, flows) {
            (true, _) => (Class::One, Class::One),
            (false, true) => (class, class),
            // A call that is no term stands in code whatever the class of
            // what it gives: the call is counted where a statement is, and
            // only its result is held at the class of the binding. Written
            // `ghost`, the binding is an erased position, and the call is
            // refused there.
            (false, false) if new && data.written == Written::None => match self.tracked {
                true => (Class::Tracked, class),
                false => (Class::One, class),
            },
            // A call of a tracked function moves the tokens it is given,
            // whatever the class its result is held at.
            (false, false) if tracked_call && data.written == Written::None => {
                (Class::Tracked, class)
            }
            (false, false) => match class {
                Class::Zero | Class::Tracked => (class, class),
                Class::One | Class::Many => (Class::One, class),
            },
        };

        // A function written as the value reports what it chooses at its
        // own binders, and its type is that function's type.
        let function = matches!(
            self.cx.store().term(data.value),
            Some(Term::Lam(..) | Term::Fix(..))
        );
        if class.in_program() && !function {
            self.not_in_program(&ty, data.ty, origin, rec)?;
        }
        let here = self.locals.len();
        let declared = ty;
        let binder = (class, data.name, origin);
        match value {
            Some(value) => self.push_binding((ty, value), binder),
            None => self.push_binder(ty, binder),
        };
        let cell = self.cell_of(data.value)?;
        if let Some(slot) = self.slots.last_mut() {
            slot.cell = cell.is_some();
        }
        // The `Mask` and the `Blocking` of the first thread are bound
        // around the body of `main` and nowhere else (`lang.md` 4.2, 4.8).
        let first_root = self.cx.signature().builtins().first_root();
        let first_blocking = self.cx.signature().builtins().first_blocking();
        // The access to each cell of static memory and the `Device` of each
        // declared value are bound there too (`lang.md` 4.2).
        let signature = self.cx.signature();
        let binds_root = matches!(
            self.cx.store().term(data.value),
            Some(Term::Global(global, ..))
                if Some(global) == first_root
                    || Some(global) == first_blocking
                    || signature.static_of_access(global).is_some()
                    || signature.value_of_device(global).is_some()
        );
        let outside = self.in_main;
        self.in_main = outside || binds_root;
        self.tail = tail;
        let flow = self.count(data.body, scale, rec)?;
        // A binding the rest of the block never reaches is dropped in a body
        // control never gets past, which `lang.md` 2.6 excuses.
        self.check_binder(here, class, (flow, data.body), rec)?;
        self.in_main = outside;
        self.shrink(here);

        set_let_mark(self.info, id, mark_of(kept));
        match cell {
            Some(form) => self.cell(data.value, form, inside(scale, at), origin, rec)?,
            None => {
                self.count_as(data.value, inside(scale, at), &declared, rec)?;
            }
        }
        if let Some(dropped) = dropped {
            self.push_error(UsageError {
                error: CheckError::new(origin, CheckCode::Usage)
                    .with("path", Datum::Path(data.name, Vec::new()))
                    .with("mark", Datum::Mark(mark_of(dropped)))
                    .with("count", Datum::Text(Count::Zero.text())),
                kind: None,
            });
        }
        Ok(flow)
    }

    /// Whether the value of a binding flows into its binder rather than runs
    /// where it is written: a path.
    fn flows_into_binder(&self, value: TermId, rec: u32) -> Result<bool, CoreError> {
        let node = self.cx.store().term(value).ok_or(CoreError::BadId)?;
        match node {
            Term::Var(_) | Term::Global(..) | Term::Proj(_, _, _) => {
                Ok(self.read_path(value, rec)?.is_some())
            }
            _ => Ok(false),
        }
    }

    // ---- what a variable owes ----------------------------------------------

    /// Every leaf of the tree of a variable held at `class`, each with the
    /// class its path is held at. A field of a record that no path reached
    /// is a leaf too when another field of the same record was reached
    /// (`lang.md` 2.10).
    fn leaves_of(
        &mut self,
        tree: &Tree,
        (level, class): (Lvl, Class),
        ty: &Value<'r>,
        rec: u32,
    ) -> Result<Vec<Leaf>, CoreError> {
        let mut out = Vec::new();
        let mut names = Vec::new();
        self.walk_leaves(
            tree,
            &Value::var(level),
            ty,
            class,
            &mut names,
            &mut out,
            rec,
        )?;
        Ok(out)
    }

    /// The walk of [`Walk::leaves_of`], reading the tree against the type so
    /// that each field is met at the class it is held at at this instance
    /// (`lang.md` 2.4). A field held at `ghost` that no path named weighs
    /// nothing: only a runtime read of the path itself is a use of it
    /// (`lang.md` 1.2).
    #[allow(clippy::too_many_arguments)]
    fn walk_leaves(
        &mut self,
        tree: &Tree,
        base: &Value<'r>,
        ty: &Value<'r>,
        held: Class,
        names: &mut Vec<Name>,
        out: &mut Vec<Leaf>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        if tree.fields().is_empty() {
            let first_root = self.is_first_root(base, ty, next)?;
            let dies = match first_root {
                true => self.static_that_dies(base, ty, next)?,
                false => None,
            };
            out.push(Leaf {
                names: names.clone(),
                held,
                uses: tree.rest().clone(),
                first_root,
                dies,
            });
            return Ok(());
        }
        let fields = self.record_fields(ty, next)?;
        for (at, name) in fields.iter().enumerate() {
            let number = u32::try_from(at).unwrap_or(u32::MAX);
            let sub = tree.field(number);
            let (written, field_ty) = field_type_at(self.cx, base, ty, number, next)?;
            let here = held_at(self.cx, &self.locals, held, written, &field_ty)?;
            names.push(*name);
            match sub {
                Some(sub) => {
                    let field_base = project_at(self.cx, *base, number, *name, next)?;
                    self.walk_leaves(sub, &field_base, &field_ty, here, names, out, next)?;
                }
                // A use of the record as a whole is one use of every field of
                // it (`lang.md` 2.10), and a field of class `ghost` has nothing
                // there to be used (`lang.md` 1.2): moving the record reads
                // none of them. What reads one is a path that names it, and
                // such a path reaches the tree, so it is the branch above.
                _ => {
                    let field_base = project_at(self.cx, *base, number, *name, next)?;
                    let first_root = self.is_first_root(&field_base, &field_ty, next)?;
                    let dies = match first_root {
                        true => self.static_that_dies(&field_base, &field_ty, next)?,
                        false => None,
                    };
                    out.push(Leaf {
                        names: names.clone(),
                        held: here,
                        uses: match here {
                            Class::Zero => Uses::none(),
                            _ => tree.rest().clone(),
                        },
                        first_root,
                        dies,
                    });
                }
            }
            names.pop();
        }
        Ok(())
    }

    /// The name of each field of a record type, a tuple or a type with one
    /// constructor (`lang.md` 2.10).
    fn record_fields(&mut self, ty: &Value<'r>, rec: u32) -> Result<Vec<Name>, CoreError> {
        let telescope = self.record_telescope(ty, rec)?;
        let telescope = telescope.ok_or(CoreError::Malformed)?;
        Ok(self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .iter()
            .map(|binder| binder.name)
            .collect())
    }

    /// The fields of a type a path goes into, a tuple or a type with one
    /// constructor, which may refine an index (`lang.md` 2.10), and nothing
    /// for any other type.
    fn record_telescope(
        &mut self,
        ty: &Value<'r>,
        rec: u32,
    ) -> Result<Option<TelescopeId>, CoreError> {
        match force_at(self.cx, *ty, rec)? {
            Value::TupleTy(closure, _) => Ok(Some(closure.telescope)),
            Value::TypeCon(id, ..) => {
                let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                let [only] = decl.ctors.as_slice() else {
                    return Ok(None);
                };
                let ctor = *self.cx.signature().ctor(*only).ok_or(CoreError::BadId)?;
                Ok(Some(ctor.own_fields))
            }
            _ => Ok(None),
        }
    }

    /// What a branch used of the binders around it, with every binder that
    /// is a record only inside the branch read as a whole.
    ///
    /// A branch gives the scrutinee a constructor, so a type that is a
    /// `match` on it computes there and a path may go into the value
    /// (`lang.md` 2.6, 2.10). Outside the branch the type is no record and
    /// the fields have no number to be joined by. So the paths are checked
    /// here, each against the class it is held at in the branch, and the
    /// binder leaves the branch used once as a whole, which is one use of
    /// every field of it, or not used at all.
    fn close_refined(
        &mut self,
        (data, branch): (&MatchData, &BranchData),
        mut delta: Vec<Tree>,
        flow: Flow,
        rec: u32,
    ) -> Result<Vec<Tree>, CoreError> {
        let mut refined = Vec::new();
        for (at, tree) in delta.iter().enumerate() {
            if tree.fields().is_empty() {
                continue;
            }
            let ty = self.locals.ty(Lvl(count(at))).cloned();
            let ty = ty.ok_or(CoreError::BadId)?;
            if self.record_telescope(&ty, rec)?.is_none() {
                refined.push(at);
            }
        }
        if refined.is_empty() {
            return Ok(delta);
        }
        let entered = enter_branch_at(self.cx, self.levels, &mut self.locals, *data, *branch, rec)?;
        for at in refined {
            let slot = self.slots.get(at).cloned().ok_or(CoreError::BadId)?;
            let level = Lvl(count(at));
            let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
            let tree = delta.get_mut(at).ok_or(CoreError::BadId)?;
            let leaves = self.leaves_of(tree, (level, slot.class), &ty, rec)?;
            let leaves = keep_of(leaves, flow);
            let future = self.is_future(&ty, rec)?;
            self.report_leaves(&slot, &leaves, branch.body, future);
            let used = leaves
                .iter()
                .find(|leaf| leaf.held != Class::Zero && !leaf.uses.count.is_none());
            *tree = match used {
                Some(leaf) => {
                    let first = leaf.uses.first.unwrap_or(slot.origin);
                    Tree::whole(Uses::once(Count::One, first, &[]))
                }
                None => Tree::new(),
            };
        }
        leave_branch(self.cx, &mut self.locals, entered);
        Ok(delta)
    }

    /// Checks one variable on its way out of scope (`lang.md` 1.1), while it
    /// is still in scope.
    ///
    /// A body that control never gets past satisfies the check for a value it
    /// drops (`lang.md` 2.6), but not for one it used twice: the code before
    /// the empty `match` is what runs if the declaration that made the
    /// `Empty` was wrong.
    fn check_binder(
        &mut self,
        at: usize,
        class: Class,
        (flow, scope): (Flow, TermId),
        rec: u32,
    ) -> Result<(), CoreError> {
        let slot = self.slots.get(at).cloned().ok_or(CoreError::BadId)?;
        let level = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
        let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
        let leaves = self.leaves_of(&slot.tree, (level, class), &ty, rec)?;
        let leaves = keep_of(leaves, flow);
        let future = self.is_future(&ty, rec)?;
        self.report_leaves(&slot, &leaves, scope, future);
        Ok(())
    }

    /// Whether a value of type `ty` is the `Mask` of the first thread,
    /// `Mask(invariant.first, .Top)`, a `Blocking`, the access to a cell of
    /// static memory, or a tuple of nothing else: what a call that gives one
    /// back gives (`lang.md` 4.2 and 4.8).
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::held::may_leave` checks this again: the tokens main may
    /// leave at its closing brace (`lang.md` 4.2).
    fn is_first_root(
        &mut self,
        base: &Value<'r>,
        ty: &Value<'r>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let builtins = *self.cx.signature().builtins();
        match force_at(self.cx, *ty, rec)? {
            // The access to a cell of static memory, whatever the cell holds
            // now and whatever its part: the cell does not end
            // (`lang.md` 4.2).
            // So does a field, a cell or a range of it, and its `Shell`.
            Value::Rigid(Head::Global(id, ..), spine)
                if Some(id) == builtins.global(Known::MemoryAccess)
                    || Some(id) == builtins.global(Known::MemoryShell) =>
            {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok(false);
                };
                // An access has four arguments and a shell six.
                let [_, at, _, _, ..] = &args[..] else {
                    return Ok(false);
                };
                inside_static(self.cx, at, rec)
            }
            // A `Device`, whatever its address and its part: a register
            // does not end (`lang.md` 4.2).
            Value::TypeCon(id, ..) if Some(id) == builtins.type_con(Known::DeviceDevice) => {
                Ok(true)
            }
            // The `Blocking` of the first thread ends with the thread
            // (`lang.md` 4.2).
            Value::Rigid(Head::Global(id, ..), spine)
                if builtins.first_blocking().is_some()
                    && Some(id) == builtins.global(Known::EffectsBlocking)
                    && spine.is_empty() =>
            {
                Ok(true)
            }
            // The `Mask` of the first thread at `.Top`: every invariant of
            // the thread is closed, and the mask ends with the thread
            // (`lang.md` 4.2).
            Value::Rigid(Head::Global(id, ..), spine)
                if builtins.first_root().is_some()
                    && Some(id) == builtins.global(Known::InvariantMask) =>
            {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok(false);
                };
                let [thread, bound] = &args[..] else {
                    return Ok(false);
                };
                let thread = force_at(self.cx, *thread, rec)?;
                let bound = force_at(self.cx, *bound, rec)?;
                Ok(matches!(
                    thread,
                    Value::Rigid(Head::Global(id, ..), ref spine)
                        if Some(id) == builtins.global(Known::InvariantFirst) && spine.is_empty()
                ) && matches!(
                    bound,
                    Value::Ctor(ctor, ..) if Some(ctor) == builtins.ctor(Known::InvariantBoundTop)
                ))
            }
            forced @ Value::TupleTy(..) => {
                let fields = self.record_fields(&forced, next)?;
                for (at, name) in fields.iter().enumerate() {
                    let number = u32::try_from(at).unwrap_or(u32::MAX);
                    let (_, field_ty) = field_type_at(self.cx, base, &forced, number, next)?;
                    let field_base = project_at(self.cx, *base, number, *name, next)?;
                    if !self.is_first_root(&field_base, &field_ty, next)? {
                        return Ok(false);
                    }
                }
                Ok(!fields.is_empty())
            }
            _ => Ok(false),
        }
    }

    /// Whether a type is a `Future` of `driver.lus`: a value of it used no
    /// time is a future that never ran, which the error says (`lang.md`
    /// 2.5).
    fn is_future(&self, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
        let Some(future) = self.cx.signature().builtins().type_con(Known::DriverFuture) else {
            return Ok(false);
        };
        Ok(matches!(force_at(self.cx, *ty, rec)?, Value::TypeCon(id, ..) if id == future))
    }

    /// The cell of static memory of a token of type `ty` that `main` may
    /// leave, when what it leaves there may not stay: an access to an
    /// address inside the cell, or the `Shell` of a record there, whose
    /// content is not `.Uninitialized` and whose type is not of class `free`. A value
    /// used once in such a cell at the `}` of `main` would be dropped there,
    /// as one in the cell of a local would at its `}` (`lang.md` 4.2). A
    /// tuple of tokens gives the first of its fields that does.
    ///
    /// # Cost
    ///
    /// One [`force_at`] of the type; for an access or a `Shell` the walk of
    /// [`static_cell_of`] outwards from the address, one [`force_at`] of the
    /// content, and one class walk of the type of the cell when it is full;
    /// for a tuple the same for each field.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::held::dies_in_static` checks this again: what a cell of
    /// static memory may hold at the `}` of `main` (`lang.md` 4.2).
    fn static_that_dies(
        &mut self,
        base: &Value<'r>,
        ty: &Value<'r>,
        rec: u32,
    ) -> Result<Option<GlobalId>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let builtins = *self.cx.signature().builtins();
        match force_at(self.cx, *ty, rec)? {
            Value::Rigid(Head::Global(id, ..), spine)
                if Some(id) == builtins.global(Known::MemoryAccess)
                    || Some(id) == builtins.global(Known::MemoryShell) =>
            {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok(None);
                };
                let [cell_ty, at, content, _, ..] = &args[..] else {
                    return Ok(None);
                };
                let Some(cell) = static_cell_of(self.cx, at, rec)? else {
                    return Ok(None);
                };
                let empty = matches!(
                    force_at(self.cx, *content, rec)?,
                    Value::Ctor(ctor, ..) if Some(ctor) == builtins.ctor(Known::PreludeContentUninitialized)
                );
                if empty {
                    return Ok(None);
                }
                let depth = self.locals.depth();
                let lookup = |level: Lvl| self.locals.ty(level).cloned();
                let seen = crate::class::Locals::Lookup(depth, &lookup);
                let class = crate::class::class_of(self.cx, seen, cell_ty)?;
                Ok(match class {
                    crate::class::Class4::Many => None,
                    _ => Some(cell),
                })
            }
            forced @ Value::TupleTy(..) => {
                let fields = self.record_fields(&forced, next)?;
                for (at, name) in fields.iter().enumerate() {
                    let number = u32::try_from(at).unwrap_or(u32::MAX);
                    let (_, field_ty) = field_type_at(self.cx, base, &forced, number, next)?;
                    let field_base = project_at(self.cx, *base, number, *name, next)?;
                    if let Some(cell) = self.static_that_dies(&field_base, &field_ty, next)? {
                        return Ok(Some(cell));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// Reports every leaf that does not fit the class its path is held at.
    ///
    /// `scope` is the term the binder is in scope over; `future` says that
    /// the binder is a `Future`.
    fn report_leaves(&mut self, slot: &Slot, leaves: &[Leaf], scope: TermId, future: bool) {
        for leaf in leaves {
            let want = leaf.held;
            // The `Mask` of the first thread and the access to a cell of
            // static memory may die unused at the `}` of `main`
            // (`lang.md` 4.2).
            let left = self.in_main && leaf.first_root && want.used_once();
            // An access left there whose cell holds a value used once would
            // drop it: the cell ends `main` empty or holding a value of class
            // `free`, as the cell of a local ends at its `}` (`lang.md` 4.2).
            if let (true, Count::Zero, Some(cell)) = (left, leaf.uses.count, leaf.dies) {
                let error = CheckError::new(slot.origin, CheckCode::CellCannotDie)
                    .with("cell", Datum::Global(cell))
                    .with("path", Datum::Path(slot.name, leaf.names.clone()))
                    .met_after(scope);
                self.push_error(UsageError { error, kind: None });
                continue;
            }
            let limit = match left {
                true => Limit::AtMostOne,
                false => Limit::from(want),
            };
            if leaf.uses.count.fits(limit) {
                continue;
            }
            let erased_path = want == Class::Zero && leaf.uses.count != Count::Zero;
            // The count shown is the one where the error stands: on a path
            // that does not use the value, that is `Zero` (`lang.md` 1.1).
            let (at, related, count) = if leaf.uses.count == Count::Zero {
                (slot.origin, Vec::new(), leaf.uses.count)
            } else if erased_path {
                let at = leaf.uses.first.unwrap_or(slot.origin);
                (at, Vec::new(), leaf.uses.count)
            } else {
                match &leaf.uses.blame {
                    Some(blame) => (blame.at, blame.related.clone(), leaf.uses.shown()),
                    None => {
                        let at = leaf.uses.first.unwrap_or(slot.origin);
                        (at, Vec::new(), leaf.uses.count)
                    }
                }
            };
            let mut error = CheckError::new(at, CheckCode::Usage)
                .with("path", Datum::Path(slot.name, leaf.names.clone()))
                .with("mark", Datum::Mark(mark_of(want)))
                .with("count", Datum::Text(count.text()));
            for (origin, what) in related {
                error = error.at(origin, what);
            }
            // A value used no time is met where its scope ends, past every
            // use the scope holds (`lang.md` section 8).
            if leaf.uses.count == Count::Zero {
                error = error.met_after(scope);
                if future && leaf.names.is_empty() {
                    error = error.with("future", Datum::Text("yes"));
                }
            }
            self.push_error(UsageError {
                error,
                kind: erased_path.then_some(ErasedKind::ErasedPath),
            });
        }
    }

    // ---- functions ---------------------------------------------------------

    /// A lambda: its body is counted apart with the binders at the classes of
    /// its telescope, each binder is checked, a runtime mention of a binder
    /// outside is LUS4004, and what the body used of the binders outside is
    /// added times the scale (`lang.md` 1.1, 2.5).
    ///
    /// `expected` is the type the context gives the lambda, when it gives
    /// one. A `tracked function` is counted as one from here inwards, and the
    /// body stands at the class its result is held at: a function that gives
    /// a token gives it in a tracked position (`lang.md` 1.2).
    fn lam(
        &mut self,
        node: TermId,
        (telescope, body): (TelescopeId, TermId),
        origin: Origin,
        scale: Class,
        expected: Option<Value<'r>>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let declared = self.declared.take();
        let definition = std::mem::take(&mut self.definition);
        // Only a function whose body is such a call sets it: a lambda an
        // argument of that call holds leaves it alone.
        if let Some(fuel) = self.fuel_of(body) {
            self.fuel = Some(fuel);
        }
        let expected = match expected {
            Some(ty) => match force_at(self.cx, ty, rec)? {
                Value::Pi(closure, kind) => Some((closure, kind)),
                _ => None,
            },
            None => None,
        };
        let outside = self.tracked;
        let in_main = std::mem::replace(&mut self.in_main, false);
        if matches!(expected, Some((_, PiClass::Tracked))) && !outside {
            self.tracked = true;
            self.ends(body, origin, rec)?;
        }
        let here = self.locals.len();
        // An erased lambda whose result is objective may mention any
        // variable of its scope, a fact of one thread included: such a fact
        // only grows with what the thread has seen, so a function to an
        // objective type does not depend on it (`lang.md` 2.5, 3.8).
        // The expected type is read once computed, so `Not(P)`, which
        // computes to `function (p: P) -> Empty`, is a function type: one to a
        // proposition, which is a proof and runs nothing.
        if !self.captures_freely(node, expected, rec)? {
            self.facts_captured((telescope, body), (here, 0), origin, rec)?;
        }
        // A binder the declared type of the definition calls through is a
        // function value whose calls are terms; a lambda that is no
        // definition has no type of its own (rule 6 of `lang.md` 1.3).
        let called = match &expected {
            Some((closure, PiClass::Computed))
                if definition
                    && self.cx.store().telescope_len(closure.telescope)
                        == self.cx.store().telescope_len(telescope) =>
            {
                super::action::called_through(self.cx, closure.telescope, closure.body)?
            }
            _ => Vec::new(),
        };
        let classes = self.open_telescope_called(telescope, origin, &called, rec)?;
        // A lambda that runs is no definition, unless it is the one the
        // global is: nothing of it is chosen at compile time. An erased or
        // a tracked one is never compiled (`lang.md` 2.15).
        if !definition && matches!(expected, None | Some((_, PiClass::Computed))) {
            self.no_choice(telescope, here, origin, rec)?;
        }
        let saved = self.take_trees(here);
        self.apart.push(saved);
        // The result of the type, at the binders of the lambda.
        let result = match &expected {
            Some((closure, _))
                if self.cx.store().telescope_len(closure.telescope) as usize == classes.len() =>
            {
                let vars: Vec<Value> = (here..self.locals.len())
                    .map(|at| Value::var(Lvl(count(at))))
                    .collect();
                Some(close_body(self.cx, closure, &vars, rec)?)
            }
            _ => None,
        };
        // An erased function runs nothing.
        if !matches!(expected, Some((_, PiClass::Zero))) {
            let at = FunctionAt::Lam(node);
            self.see_function(at, here, (result.as_ref(), origin), rec)?;
        }
        // The result a global declares stands under the binders of the
        // function its body is. They are held as the body holds them, so a
        // call there through one in the program is no term, as it is in
        // the type of a binder (rule 6 of `lang.md` 1.3).
        let declared_result = match declared.and_then(|ty| self.cx.store().term(ty)) {
            Some(Term::Pi(binders, result, _))
                if self.cx.store().telescope_len(binders) as usize == classes.len() =>
            {
                Some(result)
            }
            _ => None,
        };
        if let Some(result) = declared_result {
            self.erased_position(result, rec)?;
        }
        // The result is a value in the program, as a binder is.
        let written_result = declared_result.or(expected.as_ref().map(|(closure, _)| closure.body));
        if let (Some(ty), Some(written)) = (&result, written_result) {
            self.result_in_program(ty, written, origin, rec)?;
        }
        let read_outside = std::mem::replace(&mut self.result_read, declared_result.is_some());
        let position = self.result_position(result.as_ref())?;
        self.tail = match self.erased_result(result.as_ref())? {
            true => Tail::Erased,
            false => Tail::Result,
        };
        let flow = match &result {
            Some(result) => self.count_as(body, position, result, rec),
            None => self.count(body, position, rec),
        };
        self.result_read = read_outside;
        let flow = flow?;
        for (at, class) in (here..).zip(classes) {
            self.check_binder(at, class, (flow, body), rec)?;
        }
        self.shrink(here);
        self.tracked = outside;
        self.in_main = in_main;
        let delta = self.take_trees(here);
        let saved = self.apart.pop().ok_or(CoreError::BadId)?;
        self.put_trees(saved);
        let (delta, captured) = self.captures(delta, origin, rec)?;
        self.merge(delta, scale, rec)?;
        self.count_captures(&captured, rec)
    }

    /// LUS4028 for each variable bound outside a lambda that its term
    /// mentions and whose type may be of class `ghost` and is not objective: an
    /// `In`, an `Acquires`, a `Releases`, or a type that holds one (`lang.md`
    /// 2.5 and 3.8). Every mention counts, in its body and in the type of a
    /// binder, in a lambda that runs, in one for a tracked function type and
    /// in an erased one. Where `Objective` is not decided for the type, the
    /// capture needs the fact `Objective` of the part that is not decided in
    /// scope.
    ///
    /// The lambda stands under `here` variables of the scope and then under
    /// `past` binders of the term the walk does not open: a variable those
    /// bind is not read.
    fn facts_captured(
        &mut self,
        (telescope, body): (TelescopeId, TermId),
        (here, past): (usize, u32),
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let mut known = None;
        let under = self.binder_facts(telescope, (here, past), origin, &mut known, rec)?;
        self.facts_mentioned((under, body), (here, past), origin, &mut known, rec)
    }

    /// Whether the lambda `node` may capture what is not objective, by the
    /// function type the place gives it, or else by its own: its telescope
    /// is typed, and its result is what its body gives, so a lambda given
    /// through a field, or in an erased term, is read as one the place types.
    ///
    /// # Cost
    ///
    /// One [`type_of_at`] of the lambda where no type is given, then one
    /// [`Walk::gives_objective`].
    fn captures_freely(
        &mut self,
        node: TermId,
        expected: Option<(crate::value::Closure<'r>, PiClass)>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let typed = match expected {
            Some(given) => Some(given),
            None => match type_of_at(self.cx, self.levels, &mut self.locals, node, rec) {
                Ok(ty) => match force_at(self.cx, ty, rec)? {
                    Value::Pi(closure, kind) => Some((closure, kind)),
                    _ => None,
                },
                Err(_) => None,
            },
        };
        match &typed {
            Some((closure, kind)) => self.gives_objective(closure, *kind, rec),
            None => Ok(false),
        }
    }

    /// Whether a lambda of this function type may capture what is not
    /// objective (`lang.md` 2.5, 3.8): an erased function, by its class and
    /// not by how it is written, whose result is objective, with its binders
    /// open and the facts `Objective` in scope; a proposition is objective by
    /// its sort. A function that runs, a `tracked function`, and a result
    /// that is not decided, may not.
    ///
    /// # Cost
    ///
    /// One evaluation of each binder's type and of the result, one
    /// [`class::class_of`] of the function type, then for an erased one a
    /// [`class::is_claim`] of the result and, where it is no claim, the facts
    /// in scope read once and one [`objective`] of it.
    fn gives_objective(
        &mut self,
        closure: &crate::value::Closure<'r>,
        kind: PiClass,
        rec: u32,
    ) -> Result<bool, CoreError> {
        if kind == PiClass::Tracked {
            return Ok(false);
        }
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let depth = self.locals.depth();
        let mut values: Vec<Value<'r>> = Vec::with_capacity(binders.len());
        let mut types: Vec<Value<'r>> = Vec::with_capacity(binders.len());
        for binder in &binders {
            let env = closure.env.extend(self.cx.region(), values.iter().cloned());
            types.push(eval_at(self.cx, &env, binder.ty, rec)?);
            let level = Lvl(depth.0.saturating_add(count(values.len())));
            values.push(Value::var(level));
        }
        let result = close_body(self.cx, closure, &values, rec)?;
        let opened = Lvl(depth.0.saturating_add(count(values.len())));
        // A lambda that runs does what it does at the view of the thread
        // that calls it, so it captures by the rules for the rest, whatever
        // it gives.
        let erased = match kind {
            PiClass::Zero => true,
            PiClass::Computed | PiClass::Tracked => {
                let lookup = |level: Lvl| self.locals.ty(level).cloned();
                let around = class::Locals::Lookup(depth, &lookup);
                let function = Value::Pi(*closure, kind);
                class::class_of(self.cx, around, &function)? == class::Class4::Zero
            }
        };
        if !erased {
            return Ok(false);
        }
        {
            let locals = &self.locals;
            let lookup = |level: Lvl| match level.0.checked_sub(depth.0) {
                None => locals.ty(level).cloned(),
                Some(at) => types.get(at as usize).cloned(),
            };
            if class::is_claim(self.cx, class::Locals::Lookup(opened, &lookup), &result)? {
                return Ok(true);
            }
        }
        let known = self.objective_facts(rec)?;
        let locals = &self.locals;
        let lookup = |level: Lvl| match level.0.checked_sub(depth.0) {
            None => locals.ty(level).cloned(),
            Some(at) => types.get(at as usize).cloned(),
        };
        // A result whose reach does not end within the limit is not decided,
        // and the lambda captures by the rules for the rest (`lang.md` 2.5):
        // the walk stopping is no refusal of the program.
        match objective(
            self.cx,
            self.levels,
            class::Locals::Lookup(opened, &lookup),
            &result,
            &known,
        ) {
            Ok(found) => Ok(found.is_yes()),
            Err(CoreError::TooDeep) => Ok(false),
            Err(other) => Err(other),
        }
    }

    /// The same for the types of the binders of a telescope, each under the
    /// binders before it. It gives how many binders the telescope has.
    /// `known` is the facts `Objective` in scope, read once for the scope.
    fn binder_facts(
        &mut self,
        telescope: TelescopeId,
        (here, past): (usize, u32),
        origin: Origin,
        known: &mut Option<Vec<Value<'r>>>,
        rec: u32,
    ) -> Result<u32, CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        for (before, binder) in (0u32..).zip(&binders) {
            self.facts_mentioned((before, binder.ty), (here, past), origin, known, rec)?;
        }
        Ok(count(binders.len()))
    }

    /// The same for a local function: the types of its binders, its result
    /// type under them, and its body under them and its own name.
    fn fix_facts(
        &mut self,
        data: &FixData,
        here: usize,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let mut known = None;
        let under = self.binder_facts(data.telescope, (here, 0), origin, &mut known, rec)?;
        self.facts_mentioned((under, data.result), (here, 0), origin, &mut known, rec)?;
        let body = (under.saturating_add(1), data.body);
        self.facts_mentioned(body, (here, 0), origin, &mut known, rec)
    }

    /// The same for a body that stands under `under` binders of its own.
    fn facts_mentioned(
        &mut self,
        (under, body): (u32, TermId),
        (here, past): (usize, u32),
        origin: Origin,
        known: &mut Option<Vec<Value<'r>>>,
        rec: u32,
    ) -> Result<(), CoreError> {
        // With no variable in scope there is nothing outside to capture: the
        // function a definition is stands under no binder (`lang.md` 2.5).
        if here == 0 {
            return Ok(());
        }
        for ((ix, path), at) in mentions_outside(self.cx, body, under, &mut self.holes)? {
            let Some(ix) = ix.checked_sub(past) else {
                continue;
            };
            let Some(level) = here.checked_sub((ix as usize).saturating_add(1)) else {
                continue;
            };
            let slot = self.slots.get(level).ok_or(CoreError::BadId)?;
            let (name, code) = (slot.name, slot.code);
            if code {
                continue;
            }
            let ty = self.locals.ty(Lvl(count(level))).cloned();
            let ty = ty.ok_or(CoreError::BadId)?;
            // A path names its field and not all of the variable (`lang.md`
            // 2.10): what is captured is that field, of its type.
            let (ty, fields) = self.path_type(Lvl(count(level)), ty, &path, rec)?;
            // The facts in scope are the same for every mention: they are
            // read once, at the first mention whose type asks for them.
            let known = match known {
                Some(known) => known,
                None => known.insert(self.objective_facts(rec)?),
            };
            // The type is read whatever its class (`lang.md` 2.5): a
            // `(n: u64, seen: In(v))` holds a fact of one thread as an
            // `In(v)` does.
            let found = {
                let lookup = |level: Lvl| self.locals.ty(level).cloned();
                let seen = class::Locals::Lookup(self.locals.depth(), &lookup);
                objective_captured(self.cx, self.levels, seen, &ty, known)?
            };
            let (decided, part) = match found {
                Objective::Yes => continue,
                Objective::No(part) => (true, part),
                Objective::Open(part) => (false, part),
            };
            let stands = match at.is_checker() {
                true => origin,
                false => at,
            };
            // A lambda inside this one reported the mention already.
            let seen = self.errors.iter().any(|found| {
                found.error.code == CheckCode::CapturesAFact && found.error.origin == stands
            });
            if seen {
                continue;
            }
            let answer = match decided {
                true => "no",
                false => "not decided",
            };
            let mut error = CheckError::new(stands, CheckCode::CapturesAFact)
                .with("variable", Datum::Name(name))
                .with("objective", Datum::Text(answer));
            if let Some(head) = self.head_of(&part.ty) {
                error = error.with("part", head);
            }
            let field: Vec<Name> = fields.iter().chain(&part.path).copied().collect();
            if let Some((first, rest)) = field.split_first() {
                error = error.with("field", Datum::Path(*first, rest.to_vec()));
            }
            if !origin.is_checker() && origin != stands {
                error = error.at(origin, CAPTURED_BY);
            }
            self.push_error(UsageError { error, kind: None });
        }
        Ok(())
    }

    /// The type of the path `path` read off the variable at `level`, of type
    /// `ty`, and the names of its fields. A field this cannot type, the
    /// path stops before it, and the part of the variable read so far is
    /// what is captured.
    fn path_type(
        &self,
        level: Lvl,
        ty: Value<'r>,
        path: &[(u32, Name)],
        rec: u32,
    ) -> Result<(Value<'r>, Vec<Name>), CoreError> {
        let (mut base, mut ty) = (Value::var(level), ty);
        let mut names = Vec::with_capacity(path.len());
        for &(field, name) in path {
            let Ok((_, field_ty)) =
                crate::check::typing::field_type_at(self.cx, &base, &ty, field, rec)
            else {
                break;
            };
            base = crate::eval::project(self.cx, base, field, name)?;
            ty = field_ty;
            names.push(name);
        }
        Ok((ty, names))
    }

    /// LUS4028 for each lambda and local function in a term that nothing
    /// counts: an erased position, or the body of an erased definition
    /// (`lang.md` 2.5). The walk goes under every binder with its type, so a
    /// variable that a binding, a branch or a lambda inside binds is read as
    /// one outside does. The scope is left as it was found.
    fn facts_in(&mut self, term: TermId, rec: u32) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let here = self.locals.len();
        let walked = self.facts_under(term, next);
        self.shrink(here);
        walked
    }

    /// LUS4028 for each lambda in the types of a `type`: its parameters, its
    /// indices, and the fields of each constructor, each read under the ones
    /// before it (`lang.md` 2.5). A family in the type of a field of a record
    /// that mentions a parameter of a function type there captures it, as a
    /// lambda in any type does. The scope is left as it was found.
    ///
    /// # Cost
    ///
    /// One [`Walk::facts_in`] of each binder type of the parameters, the
    /// indices and every constructor's fields, with one evaluation of each to
    /// bring it into scope. The kernel reads the same lambdas where it types
    /// the telescopes of the `type`.
    ///
    /// # Called by
    ///
    /// [`captures_in_erased`].
    fn facts_of_former(&mut self, former: TypeConId) -> Result<(), CoreError> {
        let decl = self
            .cx
            .signature()
            .type_con(former)
            .ok_or(CoreError::BadId)?;
        let (params, indices, ctors) = (decl.own_params, decl.own_indices, decl.ctors.clone());
        let here = self.locals.len();
        let origin = Origin::CHECKER;
        let walked = (|| {
            self.open_types(params, origin, 0)?;
            let opened = self.locals.len();
            self.open_types(indices, origin, 0)?;
            self.shrink(opened);
            for ctor in ctors {
                let fields = self
                    .cx
                    .signature()
                    .ctor(ctor)
                    .ok_or(CoreError::BadId)?
                    .own_fields;
                self.open_types(fields, origin, 0)?;
                self.shrink(opened);
            }
            Ok(())
        })();
        self.shrink(here);
        walked
    }

    /// The walk of [`Walk::facts_in`], which may leave binders in scope.
    fn facts_under(&mut self, term: TermId, rec: u32) -> Result<(), CoreError> {
        let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
        let origin = self.origin_of(term);
        match node {
            Term::Var(_)
            | Term::Global(..)
            | Term::TypeCon(..)
            | Term::Ctor(..)
            | Term::Meta(_)
            | Term::Sort(..)
            | Term::Nat(_)
            | Term::Integer(..)
            | Term::Str(_)
            | Term::Decided(_) => Ok(()),
            Term::App(fun, args) => {
                self.facts_in(fun, rec)?;
                for arg in self.cx.store().terms(args).to_vec() {
                    self.facts_in(arg, rec)?;
                }
                Ok(())
            }
            Term::Tuple(ty, fields) => {
                self.facts_in(ty, rec)?;
                for field in self.cx.store().terms(fields).to_vec() {
                    self.facts_in(field, rec)?;
                }
                Ok(())
            }
            Term::Proj(base, _, _) => self.facts_in(base, rec),
            Term::Lam(telescope, body) => {
                let here = self.locals.len();
                if !self.captures_freely(term, None, rec)? {
                    self.facts_captured((telescope, body), (here, 0), origin, rec)?;
                }
                self.open_types(telescope, origin, rec)?;
                self.facts_in(body, rec)
            }
            // A function type and a tuple type capture nothing, but a lambda
            // in the type of a binder or a field, or in the result, mentions
            // the binders before it as variables of its enclosing scope
            // (`lang.md` 2.5): they are opened with their types.
            Term::Pi(telescope, result, _) => {
                self.open_types(telescope, origin, rec)?;
                self.facts_in(result, rec)
            }
            Term::TupleTy(telescope, _) => self.open_types(telescope, origin, rec),
            Term::Fix(id) => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                let here = self.locals.len();
                if data.kind == FixKind::Function {
                    self.fix_facts(&data, here, origin, rec)?;
                }
                let self_ty = self.self_type(&data, rec)?;
                self.open_types(data.telescope, origin, rec)?;
                self.facts_in(data.result, rec)?;
                let level = self.push_binder(self_ty, (Class::Zero, data.name, origin));
                if let Some(slot) = self.slots.get_mut(level.0 as usize) {
                    slot.code = true;
                }
                self.facts_in(data.body, rec)
            }
            Term::Let(id) => {
                let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
                self.facts_in(data.ty, rec)?;
                self.facts_in(data.value, rec)?;
                let env = *self.locals.env();
                let ty = eval_at(self.cx, &env, data.ty, rec)?;
                let value = eval_at(self.cx, &env, data.value, rec)?;
                self.push_binding((ty, value), (Class::Zero, data.name, origin));
                self.facts_in(data.body, rec)
            }
            Term::Match(id) => {
                let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
                self.facts_in(data.scrutinee, rec)?;
                for branch in self.cx.store().branches(data.branches).to_vec() {
                    let width = self.slots.len();
                    let mut names = self.branch_names(&branch)?;
                    let hypotheses = self.cx.store().telescope(branch.hypotheses);
                    let hypotheses = hypotheses.ok_or(CoreError::BadId)?;
                    names.extend(hypotheses.iter().map(|binder| binder.name));
                    let entered =
                        enter_branch_at(self.cx, self.levels, &mut self.locals, data, branch, rec);
                    let entered = match entered {
                        Ok(entered) => entered,
                        // The body of an erased definition is not typed by
                        // this pass, so a branch whose binders typing does not
                        // open is read with them left out.
                        Err(CoreError::Malformed) => {
                            let here = self.locals.len();
                            let past = count(names.len());
                            for (telescope, body, inner, at) in
                                ruled_lambdas_in(self.cx, branch.body)?
                            {
                                let past = past.saturating_add(inner);
                                self.facts_captured((telescope, body), (here, past), at, rec)?;
                            }
                            continue;
                        }
                        Err(error) => return Err(error),
                    };
                    // Every binder the branch brought in has a slot, the fields
                    // by their names and the hypotheses after them.
                    let mut more = names.into_iter();
                    while self.slots.len() < self.locals.len() {
                        self.slots.push(Slot {
                            tree: Tree::new(),
                            class: Class::Zero,
                            name: more.next().unwrap_or(Name(0)),
                            origin,
                            code: false,
                            cell: false,
                            key: false,
                        });
                    }
                    let walked = self.facts_in(branch.body, rec);
                    self.slots.truncate(width);
                    leave_branch(self.cx, &mut self.locals, entered);
                    walked?;
                }
                match data.default {
                    Some(default) => self.facts_in(default, rec),
                    None => Ok(()),
                }
            }
            // A type, the motive of a `match` and the forms of memory bind
            // what the walk does not open: a lambda in them is read with the
            // binders it stands under left out.
            _ => {
                let here = self.locals.len();
                for (telescope, body, past, origin) in ruled_lambdas_in(self.cx, term)? {
                    self.facts_captured((telescope, body), (here, past), origin, rec)?;
                }
                Ok(())
            }
        }
    }

    /// Brings the binders of a telescope into scope with their types, each
    /// held at `ghost`, for a walk that counts nothing.
    fn open_types(
        &mut self,
        telescope: TelescopeId,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        for binder in &binders {
            self.facts_in(binder.ty, rec)?;
            let env = *self.locals.env();
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            self.push_binder(ty, (Class::Zero, binder.name, origin));
        }
        Ok(())
    }

    /// The head of a type as an error names it: a declared type, a type
    /// former, or a variable of the scope.
    fn head_of(&self, ty: &Value<'r>) -> Option<Datum> {
        match ty {
            Value::Rigid(Head::Global(id, ..), _) => Some(Datum::Global(*id)),
            Value::TypeCon(id, ..) => Some(Datum::TypeCon(*id)),
            Value::Rigid(Head::Var(level), _) => {
                let slot = self.slots.get(level.0 as usize)?;
                Some(Datum::Name(slot.name))
            }
            _ => None,
        }
    }

    /// The type of each fact of the form `Objective(P)` in scope, or of a
    /// function type that ends in one: the variables of that type, and the
    /// fields of that type of every record in scope, reached by path
    /// (`lang.md` section 3 and 3.8).
    fn objective_facts(&mut self, rec: u32) -> Result<Vec<Value<'r>>, CoreError> {
        let mut known = Vec::new();
        for level in 0..self.locals.depth().0 {
            known.extend(self.facts_of_local(Lvl(level), rec)?.iter().cloned());
        }
        Ok(known)
    }

    /// The facts `Objective` the local at a level is or holds, read once
    /// for as long as its binder stays in scope.
    fn facts_of_local(&mut self, level: Lvl, rec: u32) -> Result<Rc<[Value<'r>]>, CoreError> {
        let (Some(stamp), Some(ty)) = (self.locals.stamp(level), self.locals.ty(level).cloned())
        else {
            return Ok(Rc::from([]));
        };
        let at = level.0 as usize;
        if let Some(Some((kept, facts))) = self.facts.get(at)
            && *kept == stamp
        {
            return Ok(facts.clone());
        }
        let reads = self.cx.def_reads();
        let mut found = Vec::new();
        self.objective_facts_of(&Value::var(level), &ty, 0, &mut found, rec)?;
        let facts: Rc<[Value]> = Rc::from(found);
        // What read a definition in force holds under those definitions
        // only, and is read again next time.
        if self.cx.def_reads() == reads {
            if self.facts.len() <= at {
                self.facts.resize(at.saturating_add(1), None);
            }
            if let Some(slot) = self.facts.get_mut(at) {
                *slot = Some((stamp, facts.clone()));
            }
        }
        Ok(facts)
    }

    /// The facts `Objective` or `Capturable` that the value `base` of type `ty` is or holds
    /// in a field, `fields` fields deep already.
    fn objective_facts_of(
        &mut self,
        base: &Value<'r>,
        ty: &Value<'r>,
        fields: u32,
        known: &mut Vec<Value<'r>>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let builtins = *self.cx.signature().builtins();
        // A capture is held at `ghost`, so a fact `Capturable` answers for it
        // as one `Objective` does (`lang.md` 2.5).
        for former in [Known::PreludeObjective, Known::PreludeCapturable] {
            if super::nosize::is_fact_of(self.cx, builtins.global(former), ty, rec)? {
                known.push(*ty);
                return Ok(());
            }
        }
        if fields >= FACT_FIELDS {
            return Ok(());
        }
        let (mut env, telescope) = match force_at(self.cx, *ty, rec)? {
            Value::TupleTy(closure, _) => (closure.env, closure.telescope),
            Value::TypeCon(id, args, levels) => {
                let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                let [only] = decl.ctors.as_slice() else {
                    return Ok(());
                };
                let params = self.cx.store().telescope_len(decl.own_params) as usize;
                let ctor = *self.cx.signature().ctor(*only).ok_or(CoreError::BadId)?;
                let Some(given) = args.get(..params) else {
                    return Ok(());
                };
                // A constructor the definition does not see takes no path
                // (`lang.md` 2.9 and 2.10).
                if !self.cx.sees(*only) {
                    return Ok(());
                }
                (
                    crate::eval::former_env(self.cx, id, levels)
                        .extend(self.cx.region(), given.iter().cloned()),
                    ctor.own_fields,
                )
            }
            _ => return Ok(()),
        };
        let binders: Vec<(Name, TermId)> = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .iter()
            .map(|binder| (binder.name, binder.ty))
            .collect();
        // The type of a field stands on the projections of the fields
        // before it.
        for (at, (name, field_ty)) in binders.into_iter().enumerate() {
            let field_ty = eval_at(self.cx, &env, field_ty, rec)?;
            let value = project_at(self.cx, *base, count(at), name, rec)?;
            self.objective_facts_of(&value, &field_ty, fields.saturating_add(1), known, rec)?;
            env = env.push(self.cx.region(), value);
        }
        Ok(())
    }

    /// The position the body of a function stands in: tracked in a tracked
    /// function and where the result is held `tracked`, and one that runs
    /// anywhere else. A result whose type the context does not give runs.
    fn result_position(&self, result: Option<&Value<'r>>) -> Result<Class, CoreError> {
        if self.tracked {
            return Ok(Class::Tracked);
        }
        let Some(result) = result else {
            return Ok(Class::One);
        };
        Ok(
            match class_at(self.cx, &self.locals, Written::None, result)? {
                Class::Tracked => Class::Tracked,
                Class::Zero | Class::One | Class::Many => Class::One,
            },
        )
    }

    /// Whether a function that runs gives a result of class `ghost`: its body
    /// runs, and the value it ends in is erased (`lang.md` 1.2).
    fn erased_result(&self, result: Option<&Value<'r>>) -> Result<bool, CoreError> {
        match result {
            Some(result) if !self.tracked => {
                Ok(class_at(self.cx, &self.locals, Written::None, result)? == Class::Zero)
            }
            _ => Ok(false),
        }
    }

    /// A tracked function ends (`lang.md` 2.8): an `unbounded` loop in what
    /// its body runs, or a mention there of a definition that may not end,
    /// is LUS5003.
    fn ends(&mut self, body: TermId, fallback: Origin, rec: u32) -> Result<(), CoreError> {
        let found =
            runtime_may_not_end_at(self.cx.store(), self.cx.signature(), self.info, body, rec)?;
        if let Some(origin) = found {
            let at = match origin.is_checker() {
                true => fallback,
                false => origin,
            };
            self.push_error(UsageError {
                error: CheckError::new(at, CheckCode::MayNotEndInErasedPosition),
                kind: None,
            });
        }
        Ok(())
    }

    /// Counts each capture LUS4004 reported as one use of the variable,
    /// whatever the scale of the function that holds it and of the loops
    /// around that function: the one mistake is reported once, and not again
    /// as a count that does not fit. A capture of a variable bound outside the
    /// innermost loop waits for that loop's body to be multiplied by `free`.
    fn count_captures(&mut self, captured: &[Capture], rec: u32) -> Result<(), CoreError> {
        for &(at, stands) in captured {
            if let Some((start, waiting)) = self.loops.last_mut()
                && at < *start
            {
                waiting.push((at, stands));
                continue;
            }
            let slot = self.slots.get_mut(at).ok_or(CoreError::BadId)?;
            slot.tree
                .add_at(&[], &Uses::once(Count::One, stands, &[]), rec)?;
        }
        Ok(())
    }

    /// LUS4004 for each variable bound outside a lambda or a local function
    /// that its body mentions at runtime, at a path held at `linear`, `free` or
    /// `tracked` (`lang.md` 2.5). `delta` is what the body used of each binder outside,
    /// by level. It comes back with each capture taken out, and the captures
    /// by level and place, which [`Walk::count_captures`] counts as one use
    /// each: the one mistake is reported once, and not again as a count that
    /// does not fit, nor again by a lambda around this one. The name of an
    /// enclosing function is a code address and no capture.
    fn captures(
        &mut self,
        mut delta: Vec<Tree>,
        origin: Origin,
        rec: u32,
    ) -> Result<(Vec<Tree>, Vec<Capture>), CoreError> {
        let mut captured = Vec::new();
        for (at, tree) in delta.iter_mut().enumerate() {
            if tree.is_empty() {
                continue;
            }
            let slot = self.slots.get(at).cloned().ok_or(CoreError::BadId)?;
            // A key is a closed value in each copy of the body, as the
            // lambda is, so it is no capture (`lang.md` 2.5, 2.15).
            if slot.code || slot.key || slot.class == Class::Zero {
                continue;
            }
            let level = Lvl(count(at));
            let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
            let leaves = self.leaves_of(tree, (level, slot.class), &ty, rec)?;
            let used = leaves.iter().find(|leaf| {
                leaf.held != Class::Zero && !matches!(leaf.uses.count, Count::Zero | Count::Excused)
            });
            let Some(leaf) = used else {
                continue;
            };
            let (stands, names) = (leaf.uses.first.unwrap_or(origin), leaf.names.clone());
            // A lambda inside another one reported this use already, and the
            // outer one meets it again as its own.
            let seen = self.errors.iter().any(|found| {
                found.error.code == CheckCode::CapturesARuntimeVariable
                    && found.error.origin == stands
            });
            if !seen {
                // A variable of a class not known is in the program and may
                // hold a fact (`lang.md` 2.5): where it runs in the lambda,
                // the capture of a variable of the program is the one error.
                self.errors.retain(|found| {
                    let fact = found.error.code == CheckCode::CapturesAFact
                        && found.error.origin == stands;
                    !fact
                        || !found
                            .error
                            .data
                            .contains(&("variable", Datum::Name(slot.name)))
                });
                let mut error = CheckError::new(stands, CheckCode::CapturesARuntimeVariable)
                    .with("variable", Datum::Path(slot.name, names));
                if !origin.is_checker() {
                    error = error.at(origin, CAPTURED_BY);
                }
                self.push_error(UsageError {
                    error: error.note(PASS_AS_STATE),
                    kind: None,
                });
            }
            *tree = Tree::new();
            captured.push((at, stands));
        }
        Ok((delta, captured))
    }

    // ---- what is chosen at compile time ------------------------------------

    /// Whether what the walk stands in is compiled once per choice: neither
    /// a tracked function nor what the checker runs (`lang.md` 2.15).
    fn compiles(&self) -> bool {
        !self.tracked && !self.checker && !self.restated
    }

    /// The `Fix` a function body hands every binder to when the body is
    /// its call and nothing else: the loop of a fuel the checker made.
    fn fuel_of(&self, body: TermId) -> Option<FixId> {
        let Some(Term::App(fun, _)) = self.cx.store().term(body) else {
            return None;
        };
        match self.cx.store().term(fun) {
            Some(Term::Fix(id))
                if self
                    .cx
                    .store()
                    .fix_data(id)
                    .is_some_and(|data| data.kind == FixKind::Function) =>
            {
                Some(id)
            }
            _ => None,
        }
    }

    /// LUS2018 at each binder of a lambda or a local function that runs and
    /// is chosen at compile time: such a function is no definition
    /// (`lang.md` 2.15). Its binders stand in scope from `here`.
    fn no_choice(
        &mut self,
        telescope: TelescopeId,
        here: usize,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        if !self.compiles() {
            return Ok(());
        }
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let past = Lvl(count(self.locals.len()));
        for (at, binder) in (here..).zip(&binders) {
            let ty = self
                .locals
                .ty(Lvl(count(at)))
                .cloned()
                .ok_or(CoreError::BadId)?;
            if let Some(what) = chosen(self.cx, binder, &ty, past, rec)? {
                let stands = self.binder_origin(binder.ty, origin);
                self.push_error(UsageError {
                    error: on_no_definition(stands, binder, what).under(count(at)),
                    kind: None,
                });
            }
        }
        Ok(())
    }

    /// LUS2018 at a binder in the program whose type `ty` holds a function
    /// type with a binder chosen at compile time: no value of it is in the
    /// program (`lang.md` 2.15). `written` is the type as the binder writes
    /// it, and `fallback` where the binder stands when the checker wrote it.
    fn not_in_program(
        &mut self,
        ty: &Value<'r>,
        written: TermId,
        fallback: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let at = self.binder_origin(written, fallback);
        self.holds_no_choice(ty, (Some(written), at), rec)
    }

    /// The same for the result of a function, when it is in the program.
    fn result_in_program(
        &mut self,
        ty: &Value<'r>,
        written: TermId,
        fallback: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        if self.tracked || !class_at(self.cx, &self.locals, Written::None, ty)?.in_program() {
            return Ok(());
        }
        self.not_in_program(ty, written, fallback, rec)
    }

    /// The same for a field a pattern binds, whose type the constructor
    /// declares and no binder of the source writes: it stands at the
    /// `match`.
    fn field_in_program(&mut self, ty: &Value<'r>, at: Origin, rec: u32) -> Result<(), CoreError> {
        self.holds_no_choice(ty, (None, at), rec)
    }

    /// What the three share: the judgment, and the error where it stands.
    fn holds_no_choice(
        &mut self,
        ty: &Value<'r>,
        (written, at): (Option<TermId>, Origin),
        rec: u32,
    ) -> Result<(), CoreError> {
        if !self.compiles() {
            return Ok(());
        }
        let found = {
            let lookup = |level: Lvl| self.locals.ty(level).cloned();
            let seen = class::Locals::Lookup(self.locals.depth(), &lookup);
            holds_chosen(self.cx, self.levels, seen, ty, rec)?
        };
        let Some(held) = found else {
            return Ok(());
        };
        let inner = self.origin_of(held.binder_type());
        let depth = count(self.locals.len());
        self.push_error(UsageError {
            error: in_the_program(at, written, &held, inner).under(depth),
            kind: None,
        });
        Ok(())
    }

    /// Brings the binders of a telescope into scope, each at the class it
    /// is held at where it stands, and gives those classes. Every binder
    /// type is an erased position.
    fn open_telescope(
        &mut self,
        telescope: TelescopeId,
        origin: Origin,
        rec: u32,
    ) -> Result<Vec<Class>, CoreError> {
        self.open_telescope_called(telescope, origin, &[], rec)
    }

    /// [`Walk::open_telescope`], where `called` says which binders the type
    /// of the function calls through. Such a binder held at `linear` or
    /// `free`, whose type takes and gives nothing used once, is a function
    /// value whose calls are terms: each call of the function gives it what
    /// may stand in that type (rule 6 of `lang.md` 1.3).
    fn open_telescope_called(
        &mut self,
        telescope: TelescopeId,
        origin: Origin,
        called: &[bool],
        rec: u32,
    ) -> Result<Vec<Class>, CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut classes = Vec::with_capacity(binders.len());
        for (place, binder) in binders.iter().enumerate() {
            self.erased_position(binder.ty, rec)?;
            let env = *self.locals.env();
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            let class = self.held(binder.written, &ty)?;
            let stands = self.binder_origin(binder.ty, origin);
            if class.in_program() && !binder.key {
                self.not_in_program(&ty, binder.ty, stands, rec)?;
            }
            let pure = called.get(place).copied().unwrap_or(false)
                && class.in_program()
                && !binder.key
                && !self.acts(&ty)?;
            let level = self.push_binder(ty, (class, binder.name, stands));
            // A key is no variable of the program (`lang.md` 2.15).
            if binder.key {
                self.cx.leave_program(level);
                if let Some(slot) = self.slots.get_mut(level.0 as usize) {
                    slot.key = true;
                }
            }
            if pure {
                self.cx.leave_program(level);
            }
            classes.push(class);
        }
        Ok(classes)
    }

    /// A local function or a loop.
    fn local_function(
        &mut self,
        id: FixId,
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<(), CoreError> {
        let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
        let classes = self.fix_body((id, &data), origin, scale, rec)?;
        if data.kind == FixKind::Loop {
            set_loop_marks(self.info, id, classes.into_iter().map(mark_of).collect());
        }
        Ok(())
    }

    /// The type of the name a local function calls itself by, where the `Fix`
    /// stands. A function of no binder is called where it is written
    /// (`lang.md` 2.5), so its name stands for its result.
    fn self_type(&mut self, data: &FixData, rec: u32) -> Result<Value<'r>, CoreError> {
        let env = *self.locals.env();
        if self.cx.store().telescope_len(data.telescope) == 0 {
            return eval_at(self.cx, &env, data.result, rec);
        }
        let pi = self.cx.store_mut().add(
            Term::Pi(data.telescope, data.result, PiClass::Computed),
            Origin::CHECKER,
        );
        eval_at(self.cx, &env, pi, rec)
    }

    /// The body of a local function or of a loop: a lambda that also has its
    /// own name in scope. Each binder, a parameter or a state of the loop,
    /// counts at the class of its type (`lang.md` 1.2 and 2.14). A local
    /// function captures erased variables only, as a lambda does (LUS4004).
    /// A body that calls itself runs many times, and a loop's body does, so
    /// what it uses outside is multiplied by `free` first (`lang.md` 1.1). It
    /// gives the class of each binder.
    fn fix_body(
        &mut self,
        (id, data): (FixId, &FixData),
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<Vec<Class>, CoreError> {
        let self_ty = self.self_type(data, rec)?;
        let here = self.locals.len();
        // A local function is a function value, and captures no fact that is
        // not objective, as a lambda captures none (`lang.md` 2.5). Its body
        // stands under its binders and its own name.
        if data.kind == FixKind::Function {
            self.fix_facts(data, here, origin, rec)?;
        }
        // The loop of a fuel restates the binders of its function.
        let restated = self.fuel.take() == Some(id);
        let outside = std::mem::replace(&mut self.restated, restated);
        let classes = self.open_telescope(data.telescope, origin, rec);
        // A local function is no definition: nothing of it is chosen at
        // compile time (`lang.md` 2.15). A loop is no function a call
        // reaches.
        let chosen = match (&classes, data.kind) {
            (Ok(_), FixKind::Function) => self.no_choice(data.telescope, here, origin, rec),
            _ => Ok(()),
        };
        self.restated = outside;
        let classes = classes?;
        chosen?;
        if self.watches() {
            self.seen.fixes.insert(id, origin);
        }
        // The result type stands under the binders, before the name, and is
        // an erased position there.
        self.erased_position(data.result, rec)?;
        let env = *self.locals.env();
        let result = eval_at(self.cx, &env, data.result, rec)?;
        if !restated {
            self.result_in_program(&result, data.result, origin, rec)?;
        }
        if data.kind == FixKind::Function {
            self.see_function(FunctionAt::Fix(id), here, (Some(&result), origin), rec)?;
        }
        let position = self.result_position(Some(&result))?;
        let self_level = self.push_binder(self_ty, (Class::Many, data.name, origin));
        if let Some(slot) = self.slots.get_mut(self_level.0 as usize) {
            slot.code = true;
        }
        // The name is no value and calls the function it names, whose code
        // is known: a call of it is read by its type, as a call of a
        // definition is, and not as one through a function value of the
        // program (`lang.md` 2.8, rule 6 of 1.3).
        self.cx.leave_program(self_level);
        let saved = self.take_trees(here);
        self.apart.push(saved);
        if data.kind == FixKind::Loop {
            self.loops.push((here, Vec::new()));
        }
        // A loop is a function too, and what it exits with is its result
        // (`lang.md` 2.14).
        self.tail = Tail::Result;
        let read_outside = std::mem::replace(&mut self.result_read, true);
        if let Some(fuel) = self.fuel_of(data.body) {
            self.fuel = Some(fuel);
        }
        let counted = self.count(data.body, position, rec);
        self.result_read = read_outside;
        let waiting = match data.kind {
            FixKind::Loop => self.loops.pop().map(|(_, waiting)| waiting),
            FixKind::Function => None,
        };
        let flow = counted?;
        let repeats = data.kind == FixKind::Loop
            || self
                .slots
                .get(self_level.0 as usize)
                .is_some_and(|slot| !slot.tree.is_empty());
        for (at, class) in (here..).zip(classes.iter().copied()) {
            self.check_binder(at, class, (flow, data.body), rec)?;
        }
        self.shrink(here);
        let delta = self.take_trees(here);
        let saved = self.apart.pop().ok_or(CoreError::BadId)?;
        self.put_trees(saved);
        let (delta, captured) = match data.kind {
            FixKind::Function => self.captures(delta, origin, rec)?,
            FixKind::Loop => (delta, Vec::new()),
        };
        let factor = if repeats {
            class_times(Class::Many, scale)
        } else {
            scale
        };
        self.merge(delta, factor, rec)?;
        self.count_captures(&captured, rec)?;
        self.count_captures(&waiting.unwrap_or_default(), rec)?;
        Ok(classes)
    }

    // ---- `match` -----------------------------------------------------------

    /// A `match` (`lang.md` 2.6). Each branch is counted apart and the
    /// branches are joined leaf by leaf; a branch that control never gets past
    /// joins what it used, and what it left unused is the identity of the
    /// join. The scrutinee has the class of its path.
    fn match_on(
        &mut self,
        id: MatchId,
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        let tail = std::mem::take(&mut self.tail);
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        // The motive stands under one binder, the scrutinee, and is read
        // there: a call in it is evaluated under that binder.
        let here = self.locals.len();
        let scrutinee = type_of_at(self.cx, self.levels, &mut self.locals, data.scrutinee, rec)?;
        self.push_binder(scrutinee, (Class::Zero, data.motive_name, origin));
        let read = self.erased_position(data.motive, rec);
        self.shrink(here);
        read?;
        let Some(path) = self.read_path(data.scrutinee, rec)? else {
            return Err(CoreError::Malformed);
        };
        // A `match` on an address takes apart the value in the cell, which
        // is erased: it reads the tag through the address, and the access
        // that states the value is only mentioned (`lang.md` 2.6).
        let class = match data.place {
            Some(place) => {
                self.erased_position(data.scrutinee, rec)?;
                self.erased_position(place.access, rec)?;
                // The access says what the cell holds only while it is the
                // token the path has: one used before the `match` says what
                // the cell held then (`lang.md` 2.6).
                if !self.unused_on_path(place.access, rec)? {
                    return Err(CoreError::Malformed);
                }
                match self.tracked {
                    true => self.erased_position(place.at, rec)?,
                    false => {
                        self.count(place.at, scale, rec)?;
                    }
                }
                Class::Zero
            }
            None => self.path_class(&path, rec)?,
        };
        // A top-level name is never counted, but an erased one may not be
        // mentioned at runtime at all (`lang.md` 2.2).
        if let Base::Global(global) = path.base {
            self.mention(global, scale, path.base_origin);
        }
        // A `match` that at most one constructor fits is a binding with a
        // pattern, and one on an erased or a tracked value reads nothing:
        // neither branches on a value in the program (`lang.md` 4.8).
        if self.watches() {
            let taken = Taken {
                origin,
                branches: (class.in_program() || data.place.is_some()) && !at_most_one_fits(&data),
            };
            self.seen.matches.insert(id, taken);
        }
        self.branches((id, &data), (&path, class, tail), origin, scale, rec)
    }

    /// Whether a token, named by its path, was used nowhere on the path to
    /// where the walk stands: in the body it counts, or in a scope around
    /// a body it counts apart.
    fn unused_on_path(&self, token: TermId, rec: u32) -> Result<bool, CoreError> {
        let Some(path) = self.read_path(token, rec)? else {
            return Ok(false);
        };
        let Base::Var(level) = path.base else {
            return Ok(false);
        };
        let fields: Vec<u32> = path.fields.iter().map(|(number, _)| *number).collect();
        let at = level.0 as usize;
        let here = self.slots.get(at).map(|slot| &slot.tree);
        let around = self.apart.iter().filter_map(|trees| trees.get(at));
        Ok(here
            .into_iter()
            .chain(around)
            .all(|tree| tree.total_at(&fields).is_none()))
    }

    /// The branches of a `match`, once its scrutinee is read.
    fn branches(
        &mut self,
        (id, data): (MatchId, &MatchData),
        (path, class, tail): (&Path, Class, Tail),
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        // A runtime `match` on a runtime value is a use of it, whatever its
        // constructors (`lang.md` 2.6). Rule 5 of `lang.md` 1.3 is about a
        // value that is not in the program: a `match` on an erased one where
        // at most one constructor fits binds the fields of that one as
        // ghosts, whatever their class, and compiles to the branch body, so
        // it reads nothing. An erased scrutinee is never counted, so a
        // `match` outside the rule is the one error and not two. On a value
        // held `tracked` the `match` is the one use of it.
        let reads = class != Class::Zero || !at_most_one_fits(data);
        // A tracked function admits any `match`: it emits no code, so
        // nothing has to tell the constructors apart.
        let any = self.tracked;
        // The other half of the rule: a value held `tracked`, and an owned
        // value of a type with no size, have no tag, so runtime code may
        // take one apart only where one constructor fits (`lang.md` 1.3
        // rule 5, 3.3). It is no reason for the definition to be erased: the
        // value is not.
        let no_tag = !any
            && class != Class::Zero
            && !at_most_one_fits(data)
            && (class == Class::Tracked || self.no_tag(data, rec)?);
        if no_tag {
            let note = match class {
                Class::Tracked => TRACKED_HAS_NO_TAG,
                _ => NO_TAG,
            };
            let error = CheckError::new(origin, CheckCode::RuntimeMatchOnErased)
                .with(
                    "value",
                    Datum::Path(
                        self.base_name(path),
                        path.fields.iter().map(|(_, name)| *name).collect(),
                    ),
                )
                .with("class", Datum::Mark(mark_of(class)));
            let error = match data.type_con {
                Some(id) => error.with("type", Datum::TypeCon(id)),
                None => error.with("type", Datum::Text("a tuple")),
            };
            self.push_error(UsageError {
                error: error.note(note),
                kind: None,
            });
        }
        // A `match` on a key, or on a path on one, is decided in each copy
        // and compiles to the branch taken (`lang.md` 2.15).
        let on_key = match path.base {
            Base::Var(level) => self
                .slots
                .get(level.0 as usize)
                .is_some_and(|slot| slot.key),
            Base::Global(_) => false,
        };
        if class == Class::Zero && reads && !any && !on_key && data.place.is_none() {
            let mut error = CheckError::new(origin, CheckCode::RuntimeMatchOnErased).with(
                "value",
                Datum::Path(
                    self.base_name(path),
                    path.fields.iter().map(|(_, name)| *name).collect(),
                ),
            );
            // `lang.md` section 8 shows the type of the value. A tuple type
            // has no type former to name, so it is said in words.
            error = match data.type_con {
                Some(id) => error.with("type", Datum::TypeCon(id)),
                None => error.with("type", Datum::Text("a tuple")),
            };
            self.push_error(UsageError {
                error,
                kind: Some(ErasedKind::MatchOnErased),
            });
        }
        let written = self.cx.store().branches(data.branches).to_vec();
        if count(written.len()) != data.branches.len() {
            return Err(CoreError::BadId);
        }
        let width = self.slots.len();
        let mut joined: Option<(Vec<Tree>, Origin)> = None;
        // Control gets past the `match` when it gets past one branch of it.
        let mut flows = Flow::Neutral;
        for (place, branch) in written.iter().enumerate() {
            let stands = self.origin_of(branch.body);
            let taking = Taking {
                path,
                class,
                reads,
                origin,
                tail,
            };
            let (delta, flow) = self.branch(data, branch, &taking, scale, rec)?;
            if flow == Flow::Neutral {
                self.seen.stops.insert((id, count(place)));
            }
            let delta = excuse(delta, flow, rec)?;
            joined = Some(fold(joined, delta, stands, rec)?);
            flows = either(flows, flow);
        }
        if let Some(default) = data.default {
            // A catch-all does not take the value apart: the elaborator wrote
            // its name as a `Let` of the scrutinee, so its uses land on the
            // scrutinee (`lang.md` 2.6).
            let stands = self.origin_of(default);
            let saved = self.take_trees(width);
            self.apart.push(saved);
            self.tail = tail;
            let flow = self.count(default, scale, rec)?;
            if flow == Flow::Neutral {
                self.seen.stops.insert((id, count(written.len())));
            }
            let delta = self.take_trees(width);
            let saved = self.apart.pop().ok_or(CoreError::BadId)?;
            self.put_trees(saved);
            let delta = excuse(delta, flow, rec)?;
            joined = Some(fold(joined, delta, stands, rec)?);
            flows = either(flows, flow);
        }
        // A branch that never returns is a path like any other up to where
        // control stops (`lang.md` 2.6), so what the join gives is added to
        // the path before the `match` whether or not control gets past it.
        // A `match` with no branch has nothing to add.
        if let Some((trees, _)) = joined {
            for (slot, tree) in self.slots.iter_mut().zip(trees) {
                slot.tree = slot.tree.combine(&tree, How::Add, rec)?;
            }
        }
        Ok(flows)
    }

    /// One branch of a constructor: taking the value apart is one use of the
    /// scrutinee when it is no erased value (`lang.md` 2.6); its fields come
    /// into scope at the class the scrutinee holds them at, by the table of
    /// `lang.md` 2.4, at the instance the scrutinee's type gives, and each
    /// is checked on the way out. The error of a field that nothing uses
    /// points at the `match`, since the type it is declared with is written
    /// somewhere else. The hypotheses of the branch come after the fields,
    /// erased: each is a binder at `ghost`, owed nothing, and its type is an
    /// erased position (`lang.md` 2.6).
    fn branch(
        &mut self,
        data: &MatchData,
        branch: &BranchData,
        taking: &Taking<'_>,
        scale: Class,
        rec: u32,
    ) -> Result<(Vec<Tree>, Flow), CoreError> {
        let width = self.slots.len();
        let names = self.branch_names(branch)?;
        let saved = self.take_trees(width);
        self.apart.push(saved);
        let entered = enter_branch_at(self.cx, self.levels, &mut self.locals, *data, *branch, rec)?;
        // A field of a key is a field of a closed value, chosen in each copy
        // of the body (`lang.md` 2.15).
        let on_key = match taking.path.base {
            Base::Var(level) => self
                .slots
                .get(level.0 as usize)
                .is_some_and(|slot| slot.key),
            Base::Global(_) => false,
        };
        for (at, (level, field_class)) in entered.fields.iter().enumerate() {
            let ty = self.locals.ty(*level).cloned().ok_or(CoreError::BadId)?;
            let class = match entered.marks.get(at) {
                Some(written) => held_at(self.cx, &self.locals, taking.class, *written, &ty)?,
                None => held_in(taking.class, *field_class),
            };
            if class.in_program() {
                self.cx.hold_in_program(*level);
                if !on_key {
                    self.field_in_program(&ty, taking.origin, rec)?;
                }
            }
            self.slots.push(Slot {
                tree: Tree::new(),
                class,
                name: names.get(at).copied().unwrap_or(Name(0)),
                origin: taking.origin,
                code: false,
                cell: false,
                key: false,
            });
        }
        let hypotheses = self
            .cx
            .store()
            .telescope(branch.hypotheses)
            .ok_or(CoreError::BadId)?
            .to_vec();
        for (at, binder) in hypotheses.iter().enumerate() {
            // The type of a hypothesis stands under the fields and the
            // hypotheses before it (`lang.md` 2.6), and the branch brought
            // every hypothesis into scope: it is read with the ones from it
            // on left out.
            let whole = self.locals.clone();
            if let Some(level) = entered.hypotheses.get(at) {
                self.locals.truncate(level.0 as usize);
            }
            let read = self.erased_position(binder.ty, rec);
            self.locals = whole;
            read?;
            self.slots.push(Slot {
                tree: Tree::new(),
                class: Class::Zero,
                name: binder.name,
                origin: taking.origin,
                code: false,
                cell: false,
                key: false,
            });
        }
        if taking.reads && taking.class != Class::Zero {
            // A value held `tracked` is looked at in a tracked position,
            // wherever the `match` stands.
            let position = match taking.class {
                Class::Tracked => inside(scale, Class::Tracked),
                _ => scale,
            };
            self.add_use(taking.path, position, rec)?;
        }
        self.tail = taking.tail;
        let flow = self.count(branch.body, scale, rec)?;
        for at in width..self.slots.len() {
            let class = self
                .slots
                .get(at)
                .map(|slot| slot.class)
                .ok_or(CoreError::BadId)?;
            self.check_binder(at, class, (flow, branch.body), rec)?;
        }
        self.slots.truncate(width);
        leave_branch(self.cx, &mut self.locals, entered);
        self.cx.leave_program(Lvl(count(width)));
        let delta = self.take_trees(width);
        let saved = self.apart.pop().ok_or(CoreError::BadId)?;
        self.put_trees(saved);
        let delta = self.close_refined((data, branch), delta, flow, rec)?;
        Ok((delta, flow))
    }

    /// Whether the scrutinee of a `match` has a type with no tag: one whose
    /// layout has no byte (`lang.md` 3.3), or one of several constructors
    /// that needs no tag. Nothing at runtime tells its constructors apart.
    fn no_tag(&mut self, data: &MatchData, rec: u32) -> Result<bool, CoreError> {
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, data.scrutinee, rec)?;
        let depth = self.locals.depth();
        {
            let lookup = |level: Lvl| self.locals.ty(level).cloned();
            let seen = crate::class::Locals::Lookup(depth, &lookup);
            // A value of a type that is not in the program is erased, and its
            // mention is the error (`lang.md` 1.2), not its tag.
            let class = crate::class::class_of(self.cx, seen, &ty)?;
            if matches!(class, crate::class::Class4::Zero) {
                return Ok(false);
            }
            // A type whose other constructors are never built is the one
            // that is: there is nothing to tell apart (`lang.md` 5).
            if let Value::TypeCon(id, args, ..) = force_at(self.cx, ty, rec)?
                && crate::layout::built_alone(self.cx, id, &args, depth.0)?.is_some()
            {
                return Ok(false);
            }
            if crate::layout::no_byte(self.cx, seen, &ty)? {
                return Ok(true);
            }
        }
        // A type of several constructors that needs no tag is its fields
        // alone, at offset 0 (`lang.md` 3.3, section 5).
        let Value::TypeCon(id, args, ..) = force_at(self.cx, ty, rec)? else {
            return Ok(false);
        };
        let several = self
            .cx
            .signature()
            .type_con(id)
            .is_some_and(|decl| decl.ctors.len() > 1);
        let lookup = |level: Lvl| self.locals.ty(level).cloned();
        let seen = crate::class::Locals::Lookup(depth, &lookup);
        Ok(several && !crate::class::needs_tag(self.cx, seen, id, &args)?)
    }

    /// The name of each field of a branch: the one the pattern wrote, or the
    /// declared name of the field when the pattern wrote fewer (`lang.md` 2.6).
    fn branch_names(&self, branch: &BranchData) -> Result<Vec<Name>, CoreError> {
        let written = self.cx.store().names(branch.names).to_vec();
        let Some(ctor) = branch.ctor else {
            return Ok(written);
        };
        let fields = self
            .cx
            .signature()
            .ctor(ctor)
            .ok_or(CoreError::BadId)?
            .own_fields;
        let declared = self
            .cx
            .store()
            .telescope(fields)
            .ok_or(CoreError::BadId)?
            .to_vec();
        Ok(declared
            .iter()
            .enumerate()
            .map(|(at, binder)| written.get(at).copied().unwrap_or(binder.name))
            .collect())
    }
}

/// A capture LUS4004 reported: the level of the variable, and where the
/// function mentions it.
type Capture = (usize, Origin);

/// Where a term stands against the result of the function around it
/// (`lang.md` 1.2).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
enum Tail {
    /// Anywhere but the value the function ends in.
    #[default]
    Inside,
    /// The value the function ends in. A tuple there is the result, whose
    /// fields stand where the result stands.
    Result,
    /// The value a function that runs ends in when its result is of class
    /// `ghost`: the body runs, and that value is erased.
    Erased,
}

/// What a branch needs to know about the value it takes apart.
struct Taking<'p> {
    /// The scrutinee.
    path: &'p Path,
    /// Its class.
    class: Class,
    /// Whether taking it apart reads it, which an erased value that at most
    /// one constructor fits does not (rule 5 of `lang.md` 1.3).
    reads: bool,
    /// Where the `match` stands.
    origin: Origin,
    /// Whether the `match` is the value its function ends in.
    tail: Tail,
}

/// Whether at most one constructor fits the type of a scrutinee, which is
/// what rule 5 of `lang.md` 1.3 asks of a runtime `match` on an erased value.
/// A constructor that cannot fit has no branch (`lang.md` 2.6), so the
/// branches are the constructors that fit, and a catch-all stands for at
/// least two more. No branch is the refutation: it looks at nothing.
fn at_most_one_fits(data: &MatchData) -> bool {
    data.default.is_none() && data.branches.len() <= 1
}

// ---- the tables the pass writes and reads ------------------------------------

/// Whether the checker has already found this definition to be erased.
fn erased_global(info: &CheckInfo, id: GlobalId) -> bool {
    info.erased.get(id.index() as usize) == Some(&Kind::Erased)
}

/// The mark a class stands for in the tables of [`CheckInfo`] and in what an
/// error shows: `ghost`, `linear`, `free` or `tracked`.
fn mark_of(class: Class) -> Mark {
    match class {
        Class::Zero => Mark::Erased,
        Class::One => Mark::One,
        Class::Many => Mark::Many,
        Class::Tracked => Mark::Tracked,
    }
}

/// The position of what a binder holds, inside a position: the binder says
/// whether what it holds is in the program, and the position how often it
/// stands. So the value of a binding held at `linear` runs, though the block it
/// stands in is a token's, and an argument of a function stands where the
/// function holds it.
fn inside(scale: Class, held: Class) -> Class {
    match scale {
        Class::Zero => Class::Zero,
        Class::Many => class_times(Class::Many, held),
        Class::One | Class::Tracked => held,
    }
}

/// Writes the mark of one `Let`, growing the list to it.
fn set_let_mark(info: &mut CheckInfo, id: LetId, mark: Mark) {
    let at = id.index() as usize;
    if info.let_marks.len() <= at {
        info.let_marks.resize(at.saturating_add(1), Mark::Erased);
    }
    if let Some(slot) = info.let_marks.get_mut(at) {
        *slot = mark;
    }
}

/// Writes the marks of the state of one loop, growing the list to it.
fn set_loop_marks(info: &mut CheckInfo, id: FixId, marks: Vec<Mark>) {
    let at = id.index() as usize;
    if info.loop_marks.len() <= at {
        info.loop_marks.resize(at.saturating_add(1), Vec::new());
    }
    if let Some(slot) = info.loop_marks.get_mut(at) {
        *slot = marks;
    }
}

/// Joins one more branch into what the branches before it gave.
fn fold(
    joined: Option<(Vec<Tree>, Origin)>,
    delta: Vec<Tree>,
    stands: Origin,
    rec: u32,
) -> Result<(Vec<Tree>, Origin), CoreError> {
    let Some((left, at)) = joined else {
        return Ok((delta, stands));
    };
    let how = How::Join {
        left: at,
        right: stands,
    };
    let mut out = Vec::with_capacity(left.len());
    for (one, other) in left.iter().zip(delta.iter()) {
        out.push(one.combine(other, how, rec)?);
    }
    Ok((out, at))
}

/// What a branch used of the binders around it, as the join reads it. A
/// branch that control never gets past is excused what it left unused, and
/// only that (`lang.md` 2.6).
fn excuse(delta: Vec<Tree>, flow: Flow, rec: u32) -> Result<Vec<Tree>, CoreError> {
    match flow {
        Flow::Normal => Ok(delta),
        Flow::Neutral => delta.iter().map(|tree| tree.excused(rec)).collect(),
    }
}

/// Whether control gets past one of two branches.
fn either(left: Flow, right: Flow) -> Flow {
    match (left, right) {
        (Flow::Neutral, Flow::Neutral) => Flow::Neutral,
        _ => Flow::Normal,
    }
}

/// Whether an address is that of a cell of static memory, or of a field, a
/// cell or a range inside one (`lang.md` 4.2).
fn inside_static<'r>(cx: &Cx<'r>, at: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
    Ok(static_cell_of(cx, at, rec)?.is_some())
}

/// The cell of static memory an address is in: the cell itself, or the one a
/// field, a cell or a range is inside (`lang.md` 4.2).
///
/// # Cost
///
/// One [`force_at`] for each step outwards from the address, linear in its
/// nesting.
fn static_cell_of<'r>(
    cx: &Cx<'r>,
    at: &Value<'r>,
    rec: u32,
) -> Result<Option<GlobalId>, CoreError> {
    let builtins = *cx.signature().builtins();
    let mut at = force_at(cx, *at, rec)?;
    for _ in 0..MAX_DEPTH {
        let inner = match &at {
            Value::Rigid(Head::Global(cell, ..), spine) if spine.is_empty() => {
                return Ok(cx.signature().static_cell(*cell).map(|_| *cell));
            }
            Value::Rigid(Head::Form(form), spine) if spine.is_empty() => match **form {
                crate::value::FormValue::Field(base, ..)
                | crate::value::FormValue::Arm(base, ..) => base,
                _ => return Ok(None),
            },
            // A cell, a range, or the same address at another type: each
            // names its base third.
            Value::Rigid(Head::Global(id, ..), spine)
                if Some(*id) == builtins.global(Known::MemoryAtCell)
                    || Some(*id) == builtins.global(Known::MemoryAtOffset)
                    || Some(*id) == builtins.global(Known::MemoryRetype) =>
            {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok(None);
                };
                match args.get(2) {
                    Some(base) => *base,
                    None => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        at = force_at(cx, inner, rec)?;
    }
    Ok(None)
}

/// The leaves a check reads. When control never gets past the body, one thing
/// is excused and nothing else: a value the body did not use, which is a count
/// of `Zero` against a class of `linear` (`lang.md` 2.6). A leaf that was used
/// stands as it would anywhere, because the code before the empty `match` is
/// what runs if the declaration that made the `Empty` was wrong (`lang.md`
/// 2.6).
fn keep_of(leaves: Vec<Leaf>, flow: Flow) -> Vec<Leaf> {
    match flow {
        Flow::Normal => leaves,
        Flow::Neutral => leaves
            .into_iter()
            .filter(|leaf| leaf.uses.count != Count::Zero)
            .collect(),
    }
}

/// The lambdas under `term` that capture by the rules of `lang.md` 2.5, for
/// a walk that cannot type them, as [`lambdas_in`] finds them: all but the
/// family of an `ap`, which is a function to a sort (`lang.md` 1.5), erased
/// with an objective result, and so captures anything.
///
/// # Cost
///
/// One [`lambdas_in`], and one walk of the term for its `ap`s.
fn ruled_lambdas_in<'r>(
    cx: &Cx<'r>,
    term: TermId,
) -> Result<Vec<(TelescopeId, TermId, u32, Origin)>, CoreError> {
    let mut families = std::collections::BTreeSet::new();
    let mut todo = vec![term];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let node = cx.store().term(at).ok_or(CoreError::BadId)?;
        if let Term::Ap(parts) = node
            && let Some(data) = cx.store().ap(parts)
            && let Some(Term::Lam(telescope, body)) = cx.store().term(data.family)
        {
            families.insert((telescope, body));
        }
        let children = lus_term::children::children(cx.store(), cx.signature(), node)?;
        todo.extend(children.iter().map(|child| child.term));
    }
    let mut found = lambdas_in(cx, term)?;
    found.retain(|(telescope, body, _, _)| !families.contains(&(*telescope, *body)));
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_table_grows_to_the_id_it_is_written_at() {
        let mut info = CheckInfo::default();
        set_let_mark(&mut info, LetId::new(2), Mark::Many);
        assert_eq!(info.let_marks, vec![Mark::Erased, Mark::Erased, Mark::Many]);
        set_loop_marks(&mut info, FixId::new(1), vec![Mark::One]);
        assert_eq!(info.loop_marks, vec![Vec::new(), vec![Mark::One]]);
    }

    #[test]
    fn a_class_stands_for_the_mark_of_the_same_digit() {
        assert_eq!(mark_of(Class::Zero), Mark::Erased);
        assert_eq!(mark_of(Class::One), Mark::One);
        assert_eq!(mark_of(Class::Many), Mark::Many);
        assert_eq!(mark_of(Class::Tracked), Mark::Tracked);
    }

    /// What a binder holds stands where the binder says, as many times as
    /// the position around it is repeated.
    #[test]
    fn a_binder_says_where_what_it_holds_stands() {
        use Class::{Many, One, Tracked, Zero};
        for held in [Zero, One, Many, Tracked] {
            assert_eq!(inside(Zero, held), Zero);
            assert_eq!(inside(One, held), held);
            assert_eq!(inside(Tracked, held), held);
        }
        assert_eq!(inside(Many, One), Many);
        assert_eq!(inside(Many, Tracked), Many);
        assert_eq!(inside(Many, Zero), Zero);
    }

    #[test]
    fn control_gets_past_a_match_when_it_gets_past_one_branch() {
        assert_eq!(either(Flow::Neutral, Flow::Neutral), Flow::Neutral);
        assert_eq!(either(Flow::Neutral, Flow::Normal), Flow::Normal);
        assert_eq!(either(Flow::Normal, Flow::Neutral), Flow::Normal);
        assert_eq!(either(Flow::Normal, Flow::Normal), Flow::Normal);
    }

    #[test]
    fn only_a_branch_that_never_returns_is_excused_what_it_left_unused() {
        let mut used = Tree::new();
        let once = Uses::once(Count::One, Origin(1), &[]);
        assert!(used.add_at(&[], &once, 0).is_ok());
        let delta = vec![used.clone(), Tree::new()];
        assert_eq!(excuse(delta.clone(), Flow::Normal, 0), Ok(delta.clone()));
        let excused = excuse(delta, Flow::Neutral, 0).unwrap_or_default();
        let totals: Vec<Count> = excused.iter().map(|tree| tree.total_at(&[])).collect();
        assert_eq!(totals, vec![Count::One, Count::Excused]);
        assert_eq!(
            excuse(vec![used], Flow::Neutral, MAX_DEPTH),
            Err(CoreError::TooDeep)
        );
    }

    /// Two branches that disagree give `*` at the leaf, and the error stands
    /// at the branch that does not use the value.
    #[test]
    fn a_fold_joins_each_branch_into_the_ones_before_it() {
        let mut used = Tree::new();
        assert!(
            used.add_at(&[], &Uses::once(Count::One, Origin(1), &[]), 0)
                .is_ok()
        );
        let first = fold(None, vec![used], Origin(10), 0);
        let first = first.unwrap_or_default();
        assert_eq!(first.1, Origin(10));
        let both = fold(Some(first), vec![Tree::new()], Origin(20), 0).unwrap_or_default();
        let tree = both.0.first().cloned().unwrap_or_default();
        assert_eq!(tree.total_at(&[]), Count::Many);
        assert_eq!(
            tree.rest().blame.as_ref().map(|blame| blame.at),
            Some(Origin(20))
        );
    }

    #[test]
    fn a_definition_that_the_store_does_not_hold_is_an_error_and_not_a_crash() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        let mut levels = LevelGraph::new();
        let mut info = CheckInfo::default();
        assert_eq!(
            check_body(&mut cx, &mut levels, &mut info, TermId::new(0)),
            Err(CoreError::BadId)
        );
    }
}
