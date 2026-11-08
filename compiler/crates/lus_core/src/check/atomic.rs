//! What stands while an atomic invariant is open (`lang.md` 4.8, LUS4024).
//!
//! While the `Opened` of an `.Atomic` or a `.Sequential` invariant is held,
//! the code admits calls of tracked and erased functions, constructors,
//! statements on erased or tracked values, a binding with a pattern that one
//! constructor fits, and at most one atomic instruction (`lang.md` 4.10). A
//! second instruction, any other call that runs, a `match` that branches on
//! a value in the program and a loop are refused, at the first statement
//! that breaks the rule and with the place the invariant was opened at. A
//! read or a write of a cell, and the frame of a local cell, run too, and
//! are refused as a call that runs is. An `Opened` whose kind is not forced,
//! a parameter `kind: Kind`, may be that of an `.Atomic` invariant, and
//! follows its rule.
//! `resolve` of `prophecy.lus` runs and compiles to nothing, so it stands
//! beside the one instruction and is not counted. A `.Local` invariant has
//! no such rule.
//!
//! An `Opened` is held from the call that gives it to the call that takes
//! it. After that call its name is still in scope, so the rule follows the
//! use and not the scope. There is one count of instructions while any such
//! `Opened` is held: an invariant opened inside another shares it, a tracked
//! call that takes an `Opened` and gives one keeps it, and it starts again
//! only when none is held.
//!
//! Only a tracked function passes such an `Opened` on. A call that runs and
//! takes or gives one is refused where it stands, and so is a function that
//! runs with one among its binders or in its result.
//!
//! The walk of `check::usage` knows the types and the classes, and goes
//! through a binding body first. So it only writes down what it [`Seen`]: of
//! each call whether it runs, which `Opened` it takes and which it gives; of
//! each `match` whether it branches on a value in the program; each loop;
//! each read, write and frame of a cell; each function that runs. [`check`] then follows the body in the order the
//! program runs, a value before the body of its binding, with the `Opened`
//! that are held at each statement.

use super::{CheckCode, CheckError, Datum};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::count;
use crate::eval::{Cx, force_at};
use crate::level::LevelGraph;
use crate::value::{Elim, Head, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{FixId, Lvl, MatchId, Origin, TermId};
use lus_term::library::Known;
use lus_term::term::{FixKind, Term};
use std::collections::{BTreeMap, BTreeSet};

/// What LUS4024 says of a second instruction.
const SECOND_INSTRUCTION: &str = "a second atomic instruction";

/// What LUS4029 says of an instruction that takes an order, or of a fence.
const NOT_SEQUENTIAL: &str = "an instruction that is not over a sequential cell";

/// What LUS4029 says of an instruction over a sequential cell that the kind
/// of the invariant does not list.
const NOT_LISTED: &str =
    "an instruction over a sequential cell that is not one of the cells of the invariant";

/// The rule of a `.Sequential(cells)` invariant, as every LUS4029 notes it
/// (`lang.md` 4.8).
const SEQUENTIAL_RULE: &str = "while the `Opened` of a `.Sequential(cells)` invariant is held, the \
     one instruction is `sequential_load`, `sequential_store`, `sequential_compare_exchange` or `sequential_read_modify_write` at an \
     address that `cells` lists";

/// What LUS4024 says of a call that is no instruction of `lang.md` 4.10.
const CALL_THAT_RUNS: &str = "a call that runs";

/// What LUS4024 says of a call that runs and takes or gives an `Opened`.
const CALL_THAT_PASSES: &str = "a call that runs and takes or gives the `Opened`";

/// What LUS4024 says of a function that runs with an `Opened` among its
/// binders.
const FUNCTION_THAT_TAKES: &str = "a function that runs and takes the `Opened`";

/// What LUS4024 says of a function that runs with an `Opened` in its result.
const FUNCTION_THAT_GIVES: &str = "a function that runs and gives the `Opened`";

/// What LUS4024 says of a `match` that branches.
const MATCH_IN_PROGRAM: &str = "a `match` on a value in the program";

/// What LUS4024 says of a loop.
const LOOP: &str = "a loop";

/// What LUS4024 says of the frame of a local cell, where it starts and where
/// it ends.
pub const FRAME: &str = "the frame of a local cell";

/// The rule, as every LUS4024 notes it (`lang.md` 4.8).
const RULE: &str = "while the `Opened` of an `.Atomic` or a `.Sequential` invariant is held, the \
     code admits calls of tracked and erased functions, constructors, `prophecy.resolve`, \
     statements on erased or tracked values, a binding with a pattern that one constructor fits, \
     and at most one atomic instruction; only a tracked function takes or gives such an `Opened`";

/// What LUS4024 calls the call that gave the `Opened`.
const OPENED_HERE: &str = "the invariant that is still open is opened here";

/// What LUS4024 calls the binder that brought the `Opened` into a function.
const TAKEN_HERE: &str = "the invariant that is still open comes in here";

/// What a call is at runtime.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Runs {
    /// Nothing: a call of a tracked or an erased function, a constructor,
    /// or `resolve`.
    Nothing,
    /// One atomic instruction of `lang.md` 4.10.
    Instruction,
    /// Any other call that runs.
    Call,
}

/// One call in a position that is not erased, in a function that runs.
#[derive(Clone, Debug)]
pub struct Call<'r> {
    /// Where it stands.
    pub origin: Origin,
    /// What it is at runtime.
    pub runs: Runs,
    /// The type of each `Opened` it takes, with the depth it is read at.
    pub takes: Vec<(Value<'r>, Lvl)>,
    /// The type of each `Opened` it gives.
    pub gives: Vec<Value<'r>>,
    /// The address of its cell, with the depth it is read at, when it is an
    /// instruction over a sequential cell (`lang.md` 4.10).
    pub sequential: Option<(Value<'r>, Lvl)>,
}

/// One `match` in a position that is not erased, in a function that runs.
#[derive(Clone, Copy, Debug)]
pub struct Taken {
    /// Where it stands.
    pub origin: Origin,
    /// Whether it branches on a value in the program. A `match` on an
    /// erased or a tracked value reads nothing, and one that at most one
    /// constructor fits is a binding with a pattern.
    pub branches: bool,
}

/// An `Opened` a binder of a function brings in.
#[derive(Clone, Debug)]
pub struct Binder<'r> {
    /// Its type.
    pub ty: Value<'r>,
    /// Where the binder stands.
    pub origin: Origin,
}

/// A function that runs, as the walk of usage saw it.
#[derive(Clone, Debug, Default)]
pub struct Function<'r> {
    /// The `Opened` its binders bring in.
    pub binders: Vec<Binder<'r>>,
    /// Where the function stands, when its result gives an `Opened`.
    pub gives: Option<Origin>,
}

/// A function that runs: a lambda, by its node, or a local function. Its
/// body alone does not name it, since two functions may hold one body
/// under other binders.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum FunctionAt {
    /// A lambda.
    Lam(TermId),
    /// A local function.
    Fix(FixId),
}

/// What the walk of usage saw of one definition. A node it did not write
/// down is erased or in a tracked function, and nothing in it runs.
///
/// # Invariants
///
/// Every map is keyed by the node it describes, so [`check`] finds a call,
/// a `match`, a loop or a function by the node it reaches and skips what is
/// not there. `any` is true only when an `Opened` that the rule holds was
/// met; when it is false [`check`] reads nothing.
#[derive(Clone, Debug, Default)]
pub struct Seen<'r> {
    /// Each call, by its node.
    pub calls: BTreeMap<TermId, Call<'r>>,
    /// Each `match`.
    pub matches: BTreeMap<MatchId, Taken>,
    /// Each loop and each local function, with where it stands.
    pub fixes: BTreeMap<FixId, Origin>,
    /// Each read and each write of a cell that runs, and the start and the
    /// end of the frame of each local cell, by its node: where it stands,
    /// and what LUS4024 says of it.
    pub cells: BTreeMap<TermId, (Origin, &'static str)>,
    /// Each function that runs.
    pub functions: BTreeMap<FunctionAt, Function<'r>>,
    /// The branches that control never gets past, by their `match` and
    /// their place in it, the catch-all after every written branch. A body
    /// alone does not name a branch, since two branches may hold one body.
    pub stops: BTreeSet<(MatchId, u32)>,
    /// Whether an `Opened` of an `.Atomic` or a `.Sequential` invariant was
    /// met at all. Without one there is nothing to follow.
    pub any: bool,
}

/// Whether a type is the `Opened` of an invariant that the rule holds:
/// one whose kind is `.Atomic` or `.Sequential`, or is not forced. A kind
/// that is a parameter, `kind: Kind`, is `.Atomic` at some call, so it
/// follows the rule of `.Atomic` (`lang.md` 4.8). Only a kind that is
/// another constructor, `.Local`, has no rule.
///
/// # Cost
///
/// One [`force_at`] of the type, and one more of its kind. Does not walk
/// the type; usage calls it once for each type of a binder, a call or a
/// result that it looks at.
///
/// # Called by
///
/// `crate::check::usage::Walk::see_call`, `crate::check::usage::Walk::opened_in`,
/// `crate::check::usage::Walk::see_function`.
pub fn is_opened<'r>(cx: &Cx<'r>, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
    let builtins = *cx.signature().builtins();
    let Some(opened) = builtins.global(Known::InvariantOpened) else {
        return Ok(false);
    };
    let Value::Rigid(Head::Global(id, ..), spine) = force_at(cx, *ty, rec)? else {
        return Ok(false);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(false);
    };
    let Some(kind) = args.get(1).filter(|_| id == opened) else {
        return Ok(false);
    };
    Ok(match force_at(cx, *kind, rec)? {
        Value::Ctor(ctor, _, ..) => {
            Some(ctor) == builtins.ctor(Known::InvariantKindAtomic)
                || Some(ctor) == builtins.ctor(Known::InvariantKindSequential)
        }
        _ => true,
    })
}

/// Follows the body of one definition in the order it runs, and gives every
/// statement that breaks the rule.
///
/// # Cost
///
/// Nothing when the definition met no `Opened` that the rule holds. Else it
/// follows the body once through [`Follow::term`], visiting a node of a
/// block, a call or a branch once, and reading only what `seen` has
/// written down. A `match` clones what is held once per branch, so its cost
/// is the number of branches times the number of `Opened` held. Each call
/// that takes an `Opened` converts its type against each one held, with
/// [`convert_at`], until one is equal. An instruction under a
/// `.Sequential(cells)` invariant converts the address against each cell of
/// the list, with a [`force_at`] for each. A function that runs is followed
/// from its own body with nothing held.
///
/// # Mirrors
///
/// `lus_kernel::atomic::check_atomic` checks this again: what stands while an
/// atomic invariant is open (`lang.md` 4.8).
///
/// # Called by
///
/// `crate::check::usage::check_typed`.
pub fn check<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    seen: &Seen<'r>,
    body: TermId,
) -> Result<Vec<CheckError>, CoreError> {
    if !seen.any {
        return Ok(Vec::new());
    }
    let mut follow = Follow {
        cx,
        levels,
        seen,
        errors: Vec::new(),
    };
    follow.term(body, &mut Held::default(), 0)?;
    Ok(follow.errors)
}

/// One `Opened` that is held where the walk stands.
#[derive(Clone, Debug)]
struct Open<'r> {
    /// Its type, which says which invariant it is of.
    ty: Value<'r>,
    /// Where it was given.
    origin: Origin,
    /// What the error calls that place.
    what: &'static str,
}

/// What is held where the walk stands, with the one count that every
/// `Opened` held shares (`lang.md` 4.8).
#[derive(Clone, Debug, Default)]
struct Held<'r> {
    /// Each `Opened` held, in the order they were given.
    open: Vec<Open<'r>>,
    /// Whether the one instruction has run since the first was held.
    instruction: bool,
    /// Whether a statement has broken the rule since the first was held.
    /// Only the first one is an error.
    refused: bool,
}

impl<'r> Held<'r> {
    /// The count starts again when no `Opened` is held.
    fn settle(&mut self) {
        if self.open.is_empty() {
            self.instruction = false;
            self.refused = false;
        }
    }
}

/// The walk in the order of the program.
struct Follow<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    seen: &'a Seen<'r>,
    errors: Vec<CheckError>,
}

impl<'r> Follow<'_, 'r> {
    /// One term, with what is open before it. It leaves what is open after.
    fn term(&mut self, term: TermId, open: &mut Held<'r>, rec: u32) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        match self.cx.store().term(term).ok_or(CoreError::BadId)? {
            // The value runs, and then the rest of the block.
            Term::Let(id) => {
                let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
                self.term(data.value, open, next)?;
                self.term(data.body, open, next)
            }
            Term::Match(id) => self.match_on(id, open, next),
            Term::App(fun, args) => {
                let args = self.cx.store().terms(args).to_vec();
                // A loop is a `Fix` applied where it is written (`lang.md`
                // 2.14): its first values run, and then the loop.
                if matches!(self.cx.store().term(fun), Some(Term::Fix(_))) {
                    for arg in args {
                        self.term(arg, open, next)?;
                    }
                    return self.term(fun, open, next);
                }
                let seen = self.seen;
                let Some(call) = seen.calls.get(&term) else {
                    return Ok(());
                };
                for arg in args {
                    self.term(arg, open, next)?;
                }
                self.call(call, open, next)
            }
            Term::Fix(id) => self.fix(id, open, next),
            // A function value runs where it is called. It captures no
            // `Opened`, so its body starts with those its binders bring.
            Term::Lam(_, body) => self.function(FunctionAt::Lam(term), body, next),
            Term::Tuple(_, fields) => self.each(fields, open, next),
            Term::List(_, items) => self.each(items, open, next),
            Term::Repeat(_, item, _) => self.term(item, open, next),
            Term::Const(_, value) => self.term(value, open, next),
            Term::Proj(base, ..) => self.term(base, open, next),
            Term::Form(_) => {
                self.cell(term, open);
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Each term of a list, in order.
    fn each(
        &mut self,
        terms: lus_term::term::Range<TermId>,
        open: &mut Held<'r>,
        rec: u32,
    ) -> Result<(), CoreError> {
        for term in self.cx.store().terms(terms).to_vec() {
            self.term(term, open, rec)?;
        }
        Ok(())
    }

    /// A call, once its arguments have run: what it takes is closed, the
    /// call is judged against what is still open, and what it gives is open
    /// after it.
    fn call(&mut self, call: &Call<'r>, open: &mut Held<'r>, rec: u32) -> Result<(), CoreError> {
        let passes = !call.takes.is_empty() || !call.gives.is_empty();
        let before = open.open.first().cloned();
        for (ty, depth) in &call.takes {
            self.close(ty, *depth, &mut open.open, rec)?;
        }
        match call.runs {
            Runs::Nothing => {}
            // Only a tracked function passes an `Opened` on: the body of
            // this one ran, or runs, while the invariant is open.
            Runs::Call | Runs::Instruction if passes => {
                self.passed(open, before, call);
            }
            Runs::Call => self.refuse(open, call.origin, CALL_THAT_RUNS),
            Runs::Instruction => {
                if open.instruction {
                    self.refuse(open, call.origin, SECOND_INSTRUCTION);
                } else {
                    self.admitted(open, call, rec)?;
                }
                open.instruction = !open.open.is_empty();
            }
        }
        for ty in &call.gives {
            open.open.push(Open {
                ty: *ty,
                origin: call.origin,
                what: OPENED_HERE,
            });
        }
        // A call that takes one and gives one keeps the count: it starts
        // again only here, with none held after the call.
        open.settle();
        Ok(())
    }

    /// The one instruction, against each `.Sequential(cells)` invariant that
    /// is open around it: it is over a sequential cell, at an address that
    /// `cells` lists (`lang.md` 4.8, LUS4029).
    fn admitted(
        &mut self,
        open: &mut Held<'r>,
        call: &Call<'r>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if open.refused {
            return Ok(());
        }
        for held in open.open.clone() {
            let Some(cells) = self.cells_of(&held.ty, rec)? else {
                continue;
            };
            let statement = match &call.sequential {
                None => Some(NOT_SEQUENTIAL),
                Some((at, depth)) => match self.lists(cells, at, *depth, rec)? {
                    true => None,
                    false => Some(NOT_LISTED),
                },
            };
            if let Some(statement) = statement {
                open.refused = true;
                self.errors.push(
                    CheckError::new(call.origin, CheckCode::NotOfSequentialInvariant)
                        .with("statement", Datum::Text(statement))
                        .at(held.origin, held.what)
                        .note(SEQUENTIAL_RULE),
                );
                return Ok(());
            }
        }
        Ok(())
    }

    /// The `cells` of the type of an `Opened` whose kind is written
    /// `.Sequential(cells)`.
    fn cells_of(&mut self, ty: &Value<'r>, rec: u32) -> Result<Option<Value<'r>>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let Value::Rigid(Head::Global(id, ..), spine) = force_at(self.cx, *ty, rec)? else {
            return Ok(None);
        };
        let [Elim::App(args)] = spine.as_slice() else {
            return Ok(None);
        };
        let Some(kind) = args
            .get(1)
            .filter(|_| Some(id) == builtins.global(Known::InvariantOpened))
        else {
            return Ok(None);
        };
        Ok(match force_at(self.cx, *kind, rec)? {
            Value::Ctor(ctor, fields, ..)
                if Some(ctor) == builtins.ctor(Known::InvariantKindSequential) =>
            {
                fields.last().cloned()
            }
            _ => None,
        })
    }

    /// Whether `at` is one of the elements of the list `cells`, by
    /// reduction. A list is its constructors applied: the last two fields
    /// of a constructor with fields are an element and the rest.
    fn lists(
        &mut self,
        mut cells: Value<'r>,
        at: &Value<'r>,
        depth: Lvl,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let conv = ConvAt {
            depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        for _ in 0..MAX_DEPTH {
            let Value::Ctor(_, fields, ..) = force_at(self.cx, cells, rec)? else {
                return Ok(false);
            };
            let [.., item, rest] = &fields[..] else {
                return Ok(false);
            };
            let same = convert_at(self.cx, self.levels, conv, item, at, &mut NoSolving, rec)?;
            if same.is_equal() {
                return Ok(true);
            }
            cells = *rest;
        }
        Ok(false)
    }

    /// A call that runs and takes or gives an `Opened`. It is refused under
    /// the `Opened` that was held before it, or else where it stands.
    fn passed(&mut self, open: &mut Held<'r>, before: Option<Open<'r>>, call: &Call<'r>) {
        if open.refused {
            return;
        }
        open.refused = true;
        let error = CheckError::new(call.origin, CheckCode::MoreThanOneInstruction)
            .with("statement", Datum::Text(CALL_THAT_PASSES));
        let error = match before {
            Some(held) => error.at(held.origin, held.what),
            None if call.gives.is_empty() => error,
            None => error.at(call.origin, OPENED_HERE),
        };
        self.errors.push(error.note(RULE));
    }

    /// Takes one `Opened` of this type out of what is open: the last one
    /// whose type is the same. Invariants open from the higher level to the
    /// lower and close the other way round (`lang.md` 4.8), so where no type
    /// is found to be the same it is the last one.
    fn close(
        &mut self,
        ty: &Value<'r>,
        depth: Lvl,
        open: &mut Vec<Open<'r>>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let at = ConvAt {
            depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let mut found = None;
        for (position, held) in open.iter().enumerate().rev() {
            let same = convert_at(self.cx, self.levels, at, &held.ty, ty, &mut NoSolving, rec)?;
            if same.is_equal() {
                found = Some(position);
                break;
            }
        }
        match found {
            Some(position) => {
                open.remove(position);
            }
            None => {
                open.pop();
            }
        }
        Ok(())
    }

    /// A read or a write of a cell, or an instruction on the frame of a
    /// local cell: it runs, and is no instruction of `lang.md` 4.10.
    fn cell(&mut self, term: TermId, open: &mut Held<'r>) {
        if let Some((origin, what)) = self.seen.cells.get(&term).copied() {
            self.refuse(open, origin, what);
        }
    }

    /// A statement that breaks the rule while an invariant is open: the
    /// first one is an error, with where the first `Opened` held was given.
    fn refuse(&mut self, open: &mut Held<'r>, origin: Origin, statement: &'static str) {
        let Some(held) = open.open.first() else {
            return;
        };
        if open.refused {
            return;
        }
        open.refused = true;
        self.errors.push(
            CheckError::new(origin, CheckCode::MoreThanOneInstruction)
                .with("statement", Datum::Text(statement))
                .at(held.origin, held.what)
                .note(RULE),
        );
    }

    /// A `match`: each branch starts with what is open before it, and what
    /// is open after is what a branch that control gets past leaves, with
    /// the instruction that any such branch ran.
    fn match_on(&mut self, id: MatchId, open: &mut Held<'r>, rec: u32) -> Result<(), CoreError> {
        let seen = self.seen;
        let Some(taken) = seen.matches.get(&id) else {
            return Ok(());
        };
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        // What is taken apart is computed first.
        self.term(data.scrutinee, open, rec)?;
        if taken.branches {
            self.refuse(open, taken.origin, MATCH_IN_PROGRAM);
        }
        let bodies: Vec<TermId> = self
            .cx
            .store()
            .branches(data.branches)
            .iter()
            .map(|branch| branch.body)
            .chain(data.default)
            .collect();
        let mut after: Option<Held> = None;
        for (place, body) in bodies.into_iter().enumerate() {
            let mut inside = open.clone();
            self.term(body, &mut inside, rec)?;
            if seen.stops.contains(&(id, count(place))) {
                continue;
            }
            match &mut after {
                Some(after) => {
                    after.instruction |= inside.instruction;
                    after.refused |= inside.refused;
                }
                None => after = Some(inside),
            }
        }
        if let Some(mut after) = after {
            after.settle();
            *open = after;
        }
        Ok(())
    }

    /// A loop runs where it is written (`lang.md` 2.14). A local function is
    /// a function value, of no binder too: it waits for its `()` (`lang.md`
    /// 2.3), and its body runs where it is called.
    fn fix(&mut self, id: FixId, open: &mut Held<'r>, rec: u32) -> Result<(), CoreError> {
        let seen = self.seen;
        let Some(origin) = seen.fixes.get(&id).copied() else {
            return Ok(());
        };
        let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
        match data.kind {
            FixKind::Loop => {
                self.refuse(open, origin, LOOP);
                self.term(data.body, open, rec)
            }
            FixKind::Function => self.function(FunctionAt::Fix(id), data.body, rec),
        }
    }

    /// The body of a function that runs. It captures no `Opened`, and only
    /// a tracked function takes or gives one (`lang.md` 4.8): one that runs
    /// with an `Opened` among its binders or in its result is refused where
    /// it is declared, and its body is not followed.
    fn function(&mut self, at: FunctionAt, body: TermId, rec: u32) -> Result<(), CoreError> {
        let seen = self.seen;
        let Some(function) = seen.functions.get(&at) else {
            return Ok(());
        };
        if let Some(binder) = function.binders.first() {
            self.errors.push(
                CheckError::new(binder.origin, CheckCode::MoreThanOneInstruction)
                    .with("statement", Datum::Text(FUNCTION_THAT_TAKES))
                    .at(binder.origin, TAKEN_HERE)
                    .note(RULE),
            );
            return Ok(());
        }
        if let Some(origin) = function.gives {
            self.errors.push(
                CheckError::new(origin, CheckCode::MoreThanOneInstruction)
                    .with("statement", Datum::Text(FUNCTION_THAT_GIVES))
                    .note(RULE),
            );
            return Ok(());
        }
        self.term(body, &mut Held::default(), rec)
    }
}
