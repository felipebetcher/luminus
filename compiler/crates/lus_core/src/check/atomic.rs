//! What stands while an atomic invariant is open (`lang.md` 4.8, LUS4024).
//!
//! While the `Opened` of an `.Atomic` or a `.Sequential` invariant is held,
//! the code admits calls of tracked functions, statements on erased or
//! tracked values, and at most one atomic instruction (`lang.md` 4.10). A
//! second instruction, any other call that runs, a `match` that branches on
//! a value in the program and a loop are refused, each at the first statement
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
//! use and not the scope.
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
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, force_at};
use crate::ids::{FixId, Lvl, MatchId, Origin, TermId};
use crate::level::LevelGraph;
use crate::term::{FixKind, Term};
use crate::value::{Elim, Head, Value};
use std::collections::{BTreeMap, BTreeSet};

/// What LUS4024 says of a second instruction.
const SECOND_INSTRUCTION: &str = "a second atomic instruction";

/// What LUS4024 says of a call that is no instruction of `lang.md` 4.10.
const CALL_THAT_RUNS: &str = "a call that runs";

/// What LUS4024 says of a `match` that branches.
const MATCH_IN_PROGRAM: &str = "a `match` on a value in the program";

/// What LUS4024 says of a loop.
const LOOP: &str = "a loop";

/// What LUS4024 says of a read of a cell.
pub const READ: &str = "a read of a cell";

/// What LUS4024 says of a write of a cell.
pub const WRITE: &str = "a write of a cell";

/// What LUS4024 says of the frame of a local cell, where it starts and where
/// it ends.
pub const FRAME: &str = "the frame of a local cell";

/// The rule, as every LUS4024 notes it (`lang.md` 4.8).
const RULE: &str = "while the `Opened` of an `.Atomic` or a `.Sequential` invariant is held, the \
     code admits calls of tracked functions, statements on erased or tracked values, and at most \
     one atomic instruction";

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
pub struct Call {
    /// Where it stands.
    pub origin: Origin,
    /// What it is at runtime.
    pub runs: Runs,
    /// The type of each `Opened` it takes, with the depth it is read at.
    pub takes: Vec<(Value, Lvl)>,
    /// The type of each `Opened` it gives.
    pub gives: Vec<Value>,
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
pub struct Binder {
    /// Its type.
    pub ty: Value,
    /// Where the binder stands.
    pub origin: Origin,
}

/// What the walk of usage saw of one definition. A node it did not write
/// down is erased or in a tracked function, and nothing in it runs.
#[derive(Clone, Debug, Default)]
pub struct Seen {
    /// Each call, by its node.
    pub calls: BTreeMap<TermId, Call>,
    /// Each `match`.
    pub matches: BTreeMap<MatchId, Taken>,
    /// Each loop and each local function, with where it stands.
    pub fixes: BTreeMap<FixId, Origin>,
    /// Each read and each write of a cell that runs, and the start and the
    /// end of the frame of each local cell, by its node: where it stands,
    /// and what LUS4024 says of it.
    pub cells: BTreeMap<TermId, (Origin, &'static str)>,
    /// Each function that runs, by its body, with the `Opened` its binders
    /// bring in.
    pub functions: BTreeMap<TermId, Vec<Binder>>,
    /// The bodies of the branches that control never gets past.
    pub stops: BTreeSet<TermId>,
    /// Whether an `Opened` of an `.Atomic` or a `.Sequential` invariant was
    /// met at all. Without one there is nothing to follow.
    pub any: bool,
}

/// Whether a type is the `Opened` of an invariant that the rule holds:
/// one whose kind is `.Atomic` or `.Sequential`, or is not forced. A kind
/// that is a parameter, `kind: Kind`, is `.Atomic` at some call, so it
/// follows the rule of `.Atomic` (`lang.md` 4.8). Only a kind that is
/// another constructor, `.Local`, has no rule.
pub fn is_opened(cx: &Cx, ty: &Value, rec: u32) -> Result<bool, CoreError> {
    let builtins = *cx.signature().builtins();
    let Some(opened) = builtins.opened else {
        return Ok(false);
    };
    let Value::Rigid(Head::Global(id), spine) = force_at(cx, ty.clone(), rec)? else {
        return Ok(false);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(false);
    };
    let Some(kind) = args.get(1).filter(|_| id == opened) else {
        return Ok(false);
    };
    Ok(match force_at(cx, kind.clone(), rec)? {
        Value::Ctor(ctor, _) => {
            Some(ctor) == builtins.kind_atomic || Some(ctor) == builtins.kind_sequential
        }
        _ => true,
    })
}

/// Follows the body of one definition in the order it runs, and gives every
/// statement that breaks the rule.
pub fn check(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    seen: &Seen,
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
    follow.term(body, &mut Vec::new(), 0)?;
    Ok(follow.errors)
}

/// One `Opened` that is held where the walk stands.
#[derive(Clone, Debug)]
struct Open {
    /// Its type, which says which invariant it is of.
    ty: Value,
    /// Where it was given.
    origin: Origin,
    /// What the error calls that place.
    what: &'static str,
    /// Whether the one instruction has run.
    instruction: bool,
    /// Whether a statement has broken the rule already. Only the first one
    /// is an error.
    refused: bool,
}

/// The walk in the order of the program.
struct Follow<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    seen: &'a Seen,
    errors: Vec<CheckError>,
}

impl Follow<'_> {
    /// One term, with what is open before it. It leaves what is open after.
    fn term(&mut self, term: TermId, open: &mut Vec<Open>, rec: u32) -> Result<(), CoreError> {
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
            Term::Lam(_, body) => self.function(body, next),
            Term::Tuple(_, fields) => self.each(fields, open, next),
            Term::List(_, items) => self.each(items, open, next),
            Term::Repeat(_, item, _) => self.term(item, open, next),
            Term::Const(_, value) => self.term(value, open, next),
            Term::Proj(base, ..) => self.term(base, open, next),
            // The value is computed, and then the write runs.
            Term::Write(_, value) => {
                self.term(value, open, next)?;
                self.cell(term, open);
                Ok(())
            }
            Term::Read(_) | Term::Form(_) => {
                self.cell(term, open);
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Each term of a list, in order.
    fn each(
        &mut self,
        terms: crate::term::Range<TermId>,
        open: &mut Vec<Open>,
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
    fn call(&mut self, call: &Call, open: &mut Vec<Open>, rec: u32) -> Result<(), CoreError> {
        for (ty, depth) in &call.takes {
            self.close(ty, *depth, open, rec)?;
        }
        match call.runs {
            Runs::Nothing => {}
            Runs::Call => self.refuse(open, call.origin, CALL_THAT_RUNS),
            Runs::Instruction => {
                for held in open.iter_mut() {
                    if held.instruction {
                        self.errors
                            .extend(refused(held, call.origin, SECOND_INSTRUCTION));
                    }
                    held.instruction = true;
                }
            }
        }
        for ty in &call.gives {
            open.push(Open {
                ty: ty.clone(),
                origin: call.origin,
                what: OPENED_HERE,
                instruction: false,
                refused: false,
            });
        }
        Ok(())
    }

    /// Takes one `Opened` of this type out of what is open: the last one
    /// whose type is the same. Invariants open from the higher level to the
    /// lower and close the other way round (`lang.md` 4.8), so where no type
    /// is found to be the same it is the last one.
    fn close(
        &mut self,
        ty: &Value,
        depth: Lvl,
        open: &mut Vec<Open>,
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
    fn cell(&mut self, term: TermId, open: &mut [Open]) {
        if let Some((origin, what)) = self.seen.cells.get(&term).copied() {
            self.refuse(open, origin, what);
        }
    }

    /// A statement that breaks the rule of every invariant that is open.
    fn refuse(&mut self, open: &mut [Open], origin: Origin, statement: &'static str) {
        for held in open.iter_mut() {
            self.errors.extend(refused(held, origin, statement));
        }
    }

    /// A `match`: each branch starts with what is open before it, and what
    /// is open after is what a branch that control gets past leaves.
    fn match_on(&mut self, id: MatchId, open: &mut Vec<Open>, rec: u32) -> Result<(), CoreError> {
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
        let mut after: Option<Vec<Open>> = None;
        for body in bodies {
            let mut inside = open.clone();
            self.term(body, &mut inside, rec)?;
            if after.is_none() && !seen.stops.contains(&body) {
                after = Some(inside);
            }
        }
        if let Some(after) = after {
            *open = after;
        }
        Ok(())
    }

    /// A loop runs where it is written, and so does a local function of no
    /// binder (`lang.md` 2.5). Any other local function is a function value.
    fn fix(&mut self, id: FixId, open: &mut Vec<Open>, rec: u32) -> Result<(), CoreError> {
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
            FixKind::Function if self.cx.store().telescope_len(data.telescope) == 0 => {
                self.term(data.body, open, rec)
            }
            FixKind::Function => self.function(data.body, rec),
        }
    }

    /// The body of a function that runs, with the `Opened` its binders
    /// bring in and nothing else.
    fn function(&mut self, body: TermId, rec: u32) -> Result<(), CoreError> {
        let seen = self.seen;
        let Some(binders) = seen.functions.get(&body) else {
            return Ok(());
        };
        let mut open: Vec<Open> = binders
            .iter()
            .map(|binder| Open {
                ty: binder.ty.clone(),
                origin: binder.origin,
                what: TAKEN_HERE,
                instruction: false,
                refused: false,
            })
            .collect();
        self.term(body, &mut open, rec)
    }
}

/// The error of the first statement that breaks the rule of one invariant,
/// and nothing for a later one.
fn refused(held: &mut Open, origin: Origin, statement: &'static str) -> Option<CheckError> {
    if held.refused {
        return None;
    }
    held.refused = true;
    Some(
        CheckError::new(origin, CheckCode::MoreThanOneInstruction)
            .with("statement", Datum::Text(statement))
            .at(held.origin, held.what)
            .note(RULE),
    )
}
